module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Jose Martinelli Biglia Andrade, "A
   formula to solve sextic degree equation", arXiv:2101.02025 (v1),
   https://arxiv.org/abs/2101.02025. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02025.MilanezRelation
public import TauCeti.Analysis.Complex.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Milanez's Radical Formula and the Worked Sextic Example

This module formalizes Milanez's Cardano-quadratic radical formula for solving sextic equations
satisfying Milanez's relation, together with the worked example
$X^6 + 2 X^3 + 21 X^2 - 18 X + 51 = 0$ and the equivalence between its six radical roots and its
six trigonometric roots.

## Main declarations

- `Papers.arxiv_2101_02025.omega`: the primitive cube root of unity $\frac{-1 + i\sqrt{3}}{2}$.
- `Papers.arxiv_2101_02025.cardanoP`,
  `Papers.arxiv_2101_02025.cardanoQ`: the depressed cubic Cardano parameters for
  $a_1 y^3 + a_2 y^2 + a_3 y + a_4 = 0$.
- `Papers.arxiv_2101_02025.milanezLiteralCPow`: literal complex-radical transcription of the
  paper's formula for a root of a Milanez sextic.
- `Papers.arxiv_2101_02025.milanezCorrectedRoot`: the corrected general Cardano-quadratic
  formula producing all six roots of `milanezPoly (a₂ / a₁) a₆ (a₃ / a₁) (a₄ / a₁)` when
  $a_1 \neq 0$ and $a_2 + a_1 a_5 = 0$.
- `Papers.arxiv_2101_02025.milanezCorrectedRoot_isRoot`: soundness of `milanezCorrectedRoot`
  for every $a_1 \neq 0$ with $a_2 + a_1 a_5 = 0$ and every choice of cube-root branch
  $m \in \{0, 1, 2\}$ and quadratic sign $s \in \{\mathrm{true}, \mathrm{false}\}$.
- `Papers.arxiv_2101_02025.exampleSextic`: the worked sextic polynomial
  $X^6 + 2 X^3 + 21 X^2 - 18 X + 51$.
- `Papers.arxiv_2101_02025.exampleRadicalRoot`,
  `Papers.arxiv_2101_02025.exampleTrigRoot`: the six radical roots and six trigonometric
  roots of `exampleSextic`, proved equal and shown to give a complete factorization into six
  distinct linear factors over $\mathbb{C}$.

## Source correspondence

Formalizes Section 5 (Equation (13)) and Subsection 5.1 (Equations (14)–(23) and trigonometric
root representations) of `A_formula_to_solve_sextic_degree_equation.tex` (`arXiv:2101.02025v1`).

## Formalization Notes

1. In Equation (13), the general Cardano-quadratic formula omits the cubic shift term
   $-\frac{a_2}{3 a_1}$, prints $-\frac{a_2 a_3}{6 a_1^2}$ instead of $+\frac{a_2 a_3}{6 a_1^2}$
   inside the second cube root, and does not state the compatibility condition
   $a_2 + a_1 a_5 = 0$ linking the cubic $a_1 x^3 + a_2 x^2 + a_3 x + a_4 = 0$ and the
   quadratic $x^2 + a_5 x + a_6 = 0$. When $a_2 = 0$ and $a_5 = 0$ (as in the worked example),
   Equation (13) agrees with `milanezCorrectedRoot` on the principal branch $(0, \mathrm{true})$.
2. In Equation (22) of Subsection 5.1, the second cube root in $x_5$ prints $+\sqrt{-3/4}$
   instead of $-\sqrt{-3/4}$; `exampleRadicalRoot` uses the corrected $-\sqrt{-3/4}$ branch.
-/

public section

namespace Papers.arxiv_2101_02025

open Polynomial

section CardanoAndMilanezFormula

/-- The primitive cube root of unity $\omega = \frac{-1 + i\sqrt{3}}{2} \in \mathbb{C}$. -/
@[expose] noncomputable def omega : ℂ :=
  (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Definition of `omega`. -/
theorem omega_def : omega = (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 :=
  rfl

/-- Explicit value of $\omega^2 = \frac{-1 - i\sqrt{3}}{2}$. -/
theorem omega_sq : omega ^ 2 = (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
  rw [omega_def]
  have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  calc ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2
      = (1 - 2 * Complex.I * (Real.sqrt 3 : ℂ) +
          Complex.I ^ 2 * ((Real.sqrt 3 : ℂ)) ^ 2) / 4 := by ring
    _ = (1 - 2 * Complex.I * (Real.sqrt 3 : ℂ) + (-1) * 3) / 4 := by rw [hi, h3]
    _ = (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by ring

/-- Minimal polynomial identity $\omega^2 + \omega + 1 = 0$. -/
theorem omega_quad : omega ^ 2 + omega + 1 = 0 := by
  rw [omega_sq, omega_def]
  ring

/-- Cube root of unity identity $\omega^3 = 1$. -/
theorem omega_cube : omega ^ 3 = 1 := by
  linear_combination (omega - 1) * omega_quad

/-- The Cardano parameter $P = -\frac{a_2^3}{27 a_1^3} + \frac{a_2 a_3}{6 a_1^2} -
\frac{a_4}{2 a_1}$ for the cubic $a_1 y^3 + a_2 y^2 + a_3 y + a_4 = 0$. -/
@[expose] noncomputable def cardanoP (a₁ a₂ a₃ a₄ : ℂ) : ℂ :=
  -a₂ ^ 3 / (27 * a₁ ^ 3) + a₂ * a₃ / (6 * a₁ ^ 2) - a₄ / (2 * a₁)

/-- Definition of `cardanoP`. -/
theorem cardanoP_def (a₁ a₂ a₃ a₄ : ℂ) :
    cardanoP a₁ a₂ a₃ a₄ = -a₂ ^ 3 / (27 * a₁ ^ 3) + a₂ * a₃ / (6 * a₁ ^ 2) - a₄ / (2 * a₁) :=
  rfl

/-- The Cardano parameter $Q = \frac{a_3}{3 a_1} - \frac{a_2^2}{9 a_1^2}$ for the cubic
$a_1 y^3 + a_2 y^2 + a_3 y + a_4 = 0$. -/
@[expose] noncomputable def cardanoQ (a₁ a₂ a₃ : ℂ) : ℂ :=
  a₃ / (3 * a₁) - a₂ ^ 2 / (9 * a₁ ^ 2)

/-- Definition of `cardanoQ`. -/
theorem cardanoQ_def (a₁ a₂ a₃ : ℂ) :
    cardanoQ a₁ a₂ a₃ = a₃ / (3 * a₁) - a₂ ^ 2 / (9 * a₁ ^ 2) :=
  rfl

/-- Literal transcription of Equation (13) in the source paper using principal complex cube
roots `z ^ (1 / 3 : ℂ)` and `Complex.sqrt`. -/
@[expose] noncomputable def milanezLiteralCPow (a₁ a₂ a₃ a₄ a₅ a₆ : ℂ) : ℂ :=
  let disc3 := (cardanoP a₁ a₂ a₃ a₄) ^ 2 + (cardanoQ a₁ a₂ a₃) ^ 3
  ((-a₂ ^ 3 / (27 * a₁ ^ 3) + a₂ * a₃ / (6 * a₁ ^ 2) - a₄ / (2 * a₁) +
    Complex.sqrt disc3) ^ ((1 : ℂ) / 3)) +
  ((-a₂ ^ 3 / (27 * a₁ ^ 3) - a₂ * a₃ / (6 * a₁ ^ 2) - a₄ / (2 * a₁) -
    Complex.sqrt disc3) ^ ((1 : ℂ) / 3)) +
  (-a₅ + Complex.sqrt (a₅ ^ 2 - 4 * a₆)) / 2

/-- Definition of `milanezLiteralCPow`. -/
theorem milanezLiteralCPow_def (a₁ a₂ a₃ a₄ a₅ a₆ : ℂ) :
    milanezLiteralCPow a₁ a₂ a₃ a₄ a₅ a₆ =
      let disc3 := (cardanoP a₁ a₂ a₃ a₄) ^ 2 + (cardanoQ a₁ a₂ a₃) ^ 3
      ((-a₂ ^ 3 / (27 * a₁ ^ 3) + a₂ * a₃ / (6 * a₁ ^ 2) - a₄ / (2 * a₁) +
        Complex.sqrt disc3) ^ ((1 : ℂ) / 3)) +
      ((-a₂ ^ 3 / (27 * a₁ ^ 3) - a₂ * a₃ / (6 * a₁ ^ 2) - a₄ / (2 * a₁) -
        Complex.sqrt disc3) ^ ((1 : ℂ) / 3)) +
      (-a₅ + Complex.sqrt (a₅ ^ 2 - 4 * a₆)) / 2 :=
  rfl

/-- Corrected general Cardano-quadratic formula yielding all six roots of the Milanez sextic
associated to cubic $a_1 y^3 + a_2 y^2 + a_3 y + a_4 = 0$ and quadratic $z^2 + a_5 z + a_6 = 0$
(with compatibility $a_2 + a_1 a_5 = 0$ and paired cube roots $u, v$), indexed by cube-root
branch $m \in \{0, 1, 2\}$ and quadratic sign $s \in \{\mathrm{true}, \mathrm{false}\}$. -/
@[expose] noncomputable def milanezCorrectedRoot (a₁ a₂ a₅ a₆ u v : ℂ)
    (m : Fin 3) (s : Bool) : ℂ :=
  omega ^ (m : ℕ) * u + omega ^ (2 * (m : ℕ)) * v - a₂ / (3 * a₁) +
    (-a₅ + (if s then 1 else -1) * Complex.sqrt (a₅ ^ 2 - 4 * a₆)) / 2

/-- Definition of `milanezCorrectedRoot`. -/
theorem milanezCorrectedRoot_def (a₁ a₂ a₅ a₆ u v : ℂ) (m : Fin 3) (s : Bool) :
    milanezCorrectedRoot a₁ a₂ a₅ a₆ u v m s =
      omega ^ (m : ℕ) * u + omega ^ (2 * (m : ℕ)) * v - a₂ / (3 * a₁) +
        (-a₅ + (if s then 1 else -1) * Complex.sqrt (a₅ ^ 2 - 4 * a₆)) / 2 :=
  rfl

private lemma omega_pow_identity (m : Fin 3) :
    (omega ^ (m : ℕ)) ^ 3 = 1 ∧ (omega ^ (2 * (m : ℕ))) ^ 3 = 1 ∧
      omega ^ (m : ℕ) * omega ^ (2 * (m : ℕ)) = 1 := by
  have h1 : (omega ^ (m : ℕ)) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, omega_cube, one_pow]
  have h2 : (omega ^ (2 * (m : ℕ))) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, omega_cube, one_pow]
  have h3 : omega ^ (m : ℕ) * omega ^ (2 * (m : ℕ)) = 1 := by
    rw [← pow_add]
    have hsum : (m : ℕ) + 2 * (m : ℕ) = 3 * (m : ℕ) := by omega
    rw [hsum, pow_mul, omega_cube, one_pow]
  exact ⟨h1, h2, h3⟩

/-- Soundness of the corrected Milanez-Cardano formula: whenever $a_1 \neq 0$,
$a_2 + a_1 a_5 = 0$, and $(u, v)$ are paired Cardano cube roots satisfying
$u^3 = P + \sqrt{P^2 + Q^3}$, $v^3 = P - \sqrt{P^2 + Q^3}$, and $u v = -Q$, every branch
$(m, s)$ of `milanezCorrectedRoot` is a root of
`milanezPoly (a₂ / a₁) a₆ (a₃ / a₁) (a₄ / a₁)`. -/
theorem milanezCorrectedRoot_isRoot {a₁ a₂ a₃ a₄ a₅ a₆ u v : ℂ} (ha₁ : a₁ ≠ 0)
    (hcompat : a₂ + a₁ * a₅ = 0)
    (hu : u ^ 3 = cardanoP a₁ a₂ a₃ a₄ +
      Complex.sqrt ((cardanoP a₁ a₂ a₃ a₄) ^ 2 + (cardanoQ a₁ a₂ a₃) ^ 3))
    (hv : v ^ 3 = cardanoP a₁ a₂ a₃ a₄ -
      Complex.sqrt ((cardanoP a₁ a₂ a₃ a₄) ^ 2 + (cardanoQ a₁ a₂ a₃) ^ 3))
    (huv : u * v = -cardanoQ a₁ a₂ a₃) (m : Fin 3) (s : Bool) :
    (milanezPoly (a₂ / a₁) a₆ (a₃ / a₁) (a₄ / a₁)).eval
      (milanezCorrectedRoot a₁ a₂ a₅ a₆ u v m s) = 0 := by
  rw [milanezCorrectedRoot_def]
  have ha₅ : -a₅ = a₂ / a₁ := by
    have h1 : a₂ = a₁ * (-a₅) := by linear_combination hcompat
    rw [h1, mul_div_cancel_left₀ _ ha₁]
  set rQuad : ℂ := (-a₅ + (if s then 1 else -1) * Complex.sqrt (a₅ ^ 2 - 4 * a₆)) / 2
  set rCub : ℂ := omega ^ (m : ℕ) * u + omega ^ (2 * (m : ℕ)) * v - a₂ / (3 * a₁)
  have hquad : rQuad ^ 2 - (a₂ / a₁) * rQuad + a₆ = 0 := by
    rw [← ha₅]
    dsimp only [rQuad]
    have hsq : ((if s then (1 : ℂ) else -1) * Complex.sqrt (a₅ ^ 2 - 4 * a₆)) ^ 2 =
        a₅ ^ 2 - 4 * a₆ := by
      rw [mul_pow, Complex.sq_sqrt]
      cases s <;> norm_num
    linear_combination (1 / 4 : ℂ) * hsq
  obtain ⟨hω1, hω2, hω12⟩ := omega_pow_identity m
  have hcub : rCub ^ 3 + (a₂ / a₁) * rCub ^ 2 + (a₃ / a₁) * rCub + (a₄ / a₁) = 0 := by
    dsimp only [rCub]
    set P := cardanoP a₁ a₂ a₃ a₄
    set Q := cardanoQ a₁ a₂ a₃
    have hu' : (omega ^ (m : ℕ) * u) ^ 3 = P + Complex.sqrt (P ^ 2 + Q ^ 3) := by
      rw [mul_pow, hω1, one_mul]; exact hu
    have hv' : (omega ^ (2 * (m : ℕ)) * v) ^ 3 = P - Complex.sqrt (P ^ 2 + Q ^ 3) := by
      rw [mul_pow, hω2, one_mul]; exact hv
    have huv' : (omega ^ (m : ℕ) * u) * (omega ^ (2 * (m : ℕ)) * v) = -Q := by
      calc (omega ^ (m : ℕ) * u) * (omega ^ (2 * (m : ℕ)) * v)
          = (omega ^ (m : ℕ) * omega ^ (2 * (m : ℕ))) * (u * v) := by ring
        _ = 1 * (-Q) := by rw [hω12, huv]
        _ = -Q := one_mul _
    set U := omega ^ (m : ℕ) * u
    set V := omega ^ (2 * (m : ℕ)) * v
    have hUV3 : U ^ 3 + V ^ 3 = 2 * P := by linear_combination hu' + hv'
    have hP_rel : 2 * P + 2 * a₂ ^ 3 / (27 * a₁ ^ 3) - a₂ * a₃ / (3 * a₁ ^ 2) + a₄ / a₁ = 0 := by
      dsimp only [P]
      rw [cardanoP_def]
      field_simp [ha₁]
      ring
    have hQ_rel : Q - a₃ / (3 * a₁) + a₂ ^ 2 / (9 * a₁ ^ 2) = 0 := by
      dsimp only [Q]
      rw [cardanoQ_def]
      ring
    calc (U + V - a₂ / (3 * a₁)) ^ 3 + (a₂ / a₁) * (U + V - a₂ / (3 * a₁)) ^ 2 +
          (a₃ / a₁) * (U + V - a₂ / (3 * a₁)) + (a₄ / a₁)
        = (U ^ 3 + V ^ 3 - 2 * P) + 3 * (U + V) * (U * V + Q) +
            (2 * P + 2 * a₂ ^ 3 / (27 * a₁ ^ 3) - a₂ * a₃ / (3 * a₁ ^ 2) + a₄ / a₁) -
            3 * (U + V) * (Q - a₃ / (3 * a₁) + a₂ ^ 2 / (9 * a₁ ^ 2)) := by
          field_simp [ha₁]
          ring
      _ = 0 := by
          have h1 : U ^ 3 + V ^ 3 - 2 * P = 0 := by linear_combination hUV3
          have h2 : U * V + Q = 0 := by linear_combination huv'
          rw [h1, h2, hP_rel, hQ_rel]
          ring
  have hsum : rCub + rQuad =
      omega ^ (m : ℕ) * u + omega ^ (2 * (m : ℕ)) * v - a₂ / (3 * a₁) +
        (-a₅ + (if s then 1 else -1) * Complex.sqrt (a₅ ^ 2 - 4 * a₆)) / 2 := rfl
  rw [← hsum, add_comm rCub rQuad]
  exact eval_milanezPoly_eq_zero_of_add_roots hquad hcub

private lemma complex_cpow_one_third_cube (z : ℂ) : (z ^ ((1 : ℂ) / 3)) ^ 3 = z := by
  have hmul : z ^ (((1 : ℂ) / 3) * (3 : ℂ)) = (z ^ ((1 : ℂ) / 3)) ^ (3 : ℂ) := by
    refine Complex.cpow_mul (x := z) (y := (1 : ℂ) / 3) (z := (3 : ℂ)) ?_ ?_
    · have hlo := (Complex.arg_mem_Ioc z).1
      have hpi := Real.pi_pos
      simp only [Complex.mul_im, Complex.log_im, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, zero_div, mul_zero, zero_add]
      linarith
    · have hhi := (Complex.arg_mem_Ioc z).2
      have hpi := Real.pi_pos
      simp only [Complex.mul_im, Complex.log_im, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, zero_div, mul_zero, zero_add]
      linarith
  rw [← Complex.cpow_natCast, show ((3 : ℕ) : ℂ) = (3 : ℂ) by norm_num, ← hmul]
  norm_num

/-- When $a_2 = 0$ and $a_5 = 0$ ($a_1 \neq 0$) and the principal complex cube roots
$u = (P + \sqrt{P^2 + Q^3})^{1/3}$ and $v = (P - \sqrt{P^2 + Q^3})^{1/3}$ satisfy $u v = -Q$,
the literal formula `milanezLiteralCPow` agrees with `milanezCorrectedRoot` on branch
$(0, \mathrm{true})$ and yields a root of `milanezPoly 0 a₆ (a₃ / a₁) (a₄ / a₁)`. -/
theorem milanezLiteralCPow_eq_corrected_of_a₂_a₅_eq_zero {a₁ a₃ a₄ a₆ : ℂ} (ha₁ : a₁ ≠ 0)
    (huv :
      ((cardanoP a₁ 0 a₃ a₄ +
        Complex.sqrt ((cardanoP a₁ 0 a₃ a₄) ^ 2 + (cardanoQ a₁ 0 a₃) ^ 3)) ^ ((1 : ℂ) / 3)) *
      ((cardanoP a₁ 0 a₃ a₄ -
        Complex.sqrt ((cardanoP a₁ 0 a₃ a₄) ^ 2 + (cardanoQ a₁ 0 a₃) ^ 3)) ^ ((1 : ℂ) / 3)) =
      -cardanoQ a₁ 0 a₃) :
    milanezLiteralCPow a₁ 0 a₃ a₄ 0 a₆ =
      milanezCorrectedRoot a₁ 0 0 a₆
        ((cardanoP a₁ 0 a₃ a₄ +
          Complex.sqrt ((cardanoP a₁ 0 a₃ a₄) ^ 2 + (cardanoQ a₁ 0 a₃) ^ 3)) ^ ((1 : ℂ) / 3))
        ((cardanoP a₁ 0 a₃ a₄ -
          Complex.sqrt ((cardanoP a₁ 0 a₃ a₄) ^ 2 + (cardanoQ a₁ 0 a₃) ^ 3)) ^ ((1 : ℂ) / 3))
        0 true ∧
    (milanezPoly 0 a₆ (a₃ / a₁) (a₄ / a₁)).eval
      (milanezLiteralCPow a₁ 0 a₃ a₄ 0 a₆) = 0 := by
  have heq : milanezLiteralCPow a₁ 0 a₃ a₄ 0 a₆ =
      milanezCorrectedRoot a₁ 0 0 a₆
        ((cardanoP a₁ 0 a₃ a₄ +
          Complex.sqrt ((cardanoP a₁ 0 a₃ a₄) ^ 2 + (cardanoQ a₁ 0 a₃) ^ 3)) ^ ((1 : ℂ) / 3))
        ((cardanoP a₁ 0 a₃ a₄ -
          Complex.sqrt ((cardanoP a₁ 0 a₃ a₄) ^ 2 + (cardanoQ a₁ 0 a₃) ^ 3)) ^ ((1 : ℂ) / 3))
        0 true := by
    rw [milanezLiteralCPow_def, milanezCorrectedRoot_def, cardanoP_def]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, mul_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      zero_mul, zero_add, zero_sub, ↓reduceIte, sub_zero]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hc0 : (0 : ℂ) = 0 / a₁ := (zero_div a₁).symm
  calc (milanezPoly 0 a₆ (a₃ / a₁) (a₄ / a₁)).eval
        (milanezCorrectedRoot a₁ 0 0 a₆ _ _ 0 true)
      = (milanezPoly (0 / a₁) a₆ (a₃ / a₁) (a₄ / a₁)).eval
          (milanezCorrectedRoot a₁ 0 0 a₆ _ _ 0 true) := by rw [← hc0]
    _ = 0 := milanezCorrectedRoot_isRoot ha₁ (by ring)
          (complex_cpow_one_third_cube _) (complex_cpow_one_third_cube _) huv 0 true

end CardanoAndMilanezFormula

section WorkedExample

/-- The worked sextic polynomial $X^6 + 2 X^3 + 21 X^2 - 18 X + 51$ over $\mathbb{C}$. -/
@[expose] noncomputable def exampleSextic : ℂ[X] :=
  X ^ 6 + 2 * X ^ 3 + 21 * X ^ 2 - 18 * X + 51

/-- Definition of `exampleSextic`. -/
theorem exampleSextic_def :
    exampleSextic = X ^ 6 + 2 * X ^ 3 + 21 * X ^ 2 - 18 * X + 51 :=
  rfl

/-- Evaluation of `exampleSextic` at $z \in \mathbb{C}$. -/
@[simp]
theorem eval_exampleSextic (z : ℂ) :
    exampleSextic.eval z = z ^ 6 + 2 * z ^ 3 + 21 * z ^ 2 - 18 * z + 51 := by
  rw [exampleSextic_def]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]

/-- The worked sextic $X^6 + 2 X^3 + 21 X^2 - 18 X + 51$ satisfies Milanez's relation with
parameters $(a, b, c, d) = (0, 2, -3, 1)$. -/
theorem exampleSextic_hasMilanezRelation :
    HasMilanezRelation exampleSextic 0 2 (-3) 1 := by
  rw [hasMilanezRelation_iff, exampleSextic_def, milanezPoly_def]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_zero, map_one, map_ofNat]
  ring

/-- The fifth-degree resolvent $(X^2 + 2)(X^3 - 3 X + 1) = X^5 - X^3 + X^2 - 6 X + 2$
associated to the worked sextic example. -/
theorem exampleQuinticResolvent_eq :
    splittableQuinticFactor2 (0 : ℂ) 2 * splittableQuinticFactor3 (0 : ℂ) (-3) 1 =
      X ^ 5 - X ^ 3 + X ^ 2 - 6 * X + 2 := by
  rw [splittableQuinticFactor2_def, splittableQuinticFactor3_def]
  simp only [Polynomial.C_0, zero_mul, sub_zero, add_zero, map_neg, map_ofNat, map_one]
  ring

/-- Principal cube root $u_0 = \cos(2\pi/9) + i\sin(2\pi/9)$ of $-\frac{1}{2} + \sqrt{-3/4}$
for the cubic factor $X^3 - 3 X + 1$. -/
@[expose] noncomputable def exampleRadicalU : ℂ :=
  (Real.cos (2 * Real.pi / 9) : ℂ) + Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)

/-- Conjugate cube root $v_0 = \cos(2\pi/9) - i\sin(2\pi/9)$ of $-\frac{1}{2} - \sqrt{-3/4}$
for the cubic factor $X^3 - 3 X + 1$. -/
@[expose] noncomputable def exampleRadicalV : ℂ :=
  (Real.cos (2 * Real.pi / 9) : ℂ) - Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)

/-- The six radical roots of `exampleSextic` obtained from Milanez's formula with
$(a_1, a_2, a_3, a_4, a_5, a_6) = (1, 0, -3, 1, 0, 2)$. -/
@[expose] noncomputable def exampleRadicalRoot (m : Fin 3) (s : Bool) : ℂ :=
  milanezCorrectedRoot 1 0 0 2 exampleRadicalU exampleRadicalV m s

/-- The six trigonometric roots of `exampleSextic`:
$2\cos(2\pi/9) \pm i\sqrt{2}$, $-2\cos(\pi/9) \pm i\sqrt{2}$, and
$\cos(\pi/9) - \sqrt{3}\sin(\pi/9) \pm i\sqrt{2}$. -/
@[expose] noncomputable def exampleTrigRoot (k : Fin 6) : ℂ :=
  match k with
  | 0 => 2 * (Real.cos (2 * Real.pi / 9) : ℂ) + Complex.I * (Real.sqrt 2 : ℂ)
  | 1 => 2 * (Real.cos (2 * Real.pi / 9) : ℂ) - Complex.I * (Real.sqrt 2 : ℂ)
  | 2 => -2 * (Real.cos (Real.pi / 9) : ℂ) + Complex.I * (Real.sqrt 2 : ℂ)
  | 3 => -2 * (Real.cos (Real.pi / 9) : ℂ) - Complex.I * (Real.sqrt 2 : ℂ)
  | 4 => (Real.cos (Real.pi / 9) : ℂ) - (Real.sqrt 3 : ℂ) * (Real.sin (Real.pi / 9) : ℂ) +
      Complex.I * (Real.sqrt 2 : ℂ)
  | 5 => (Real.cos (Real.pi / 9) : ℂ) - (Real.sqrt 3 : ℂ) * (Real.sin (Real.pi / 9) : ℂ) -
      Complex.I * (Real.sqrt 2 : ℂ)

/-- Unfolding lemma for `exampleRadicalU`. -/
theorem exampleRadicalU_def :
    exampleRadicalU =
      (Real.cos (2 * Real.pi / 9) : ℂ) + Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ) :=
  rfl

/-- Unfolding lemma for `exampleRadicalV`. -/
theorem exampleRadicalV_def :
    exampleRadicalV =
      (Real.cos (2 * Real.pi / 9) : ℂ) - Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ) :=
  rfl

/-- Unfolding lemma for `exampleRadicalRoot`. -/
theorem exampleRadicalRoot_def (m : Fin 3) (s : Bool) :
    exampleRadicalRoot m s =
      milanezCorrectedRoot 1 0 0 2 exampleRadicalU exampleRadicalV m s :=
  rfl

/-- Unfolding lemma for `exampleTrigRoot 0`. -/
theorem exampleTrigRoot_0 :
    exampleTrigRoot 0 =
      2 * (Real.cos (2 * Real.pi / 9) : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) :=
  rfl

/-- Unfolding lemma for `exampleTrigRoot 1`. -/
theorem exampleTrigRoot_1 :
    exampleTrigRoot 1 =
      2 * (Real.cos (2 * Real.pi / 9) : ℂ) - Complex.I * (Real.sqrt 2 : ℂ) :=
  rfl

/-- Unfolding lemma for `exampleTrigRoot 2`. -/
theorem exampleTrigRoot_2 :
    exampleTrigRoot 2 =
      -2 * (Real.cos (Real.pi / 9) : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) :=
  rfl

/-- Unfolding lemma for `exampleTrigRoot 3`. -/
theorem exampleTrigRoot_3 :
    exampleTrigRoot 3 =
      -2 * (Real.cos (Real.pi / 9) : ℂ) - Complex.I * (Real.sqrt 2 : ℂ) :=
  rfl

/-- Unfolding lemma for `exampleTrigRoot 4`. -/
theorem exampleTrigRoot_4 :
    exampleTrigRoot 4 =
      (Real.cos (Real.pi / 9) : ℂ) - (Real.sqrt 3 : ℂ) * (Real.sin (Real.pi / 9) : ℂ) +
        Complex.I * (Real.sqrt 2 : ℂ) :=
  rfl

/-- Unfolding lemma for `exampleTrigRoot 5`. -/
theorem exampleTrigRoot_5 :
    exampleTrigRoot 5 =
      (Real.cos (Real.pi / 9) : ℂ) - (Real.sqrt 3 : ℂ) * (Real.sin (Real.pi / 9) : ℂ) -
        Complex.I * (Real.sqrt 2 : ℂ) :=
  rfl

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : 2 * Real.pi / 3 = Real.pi / 3 + Real.pi / 3 := by ring
  rw [h, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linarith

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi / 3 + Real.pi / 3 := by ring
  rw [h, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring

private lemma cos_three_mul (θ : ℝ) :
    Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by
  have h : 3 * θ = (θ + θ) + θ := by ring
  rw [h, Real.cos_add, Real.cos_add, Real.sin_add]
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq θ]
  calc (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ) * Real.cos θ -
        (Real.sin θ * Real.cos θ + Real.cos θ * Real.sin θ) * Real.sin θ
      = Real.cos θ ^ 3 - 3 * Real.cos θ * Real.sin θ ^ 2 := by ring
    _ = Real.cos θ ^ 3 - 3 * Real.cos θ * (1 - Real.cos θ ^ 2) := by rw [hsc]
    _ = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := by ring

private lemma sin_three_mul (θ : ℝ) :
    Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by
  have h : 3 * θ = (θ + θ) + θ := by ring
  rw [h, Real.sin_add, Real.sin_add, Real.cos_add]
  have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq θ]
  calc (Real.sin θ * Real.cos θ + Real.cos θ * Real.sin θ) * Real.cos θ +
        (Real.cos θ * Real.cos θ - Real.sin θ * Real.sin θ) * Real.sin θ
      = 3 * Real.sin θ * Real.cos θ ^ 2 - Real.sin θ ^ 3 := by ring
    _ = 3 * Real.sin θ * (1 - Real.sin θ ^ 2) - Real.sin θ ^ 3 := by rw [hcs]
    _ = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := by ring

private lemma complex_sqrt_neg_three_fourths :
    Complex.sqrt (-(3 / 4 : ℂ)) = Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
  have hw_sq : (Complex.I * ((Real.sqrt 3 : ℂ) / 2)) ^ 2 = -(3 / 4 : ℂ) := by
    have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    calc (Complex.I * ((Real.sqrt 3 : ℂ) / 2)) ^ 2
        = Complex.I ^ 2 * ((Real.sqrt 3 : ℂ)) ^ 2 / 4 := by ring
      _ = (-1) * 3 / 4 := by rw [Complex.I_sq, h3]
      _ = -(3 / 4 : ℂ) := by ring
  have hsq : Complex.sqrt (-(3 / 4 : ℂ)) ^ 2 = (Complex.I * ((Real.sqrt 3 : ℂ) / 2)) ^ 2 := by
    rw [Complex.sq_sqrt, hw_sq]
  rcases mul_eq_zero.mp (sub_eq_zero.mpr hsq |> fun h => by
      calc (Complex.sqrt (-(3 / 4 : ℂ)) - Complex.I * ((Real.sqrt 3 : ℂ) / 2)) *
            (Complex.sqrt (-(3 / 4 : ℂ)) + Complex.I * ((Real.sqrt 3 : ℂ) / 2))
          = Complex.sqrt (-(3 / 4 : ℂ)) ^ 2 -
              (Complex.I * ((Real.sqrt 3 : ℂ) / 2)) ^ 2 := by ring
        _ = 0 := h) with h1 | h2
  · exact sub_eq_zero.mp h1
  · exfalso
    have him_nonneg : 0 ≤ (Complex.sqrt (-(3 / 4 : ℂ))).im := by
      apply Complex.sqrt_im_nonneg
      norm_num
    have heq : Complex.sqrt (-(3 / 4 : ℂ)) = -(Complex.I * ((Real.sqrt 3 : ℂ) / 2)) :=
      eq_neg_of_add_eq_zero_left h2
    have him_val : (Complex.sqrt (-(3 / 4 : ℂ))).im = -(Real.sqrt 3 / 2) := by
      rw [heq]
      simp
    have hpos : 0 < Real.sqrt 3 / 2 := by positivity
    linarith

private lemma complex_sqrt_neg_eight_div_two :
    Complex.sqrt (-8 : ℂ) / 2 = Complex.I * (Real.sqrt 2 : ℂ) := by
  have hw_sq : (2 * Complex.I * (Real.sqrt 2 : ℂ)) ^ 2 = (-8 : ℂ) := by
    have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc (2 * Complex.I * (Real.sqrt 2 : ℂ)) ^ 2
        = 4 * Complex.I ^ 2 * ((Real.sqrt 2 : ℂ)) ^ 2 := by ring
      _ = 4 * (-1) * 2 := by rw [Complex.I_sq, h2]
      _ = (-8 : ℂ) := by ring
  have hsq : Complex.sqrt (-8 : ℂ) ^ 2 = (2 * Complex.I * (Real.sqrt 2 : ℂ)) ^ 2 := by
    rw [Complex.sq_sqrt, hw_sq]
  have hsqrt : Complex.sqrt (-8 : ℂ) = 2 * Complex.I * (Real.sqrt 2 : ℂ) := by
    rcases mul_eq_zero.mp (sub_eq_zero.mpr hsq |> fun h => by
        calc (Complex.sqrt (-8 : ℂ) - 2 * Complex.I * (Real.sqrt 2 : ℂ)) *
              (Complex.sqrt (-8 : ℂ) + 2 * Complex.I * (Real.sqrt 2 : ℂ))
            = Complex.sqrt (-8 : ℂ) ^ 2 - (2 * Complex.I * (Real.sqrt 2 : ℂ)) ^ 2 := by ring
          _ = 0 := h) with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have him_nonneg : 0 ≤ (Complex.sqrt (-8 : ℂ)).im := by
        apply Complex.sqrt_im_nonneg
        norm_num
      have heq : Complex.sqrt (-8 : ℂ) = -(2 * Complex.I * (Real.sqrt 2 : ℂ)) :=
        eq_neg_of_add_eq_zero_left h2
      have him_val : (Complex.sqrt (-8 : ℂ)).im = -(2 * Real.sqrt 2) := by
        rw [heq]
        simp
      have hpos : 0 < 2 * Real.sqrt 2 := by positivity
      linarith
  rw [hsqrt]
  ring

private lemma exampleRadicalU_cube :
    exampleRadicalU ^ 3 =
      cardanoP 1 0 (-3) 1 +
        Complex.sqrt ((cardanoP 1 0 (-3) 1) ^ 2 + (cardanoQ 1 0 (-3)) ^ 3) := by
  have hP : cardanoP 1 0 (-3) 1 = -(1 / 2 : ℂ) := by rw [cardanoP_def]; ring
  have hQ : cardanoQ 1 0 (-3) = -1 := by rw [cardanoQ_def]; ring
  rw [hP, hQ]
  have hdisc : (-(1 / 2 : ℂ)) ^ 2 + (-1 : ℂ) ^ 3 = -(3 / 4 : ℂ) := by ring
  rw [hdisc, complex_sqrt_neg_three_fourths, exampleRadicalU]
  have hcos : Real.cos (2 * Real.pi / 3) =
      4 * Real.cos (2 * Real.pi / 9) ^ 3 - 3 * Real.cos (2 * Real.pi / 9) := by
    have : 2 * Real.pi / 3 = 3 * (2 * Real.pi / 9) := by ring
    rw [this, cos_three_mul]
  have hsin : Real.sin (2 * Real.pi / 3) =
      3 * Real.sin (2 * Real.pi / 9) - 4 * Real.sin (2 * Real.pi / 9) ^ 3 := by
    have : 2 * Real.pi / 3 = 3 * (2 * Real.pi / 9) := by ring
    rw [this, sin_three_mul]
  rw [cos_two_pi_div_three] at hcos
  rw [sin_two_pi_div_three] at hsin
  have hcosC : 4 * (Real.cos (2 * Real.pi / 9) : ℂ) ^ 3 -
      3 * (Real.cos (2 * Real.pi / 9) : ℂ) = -(1 / 2 : ℂ) := by
    have h := congr_arg Complex.ofReal hcos.symm
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat] at h
    exact h
  have hsinC : 3 * (Real.sin (2 * Real.pi / 9) : ℂ) -
      4 * (Real.sin (2 * Real.pi / 9) : ℂ) ^ 3 = ((Real.sqrt 3 : ℂ) / 2) := by
    have h := congr_arg Complex.ofReal hsin.symm
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_ofNat] at h
    exact h
  calc ((Real.cos (2 * Real.pi / 9) : ℂ) + Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)) ^ 3
      = (4 * (Real.cos (2 * Real.pi / 9) : ℂ) ^ 3 -
          3 * (Real.cos (2 * Real.pi / 9) : ℂ)) +
        Complex.I * (3 * (Real.sin (2 * Real.pi / 9) : ℂ) -
          4 * (Real.sin (2 * Real.pi / 9) : ℂ) ^ 3) -
        3 * ((Real.cos (2 * Real.pi / 9) : ℂ) -
          Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)) *
          ((Real.cos (2 * Real.pi / 9) : ℂ) ^ 2 + (Real.sin (2 * Real.pi / 9) : ℂ) ^ 2 - 1) := by
        have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
        have hi3 : Complex.I ^ 3 = -Complex.I := by
          calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
            _ = -Complex.I := by rw [hi2]; ring
        calc ((Real.cos (2 * Real.pi / 9) : ℂ) + Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)) ^ 3
            = (Real.cos (2 * Real.pi / 9) : ℂ) ^ 3 +
              3 * (Real.cos (2 * Real.pi / 9) : ℂ) ^ 2 *
                (Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)) +
              3 * (Real.cos (2 * Real.pi / 9) : ℂ) *
                Complex.I ^ 2 * (Real.sin (2 * Real.pi / 9) : ℂ) ^ 2 +
              Complex.I ^ 3 * (Real.sin (2 * Real.pi / 9) : ℂ) ^ 3 := by ring
          _ = _ := by rw [hi2, hi3]; ring
    _ = -(1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
        have h1 : (Real.cos (2 * Real.pi / 9) : ℂ) ^ 2 +
            (Real.sin (2 * Real.pi / 9) : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq (2 * Real.pi / 9)
        rw [hcosC, hsinC, h1]
        ring

private lemma exampleRadicalV_cube :
    exampleRadicalV ^ 3 =
      cardanoP 1 0 (-3) 1 -
        Complex.sqrt ((cardanoP 1 0 (-3) 1) ^ 2 + (cardanoQ 1 0 (-3)) ^ 3) := by
  have hP : cardanoP 1 0 (-3) 1 = -(1 / 2 : ℂ) := by rw [cardanoP_def]; ring
  have hQ : cardanoQ 1 0 (-3) = -1 := by rw [cardanoQ_def]; ring
  rw [hP, hQ]
  have hdisc : (-(1 / 2 : ℂ)) ^ 2 + (-1 : ℂ) ^ 3 = -(3 / 4 : ℂ) := by ring
  rw [hdisc, complex_sqrt_neg_three_fourths, exampleRadicalV]
  have hcos : Real.cos (2 * Real.pi / 3) =
      4 * Real.cos (2 * Real.pi / 9) ^ 3 - 3 * Real.cos (2 * Real.pi / 9) := by
    have : 2 * Real.pi / 3 = 3 * (2 * Real.pi / 9) := by ring
    rw [this, cos_three_mul]
  have hsin : Real.sin (2 * Real.pi / 3) =
      3 * Real.sin (2 * Real.pi / 9) - 4 * Real.sin (2 * Real.pi / 9) ^ 3 := by
    have : 2 * Real.pi / 3 = 3 * (2 * Real.pi / 9) := by ring
    rw [this, sin_three_mul]
  rw [cos_two_pi_div_three] at hcos
  rw [sin_two_pi_div_three] at hsin
  have hcosC : 4 * (Real.cos (2 * Real.pi / 9) : ℂ) ^ 3 -
      3 * (Real.cos (2 * Real.pi / 9) : ℂ) = -(1 / 2 : ℂ) := by
    have h := congr_arg Complex.ofReal hcos.symm
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat] at h
    exact h
  have hsinC : 3 * (Real.sin (2 * Real.pi / 9) : ℂ) -
      4 * (Real.sin (2 * Real.pi / 9) : ℂ) ^ 3 = ((Real.sqrt 3 : ℂ) / 2) := by
    have h := congr_arg Complex.ofReal hsin.symm
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
      Complex.ofReal_ofNat] at h
    exact h
  calc ((Real.cos (2 * Real.pi / 9) : ℂ) - Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)) ^ 3
      = (4 * (Real.cos (2 * Real.pi / 9) : ℂ) ^ 3 -
          3 * (Real.cos (2 * Real.pi / 9) : ℂ)) -
        Complex.I * (3 * (Real.sin (2 * Real.pi / 9) : ℂ) -
          4 * (Real.sin (2 * Real.pi / 9) : ℂ) ^ 3) -
        3 * ((Real.cos (2 * Real.pi / 9) : ℂ) +
          Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)) *
          ((Real.cos (2 * Real.pi / 9) : ℂ) ^ 2 + (Real.sin (2 * Real.pi / 9) : ℂ) ^ 2 - 1) := by
        have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
        have hi3 : Complex.I ^ 3 = -Complex.I := by
          calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
            _ = -Complex.I := by rw [hi2]; ring
        calc ((Real.cos (2 * Real.pi / 9) : ℂ) - Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)) ^ 3
            = (Real.cos (2 * Real.pi / 9) : ℂ) ^ 3 -
              3 * (Real.cos (2 * Real.pi / 9) : ℂ) ^ 2 *
                (Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)) +
              3 * (Real.cos (2 * Real.pi / 9) : ℂ) *
                Complex.I ^ 2 * (Real.sin (2 * Real.pi / 9) : ℂ) ^ 2 -
              Complex.I ^ 3 * (Real.sin (2 * Real.pi / 9) : ℂ) ^ 3 := by ring
          _ = _ := by rw [hi2, hi3]; ring
    _ = -(1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 : ℂ) / 2) := by
        have h1 : (Real.cos (2 * Real.pi / 9) : ℂ) ^ 2 +
            (Real.sin (2 * Real.pi / 9) : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq (2 * Real.pi / 9)
        rw [hcosC, hsinC, h1]
        ring

private lemma exampleRadicalUV_mul :
    exampleRadicalU * exampleRadicalV = -cardanoQ 1 0 (-3) := by
  have hQ : -cardanoQ 1 0 (-3) = 1 := by rw [cardanoQ_def]; ring
  rw [hQ, exampleRadicalU, exampleRadicalV]
  have h1 : (Real.cos (2 * Real.pi / 9) : ℂ) ^ 2 + (Real.sin (2 * Real.pi / 9) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (2 * Real.pi / 9)
  calc ((Real.cos (2 * Real.pi / 9) : ℂ) + Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)) *
        ((Real.cos (2 * Real.pi / 9) : ℂ) - Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ))
      = (Real.cos (2 * Real.pi / 9) : ℂ) ^ 2 -
          Complex.I ^ 2 * (Real.sin (2 * Real.pi / 9) : ℂ) ^ 2 := by ring
    _ = (Real.cos (2 * Real.pi / 9) : ℂ) ^ 2 + (Real.sin (2 * Real.pi / 9) : ℂ) ^ 2 := by
        rw [Complex.I_sq]; ring
    _ = 1 := h1

/-- All six radical roots `exampleRadicalRoot m s` ($m \in \{0, 1, 2\}$,
$s \in \{\mathrm{true}, \mathrm{false}\}$) satisfy
`exampleSextic.eval (exampleRadicalRoot m s) = 0`. -/
theorem exampleRadicalRoot_isRoot (m : Fin 3) (s : Bool) :
    exampleSextic.eval (exampleRadicalRoot m s) = 0 := by
  have hrel := exampleSextic_hasMilanezRelation
  rw [hasMilanezRelation_iff] at hrel
  rw [hrel, exampleRadicalRoot]
  have h0 : (0 : ℂ) / 1 = 0 := zero_div 1
  have h3 : (-3 : ℂ) / 1 = -3 := div_one (-3)
  have h1 : (1 : ℂ) / 1 = 1 := div_one 1
  calc (milanezPoly 0 2 (-3) 1).eval
        (milanezCorrectedRoot 1 0 0 2 exampleRadicalU exampleRadicalV m s)
      = (milanezPoly ((0 : ℂ) / 1) 2 ((-3 : ℂ) / 1) ((1 : ℂ) / 1)).eval
          (milanezCorrectedRoot 1 0 0 2 exampleRadicalU exampleRadicalV m s) := by
        rw [h0, h3, h1]
    _ = 0 :=
        milanezCorrectedRoot_isRoot one_ne_zero (by ring)
          exampleRadicalU_cube exampleRadicalV_cube exampleRadicalUV_mul m s

private lemma cos_two_pi_div_nine_complex :
    (Real.cos (2 * Real.pi / 9) : ℂ) =
      (1 / 2 : ℂ) * (Real.cos (Real.pi / 9) : ℂ) +
        ((Real.sqrt 3 : ℂ) / 2) * (Real.sin (Real.pi / 9) : ℂ) := by
  have hcos_sub : Real.cos (2 * Real.pi / 9) =
      (1 / 2) * Real.cos (Real.pi / 9) + (Real.sqrt 3 / 2) * Real.sin (Real.pi / 9) := by
    have h : 2 * Real.pi / 9 = Real.pi / 3 - Real.pi / 9 := by ring
    rw [h, Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h := congr_arg Complex.ofReal hcos_sub
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] at h
  exact h

private lemma sin_two_pi_div_nine_complex :
    (Real.sin (2 * Real.pi / 9) : ℂ) =
      ((Real.sqrt 3 : ℂ) / 2) * (Real.cos (Real.pi / 9) : ℂ) -
        (1 / 2 : ℂ) * (Real.sin (Real.pi / 9) : ℂ) := by
  have hsin_sub : Real.sin (2 * Real.pi / 9) =
      (Real.sqrt 3 / 2) * Real.cos (Real.pi / 9) - (1 / 2) * Real.sin (Real.pi / 9) := by
    have h : 2 * Real.pi / 9 = Real.pi / 3 - Real.pi / 9 := by ring
    rw [h, Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h := congr_arg Complex.ofReal hsin_sub
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] at h
  exact h

private lemma trig_branch1_eq :
    omega * exampleRadicalU + omega ^ 2 * exampleRadicalV =
      -2 * (Real.cos (Real.pi / 9) : ℂ) := by
  rw [omega_sq, omega_def, exampleRadicalU, exampleRadicalV]
  have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
          ((Real.cos (2 * Real.pi / 9) : ℂ) + Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)) +
        ((-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
          ((Real.cos (2 * Real.pi / 9) : ℂ) - Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ))
      = -(Real.cos (2 * Real.pi / 9) : ℂ) +
          Complex.I ^ 2 * (Real.sqrt 3 : ℂ) * (Real.sin (2 * Real.pi / 9) : ℂ) := by ring
    _ = -(Real.cos (2 * Real.pi / 9) : ℂ) -
          (Real.sqrt 3 : ℂ) * (Real.sin (2 * Real.pi / 9) : ℂ) := by rw [Complex.I_sq]; ring
    _ = -2 * (Real.cos (Real.pi / 9) : ℂ) := by
        rw [cos_two_pi_div_nine_complex, sin_two_pi_div_nine_complex]
        linear_combination -(1 / 2 : ℂ) * (Real.cos (Real.pi / 9) : ℂ) * h3

private lemma trig_branch2_eq :
    omega ^ 2 * exampleRadicalU + omega * exampleRadicalV =
      (Real.cos (Real.pi / 9) : ℂ) - (Real.sqrt 3 : ℂ) * (Real.sin (Real.pi / 9) : ℂ) := by
  rw [omega_sq, omega_def, exampleRadicalU, exampleRadicalV]
  have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc ((-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
          ((Real.cos (2 * Real.pi / 9) : ℂ) + Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ)) +
        ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) *
          ((Real.cos (2 * Real.pi / 9) : ℂ) - Complex.I * (Real.sin (2 * Real.pi / 9) : ℂ))
      = -(Real.cos (2 * Real.pi / 9) : ℂ) -
          Complex.I ^ 2 * (Real.sqrt 3 : ℂ) * (Real.sin (2 * Real.pi / 9) : ℂ) := by ring
    _ = -(Real.cos (2 * Real.pi / 9) : ℂ) +
          (Real.sqrt 3 : ℂ) * (Real.sin (2 * Real.pi / 9) : ℂ) := by rw [Complex.I_sq]; ring
    _ = (Real.cos (Real.pi / 9) : ℂ) - (Real.sqrt 3 : ℂ) * (Real.sin (Real.pi / 9) : ℂ) := by
        rw [cos_two_pi_div_nine_complex, sin_two_pi_div_nine_complex]
        linear_combination (1 / 2 : ℂ) * (Real.cos (Real.pi / 9) : ℂ) * h3

/-- Explicit identification of the six radical roots `exampleRadicalRoot m s` with the six
trigonometric roots `exampleTrigRoot k`. -/
theorem exampleRadicalRoot_eq_exampleTrigRoot :
    exampleRadicalRoot 0 true = exampleTrigRoot 0 ∧
    exampleRadicalRoot 0 false = exampleTrigRoot 1 ∧
    exampleRadicalRoot 1 true = exampleTrigRoot 2 ∧
    exampleRadicalRoot 1 false = exampleTrigRoot 3 ∧
    exampleRadicalRoot 2 true = exampleTrigRoot 4 ∧
    exampleRadicalRoot 2 false = exampleTrigRoot 5 := by
  have hquad_pos :
      (-(0 : ℂ) + (if true then (1 : ℂ) else -1) * Complex.sqrt (0 ^ 2 - 4 * 2)) / 2 =
        Complex.I * (Real.sqrt 2 : ℂ) := by
    have h1 : (0 : ℂ) ^ 2 - 4 * 2 = -8 := by ring
    simp only [↓reduceIte, neg_zero, zero_add, one_mul, h1, complex_sqrt_neg_eight_div_two]
  have hquad_neg :
      (-(0 : ℂ) + (if false then (1 : ℂ) else -1) * Complex.sqrt (0 ^ 2 - 4 * 2)) / 2 =
        -(Complex.I * (Real.sqrt 2 : ℂ)) := by
    have h1 : (0 : ℂ) ^ 2 - 4 * 2 = -8 := by ring
    simp only [Bool.false_eq_true, ↓reduceIte, neg_zero, zero_add, h1]
    calc (-1 * Complex.sqrt (-8 : ℂ)) / 2 = -(Complex.sqrt (-8 : ℂ) / 2) := by ring
      _ = -(Complex.I * (Real.sqrt 2 : ℂ)) := by rw [complex_sqrt_neg_eight_div_two]
  have hω4 : omega ^ 4 = omega := by
    calc omega ^ 4 = omega ^ 3 * omega := by ring
      _ = 1 * omega := by rw [omega_cube]
      _ = omega := one_mul omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exampleRadicalRoot, milanezCorrectedRoot_def, hquad_pos]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, mul_zero,
      zero_div, sub_zero]
    rw [exampleRadicalU, exampleRadicalV, exampleTrigRoot]
    ring
  · rw [exampleRadicalRoot, milanezCorrectedRoot_def, hquad_neg]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul, mul_zero,
      zero_div, sub_zero]
    rw [exampleRadicalU, exampleRadicalV, exampleTrigRoot]
    ring
  · rw [exampleRadicalRoot, milanezCorrectedRoot_def, hquad_pos]
    simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, pow_one, mul_one, zero_div, sub_zero]
    rw [trig_branch1_eq, exampleTrigRoot]
  · rw [exampleRadicalRoot, milanezCorrectedRoot_def, hquad_neg]
    simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, pow_one, mul_one, zero_div, sub_zero]
    rw [trig_branch1_eq, exampleTrigRoot]
    ring
  · rw [exampleRadicalRoot, milanezCorrectedRoot_def, hquad_pos]
    simp only [Fin.coe_ofNat_eq_mod, show (2 : ℕ) % 3 = 2 by decide,
      show 2 * 2 = 4 by decide, zero_div, sub_zero]
    rw [hω4, trig_branch2_eq, exampleTrigRoot]
  · rw [exampleRadicalRoot, milanezCorrectedRoot_def, hquad_neg]
    simp only [Fin.coe_ofNat_eq_mod, show (2 : ℕ) % 3 = 2 by decide,
      show 2 * 2 = 4 by decide, zero_div, sub_zero]
    rw [hω4, trig_branch2_eq, exampleTrigRoot]
    ring

/-- Every trigonometric root `exampleTrigRoot k` ($k \in \{0, \dots, 5\}$) satisfies
`exampleSextic.eval (exampleTrigRoot k) = 0`. -/
theorem exampleTrigRoot_isRoot (k : Fin 6) :
    exampleSextic.eval (exampleTrigRoot k) = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := exampleRadicalRoot_eq_exampleTrigRoot
  fin_cases k
  · change exampleSextic.eval (exampleTrigRoot 0) = 0
    rw [← h0]; exact exampleRadicalRoot_isRoot 0 true
  · change exampleSextic.eval (exampleTrigRoot 1) = 0
    rw [← h1]; exact exampleRadicalRoot_isRoot 0 false
  · change exampleSextic.eval (exampleTrigRoot 2) = 0
    rw [← h2]; exact exampleRadicalRoot_isRoot 1 true
  · change exampleSextic.eval (exampleTrigRoot 3) = 0
    rw [← h3]; exact exampleRadicalRoot_isRoot 1 false
  · change exampleSextic.eval (exampleTrigRoot 4) = 0
    rw [← h4]; exact exampleRadicalRoot_isRoot 2 true
  · change exampleSextic.eval (exampleTrigRoot 5) = 0
    rw [← h5]; exact exampleRadicalRoot_isRoot 2 false

/-- Complete linear factorization of `exampleSextic` over $\mathbb{C}$ into its six
trigonometric roots. -/
theorem exampleSextic_eq_prod_trigRoots :
    exampleSextic =
      (X - Polynomial.C (exampleTrigRoot 0)) * (X - Polynomial.C (exampleTrigRoot 1)) *
      (X - Polynomial.C (exampleTrigRoot 2)) * (X - Polynomial.C (exampleTrigRoot 3)) *
      (X - Polynomial.C (exampleTrigRoot 4)) * (X - Polynomial.C (exampleTrigRoot 5)) := by
  have hrel := exampleSextic_hasMilanezRelation
  rw [hasMilanezRelation_iff] at hrel
  rw [hrel]
  have hq : splittableQuinticFactor2 (0 : ℂ) 2 =
      (X - Polynomial.C (Complex.I * (Real.sqrt 2 : ℂ))) *
      (X - Polynomial.C (-(Complex.I * (Real.sqrt 2 : ℂ)))) := by
    rw [splittableQuinticFactor2_def]
    have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    simp only [Polynomial.C_0, zero_mul, sub_zero, map_neg, map_mul, map_ofNat]
    calc X ^ 2 + 2
        = X ^ 2 - Polynomial.C Complex.I ^ 2 * Polynomial.C (Real.sqrt 2 : ℂ) ^ 2 := by
          rw [← Polynomial.C_pow, ← Polynomial.C_pow, Complex.I_sq, h2]
          simp only [map_neg, map_one, map_ofNat]
          ring
      _ = (X - Polynomial.C Complex.I * Polynomial.C (Real.sqrt 2 : ℂ)) *
          (X - -(Polynomial.C Complex.I * Polynomial.C (Real.sqrt 2 : ℂ))) := by ring
  let r₁ : ℂ := 2 * (Real.cos (2 * Real.pi / 9) : ℂ)
  let r₂ : ℂ := -2 * (Real.cos (Real.pi / 9) : ℂ)
  let r₃ : ℂ := (Real.cos (Real.pi / 9) : ℂ) -
    (Real.sqrt 3 : ℂ) * (Real.sin (Real.pi / 9) : ℂ)
  have hc : splittableQuinticFactor3 (0 : ℂ) (-3) 1 =
      (X - Polynomial.C r₁) * (X - Polynomial.C r₂) * (X - Polynomial.C r₃) := by
    have h3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hsc : (Real.cos (Real.pi / 9) : ℂ) ^ 2 + (Real.sin (Real.pi / 9) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / 9)
    have hcos3 : Real.cos (Real.pi / 3) =
        4 * Real.cos (Real.pi / 9) ^ 3 - 3 * Real.cos (Real.pi / 9) := by
      have h : Real.pi / 3 = 3 * (Real.pi / 9) := by ring
      rw [h, cos_three_mul]
    rw [Real.cos_pi_div_three] at hcos3
    have hcos3C : 4 * (Real.cos (Real.pi / 9) : ℂ) ^ 3 -
        3 * (Real.cos (Real.pi / 9) : ℂ) = (1 / 2 : ℂ) := by
      have h := congr_arg Complex.ofReal hcos3.symm
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat] at h
      exact h
    have hsum : r₁ + r₂ + r₃ = 0 := by
      dsimp only [r₁, r₂, r₃]
      rw [cos_two_pi_div_nine_complex]
      ring
    have hpair : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = -3 := by
      dsimp only [r₁, r₂, r₃]
      rw [cos_two_pi_div_nine_complex]
      calc (2 * ((1 / 2 : ℂ) * (Real.cos (Real.pi / 9) : ℂ) +
              ((Real.sqrt 3 : ℂ) / 2) * (Real.sin (Real.pi / 9) : ℂ))) *
            (-2 * (Real.cos (Real.pi / 9) : ℂ)) +
          (2 * ((1 / 2 : ℂ) * (Real.cos (Real.pi / 9) : ℂ) +
              ((Real.sqrt 3 : ℂ) / 2) * (Real.sin (Real.pi / 9) : ℂ))) *
            ((Real.cos (Real.pi / 9) : ℂ) -
              (Real.sqrt 3 : ℂ) * (Real.sin (Real.pi / 9) : ℂ)) +
          (-2 * (Real.cos (Real.pi / 9) : ℂ)) *
            ((Real.cos (Real.pi / 9) : ℂ) -
              (Real.sqrt 3 : ℂ) * (Real.sin (Real.pi / 9) : ℂ))
          = -3 * ((Real.cos (Real.pi / 9) : ℂ) ^ 2 +
              (Real.sin (Real.pi / 9) : ℂ) ^ 2) := by
            linear_combination -(Real.sin (Real.pi / 9) : ℂ) ^ 2 * h3
        _ = -3 := by rw [hsc]; ring
    have hprod : -(r₁ * r₂ * r₃) = 1 := by
      dsimp only [r₁, r₂, r₃]
      rw [cos_two_pi_div_nine_complex]
      linear_combination 2 * hcos3C -
        (2 * (Real.cos (Real.pi / 9) : ℂ) * (Real.sin (Real.pi / 9) : ℂ) ^ 2) * h3 -
        6 * (Real.cos (Real.pi / 9) : ℂ) * hsc
    rw [splittableQuinticFactor3_def]
    calc X ^ 3 + Polynomial.C (0 : ℂ) * X ^ 2 + Polynomial.C (-3 : ℂ) * X + Polynomial.C 1
        = X ^ 3 + Polynomial.C (-(r₁ + r₂ + r₃)) * X ^ 2 +
            Polynomial.C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X +
            Polynomial.C (-(r₁ * r₂ * r₃)) := by
          rw [hsum, hpair, hprod, neg_zero]
      _ = (X - Polynomial.C r₁) * (X - Polynomial.C r₂) * (X - Polynomial.C r₃) := by
          simp only [map_add, map_neg, map_mul]
          ring
  rw [milanezPoly_eq_crossSumSextic hq hc, crossSumSextic_def]
  have ht0 : Complex.I * (Real.sqrt 2 : ℂ) + r₁ = exampleTrigRoot 0 := by
    dsimp only [r₁]; rw [exampleTrigRoot]; ring
  have ht2 : Complex.I * (Real.sqrt 2 : ℂ) + r₂ = exampleTrigRoot 2 := by
    dsimp only [r₂]; rw [exampleTrigRoot]; ring
  have ht4 : Complex.I * (Real.sqrt 2 : ℂ) + r₃ = exampleTrigRoot 4 := by
    dsimp only [r₃]; rw [exampleTrigRoot]; ring
  have ht1 : -(Complex.I * (Real.sqrt 2 : ℂ)) + r₁ = exampleTrigRoot 1 := by
    dsimp only [r₁]; rw [exampleTrigRoot]; ring
  have ht3 : -(Complex.I * (Real.sqrt 2 : ℂ)) + r₂ = exampleTrigRoot 3 := by
    dsimp only [r₂]; rw [exampleTrigRoot]; ring
  have ht5 : -(Complex.I * (Real.sqrt 2 : ℂ)) + r₃ = exampleTrigRoot 5 := by
    dsimp only [r₃]; rw [exampleTrigRoot]; ring
  rw [ht0, ht2, ht4, ht1, ht3, ht5]
  ring

end WorkedExample

end Papers.arxiv_2101_02025

end
