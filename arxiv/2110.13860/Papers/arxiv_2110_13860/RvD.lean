module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoko Sasaki, Shun Takagi, Kouichi Takemura, "q-Heun equation and initial-value space of
q-Painlevé equation", arXiv:2110.13860 (v1), https://arxiv.org/abs/2110.13860. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Degenerated Ruijsenaars–van Diejen Operator and the $q$-Painlevé $E^{(1)}_8$ Equation

Formalization of the algebraic degenerated Ruijsenaars–van Diejen $q$-difference operator over a
field and its equivalence over `ℂ` to the firstly degenerated Ruijsenaars–van Diejen operator
$\tilde{A}^{\langle 1 \rangle}(h; z)$ under $x = \exp(2\pi i z)$, $q^{1/2} = \exp(-\pi a_-)$,
$v_n = \exp(2\pi i \tilde{h}_n)$.

## Main declarations

- **Algebraic operator over `[Field K]`**: `rvdAlgCoeffMinus`, `rvdAlgCoeffPlus`,
  `rvdAlgCoeffZero`, `rvdAlgOp` (with `_def` unfolding lemmas).
- **Analytic operator over `ℂ`**: `rvdCoeffV`, `rvdCoeffW`, `rvdCoeffU`, `rvdOp` (with `_def`
  unfolding lemmas).
- **Shift identities and coefficient matching**: `shift_exp_sub`, `shift_exp_add`,
  `rvdCoeffV_eq_rvdAlgCoeffMinus`, `rvdCoeffW_eq_rvdAlgCoeffPlus`,
  `rvdCoeffU_eq_rvdAlgCoeffZero`.
- **Operator equivalence and non-vacuity check**: `rvdOp_eq_rvdAlgOp`,
  `rvdOp_eigen_iff_rvdAlgOp_eigen`, `rvd_sample_denominators_ne_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.13860v1`):
- `\label{eq:B0eq}` (lines 829–840): `rvdAlgCoeffMinus`, `rvdAlgCoeffPlus`, `rvdAlgCoeffZero`,
  `rvdAlgOp`.
- Degenerated operator $\tilde{A}^{\langle 1 \rangle}(h; z)$ (lines 842–855): `rvdCoeffV`,
  `rvdCoeffW`, `rvdCoeffU`, `rvdOp`.
- Exponential transformation and eigenvalue equivalence (lines 856–862): `shift_exp_sub`,
  `shift_exp_add`, `rvdCoeffV_eq_rvdAlgCoeffMinus`, `rvdCoeffW_eq_rvdAlgCoeffPlus`,
  `rvdCoeffU_eq_rvdAlgCoeffZero`, `rvdOp_eq_rvdAlgOp`, `rvdOp_eigen_iff_rvdAlgOp_eigen`.

All declarations are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_13860.RvD

section Algebraic

/-- Minus-shift coefficient of the algebraic degenerated Ruijsenaars–van Diejen operator over a
field `K`, parameterized by `qHalf = q^{1/2}`, `v : Fin 8 → K`, and spectral variable `x`. -/
@[expose] def rvdAlgCoeffMinus {K : Type*} [Field K] (qHalf : K) (v : Fin 8 → K) (x : K) : K :=
  (∏ j : Fin 8, (x - qHalf * v j)) /
    (qHalf ^ 2 * x ^ 2 * (x ^ 2 - 1) * (x ^ 2 - qHalf ^ 2))

/-- Definitional unfolding of `rvdAlgCoeffMinus`. -/
theorem rvdAlgCoeffMinus_def {K : Type*} [Field K] (qHalf : K) (v : Fin 8 → K) (x : K) :
    rvdAlgCoeffMinus qHalf v x = (∏ j : Fin 8, (x - qHalf * v j)) /
      (qHalf ^ 2 * x ^ 2 * (x ^ 2 - 1) * (x ^ 2 - qHalf ^ 2)) := rfl

/-- Plus-shift coefficient of the algebraic degenerated Ruijsenaars–van Diejen operator over a
field `K`, parameterized by `qHalf = q^{1/2}`, `v : Fin 8 → K`, and spectral variable `x`. -/
@[expose] def rvdAlgCoeffPlus {K : Type*} [Field K] (qHalf : K) (v : Fin 8 → K) (x : K) : K :=
  (∏ j : Fin 8, (qHalf * v j * x - 1)) /
    (qHalf ^ 2 * x ^ 2 * (x ^ 2 - 1) * (qHalf ^ 2 * x ^ 2 - 1))

/-- Definitional unfolding of `rvdAlgCoeffPlus`. -/
theorem rvdAlgCoeffPlus_def {K : Type*} [Field K] (qHalf : K) (v : Fin 8 → K) (x : K) :
    rvdAlgCoeffPlus qHalf v x = (∏ j : Fin 8, (qHalf * v j * x - 1)) /
      (qHalf ^ 2 * x ^ 2 * (x ^ 2 - 1) * (qHalf ^ 2 * x ^ 2 - 1)) := rfl

/-- Zero-shift potential term of the algebraic degenerated Ruijsenaars–van Diejen operator over a
field `K`, with `vProdHalf` representing a chosen square root `(∏ j, v j)^{1/2}`. -/
@[expose] def rvdAlgCoeffZero {K : Type*} [Field K] (qHalf : K) (v : Fin 8 → K) (vProdHalf : K)
    (x : K) : K :=
  (-qHalf * x) / (2 * (x - qHalf⁻¹) * (x - qHalf)) * (∏ j : Fin 8, (1 - v j)) +
    (qHalf * x) / (2 * (x + qHalf⁻¹) * (x + qHalf)) * (∏ j : Fin 8, (1 + v j)) -
    vProdHalf * ((qHalf ^ 2 + 1) * (x ^ 2 + x⁻¹ ^ 2) -
      qHalf * (x + x⁻¹) * (∑ j : Fin 8, (v j + (v j)⁻¹)))

/-- Definitional unfolding of `rvdAlgCoeffZero`. -/
theorem rvdAlgCoeffZero_def {K : Type*} [Field K] (qHalf : K) (v : Fin 8 → K) (vProdHalf : K)
    (x : K) : rvdAlgCoeffZero qHalf v vProdHalf x =
      (-qHalf * x) / (2 * (x - qHalf⁻¹) * (x - qHalf)) * (∏ j : Fin 8, (1 - v j)) +
        (qHalf * x) / (2 * (x + qHalf⁻¹) * (x + qHalf)) * (∏ j : Fin 8, (1 + v j)) -
        vProdHalf * ((qHalf ^ 2 + 1) * (x ^ 2 + x⁻¹ ^ 2) -
          qHalf * (x + x⁻¹) * (∑ j : Fin 8, (v j + (v j)⁻¹))) := rfl

/-- The algebraic degenerated Ruijsenaars–van Diejen $q$-difference operator acting on `u : K → K`
at `x : K`, with shift parameter `q = qHalf ^ 2`. -/
@[expose] def rvdAlgOp {K : Type*} [Field K] (qHalf : K) (v : Fin 8 → K) (vProdHalf : K)
    (u : K → K) (x : K) : K :=
  rvdAlgCoeffMinus qHalf v x * u (x / qHalf ^ 2) +
    rvdAlgCoeffPlus qHalf v x * u (qHalf ^ 2 * x) + rvdAlgCoeffZero qHalf v vProdHalf x * u x

/-- Definitional unfolding of `rvdAlgOp`. -/
theorem rvdAlgOp_def {K : Type*} [Field K] (qHalf : K) (v : Fin 8 → K) (vProdHalf : K)
    (u : K → K) (x : K) : rvdAlgOp qHalf v vProdHalf u x =
      rvdAlgCoeffMinus qHalf v x * u (x / qHalf ^ 2) +
        rvdAlgCoeffPlus qHalf v x * u (qHalf ^ 2 * x) +
        rvdAlgCoeffZero qHalf v vProdHalf x * u x := rfl

end Algebraic

section Analytic

/-- Backward-shift coefficient `V` of the firstly degenerated Ruijsenaars–van Diejen difference
operator over `ℂ`. -/
@[expose] noncomputable def rvdCoeffV (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (z : ℂ) : ℂ :=
  (∏ n : Fin 8, (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
    Complex.exp (2 * Real.pi * Complex.I * hTilde n) * Complex.exp (-Real.pi * aMinus))) /
  (Complex.exp (-2 * Real.pi * aMinus) * Complex.exp (-4 * Real.pi * Complex.I * z) *
    (1 - Complex.exp (-4 * Real.pi * Complex.I * z)) *
    (1 - Complex.exp (-4 * Real.pi * Complex.I * z) * Complex.exp (-2 * Real.pi * aMinus)))

/-- Definitional unfolding of `rvdCoeffV`. -/
theorem rvdCoeffV_def (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (z : ℂ) :
    rvdCoeffV aMinus hTilde z =
      (∏ n : Fin 8, (1 - Complex.exp (-2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * hTilde n) * Complex.exp (-Real.pi * aMinus))) /
      (Complex.exp (-2 * Real.pi * aMinus) * Complex.exp (-4 * Real.pi * Complex.I * z) *
        (1 - Complex.exp (-4 * Real.pi * Complex.I * z)) *
        (1 - Complex.exp (-4 * Real.pi * Complex.I * z) *
          Complex.exp (-2 * Real.pi * aMinus))) := rfl

/-- Forward-shift coefficient `W` of the firstly degenerated Ruijsenaars–van Diejen difference
operator over `ℂ`. -/
@[expose] noncomputable def rvdCoeffW (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (z : ℂ) : ℂ :=
  (∏ n : Fin 8, (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
    Complex.exp (2 * Real.pi * Complex.I * hTilde n) * Complex.exp (-Real.pi * aMinus))) /
  (Complex.exp (-2 * Real.pi * aMinus) * Complex.exp (4 * Real.pi * Complex.I * z) *
    (1 - Complex.exp (4 * Real.pi * Complex.I * z)) *
    (1 - Complex.exp (4 * Real.pi * Complex.I * z) * Complex.exp (-2 * Real.pi * aMinus)))

/-- Definitional unfolding of `rvdCoeffW`. -/
theorem rvdCoeffW_def (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (z : ℂ) :
    rvdCoeffW aMinus hTilde z =
      (∏ n : Fin 8, (1 - Complex.exp (2 * Real.pi * Complex.I * z) *
        Complex.exp (2 * Real.pi * Complex.I * hTilde n) * Complex.exp (-Real.pi * aMinus))) /
      (Complex.exp (-2 * Real.pi * aMinus) * Complex.exp (4 * Real.pi * Complex.I * z) *
        (1 - Complex.exp (4 * Real.pi * Complex.I * z)) *
        (1 - Complex.exp (4 * Real.pi * Complex.I * z) *
          Complex.exp (-2 * Real.pi * aMinus))) := rfl

/-- Potential term `U` of the firstly degenerated Ruijsenaars–van Diejen difference operator over
`ℂ`. -/
@[expose] noncomputable def rvdCoeffU (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (z : ℂ) : ℂ :=
  (∏ n : Fin 8, (Complex.exp (2 * Real.pi * Complex.I * hTilde n) - 1)) /
    (2 * (1 - Complex.exp (2 * Real.pi * Complex.I * z) * Complex.exp (Real.pi * aMinus)) *
      (1 - Complex.exp (-2 * Real.pi * Complex.I * z) * Complex.exp (Real.pi * aMinus))) +
  (∏ n : Fin 8, (Complex.exp (2 * Real.pi * Complex.I * hTilde n) + 1)) /
    (2 * (1 + Complex.exp (2 * Real.pi * Complex.I * z) * Complex.exp (Real.pi * aMinus)) *
      (1 + Complex.exp (-2 * Real.pi * Complex.I * z) * Complex.exp (Real.pi * aMinus))) +
  Complex.exp (-Real.pi * aMinus) *
    (∏ n : Fin 8, Complex.exp (Real.pi * Complex.I * hTilde n)) *
    ((Complex.exp (2 * Real.pi * Complex.I * z) + Complex.exp (-2 * Real.pi * Complex.I * z)) *
      (∑ n : Fin 8, (Complex.exp (2 * Real.pi * Complex.I * hTilde n) +
        Complex.exp (-2 * Real.pi * Complex.I * hTilde n))) -
      (Complex.exp (Real.pi * aMinus) + Complex.exp (-Real.pi * aMinus)) *
      (Complex.exp (4 * Real.pi * Complex.I * z) +
        Complex.exp (-4 * Real.pi * Complex.I * z)))

/-- Definitional unfolding of `rvdCoeffU`. -/
theorem rvdCoeffU_def (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (z : ℂ) : rvdCoeffU aMinus hTilde z =
    (∏ n : Fin 8, (Complex.exp (2 * Real.pi * Complex.I * hTilde n) - 1)) /
      (2 * (1 - Complex.exp (2 * Real.pi * Complex.I * z) * Complex.exp (Real.pi * aMinus)) *
        (1 - Complex.exp (-2 * Real.pi * Complex.I * z) * Complex.exp (Real.pi * aMinus))) +
    (∏ n : Fin 8, (Complex.exp (2 * Real.pi * Complex.I * hTilde n) + 1)) /
      (2 * (1 + Complex.exp (2 * Real.pi * Complex.I * z) * Complex.exp (Real.pi * aMinus)) *
        (1 + Complex.exp (-2 * Real.pi * Complex.I * z) * Complex.exp (Real.pi * aMinus))) +
    Complex.exp (-Real.pi * aMinus) *
      (∏ n : Fin 8, Complex.exp (Real.pi * Complex.I * hTilde n)) *
      ((Complex.exp (2 * Real.pi * Complex.I * z) + Complex.exp (-2 * Real.pi * Complex.I * z)) *
        (∑ n : Fin 8, (Complex.exp (2 * Real.pi * Complex.I * hTilde n) +
          Complex.exp (-2 * Real.pi * Complex.I * hTilde n))) -
        (Complex.exp (Real.pi * aMinus) + Complex.exp (-Real.pi * aMinus)) *
        (Complex.exp (4 * Real.pi * Complex.I * z) +
          Complex.exp (-4 * Real.pi * Complex.I * z))) := rfl

/-- The firstly degenerated Ruijsenaars–van Diejen difference operator acting on `f : ℂ → ℂ` at
`z : ℂ`. -/
@[expose] noncomputable def rvdOp (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  rvdCoeffV aMinus hTilde z * f (z - Complex.I * aMinus) +
    rvdCoeffW aMinus hTilde z * f (z + Complex.I * aMinus) + rvdCoeffU aMinus hTilde z * f z

/-- Definitional unfolding of `rvdOp`. -/
theorem rvdOp_def (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    rvdOp aMinus hTilde f z = rvdCoeffV aMinus hTilde z * f (z - Complex.I * aMinus) +
      rvdCoeffW aMinus hTilde z * f (z + Complex.I * aMinus) +
      rvdCoeffU aMinus hTilde z * f z := rfl

end Analytic

section Equivalence

private lemma exp_neg_two_pi_mul (a : ℂ) :
    Complex.exp (-2 * Real.pi * a) = Complex.exp (-Real.pi * a) ^ 2 := by
  rw [sq, ← Complex.exp_add]; ring_nf

private lemma exp_four_pi_I_mul (z : ℂ) :
    Complex.exp (4 * Real.pi * Complex.I * z) = Complex.exp (2 * Real.pi * Complex.I * z) ^ 2 := by
  rw [sq, ← Complex.exp_add]; ring_nf

private lemma exp_neg_four_pi_I_mul (z : ℂ) :
    Complex.exp (-4 * Real.pi * Complex.I * z) =
      (Complex.exp (2 * Real.pi * Complex.I * z))⁻¹ ^ 2 := by
  rw [inv_pow, ← exp_four_pi_I_mul, ← Complex.exp_neg]; congr 1; ring

private lemma exp_neg_two_pi_I_mul (w : ℂ) :
    Complex.exp (-2 * Real.pi * Complex.I * w) =
      (Complex.exp (2 * Real.pi * Complex.I * w))⁻¹ := by
  rw [← Complex.exp_neg]; congr 1; ring

private lemma exp_pi_mul (a : ℂ) :
    Complex.exp (Real.pi * a) = (Complex.exp (-Real.pi * a))⁻¹ := by
  rw [← Complex.exp_neg]; congr 1; ring

private lemma prod_neg_one_mul {K : Type*} [CommRing K] (f : Fin 8 → K) :
    (∏ n : Fin 8, (-f n)) = ∏ n : Fin 8, f n := by
  have h : (∏ n : Fin 8, (-f n)) = ∏ n : Fin 8, ((-1 : K) * f n) :=
    Finset.prod_congr rfl fun n _ ↦ by ring
  rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private lemma div_inv_mul_eq_div_mul {K : Type*} [Field K] {c : K} (hc : c ≠ 0) (a d : K) :
    a / (c⁻¹ * d) = c / d * a := by
  calc a / (c⁻¹ * d) = (c⁻¹ * (c * a)) / (c⁻¹ * d) := by rw [inv_mul_cancel_left₀ hc]
    _ = (c * a) / d := mul_div_mul_left _ _ (inv_ne_zero hc)
    _ = c / d * a := by ring

/-- Under the exponential substitution `x = exp(2π i z)` and `q = exp(-2π a_-)`, backward shift
`z - i a_-` becomes division by `q = exp(-π a_-)^2`. -/
theorem shift_exp_sub (aMinus z : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * (z - Complex.I * aMinus)) =
      Complex.exp (2 * Real.pi * Complex.I * z) / Complex.exp (-Real.pi * aMinus) ^ 2 := by
  rw [← exp_neg_two_pi_mul, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  calc 2 * Real.pi * Complex.I * (z - Complex.I * aMinus)
      = 2 * Real.pi * Complex.I * z - 2 * Real.pi * (Complex.I * Complex.I) * aMinus := by ring
    _ = 2 * Real.pi * Complex.I * z + -(-2 * Real.pi * aMinus) := by
      rw [Complex.I_mul_I]; ring

/-- Under the exponential substitution `x = exp(2π i z)` and `q = exp(-2π a_-)`, forward shift
`z + i a_-` becomes multiplication by `q = exp(-π a_-)^2`. -/
theorem shift_exp_add (aMinus z : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * (z + Complex.I * aMinus)) =
      Complex.exp (-Real.pi * aMinus) ^ 2 * Complex.exp (2 * Real.pi * Complex.I * z) := by
  rw [← exp_neg_two_pi_mul, ← Complex.exp_add]
  congr 1
  calc 2 * Real.pi * Complex.I * (z + Complex.I * aMinus)
      = 2 * Real.pi * Complex.I * z + 2 * Real.pi * (Complex.I * Complex.I) * aMinus := by ring
    _ = -2 * Real.pi * aMinus + 2 * Real.pi * Complex.I * z := by
      rw [Complex.I_mul_I]; ring

/-- Unconditional identification of the analytic backward-shift coefficient `rvdCoeffV` with the
algebraic coefficient `rvdAlgCoeffMinus`. -/
theorem rvdCoeffV_eq_rvdAlgCoeffMinus (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (z : ℂ) :
    rvdCoeffV aMinus hTilde z = rvdAlgCoeffMinus (Complex.exp (-Real.pi * aMinus))
      (fun n ↦ Complex.exp (2 * Real.pi * Complex.I * hTilde n))
      (Complex.exp (2 * Real.pi * Complex.I * z)) := by
  rw [rvdCoeffV_def, rvdAlgCoeffMinus_def, exp_neg_two_pi_I_mul, exp_neg_two_pi_mul,
    exp_neg_four_pi_I_mul]
  set x : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
  set qHalf : ℂ := Complex.exp (-Real.pi * aMinus)
  set v : Fin 8 → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I * hTilde n)
  have hx : x ≠ 0 := Complex.exp_ne_zero _
  have hnum : (∏ n : Fin 8, (1 - x⁻¹ * v n * qHalf)) =
      x⁻¹ ^ 8 * ∏ j : Fin 8, (x - qHalf * v j) := by
    have hterm : ∀ n : Fin 8, 1 - x⁻¹ * v n * qHalf = x⁻¹ * (x - qHalf * v n) := fun n ↦ by
      field_simp [hx]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hden : qHalf ^ 2 * x⁻¹ ^ 2 * (1 - x⁻¹ ^ 2) * (1 - x⁻¹ ^ 2 * qHalf ^ 2) =
      x⁻¹ ^ 8 * (qHalf ^ 2 * x ^ 2 * (x ^ 2 - 1) * (x ^ 2 - qHalf ^ 2)) := by field_simp [hx]
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 8 (inv_ne_zero hx))]

/-- Unconditional identification of the analytic forward-shift coefficient `rvdCoeffW` with the
algebraic coefficient `rvdAlgCoeffPlus`. -/
theorem rvdCoeffW_eq_rvdAlgCoeffPlus (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (z : ℂ) :
    rvdCoeffW aMinus hTilde z = rvdAlgCoeffPlus (Complex.exp (-Real.pi * aMinus))
      (fun n ↦ Complex.exp (2 * Real.pi * Complex.I * hTilde n))
      (Complex.exp (2 * Real.pi * Complex.I * z)) := by
  rw [rvdCoeffW_def, rvdAlgCoeffPlus_def, exp_neg_two_pi_mul, exp_four_pi_I_mul]
  set x : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
  set qHalf : ℂ := Complex.exp (-Real.pi * aMinus)
  set v : Fin 8 → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I * hTilde n)
  have hnum : (∏ n : Fin 8, (1 - x * v n * qHalf)) = ∏ j : Fin 8, (qHalf * v j * x - 1) := by
    have hneg : (∏ n : Fin 8, (1 - x * v n * qHalf)) =
        ∏ n : Fin 8, -(qHalf * v n * x - 1) := Finset.prod_congr rfl fun n _ ↦ by ring
    rw [hneg, prod_neg_one_mul]
  have hden : qHalf ^ 2 * x ^ 2 * (1 - x ^ 2) * (1 - x ^ 2 * qHalf ^ 2) =
      qHalf ^ 2 * x ^ 2 * (x ^ 2 - 1) * (qHalf ^ 2 * x ^ 2 - 1) := by ring
  rw [hnum, hden]

/-- Unconditional identification of the analytic potential coefficient `rvdCoeffU` with the
algebraic coefficient `rvdAlgCoeffZero`. -/
theorem rvdCoeffU_eq_rvdAlgCoeffZero (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (z : ℂ) :
    rvdCoeffU aMinus hTilde z = rvdAlgCoeffZero (Complex.exp (-Real.pi * aMinus))
      (fun n ↦ Complex.exp (2 * Real.pi * Complex.I * hTilde n))
      (∏ n : Fin 8, Complex.exp (Real.pi * Complex.I * hTilde n))
      (Complex.exp (2 * Real.pi * Complex.I * z)) := by
  rw [rvdCoeffU_def, rvdAlgCoeffZero_def]
  simp_rw [exp_neg_two_pi_I_mul, exp_pi_mul, exp_four_pi_I_mul, exp_neg_four_pi_I_mul]
  set x : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
  set qHalf : ℂ := Complex.exp (-Real.pi * aMinus)
  set v : Fin 8 → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I * hTilde n)
  set vProdHalf : ℂ := ∏ n : Fin 8, Complex.exp (Real.pi * Complex.I * hTilde n)
  have hx : x ≠ 0 := Complex.exp_ne_zero _
  have hq : qHalf ≠ 0 := Complex.exp_ne_zero _
  have ht1_num : (∏ n : Fin 8, (v n - 1)) = ∏ j : Fin 8, (1 - v j) := by
    rw [← prod_neg_one_mul]; exact Finset.prod_congr rfl fun n _ ↦ by ring
  have ht1_den : 2 * (1 - x * qHalf⁻¹) * (1 - x⁻¹ * qHalf⁻¹) =
      (-(qHalf * x))⁻¹ * (2 * (x - qHalf⁻¹) * (x - qHalf)) := by field_simp [hx, hq]; ring
  have ht1 : (∏ n : Fin 8, (v n - 1)) / (2 * (1 - x * qHalf⁻¹) * (1 - x⁻¹ * qHalf⁻¹)) =
      (-qHalf * x) / (2 * (x - qHalf⁻¹) * (x - qHalf)) * (∏ j : Fin 8, (1 - v j)) := by
    rw [ht1_num, ht1_den, div_inv_mul_eq_div_mul (neg_ne_zero.mpr (mul_ne_zero hq hx)), neg_mul]
  have ht2_num : (∏ n : Fin 8, (v n + 1)) = ∏ j : Fin 8, (1 + v j) :=
    Finset.prod_congr rfl fun n _ ↦ by ring
  have ht2_den : 2 * (1 + x * qHalf⁻¹) * (1 + x⁻¹ * qHalf⁻¹) =
      (qHalf * x)⁻¹ * (2 * (x + qHalf⁻¹) * (x + qHalf)) := by field_simp [hx, hq]; ring
  have ht2 : (∏ n : Fin 8, (v n + 1)) / (2 * (1 + x * qHalf⁻¹) * (1 + x⁻¹ * qHalf⁻¹)) =
      (qHalf * x) / (2 * (x + qHalf⁻¹) * (x + qHalf)) * (∏ j : Fin 8, (1 + v j)) := by
    rw [ht2_num, ht2_den, div_inv_mul_eq_div_mul (mul_ne_zero hq hx)]
  have ht3 : qHalf * vProdHalf * ((x + x⁻¹) * (∑ n : Fin 8, (v n + (v n)⁻¹)) -
        (qHalf⁻¹ + qHalf) * (x ^ 2 + x⁻¹ ^ 2)) =
      - (vProdHalf * ((qHalf ^ 2 + 1) * (x ^ 2 + x⁻¹ ^ 2) -
        qHalf * (x + x⁻¹) * (∑ j : Fin 8, (v j + (v j)⁻¹)))) := by field_simp [hq]; ring
  rw [ht1, ht2, ht3]; ring

/-- Identification of the firstly degenerated Ruijsenaars–van Diejen operator acting on a pullback
function `w ↦ u (exp(2π i w))` with the algebraic operator acting on `u` at `exp(2π i z)`. -/
theorem rvdOp_eq_rvdAlgOp (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (u : ℂ → ℂ) (z : ℂ) :
    rvdOp aMinus hTilde (fun w ↦ u (Complex.exp (2 * Real.pi * Complex.I * w))) z =
      rvdAlgOp (Complex.exp (-Real.pi * aMinus))
        (fun n ↦ Complex.exp (2 * Real.pi * Complex.I * hTilde n))
        (∏ n : Fin 8, Complex.exp (Real.pi * Complex.I * hTilde n))
        u (Complex.exp (2 * Real.pi * Complex.I * z)) := by
  rw [rvdOp_def, rvdAlgOp_def, rvdCoeffV_eq_rvdAlgCoeffMinus, rvdCoeffW_eq_rvdAlgCoeffPlus,
    rvdCoeffU_eq_rvdAlgCoeffZero, shift_exp_sub, shift_exp_add]

/-- Equivalence between the eigenvalue equation for the firstly degenerated Ruijsenaars–van Diejen
operator and the algebraic $q$-difference equation under the exponential change of variables. -/
theorem rvdOp_eigen_iff_rvdAlgOp_eigen (aMinus : ℂ) (hTilde : Fin 8 → ℂ) (u : ℂ → ℂ)
    (z E : ℂ) :
    rvdOp aMinus hTilde (fun w ↦ u (Complex.exp (2 * Real.pi * Complex.I * w))) z =
        E * u (Complex.exp (2 * Real.pi * Complex.I * z)) ↔
      rvdAlgOp (Complex.exp (-Real.pi * aMinus))
          (fun n ↦ Complex.exp (2 * Real.pi * Complex.I * hTilde n))
          (∏ n : Fin 8, Complex.exp (Real.pi * Complex.I * hTilde n))
          u (Complex.exp (2 * Real.pi * Complex.I * z)) =
        E * u (Complex.exp (2 * Real.pi * Complex.I * z)) := by
  rw [rvdOp_eq_rvdAlgOp]

end Equivalence

section NonVacuity

private lemma one_sub_exp_ofReal_ne_zero {r : ℝ} (hr : r ≠ 0) :
    1 - Complex.exp (r : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_exp, sub_ne_zero]
  intro h
  exact hr ((Real.exp_eq_one_iff r).mp (Complex.ofReal_inj.mp h.symm))

private lemma one_add_exp_ofReal_ne_zero (r : ℝ) : 1 + Complex.exp (r : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_exp]
  norm_cast
  exact ne_of_gt (add_pos one_pos (Real.exp_pos r))

/-- Non-vacuity check: at `aMinus = 1` and `z = Complex.I / 4`, all four denominators appearing in
`rvdCoeffV`, `rvdCoeffW`, and `rvdCoeffU` are nonzero. -/
theorem rvd_sample_denominators_ne_zero :
    let aMinus : ℂ := 1
    let z : ℂ := Complex.I / 4
    Complex.exp (-2 * Real.pi * aMinus) * Complex.exp (-4 * Real.pi * Complex.I * z) *
        (1 - Complex.exp (-4 * Real.pi * Complex.I * z)) *
        (1 - Complex.exp (-4 * Real.pi * Complex.I * z) * Complex.exp (-2 * Real.pi * aMinus)) ≠ 0 ∧
      Complex.exp (-2 * Real.pi * aMinus) * Complex.exp (4 * Real.pi * Complex.I * z) *
        (1 - Complex.exp (4 * Real.pi * Complex.I * z)) *
        (1 - Complex.exp (4 * Real.pi * Complex.I * z) * Complex.exp (-2 * Real.pi * aMinus)) ≠ 0 ∧
      2 * (1 - Complex.exp (2 * Real.pi * Complex.I * z) * Complex.exp (Real.pi * aMinus)) *
        (1 - Complex.exp (-2 * Real.pi * Complex.I * z) * Complex.exp (Real.pi * aMinus)) ≠ 0 ∧
      2 * (1 + Complex.exp (2 * Real.pi * Complex.I * z) * Complex.exp (Real.pi * aMinus)) *
        (1 + Complex.exp (-2 * Real.pi * Complex.I * z) * Complex.exp (Real.pi * aMinus)) ≠ 0 := by
  intro aMinus z
  have hI4 : Complex.I * (Complex.I / 4) = (-1 / 4 : ℂ) := by
    calc Complex.I * (Complex.I / 4) = (Complex.I * Complex.I) / 4 := by ring
      _ = (-1 / 4 : ℂ) := by rw [Complex.I_mul_I]
  have h1 : -4 * Real.pi * Complex.I * z = (Real.pi : ℂ) := by
    calc -4 * Real.pi * Complex.I * z = -4 * Real.pi * (Complex.I * (Complex.I / 4)) := by
          dsimp [z]; ring
      _ = (Real.pi : ℂ) := by rw [hI4]; ring
  have h2 : -4 * Real.pi * Complex.I * z + -2 * Real.pi * aMinus = ((-Real.pi : ℝ) : ℂ) := by
    rw [h1]; dsimp [aMinus]; push_cast; ring
  have h3 : 4 * Real.pi * Complex.I * z = ((-Real.pi : ℝ) : ℂ) := by
    calc 4 * Real.pi * Complex.I * z = 4 * Real.pi * (Complex.I * (Complex.I / 4)) := by
          dsimp [z]; ring
      _ = ((-Real.pi : ℝ) : ℂ) := by rw [hI4]; push_cast; ring
  have h4 : 4 * Real.pi * Complex.I * z + -2 * Real.pi * aMinus =
      ((-3 * Real.pi : ℝ) : ℂ) := by
    rw [h3]; dsimp [aMinus]; push_cast; ring
  have h5 : 2 * Real.pi * Complex.I * z + Real.pi * aMinus = ((Real.pi / 2 : ℝ) : ℂ) := by
    calc 2 * Real.pi * Complex.I * z + Real.pi * aMinus
        = 2 * Real.pi * (Complex.I * (Complex.I / 4)) + Real.pi * 1 := by dsimp [z, aMinus]; ring
      _ = ((Real.pi / 2 : ℝ) : ℂ) := by rw [hI4]; push_cast; ring
  have h6 : -2 * Real.pi * Complex.I * z + Real.pi * aMinus = ((3 * Real.pi / 2 : ℝ) : ℂ) := by
    calc -2 * Real.pi * Complex.I * z + Real.pi * aMinus
        = -2 * Real.pi * (Complex.I * (Complex.I / 4)) + Real.pi * 1 := by dsimp [z, aMinus]; ring
      _ = ((3 * Real.pi / 2 : ℝ) : ℂ) := by rw [hI4]; push_cast; ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · nth_rw 2 [← Complex.exp_add]; rw [h2, h1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (one_sub_exp_ofReal_ne_zero hpi)) (one_sub_exp_ofReal_ne_zero (neg_ne_zero.mpr hpi))
  · nth_rw 2 [← Complex.exp_add]; rw [h4, h3]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
      (one_sub_exp_ofReal_ne_zero (neg_ne_zero.mpr hpi))) (one_sub_exp_ofReal_ne_zero ?_)
    linarith [Real.pi_pos]
  · rw [← Complex.exp_add, ← Complex.exp_add, h5, h6]
    refine mul_ne_zero (mul_ne_zero two_ne_zero (one_sub_exp_ofReal_ne_zero ?_))
      (one_sub_exp_ofReal_ne_zero ?_)
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  · rw [← Complex.exp_add, ← Complex.exp_add, h5, h6]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (one_add_exp_ofReal_ne_zero _))
      (one_add_exp_ofReal_ne_zero _)

end NonVacuity

end Papers.arxiv_2110_13860.RvD
