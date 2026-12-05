module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "Loxodromes on
   Twisted Surfaces in Lorentz-Minkowski 3-Space", arXiv:2111.11147,
   https://arxiv.org/abs/2111.11147. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11147.TypeOne
public import Papers.arxiv_2111_11147.TypeTwo
public import Papers.arxiv_2111_11147.TypeThree

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Formalization Notes Counterexamples (`arXiv:2111.11147`)

Establishes explicit counterexamples under standard Lean axioms refuting the literal printed
formulas in equation `(26)`, Theorem 2 `(13)`, Theorem 3 `(20)`, and Theorem 4 `(27)` of
Kazan–Altın (`arXiv:2111.11147`), covering both non-twisted (`b = 0`) and genuinely twisted
(`b = 1`) surfaces with strictly positive radicands and nonvanishing denominators.

## Main declarations

- `printedTypeIIIS`, `printedTypeIII_g11_erratum`: verbatim printed Type-III metric factor `(26)`
  and counterexample refuting `g₁₁ = printedTypeIIIS / 2`.
- `printedTwistedLoxodromeExpr`: shared literal printed rational-radical form for Theorems 2–4.
- `printedTypeILoxodromeRHS`, `printedTheorem2_ode_erratum_b_zero`,
  `printedTheorem2_ode_erratum_b_one`, `printedTheorem2_ode_erratum`: refutation of printed `(13)`.
- `printedTypeIILoxodromeRHS`, `printedTheorem3_ode_erratum_b_zero`,
  `printedTheorem3_ode_erratum_b_one`, `printedTheorem3_ode_erratum`: refutation of printed `(20)`.
- `printedTypeIIILoxodromeRHS`, `printedTheorem4_ode_erratum_b_zero`,
  `printedTheorem4_ode_erratum_b_one`, `printedTheorem4_ode_erratum`: refutation of printed `(27)`.

## Source correspondence

- `Loxodromes_on_Twisted__Surfaces_in_Lorentz-Minkowski_3-Space.tex`:
  - Printed Theorem 2 `(13)` (lines 425–474): `printedTypeILoxodromeRHS`,
    `printedTheorem2_ode_erratum`.
  - Printed Theorem 3 `(20)` (lines 547–596): `printedTypeIILoxodromeRHS`,
    `printedTheorem3_ode_erratum`.
  - Printed `(26)` (lines 648–664) and Theorem 4 `(27)` (lines 669–718):
    `printedTypeIIIS`, `printedTypeIII_g11_erratum`, `printedTypeIIILoxodromeRHS`,
    `printedTheorem4_ode_erratum`.

## Formalization Notes

- `(26)` line 657 prints `4 f cos(bx) (-a + g cosh(bx))` instead of `4 f cos(bx) (-a + g sin(bx))`.
- Theorem 2 `(13)` and Theorem 3 `(20)` reverse the inner sign and mis-factor `S` out of
  `2 b² W²` in both the radicand and the denominator.
- Theorem 4 `(27)` combines the `cosh(bx)` typo in `S` with the omitted `S` factor on
  `f'² + g'²`, sign reversal in the radicand, and mis-factored `S` in the denominator.
-/

public section

noncomputable section

open Matrix PseudoEuclidean

namespace Papers.arxiv_2111_11147

section SourceErrataCounterexamples

private lemma hasDerivAt_linear (c₀ c₁ t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c₀ + c₁ * u) c₁ t := by
  convert (hasDerivAt_const t c₀).add ((hasDerivAt_id' t).const_mul c₁) using 1
  ring

private lemma cos_arccos_three_fifths :
    Real.cos (Real.arccos (3 / 5)) = 3 / 5 :=
  Real.cos_arccos (by norm_num) (by norm_num)

private lemma sin_arccos_three_fifths :
    Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
  rw [Real.sin_arccos]
  rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma cosh_log_two :
    Real.cosh (Real.log 2) = 5 / 4 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log two_pos]
  norm_num

private lemma sinh_log_two :
    Real.sinh (Real.log 2) = 3 / 4 := by
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log two_pos]
  norm_num

/-- Literal printed auxiliary metric factor for the Type-III twisted surface containing the
hyperbolic cosine typo `4 * f * cos(b * x) * (-a + g * cosh(b * x))` in place of `sin(b * x)`.
-/
def printedTypeIIIS (f g : ℝ → ℝ) (a b x y : ℝ) : ℝ :=
  -2 * a ^ 2 - (1 - 2 * b ^ 2 + Real.cos (2 * b * x)) * f y ^ 2 +
  (2 * b ^ 2 - 1 + Real.cos (2 * b * x)) * g y ^ 2 +
  4 * a * g y * Real.sin (b * x) +
  4 * f y * Real.cos (b * x) * (-a + g y * Real.cosh (b * x))

lemma printedTypeIIIS_def :
    printedTypeIIIS = fun f g a b x y ↦
      -2 * a ^ 2 - (1 - 2 * b ^ 2 + Real.cos (2 * b * x)) * f y ^ 2 +
      (2 * b ^ 2 - 1 + Real.cos (2 * b * x)) * g y ^ 2 +
      4 * a * g y * Real.sin (b * x) +
      4 * f y * Real.cos (b * x) * (-a + g y * Real.cosh (b * x)) := by
  funext f g a b x y
  rw [printedTypeIIIS]

lemma printedTypeIIIS_apply (f g : ℝ → ℝ) (a b x y : ℝ) :
    printedTypeIIIS f g a b x y =
      -2 * a ^ 2 - (1 - 2 * b ^ 2 + Real.cos (2 * b * x)) * f y ^ 2 +
      (2 * b ^ 2 - 1 + Real.cos (2 * b * x)) * g y ^ 2 +
      4 * a * g y * Real.sin (b * x) +
      4 * f y * Real.cos (b * x) * (-a + g y * Real.cosh (b * x)) := by
  rw [printedTypeIIIS]

/-- Counterexample refuting the literal printed Type-III first fundamental form coefficient
`g₁₁ = printedTypeIIIS / 2`. -/
theorem printedTypeIII_g11_erratum :
    ∃ f g : ℝ → ℝ, ∃ a b x y : ℝ,
      g11 (typeIIISurface f g a b) x y ≠ printedTypeIIIS f g a b x y / 2 := by
  refine ⟨id, fun _ ↦ 1, 0, 1, 0, 1, ?_⟩
  rw [typeIII_g11, typeIIIS_apply, printedTypeIIIS_apply]
  simp only [id_eq, mul_zero, zero_mul, Real.cos_zero, Real.sin_zero, Real.cosh_zero]
  norm_num

/-- Shared literal printed rational-radical form for Theorems 2–4, capturing the printed inner
sign reversal and mis-factored metric factor `S` in both radicand and denominator. -/
def printedTwistedLoxodromeExpr (S W D₂ b p q r θ s : ℝ) : ℝ :=
  (-p * q * r * b * W * loxodromeA p q r θ ^ 2 * S +
    s * (loxodromeB p θ / 2) * S * Real.sqrt ((p * (2 * b ^ 2 * W ^ 2 - D₂) / 2) * S)) /
    ((2 * b ^ 2 * W ^ 2 - q * r * D₂ * (-p * loxodromeA p q r θ ^ 2 + q * r)) * S)

lemma printedTwistedLoxodromeExpr_def :
    printedTwistedLoxodromeExpr = fun S W D₂ b p q r θ s ↦
      (-p * q * r * b * W * loxodromeA p q r θ ^ 2 * S +
        s * (loxodromeB p θ / 2) * S * Real.sqrt ((p * (2 * b ^ 2 * W ^ 2 - D₂) / 2) * S)) /
        ((2 * b ^ 2 * W ^ 2 - q * r * D₂ * (-p * loxodromeA p q r θ ^ 2 + q * r)) * S) := by
  funext S W D₂ b p q r θ s
  rw [printedTwistedLoxodromeExpr]

lemma printedTwistedLoxodromeExpr_apply (S W D₂ b p q r θ s : ℝ) :
    printedTwistedLoxodromeExpr S W D₂ b p q r θ s =
      (-p * q * r * b * W * loxodromeA p q r θ ^ 2 * S +
        s * (loxodromeB p θ / 2) * S * Real.sqrt ((p * (2 * b ^ 2 * W ^ 2 - D₂) / 2) * S)) /
        ((2 * b ^ 2 * W ^ 2 - q * r * D₂ * (-p * loxodromeA p q r θ ^ 2 + q * r)) * S) := by
  rw [printedTwistedLoxodromeExpr]

/-- Literal printed right-hand side of the Type-I twisted surface loxodrome differential
equation. -/
def printedTypeILoxodromeRHS (f g y : ℝ → ℝ) (a b x f' g' p q r θ s : ℝ) : ℝ :=
  printedTwistedLoxodromeExpr (typeIS f g a b x (y x))
    (f' * g (y x) - f (y x) * g') (f' ^ 2 - g' ^ 2) b p q r θ s

lemma printedTypeILoxodromeRHS_def :
    printedTypeILoxodromeRHS = fun f g y a b x f' g' p q r θ s ↦
      printedTwistedLoxodromeExpr (typeIS f g a b x (y x))
        (f' * g (y x) - f (y x) * g') (f' ^ 2 - g' ^ 2) b p q r θ s := by
  funext f g y a b x f' g' p q r θ s
  rw [printedTypeILoxodromeRHS]

lemma printedTypeILoxodromeRHS_apply (f g y : ℝ → ℝ) (a b x f' g' p q r θ s : ℝ) :
    printedTypeILoxodromeRHS f g y a b x f' g' p q r θ s =
      printedTwistedLoxodromeExpr (typeIS f g a b x (y x))
        (f' * g (y x) - f (y x) * g') (f' ^ 2 - g' ^ 2) b p q r θ s := by
  rw [printedTypeILoxodromeRHS]

/-- Literal printed right-hand side of the Type-II twisted surface loxodrome differential
equation. -/
def printedTypeIILoxodromeRHS (f g y : ℝ → ℝ) (a b x f' g' p q r θ s : ℝ) : ℝ :=
  printedTwistedLoxodromeExpr (typeIIS f g a b x (y x))
    (f' * g (y x) - f (y x) * g') (f' ^ 2 - g' ^ 2) b p q r θ s

lemma printedTypeIILoxodromeRHS_def :
    printedTypeIILoxodromeRHS = fun f g y a b x f' g' p q r θ s ↦
      printedTwistedLoxodromeExpr (typeIIS f g a b x (y x))
        (f' * g (y x) - f (y x) * g') (f' ^ 2 - g' ^ 2) b p q r θ s := by
  funext f g y a b x f' g' p q r θ s
  rw [printedTypeIILoxodromeRHS]

lemma printedTypeIILoxodromeRHS_apply (f g y : ℝ → ℝ) (a b x f' g' p q r θ s : ℝ) :
    printedTypeIILoxodromeRHS f g y a b x f' g' p q r θ s =
      printedTwistedLoxodromeExpr (typeIIS f g a b x (y x))
        (f' * g (y x) - f (y x) * g') (f' ^ 2 - g' ^ 2) b p q r θ s := by
  rw [printedTypeIILoxodromeRHS]

/-- Literal printed right-hand side of the Type-III twisted surface loxodrome differential
equation, using the printed `cosh(b * x)` metric factor. -/
def printedTypeIIILoxodromeRHS (f g y : ℝ → ℝ) (a b x f' g' p q r θ s : ℝ) : ℝ :=
  printedTwistedLoxodromeExpr (printedTypeIIIS f g a b x (y x))
    (f (y x) * g' - f' * g (y x)) (f' ^ 2 + g' ^ 2) b p q r θ s

lemma printedTypeIIILoxodromeRHS_def :
    printedTypeIIILoxodromeRHS = fun f g y a b x f' g' p q r θ s ↦
      printedTwistedLoxodromeExpr (printedTypeIIIS f g a b x (y x))
        (f (y x) * g' - f' * g (y x)) (f' ^ 2 + g' ^ 2) b p q r θ s := by
  funext f g y a b x f' g' p q r θ s
  rw [printedTypeIIILoxodromeRHS]

lemma printedTypeIIILoxodromeRHS_apply (f g y : ℝ → ℝ) (a b x f' g' p q r θ s : ℝ) :
    printedTypeIIILoxodromeRHS f g y a b x f' g' p q r θ s =
      printedTwistedLoxodromeExpr (printedTypeIIIS f g a b x (y x))
        (f (y x) * g' - f' * g (y x)) (f' ^ 2 + g' ^ 2) b p q r θ s := by
  rw [printedTypeIIILoxodromeRHS]

/-- Non-twisted (`b = 0`) counterexample refuting the literal printed Type-I loxodrome
differential equation, built from the catenary profile `(cosh, sinh)`. -/
theorem printedTheorem2_ode_erratum_b_zero :
    ∃ f g y : ℝ → ℝ, ∃ a x y' f' g' p q r θ : ℝ,
      (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧
      HasDerivAt f f' (y x) ∧ HasDerivAt g g' (y x) ∧ HasDerivAt y y' x ∧
      IsLoxodromeAt (typeISurface f g a 0) y x p q r θ ∧
      (2 * (0 : ℝ) ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
        q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r) *
          typeIS f g a 0 x (y x) ≠ 0) ∧
      (2 * (0 : ℝ) ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
        q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r)) *
          typeIS f g a 0 x (y x) ≠ 0 ∧
      ∀ s ∈ ({1, -1} : Set ℝ),
        y' ≠ printedTypeILoxodromeRHS f g y a 0 x f' g' p q r θ s := by
  refine ⟨Real.cosh, Real.sinh, fun t ↦ 0 + (6 / 5) * t, 1, 0, 6 / 5, 0, 1, -1, 1, 1,
    Real.log 2, Or.inr rfl, Or.inl rfl, Or.inl rfl, ?_, ?_, hasDerivAt_linear 0 (6 / 5) 0,
    ?_, ?_, ?_, ?_⟩
  · simpa using Real.hasDerivAt_cosh (0 + (6 / 5) * (0 : ℝ))
  · simpa using Real.hasDerivAt_sinh (0 + (6 / 5) * (0 : ℝ))
  · have hf : HasDerivAt Real.cosh 0 (0 + (6 / 5) * (0 : ℝ)) := by
      simpa using Real.hasDerivAt_cosh (0 + (6 / 5) * (0 : ℝ))
    have hg : HasDerivAt Real.sinh 1 (0 + (6 / 5) * (0 : ℝ)) := by
      simpa using Real.hasDerivAt_sinh (0 + (6 / 5) * (0 : ℝ))
    have hy := hasDerivAt_linear 0 (6 / 5) 0
    have hΩ :=
      typeISurface_differentiableAt (a := 1) (b := 0) (x := 0) hf.differentiableAt
        hg.differentiableAt
    refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) hΩ hy
      (typeI_g12_b_zero _ _ 1 0 _) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [typeI_surfaceDet_b_zero hf hg]; simp
    · rw [typeI_g11_b_zero]; simp
    · intro hcontra; exact absurd hcontra (by norm_num)
    · intro _ hcontra; norm_num at hcontra
    · rw [loxodromeA_neg_one_pos (by norm_num), sinh_log_two]; norm_num
    · rw [typeI_g11_b_zero, typeI_g22 (a := 1) (b := 0) (x := 0) hf hg,
        loxodromeA_neg_one_pos (by norm_num), sinh_log_two]
      simp [Real.cosh_zero]
      norm_num
  · rw [typeIS_b_zero, loxodromeA_neg_one_pos (by norm_num), sinh_log_two]
    simp [Real.cosh_zero]
    norm_num
  · rw [typeIS_b_zero, loxodromeA_neg_one_pos (by norm_num), sinh_log_two]
    simp [Real.cosh_zero]
    norm_num
  · intro s _
    rw [printedTypeILoxodromeRHS_apply, printedTwistedLoxodromeExpr_apply, typeIS_b_zero,
      loxodromeA_neg_one_pos (by norm_num), loxodromeB_neg_one, sinh_log_two]
    simp only [mul_zero, zero_mul, zero_add, Real.cosh_zero, Real.sinh_zero]
    have hrad : (-1 * (2 * (0 : ℝ) ^ 2 * (0 - (1 : ℝ) * 1) ^ 2 - ((0 : ℝ) ^ 2 - 1 ^ 2)) / 2) *
        (2 * (1 + 1) ^ 2) = -4 := by norm_num
    rw [hrad, Real.sqrt_eq_zero_of_nonpos (by norm_num)]
    norm_num

/-- Twisted (`b = 1`) counterexample refuting the literal printed Type-I loxodrome differential
equation, where both the true and printed radicands are strictly positive and the printed
denominator is nonzero. -/
theorem printedTheorem2_ode_erratum_b_one :
    ∃ f g y : ℝ → ℝ, ∃ a b x y' f' g' p q r θ : ℝ,
      b = 1 ∧ (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧
      HasDerivAt f f' (y x) ∧ HasDerivAt g g' (y x) ∧ HasDerivAt y y' x ∧
      IsLoxodromeAt (typeISurface f g a b) y x p q r θ ∧
      (0 < (p * (2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 - (f' ^ 2 - g' ^ 2)) / 2) *
        typeIS f g a b x (y x)) ∧
      (2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
        q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r) *
          typeIS f g a b x (y x) ≠ 0) ∧
      (2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
        q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r)) *
          typeIS f g a b x (y x) ≠ 0 ∧
      ∀ s ∈ ({1, -1} : Set ℝ),
        y' ≠ printedTypeILoxodromeRHS f g y a b x f' g' p q r θ s := by
  let f : ℝ → ℝ := fun u ↦ 0 + 10 * u
  let g : ℝ → ℝ := fun u ↦ 1 / 2 + 4 * u
  let y : ℝ → ℝ := fun t ↦ 0 + (-3 / 20) * t
  have hy0 : y 0 = 0 := by simp [y]
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 1 / 2 := by simp [g]
  have hS : typeIS f g 0 1 0 (y 0) = 1 / 2 := by
    rw [typeIS_apply, hy0, hf0, hg0]
    simp only [mul_zero, Real.cosh_zero, Real.sinh_zero]
    norm_num
  refine ⟨f, g, y, 0, 1, 0, -3 / 20, 10, 4, -1, 1, 1, Real.log 2,
    rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl,
    hasDerivAt_linear 0 10 _, hasDerivAt_linear (1 / 2) 4 _, hasDerivAt_linear 0 (-3 / 20) 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hf : HasDerivAt f 10 (y 0) := hasDerivAt_linear 0 10 _
    have hg : HasDerivAt g 4 (y 0) := hasDerivAt_linear (1 / 2) 4 _
    have hy : HasDerivAt y (-3 / 20) 0 := hasDerivAt_linear 0 (-3 / 20) 0
    have hΩ :=
      typeISurface_differentiableAt (a := 0) (b := 1) (x := 0) hf.differentiableAt
        hg.differentiableAt
    have hg11 : g11 (typeISurface f g 0 1) 0 (y 0) = 1 / 4 := by
      rw [typeI_g11, hS]; norm_num
    have hg12 : g12 (typeISurface f g 0 1) 0 (y 0) = 5 := by
      rw [typeI_g12 hf hg, hy0, hf0, hg0]; norm_num
    have hg22 : g22 (typeISurface f g 0 1) 0 (y 0) = 84 := by
      rw [typeI_g22 hf hg]; norm_num
    have hdet : surfaceDet (typeISurface f g 0 1) 0 (y 0) = -4 := by
      rw [surfaceDet_def, hg11, hg12, hg22]; norm_num
    rw [isLoxodromeAt_iff_of_hasDerivAt hΩ hy, hdet, hg11, hg12, hg22]
    refine ⟨by norm_num, by norm_num, by norm_num, fun h ↦ absurd h (by norm_num), ?_,
      fun _ h ↦ absurd h (by norm_num)⟩
    intro _ _
    rw [cosh_log_two]
    rw [show |(1 : ℝ) / 4 + 5 * (-3 / 20)| = 1 / 2 by norm_num,
      show |(1 : ℝ) / 4 + 2 * 5 * (-3 / 20) + 84 * (-3 / 20) ^ 2| = (4 / 5) ^ 2 by norm_num,
      show |(1 : ℝ) / 4| = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [hS, hy0, hf0, hg0]; norm_num
  · rw [hS, loxodromeA_neg_one_pos (by norm_num), sinh_log_two, hy0, hf0, hg0]; norm_num
  · rw [hS, loxodromeA_neg_one_pos (by norm_num), sinh_log_two, hy0, hf0, hg0]; norm_num
  · intro s hs
    have hs2 : s ^ 2 = 1 := by
      rcases Set.mem_insert_iff.mp hs with rfl | hs'
      · norm_num
      · rw [Set.mem_singleton_iff.mp hs']; norm_num
    have h_eval : printedTypeILoxodromeRHS f g y 0 1 0 10 4 (-1) 1 1 (Real.log 2) s =
        (45 / 32 + s * (15 / 32) * Real.sqrt (17 / 2)) / (-325 / 8) := by
      rw [printedTypeILoxodromeRHS_apply, printedTwistedLoxodromeExpr_apply, hS,
        loxodromeA_neg_one_pos (by norm_num), loxodromeB_neg_one, Real.sinh_two_mul,
        sinh_log_two, cosh_log_two, hy0, hf0, hg0]
      have hrad : (-1 * (2 * (1 : ℝ) ^ 2 * (10 * (1 / 2) - 0 * 4) ^ 2 -
          (10 ^ 2 - 4 ^ 2)) / 2) * (1 / 2) = 17 / 2 := by norm_num
      rw [hrad]
      ring
    rw [h_eval]
    intro heq
    have hlin : s * Real.sqrt (17 / 2) = 10 := by
      have h1 : 45 / 32 + s * (15 / 32) * Real.sqrt (17 / 2) = (-3 / 20 : ℝ) * (-325 / 8) :=
        (div_eq_iff (by norm_num)).mp heq.symm
      linarith
    have hsq : (s * Real.sqrt (17 / 2)) ^ 2 = (10 : ℝ) ^ 2 := by rw [hlin]
    rw [mul_pow, hs2, one_mul, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Counterexample refuting the literal printed Type-I loxodrome differential equation. -/
theorem printedTheorem2_ode_erratum :
    ∃ f g y : ℝ → ℝ, ∃ a b x y' f' g' p q r θ : ℝ,
      (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧
      HasDerivAt f f' (y x) ∧ HasDerivAt g g' (y x) ∧ HasDerivAt y y' x ∧
      IsLoxodromeAt (typeISurface f g a b) y x p q r θ ∧
      (2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
        q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r)) *
          typeIS f g a b x (y x) ≠ 0 ∧
      ∀ s ∈ ({1, -1} : Set ℝ),
        y' ≠ printedTypeILoxodromeRHS f g y a b x f' g' p q r θ s := by
  obtain ⟨f, g, y, a, b, x, y', f', g', p, q, r, θ, _, hp, hq, hr, hf, hg, hy, hlox, _, _,
    hden, hne⟩ := printedTheorem2_ode_erratum_b_one
  exact ⟨f, g, y, a, b, x, y', f', g', p, q, r, θ, hp, hq, hr, hf, hg, hy, hlox, hden, hne⟩

/-- Non-twisted (`b = 0`) counterexample refuting the literal printed Type-II loxodrome
differential equation, built from the hyperbolic-sine profile `(0, sinh)`. -/
theorem printedTheorem3_ode_erratum_b_zero :
    ∃ f g y : ℝ → ℝ, ∃ a x y' f' g' p q r θ : ℝ,
      (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧
      HasDerivAt f f' (y x) ∧ HasDerivAt g g' (y x) ∧ HasDerivAt y y' x ∧
      IsLoxodromeAt (typeIISurface f g a 0) y x p q r θ ∧
      (2 * (0 : ℝ) ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
        q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r) *
          typeIIS f g a 0 x (y x) ≠ 0) ∧
      (2 * (0 : ℝ) ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
        q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r)) *
          typeIIS f g a 0 x (y x) ≠ 0 ∧
      ∀ s ∈ ({1, -1} : Set ℝ),
        y' ≠ printedTypeIILoxodromeRHS f g y a 0 x f' g' p q r θ s := by
  refine ⟨fun _ ↦ 0, Real.sinh, fun t ↦ 0 + (3 / 5) * t, 1, 0, 3 / 5, 0, 1, -1, 1, 1,
    Real.log 2, Or.inr rfl, Or.inl rfl, Or.inl rfl, hasDerivAt_const _ 0, ?_,
    hasDerivAt_linear 0 (3 / 5) 0, ?_, ?_, ?_, ?_⟩
  · simpa using Real.hasDerivAt_sinh (0 + (3 / 5) * (0 : ℝ))
  · have hf := hasDerivAt_const (0 + (3 / 5) * (0 : ℝ)) (0 : ℝ)
    have hg : HasDerivAt Real.sinh 1 (0 + (3 / 5) * (0 : ℝ)) := by
      simpa using Real.hasDerivAt_sinh (0 + (3 / 5) * (0 : ℝ))
    have hy := hasDerivAt_linear 0 (3 / 5) 0
    have hΩ :=
      typeIISurface_differentiableAt (a := 1) (b := 0) (x := 0) hf.differentiableAt
        hg.differentiableAt
    refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) hΩ hy
      (typeII_g12_b_zero _ _ 1 0 _) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [typeII_surfaceDet_b_zero hf hg]; simp
    · rw [typeII_g11_b_zero]; simp
    · intro hcontra; exact absurd hcontra (by norm_num)
    · intro _ hcontra; norm_num at hcontra
    · rw [loxodromeA_neg_one_pos (by norm_num), sinh_log_two]; norm_num
    · rw [typeII_g11_b_zero, typeII_g22 (a := 1) (b := 0) (x := 0) hf hg,
        loxodromeA_neg_one_pos (by norm_num), sinh_log_two]
      simp [Real.sinh_zero]
      norm_num
  · rw [typeIIS_b_zero, loxodromeA_neg_one_pos (by norm_num), sinh_log_two]
    simp [Real.sinh_zero]
    norm_num
  · rw [typeIIS_b_zero, loxodromeA_neg_one_pos (by norm_num), sinh_log_two]
    simp [Real.sinh_zero]
    norm_num
  · intro s _
    rw [printedTypeIILoxodromeRHS_apply, printedTwistedLoxodromeExpr_apply, typeIIS_b_zero,
      loxodromeA_neg_one_pos (by norm_num), loxodromeB_neg_one, sinh_log_two]
    simp only [mul_zero, zero_mul, zero_add, Real.sinh_zero]
    have hrad : (-1 * (2 * (0 : ℝ) ^ 2 * (0 - 0) ^ 2 - ((0 : ℝ) ^ 2 - 1 ^ 2)) / 2) *
        (2 * (1 + 0) ^ 2) = -1 := by norm_num
    rw [hrad, Real.sqrt_eq_zero_of_nonpos (by norm_num)]
    norm_num

/-- Twisted (`b = 1`) counterexample refuting the literal printed Type-II loxodrome differential
equation, where both the true and printed radicands are strictly positive and the printed
denominator is nonzero. -/
theorem printedTheorem3_ode_erratum_b_one :
    ∃ f g y : ℝ → ℝ, ∃ a b x y' f' g' p q r θ : ℝ,
      b = 1 ∧ (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧
      HasDerivAt f f' (y x) ∧ HasDerivAt g g' (y x) ∧ HasDerivAt y y' x ∧
      IsLoxodromeAt (typeIISurface f g a b) y x p q r θ ∧
      (0 < (p * (2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 - (f' ^ 2 - g' ^ 2)) / 2) *
        typeIIS f g a b x (y x)) ∧
      (2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
        q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r) *
          typeIIS f g a b x (y x) ≠ 0) ∧
      (2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
        q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r)) *
          typeIIS f g a b x (y x) ≠ 0 ∧
      ∀ s ∈ ({1, -1} : Set ℝ),
        y' ≠ printedTypeIILoxodromeRHS f g y a b x f' g' p q r θ s := by
  let f : ℝ → ℝ := fun u ↦ 1 / 2 + 7 * u
  let g : ℝ → ℝ := fun u ↦ 1 / 2 + (-1) * u
  let y : ℝ → ℝ := fun t ↦ 0 + (-3 / 8) * t
  have hy0 : y 0 = 0 := by simp [y]
  have hf0 : f 0 = 1 / 2 := by simp [f]
  have hg0 : g 0 = 1 / 2 := by simp [g]
  have hS : typeIIS f g 0 1 0 (y 0) = 1 / 2 := by
    rw [typeIIS_apply, hy0, hf0, hg0]
    simp only [mul_zero, Real.cosh_zero, Real.sinh_zero]
    norm_num
  refine ⟨f, g, y, 0, 1, 0, -3 / 8, 7, -1, -1, 1, 1, Real.log 2,
    rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl,
    hasDerivAt_linear (1 / 2) 7 _, hasDerivAt_linear (1 / 2) (-1) _,
    hasDerivAt_linear 0 (-3 / 8) 0, ?_, ?_, ?_, ?_, ?_⟩
  · have hf : HasDerivAt f 7 (y 0) := hasDerivAt_linear (1 / 2) 7 _
    have hg : HasDerivAt g (-1) (y 0) := hasDerivAt_linear (1 / 2) (-1) _
    have hy : HasDerivAt y (-3 / 8) 0 := hasDerivAt_linear 0 (-3 / 8) 0
    have hΩ :=
      typeIISurface_differentiableAt (a := 0) (b := 1) (x := 0) hf.differentiableAt
        hg.differentiableAt
    have hg11 : g11 (typeIISurface f g 0 1) 0 (y 0) = 1 / 4 := by
      rw [typeII_g11, hS]; norm_num
    have hg12 : g12 (typeIISurface f g 0 1) 0 (y 0) = 4 := by
      rw [typeII_g12 hf hg, hy0, hf0, hg0]; norm_num
    have hg22 : g22 (typeIISurface f g 0 1) 0 (y 0) = 48 := by
      rw [typeII_g22 hf hg]; norm_num
    have hdet : surfaceDet (typeIISurface f g 0 1) 0 (y 0) = -4 := by
      rw [surfaceDet_def, hg11, hg12, hg22]; norm_num
    rw [isLoxodromeAt_iff_of_hasDerivAt hΩ hy, hdet, hg11, hg12, hg22]
    refine ⟨by norm_num, by norm_num, by norm_num, fun h ↦ absurd h (by norm_num), ?_,
      fun _ h ↦ absurd h (by norm_num)⟩
    intro _ _
    rw [cosh_log_two]
    rw [show |(1 : ℝ) / 4 + 4 * (-3 / 8)| = 5 / 4 by norm_num,
      show |(1 : ℝ) / 4 + 2 * 4 * (-3 / 8) + 48 * (-3 / 8) ^ 2| = 2 ^ 2 by norm_num,
      show |(1 : ℝ) / 4| = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [hS, hy0, hf0, hg0]; norm_num
  · rw [hS, loxodromeA_neg_one_pos (by norm_num), sinh_log_two, hy0, hf0, hg0]; norm_num
  · rw [hS, loxodromeA_neg_one_pos (by norm_num), sinh_log_two, hy0, hf0, hg0]; norm_num
  · intro s hs
    have h_eval : printedTypeIILoxodromeRHS f g y 0 1 0 7 (-1) (-1) 1 1 (Real.log 2) s =
        (9 / 8 + s * (15 / 16)) / (-43 / 2) := by
      rw [printedTypeIILoxodromeRHS_apply, printedTwistedLoxodromeExpr_apply, hS,
        loxodromeA_neg_one_pos (by norm_num), loxodromeB_neg_one, Real.sinh_two_mul,
        sinh_log_two, cosh_log_two, hy0, hf0, hg0]
      have hrad : (-1 * (2 * (1 : ℝ) ^ 2 * (7 * (1 / 2) - (1 / 2) * (-1)) ^ 2 -
          (7 ^ 2 - (-1) ^ 2)) / 2) * (1 / 2) = 2 ^ 2 := by norm_num
      rw [hrad, Real.sqrt_sq (by norm_num)]
      ring
    rw [h_eval]
    rcases Set.mem_insert_iff.mp hs with rfl | hs'
    · norm_num
    · rw [Set.mem_singleton_iff.mp hs']; norm_num

/-- Counterexample refuting the literal printed Type-II loxodrome differential equation. -/
theorem printedTheorem3_ode_erratum :
    ∃ f g y : ℝ → ℝ, ∃ a b x y' f' g' p q r θ : ℝ,
      (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧
      HasDerivAt f f' (y x) ∧ HasDerivAt g g' (y x) ∧ HasDerivAt y y' x ∧
      IsLoxodromeAt (typeIISurface f g a b) y x p q r θ ∧
      (2 * b ^ 2 * (f' * g (y x) - f (y x) * g') ^ 2 -
        q * r * (f' ^ 2 - g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r)) *
          typeIIS f g a b x (y x) ≠ 0 ∧
      ∀ s ∈ ({1, -1} : Set ℝ),
        y' ≠ printedTypeIILoxodromeRHS f g y a b x f' g' p q r θ s := by
  obtain ⟨f, g, y, a, b, x, y', f', g', p, q, r, θ, _, hp, hq, hr, hf, hg, hy, hlox, _, _,
    hden, hne⟩ := printedTheorem3_ode_erratum_b_one
  exact ⟨f, g, y, a, b, x, y', f', g', p, q, r, θ, hp, hq, hr, hf, hg, hy, hlox, hden, hne⟩

/-- Non-twisted (`b = 0`) counterexample refuting the literal printed Type-III loxodrome
differential equation, built from the hyperbolic-cosine profile `(cosh, 1)`. -/
theorem printedTheorem4_ode_erratum_b_zero :
    ∃ f g y : ℝ → ℝ, ∃ a x y' f' g' p q r θ : ℝ,
      (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧
      HasDerivAt f f' (y x) ∧ HasDerivAt g g' (y x) ∧ HasDerivAt y y' x ∧
      IsLoxodromeAt (typeIIISurface f g a 0) y x p q r θ ∧
      (2 * (0 : ℝ) ^ 2 * (f (y x) * g' - f' * g (y x)) ^ 2 -
        q * r * (f' ^ 2 + g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r) *
          typeIIIS f g a 0 x (y x) ≠ 0) ∧
      (2 * (0 : ℝ) ^ 2 * (f (y x) * g' - f' * g (y x)) ^ 2 -
        q * r * (f' ^ 2 + g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r)) *
          printedTypeIIIS f g a 0 x (y x) ≠ 0 ∧
      ∀ s ∈ ({1, -1} : Set ℝ),
        y' ≠ printedTypeIIILoxodromeRHS f g y a 0 x f' g' p q r θ s := by
  set c : ℝ := Real.cosh 1
  set s₁ : ℝ := Real.sinh 1
  set k : ℝ := (1 + c) / s₁ * (5 / 3)
  have hc_pos : 0 < c := Real.cosh_pos 1
  have hs₁_pos : 0 < s₁ := Real.sinh_pos_iff.mpr one_pos
  have hk_pos : 0 < k := mul_pos (div_pos (by linarith) hs₁_pos) (by norm_num)
  have hS_print : printedTypeIIIS Real.cosh (fun _ ↦ 1) 1 0 0 1 = -2 * (1 + c ^ 2) := by
    rw [printedTypeIIIS_apply]
    simp only [mul_zero, add_zero, Real.cos_zero, Real.sin_zero, Real.cosh_zero]
    dsimp only [c]
    ring
  refine ⟨Real.cosh, fun _ ↦ 1, fun t ↦ 1 + k * t, 1, 0, k, s₁, 0, -1, 1, -1, Real.log 2,
    Or.inr rfl, Or.inl rfl, Or.inr rfl, ?_, hasDerivAt_const _ 1,
    hasDerivAt_linear 1 k 0, ?_, ?_, ?_, ?_⟩
  · simpa [s₁] using Real.hasDerivAt_cosh (1 + k * (0 : ℝ))
  · have hf : HasDerivAt Real.cosh s₁ (1 + k * (0 : ℝ)) := by
      simpa [s₁] using Real.hasDerivAt_cosh (1 + k * (0 : ℝ))
    have hg := hasDerivAt_const (1 + k * (0 : ℝ)) (1 : ℝ)
    have hy := hasDerivAt_linear 1 k 0
    have hΩ :=
      typeIIISurface_differentiableAt (a := 1) (b := 0) (x := 0) hf.differentiableAt
        hg.differentiableAt
    have hqr : (1 : ℝ) * (-1) = -1 := by norm_num
    refine isLoxodromeAt_of_g12_zero (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) hΩ hy
      (typeIII_g12_b_zero _ _ 1 0 _) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [typeIII_surfaceDet_b_zero hf hg]
      simp only [mul_zero, add_zero]
      have hsq : 0 < (1 + c) ^ 2 * (s₁ ^ 2 + 0 ^ 2) := by positivity
      linarith
    · rw [typeIII_g11_b_zero]
      simp only [mul_zero, add_zero]
      have hsq : 0 < (1 + c) ^ 2 := by positivity
      linarith
    · intro hcontra; exact absurd hcontra (by norm_num)
    · intro _ _; rw [sinh_log_two]; norm_num
    · rw [loxodromeA_neg_one_neg hqr, cosh_log_two]; norm_num
    · rw [typeIII_g11_b_zero, typeIII_g22 (a := 1) (b := 0) (x := 0) hf hg,
        loxodromeA_neg_one_neg hqr, cosh_log_two]
      simp only [mul_zero, add_zero, one_mul]
      dsimp only [k, c]
      field_simp [hs₁_pos.ne']
      ring
  · have hqr : (1 : ℝ) * (-1) = -1 := by norm_num
    rw [typeIIIS_b_zero, loxodromeA_neg_one_neg hqr, cosh_log_two]
    simp only [mul_zero, add_zero, zero_pow two_ne_zero, zero_mul]
    have hden_eq :
        0 - 1 * (-1) * s₁ ^ 2 * (-(-1) * (5 / 4) ^ 2 + 1 * (-1)) *
          (-2 * (1 + c) ^ 2) = -(9 / 8) * s₁ ^ 2 * (1 + c) ^ 2 := by
      dsimp only [c]; ring
    rw [hden_eq]
    have hprod : 0 < s₁ ^ 2 * (1 + c) ^ 2 := by positivity
    intro h0
    linarith
  · have hqr : (1 : ℝ) * (-1) = -1 := by norm_num
    simp only [mul_zero, add_zero]
    rw [hS_print, loxodromeA_neg_one_neg hqr, cosh_log_two]
    have hden_eq :
        (2 * (0 : ℝ) ^ 2 * (0 - s₁ * 1) ^ 2 -
            1 * (-1) * (s₁ ^ 2 + 0 ^ 2) * (-(-1) * (5 / 4) ^ 2 + 1 * (-1))) *
          (-2 * (1 + c ^ 2)) = -(9 / 8) * s₁ ^ 2 * (1 + c ^ 2) := by ring
    rw [hden_eq]
    have hpos : 0 < s₁ ^ 2 * (1 + c ^ 2) := by positivity
    intro h0
    linarith
  · intro s _
    have hqr : (1 : ℝ) * (-1) = -1 := by norm_num
    rw [printedTypeIIILoxodromeRHS_apply, printedTwistedLoxodromeExpr_apply]
    simp only [mul_zero, add_zero]
    rw [hS_print, loxodromeA_neg_one_neg hqr, loxodromeB_neg_one, cosh_log_two]
    have hrad :
        (-1 * (2 * (0 : ℝ) ^ 2 * (0 - s₁ * 1) ^ 2 - (s₁ ^ 2 + 0 ^ 2)) / 2) *
          (-2 * (1 + c ^ 2)) = -(s₁ ^ 2 * (1 + c ^ 2)) := by ring
    rw [hrad, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (by positivity))]
    simp only [zero_mul, mul_zero, add_zero, zero_div]
    exact hk_pos.ne'

/-- Twisted (`b = 1`) counterexample refuting the literal printed Type-III loxodrome differential
equation, where both the true and printed radicands are strictly positive and the printed
denominator is nonzero. -/
theorem printedTheorem4_ode_erratum_b_one :
    ∃ f g y : ℝ → ℝ, ∃ a b x y' f' g' p q r θ : ℝ,
      b = 1 ∧ (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧
      HasDerivAt f f' (y x) ∧ HasDerivAt g g' (y x) ∧ HasDerivAt y y' x ∧
      IsLoxodromeAt (typeIIISurface f g a b) y x p q r θ ∧
      (0 < (p * (2 * b ^ 2 * (f (y x) * g' - f' * g (y x)) ^ 2 - (f' ^ 2 + g' ^ 2)) / 2) *
        printedTypeIIIS f g a b x (y x)) ∧
      (2 * b ^ 2 * (f (y x) * g' - f' * g (y x)) ^ 2 -
        q * r * (f' ^ 2 + g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r) *
          typeIIIS f g a b x (y x) ≠ 0) ∧
      (2 * b ^ 2 * (f (y x) * g' - f' * g (y x)) ^ 2 -
        q * r * (f' ^ 2 + g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r)) *
          printedTypeIIIS f g a b x (y x) ≠ 0 ∧
      ∀ s ∈ ({1, -1} : Set ℝ),
        y' ≠ printedTypeIIILoxodromeRHS f g y a b x f' g' p q r θ s := by
  let f : ℝ → ℝ := fun u ↦ 1 + 3 * u
  let g : ℝ → ℝ := fun u ↦ 2 + 2 * u
  let y : ℝ → ℝ := fun t ↦ 0 + (-8) * t
  have hy0 : y 0 = 0 := by simp [y]
  have hf0 : f 0 = 1 := by simp [f]
  have hg0 : g 0 = 2 := by simp [g]
  have hS : typeIIIS f g 0 1 0 (y 0) = 8 := by
    rw [typeIIIS_apply, hy0, hf0, hg0]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  have hS_print : printedTypeIIIS f g 0 1 0 (y 0) = 16 := by
    rw [printedTypeIIIS_apply, hy0, hf0, hg0]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, Real.cosh_zero]
    norm_num
  refine ⟨f, g, y, 0, 1, 0, -8, 3, 2, 1, 1, 1, Real.arccos (3 / 5),
    rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    hasDerivAt_linear 1 3 _, hasDerivAt_linear 2 2 _, hasDerivAt_linear 0 (-8) 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hf : HasDerivAt f 3 (y 0) := hasDerivAt_linear 1 3 _
    have hg : HasDerivAt g 2 (y 0) := hasDerivAt_linear 2 2 _
    have hy : HasDerivAt y (-8) 0 := hasDerivAt_linear 0 (-8) 0
    have hΩ :=
      typeIIISurface_differentiableAt (a := 0) (b := 1) (x := 0) hf.differentiableAt
        hg.differentiableAt
    have hg11 : g11 (typeIIISurface f g 0 1) 0 (y 0) = 4 := by
      rw [typeIII_g11, hS]; norm_num
    have hg12 : g12 (typeIIISurface f g 0 1) 0 (y 0) = -4 := by
      rw [typeIII_g12 hf hg, hy0, hf0, hg0]; norm_num
    have hg22 : g22 (typeIIISurface f g 0 1) 0 (y 0) = 13 := by
      rw [typeIII_g22 hf hg]; norm_num
    have hdet : surfaceDet (typeIIISurface f g 0 1) 0 (y 0) = 36 := by
      rw [surfaceDet_def, hg11, hg12, hg22]; norm_num
    rw [isLoxodromeAt_iff_of_hasDerivAt hΩ hy, hdet, hg11, hg12, hg22]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_,
      fun h ↦ absurd h (by norm_num), fun h ↦ absurd h (by norm_num)⟩
    intro _
    refine ⟨rfl, rfl, ?_⟩
    rw [cos_arccos_three_fifths]
    rw [show |(4 : ℝ) + 2 * (-4) * (-8) + 13 * (-8) ^ 2| = 30 ^ 2 by norm_num,
      show |(4 : ℝ)| = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [hS_print, hy0, hf0, hg0]; norm_num
  · rw [hS, loxodromeA_one, sin_arccos_three_fifths, hy0, hf0, hg0]; norm_num
  · rw [hS_print, loxodromeA_one, sin_arccos_three_fifths, hy0, hf0, hg0]; norm_num
  · intro s hs
    have hs2 : s ^ 2 = 1 := by
      rcases Set.mem_insert_iff.mp hs with rfl | hs'
      · norm_num
      · rw [Set.mem_singleton_iff.mp hs']; norm_num
    have h_eval : printedTypeIIILoxodromeRHS f g y 0 1 0 3 2 1 1 1 (Real.arccos (3 / 5)) s =
        (1024 / 25 + s * (192 / 25) * Real.sqrt 152) / (10928 / 25) := by
      rw [printedTypeIIILoxodromeRHS_apply, printedTwistedLoxodromeExpr_apply, hS_print,
        loxodromeA_one, loxodromeB_one, Real.sin_two_mul, sin_arccos_three_fifths,
        cos_arccos_three_fifths, hy0, hf0, hg0]
      have hrad : (1 * (2 * (1 : ℝ) ^ 2 * (1 * 2 - 3 * 2) ^ 2 - (3 ^ 2 + 2 ^ 2)) / 2) * 16 =
          152 := by norm_num
      rw [hrad]
      ring
    rw [h_eval]
    intro heq
    have hlin : s * Real.sqrt 152 = -(88448 / 192) := by
      have h1 : 1024 / 25 + s * (192 / 25) * Real.sqrt 152 = (-8 : ℝ) * (10928 / 25) :=
        (div_eq_iff (by norm_num)).mp heq.symm
      linarith
    have hsq : (s * Real.sqrt 152) ^ 2 = (-(88448 / 192) : ℝ) ^ 2 := by rw [hlin]
    rw [mul_pow, hs2, one_mul, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Counterexample refuting the literal printed Type-III loxodrome differential equation. -/
theorem printedTheorem4_ode_erratum :
    ∃ f g y : ℝ → ℝ, ∃ a b x y' f' g' p q r θ : ℝ,
      (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1) ∧
      HasDerivAt f f' (y x) ∧ HasDerivAt g g' (y x) ∧ HasDerivAt y y' x ∧
      IsLoxodromeAt (typeIIISurface f g a b) y x p q r θ ∧
      (2 * b ^ 2 * (f (y x) * g' - f' * g (y x)) ^ 2 -
        q * r * (f' ^ 2 + g' ^ 2) * (-p * loxodromeA p q r θ ^ 2 + q * r)) *
          printedTypeIIIS f g a b x (y x) ≠ 0 ∧
      ∀ s ∈ ({1, -1} : Set ℝ),
        y' ≠ printedTypeIIILoxodromeRHS f g y a b x f' g' p q r θ s := by
  obtain ⟨f, g, y, a, b, x, y', f', g', p, q, r, θ, _, hp, hq, hr, hf, hg, hy, hlox, _, _,
    hden, hne⟩ := printedTheorem4_ode_erratum_b_one
  exact ⟨f, g, y, a, b, x, y', f', g', p, q, r, θ, hp, hq, hr, hf, hg, hy, hlox, hden, hne⟩

end SourceErrataCounterexamples

end Papers.arxiv_2111_11147
