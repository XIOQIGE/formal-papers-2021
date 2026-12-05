module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Balisacan, Monique Chyba, Corey
   Shanbrom, George Wilkens, "Geometric methods for efficient planar swimming of copepod
   nauplii", arXiv:2104.09610 (v1), https://arxiv.org/abs/2104.09610, DOI:
   https://doi.org/10.3390/mi12060706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09610.Model
public import Papers.arxiv_2104_09610.LieBrackets
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Proposition 3.5 Abnormal Extremals

This module formalizes genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 5)` demonstrating
the two source discrepancies in Proposition 3.5 of `arXiv:2104.09610v1`:
1. In the printed adjoint covector `p¹(t)` (`copepod_draft_v.arxiv.afterreviews.tex`, line 570),
   the coefficient `-102 c₂` of `sin((2/5) t + φ₀)` in the fifth component `p₅¹(t)` causes
   `(q¹₊(t), p¹(t))` to violate both the abnormal constraint `⟪p, F₂(q)⟫ = 0` (Eq. (16))
   and Hamilton's adjoint equation `ṗ₅ = -∂H_a/∂θ₂` (the true coefficient is `-10 c₂`).
2. Proposition 3.5 prints a single covector formula `p¹(t)` for both the `+` and `-` branches of
   `q¹(t)`, whereas `p¹(t)` applies only to the `+` branch (`θ₂ = t + 2 arctan 2 - 2π n`) and
   violates the abnormal constraint `⟪p, F₁(q)⟫ = 0` (Eq. (15)) along the `-` branch
   (`θ₂ = t - 2 arctan 2 - 2π n`).

## Main declarations
- `Papers.arxiv_2104_09610.printedAbnormalQ1Plus`,
  `Papers.arxiv_2104_09610.printedAbnormalQ1Minus`: `+` and `-` branches of `q¹(t)` in Prop. 3.5.
- `Papers.arxiv_2104_09610.printedAbnormalP1`: printed covector `p¹(t)` (`-102 c₂` in `p₅¹`).
- `Papers.arxiv_2104_09610.printedAbnormalP1_violates_abnormal2`: `⟪p¹(t), F₂(q¹₊(t))⟫ ≠ 0`.
- `Papers.arxiv_2104_09610.printedAbnormalP1_violates_adjoint_ode`: `ṗ₅¹(0) ≠ -∂H_a/∂θ₂`.
- `Papers.arxiv_2104_09610.printedAbnormalP1_violates_minus_branch`: `⟪p¹(0), F₁(q¹₋(0))⟫ ≠ 0`.

## Source correspondence
- `copepod_draft_v.arxiv.afterreviews.tex`: Section 3.2, Proposition 3.5
  (lines 554–588) and abnormal constraints (Eqs. (15)–(16), lines 545–546).

## Formalization notes
See `README.md` (`## Formalization Notes`) for both discrepancies in Proposition 3.5.
-/

namespace Papers.arxiv_2104_09610

open Real

public section

/-- The `+` branch of the singular state curve `q¹(t)` from Proposition 3.5
(`θ₂ = t + 2 arctan 2 - 2π n`). -/
noncomputable def printedAbnormalQ1Plus (n : ℤ) (x₀ y₀ φ₀ t : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  let cx := x₀ + (Real.sqrt 5 / 6) * Real.cos (Real.arctan 2 + φ₀)
  let cy := y₀ + (Real.sqrt 5 / 6) * Real.sin (Real.arctan 2 + φ₀)
  mkState5 (-(Real.sqrt 5 / 6) * Real.cos ((2 / 5 : ℝ) * t + Real.arctan 2 + φ₀) + cx)
    (-(Real.sqrt 5 / 6) * Real.sin ((2 / 5 : ℝ) * t + Real.arctan 2 + φ₀) + cy)
    (-(3 / 5 : ℝ) * t + φ₀) t (t + 2 * Real.arctan 2 - 2 * Real.pi * n)

/-- Definitional unfolding of `printedAbnormalQ1Plus`. -/
theorem printedAbnormalQ1Plus_def (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    printedAbnormalQ1Plus n x₀ y₀ φ₀ t = mkState5
      (-(Real.sqrt 5 / 6) * Real.cos ((2 / 5 : ℝ) * t + Real.arctan 2 + φ₀) +
        (x₀ + (Real.sqrt 5 / 6) * Real.cos (Real.arctan 2 + φ₀)))
      (-(Real.sqrt 5 / 6) * Real.sin ((2 / 5 : ℝ) * t + Real.arctan 2 + φ₀) +
        (y₀ + (Real.sqrt 5 / 6) * Real.sin (Real.arctan 2 + φ₀)))
      (-(3 / 5 : ℝ) * t + φ₀) t (t + 2 * Real.arctan 2 - 2 * Real.pi * n) := by rfl

@[simp] theorem printedAbnormalQ1Plus_apply_zero (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    printedAbnormalQ1Plus n x₀ y₀ φ₀ t 0 = -(Real.sqrt 5 / 6) *
      Real.cos ((2 / 5 : ℝ) * t + Real.arctan 2 + φ₀) +
      (x₀ + (Real.sqrt 5 / 6) * Real.cos (Real.arctan 2 + φ₀)) := by rfl
@[simp] theorem printedAbnormalQ1Plus_apply_one (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    printedAbnormalQ1Plus n x₀ y₀ φ₀ t 1 = -(Real.sqrt 5 / 6) *
      Real.sin ((2 / 5 : ℝ) * t + Real.arctan 2 + φ₀) +
      (y₀ + (Real.sqrt 5 / 6) * Real.sin (Real.arctan 2 + φ₀)) := by rfl
@[simp] theorem printedAbnormalQ1Plus_apply_two (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    printedAbnormalQ1Plus n x₀ y₀ φ₀ t 2 = -(3 / 5 : ℝ) * t + φ₀ := by rfl
@[simp] theorem printedAbnormalQ1Plus_apply_three (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    printedAbnormalQ1Plus n x₀ y₀ φ₀ t 3 = t := by rfl
@[simp] theorem printedAbnormalQ1Plus_apply_four (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    printedAbnormalQ1Plus n x₀ y₀ φ₀ t 4 = t + 2 * Real.arctan 2 - 2 * Real.pi * n := by rfl

/-- The `-` branch of the singular state curve `q¹(t)` from Proposition 3.5
(`θ₂ = t - 2 arctan 2 - 2π n`). -/
noncomputable def printedAbnormalQ1Minus (n : ℤ) (x₀ y₀ φ₀ t : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  let cx := x₀ + (Real.sqrt 5 / 6) * Real.cos (-Real.arctan 2 + φ₀)
  let cy := y₀ + (Real.sqrt 5 / 6) * Real.sin (-Real.arctan 2 + φ₀)
  mkState5 (-(Real.sqrt 5 / 6) * Real.cos ((2 / 5 : ℝ) * t - Real.arctan 2 + φ₀) + cx)
    (-(Real.sqrt 5 / 6) * Real.sin ((2 / 5 : ℝ) * t - Real.arctan 2 + φ₀) + cy)
    (-(3 / 5 : ℝ) * t + φ₀) t (t - 2 * Real.arctan 2 - 2 * Real.pi * n)

/-- Definitional unfolding of `printedAbnormalQ1Minus`. -/
theorem printedAbnormalQ1Minus_def (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    printedAbnormalQ1Minus n x₀ y₀ φ₀ t = mkState5
      (-(Real.sqrt 5 / 6) * Real.cos ((2 / 5 : ℝ) * t - Real.arctan 2 + φ₀) +
        (x₀ + (Real.sqrt 5 / 6) * Real.cos (-Real.arctan 2 + φ₀)))
      (-(Real.sqrt 5 / 6) * Real.sin ((2 / 5 : ℝ) * t - Real.arctan 2 + φ₀) +
        (y₀ + (Real.sqrt 5 / 6) * Real.sin (-Real.arctan 2 + φ₀)))
      (-(3 / 5 : ℝ) * t + φ₀) t (t - 2 * Real.arctan 2 - 2 * Real.pi * n) := by rfl

@[simp] theorem printedAbnormalQ1Minus_apply_zero (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    printedAbnormalQ1Minus n x₀ y₀ φ₀ t 0 = -(Real.sqrt 5 / 6) *
      Real.cos ((2 / 5 : ℝ) * t - Real.arctan 2 + φ₀) +
      (x₀ + (Real.sqrt 5 / 6) * Real.cos (-Real.arctan 2 + φ₀)) := by rfl
@[simp] theorem printedAbnormalQ1Minus_apply_one (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    printedAbnormalQ1Minus n x₀ y₀ φ₀ t 1 = -(Real.sqrt 5 / 6) *
      Real.sin ((2 / 5 : ℝ) * t - Real.arctan 2 + φ₀) +
      (y₀ + (Real.sqrt 5 / 6) * Real.sin (-Real.arctan 2 + φ₀)) := by rfl
@[simp] theorem printedAbnormalQ1Minus_apply_two (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    printedAbnormalQ1Minus n x₀ y₀ φ₀ t 2 = -(3 / 5 : ℝ) * t + φ₀ := by rfl
@[simp] theorem printedAbnormalQ1Minus_apply_three (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    printedAbnormalQ1Minus n x₀ y₀ φ₀ t 3 = t := by rfl
@[simp] theorem printedAbnormalQ1Minus_apply_four (n : ℤ) (x₀ y₀ φ₀ t : ℝ) :
    printedAbnormalQ1Minus n x₀ y₀ φ₀ t 4 = t - 2 * Real.arctan 2 - 2 * Real.pi * n := by rfl

/-- The printed adjoint covector trajectory `p¹(t)` from Proposition 3.5, including the
printed `-102 c₂` coefficient in the fifth component. -/
noncomputable def printedAbnormalP1 (c₁ c₂ φ₀ t : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  mkState5 c₁ c₂
    ((1 / 6 : ℝ) * ((-2 * c₁ + c₂) * Real.cos ((2 / 5 : ℝ) * t + φ₀) -
      (c₁ + 2 * c₂) * Real.sin ((2 / 5 : ℝ) * t + φ₀)))
    ((1 / 36 : ℝ) * ((-2 * c₁ + 11 * c₂) * Real.cos ((2 / 5 : ℝ) * t + φ₀) -
      (11 * c₁ + 2 * c₂) * Real.sin ((2 / 5 : ℝ) * t + φ₀)))
    ((1 / 36 : ℝ) * ((-10 * c₁ - 5 * c₂) * Real.cos ((2 / 5 : ℝ) * t + φ₀) +
      (5 * c₁ - 102 * c₂) * Real.sin ((2 / 5 : ℝ) * t + φ₀)))

/-- Definitional unfolding of `printedAbnormalP1`. -/
theorem printedAbnormalP1_def (c₁ c₂ φ₀ t : ℝ) :
    printedAbnormalP1 c₁ c₂ φ₀ t = mkState5 c₁ c₂
      ((1 / 6 : ℝ) * ((-2 * c₁ + c₂) * Real.cos ((2 / 5 : ℝ) * t + φ₀) -
        (c₁ + 2 * c₂) * Real.sin ((2 / 5 : ℝ) * t + φ₀)))
      ((1 / 36 : ℝ) * ((-2 * c₁ + 11 * c₂) * Real.cos ((2 / 5 : ℝ) * t + φ₀) -
        (11 * c₁ + 2 * c₂) * Real.sin ((2 / 5 : ℝ) * t + φ₀)))
      ((1 / 36 : ℝ) * ((-10 * c₁ - 5 * c₂) * Real.cos ((2 / 5 : ℝ) * t + φ₀) +
        (5 * c₁ - 102 * c₂) * Real.sin ((2 / 5 : ℝ) * t + φ₀))) := by rfl

@[simp] theorem printedAbnormalP1_apply_zero (c₁ c₂ φ₀ t : ℝ) :
    printedAbnormalP1 c₁ c₂ φ₀ t 0 = c₁ := by rfl
@[simp] theorem printedAbnormalP1_apply_one (c₁ c₂ φ₀ t : ℝ) :
    printedAbnormalP1 c₁ c₂ φ₀ t 1 = c₂ := by rfl
@[simp] theorem printedAbnormalP1_apply_two (c₁ c₂ φ₀ t : ℝ) :
    printedAbnormalP1 c₁ c₂ φ₀ t 2 = (1 / 6 : ℝ) * ((-2 * c₁ + c₂) *
      Real.cos ((2 / 5 : ℝ) * t + φ₀) - (c₁ + 2 * c₂) * Real.sin ((2 / 5 : ℝ) * t + φ₀)) := by rfl
@[simp] theorem printedAbnormalP1_apply_three (c₁ c₂ φ₀ t : ℝ) :
    printedAbnormalP1 c₁ c₂ φ₀ t 3 = (1 / 36 : ℝ) * ((-2 * c₁ + 11 * c₂) *
      Real.cos ((2 / 5 : ℝ) * t + φ₀) - (11 * c₁ + 2 * c₂) * Real.sin ((2 / 5 : ℝ) * t + φ₀)) := by
  rfl
@[simp] theorem printedAbnormalP1_apply_four (c₁ c₂ φ₀ t : ℝ) :
    printedAbnormalP1 c₁ c₂ φ₀ t 4 = (1 / 36 : ℝ) * ((-10 * c₁ - 5 * c₂) *
      Real.cos ((2 / 5 : ℝ) * t + φ₀) + (5 * c₁ - 102 * c₂) * Real.sin ((2 / 5 : ℝ) * t + φ₀)) := by
  rfl

private lemma inner_euclidean5 (p q : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 + p 3 * q 3 + p 4 * q 4 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_five]; ring

private lemma sin_two_mul_arctan_two : Real.sin (2 * Real.arctan 2) = 4 / 5 := by
  rw [show 2 * Real.arctan 2 = Real.arctan 2 + Real.arctan 2 by ring,
    Real.sin_add, Real.sin_arctan, Real.cos_arctan]
  field_simp; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 2 ^ 2 by norm_num)]

private lemma cos_two_mul_arctan_two : Real.cos (2 * Real.arctan 2) = -(3 / 5 : ℝ) := by
  rw [show 2 * Real.arctan 2 = Real.arctan 2 + Real.arctan 2 by ring,
    Real.cos_add, Real.sin_arctan, Real.cos_arctan]
  field_simp; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 2 ^ 2 by norm_num)]

private lemma sin_four_mul_arctan_two : Real.sin (4 * Real.arctan 2) = -(24 / 25 : ℝ) := by
  rw [show 4 * Real.arctan 2 = 2 * Real.arctan 2 + 2 * Real.arctan 2 by ring,
    Real.sin_add, sin_two_mul_arctan_two, cos_two_mul_arctan_two]; ring

private lemma cos_four_mul_arctan_two : Real.cos (4 * Real.arctan 2) = -(7 / 25 : ℝ) := by
  rw [show 4 * Real.arctan 2 = 2 * Real.arctan 2 + 2 * Real.arctan 2 by ring,
    Real.cos_add, sin_two_mul_arctan_two, cos_two_mul_arctan_two]; ring

/-- **Counterexample 1a (Abnormal constraint violation from `-102 c₂`)**: For `n = 0`, `x₀ = 0`,
`y₀ = 0`, `φ₀ = 0`, and `(c₁, c₂) = (0, 1) ≠ (0, 0)`, at `t = 5π / 4` the printed curve
`(q¹₊(t), p¹(t))` satisfies `⟪p¹(t), F₂(q¹₊(t))⟫ = -23 / 9 ≠ 0`, violating Eq. (16). -/
theorem printedAbnormalP1_violates_abnormal2 :
    inner ℝ (printedAbnormalP1 0 1 0 (5 * Real.pi / 4))
        (copepodF2 (printedAbnormalQ1Plus 0 0 0 0 (5 * Real.pi / 4))) = -(23 / 9 : ℝ) ∧
      inner ℝ (printedAbnormalP1 0 1 0 (5 * Real.pi / 4))
        (copepodF2 (printedAbnormalQ1Plus 0 0 0 0 (5 * Real.pi / 4))) ≠ 0 := by
  have hval : inner ℝ (printedAbnormalP1 0 1 0 (5 * Real.pi / 4))
      (copepodF2 (printedAbnormalQ1Plus 0 0 0 0 (5 * Real.pi / 4))) = -(23 / 9 : ℝ) := by
    rw [inner_euclidean5]
    simp only [printedAbnormalP1_apply_zero, printedAbnormalP1_apply_one,
      printedAbnormalP1_apply_two, printedAbnormalP1_apply_three, printedAbnormalP1_apply_four,
      copepodF2_apply_one, copepodF2_apply_two, copepodF2_apply_three, copepodF2_apply_four,
      printedAbnormalQ1Plus_apply_two, printedAbnormalQ1Plus_apply_three,
      printedAbnormalQ1Plus_apply_four, Int.cast_zero]
    rw [show (2 / 5 : ℝ) * (5 * Real.pi / 4) + 0 = Real.pi / 2 by ring,
      show 5 * Real.pi / 4 - (5 * Real.pi / 4 + 2 * Real.arctan 2 - 2 * Real.pi * 0) =
        -(2 * Real.arctan 2) by ring,
      show 5 * Real.pi / 4 - 2 * (5 * Real.pi / 4 + 2 * Real.arctan 2 - 2 * Real.pi * 0) -
        (-(3 / 5 : ℝ) * (5 * Real.pi / 4) + 0) = -(Real.pi / 2 + 4 * Real.arctan 2) by ring,
      show 2 * (5 * Real.pi / 4) - (5 * Real.pi / 4 + 2 * Real.arctan 2 - 2 * Real.pi * 0) +
        (-(3 / 5 : ℝ) * (5 * Real.pi / 4) + 0) = Real.pi / 2 - 2 * Real.arctan 2 by ring,
      show (5 * Real.pi / 4 + 2 * Real.arctan 2 - 2 * Real.pi * 0) +
        (-(3 / 5 : ℝ) * (5 * Real.pi / 4) + 0) = Real.pi / 2 + 2 * Real.arctan 2 by ring,
      show 5 * Real.pi / 4 + (-(3 / 5 : ℝ) * (5 * Real.pi / 4) + 0) = Real.pi / 2 by ring,
      Real.cos_neg, Real.cos_neg, Real.cos_add, Real.cos_add, Real.cos_sub, Real.cos_pi_div_two,
      Real.sin_pi_div_two, cos_two_mul_arctan_two, sin_two_mul_arctan_two, sin_four_mul_arctan_two]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

private lemma hasDerivAt_const_add_mul (a b x : ℝ) : HasDerivAt (fun s : ℝ ↦ a + b * s) b x := by
  simpa only [mul_one, id_eq] using ((hasDerivAt_id x).const_mul b).const_add a

private lemma hasDerivAt_sin_add_mul (a b x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (a + b * s)) (b * Real.cos (a + b * x)) x := by
  have h := (Real.hasDerivAt_sin (a + b * x)).comp x (hasDerivAt_const_add_mul a b x)
  rwa [show Real.cos (a + b * x) * b = b * Real.cos (a + b * x) by ring] at h

private lemma hasDerivAt_cos_add_mul (a b x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (a + b * s)) (-b * Real.sin (a + b * x)) x := by
  have h := (Real.hasDerivAt_cos (a + b * x)).comp x (hasDerivAt_const_add_mul a b x)
  rwa [show -Real.sin (a + b * x) * b = -b * Real.sin (a + b * x) by ring] at h

private lemma hasDerivAt_sin_neg_add_mul (a b x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (-(a + b * s))) (-b * Real.cos (-(a + b * x))) x := by
  have h := (Real.hasDerivAt_sin (-(a + b * x))).comp x (hasDerivAt_const_add_mul a b x).neg
  rwa [show Real.cos (-(a + b * x)) * -b = -b * Real.cos (-(a + b * x)) by ring] at h

private lemma hasDerivAt_cos_neg_add_mul (a b x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (-(a + b * s))) (b * Real.sin (-(a + b * x))) x := by
  have h := (Real.hasDerivAt_cos (-(a + b * x))).comp x (hasDerivAt_const_add_mul a b x).neg
  rwa [show -Real.sin (-(a + b * x)) * -b = b * Real.sin (-(a + b * x)) by ring] at h

private noncomputable def sumF0Num (s : ℝ) : ℝ :=
  -(2 * Real.sin (-(4 * Real.arctan 2 + 2 * s)) - 2 * Real.sin (-(2 * Real.arctan 2 + 1 * s)) +
    10 * Real.sin (2 * Real.arctan 2 + 1 * s))

private noncomputable def sumF1Num (s : ℝ) : ℝ :=
  -(2 * Real.cos (-(4 * Real.arctan 2 + 2 * s)) + 2 * Real.cos (-(2 * Real.arctan 2 + 1 * s)) -
    10 * Real.cos (2 * Real.arctan 2 + 1 * s) - 10)

private lemma hasDerivAt_div_copepodDenom {num : ℝ → ℝ} {num' : ℝ} (v0 vd0 res : ℝ)
    (hnum : HasDerivAt num num' 0) (h0 : num 0 = v0) (hd0 : num' = vd0)
    (hres : (vd0 * -(432 / 5 : ℝ) - v0 * -(96 / 5 : ℝ)) / (-(432 / 5 : ℝ)) ^ 2 = res) :
    HasDerivAt (fun s ↦ num s / (24 * (Real.cos (-(2 * Real.arctan 2 + 1 * s)) - 3))) res 0 := by
  have hden : HasDerivAt (fun s ↦ 24 * (Real.cos (-(2 * Real.arctan 2 + 1 * s)) - 3))
      (-(96 / 5 : ℝ)) 0 := by
    convert ((hasDerivAt_cos_neg_add_mul (2 * Real.arctan 2) 1 0).sub
      (hasDerivAt_const 0 (3 : ℝ))).const_mul 24 using 1
    simp only [mul_zero, add_zero, Real.sin_neg, sin_two_mul_arctan_two]; norm_num
  rw [← hres]; convert hnum.div hden (by simp [cos_two_mul_arctan_two]; norm_num) using 1
  simp only [mul_zero, add_zero, Real.cos_neg, cos_two_mul_arctan_two, h0, hd0]; norm_num

private lemma fderiv_copepodF1_plus_copepodF2_single4 :
    fderiv ℝ copepodF1 (printedAbnormalQ1Plus 0 0 0 0 0) (EuclideanSpace.single 4 1) +
        fderiv ℝ copepodF2 (printedAbnormalQ1Plus 0 0 0 0 0) (EuclideanSpace.single 4 1) =
      mkState5 (-(1 / 10 : ℝ)) (2 / 15 : ℝ) (-(2 / 15 : ℝ)) 0 0 := by
  let q₀ := printedAbnormalQ1Plus 0 0 0 0 0
  let v := EuclideanSpace.single (𝕜 := ℝ) (4 : Fin 5) (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 5) := fun s ↦ mkState5 0 0 0 0 (2 * Real.arctan 2 + 1 * s)
  have hγ0 : γ 0 = q₀ := by apply state5_ext <;> simp [γ, q₀, printedAbnormalQ1Plus]
  have hγ_pi : HasDerivAt (fun s ↦ (γ s).ofLp) v.ofLp 0 := by
    have hcoord : ∀ i : Fin 5, HasDerivAt (fun s ↦ (γ s).ofLp i) (v.ofLp i) 0 := fun i ↦ by
      fin_cases i
      all_goals try (simpa [γ, v, EuclideanSpace.single] using hasDerivAt_const 0 (0 : ℝ))
      simpa [γ, v, EuclideanSpace.single] using
        (hasDerivAt_id (0 : ℝ)).const_add (2 * Real.arctan 2)
    have hf := (hasFDerivAt_pi.mpr fun i ↦ (hcoord i).hasFDerivAt).hasDerivAt
    convert hf using 1; ext i; fin_cases i <;> simp
  have hγ : HasDerivAt γ v 0 :=
    (EuclideanSpace.equiv (Fin 5) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hγ_pi
  have hsum : HasDerivAt (fun s ↦ copepodF1 (γ s) + copepodF2 (γ s))
      (fderiv ℝ copepodF1 q₀ v + fderiv ℝ copepodF2 q₀ v) 0 := by
    have hd1 := ((contDiff_copepodF1.differentiable (by simp)) (γ 0)).hasFDerivAt
    have hd2 := ((contDiff_copepodF2.differentiable (by simp)) (γ 0)).hasFDerivAt
    rw [← hγ0]; exact (hd1.comp_hasDerivAt 0 hγ).add (hd2.comp_hasDerivAt 0 hγ)
  have hc0 : HasDerivAt (fun s ↦ (copepodF1 (γ s) + copepodF2 (γ s)) 0) (-(1 / 10 : ℝ)) 0 := by
    have heq : (fun s ↦ (copepodF1 (γ s) + copepodF2 (γ s)) 0) =
        fun s ↦ sumF0Num s / (24 * (Real.cos (-(2 * Real.arctan 2 + 1 * s)) - 3)) := by
      ext s; simp only [γ, sumF0Num, WithLp.ofLp_add, Pi.add_apply, copepodF1_apply_zero,
        copepodF2_apply_zero, mkState5_apply_two, mkState5_apply_three, mkState5_apply_four,
        add_zero, sub_zero, Real.sin_zero]
      rw [show 0 - 2 * (2 * Real.arctan 2 + 1 * s) = -(4 * Real.arctan 2 + 2 * s) by ring,
        show 2 * 0 - (2 * Real.arctan 2 + 1 * s) = -(2 * Real.arctan 2 + 1 * s) by ring,
        show 0 - (2 * Real.arctan 2 + 1 * s) = -(2 * Real.arctan 2 + 1 * s) by ring]; ring
    have hnum := (((hasDerivAt_sin_neg_add_mul (4 * Real.arctan 2) 2 0).const_mul 2).sub
      ((hasDerivAt_sin_neg_add_mul (2 * Real.arctan 2) 1 0).const_mul 2)).add
      ((hasDerivAt_sin_add_mul (2 * Real.arctan 2) 1 0).const_mul 10) |>.neg
    rw [heq]
    exact hasDerivAt_div_copepodDenom (-(288 / 25 : ℝ)) (152 / 25 : ℝ) (-(1 / 10 : ℝ)) hnum
      (by simp [sumF0Num, sin_four_mul_arctan_two, sin_two_mul_arctan_two]; norm_num)
      (by simp [cos_four_mul_arctan_two, cos_two_mul_arctan_two]; norm_num) (by norm_num)
  have hc1 : HasDerivAt (fun s ↦ (copepodF1 (γ s) + copepodF2 (γ s)) 1) (2 / 15 : ℝ) 0 := by
    have heq : (fun s ↦ (copepodF1 (γ s) + copepodF2 (γ s)) 1) =
        fun s ↦ sumF1Num s / (24 * (Real.cos (-(2 * Real.arctan 2 + 1 * s)) - 3)) := by
      ext s; simp only [γ, sumF1Num, WithLp.ofLp_add, Pi.add_apply, copepodF1_apply_one,
        copepodF2_apply_one, mkState5_apply_two, mkState5_apply_three, mkState5_apply_four,
        add_zero, sub_zero, Real.cos_zero]
      rw [show 0 - 2 * (2 * Real.arctan 2 + 1 * s) = -(4 * Real.arctan 2 + 2 * s) by ring,
        show 2 * 0 - (2 * Real.arctan 2 + 1 * s) = -(2 * Real.arctan 2 + 1 * s) by ring,
        show 0 - (2 * Real.arctan 2 + 1 * s) = -(2 * Real.arctan 2 + 1 * s) by ring]; ring
    have hnum := ((((hasDerivAt_cos_neg_add_mul (4 * Real.arctan 2) 2 0).const_mul 2).add
      ((hasDerivAt_cos_neg_add_mul (2 * Real.arctan 2) 1 0).const_mul 2)).sub
      ((hasDerivAt_cos_add_mul (2 * Real.arctan 2) 1 0).const_mul 10)).sub
      (hasDerivAt_const 0 10) |>.neg
    rw [heq]; exact hasDerivAt_div_copepodDenom (144 / 25 : ℝ) (-(256 / 25 : ℝ)) (2 / 15 : ℝ) hnum
      (by simp [sumF1Num, cos_four_mul_arctan_two, cos_two_mul_arctan_two]; norm_num)
      (by simp [sin_four_mul_arctan_two, sin_two_mul_arctan_two]; norm_num) (by norm_num)
  have hc2 : HasDerivAt (fun s ↦ (copepodF1 (γ s) + copepodF2 (γ s)) 2) (-(2 / 15 : ℝ)) 0 := by
    have heq : (fun s ↦ (copepodF1 (γ s) + copepodF2 (γ s)) 2) =
        fun s ↦ (Real.cos (-(2 * Real.arctan 2 + 1 * s)) - 3) / 6 := by
      ext s; simp only [γ, WithLp.ofLp_add, Pi.add_apply, copepodF1_apply_two, copepodF2_apply_two,
        mkState5_apply_three, mkState5_apply_four, zero_sub]; ring
    rw [heq]; convert ((hasDerivAt_cos_neg_add_mul (2 * Real.arctan 2) 1 0).sub
      (hasDerivAt_const 0 (3 : ℝ))).div_const 6 using 1
    simp only [mul_zero, add_zero, Real.sin_neg, sin_two_mul_arctan_two]; norm_num
  have hproj : ∀ i : Fin 5, HasDerivAt (fun s ↦ (copepodF1 (γ s) + copepodF2 (γ s)) i)
      ((fderiv ℝ copepodF1 q₀ v + fderiv ℝ copepodF2 q₀ v) i) 0 := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hsum
  apply state5_ext
  · exact (hproj 0).unique hc0
  · exact (hproj 1).unique hc1
  · exact (hproj 2).unique hc2
  · exact (hproj 3).unique (by
      have h3 : (fun s ↦ (copepodF1 (γ s) + copepodF2 (γ s)) 3) = fun _ ↦ (1 : ℝ) := by ext s; simp
      rw [h3]; exact hasDerivAt_const 0 (1 : ℝ))
  · exact (hproj 4).unique (by
      have h4 : (fun s ↦ (copepodF1 (γ s) + copepodF2 (γ s)) 4) = fun _ ↦ (1 : ℝ) := by ext s; simp
      rw [h4]; exact hasDerivAt_const 0 (1 : ℝ))

/-- **Counterexample 1b (Hamilton adjoint ODE violation from `-102 c₂`)**: At `t = 0` with
`n = 0`, `x₀ = 0`, `y₀ = 0`, `φ₀ = 0`, and `(c₁, c₂) = (0, 1)`, the fifth component of the
printed covector `p¹(t)` has derivative `ṗ₅¹(0) = -17 / 15`, whereas `-∂H_a/∂θ₂` at
`(q¹₊(0), p¹(0), (1, 1))` equals `-1 / 9`. -/
theorem printedAbnormalP1_violates_adjoint_ode :
    deriv (fun s ↦ printedAbnormalP1 0 1 0 s 4) 0 = -(17 / 15 : ℝ) ∧
      -inner ℝ (printedAbnormalP1 0 1 0 0)
        (fderiv ℝ copepodF1 (printedAbnormalQ1Plus 0 0 0 0 0) (EuclideanSpace.single 4 1) +
          fderiv ℝ copepodF2 (printedAbnormalQ1Plus 0 0 0 0 0) (EuclideanSpace.single 4 1)) =
        -(1 / 9 : ℝ) ∧
      deriv (fun s ↦ printedAbnormalP1 0 1 0 s 4) 0 ≠
        -inner ℝ (printedAbnormalP1 0 1 0 0)
          (fderiv ℝ copepodF1 (printedAbnormalQ1Plus 0 0 0 0 0) (EuclideanSpace.single 4 1) +
            fderiv ℝ copepodF2 (printedAbnormalQ1Plus 0 0 0 0 0) (EuclideanSpace.single 4 1)) := by
  have hp5 : deriv (fun s ↦ printedAbnormalP1 0 1 0 s 4) 0 = -(17 / 15 : ℝ) := by
    have heq : (fun s ↦ printedAbnormalP1 0 1 0 s 4) = fun s ↦ (1 / 36 : ℝ) *
        (-5 * Real.cos (0 + (2 / 5 : ℝ) * s) - 102 * Real.sin (0 + (2 / 5 : ℝ) * s)) := by
      ext s; simp only [printedAbnormalP1_apply_four, add_zero, zero_add]; ring
    have hd := (((hasDerivAt_cos_add_mul 0 (2 / 5 : ℝ) 0).const_mul (-5 : ℝ)).sub
      ((hasDerivAt_sin_add_mul 0 (2 / 5 : ℝ) 0).const_mul (102 : ℝ))).const_mul (1 / 36 : ℝ)
    rw [heq]; convert hd.deriv using 1
    simp only [mul_zero, add_zero, Real.sin_zero, Real.cos_zero]; norm_num
  have hrhs : -inner ℝ (printedAbnormalP1 0 1 0 0)
      (fderiv ℝ copepodF1 (printedAbnormalQ1Plus 0 0 0 0 0) (EuclideanSpace.single 4 1) +
        fderiv ℝ copepodF2 (printedAbnormalQ1Plus 0 0 0 0 0) (EuclideanSpace.single 4 1)) =
      -(1 / 9 : ℝ) := by
    rw [fderiv_copepodF1_plus_copepodF2_single4, inner_euclidean5]
    simp only [printedAbnormalP1_apply_zero, printedAbnormalP1_apply_one,
      printedAbnormalP1_apply_two, printedAbnormalP1_apply_three, printedAbnormalP1_apply_four,
      mkState5_apply_zero, mkState5_apply_one, mkState5_apply_two, mkState5_apply_three,
      mkState5_apply_four, mul_zero, add_zero, Real.cos_zero, Real.sin_zero]; norm_num
  exact ⟨hp5, hrhs, by rw [hp5, hrhs]; norm_num⟩

/-- **Counterexample 2 (Omission of the `-` branch adjoint formula in `p¹(t)`)**: For `n = 0`,
`x₀ = 0`, `y₀ = 0`, `φ₀ = 0`, and `(c₁, c₂) = (1, 0) ≠ (0, 0)`, at `t = 0` evaluating the single
printed formula `p¹(0)` against `F₁(q¹₋(0))` along the `-` branch yields
`⟪p¹(0), F₁(q¹₋(0))⟫ = 4 / 45 ≠ 0`, violating Eq. (15). -/
theorem printedAbnormalP1_violates_minus_branch :
    inner ℝ (printedAbnormalP1 1 0 0 0) (copepodF1 (printedAbnormalQ1Minus 0 0 0 0 0)) =
      (4 / 45 : ℝ) ∧
      inner ℝ (printedAbnormalP1 1 0 0 0) (copepodF1 (printedAbnormalQ1Minus 0 0 0 0 0)) ≠ 0 := by
  have hval : inner ℝ (printedAbnormalP1 1 0 0 0)
      (copepodF1 (printedAbnormalQ1Minus 0 0 0 0 0)) = (4 / 45 : ℝ) := by
    rw [inner_euclidean5]
    simp only [printedAbnormalP1_apply_zero, printedAbnormalP1_apply_one,
      printedAbnormalP1_apply_two, printedAbnormalP1_apply_three, printedAbnormalP1_apply_four,
      copepodF1_apply_zero, copepodF1_apply_two, copepodF1_apply_three, copepodF1_apply_four,
      printedAbnormalQ1Minus_apply_two, printedAbnormalQ1Minus_apply_three,
      printedAbnormalQ1Minus_apply_four, mul_zero, add_zero, sub_zero, zero_mul, Real.cos_zero,
      Real.sin_zero, Int.cast_zero]
    rw [show (0 : ℝ) - (0 - 2 * Real.arctan 2) = 2 * Real.arctan 2 by ring,
      show (0 : ℝ) - 2 * (0 - 2 * Real.arctan 2) = 4 * Real.arctan 2 by ring,
      zero_sub, Real.sin_neg, sin_four_mul_arctan_two, sin_two_mul_arctan_two,
      cos_two_mul_arctan_two]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end

end Papers.arxiv_2104_09610
