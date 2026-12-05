module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Kassen, Aaron Barrett, Varun
   Shankar, Aaron L. Fogelson, "Immersed boundary simulations of cell-cell interactions in whole
   blood", arXiv:2108.09396, https://arxiv.org/abs/2108.09396, DOI:
   https://doi.org/10.1016/j.jcp.2022.111499. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Constitutive Cell Energy and Power Models (`arXiv:2108.09396`)

Formalization under standard Lean axioms of the five constitutive membrane energy and power
densities (`cell-energies.tex`) from Andrew Kassen, Aaron Barrett, Varun Shankar, and
Aaron L. Fogelson, *Immersed boundary simulations of cell-cell interactions in whole blood*
(`arXiv:2108.09396`): Hookean spring energy, damped spring power, Skalak's law, neo-Hookean
tension energy, Canham–Helfrich bending energy, and viscoelastic dissipative power.

## Main declarations

All declarations live in `namespace Papers.arxiv_2108_09396`:

- `hookeanEnergy`, `hookeanEnergy_nonneg`, `hookeanEnergy_eq_zero_iff`,
  `hasFDerivAt_hookeanEnergy`, `neg_gradient_hookeanEnergy`.
- `dampedSpringPower`, `dampedSpringPower_nonneg`, `dampedSpringPower_eq_zero_iff`,
  `hasFDerivAt_dampedSpringPower`, `neg_gradient_dampedSpringPower`.
- `strainInv1`, `strainInv2`, `strainInv1_eq_zero_and_strainInv2_eq_zero_iff`,
  `skalakPoly_eq_sum_sq`.
- `skalakEnergy`, `skalakEnergy_strainInv_nonneg`, `skalakEnergy_strainInv_eq_zero_iff`,
  `hasDerivAt_skalakEnergy_fst`, `hasDerivAt_skalakEnergy_snd`, `skalakEnergy_deriv_sum_zero`.
- `neoHookeanEnergy`, `neoHookeanEnergy_strainInv_eq`, `neoHookeanEnergy_strainInv_nonneg`,
  `neoHookeanEnergy_strainInv_eq_zero_iff`, `neoHookeanEnergy_shearOnly_isotropic_zero`,
  `hasDerivAt_neoHookeanEnergy_fst`, `hasDerivAt_neoHookeanEnergy_snd`,
  `neoHookeanEnergy_deriv_sum_zero`.
- `canhamHelfrichEnergy`, `canhamHelfrichEnergy_nonneg`, `canhamHelfrichEnergy_eq_zero_iff`,
  `hasDerivAt_canhamHelfrichEnergy`.
- `dissipativePower`, `dissipativePower_nonneg`, `dissipativePower_eq_zero_iff`.

## Source correspondence

- `cell-energies.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2108_09396

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Hookean spring energy and damped spring power -/

section HookeanAndDampedSpring

private lemma half_mul_norm_sq_eq_zero_iff {c : ℝ} (hc : 0 < c) {x x' : ℝ³} :
    (c / 2) * ‖x - x'‖ ^ 2 = 0 ↔ x = x' := by
  have hc2 : c / 2 ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right hc2, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

private lemma hasFDerivAt_half_mul_norm_sq (c : ℝ) (x x' : ℝ³) :
    HasFDerivAt (fun y : ℝ³ ↦ (c / 2) * ‖y - x'‖ ^ 2) (innerSL ℝ (c • (x - x'))) x := by
  have hsub : HasFDerivAt (fun y : ℝ³ ↦ y - x') (ContinuousLinearMap.id ℝ ℝ³) x :=
    (hasFDerivAt_id x).sub_const x'
  convert hsub.norm_sq.const_mul (c / 2) using 1
  ext v
  simp [innerSL_apply_apply]
  ring

private lemma neg_gradient_half_mul_norm_sq (c : ℝ) (x x' : ℝ³) :
    -gradient (fun y : ℝ³ ↦ (c / 2) * ‖y - x'‖ ^ 2) x = -(c • (x - x')) := by
  have hg : HasGradientAt (fun y : ℝ³ ↦ (c / 2) * ‖y - x'‖ ^ 2) (c • (x - x')) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_half_mul_norm_sq c x x' using 1
    ext v
    simp [innerSL_apply_apply]
  rw [hg.gradient]

/-- Hookean tether spring energy density `W_Hk(X) = (k / 2) * ‖X - X'‖²`. -/
def hookeanEnergy (k : ℝ) (X X' : ℝ³) : ℝ :=
  (k / 2) * ‖X - X'‖ ^ 2

/-- Defining formula for `hookeanEnergy`. -/
theorem hookeanEnergy_def (k : ℝ) (X X' : ℝ³) :
    hookeanEnergy k X X' = (k / 2) * ‖X - X'‖ ^ 2 := rfl

/-- Hookean spring energy vanishes when `X = X'`. -/
@[simp]
theorem hookeanEnergy_self (k : ℝ) (X : ℝ³) : hookeanEnergy k X X = 0 := by
  simp [hookeanEnergy_def]

/-- Hookean spring energy is nonnegative whenever `0 ≤ k`. -/
theorem hookeanEnergy_nonneg {k : ℝ} (hk : 0 ≤ k) (X X' : ℝ³) :
    0 ≤ hookeanEnergy k X X' := by
  rw [hookeanEnergy_def]; positivity

/-- For `0 < k`, Hookean spring energy vanishes if and only if `X = X'`. -/
theorem hookeanEnergy_eq_zero_iff {k : ℝ} (hk : 0 < k) {X X' : ℝ³} :
    hookeanEnergy k X X' = 0 ↔ X = X' :=
  half_mul_norm_sq_eq_zero_iff hk

/-- Exact Fréchet derivative of Hookean spring energy: `D W_Hk(X) v = ⟪k • (X - X'), v⟫`. -/
theorem hasFDerivAt_hookeanEnergy (k : ℝ) (X X' : ℝ³) :
    HasFDerivAt (fun Y ↦ hookeanEnergy k Y X') (innerSL ℝ (k • (X - X'))) X :=
  hasFDerivAt_half_mul_norm_sq k X X'

/-- First-variation force density `-δE = -k • (X - X')` for Hookean spring energy. -/
theorem neg_gradient_hookeanEnergy (k : ℝ) (X X' : ℝ³) :
    -gradient (fun Y ↦ hookeanEnergy k Y X') X = -(k • (X - X')) :=
  neg_gradient_half_mul_norm_sq k X X'

/-- Damped spring power density `W_damped(U) = (η / 2) * ‖U - U'‖²`. -/
def dampedSpringPower (η : ℝ) (U U' : ℝ³) : ℝ :=
  (η / 2) * ‖U - U'‖ ^ 2

/-- Defining formula for `dampedSpringPower`. -/
theorem dampedSpringPower_def (η : ℝ) (U U' : ℝ³) :
    dampedSpringPower η U U' = (η / 2) * ‖U - U'‖ ^ 2 := rfl

/-- Damped spring power vanishes when `U = U'`. -/
@[simp]
theorem dampedSpringPower_self (η : ℝ) (U : ℝ³) : dampedSpringPower η U U = 0 := by
  simp [dampedSpringPower_def]

/-- Damped spring power is nonnegative whenever `0 ≤ η`. -/
theorem dampedSpringPower_nonneg {η : ℝ} (hη : 0 ≤ η) (U U' : ℝ³) :
    0 ≤ dampedSpringPower η U U' := by
  rw [dampedSpringPower_def]; positivity

/-- For `0 < η`, damped spring power vanishes if and only if `U = U'`. -/
theorem dampedSpringPower_eq_zero_iff {η : ℝ} (hη : 0 < η) {U U' : ℝ³} :
    dampedSpringPower η U U' = 0 ↔ U = U' :=
  half_mul_norm_sq_eq_zero_iff hη

/-- Exact Fréchet derivative of damped spring power: `D W_damped(U) v = ⟪η • (U - U'), v⟫`. -/
theorem hasFDerivAt_dampedSpringPower (η : ℝ) (U U' : ℝ³) :
    HasFDerivAt (fun V ↦ dampedSpringPower η V U') (innerSL ℝ (η • (U - U'))) U :=
  hasFDerivAt_half_mul_norm_sq η U U'

/-- First-variation force density `-δP = -η • (U - U')` for damped spring power. -/
theorem neg_gradient_dampedSpringPower (η : ℝ) (U U' : ℝ³) :
    -gradient (fun V ↦ dampedSpringPower η V U') U = -(η • (U - U')) :=
  neg_gradient_half_mul_norm_sq η U U'

end HookeanAndDampedSpring

/-! ### Principal extension invariants, Skalak's law, and neo-Hookean tension -/

section TensionLaws

/-- First principal extension invariant `I₁(λ₁, λ₂) = λ₁² + λ₂² - 2`. -/
def strainInv1 (lam₁ lam₂ : ℝ) : ℝ :=
  lam₁ ^ 2 + lam₂ ^ 2 - 2

/-- Defining formula for `strainInv1`. -/
theorem strainInv1_def (lam₁ lam₂ : ℝ) : strainInv1 lam₁ lam₂ = lam₁ ^ 2 + lam₂ ^ 2 - 2 := rfl

/-- Second principal extension invariant `I₂(λ₁, λ₂) = λ₁² λ₂² - 1`. -/
def strainInv2 (lam₁ lam₂ : ℝ) : ℝ :=
  lam₁ ^ 2 * lam₂ ^ 2 - 1

/-- Defining formula for `strainInv2`. -/
theorem strainInv2_def (lam₁ lam₂ : ℝ) : strainInv2 lam₁ lam₂ = lam₁ ^ 2 * lam₂ ^ 2 - 1 := rfl

/-- At `λ₁ = λ₂ = 1`, `strainInv1` vanishes. -/
@[simp]
theorem strainInv1_one_one : strainInv1 1 1 = 0 := by
  norm_num [strainInv1_def]

/-- At `λ₁ = λ₂ = 1`, `strainInv2` vanishes. -/
@[simp]
theorem strainInv2_one_one : strainInv2 1 1 = 0 := by
  norm_num [strainInv2_def]

/-- `strainInv2 lam₁ lam₂ + 1 = (lam₁ * lam₂) ^ 2`. -/
theorem strainInv2_add_one_eq_mul_sq (lam₁ lam₂ : ℝ) :
    strainInv2 lam₁ lam₂ + 1 = (lam₁ * lam₂) ^ 2 := by
  rw [strainInv2_def]; ring

/-- Sum-of-squares identity `I₁² + 2 I₁ - 2 I₂ = (λ₁² - 1)² + (λ₂² - 1)²`. -/
theorem skalakPoly_eq_sum_sq (lam₁ lam₂ : ℝ) :
    (strainInv1 lam₁ lam₂) ^ 2 + 2 * strainInv1 lam₁ lam₂ - 2 * strainInv2 lam₁ lam₂ =
      (lam₁ ^ 2 - 1) ^ 2 + (lam₂ ^ 2 - 1) ^ 2 := by
  rw [strainInv1_def, strainInv2_def]; ring

private lemma eq_one_of_sq_sub_one_sq_add_sq_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a ^ 2 - 1) ^ 2 + (b ^ 2 - 1) ^ 2 = 0) : a = 1 ∧ b = 1 := by
  have hsq₁ : (a ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg (b ^ 2 - 1)]
  have hsq₂ : (b ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (a ^ 2 - 1), sq_nonneg (b ^ 2 - 1)]
  exact ⟨(sq_eq_one_iff.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq₁))).resolve_right (by linarith),
    (sq_eq_one_iff.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq₂))).resolve_right (by linarith)⟩

/-- For `0 < lam₁` and `0 < lam₂`, both invariants vanish iff `lam₁ = 1 ∧ lam₂ = 1`. -/
theorem strainInv1_eq_zero_and_strainInv2_eq_zero_iff {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    strainInv1 lam₁ lam₂ = 0 ∧ strainInv2 lam₁ lam₂ = 0 ↔ lam₁ = 1 ∧ lam₂ = 1 := by
  refine ⟨fun ⟨hI₁, hI₂⟩ ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  refine eq_one_of_sq_sub_one_sq_add_sq_eq_zero h₁ h₂ ?_
  rw [← skalakPoly_eq_sum_sq, hI₁, hI₂]; ring

/-- Skalak tension energy density `W_Sk(I₁, I₂) = (E / 4)(I₁² + 2 I₁ - 2 I₂) + (G / 4) I₂²`. -/
def skalakEnergy (E G I₁ I₂ : ℝ) : ℝ :=
  (E / 4) * (I₁ ^ 2 + 2 * I₁ - 2 * I₂) + (G / 4) * I₂ ^ 2

/-- Defining formula for `skalakEnergy`. -/
theorem skalakEnergy_def (E G I₁ I₂ : ℝ) :
    skalakEnergy E G I₁ I₂ = (E / 4) * (I₁ ^ 2 + 2 * I₁ - 2 * I₂) + (G / 4) * I₂ ^ 2 := rfl

/-- Skalak energy vanishes at `(0, 0)`. -/
@[simp]
theorem skalakEnergy_zero (E G : ℝ) : skalakEnergy E G 0 0 = 0 := by
  simp [skalakEnergy_def]

/-- Skalak energy in terms of principal extensions `lam₁, lam₂`. -/
theorem skalakEnergy_strainInv_eq (E G lam₁ lam₂ : ℝ) :
    skalakEnergy E G (strainInv1 lam₁ lam₂) (strainInv2 lam₁ lam₂) =
      (E / 4) * ((lam₁ ^ 2 - 1) ^ 2 + (lam₂ ^ 2 - 1) ^ 2) +
        (G / 4) * (lam₁ ^ 2 * lam₂ ^ 2 - 1) ^ 2 := by
  rw [skalakEnergy_def, skalakPoly_eq_sum_sq, strainInv2_def]

/-- Skalak energy is nonnegative whenever `0 ≤ E` and `0 ≤ G`. -/
theorem skalakEnergy_strainInv_nonneg {E G : ℝ} (hE : 0 ≤ E) (hG : 0 ≤ G) (lam₁ lam₂ : ℝ) :
    0 ≤ skalakEnergy E G (strainInv1 lam₁ lam₂) (strainInv2 lam₁ lam₂) := by
  rw [skalakEnergy_strainInv_eq]; positivity

/-- For `0 < E`, `0 ≤ G`, and `0 < lam₁, lam₂`, Skalak energy vanishes iff `lam₁ = 1 ∧ lam₂ = 1`. -/
theorem skalakEnergy_strainInv_eq_zero_iff {E G lam₁ lam₂ : ℝ}
    (hE : 0 < E) (hG : 0 ≤ G) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    skalakEnergy E G (strainInv1 lam₁ lam₂) (strainInv2 lam₁ lam₂) = 0 ↔
      lam₁ = 1 ∧ lam₂ = 1 := by
  refine ⟨fun hz ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  rw [skalakEnergy_strainInv_eq] at hz
  have hterm₁ : 0 ≤ (E / 4) * ((lam₁ ^ 2 - 1) ^ 2 + (lam₂ ^ 2 - 1) ^ 2) := by positivity
  have hterm₂ : 0 ≤ (G / 4) * (lam₁ ^ 2 * lam₂ ^ 2 - 1) ^ 2 := by positivity
  have hz₁ : (E / 4) * ((lam₁ ^ 2 - 1) ^ 2 + (lam₂ ^ 2 - 1) ^ 2) = 0 := by linarith
  exact eq_one_of_sq_sub_one_sq_add_sq_eq_zero h₁ h₂
    ((mul_eq_zero.mp hz₁).resolve_left (by positivity))

/-- Exact partial derivative `∂W_Sk / ∂I₁ = (E / 2) * (I₁ + 1)`. -/
theorem hasDerivAt_skalakEnergy_fst (E G I₁ I₂ : ℝ) :
    HasDerivAt (fun t ↦ skalakEnergy E G t I₂) ((E / 2) * (I₁ + 1)) I₁ := by
  have h1 :=
    (((hasDerivAt_id' I₁).fun_pow 2).fun_add ((hasDerivAt_id' I₁).const_mul 2)).sub_const (2 * I₂)
  have htot := (h1.const_mul (E / 4)).add_const ((G / 4) * I₂ ^ 2)
  exact htot.congr_deriv (by norm_num; ring)

/-- Exact partial derivative `∂W_Sk / ∂I₂ = -(E / 2) + (G / 2) * I₂`. -/
theorem hasDerivAt_skalakEnergy_snd (E G I₁ I₂ : ℝ) :
    HasDerivAt (fun t ↦ skalakEnergy E G I₁ t) (-(E / 2) + (G / 2) * I₂) I₂ := by
  have h1 := (hasDerivAt_const I₂ (I₁ ^ 2 + 2 * I₁)).fun_sub ((hasDerivAt_id' I₂).const_mul 2)
  have h2 := (hasDerivAt_id' I₂).fun_pow 2
  have htot := (h1.const_mul (E / 4)).fun_add (h2.const_mul (G / 4))
  exact htot.congr_deriv (by norm_num; ring)

/-- Rest-state stress-free equilibrium for Skalak's law at `(0, 0)`. -/
theorem skalakEnergy_deriv_sum_zero (E G : ℝ) :
    deriv (fun t ↦ skalakEnergy E G t 0) 0 + deriv (fun t ↦ skalakEnergy E G 0 t) 0 = 0 := by
  rw [(hasDerivAt_skalakEnergy_fst E G 0 0).deriv, (hasDerivAt_skalakEnergy_snd E G 0 0).deriv]
  ring

/-- Neo-Hookean tension energy density
`W_nH(I₁, I₂) = (E / 2) * ((I₁ + 2) / √(I₂ + 1) - 2) + (G / 2) * (√(I₂ + 1) - 1)²`. -/
def neoHookeanEnergy (E G I₁ I₂ : ℝ) : ℝ :=
  (E / 2) * ((I₁ + 2) / Real.sqrt (I₂ + 1) - 2) + (G / 2) * (Real.sqrt (I₂ + 1) - 1) ^ 2

/-- Defining formula for `neoHookeanEnergy`. -/
theorem neoHookeanEnergy_def (E G I₁ I₂ : ℝ) :
    neoHookeanEnergy E G I₁ I₂ =
      (E / 2) * ((I₁ + 2) / Real.sqrt (I₂ + 1) - 2) + (G / 2) * (Real.sqrt (I₂ + 1) - 1) ^ 2 := rfl

/-- Neo-Hookean energy vanishes at `(0, 0)`. -/
@[simp]
theorem neoHookeanEnergy_zero (E G : ℝ) : neoHookeanEnergy E G 0 0 = 0 := by
  simp [neoHookeanEnergy_def]

/-- Neo-Hookean energy in terms of positive principal extensions `0 < lam₁`, `0 < lam₂`. -/
theorem neoHookeanEnergy_strainInv_eq {E G lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    neoHookeanEnergy E G (strainInv1 lam₁ lam₂) (strainInv2 lam₁ lam₂) =
      (E / 2) * (lam₁ - lam₂) ^ 2 / (lam₁ * lam₂) + (G / 2) * (lam₁ * lam₂ - 1) ^ 2 := by
  have hprod : 0 < lam₁ * lam₂ := mul_pos h₁ h₂
  have hsqrt : Real.sqrt (strainInv2 lam₁ lam₂ + 1) = lam₁ * lam₂ := by
    rw [strainInv2_add_one_eq_mul_sq, Real.sqrt_sq hprod.le]
  rw [neoHookeanEnergy_def, hsqrt, strainInv1_def]
  field_simp [hprod.ne']
  ring

/-- Neo-Hookean energy is nonnegative for `0 ≤ E, 0 ≤ G` and `0 < lam₁, lam₂`. -/
theorem neoHookeanEnergy_strainInv_nonneg {E G lam₁ lam₂ : ℝ}
    (hE : 0 ≤ E) (hG : 0 ≤ G) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    0 ≤ neoHookeanEnergy E G (strainInv1 lam₁ lam₂) (strainInv2 lam₁ lam₂) := by
  rw [neoHookeanEnergy_strainInv_eq h₁ h₂]; positivity

/-- For `0 < E, 0 < G` and `0 < lam₁, lam₂`, neo-Hookean energy vanishes iff
`lam₁ = 1 ∧ lam₂ = 1`. -/
theorem neoHookeanEnergy_strainInv_eq_zero_iff {E G lam₁ lam₂ : ℝ}
    (hE : 0 < E) (hG : 0 < G) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    neoHookeanEnergy E G (strainInv1 lam₁ lam₂) (strainInv2 lam₁ lam₂) = 0 ↔
      lam₁ = 1 ∧ lam₂ = 1 := by
  refine ⟨fun hz ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  rw [neoHookeanEnergy_strainInv_eq h₁ h₂] at hz
  have hprod : 0 < lam₁ * lam₂ := mul_pos h₁ h₂
  have hterm₁ : 0 ≤ (E / 2) * (lam₁ - lam₂) ^ 2 / (lam₁ * lam₂) := by positivity
  have hterm₂ : 0 ≤ (G / 2) * (lam₁ * lam₂ - 1) ^ 2 := by positivity
  have hz₁ : (E / 2) * (lam₁ - lam₂) ^ 2 / (lam₁ * lam₂) = 0 := by linarith
  have hz₂ : (G / 2) * (lam₁ * lam₂ - 1) ^ 2 = 0 := by linarith
  have hnum : (E / 2) * (lam₁ - lam₂) ^ 2 = 0 := (div_eq_zero_iff.mp hz₁).resolve_right hprod.ne'
  have heq : lam₁ = lam₂ :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hnum).resolve_left (by positivity)))
  have harea : lam₁ * lam₂ - 1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hz₂).resolve_left (by positivity))
  have hlam₁ : lam₁ = 1 := (sq_eq_one_iff.mp (by nlinarith)).resolve_right (by linarith)
  exact ⟨hlam₁, by linarith⟩

/-- Sharpness witness for `0 < G`: when `G = 0`, any isotropic dilation vanishes. -/
theorem neoHookeanEnergy_shearOnly_isotropic_zero (E : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    neoHookeanEnergy E 0 (strainInv1 lam lam) (strainInv2 lam lam) = 0 := by
  rw [neoHookeanEnergy_strainInv_eq hlam hlam]; simp

/-- Exact partial derivative `∂W_nH / ∂I₁ = E / (2 √(I₂ + 1))` for `-1 < I₂`. -/
theorem hasDerivAt_neoHookeanEnergy_fst {E G I₁ I₂ : ℝ} (h₂ : -1 < I₂) :
    HasDerivAt (fun t ↦ neoHookeanEnergy E G t I₂) (E / (2 * Real.sqrt (I₂ + 1))) I₁ := by
  have hspos : 0 < Real.sqrt (I₂ + 1) := Real.sqrt_pos.mpr (by linarith)
  have h1 := (((hasDerivAt_id' I₁).add_const 2).div_const (Real.sqrt (I₂ + 1))).sub_const 2
  have htot := (h1.const_mul (E / 2)).add_const ((G / 2) * (Real.sqrt (I₂ + 1) - 1) ^ 2)
  exact htot.congr_deriv (by ring)

/-- Exact partial derivative `∂W_nH / ∂I₂` for `-1 < I₂`. -/
theorem hasDerivAt_neoHookeanEnergy_snd {E G I₁ I₂ : ℝ} (h₂ : -1 < I₂) :
    HasDerivAt (fun t ↦ neoHookeanEnergy E G I₁ t)
      (-(E / 4) * (I₁ + 2) / ((I₂ + 1) * Real.sqrt (I₂ + 1)) +
        (G / 2) * (1 - 1 / Real.sqrt (I₂ + 1))) I₂ := by
  have hpos : 0 < I₂ + 1 := by linarith
  have hspos : 0 < Real.sqrt (I₂ + 1) := Real.sqrt_pos.mpr hpos
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t + 1))
      (1 / (2 * Real.sqrt (I₂ + 1)) * 1) I₂ :=
    (Real.hasDerivAt_sqrt hpos.ne').comp I₂ ((hasDerivAt_id' I₂).add_const 1)
  have hinv := ((hasDerivAt_const I₂ (I₁ + 2)).fun_div hsqrt hspos.ne').sub_const 2
  have hsq := (hsqrt.sub_const 1).fun_pow 2
  have htot := (hinv.const_mul (E / 2)).fun_add (hsq.const_mul (G / 2))
  refine htot.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, zero_mul, zero_sub]
  rw [Real.sq_sqrt hpos.le]
  field_simp [hpos.ne', hspos.ne']
  ring

/-- Rest-state stress-free equilibrium for the neo-Hookean law at `(0, 0)`. -/
theorem neoHookeanEnergy_deriv_sum_zero (E G : ℝ) :
    deriv (fun t ↦ neoHookeanEnergy E G t 0) 0 +
      deriv (fun t ↦ neoHookeanEnergy E G 0 t) 0 = 0 := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  rw [(hasDerivAt_neoHookeanEnergy_fst hneg).deriv,
    (hasDerivAt_neoHookeanEnergy_snd hneg).deriv]
  norm_num; ring

end TensionLaws

/-! ### Canham–Helfrich bending energy and dissipative power -/

section BendingAndDissipation

/-- Canham–Helfrich bending energy density `W_CH(H) = 2 κ (H - H')²`. -/
def canhamHelfrichEnergy (κ H H' : ℝ) : ℝ :=
  2 * κ * (H - H') ^ 2

/-- Defining formula for `canhamHelfrichEnergy`. -/
theorem canhamHelfrichEnergy_def (κ H H' : ℝ) :
    canhamHelfrichEnergy κ H H' = 2 * κ * (H - H') ^ 2 := rfl

/-- Canham–Helfrich bending energy is nonnegative whenever `0 ≤ κ`. -/
theorem canhamHelfrichEnergy_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (H H' : ℝ) :
    0 ≤ canhamHelfrichEnergy κ H H' := by
  rw [canhamHelfrichEnergy_def]; positivity

/-- For `0 < κ`, Canham–Helfrich bending energy vanishes iff `H = H'`. -/
theorem canhamHelfrichEnergy_eq_zero_iff {κ : ℝ} (hκ : 0 < κ) {H H' : ℝ} :
    canhamHelfrichEnergy κ H H' = 0 ↔ H = H' := by
  have hk : 2 * κ ≠ 0 := by positivity
  rw [canhamHelfrichEnergy_def, mul_eq_zero, or_iff_right hk, sq_eq_zero_iff, sub_eq_zero]

/-- Exact derivative of Canham–Helfrich bending energy with respect to `H`. -/
theorem hasDerivAt_canhamHelfrichEnergy (κ H H' : ℝ) :
    HasDerivAt (fun x ↦ canhamHelfrichEnergy κ x H') (4 * κ * (H - H')) H := by
  have hsq := ((hasDerivAt_id' H).sub_const H').fun_pow 2
  exact (hsq.const_mul (2 * κ)).congr_deriv (by norm_num; ring)

/-- Viscoelastic membrane dissipative power density
`W_dissip(dλ₁, dλ₂) = (ν / 2) * (dλ₁² / λ₁² + dλ₂² / λ₂²)`. -/
def dissipativePower (ν lam₁ lam₂ dlam₁ dlam₂ : ℝ) : ℝ :=
  (ν / 2) * (dlam₁ ^ 2 / lam₁ ^ 2 + dlam₂ ^ 2 / lam₂ ^ 2)

/-- Defining formula for `dissipativePower`. -/
theorem dissipativePower_def (ν lam₁ lam₂ dlam₁ dlam₂ : ℝ) :
    dissipativePower ν lam₁ lam₂ dlam₁ dlam₂ =
      (ν / 2) * (dlam₁ ^ 2 / lam₁ ^ 2 + dlam₂ ^ 2 / lam₂ ^ 2) := rfl

/-- Dissipative power is nonnegative whenever `0 ≤ ν`. -/
theorem dissipativePower_nonneg {ν : ℝ} (hν : 0 ≤ ν) (lam₁ lam₂ dlam₁ dlam₂ : ℝ) :
    0 ≤ dissipativePower ν lam₁ lam₂ dlam₁ dlam₂ := by
  rw [dissipativePower_def]; positivity

/-- For `0 < ν` and `lam₁ ≠ 0`, `lam₂ ≠ 0`, dissipative power vanishes iff
`dlam₁ = 0 ∧ dlam₂ = 0`. -/
theorem dissipativePower_eq_zero_iff {ν lam₁ lam₂ : ℝ}
    (hν : 0 < ν) (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0) {dlam₁ dlam₂ : ℝ} :
    dissipativePower ν lam₁ lam₂ dlam₁ dlam₂ = 0 ↔ dlam₁ = 0 ∧ dlam₂ = 0 := by
  refine ⟨fun hz ↦ ?_, by rintro ⟨rfl, rfl⟩; simp [dissipativePower_def]⟩
  rw [dissipativePower_def] at hz
  have hsum : dlam₁ ^ 2 / lam₁ ^ 2 + dlam₂ ^ 2 / lam₂ ^ 2 = 0 :=
    (mul_eq_zero.mp hz).resolve_left (by positivity)
  have ht₁ : 0 ≤ dlam₁ ^ 2 / lam₁ ^ 2 := by positivity
  have ht₂ : 0 ≤ dlam₂ ^ 2 / lam₂ ^ 2 := by positivity
  exact ⟨sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right (pow_ne_zero 2 h₁)),
    sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (by linarith)).resolve_right (pow_ne_zero 2 h₂))⟩

end BendingAndDissipation

end Papers.arxiv_2108_09396

end
