module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Batygin, Yuri Batygin, "Chaotic
   dynamics driven by particle-core interactions", arXiv:2111.09843 (v1),
   https://arxiv.org/abs/2111.09843, DOI: https://doi.org/10.1063/5.0056306. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Radial Pulsation of a Uniformly Charged Beam Core

This module formalizes the radial core-pulsation Hamiltonian, its global minimum and elliptic
equilibrium at `(1, 0)`, its cubic expansion around the equilibrium together with a fourth-order
remainder bound, Hamilton's equations via `TauCeti.stdSymplecticForm`, and the second-order
anharmonic perturbative solution with an explicit residual bound under standard Lean axioms.

## Main Definitions

- `Papers.arxiv_2111_09843.coreOmega`: characteristic frequency of radial core pulsation.
- `Papers.arxiv_2111_09843.coreZeta`: cubic nonlinearity parameter of the core potential.
- `Papers.arxiv_2111_09843.tuneDepression`: space-charge tune-depression ratio.
- `Papers.arxiv_2111_09843.coreHamiltonian`: dimensionless radial core Hamiltonian.
- `Papers.arxiv_2111_09843.coreHamiltonianCubic`: cubic expansion of the core Hamiltonian.
- `Papers.arxiv_2111_09843.anharmonicPerturb`: second-order forced-oscillator correction.
- `Papers.arxiv_2111_09843.anharmonicPerturbLiteral`: scaled variant with an extra factor
  `coreZeta b ^ 2`, disproved as a solution of the unscaled forced oscillator ODE.
- `Papers.arxiv_2111_09843.coreAnharmonicSolution`: approximate anharmonic core displacement.
-/

public section

namespace Papers.arxiv_2111_09843

open scoped InnerProductSpace

/-! ## Core Parameters and Hamiltonian -/

/-- Characteristic frequency of radial core oscillation as a function of `b`. -/
noncomputable def coreOmega (b : ℝ) : ℝ := Real.sqrt (2 * (2 + b) / (1 + b))

/-- Defining equation for `coreOmega`. -/
theorem coreOmega_def : coreOmega = fun b ↦ Real.sqrt (2 * (2 + b) / (1 + b)) := by rfl

/-- Evaluation lemma for `coreOmega`. -/
@[simp]
theorem coreOmega_apply (b : ℝ) : coreOmega b = Real.sqrt (2 * (2 + b) / (1 + b)) := by rfl

/-- Cubic anharmonicity parameter of the core potential as a function of `b`. -/
noncomputable def coreZeta (b : ℝ) : ℝ := Real.sqrt ((6 + b) / (1 + b))

/-- Defining equation for `coreZeta`. -/
theorem coreZeta_def : coreZeta = fun b ↦ Real.sqrt ((6 + b) / (1 + b)) := by rfl

/-- Evaluation lemma for `coreZeta`. -/
@[simp]
theorem coreZeta_apply (b : ℝ) : coreZeta b = Real.sqrt ((6 + b) / (1 + b)) := by rfl

/-- In-core space-charge tune-depression ratio as a function of `b`. -/
noncomputable def tuneDepression (b : ℝ) : ℝ := 1 / Real.sqrt (1 + b)

/-- Defining equation for `tuneDepression`. -/
theorem tuneDepression_def : tuneDepression = fun b ↦ 1 / Real.sqrt (1 + b) := by rfl

/-- Evaluation lemma for `tuneDepression`. -/
@[simp]
theorem tuneDepression_apply (b : ℝ) : tuneDepression b = 1 / Real.sqrt (1 + b) := by rfl

/-- Square of the core oscillation frequency for `b > -1`. -/
theorem coreOmega_sq {b : ℝ} (hb : -1 < b) : coreOmega b ^ 2 = 2 * (2 + b) / (1 + b) := by
  have h1 : 0 < 1 + b := by linarith
  have h2 : 0 < 2 + b := by linarith
  rw [coreOmega_apply, Real.sq_sqrt (by positivity)]

/-- Square of the cubic nonlinearity parameter for `b > -1`. -/
theorem coreZeta_sq {b : ℝ} (hb : -1 < b) : coreZeta b ^ 2 = (6 + b) / (1 + b) := by
  have h1 : 0 < 1 + b := by linarith
  have h6 : 0 < 6 + b := by linarith
  rw [coreZeta_apply, Real.sq_sqrt (by positivity)]

/-- Square of the tune-depression ratio for `b > -1`. -/
theorem tuneDepression_sq {b : ℝ} (hb : -1 < b) : tuneDepression b ^ 2 = 1 / (1 + b) := by
  have h1 : 0 < 1 + b := by linarith
  rw [tuneDepression_apply, div_pow, one_pow, Real.sq_sqrt (by positivity)]

/-- Positivity of `coreOmega b` for `b > -1`. -/
theorem coreOmega_pos {b : ℝ} (hb : -1 < b) : 0 < coreOmega b := by
  have h1 : 0 < 1 + b := by linarith
  have h2 : 0 < 2 + b := by linarith
  rw [coreOmega_apply]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Positivity of `coreZeta b` for `b > -1`. -/
theorem coreZeta_pos {b : ℝ} (hb : -1 < b) : 0 < coreZeta b := by
  have h1 : 0 < 1 + b := by linarith
  have h6 : 0 < 6 + b := by linarith
  rw [coreZeta_apply]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Positivity of `tuneDepression b` for `b > -1`. -/
theorem tuneDepression_pos {b : ℝ} (hb : -1 < b) : 0 < tuneDepression b := by
  have h1 : 0 < 1 + b := by linarith
  rw [tuneDepression_apply]
  positivity

/-- For nonnegative space-charge parameter `b`, `coreOmega b` lies in `(√2, 2]`. -/
theorem coreOmega_range {b : ℝ} (hb : 0 ≤ b) :
    Real.sqrt 2 < coreOmega b ∧ coreOmega b ≤ 2 := by
  have hb1 : -1 < b := by linarith
  have h1 : 0 < 1 + b := by linarith
  have hsq_gt : 2 < coreOmega b ^ 2 := by rw [coreOmega_sq hb1, lt_div_iff₀ h1]; linarith
  have hsq_le : coreOmega b ^ 2 ≤ 4 := by rw [coreOmega_sq hb1, div_le_iff₀ h1]; linarith
  have hω : 0 < coreOmega b := coreOmega_pos hb1
  refine ⟨?_, by nlinarith⟩
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- Ratio `(coreZeta b / coreOmega b) ^ 2` in rational form for `b > -1`. -/
theorem coreZeta_sq_div_coreOmega_sq {b : ℝ} (hb : -1 < b) :
    (coreZeta b / coreOmega b) ^ 2 = (6 + b) / (2 * (2 + b)) := by
  have h1 : 1 + b ≠ 0 := by linarith
  rw [div_pow, coreZeta_sq hb, coreOmega_sq hb]
  field_simp [h1]

/-- Strict monotonicity (decreasing) of `(coreZeta b / coreOmega b) ^ 2` on `(-1, ∞)`. -/
theorem strictAntiOn_coreZeta_div_coreOmega_sq :
    StrictAntiOn (fun b ↦ (coreZeta b / coreOmega b) ^ 2) (Set.Ioi (-1 : ℝ)) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  dsimp only
  rw [coreZeta_sq_div_coreOmega_sq hb₁, coreZeta_sq_div_coreOmega_sq hb₂]
  have hpos₁ : 0 < 2 + b₁ := by linarith [Set.mem_Ioi.mp hb₁]
  have hpos₂ : 0 < 2 + b₂ := by linarith [Set.mem_Ioi.mp hb₂]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- For positive `b`, `(coreZeta b / coreOmega b) ^ 2` lies strictly between `1 / 2` and `3 / 2`. -/
theorem coreZeta_div_coreOmega_sq_range {b : ℝ} (hb : 0 < b) :
    1 / 2 < (coreZeta b / coreOmega b) ^ 2 ∧ (coreZeta b / coreOmega b) ^ 2 < 3 / 2 := by
  have hb1 : -1 < b := by linarith
  rw [coreZeta_sq_div_coreOmega_sq hb1]
  have h2 : 0 < 2 * (2 + b) := by linarith
  exact ⟨(lt_div_iff₀ h2).mpr (by linarith), (div_lt_iff₀ h2).mpr (by linarith)⟩

/-- Dimensionless Hamiltonian governing radial pulsation of a uniformly charged beam core. -/
noncomputable def coreHamiltonian (b : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 + z.1 ^ 2 / 2 + 1 / (2 * (1 + b) * z.1 ^ 2) - b * Real.log z.1 / (1 + b)

/-- Defining equation for `coreHamiltonian`. -/
theorem coreHamiltonian_def :
    coreHamiltonian = fun b z ↦
      z.2 ^ 2 / 2 + z.1 ^ 2 / 2 + 1 / (2 * (1 + b) * z.1 ^ 2) - b * Real.log z.1 / (1 + b) := by
  rfl

/-- Evaluation lemma for `coreHamiltonian`. -/
@[simp]
theorem coreHamiltonian_apply (b : ℝ) (z : ℝ × ℝ) :
    coreHamiltonian b z =
      z.2 ^ 2 / 2 + z.1 ^ 2 / 2 + 1 / (2 * (1 + b) * z.1 ^ 2) - b * Real.log z.1 / (1 + b) := by
  rfl

/-! ## Global Minimum, Elliptic Equilibrium, and Cubic Expansion -/

/-- Value of `coreHamiltonian` at the equilibrium `(1, 0)` for `b > -1`. -/
theorem coreHamiltonian_apply_one_zero (b : ℝ) (hb : -1 < b) :
    coreHamiltonian b (1, 0) = (2 + b) / (2 * (1 + b)) := by
  have h1 : 1 + b ≠ 0 := by linarith
  simp only [coreHamiltonian_apply, Real.log_one, mul_zero, zero_div, sub_zero]
  field_simp [h1]
  ring

/-- Strict global minimum of `coreHamiltonian b` on the half-plane `r > 0` at `(1, 0)`. -/
theorem coreHamiltonian_strictGlobalMin {b : ℝ} (hb : -1 < b) {z : ℝ × ℝ}
    (hr : 0 < z.1) (hz : z ≠ (1, 0)) :
    coreHamiltonian b (1, 0) < coreHamiltonian b z := by
  have h1b : 0 < 1 + b := by linarith
  have hdiff : coreHamiltonian b z - coreHamiltonian b (1, 0) =
      z.2 ^ 2 / 2 + (z.1 ^ 2 - 1) / 2 + (1 - z.1 ^ 2) / (2 * (1 + b) * z.1 ^ 2) -
        b * Real.log z.1 / (1 + b) := by
    rw [coreHamiltonian_apply_one_zero b hb, coreHamiltonian_apply]
    field_simp [h1b.ne', hr.ne']
    ring
  suffices h : 0 < coreHamiltonian b z - coreHamiltonian b (1, 0) by linarith
  rw [hdiff]
  by_cases hr1 : z.1 = 1
  · have hp0 : z.2 ≠ 0 := fun hp ↦ hz (Prod.ext hr1 hp)
    have hpos : 0 < z.2 ^ 2 / 2 := by positivity
    simpa [hr1] using hpos
  · have hr2_ne : z.1 ^ 2 ≠ 1 := fun hsq ↦ (sq_eq_one_iff.mp hsq).elim hr1 (fun h ↦ by linarith)
    have hp_nonneg : 0 ≤ z.2 ^ 2 / 2 := by positivity
    by_cases hb0 : 0 ≤ b
    · have hlog : 2 * Real.log z.1 < z.1 ^ 2 - 1 := by
        have := Real.log_lt_sub_one_of_pos (sq_pos_of_pos hr) hr2_ne
        rwa [Real.log_pow, Nat.cast_ofNat] at this
      have hlin : b * Real.log z.1 / (1 + b) ≤ b * ((z.1 ^ 2 - 1) / 2) / (1 + b) := by
        gcongr
        linarith
      have hid : (z.1 ^ 2 - 1) / 2 + (1 - z.1 ^ 2) / (2 * (1 + b) * z.1 ^ 2) -
          b * ((z.1 ^ 2 - 1) / 2) / (1 + b) =
          (z.1 ^ 2 - 1) ^ 2 / (2 * (1 + b) * z.1 ^ 2) := by
        field_simp [h1b.ne', hr.ne']
        ring
      have hsq_pos : 0 < (z.1 ^ 2 - 1) ^ 2 / (2 * (1 + b) * z.1 ^ 2) := by
        have hne : z.1 ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_ne
        positivity
      linarith
    · have hb_neg : b < 0 := not_le.mp hb0
      have hinv_ne : 1 / z.1 ^ 2 ≠ 1 := by
        intro hinv
        apply hr2_ne
        field_simp [hr.ne'] at hinv
        exact hinv.symm
      have hlog : 1 - 1 / z.1 ^ 2 < 2 * Real.log z.1 := by
        have := Real.log_lt_sub_one_of_pos (one_div_pos.mpr (sq_pos_of_pos hr)) hinv_ne
        rw [one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat, ← one_div] at this
        linarith
      have hdiv : b * Real.log z.1 / (1 + b) < b * ((1 - 1 / z.1 ^ 2) / 2) / (1 + b) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_neg_left (by linarith) hb_neg) h1b
      have hid : (z.1 ^ 2 - 1) / 2 + (1 - z.1 ^ 2) / (2 * (1 + b) * z.1 ^ 2) -
          b * ((1 - 1 / z.1 ^ 2) / 2) / (1 + b) = (z.1 ^ 2 - 1) ^ 2 / (2 * z.1 ^ 2) := by
        field_simp [h1b.ne', hr.ne']
        ring
      have hsq_pos : 0 < (z.1 ^ 2 - 1) ^ 2 / (2 * z.1 ^ 2) := by
        have hne : z.1 ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_ne
        positivity
      linarith

private theorem hasDerivAt_radialPot {b : ℝ} (hb : -1 < b) {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun x ↦ x ^ 2 / 2 + 1 / (2 * (1 + b) * x ^ 2) - b * Real.log x / (1 + b))
      (r - 1 / ((1 + b) * r ^ 3) - b / ((1 + b) * r)) r := by
  have h1b : 1 + b ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) r r :=
    ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 / (2 * (1 + b) * x ^ 2)) (-1 / ((1 + b) * r ^ 3)) r := by
    have hden := (hasDerivAt_pow 2 r).const_mul (2 * (1 + b))
    have hinv : HasDerivAt (fun x : ℝ ↦ (2 * (1 + b) * x ^ 2)⁻¹) (-1 / ((1 + b) * r ^ 3)) r :=
      (hden.fun_inv (by positivity : 2 * (1 + b) * r ^ 2 ≠ 0)).congr_deriv
        (by norm_num; field_simp [h1b, hr.ne'])
    simpa only [one_div] using hinv
  have h3 : HasDerivAt (fun x : ℝ ↦ b * Real.log x / (1 + b)) (b / ((1 + b) * r)) r :=
    (((Real.hasDerivAt_log hr.ne').const_mul b).div_const (1 + b)).congr_deriv
      (by field_simp [h1b, hr.ne'])
  exact ((h1.fun_add h2).fun_sub h3).congr_deriv (by ring)

/-- Partial derivative of `coreHamiltonian b` with respect to radial coordinate `r` for `r > 0`. -/
theorem hasDerivAt_coreHamiltonian_fst {b : ℝ} (hb : -1 < b) {r p : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x ↦ coreHamiltonian b (x, p))
      (r - 1 / ((1 + b) * r ^ 3) - b / ((1 + b) * r)) r := by
  have h := (hasDerivAt_radialPot hb hr).const_add (p ^ 2 / 2)
  convert h using 1
  funext x
  simp only [coreHamiltonian_apply]
  ring

/-- Partial derivative of `coreHamiltonian b` with respect to momentum `p_r`. -/
theorem hasDerivAt_coreHamiltonian_snd (b r p : ℝ) :
    HasDerivAt (fun y ↦ coreHamiltonian b (r, y)) p p := by
  have h := ((hasDerivAt_pow 2 p).div_const 2).congr_deriv (by ring)
  convert h.add_const (r ^ 2 / 2 + 1 / (2 * (1 + b) * r ^ 2) - b * Real.log r / (1 + b)) using 1
  funext y
  simp only [coreHamiltonian_apply]
  ring

/-- Fréchet derivative of `coreHamiltonian b` on the half-plane `r > 0`. -/
theorem hasFDerivAt_coreHamiltonian {b : ℝ} (hb : -1 < b) {z : ℝ × ℝ} (hr : 0 < z.1) :
    HasFDerivAt (coreHamiltonian b)
      ((innerSL ℝ (z.1 - 1 / ((1 + b) * z.1 ^ 3) - b / ((1 + b) * z.1))).coprod
        (innerSL ℝ z.2)) z := by
  have hfst := (hasDerivAt_radialPot hb hr).hasFDerivAt.comp z hasFDerivAt_fst
  have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) z.2 z.2 :=
    ((hasDerivAt_pow 2 z.2).div_const 2).congr_deriv (by ring)
  have hsum := (hp.hasFDerivAt.comp z hasFDerivAt_snd).add hfst
  have hfun : ((fun y : ℝ ↦ y ^ 2 / 2) ∘ Prod.snd +
      (fun x : ℝ ↦ x ^ 2 / 2 + 1 / (2 * (1 + b) * x ^ 2) - b * Real.log x / (1 + b)) ∘
        Prod.fst) = coreHamiltonian b := by
    funext w
    simp only [coreHamiltonian_apply, Pi.add_apply, Function.comp_apply]
    ring
  rw [hfun] at hsum
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun (w : ℝ × ℝ) ↦ ?_)
  simp [mul_comm]
  ring

/-- Hamilton's equations for `coreHamiltonian b` on `r > 0` under the standard symplectic form. -/
theorem hamiltonianVectorField_coreHamiltonian {b : ℝ} (hb : -1 < b) {z : ℝ × ℝ}
    (hr : 0 < z.1) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (coreHamiltonian b) z =
      (z.2, -(z.1 - 1 / ((1 + b) * z.1 ^ 3) - b / ((1 + b) * z.1))) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_coreHamiltonian hb hr)

/-- The Fréchet derivative of `coreHamiltonian b` vanishes at `(1, 0)`. -/
theorem hasFDerivAt_coreHamiltonian_one_zero {b : ℝ} (hb : -1 < b) :
    HasFDerivAt (coreHamiltonian b) (0 : ℝ × ℝ →L[ℝ] ℝ) (1, 0) := by
  have h1b : 1 + b ≠ 0 := by linarith
  refine (hasFDerivAt_coreHamiltonian hb (z := (1, 0)) one_pos).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)
  simp
  field_simp [h1b]
  ring

/-- The point `(1, 0)` is an equilibrium of the Hamiltonian vector field of `coreHamiltonian b`. -/
theorem hamiltonianVectorField_coreHamiltonian_one_zero {b : ℝ} (hb : -1 < b) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField (coreHamiltonian b) (1, 0) =
      (0, 0) := by
  have h1b : 1 + b ≠ 0 := by linarith
  rw [hamiltonianVectorField_coreHamiltonian hb one_pos]
  refine Prod.ext rfl ?_
  dsimp
  field_simp [h1b]
  ring

private theorem hasDerivAt_radialDeriv_at_one {b : ℝ} (hb : -1 < b) :
    HasDerivAt (fun r : ℝ ↦ r - 1 / ((1 + b) * r ^ 3) - b / ((1 + b) * r))
      (coreOmega b ^ 2) 1 := by
  have h1b : 1 + b ≠ 0 := by linarith
  have h1 : HasDerivAt (fun r : ℝ ↦ r) 1 1 := hasDerivAt_id 1
  have h2 : HasDerivAt (fun r : ℝ ↦ 1 / ((1 + b) * r ^ 3)) (-3 / (1 + b)) 1 := by
    have hpow := (hasDerivAt_pow 3 (1 : ℝ)).const_mul (1 + b)
    have hinv : HasDerivAt (fun r : ℝ ↦ ((1 + b) * r ^ 3)⁻¹) (-3 / (1 + b)) 1 :=
      (hpow.fun_inv (by simp [h1b])).congr_deriv (by norm_num; field_simp [h1b])
    simpa only [one_div] using hinv
  have h3 : HasDerivAt (fun r : ℝ ↦ b / ((1 + b) * r)) (-b / (1 + b)) 1 := by
    have hden := (hasDerivAt_id (1 : ℝ)).const_mul (1 + b)
    have hinv : HasDerivAt (fun r : ℝ ↦ b * ((1 + b) * r)⁻¹) (-b / (1 + b)) 1 :=
      ((hden.fun_inv (by simp [h1b])).const_mul b).congr_deriv (by dsimp; field_simp [h1b])
    simpa only [div_eq_mul_inv] using hinv
  refine ((h1.fun_sub h2).fun_sub h3).congr_deriv ?_
  rw [coreOmega_sq hb]
  field_simp [h1b]
  ring

/-- Second radial partial derivative of `coreHamiltonian b` at `(1, 0)` equals `coreOmega b ^ 2`. -/
theorem deriv_deriv_coreHamiltonian_fst_one_zero {b : ℝ} (hb : -1 < b) :
    deriv (fun r ↦ deriv (fun r' ↦ coreHamiltonian b (r', 0)) r) 1 = coreOmega b ^ 2 := by
  have h_ev : (fun r ↦ deriv (fun r' ↦ coreHamiltonian b (r', 0)) r) =ᶠ[nhds 1]
      fun r ↦ r - 1 / ((1 + b) * r ^ 3) - b / ((1 + b) * r) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)] with r hr
    exact (hasDerivAt_coreHamiltonian_fst hb hr).deriv
  rw [h_ev.deriv_eq]
  exact (hasDerivAt_radialDeriv_at_one hb).deriv

/-- Second momentum partial derivative of `coreHamiltonian b` at `(1, 0)` equals `1`. -/
theorem deriv_deriv_coreHamiltonian_snd_one_zero (b : ℝ) :
    deriv (fun p ↦ deriv (fun p' ↦ coreHamiltonian b (1, p')) p) 0 = 1 := by
  have hfun : (fun p ↦ deriv (fun p' ↦ coreHamiltonian b (1, p')) p) = fun p ↦ p := by
    funext p
    exact (hasDerivAt_coreHamiltonian_snd b 1 p).deriv
  rw [hfun]
  exact (hasDerivAt_id (0 : ℝ)).deriv

/-- Bilinear second Fréchet derivative of `coreHamiltonian b` at `(1, 0)`. -/
theorem fderiv_fderiv_coreHamiltonian_one_zero_apply {b : ℝ} (hb : -1 < b) (u v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (coreHamiltonian b)) (1, 0) u v =
      coreOmega b ^ 2 * u.1 * v.1 + u.2 * v.2 := by
  let grad : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun z ↦
    (z.1 - 1 / ((1 + b) * z.1 ^ 3) - b / ((1 + b) * z.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have h_ev : fderiv ℝ (coreHamiltonian b) =ᶠ[nhds (1, 0)] grad := by
    have hopen : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [hopen.mem_nhds (show (0 : ℝ) < (1, 0).1 by norm_num)] with z hz
    rw [(hasFDerivAt_coreHamiltonian hb hz).fderiv]
    refine ContinuousLinearMap.ext fun (w : ℝ × ℝ) ↦ ?_
    simp [grad, mul_comm]
    ring
  have hg : HasFDerivAt (fun r : ℝ ↦ r - 1 / ((1 + b) * r ^ 3) - b / ((1 + b) * r))
      (ContinuousLinearMap.toSpanSingleton ℝ (coreOmega b ^ 2)) ((1 : ℝ), (0 : ℝ)).1 :=
    (hasDerivAt_radialDeriv_at_one hb).hasFDerivAt
  have hfst := hg.comp ((1 : ℝ), (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hgrad := (hfst.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).fun_add
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (1, 0))).smul_const
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
  rw [(hgrad.congr_of_eventuallyEq h_ev).fderiv]
  simp [smul_eq_mul, mul_comm, mul_left_comm]

/-- Hessian matrix of `coreHamiltonian b` at `(1, 0)` has determinant `coreOmega b ^ 2 > 0`,
confirming `(1, 0)` is an elliptic equilibrium. -/
theorem hessian_det_coreHamiltonian_one_zero {b : ℝ} (hb : -1 < b) :
    let e : Fin 2 → ℝ × ℝ := fun i ↦ if i = 0 then (1, 0) else (0, 1)
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ (coreHamiltonian b)) (1, 0) (e i) (e j)
    H 0 0 = coreOmega b ^ 2 ∧ H 1 1 = 1 ∧ H.det = coreOmega b ^ 2 ∧ 0 < H.det := by
  intro e H
  have h00 : H 0 0 = coreOmega b ^ 2 := by
    simp [H, e, fderiv_fderiv_coreHamiltonian_one_zero_apply hb]
  have h11 : H 1 1 = 1 := by simp [H, e, fderiv_fderiv_coreHamiltonian_one_zero_apply hb]
  have h01 : H 0 1 = 0 := by simp [H, e, fderiv_fderiv_coreHamiltonian_one_zero_apply hb]
  have h10 : H 1 0 = 0 := by simp [H, e, fderiv_fderiv_coreHamiltonian_one_zero_apply hb]
  have hdet : H.det = coreOmega b ^ 2 := by rw [Matrix.det_fin_two, h00, h11, h01, h10]; ring
  exact ⟨h00, h11, hdet, hdet ▸ sq_pos_of_pos (coreOmega_pos hb)⟩

/-- Cubic Taylor expansion of `coreHamiltonian b` around `(1, 0)` in `(ρ, p_ρ)` coordinates. -/
noncomputable def coreHamiltonianCubic (b : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 + coreOmega b ^ 2 * z.1 ^ 2 / 2 - coreZeta b ^ 2 * z.1 ^ 3 / 3

/-- Defining equation for `coreHamiltonianCubic`. -/
theorem coreHamiltonianCubic_def :
    coreHamiltonianCubic = fun b z ↦
      z.2 ^ 2 / 2 + coreOmega b ^ 2 * z.1 ^ 2 / 2 - coreZeta b ^ 2 * z.1 ^ 3 / 3 := by rfl

/-- Evaluation lemma for `coreHamiltonianCubic`. -/
@[simp]
theorem coreHamiltonianCubic_apply (b : ℝ) (z : ℝ × ℝ) :
    coreHamiltonianCubic b z =
      z.2 ^ 2 / 2 + coreOmega b ^ 2 * z.1 ^ 2 / 2 - coreZeta b ^ 2 * z.1 ^ 3 / 3 := by rfl

private theorem log_cubic_remainder_bound {ρ : ℝ} (hρ : |ρ| ≤ 1 / 2) :
    |Real.log (1 + ρ) - (ρ - ρ ^ 2 / 2 + ρ ^ 3 / 3)| ≤ 2 * |ρ| ^ 4 := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3)
  let s : Set ℝ := Set.Icc (-|ρ|) |ρ|
  have hderiv : ∀ t ∈ s, HasDerivWithinAt g (-t ^ 3 / (1 + t)) s t := by
    intro t ht
    have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1t : (0 : ℝ) < 1 + t := by linarith [abs_le.mp ht_abs]
    have hlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t :=
      (((hasDerivAt_id t).const_add 1).log h1t.ne').congr_deriv (by dsimp)
    have hpoly : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3) (1 - t + t ^ 2) t :=
      (((hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by norm_num)
    exact ((hlog.fun_sub hpoly).congr_deriv (by field_simp [h1t.ne']; ring)).hasDerivWithinAt
  have hbound : ∀ t ∈ s, ‖-t ^ 3 / (1 + t)‖ ≤ 2 * |ρ| ^ 3 := by
    intro t ht
    have ht_le : |t| ≤ |ρ| := abs_le.mpr ⟨ht.1, ht.2⟩
    have h1t_ge : (1 : ℝ) / 2 ≤ 1 + t := by linarith [abs_le.mp (ht_le.trans hρ)]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_of_pos (by linarith : 0 < 1 + t)]
    calc |t| ^ 3 / (1 + t) ≤ |ρ| ^ 3 / (1 / 2) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg t) ht_le 3) (by norm_num) h1t_ge
      _ = 2 * |ρ| ^ 3 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (-|ρ|) |ρ|) ⟨by linarith [abs_nonneg ρ], abs_nonneg ρ⟩
    ⟨neg_abs_le ρ, le_abs_self ρ⟩
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  calc |g ρ| ≤ 2 * |ρ| ^ 3 * |ρ| := hmvt
    _ = 2 * |ρ| ^ 4 := by ring

/-- Fourth-order Taylor error bound for replacing `coreHamiltonian b (1 + ρ, p_ρ)` by
`coreHamiltonian b (1, 0) + coreHamiltonianCubic b (ρ, p_ρ)` on `|ρ| ≤ 1 / 2`. -/
theorem coreHamiltonian_sub_cubic_bound {b : ℝ} (hb : -1 < b) :
    ∃ C > 0, ∀ ρ p_ρ : ℝ, |ρ| ≤ 1 / 2 →
      |coreHamiltonian b (1 + ρ, p_ρ) - coreHamiltonian b (1, 0) -
        coreHamiltonianCubic b (ρ, p_ρ)| ≤ C * |ρ| ^ 4 := by
  have h1b : 0 < 1 + b := by linarith
  refine ⟨(14 + 2 * |b|) / (1 + b), by positivity, fun ρ p_ρ hρ ↦ ?_⟩
  have h1ρ_ge : (1 : ℝ) / 2 ≤ 1 + ρ := by linarith [abs_le.mp hρ]
  have h1ρ : 0 < 1 + ρ := by linarith
  rw [show coreHamiltonian b (1 + ρ, p_ρ) - coreHamiltonian b (1, 0) -
      coreHamiltonianCubic b (ρ, p_ρ) =
      (5 * ρ ^ 4 + 4 * ρ ^ 5) / (2 * (1 + b) * (1 + ρ) ^ 2) -
        b / (1 + b) * (Real.log (1 + ρ) - (ρ - ρ ^ 2 / 2 + ρ ^ 3 / 3)) by
    rw [coreHamiltonian_apply, coreHamiltonian_apply_one_zero b hb, coreHamiltonianCubic_apply,
      coreOmega_sq hb, coreZeta_sq hb]
    dsimp only
    field_simp [h1b.ne', h1ρ.ne']
    ring]
  have h54 : |5 + 4 * ρ| ≤ 7 := by
    calc |5 + 4 * ρ| ≤ |(5 : ℝ)| + |4 * ρ| := abs_add_le 5 (4 * ρ)
      _ = 5 + 4 * |ρ| := by norm_num [abs_mul]
      _ ≤ 7 := by linarith
  have hnum : |5 * ρ ^ 4 + 4 * ρ ^ 5| ≤ 7 * |ρ| ^ 4 := by
    rw [show 5 * ρ ^ 4 + 4 * ρ ^ 5 = ρ ^ 4 * (5 + 4 * ρ) by ring, abs_mul, abs_pow]
    calc |ρ| ^ 4 * |5 + 4 * ρ| ≤ |ρ| ^ 4 * 7 := by gcongr
      _ = 7 * |ρ| ^ 4 := by ring
  have hden : (1 + b) / 2 ≤ 2 * (1 + b) * (1 + ρ) ^ 2 := by
    have hsq : (1 : ℝ) / 4 ≤ (1 + ρ) ^ 2 := by nlinarith
    nlinarith
  have hterm₁ : |(5 * ρ ^ 4 + 4 * ρ ^ 5) / (2 * (1 + b) * (1 + ρ) ^ 2)| ≤
      14 / (1 + b) * |ρ| ^ 4 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (1 + b) * (1 + ρ) ^ 2)]
    calc |5 * ρ ^ 4 + 4 * ρ ^ 5| / (2 * (1 + b) * (1 + ρ) ^ 2)
          ≤ (7 * |ρ| ^ 4) / ((1 + b) / 2) := div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 14 / (1 + b) * |ρ| ^ 4 := by field_simp [h1b.ne']; ring
  have hterm₂ : |b / (1 + b) * (Real.log (1 + ρ) - (ρ - ρ ^ 2 / 2 + ρ ^ 3 / 3))| ≤
      2 * |b| / (1 + b) * |ρ| ^ 4 := by
    rw [abs_mul, abs_div, abs_of_pos h1b]
    calc |b| / (1 + b) * |Real.log (1 + ρ) - (ρ - ρ ^ 2 / 2 + ρ ^ 3 / 3)|
          ≤ |b| / (1 + b) * (2 * |ρ| ^ 4) :=
        mul_le_mul_of_nonneg_left (log_cubic_remainder_bound hρ) (by positivity)
      _ = 2 * |b| / (1 + b) * |ρ| ^ 4 := by ring
  refine (abs_sub _ _).trans ?_
  calc _ ≤ 14 / (1 + b) * |ρ| ^ 4 + 2 * |b| / (1 + b) * |ρ| ^ 4 := add_le_add hterm₁ hterm₂
    _ = (14 + 2 * |b|) / (1 + b) * |ρ| ^ 4 := by ring

/-! ## Anharmonic Perturbative Solution and Appendix Calculations -/

/-- Fréchet derivative of `coreHamiltonianCubic b` on `(ρ, p_ρ)`. -/
theorem hasFDerivAt_coreHamiltonianCubic (b : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (coreHamiltonianCubic b)
      ((innerSL ℝ (coreOmega b ^ 2 * z.1 - coreZeta b ^ 2 * z.1 ^ 2)).coprod
        (innerSL ℝ z.2)) z := by
  have hρ : HasDerivAt (fun x : ℝ ↦ coreOmega b ^ 2 * x ^ 2 / 2 - coreZeta b ^ 2 * x ^ 3 / 3)
      (coreOmega b ^ 2 * z.1 - coreZeta b ^ 2 * z.1 ^ 2) z.1 := by
    have h2 := ((hasDerivAt_pow 2 z.1).const_mul (coreOmega b ^ 2)).div_const 2
    have h3 := ((hasDerivAt_pow 3 z.1).const_mul (coreZeta b ^ 2)).div_const 3
    exact (h2.fun_sub h3).congr_deriv (by norm_num; ring)
  have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) z.2 z.2 :=
    ((hasDerivAt_pow 2 z.2).div_const 2).congr_deriv (by ring)
  have hsum := (hp.hasFDerivAt.comp z hasFDerivAt_snd).add (hρ.hasFDerivAt.comp z hasFDerivAt_fst)
  have hfun : ((fun y : ℝ ↦ y ^ 2 / 2) ∘ Prod.snd +
      (fun x : ℝ ↦ coreOmega b ^ 2 * x ^ 2 / 2 - coreZeta b ^ 2 * x ^ 3 / 3) ∘ Prod.fst) =
      coreHamiltonianCubic b := by
    funext w; simp only [coreHamiltonianCubic_apply, Pi.add_apply, Function.comp_apply]; ring
  rw [hfun] at hsum
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun (w : ℝ × ℝ) ↦ ?_)
  simp [mul_comm]; ring

/-- Hamilton's equations for the cubic core Hamiltonian `coreHamiltonianCubic b`. -/
theorem hamiltonianVectorField_coreHamiltonianCubic (b ρ p_ρ : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (coreHamiltonianCubic b) (ρ, p_ρ) =
      (p_ρ, -(coreOmega b) ^ 2 * ρ + (coreZeta b) ^ 2 * ρ ^ 2) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_coreHamiltonianCubic b (ρ, p_ρ))]
  refine Prod.ext rfl ?_
  dsimp; ring

/-- Particular second-order forced-oscillator term satisfying
`d²f/dt² + ω² f = Δ² cos²(ω t + φ)`. -/
noncomputable def anharmonicPerturb (b Δ φ t : ℝ) : ℝ :=
  Δ ^ 2 / (2 * coreOmega b ^ 2) -
    Δ ^ 2 / (6 * coreOmega b ^ 2) * Real.cos (2 * (coreOmega b * t + φ))

/-- Defining equation for `anharmonicPerturb`. -/
theorem anharmonicPerturb_def :
    anharmonicPerturb = fun b Δ φ t ↦
      Δ ^ 2 / (2 * coreOmega b ^ 2) -
        Δ ^ 2 / (6 * coreOmega b ^ 2) * Real.cos (2 * (coreOmega b * t + φ)) := by rfl

/-- Evaluation lemma for `anharmonicPerturb`. -/
@[simp]
theorem anharmonicPerturb_apply (b Δ φ t : ℝ) :
    anharmonicPerturb b Δ φ t =
      Δ ^ 2 / (2 * coreOmega b ^ 2) -
        Δ ^ 2 / (6 * coreOmega b ^ 2) * Real.cos (2 * (coreOmega b * t + φ)) := by rfl

private theorem hasDerivAt_phase (ω φ t : ℝ) : HasDerivAt (fun s ↦ ω * s + φ) ω t :=
  (((hasDerivAt_id t).const_mul ω).add_const φ).congr_deriv (by ring)

/-- First time derivative of `anharmonicPerturb b Δ φ`. -/
theorem hasDerivAt_anharmonicPerturb {b : ℝ} (hb : -1 < b) (Δ φ t : ℝ) :
    HasDerivAt (anharmonicPerturb b Δ φ)
      (Δ ^ 2 / (3 * coreOmega b) * Real.sin (2 * (coreOmega b * t + φ))) t := by
  have hω : coreOmega b ≠ 0 := (coreOmega_pos hb).ne'
  have harg := (hasDerivAt_phase (coreOmega b) φ t).const_mul 2
  have hsub := ((harg.cos).const_mul (Δ ^ 2 / (6 * coreOmega b ^ 2))).const_sub
    (Δ ^ 2 / (2 * coreOmega b ^ 2))
  exact hsub.congr_deriv (by field_simp [hω]; ring)

/-- Second time derivative of `anharmonicPerturb b Δ φ`, showing it solves the forced harmonic
oscillator equation `f'' + ω² f = Δ² cos²(ω t + φ)` identically. -/
theorem hasDerivAt_anharmonicPerturb_second {b : ℝ} (hb : -1 < b) (Δ φ t : ℝ) :
    HasDerivAt (deriv (anharmonicPerturb b Δ φ))
      (Δ ^ 2 * Real.cos (coreOmega b * t + φ) ^ 2 -
        coreOmega b ^ 2 * anharmonicPerturb b Δ φ t) t := by
  have hω : coreOmega b ≠ 0 := (coreOmega_pos hb).ne'
  have hfun : deriv (anharmonicPerturb b Δ φ) =
      fun s ↦ Δ ^ 2 / (3 * coreOmega b) * Real.sin (2 * (coreOmega b * s + φ)) := by
    funext s
    exact (hasDerivAt_anharmonicPerturb hb Δ φ s).deriv
  rw [hfun]
  have hsin := (((hasDerivAt_phase (coreOmega b) φ t).const_mul 2).sin).const_mul
    (Δ ^ 2 / (3 * coreOmega b))
  refine hsin.congr_deriv ?_
  rw [anharmonicPerturb_apply, Real.cos_two_mul]
  field_simp [hω]
  ring

/-- Forced harmonic oscillator ODE identity for `anharmonicPerturb b Δ φ`. -/
theorem anharmonicPerturb_ode {b : ℝ} (hb : -1 < b) (Δ φ t : ℝ) :
    deriv (deriv (anharmonicPerturb b Δ φ)) t +
      coreOmega b ^ 2 * anharmonicPerturb b Δ φ t =
      Δ ^ 2 * Real.cos (coreOmega b * t + φ) ^ 2 := by
  linarith [(hasDerivAt_anharmonicPerturb_second hb Δ φ t).deriv]

/-- Scaled formula `coreZeta b ^ 2 * anharmonicPerturb b Δ φ t` corresponding to the literal
expression appearing in the appendix of the source paper. -/
noncomputable def anharmonicPerturbLiteral (b Δ φ t : ℝ) : ℝ :=
  coreZeta b ^ 2 * anharmonicPerturb b Δ φ t

/-- Defining equation for `anharmonicPerturbLiteral`. -/
theorem anharmonicPerturbLiteral_def :
    anharmonicPerturbLiteral = fun b Δ φ t ↦ coreZeta b ^ 2 * anharmonicPerturb b Δ φ t := by
  rfl

/-- Evaluation lemma for `anharmonicPerturbLiteral`. -/
@[simp]
theorem anharmonicPerturbLiteral_apply (b Δ φ t : ℝ) :
    anharmonicPerturbLiteral b Δ φ t = coreZeta b ^ 2 * anharmonicPerturb b Δ φ t := by rfl

/-- Disproof of the literal appendix formula: because `coreZeta b ^ 2 = (6 + b) / (1 + b) > 1`,
`anharmonicPerturbLiteral b Δ φ` fails to satisfy `f'' + ω² f = Δ² cos²(ω t + φ)` for every
`b > 0`, `Δ ≠ 0`, and `φ`. -/
theorem anharmonicPerturbLiteral_ne_ode_solution {b : ℝ} (hb : 0 < b) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (φ : ℝ) :
    ∃ t : ℝ, deriv (deriv (anharmonicPerturbLiteral b Δ φ)) t +
      coreOmega b ^ 2 * anharmonicPerturbLiteral b Δ φ t ≠
      Δ ^ 2 * Real.cos (coreOmega b * t + φ) ^ 2 := by
  have hb1 : -1 < b := by linarith
  have hω : coreOmega b ≠ 0 := (coreOmega_pos hb1).ne'
  refine ⟨-φ / coreOmega b, ?_⟩
  have harg : coreOmega b * (-φ / coreOmega b) + φ = 0 := by field_simp [hω]; ring
  have hderiv₁ : deriv (anharmonicPerturbLiteral b Δ φ) =
      fun s ↦ coreZeta b ^ 2 * deriv (anharmonicPerturb b Δ φ) s := by
    funext s
    exact ((hasDerivAt_anharmonicPerturb hb1 Δ φ s).differentiableAt.hasDerivAt.const_mul
      (coreZeta b ^ 2)).deriv
  have hderiv₂ : deriv (deriv (anharmonicPerturbLiteral b Δ φ)) (-φ / coreOmega b) =
      coreZeta b ^ 2 * deriv (deriv (anharmonicPerturb b Δ φ)) (-φ / coreOmega b) := by
    rw [hderiv₁]
    exact ((hasDerivAt_anharmonicPerturb_second hb1 Δ φ
      (-φ / coreOmega b)).differentiableAt.hasDerivAt.const_mul (coreZeta b ^ 2)).deriv
  rw [hderiv₂, anharmonicPerturbLiteral_apply]
  have hlin : coreZeta b ^ 2 * deriv (deriv (anharmonicPerturb b Δ φ)) (-φ / coreOmega b) +
      coreOmega b ^ 2 * (coreZeta b ^ 2 * anharmonicPerturb b Δ φ (-φ / coreOmega b)) =
      coreZeta b ^ 2 * (deriv (deriv (anharmonicPerturb b Δ φ)) (-φ / coreOmega b) +
        coreOmega b ^ 2 * anharmonicPerturb b Δ φ (-φ / coreOmega b)) := by ring
  rw [hlin, anharmonicPerturb_ode hb1, harg, Real.cos_zero, one_pow, mul_one]
  have hζ_gt : 1 < coreZeta b ^ 2 := by
    rw [coreZeta_sq hb1, one_lt_div (by linarith : 0 < 1 + b)]
    linarith
  have hΔ2 : 0 < Δ ^ 2 := sq_pos_of_ne_zero hΔ
  exact ne_of_gt (by nlinarith)

/-- Second-order anharmonic perturbative approximation for the displaced core radius `ρ(t)`. -/
noncomputable def coreAnharmonicSolution (b Δ φ t : ℝ) : ℝ :=
  Δ * Real.cos (coreOmega b * t + φ) + coreZeta b ^ 2 * anharmonicPerturb b Δ φ t

/-- Defining equation for `coreAnharmonicSolution`. -/
theorem coreAnharmonicSolution_def :
    coreAnharmonicSolution = fun b Δ φ t ↦
      Δ * Real.cos (coreOmega b * t + φ) + coreZeta b ^ 2 * anharmonicPerturb b Δ φ t := by rfl

/-- Evaluation lemma for `coreAnharmonicSolution`. -/
@[simp]
theorem coreAnharmonicSolution_apply (b Δ φ t : ℝ) :
    coreAnharmonicSolution b Δ φ t =
      Δ * Real.cos (coreOmega b * t + φ) + coreZeta b ^ 2 * anharmonicPerturb b Δ φ t := by rfl

/-- First time derivative of `coreAnharmonicSolution b Δ φ`. -/
theorem hasDerivAt_coreAnharmonicSolution {b : ℝ} (hb : -1 < b) (Δ φ t : ℝ) :
    HasDerivAt (coreAnharmonicSolution b Δ φ)
      (-Δ * coreOmega b * Real.sin (coreOmega b * t + φ) +
        coreZeta b ^ 2 * (Δ ^ 2 / (3 * coreOmega b) * Real.sin (2 * (coreOmega b * t + φ)))) t := by
  have hcos := ((hasDerivAt_phase (coreOmega b) φ t).cos).const_mul Δ
  have hpert := (hasDerivAt_anharmonicPerturb hb Δ φ t).const_mul (coreZeta b ^ 2)
  exact (hcos.fun_add hpert).congr_deriv (by ring)

/-- Second time derivative of `coreAnharmonicSolution b Δ φ`. -/
theorem hasDerivAt_deriv_coreAnharmonicSolution {b : ℝ} (hb : -1 < b) (Δ φ t : ℝ) :
    HasDerivAt (deriv (coreAnharmonicSolution b Δ φ))
      (-Δ * coreOmega b ^ 2 * Real.cos (coreOmega b * t + φ) +
        coreZeta b ^ 2 * (Δ ^ 2 * Real.cos (coreOmega b * t + φ) ^ 2 -
          coreOmega b ^ 2 * anharmonicPerturb b Δ φ t)) t := by
  have hfun : deriv (coreAnharmonicSolution b Δ φ) = fun s ↦
      -Δ * coreOmega b * Real.sin (coreOmega b * s + φ) +
        coreZeta b ^ 2 * deriv (anharmonicPerturb b Δ φ) s := by
    funext s
    rw [(hasDerivAt_coreAnharmonicSolution hb Δ φ s).deriv,
      (hasDerivAt_anharmonicPerturb hb Δ φ s).deriv]
  rw [hfun]
  have hsin := ((hasDerivAt_phase (coreOmega b) φ t).sin).const_mul (-Δ * coreOmega b)
  have hpert₂ := (hasDerivAt_anharmonicPerturb_second hb Δ φ t).const_mul (coreZeta b ^ 2)
  exact (hsin.fun_add hpert₂).congr_deriv (by ring)

/-- At `φ = π` and `t = 0`, the velocity vanishes and the radial acceleration is strictly
positive for `b ≥ 0` and `Δ > 0`, confirming `r` attains a local minimum with `p_r = 0`. -/
theorem coreAnharmonicSolution_at_pi_zero {b Δ : ℝ} (hb : 0 ≤ b) (hΔ : 0 < Δ) :
    deriv (coreAnharmonicSolution b Δ Real.pi) 0 = 0 ∧
      0 < deriv (deriv (coreAnharmonicSolution b Δ Real.pi)) 0 := by
  have hb1 : -1 < b := by linarith
  have hω : coreOmega b ≠ 0 := (coreOmega_pos hb1).ne'
  have h1 := (hasDerivAt_coreAnharmonicSolution hb1 Δ Real.pi 0).deriv
  have h2 := (hasDerivAt_deriv_coreAnharmonicSolution hb1 Δ Real.pi 0).deriv
  have hsin₂ : Real.sin (2 * Real.pi) = 0 := by
    rw [Real.sin_two_mul, Real.sin_pi, mul_zero, zero_mul]
  have hcos₂ : Real.cos (2 * Real.pi) = 1 := by
    rw [Real.cos_two_mul, Real.cos_pi]; norm_num
  constructor
  · rw [h1]; simp [Real.sin_pi, hsin₂]
  · rw [h2, anharmonicPerturb_apply]
    simp only [mul_zero, zero_add, Real.cos_pi, hcos₂, mul_one]
    have hω_sq : 0 < coreOmega b ^ 2 := sq_pos_of_pos (coreOmega_pos hb1)
    have hζ_sq : 0 < coreZeta b ^ 2 := sq_pos_of_pos (coreZeta_pos hb1)
    have hid : -Δ * coreOmega b ^ 2 * (-1) + coreZeta b ^ 2 *
        (Δ ^ 2 * (-1) ^ 2 - coreOmega b ^ 2 * (Δ ^ 2 / (2 * coreOmega b ^ 2) -
          Δ ^ 2 / (6 * coreOmega b ^ 2))) =
        Δ * coreOmega b ^ 2 + 2 / 3 * coreZeta b ^ 2 * Δ ^ 2 := by
      field_simp [hω]; ring
    rw [hid]
    positivity

/-- At `φ = π` and `t = 0` with `0 ≤ b` and `0 < Δ ≤ 1`, the core displacement lies strictly in
`(-1, 0)`, so the core radius `1 + ρ(0)` lies in `(0, 1)`. -/
theorem coreAnharmonicSolution_at_pi_zero_neg {b Δ : ℝ} (hb : 0 ≤ b) (hΔ₀ : 0 < Δ)
    (hΔ₁ : Δ ≤ 1) :
    -1 < coreAnharmonicSolution b Δ Real.pi 0 ∧ coreAnharmonicSolution b Δ Real.pi 0 < 0 := by
  have hb1 : -1 < b := by linarith
  have hω : coreOmega b ≠ 0 := (coreOmega_pos hb1).ne'
  have hζ : coreZeta b ≠ 0 := (coreZeta_pos hb1).ne'
  have hcos₂ : Real.cos (2 * Real.pi) = 1 := by
    rw [Real.cos_two_mul, Real.cos_pi]; norm_num
  have hval : coreAnharmonicSolution b Δ Real.pi 0 =
      -Δ + (coreZeta b / coreOmega b) ^ 2 * Δ ^ 2 / 3 := by
    simp only [coreAnharmonicSolution_apply, anharmonicPerturb_apply, mul_zero, zero_add,
      Real.cos_pi, hcos₂, mul_one]
    rw [div_pow]
    field_simp [hω]; ring
  rw [hval]
  have hrat_pos : 0 < (coreZeta b / coreOmega b) ^ 2 := by positivity
  have hrat_le : (coreZeta b / coreOmega b) ^ 2 ≤ 3 / 2 := by
    rw [coreZeta_sq_div_coreOmega_sq hb1, div_le_iff₀ (by linarith : 0 < 2 * (2 + b))]
    linarith
  have hquad_pos : 0 < (coreZeta b / coreOmega b) ^ 2 * Δ ^ 2 / 3 := by positivity
  have hquad_le : (coreZeta b / coreOmega b) ^ 2 * Δ ^ 2 / 3 ≤ Δ / 2 := by
    have hΔ2 : Δ ^ 2 ≤ Δ := by nlinarith
    calc (coreZeta b / coreOmega b) ^ 2 * Δ ^ 2 / 3 ≤ (3 / 2) * Δ ^ 2 / 3 := by gcongr
      _ = Δ ^ 2 / 2 := by ring
      _ ≤ Δ / 2 := by linarith
  exact ⟨by linarith, by linarith⟩

/-- Cubic-order ODE residual bound for `coreAnharmonicSolution`: for any `b ≥ 0`, there exists
`C > 0` independent of `Δ`, `φ`, and `t` such that the residual in `ρ'' + ω² ρ - ζ² ρ²` is
bounded by `C * |Δ| ^ 3` whenever `|Δ| ≤ 1`. -/
theorem coreAnharmonicSolution_ode_residual {b : ℝ} (hb : 0 ≤ b) :
    ∃ C > 0, ∀ Δ φ t : ℝ, |Δ| ≤ 1 →
      |deriv (deriv (coreAnharmonicSolution b Δ φ)) t +
        coreOmega b ^ 2 * coreAnharmonicSolution b Δ φ t -
        coreZeta b ^ 2 * coreAnharmonicSolution b Δ φ t ^ 2| ≤ C * |Δ| ^ 3 := by
  have hb1 : -1 < b := by linarith
  have hω_gt : 2 < coreOmega b ^ 2 := by
    rw [coreOmega_sq hb1, lt_div_iff₀ (by linarith : 0 < 1 + b)]; linarith
  have hω_pos : 0 < coreOmega b ^ 2 := by linarith
  have hζ_le : coreZeta b ^ 2 ≤ 6 := by
    rw [coreZeta_sq hb1, div_le_iff₀ (by linarith : 0 < 1 + b)]; linarith
  have hζ_nonneg : 0 ≤ coreZeta b := (coreZeta_pos hb1).le
  have hζ_sq : 0 ≤ coreZeta b ^ 2 := sq_nonneg _
  refine ⟨48, by norm_num, fun Δ φ t hΔ ↦ ?_⟩
  rw [show deriv (deriv (coreAnharmonicSolution b Δ φ)) t +
      coreOmega b ^ 2 * coreAnharmonicSolution b Δ φ t -
      coreZeta b ^ 2 * coreAnharmonicSolution b Δ φ t ^ 2 =
      -(2 * Δ * coreZeta b ^ 4 * Real.cos (coreOmega b * t + φ) * anharmonicPerturb b Δ φ t) -
        coreZeta b ^ 6 * anharmonicPerturb b Δ φ t ^ 2 by
    rw [(hasDerivAt_deriv_coreAnharmonicSolution hb1 Δ φ t).deriv, coreAnharmonicSolution_apply]
    ring]
  have hf_bound : |anharmonicPerturb b Δ φ t| ≤ |Δ| ^ 2 / 3 := by
    rw [anharmonicPerturb_apply]
    have hcos_le : |Real.cos (2 * (coreOmega b * t + φ))| ≤ 1 := Real.abs_cos_le_one _
    calc |Δ ^ 2 / (2 * coreOmega b ^ 2) -
          Δ ^ 2 / (6 * coreOmega b ^ 2) * Real.cos (2 * (coreOmega b * t + φ))|
        ≤ Δ ^ 2 / (2 * coreOmega b ^ 2) +
            Δ ^ 2 / (6 * coreOmega b ^ 2) * |Real.cos (2 * (coreOmega b * t + φ))| := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ Δ ^ 2 / (2 * coreOmega b ^ 2) + Δ ^ 2 / (6 * coreOmega b ^ 2) * 1 := by gcongr
      _ = 2 / (3 * coreOmega b ^ 2) * Δ ^ 2 := by ring
      _ ≤ 2 / (3 * 2) * Δ ^ 2 := by gcongr
      _ = |Δ| ^ 2 / 3 := by rw [sq_abs]; ring
  have hcos1 : |Real.cos (coreOmega b * t + φ)| ≤ 1 := Real.abs_cos_le_one _
  have hζ4 : coreZeta b ^ 4 ≤ 36 := by
    nlinarith [show coreZeta b ^ 4 = (coreZeta b ^ 2) ^ 2 by ring]
  have hζ6 : coreZeta b ^ 6 ≤ 216 := by
    calc coreZeta b ^ 6 = (coreZeta b ^ 2) ^ 3 := by ring
      _ ≤ 6 ^ 3 := pow_le_pow_left₀ hζ_sq hζ_le 3
      _ = 216 := by norm_num
  have hΔ4 : |Δ| ^ 4 ≤ |Δ| ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hΔ (pow_nonneg (abs_nonneg Δ) 3)]
  have hterm₁ :
      |2 * Δ * coreZeta b ^ 4 * Real.cos (coreOmega b * t + φ) * anharmonicPerturb b Δ φ t| ≤
        24 * |Δ| ^ 3 := by
    calc |2 * Δ * coreZeta b ^ 4 * Real.cos (coreOmega b * t + φ) * anharmonicPerturb b Δ φ t|
        = 2 * |Δ| * coreZeta b ^ 4 * |Real.cos (coreOmega b * t + φ)| *
            |anharmonicPerturb b Δ φ t| := by
          simp only [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg hζ_nonneg]
      _ ≤ 2 * |Δ| * 36 * 1 * (|Δ| ^ 2 / 3) := by gcongr
      _ = 24 * |Δ| ^ 3 := by ring
  have hterm₂ : |coreZeta b ^ 6 * anharmonicPerturb b Δ φ t ^ 2| ≤ 24 * |Δ| ^ 3 := by
    calc |coreZeta b ^ 6 * anharmonicPerturb b Δ φ t ^ 2|
        = coreZeta b ^ 6 * |anharmonicPerturb b Δ φ t| ^ 2 := by
          rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg hζ_nonneg]
      _ ≤ 216 * (|Δ| ^ 2 / 3) ^ 2 := by gcongr
      _ = 24 * |Δ| ^ 4 := by ring
      _ ≤ 24 * |Δ| ^ 3 := by gcongr
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]; linarith

end Papers.arxiv_2111_09843
