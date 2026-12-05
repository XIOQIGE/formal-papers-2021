/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Delplace, "Berry-Chern monopoles and
   spectral flows", arXiv:2110.13024 (v1), https://arxiv.org/abs/2110.13024. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13024.Defs
public import Papers.arxiv_2110_13024.DegreeAndWeyl
public import Papers.arxiv_2110_13024.SpinAndBerry
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes

/-!
# Spin-1/2 gauges, Berry curvature, topological obstruction, and spin-`S` monopoles

This module formalizes the Cartesian spin-1/2 eigenstates, spherical spinor gauges, pole
multivaluedness, global continuous/smooth phase obstruction, Berry connection gauge
transformation, Berry curvature gauge invariance, repaired Hellmann–Feynman Berry curvature
formula, and band sum rule from Sections 2.3.3–2.3.4 of Pierre Delplace, *Berry-Chern monopoles
and spectral flows* (`arXiv:2110.13024v1`, CC BY 4.0) under standard Lean axioms.

## Main results

* Spin-`1/2` Cartesian eigenstates (`spinHalfPlusCart`, `spinHalfMinusCart`) repairing the L486
  upper-entry sign typo, together with `pauli_cart_typo_not_eigenvector`.
* Spherical spinor gauges, projector gauge invariance, pole multivaluedness, and global phase
  obstruction (`no_global_continuous_phase_spinHalf`, `no_global_smooth_phase_spinHalf`).
* Berry connection gauge transformation (`berryConnCoeff_gauge_transform`), transition formula
  (`berryConnCoeff_transition_eq`), curvature gauge invariance (`berryCurvCoeff_gauge_invariant`),
  repaired Hellmann–Feynman curvature (`hellmann_feynman_berryCurvCoeff`), and band sum rule
  (`sum_berryCurvCoeff_eq_zero`).

## Source correspondence

* Section 2.3.3 (`eq:state2x2_1`, `eq:state2x2_2`, `eq:gauge_S`, `eq:gauge_N`, `eq:gaugeSN`) and
  Section 2.3.4 (`eq:connection_def`, `eq:connection_gauge`, `eq:coeff_Berry`,
  `eq:practical_Berry`, `eq:chern_constraint`, `eq:transition_function`) of
  `Berry-Chern_monopoles.tex` (`arXiv:2110.13024v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_13024

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix.Norms.Operator Real

/-! ### Section 2.3.3: Spin-`1/2` Cartesian eigenstates and L486 erratum repair -/

/-- Repaired upper Cartesian spin-`1/2` eigenstate `|ψ_+⟩` of `h · σ` (`eq:state2x2_1`). -/
def spinHalfPlusCart (h : Fin 3 → ℝ) : Fin 2 → ℂ :=
  let r := Real.sqrt (h ⬝ᵥ h)
  ((Real.sqrt (2 * r * (r - h 2)) : ℂ)⁻¹) •
    ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), (r - h 2 : ℂ)]

theorem spinHalfPlusCart_def (h : Fin 3 → ℝ) :
    spinHalfPlusCart h =
      ((Real.sqrt (2 * Real.sqrt (h ⬝ᵥ h) * (Real.sqrt (h ⬝ᵥ h) - h 2)) : ℂ)⁻¹) •
        ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), (Real.sqrt (h ⬝ᵥ h) - h 2 : ℂ)] := (rfl)

@[simp]
theorem spinHalfPlusCart_zero (h : Fin 3 → ℝ) :
    spinHalfPlusCart h 0 =
      ((Real.sqrt (2 * Real.sqrt (h ⬝ᵥ h) * (Real.sqrt (h ⬝ᵥ h) - h 2)) : ℂ)⁻¹) *
        ((h 0 : ℂ) - Complex.I * (h 1 : ℂ)) := (rfl)

@[simp]
theorem spinHalfPlusCart_one (h : Fin 3 → ℝ) :
    spinHalfPlusCart h 1 =
      ((Real.sqrt (2 * Real.sqrt (h ⬝ᵥ h) * (Real.sqrt (h ⬝ᵥ h) - h 2)) : ℂ)⁻¹) *
        (Real.sqrt (h ⬝ᵥ h) - h 2 : ℂ) := (rfl)

/-- Repaired lower Cartesian spin-`1/2` eigenstate `|ψ_-⟩` of `h · σ` (`eq:state2x2_1`, with
upper entry `λ_x - i λ_y` repairing the L486 `λ_x + i λ_y` sign typo). -/
def spinHalfMinusCart (h : Fin 3 → ℝ) : Fin 2 → ℂ :=
  let r := Real.sqrt (h ⬝ᵥ h)
  ((Real.sqrt (2 * r * (r + h 2)) : ℂ)⁻¹) •
    ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), -(r + h 2 : ℂ)]

theorem spinHalfMinusCart_def (h : Fin 3 → ℝ) :
    spinHalfMinusCart h =
      ((Real.sqrt (2 * Real.sqrt (h ⬝ᵥ h) * (Real.sqrt (h ⬝ᵥ h) + h 2)) : ℂ)⁻¹) •
        ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), -(Real.sqrt (h ⬝ᵥ h) + h 2 : ℂ)] := (rfl)

@[simp]
theorem spinHalfMinusCart_zero (h : Fin 3 → ℝ) :
    spinHalfMinusCart h 0 =
      ((Real.sqrt (2 * Real.sqrt (h ⬝ᵥ h) * (Real.sqrt (h ⬝ᵥ h) + h 2)) : ℂ)⁻¹) *
        ((h 0 : ℂ) - Complex.I * (h 1 : ℂ)) := (rfl)

@[simp]
theorem spinHalfMinusCart_one (h : Fin 3 → ℝ) :
    spinHalfMinusCart h 1 =
      ((Real.sqrt (2 * Real.sqrt (h ⬝ᵥ h) * (Real.sqrt (h ⬝ᵥ h) + h 2)) : ℂ)⁻¹) *
        -(Real.sqrt (h ⬝ᵥ h) + h 2 : ℂ) := (rfl)

/-- Literal L486 lower-eigenstate formula from `Berry-Chern_monopoles.tex`, kept only to exhibit
the sign typo at `h = ![0, 1, 0]`. -/
def spinHalfMinusCartTypo (h : Fin 3 → ℝ) : Fin 2 → ℂ :=
  let r := Real.sqrt (h ⬝ᵥ h)
  ((Real.sqrt (2 * r * (r + h 2)) : ℂ)⁻¹) •
    ![(h 0 : ℂ) + Complex.I * (h 1 : ℂ), -(r + h 2 : ℂ)]

theorem spinHalfMinusCartTypo_def (h : Fin 3 → ℝ) :
    spinHalfMinusCartTypo h =
      ((Real.sqrt (2 * Real.sqrt (h ⬝ᵥ h) * (Real.sqrt (h ⬝ᵥ h) + h 2)) : ℂ)⁻¹) •
        ![(h 0 : ℂ) + Complex.I * (h 1 : ℂ), -(Real.sqrt (h ⬝ᵥ h) + h 2 : ℂ)] := (rfl)

@[simp]
theorem spinHalfMinusCartTypo_zero (h : Fin 3 → ℝ) :
    spinHalfMinusCartTypo h 0 =
      ((Real.sqrt (2 * Real.sqrt (h ⬝ᵥ h) * (Real.sqrt (h ⬝ᵥ h) + h 2)) : ℂ)⁻¹) *
        ((h 0 : ℂ) + Complex.I * (h 1 : ℂ)) := (rfl)

@[simp]
theorem spinHalfMinusCartTypo_one (h : Fin 3 → ℝ) :
    spinHalfMinusCartTypo h 1 =
      ((Real.sqrt (2 * Real.sqrt (h ⬝ᵥ h) * (Real.sqrt (h ⬝ᵥ h) + h 2)) : ℂ)⁻¹) *
        -(Real.sqrt (h ⬝ᵥ h) + h 2 : ℂ) := (rfl)

private theorem dotProduct_self_nonneg (h : Fin 3 → ℝ) : 0 ≤ h ⬝ᵥ h := by
  simp only [dotProduct, Fin.sum_univ_three, ← sq]
  positivity

private theorem sqrt_dotProduct_sq (h : Fin 3 → ℝ) :
    Real.sqrt (h ⬝ᵥ h) ^ 2 = h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 := by
  rw [Real.sq_sqrt (dotProduct_self_nonneg h), dotProduct, Fin.sum_univ_three]
  ring

private theorem abs_le_sqrt_dotProduct (h : Fin 3 → ℝ) : |h 2| ≤ Real.sqrt (h ⬝ᵥ h) :=
  abs_le.mpr (abs_le_of_sq_le_sq'
    (by rw [sqrt_dotProduct_sq]; nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)])
    (Real.sqrt_nonneg _))

private theorem dotProduct_star_smul_self {m : ℕ} (a : ℝ) (v : Fin m → ℂ) :
    dotProduct (star ((a : ℂ)⁻¹ • v)) ((a : ℂ)⁻¹ • v) =
      ((a : ℂ) ^ 2)⁻¹ * dotProduct (star v) v := by
  calc
    dotProduct (star ((a : ℂ)⁻¹ • v)) ((a : ℂ)⁻¹ • v)
      = ∑ i : Fin m, ((a : ℂ) ^ 2)⁻¹ * (star (v i) * v i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_inv₀,
            Complex.star_def, Complex.conj_ofReal]
          ring
    _ = ((a : ℂ) ^ 2)⁻¹ * dotProduct (star v) v := by
          rw [← Finset.mul_sum]; rfl

/-- `spinHalfPlusCart h` has unit Euclidean norm whenever `‖h‖₂ - h₂ > 0`. -/
theorem spinHalfPlusCart_norm_sq {h : Fin 3 → ℝ} (hh : 0 < Real.sqrt (h ⬝ᵥ h) - h 2) :
    dotProduct (star (spinHalfPlusCart h)) (spinHalfPlusCart h) = 1 := by
  set r := Real.sqrt (h ⬝ᵥ h)
  have hr_pos : 0 < r := by linarith [neg_le_of_abs_le (abs_le_sqrt_dotProduct h)]
  have hden_pos : 0 < 2 * r * (r - h 2) := by positivity
  have hden_ne : (Real.sqrt (2 * r * (r - h 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hden_pos).ne'
  have hden_sq : (Real.sqrt (2 * r * (r - h 2)) : ℂ) ^ 2 = 2 * (r : ℂ) * ((r : ℂ) - h 2) := by
    exact_mod_cast Real.sq_sqrt hden_pos.le
  have hsq_r : (r : ℂ) ^ 2 = (h 0 : ℂ) ^ 2 + (h 1 : ℂ) ^ 2 + (h 2 : ℂ) ^ 2 := by
    exact_mod_cast sqrt_dotProduct_sq h
  rw [spinHalfPlusCart_def, dotProduct_star_smul_self]
  have hnum : dotProduct (star ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), (r - h 2 : ℂ)])
      ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), (r - h 2 : ℂ)] = 2 * (r : ℂ) * ((r : ℂ) - h 2) := by
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, Complex.star_def, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    linear_combination -hsq_r - (h 1 : ℂ) ^ 2 * Complex.I_sq
  rw [hnum, hden_sq, inv_mul_cancel₀ (by rw [← hden_sq]; exact pow_ne_zero 2 hden_ne)]

/-- `spinHalfMinusCart h` has unit Euclidean norm whenever `‖h‖₂ + h₂ > 0`. -/
theorem spinHalfMinusCart_norm_sq {h : Fin 3 → ℝ} (hh : 0 < Real.sqrt (h ⬝ᵥ h) + h 2) :
    dotProduct (star (spinHalfMinusCart h)) (spinHalfMinusCart h) = 1 := by
  set r := Real.sqrt (h ⬝ᵥ h)
  have hr_pos : 0 < r := by linarith [le_of_abs_le (abs_le_sqrt_dotProduct h)]
  have hden_pos : 0 < 2 * r * (r + h 2) := by positivity
  have hden_ne : (Real.sqrt (2 * r * (r + h 2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hden_pos).ne'
  have hden_sq : (Real.sqrt (2 * r * (r + h 2)) : ℂ) ^ 2 = 2 * (r : ℂ) * ((r : ℂ) + h 2) := by
    exact_mod_cast Real.sq_sqrt hden_pos.le
  have hsq_r : (r : ℂ) ^ 2 = (h 0 : ℂ) ^ 2 + (h 1 : ℂ) ^ 2 + (h 2 : ℂ) ^ 2 := by
    exact_mod_cast sqrt_dotProduct_sq h
  rw [spinHalfMinusCart_def, dotProduct_star_smul_self]
  have hnum : dotProduct (star ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), -(r + h 2 : ℂ)])
      ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), -(r + h 2 : ℂ)] = 2 * (r : ℂ) * ((r : ℂ) + h 2) := by
    simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, Complex.star_def, map_neg, map_add, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    linear_combination -hsq_r - (h 1 : ℂ) ^ 2 * Complex.I_sq
  rw [hnum, hden_sq, inv_mul_cancel₀ (by rw [← hden_sq]; exact pow_ne_zero 2 hden_ne)]

/-- `spinHalfPlusCart h` and `spinHalfMinusCart h` are orthogonal for all `h : Fin 3 → ℝ`. -/
theorem spinHalfPlusCart_dot_spinHalfMinusCart (h : Fin 3 → ℝ) :
    dotProduct (star (spinHalfPlusCart h)) (spinHalfMinusCart h) = 0 := by
  let r := Real.sqrt (h ⬝ᵥ h)
  have hsq_r : (r : ℂ) ^ 2 = (h 0 : ℂ) ^ 2 + (h 1 : ℂ) ^ 2 + (h 2 : ℂ) ^ 2 := by
    exact_mod_cast sqrt_dotProduct_sq h
  rw [spinHalfPlusCart_def, spinHalfMinusCart_def]
  change dotProduct (star (((Real.sqrt (2 * r * (r - h 2)) : ℂ)⁻¹) •
      ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), (r - h 2 : ℂ)]))
      (((Real.sqrt (2 * r * (r + h 2)) : ℂ)⁻¹) •
        ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), -(r + h 2 : ℂ)]) = 0
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_mul, map_inv₀,
    map_sub, Complex.conj_ofReal, Complex.conj_I]
  linear_combination
    ((Real.sqrt (2 * r * (r - h 2)) : ℂ)⁻¹ * (Real.sqrt (2 * r * (r + h 2)) : ℂ)⁻¹) *
      (-hsq_r - (h 1 : ℂ) ^ 2 * Complex.I_sq)

/-- `spinHalfPlusCart h` is a `+‖h‖₂` eigenvector of `TauCeti.pauli h`. -/
theorem pauli_mulVec_spinHalfPlusCart (h : Fin 3 → ℝ) :
    TauCeti.pauli h *ᵥ spinHalfPlusCart h = (Real.sqrt (h ⬝ᵥ h) : ℂ) • spinHalfPlusCart h := by
  let r := Real.sqrt (h ⬝ᵥ h)
  have hsq_r : (r : ℂ) ^ 2 = (h 0 : ℂ) ^ 2 + (h 1 : ℂ) ^ 2 + (h 2 : ℂ) ^ 2 := by
    exact_mod_cast sqrt_dotProduct_sq h
  rw [spinHalfPlusCart_def, Matrix.mulVec_smul, smul_comm]
  congr 1
  change TauCeti.pauli h *ᵥ ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), (r - h 2 : ℂ)] =
    (r : ℂ) • ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), (r - h 2 : ℂ)]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.pauli_apply]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.pauli_apply]
    linear_combination -hsq_r - (h 1 : ℂ) ^ 2 * Complex.I_sq

/-- `spinHalfMinusCart h` is a `-‖h‖₂` eigenvector of `TauCeti.pauli h`. -/
theorem pauli_mulVec_spinHalfMinusCart (h : Fin 3 → ℝ) :
    TauCeti.pauli h *ᵥ spinHalfMinusCart h =
      -(Real.sqrt (h ⬝ᵥ h) : ℂ) • spinHalfMinusCart h := by
  let r := Real.sqrt (h ⬝ᵥ h)
  have hsq_r : (r : ℂ) ^ 2 = (h 0 : ℂ) ^ 2 + (h 1 : ℂ) ^ 2 + (h 2 : ℂ) ^ 2 := by
    exact_mod_cast sqrt_dotProduct_sq h
  rw [spinHalfMinusCart_def, Matrix.mulVec_smul, smul_comm]
  congr 1
  change TauCeti.pauli h *ᵥ ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), -(r + h 2 : ℂ)] =
    -(r : ℂ) • ![(h 0 : ℂ) - Complex.I * (h 1 : ℂ), -(r + h 2 : ℂ)]
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.pauli_apply]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.pauli_apply]
    linear_combination -hsq_r - (h 1 : ℂ) ^ 2 * Complex.I_sq

/-- Counterexample refuting the L486 upper-entry sign `λ_x + i λ_y` for `|ψ_-⟩`: at `h = (0, 1, 0)`,
`spinHalfMinusCartTypo h` is a `+1` eigenvector rather than a `-1` eigenvector. -/
theorem pauli_cart_typo_not_eigenvector :
    TauCeti.pauli ![0, 1, 0] *ᵥ spinHalfMinusCartTypo ![0, 1, 0] ≠
      -(Real.sqrt (![0, 1, 0] ⬝ᵥ ![0, 1, 0]) : ℂ) • spinHalfMinusCartTypo ![0, 1, 0] := by
  have hdot : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  intro heq
  have h1 := congrFun heq 1
  rw [spinHalfMinusCartTypo_def, hdot, Real.sqrt_one] at h1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, TauCeti.pauli_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_zero, Complex.ofReal_one,
    zero_add, one_mul] at h1
  have h1' : ((Real.sqrt 2 : ℂ)⁻¹) = -((Real.sqrt 2 : ℂ)⁻¹) := by
    norm_num at h1
    rw [mul_left_comm, Complex.I_mul_I, mul_neg_one] at h1
    exact h1.symm
  have hinv : ((Real.sqrt 2 : ℂ)⁻¹) = 0 := by
    have h2 : (2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) = 0 := by linear_combination h1'
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne' (inv_eq_zero.mp hinv)

/-! ### Section 2.3.3: Spherical spinor gauges, projectors, and pole multivaluedness -/

private theorem star_exp_I_mul_self (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add, show -Complex.I * (t : ℂ) + Complex.I * (t : ℂ) = 0 by ring,
    Complex.exp_zero]

private theorem dotProduct_star_unit_smul {m : ℕ} {z : ℂ} (hz : star z * z = 1)
    (v : Fin m → ℂ) :
    dotProduct (star (z • v)) (z • v) = dotProduct (star v) v := by
  calc
    dotProduct (star (z • v)) (z • v)
      = ∑ i : Fin m, (star z * z) * (star (v i) * v i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul]
          ring
    _ = (star z * z) * dotProduct (star v) v := by rw [← Finset.mul_sum]; rfl
    _ = dotProduct (star v) v := by rw [hz, one_mul]

/-- `spinHalfSouthSpinor θ φ` has unit Euclidean norm. -/
theorem spinHalfSouthSpinor_norm_sq (θ φ : ℝ) :
    dotProduct (star (spinHalfSouthSpinor θ φ)) (spinHalfSouthSpinor θ φ) = 1 := by
  have hexp :
      star (Complex.exp (-Complex.I * (φ : ℂ))) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    simpa [neg_mul] using star_exp_I_mul_self (-φ)
  have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply, spinHalfSouthSpinor_zero,
    spinHalfSouthSpinor_one, Complex.star_def, map_mul, Complex.conj_ofReal]
  calc
    (Real.cos (θ / 2) : ℂ) * star (Complex.exp (-Complex.I * (φ : ℂ))) *
        ((Real.cos (θ / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)
      = (Real.cos (θ / 2) : ℂ) ^ 2 *
          (star (Complex.exp (-Complex.I * (φ : ℂ))) * Complex.exp (-Complex.I * (φ : ℂ))) +
          (Real.sin (θ / 2) : ℂ) ^ 2 := by ring
    _ = 1 := by rw [hexp, mul_one, htrig]

/-- `spinHalfNorthSpinor θ φ` and `spinHalfSouthSpinor θ φ` differ by the `U(1)` gauge factor
`exp(i φ)` (`eq:gaugeSN`). -/
theorem spinHalfNorthSpinor_eq_exp_smul_south (θ φ : ℝ) :
    spinHalfNorthSpinor θ φ = Complex.exp (Complex.I * (φ : ℂ)) • spinHalfSouthSpinor θ φ := by
  ext i
  fin_cases i
  · change spinHalfNorthSpinor θ φ 0 =
      Complex.exp (Complex.I * (φ : ℂ)) * spinHalfSouthSpinor θ φ 0
    simp only [spinHalfNorthSpinor_zero, spinHalfSouthSpinor_zero]
    rw [mul_left_comm, ← Complex.exp_add,
      show Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 by ring, Complex.exp_zero, mul_one]
  · change spinHalfNorthSpinor θ φ 1 =
      Complex.exp (Complex.I * (φ : ℂ)) * spinHalfSouthSpinor θ φ 1
    simp only [spinHalfNorthSpinor_one, spinHalfSouthSpinor_one]
    ring

/-- `spinHalfNorthSpinor θ φ` has unit Euclidean norm. -/
theorem spinHalfNorthSpinor_norm_sq (θ φ : ℝ) :
    dotProduct (star (spinHalfNorthSpinor θ φ)) (spinHalfNorthSpinor θ φ) = 1 := by
  rw [spinHalfNorthSpinor_eq_exp_smul_south, dotProduct_star_unit_smul (star_exp_I_mul_self φ),
    spinHalfSouthSpinor_norm_sq]

private theorem star_smul_vec {m : ℕ} (c : ℂ) (v : Fin m → ℂ) :
    star (c • v) = star c • star v :=
  funext fun i ↦ star_mul' c (v i)

/-- `spinHalfMinusSouthSpinor θ φ` has unit Euclidean norm. -/
theorem spinHalfMinusSouthSpinor_norm_sq (θ φ : ℝ) :
    dotProduct (star (spinHalfMinusSouthSpinor θ φ)) (spinHalfMinusSouthSpinor θ φ) = 1 := by
  have hexp :
      star (Complex.exp (-Complex.I * (φ : ℂ))) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    simpa [neg_mul] using star_exp_I_mul_self (-φ)
  have htrig : (Real.sin (θ / 2) : ℂ) ^ 2 + (Real.cos (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
    spinHalfMinusSouthSpinor_zero, spinHalfMinusSouthSpinor_one, Complex.star_def, map_mul,
    map_neg, Complex.conj_ofReal]
  calc
    (Real.sin (θ / 2) : ℂ) * star (Complex.exp (-Complex.I * (φ : ℂ))) *
        ((Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) +
      -(Real.cos (θ / 2) : ℂ) * -(Real.cos (θ / 2) : ℂ)
      = (Real.sin (θ / 2) : ℂ) ^ 2 *
          (star (Complex.exp (-Complex.I * (φ : ℂ))) * Complex.exp (-Complex.I * (φ : ℂ))) +
          (Real.cos (θ / 2) : ℂ) ^ 2 := by ring
    _ = 1 := by rw [hexp, mul_one, htrig]

/-- Orthogonality of `spinHalfSouthSpinor` and `spinHalfMinusSouthSpinor`. -/
theorem spinHalfSouthSpinor_dot_minus (θ φ : ℝ) :
    dotProduct (star (spinHalfSouthSpinor θ φ)) (spinHalfMinusSouthSpinor θ φ) = 0 := by
  have hexp :
      star (Complex.exp (-Complex.I * (φ : ℂ))) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    simpa [neg_mul] using star_exp_I_mul_self (-φ)
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Pi.star_apply, spinHalfSouthSpinor_zero,
    spinHalfSouthSpinor_one, spinHalfMinusSouthSpinor_zero, spinHalfMinusSouthSpinor_one,
    Complex.star_def, map_mul, Complex.conj_ofReal]
  calc
    (Real.cos (θ / 2) : ℂ) * star (Complex.exp (-Complex.I * (φ : ℂ))) *
        ((Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) +
      (Real.sin (θ / 2) : ℂ) * -(Real.cos (θ / 2) : ℂ)
      = (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) *
          (star (Complex.exp (-Complex.I * (φ : ℂ))) * Complex.exp (-Complex.I * (φ : ℂ))) -
          (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by ring
    _ = 0 := by rw [hexp, mul_one]; ring

/-- `spinHalfNorthSpinor θ φ` is a `+1` eigenvector of `TauCeti.pauli (unitSphereVec θ φ)`. -/
theorem pauli_unitSphereVec_mulVec_north (θ φ : ℝ) :
    TauCeti.pauli (unitSphereVec θ φ) *ᵥ spinHalfNorthSpinor θ φ = spinHalfNorthSpinor θ φ := by
  have h := congrArg ((2 : ℂ) • ·) (spinDot_unitSphereVec_mulVec_spinRotatedState 1 0 θ φ)
  rw [← Matrix.smul_mulVec, two_smul_spinDot_one, spinRotatedState_one_zero] at h
  have hproj : spinProj 1 0 = 1 / 2 := by simp [spinProj_def]
  rw [hproj, smul_smul] at h
  simpa using h

/-- `spinHalfSouthSpinor θ φ` is a `+1` eigenvector of `TauCeti.pauli (unitSphereVec θ φ)`. -/
theorem pauli_unitSphereVec_mulVec_south (θ φ : ℝ) :
    TauCeti.pauli (unitSphereVec θ φ) *ᵥ spinHalfSouthSpinor θ φ = spinHalfSouthSpinor θ φ := by
  have h := pauli_unitSphereVec_mulVec_north θ φ
  rw [spinHalfNorthSpinor_eq_exp_smul_south, Matrix.mulVec_smul] at h
  have h2 := congrArg (Complex.exp (-Complex.I * (φ : ℂ)) • ·) h
  simpa [smul_smul, ← Complex.exp_add] using h2

/-- `spinHalfMinusSouthSpinor θ φ` is a `-1` eigenvector of `TauCeti.pauli (unitSphereVec θ φ)`. -/
theorem pauli_unitSphereVec_mulVec_minusSouth (θ φ : ℝ) :
    TauCeti.pauli (unitSphereVec θ φ) *ᵥ spinHalfMinusSouthSpinor θ φ =
      -spinHalfMinusSouthSpinor θ φ := by
  have h := congrArg ((2 : ℂ) • ·) (spinDot_unitSphereVec_mulVec_spinRotatedState 1 1 θ φ)
  rw [← Matrix.smul_mulVec, two_smul_spinDot_one, spinRotatedState_one_one,
    Matrix.mulVec_neg] at h
  have hproj : spinProj 1 1 = -(1 / 2) := by simp [spinProj_def]; norm_num
  rw [hproj, smul_smul] at h
  have h' : -(TauCeti.pauli (unitSphereVec θ φ) *ᵥ spinHalfMinusSouthSpinor θ φ) =
      spinHalfMinusSouthSpinor θ φ := by
    simpa [← neg_smul] using h
  exact neg_eq_iff_eq_neg.mp h'

/-- On `0 < θ < π`, the Cartesian spinor `spinHalfPlusCart (unitSphereVec θ φ)` agrees with the
spherical south gauge `spinHalfSouthSpinor θ φ`. -/
theorem spinHalfPlusCart_unitSphereVec_eq_south {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi)
    (φ : ℝ) :
    spinHalfPlusCart (unitSphereVec θ φ) = spinHalfSouthSpinor θ φ := by
  have hnorm : unitSphereVec θ φ ⬝ᵥ unitSphereVec θ φ = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, unitSphereVec_zero,
      unitSphereVec_one, unitSphereVec_two]
    calc
      Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ) +
        Real.sin θ * Real.sin φ * (Real.sin θ * Real.sin φ) + Real.cos θ * Real.cos θ
        = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1mcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have hc := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsqrt : Real.sqrt (2 * 1 * (1 - Real.cos θ)) = 2 * Real.sin (θ / 2) := by
    rw [mul_one, h1mcos, show 2 * (2 * Real.sin (θ / 2) ^ 2) = (2 * Real.sin (θ / 2)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hsinθ : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have hs := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hs
    linarith
  have hne : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_half_pos.ne'
  ext i
  fin_cases i
  · change spinHalfPlusCart (unitSphereVec θ φ) 0 = spinHalfSouthSpinor θ φ 0
    rw [spinHalfPlusCart_zero, hnorm, Real.sqrt_one, unitSphereVec_two, hsqrt, unitSphereVec_zero,
      unitSphereVec_one, hsinθ, spinHalfSouthSpinor_zero,
      show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    field_simp [hne]
    ring
  · change spinHalfPlusCart (unitSphereVec θ φ) 1 = spinHalfSouthSpinor θ φ 1
    rw [spinHalfPlusCart_one, hnorm, Real.sqrt_one, unitSphereVec_two, hsqrt,
      spinHalfSouthSpinor_one, ← Complex.ofReal_sub, h1mcos]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    field_simp [hne]

/-- Gauge invariance of `stateProjector`: `|e^{iχ} ψ⟩⟨e^{iχ} ψ| = |ψ⟩⟨ψ|`. -/
theorem stateProjector_exp_smul {m : ℕ} (χ : ℝ) (ψ : Fin m → ℂ) :
    stateProjector (Complex.exp (Complex.I * (χ : ℂ)) • ψ) = stateProjector ψ := by
  have hexp : Complex.exp (Complex.I * (χ : ℂ)) * star (Complex.exp (Complex.I * (χ : ℂ))) = 1 := by
    rw [mul_comm]; exact star_exp_I_mul_self χ
  ext i j
  simp only [stateProjector_apply, Pi.smul_apply, smul_eq_mul, star_mul]
  calc
    Complex.exp (Complex.I * (χ : ℂ)) * ψ i *
        (star (ψ j) * star (Complex.exp (Complex.I * (χ : ℂ))))
      = (Complex.exp (Complex.I * (χ : ℂ)) * star (Complex.exp (Complex.I * (χ : ℂ)))) *
          (ψ i * star (ψ j)) := by ring
    _ = ψ i * star (ψ j) := by rw [hexp, one_mul]

/-- The rank-1 projector `|ψ_+⟩⟨ψ_+|` agrees in the north and south gauges. -/
theorem stateProjector_spinHalfNorth_eq_south (θ φ : ℝ) :
    stateProjector (spinHalfNorthSpinor θ φ) = stateProjector (spinHalfSouthSpinor θ φ) := by
  rw [spinHalfNorthSpinor_eq_exp_smul_south, stateProjector_exp_smul]

/-- Multivaluedness of `spinHalfSouthSpinor` at the north pole `θ = 0`. -/
theorem spinHalfSouthSpinor_northPole_ne :
    spinHalfSouthSpinor 0 0 ≠ spinHalfSouthSpinor 0 Real.pi := by
  intro h
  have h0 := congrFun h 0
  simp only [spinHalfSouthSpinor_zero, zero_div, Real.cos_zero, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_mul] at h0
  rw [show -(Complex.I * (Real.pi : ℂ)) = -((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I] at h0
  norm_num at h0

/-- Multivaluedness of `spinHalfNorthSpinor` at the south pole `θ = π`. -/
theorem spinHalfNorthSpinor_southPole_ne :
    spinHalfNorthSpinor Real.pi 0 ≠ spinHalfNorthSpinor Real.pi Real.pi := by
  intro h
  have h1 := congrFun h 1
  simp only [spinHalfNorthSpinor_one, Real.sin_pi_div_two, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h1
  rw [mul_comm Complex.I, Complex.exp_pi_mul_I] at h1
  norm_num at h1

private theorem continuous_int_const {g : ℝ → ℝ} (hg : Continuous g)
    (hint : ∀ x : ℝ, ∃ k : ℤ, g x = (k : ℝ)) : ∀ x : ℝ, g x = g 0 := by
  obtain ⟨k₀, hk₀⟩ := hint 0
  have hclopen : IsClopen {x : ℝ | g x = (k₀ : ℝ)} := by
    refine ⟨isClosed_singleton.preimage hg, ?_⟩
    rw [show {x : ℝ | g x = (k₀ : ℝ)} = g ⁻¹' Ioo ((k₀ : ℝ) - 1 / 2) ((k₀ : ℝ) + 1 / 2) from by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, mem_Ioo]
      constructor
      · intro h; rw [h]; constructor <;> linarith
      · rintro ⟨h1, h2⟩
        obtain ⟨k, hk⟩ := hint x
        rw [hk] at h1 h2 ⊢
        have hk' : k = k₀ := by
          exact_mod_cast Int.le_antisymm
            (Int.lt_add_one_iff.mp (by exact_mod_cast show (k : ℝ) < (k₀ : ℝ) + 1 by linarith))
            (Int.lt_add_one_iff.mp (by exact_mod_cast show (k₀ : ℝ) < (k : ℝ) + 1 by linarith))
        rw [hk']]
    exact isOpen_Ioo.preimage hg
  have huniv : {x : ℝ | g x = (k₀ : ℝ)} = univ := hclopen.eq_univ ⟨0, hk₀⟩
  intro x
  have hx : x ∈ {y : ℝ | g y = (k₀ : ℝ)} := by rw [huniv]; trivial
  exact hx.trans hk₀.symm

/-- Topological obstruction to a global continuous phase `χ(θ, φ)` making
`exp(i χ(θ, φ)) • spinHalfSouthSpinor θ φ` `2π`-periodic in `φ` and single-valued at both poles.
-/
theorem no_global_continuous_phase_spinHalf
    (χ : ℝ → ℝ → ℝ) (hχ : Continuous (fun p : ℝ × ℝ ↦ χ p.1 p.2))
    (hper : ∀ θ φ : ℝ,
      Complex.exp (Complex.I * (χ θ (φ + 2 * Real.pi) : ℂ)) •
          spinHalfSouthSpinor θ (φ + 2 * Real.pi) =
        Complex.exp (Complex.I * (χ θ φ : ℂ)) • spinHalfSouthSpinor θ φ)
    (hN : ∀ φ : ℝ,
      Complex.exp (Complex.I * (χ 0 φ : ℂ)) • spinHalfSouthSpinor 0 φ =
        Complex.exp (Complex.I * (χ 0 0 : ℂ)) • spinHalfSouthSpinor 0 0)
    (hS : ∀ φ : ℝ,
      Complex.exp (Complex.I * (χ Real.pi φ : ℂ)) • spinHalfSouthSpinor Real.pi φ =
        Complex.exp (Complex.I * (χ Real.pi 0 : ℂ)) • spinHalfSouthSpinor Real.pi 0) :
    False := by
  have hN_exp (φ : ℝ) :
      Complex.exp (((χ 0 φ - φ - χ 0 0 : ℝ) : ℂ) * Complex.I) = 1 := by
    have h0 := congrFun (hN φ) 0
    simp only [Pi.smul_apply, smul_eq_mul, spinHalfSouthSpinor_zero, zero_div, Real.cos_zero,
      Complex.ofReal_one, one_mul, neg_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one] at h0
    rw [← Complex.exp_add] at h0
    have hmul := congrArg (· * Complex.exp (-(Complex.I * (χ 0 0 : ℂ)))) h0
    rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hmul
    rw [show ((χ 0 φ - φ - χ 0 0 : ℝ) : ℂ) * Complex.I =
      Complex.I * (χ 0 φ : ℂ) + -(Complex.I * (φ : ℂ)) + -(Complex.I * (χ 0 0 : ℂ)) by
      push_cast; ring]
    exact hmul
  have hN_int (φ : ℝ) : ∃ k : ℤ, (χ 0 φ - φ - χ 0 0) / (2 * Real.pi) = (k : ℝ) := by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (hN_exp φ)
    refine ⟨k, ?_⟩
    rw [show χ 0 φ - φ - χ 0 0 = (k : ℝ) * (2 * Real.pi) by simpa using congrArg Complex.im hk,
      mul_div_cancel_right₀ _ (by positivity)]
  have hN_const : (χ 0 (2 * Real.pi) - 2 * Real.pi - χ 0 0) / (2 * Real.pi) = 0 := by
    have hc : Continuous fun φ : ℝ ↦ (χ 0 φ - φ - χ 0 0) / (2 * Real.pi) :=
      (((hχ.comp (continuous_const.prodMk continuous_id)).sub continuous_id).sub
        continuous_const).div_const _
    simpa using continuous_int_const hc hN_int (2 * Real.pi)
  have hS_exp (φ : ℝ) : Complex.exp (((χ Real.pi φ - χ Real.pi 0 : ℝ) : ℂ) * Complex.I) = 1 := by
    have h1 := congrFun (hS φ) 1
    simp only [Pi.smul_apply, smul_eq_mul, spinHalfSouthSpinor_one, Real.sin_pi_div_two,
      Complex.ofReal_one, mul_one] at h1
    have hmul := congrArg (· * Complex.exp (-(Complex.I * (χ Real.pi 0 : ℂ)))) h1
    rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hmul
    rw [show ((χ Real.pi φ - χ Real.pi 0 : ℝ) : ℂ) * Complex.I =
      Complex.I * (χ Real.pi φ : ℂ) + -(Complex.I * (χ Real.pi 0 : ℂ)) by push_cast; ring]
    exact hmul
  have hS_int (φ : ℝ) : ∃ k : ℤ, (χ Real.pi φ - χ Real.pi 0) / (2 * Real.pi) = (k : ℝ) := by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (hS_exp φ)
    refine ⟨k, ?_⟩
    rw [show χ Real.pi φ - χ Real.pi 0 = (k : ℝ) * (2 * Real.pi) by
      simpa using congrArg Complex.im hk, mul_div_cancel_right₀ _ (by positivity)]
  have hS_const : (χ Real.pi (2 * Real.pi) - χ Real.pi 0) / (2 * Real.pi) = 0 := by
    have hc : Continuous fun φ : ℝ ↦ (χ Real.pi φ - χ Real.pi 0) / (2 * Real.pi) :=
      ((hχ.comp (continuous_const.prodMk continuous_id)).sub continuous_const).div_const _
    simpa using continuous_int_const hc hS_int (2 * Real.pi)
  have hper_exp (θ : ℝ) :
      Complex.exp (((χ θ (2 * Real.pi) - χ θ 0 : ℝ) : ℂ) * Complex.I) = 1 := by
    have hp := hper θ 0
    have hs_per : spinHalfSouthSpinor θ (0 + 2 * Real.pi) = spinHalfSouthSpinor θ 0 := by
      ext i
      fin_cases i
      · change spinHalfSouthSpinor θ (0 + 2 * Real.pi) 0 = spinHalfSouthSpinor θ 0 0
        simp only [spinHalfSouthSpinor_zero, zero_add, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, mul_one]
        rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = -(2 * Real.pi * Complex.I) by
            push_cast; ring,
          Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
      · change spinHalfSouthSpinor θ (0 + 2 * Real.pi) 1 = spinHalfSouthSpinor θ 0 1
        simp [spinHalfSouthSpinor_one]
    simp only [zero_add] at hp hs_per
    rw [hs_per] at hp
    have hdp := congrArg (dotProduct (star (spinHalfSouthSpinor θ 0))) hp
    rw [dotProduct_smul, dotProduct_smul, spinHalfSouthSpinor_norm_sq, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at hdp
    have hmul := congrArg (· * Complex.exp (-(Complex.I * (χ θ 0 : ℂ)))) hdp
    rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hmul
    rw [show ((χ θ (2 * Real.pi) - χ θ 0 : ℝ) : ℂ) * Complex.I =
      Complex.I * (χ θ (2 * Real.pi) : ℂ) + -(Complex.I * (χ θ 0 : ℂ)) by push_cast; ring]
    exact hmul
  have hper_int (θ : ℝ) : ∃ k : ℤ, (χ θ (2 * Real.pi) - χ θ 0) / (2 * Real.pi) = (k : ℝ) := by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (hper_exp θ)
    refine ⟨k, ?_⟩
    rw [show χ θ (2 * Real.pi) - χ θ 0 = (k : ℝ) * (2 * Real.pi) by
      simpa using congrArg Complex.im hk, mul_div_cancel_right₀ _ (by positivity)]
  have hg_cont : Continuous fun θ : ℝ ↦ (χ θ (2 * Real.pi) - χ θ 0) / (2 * Real.pi) :=
    ((hχ.comp (continuous_id.prodMk continuous_const)).sub
      (hχ.comp (continuous_id.prodMk continuous_const))).div_const _
  have hconst_pi := continuous_int_const hg_cont hper_int Real.pi
  have hval0 : (χ 0 (2 * Real.pi) - χ 0 0) / (2 * Real.pi) = 1 := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi] at hN_const ⊢
    linarith
  linarith [hconst_pi, hval0, hS_const]

/-- No smooth global phase `χ(θ, φ)` makes `exp(i χ(θ, φ)) • spinHalfSouthSpinor θ φ`
`2π`-periodic in `φ` and well-defined at both poles `θ = 0` and `θ = π`. -/
theorem no_global_smooth_phase_spinHalf
    (χ : ℝ → ℝ → ℝ) (hχ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ χ p.1 p.2))
    (hper : ∀ θ φ : ℝ,
      Complex.exp (Complex.I * (χ θ (φ + 2 * Real.pi) : ℂ)) •
          spinHalfSouthSpinor θ (φ + 2 * Real.pi) =
        Complex.exp (Complex.I * (χ θ φ : ℂ)) • spinHalfSouthSpinor θ φ)
    (hN : ∀ φ : ℝ,
      Complex.exp (Complex.I * (χ 0 φ : ℂ)) • spinHalfSouthSpinor 0 φ =
        Complex.exp (Complex.I * (χ 0 0 : ℂ)) • spinHalfSouthSpinor 0 0)
    (hS : ∀ φ : ℝ,
      Complex.exp (Complex.I * (χ Real.pi φ : ℂ)) • spinHalfSouthSpinor Real.pi φ =
        Complex.exp (Complex.I * (χ Real.pi 0 : ℂ)) • spinHalfSouthSpinor Real.pi 0) :
    False :=
  no_global_continuous_phase_spinHalf χ hχ.continuous hper hN hS

/-- In particular, no smooth `2π`-periodic phase `χ` (`χ θ (φ + 2π) = χ θ φ`) yields well-defined
values at both poles. -/
theorem no_global_smooth_phase_spinHalf_periodic
    (χ : ℝ → ℝ → ℝ) (hχ : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ χ p.1 p.2))
    (hper : ∀ θ φ : ℝ, χ θ (φ + 2 * Real.pi) = χ θ φ)
    (hN : ∀ φ : ℝ,
      Complex.exp (Complex.I * (χ 0 φ : ℂ)) • spinHalfSouthSpinor 0 φ =
        Complex.exp (Complex.I * (χ 0 0 : ℂ)) • spinHalfSouthSpinor 0 0)
    (hS : ∀ φ : ℝ,
      Complex.exp (Complex.I * (χ Real.pi φ : ℂ)) • spinHalfSouthSpinor Real.pi φ =
        Complex.exp (Complex.I * (χ Real.pi 0 : ℂ)) • spinHalfSouthSpinor Real.pi 0) :
    False := by
  refine no_global_smooth_phase_spinHalf χ hχ (fun θ φ ↦ ?_) hN hS
  rw [hper]
  congr 1
  ext i
  fin_cases i
  · change spinHalfSouthSpinor θ (φ + 2 * Real.pi) 0 = spinHalfSouthSpinor θ φ 0
    simp only [spinHalfSouthSpinor_zero]
    rw [show -Complex.I * ((φ + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (φ : ℂ) + -(2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  · change spinHalfSouthSpinor θ (φ + 2 * Real.pi) 1 = spinHalfSouthSpinor θ φ 1
    simp [spinHalfSouthSpinor_one]

/-! ### Section 2.3.4: Berry connection, gauge invariance, Hellmann–Feynman, and sum rule -/

private theorem hasFDerivAt_dotProduct_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {u v : E → Fin m → ℂ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    HasFDerivAt (fun y ↦ dotProduct (star (u y)) (v y))
      (∑ i : Fin m,
        ((v x i) • (Complex.conjCLE.toContinuousLinearMap.comp
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ u x))) +
        (star (u x i)) • ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ v x)))) x := by
  have hterm (i : Fin m) :
      HasFDerivAt (fun y ↦ star (u y i) * v y i)
        ((v x i) • (Complex.conjCLE.toContinuousLinearMap.comp
            ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ u x))) +
          (star (u x i)) • ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ v x))) x := by
    have hui : HasFDerivAt (fun y ↦ u y i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ u x)) x := by
      change HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) i ∘ u) _ x
      exact (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt
    have hsui : HasFDerivAt (fun y ↦ star (u y i))
        (Complex.conjCLE.toContinuousLinearMap.comp
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ u x))) x :=
      Complex.conjCLE.hasFDerivAt.comp x hui
    have hvi : HasFDerivAt (fun y ↦ v y i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ v x)) x := by
      change HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) i ∘ v) _ x
      exact (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp x hv.hasFDerivAt
    exact (hsui.fun_mul hvi).congr_fderiv (by ext w; simp [add_comm, smul_eq_mul])
  simpa [dotProduct] using HasFDerivAt.fun_sum fun i _ ↦ hterm i

private theorem fderiv_dotProduct_star_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {u v : E → Fin m → ℂ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (w : E) :
    fderiv ℝ (fun y ↦ dotProduct (star (u y)) (v y)) x w =
      dotProduct (star (fderiv ℝ u x w)) (v x) + dotProduct (star (u x)) (fderiv ℝ v x w) := by
  rw [(hasFDerivAt_dotProduct_star hu hv).fderiv]
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Finset.sum_add_distrib, dotProduct, Pi.star_apply, Complex.star_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private theorem dotProduct_star_conj {m : ℕ} (u v : Fin m → ℂ) :
    star (dotProduct (star u) v) = dotProduct (star v) u := by
  simp [dotProduct, star_mul, mul_comm]

private theorem dotProduct_star_hermitian_mulVec {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (u v : Fin m → ℂ) :
    dotProduct (star u) (A *ᵥ v) = dotProduct (star (A *ᵥ u)) v := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hA.eq]

private theorem dotProduct_star_self_deriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {ψ : E → Fin m → ℂ} {x : E}
    (hψ : DifferentiableAt ℝ ψ x) (hnorm : ∀ᶠ y in 𝓝 x, dotProduct (star (ψ y)) (ψ y) = 1)
    (w : E) :
    dotProduct (star (fderiv ℝ ψ x w)) (ψ x) = -dotProduct (star (ψ x)) (fderiv ℝ ψ x w) := by
  have hconst : fderiv ℝ (fun y ↦ dotProduct (star (ψ y)) (ψ y)) x w = 0 := by
    have hev : (fun y ↦ dotProduct (star (ψ y)) (ψ y)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := hnorm
    rw [hev.fderiv_eq]; simp
  rw [fderiv_dotProduct_star_apply hψ hψ w] at hconst
  exact eq_neg_of_add_eq_zero_left hconst

/-- Berry connection transformation under a smooth `U(1)`-valued phase factor `u(y) • ψ(y)`
(`star u * u = 1`). -/
theorem berryConnCoeff_unit_smul {ι : Type*} [Finite ι] [DecidableEq ι] {m : ℕ}
    {ψ : (ι → ℝ) → Fin m → ℂ} {u : (ι → ℝ) → ℂ} (j : ι) (x : ι → ℝ)
    (hψ : DifferentiableAt ℝ ψ x) (hu : DifferentiableAt ℝ u x)
    (hu_unit : star (u x) * u x = 1) (hnorm : dotProduct (star (ψ x)) (ψ x) = 1) :
    berryConnCoeff (fun y ↦ u y • ψ y) j x =
      berryConnCoeff ψ j x +
        (Complex.I * star (u x) * fderiv ℝ u x (Pi.single j 1)).re := by
  have : Fintype ι := Fintype.ofFinite ι
  have hsmul := hu.hasFDerivAt.fun_smul hψ.hasFDerivAt
  have hfd : fderiv ℝ (fun y ↦ u y • ψ y) x (Pi.single j 1) =
      fderiv ℝ u x (Pi.single j 1) • ψ x + u x • fderiv ℝ ψ x (Pi.single j 1) := by
    rw [hsmul.fderiv]
    simp [add_comm]
  rw [berryConnCoeff_def, berryConnCoeff_def, hfd, star_smul_vec, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, hnorm, mul_one, mul_add, Complex.add_re]
  have h1 : Complex.I * (star (u x) * fderiv ℝ u x (Pi.single j 1)) =
      Complex.I * star (u x) * fderiv ℝ u x (Pi.single j 1) := by ring
  have h2 :
      Complex.I * (star (u x) * (u x * dotProduct (star (ψ x)) (fderiv ℝ ψ x (Pi.single j 1)))) =
        Complex.I * dotProduct (star (ψ x)) (fderiv ℝ ψ x (Pi.single j 1)) := by
    rw [← mul_assoc (star (u x)), hu_unit, one_mul]
  rw [h1, h2, add_comm]

/-- Gauge transformation of the Berry connection (`eq:connection_gauge`): under `|ψ̃⟩ = e^{iχ} |ψ⟩`,
`A'_j = A_j - ∂_j χ`. -/
theorem berryConnCoeff_gauge_transform {ι : Type*} [Finite ι] [DecidableEq ι] {m : ℕ}
    {ψ : (ι → ℝ) → Fin m → ℂ} {χ : (ι → ℝ) → ℝ} (j : ι) (x : ι → ℝ)
    (hψ : DifferentiableAt ℝ ψ x) (hχ : DifferentiableAt ℝ χ x)
    (hnorm : dotProduct (star (ψ x)) (ψ x) = 1) :
    berryConnCoeff (fun y ↦ Complex.exp (Complex.I * (χ y : ℂ)) • ψ y) j x =
      berryConnCoeff ψ j x - fderiv ℝ χ x (Pi.single j 1) := by
  have : Fintype ι := Fintype.ofFinite ι
  let u : (ι → ℝ) → ℂ := fun y ↦ Complex.exp (Complex.I * (χ y : ℂ))
  have hu_f : HasFDerivAt u
      ((Complex.I * u x) • (Complex.ofRealCLM.comp (fderiv ℝ χ x))) x := by
    have harg : HasFDerivAt (fun y ↦ Complex.I * (χ y : ℂ))
        (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ χ x))) x :=
      ((Complex.ofRealCLM.hasFDerivAt.comp x hχ.hasFDerivAt).const_smul Complex.I)
    simpa [u, smul_smul, mul_comm (u x)] using harg.cexp
  have hu_unit : star (u x) * u x = 1 := star_exp_I_mul_self (χ x)
  rw [berryConnCoeff_unit_smul j x hψ hu_f.differentiableAt hu_unit hnorm, hu_f.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  calc
    berryConnCoeff ψ j x +
        (Complex.I * star (u x) *
          (Complex.I * u x * (fderiv ℝ χ x (Pi.single j 1) : ℂ))).re
      = berryConnCoeff ψ j x +
          ((Complex.I * Complex.I) * (star (u x) * u x) *
            (fderiv ℝ χ x (Pi.single j 1) : ℂ)).re := by ring_nf
    _ = berryConnCoeff ψ j x - fderiv ℝ χ x (Pi.single j 1) := by
          rw [Complex.I_mul_I, hu_unit, mul_one, neg_one_mul, Complex.neg_re, Complex.ofReal_re,
            sub_eq_add_neg]

/-- Transition-function form of the Berry connection difference (`eq:transition_function`):
`A'_j - A_j = Re(i e^{-iχ} ∂_j(e^{iχ}))` and `A_j - A'_j = Re(-i e^{-iχ} ∂_j(e^{iχ}))`. -/
theorem berryConnCoeff_transition_eq {ι : Type*} [Finite ι] [DecidableEq ι] {m : ℕ}
    {ψ : (ι → ℝ) → Fin m → ℂ} {χ : (ι → ℝ) → ℝ} (j : ι) (x : ι → ℝ)
    (hψ : DifferentiableAt ℝ ψ x) (hχ : DifferentiableAt ℝ χ x)
    (hnorm : dotProduct (star (ψ x)) (ψ x) = 1) :
    let u : (ι → ℝ) → ℂ := fun y ↦ Complex.exp (Complex.I * (χ y : ℂ))
    berryConnCoeff (fun y ↦ u y • ψ y) j x - berryConnCoeff ψ j x =
        (Complex.I * star (u x) * fderiv ℝ u x (Pi.single j 1)).re ∧
      berryConnCoeff ψ j x - berryConnCoeff (fun y ↦ u y • ψ y) j x =
        (-Complex.I * star (u x) * fderiv ℝ u x (Pi.single j 1)).re := by
  have : Fintype ι := Fintype.ofFinite ι
  intro u
  have hu_f : HasFDerivAt u
      ((Complex.I * u x) • (Complex.ofRealCLM.comp (fderiv ℝ χ x))) x := by
    have harg : HasFDerivAt (fun y ↦ Complex.I * (χ y : ℂ))
        (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ χ x))) x :=
      ((Complex.ofRealCLM.hasFDerivAt.comp x hχ.hasFDerivAt).const_smul Complex.I)
    simpa [u, smul_smul, mul_comm (u x)] using harg.cexp
  have h := berryConnCoeff_unit_smul j x hψ hu_f.differentiableAt (star_exp_I_mul_self (χ x)) hnorm
  refine ⟨by linarith, ?_⟩
  rw [show -Complex.I * star (u x) * fderiv ℝ u x (Pi.single j 1) =
    -(Complex.I * star (u x) * fderiv ℝ u x (Pi.single j 1)) by ring, Complex.neg_re]
  linarith

/-- If `ψ` is `C²` at `x`, then each Berry connection component `berryConnCoeff ψ j` is `C¹` at `x`.
-/
theorem contDiffAt_berryConnCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {ψ : (ι → ℝ) → Fin m → ℂ} (j : ι) (x : ι → ℝ) (hψ : ContDiffAt ℝ 2 ψ x) :
    ContDiffAt ℝ 1 (berryConnCoeff ψ j) x := by
  have hψ1 : ContDiffAt ℝ 1 ψ x := hψ.of_le one_le_two
  have hdf : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ ψ y (Pi.single j 1)) x := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ (Fin m → ℂ) (Pi.single j 1)).contDiff.contDiffAt.comp x
        hψ.fderiv_right_succ
  have hdp : ContDiffAt ℝ 1 (fun y ↦ dotProduct (star (ψ y)) (fderiv ℝ ψ y (Pi.single j 1))) x :=
    ContDiffAt.sum fun i _ ↦
      ((Complex.conjCLE.contDiff.contDiffAt.comp x (contDiffAt_pi.1 hψ1 i)).mul
        (contDiffAt_pi.1 hdf i))
  have hfun : berryConnCoeff ψ j =
      fun y ↦ Complex.reCLM (Complex.I * dotProduct (star (ψ y)) (fderiv ℝ ψ y (Pi.single j 1))) :=
    funext fun y ↦ berryConnCoeff_def ψ j y
  rw [hfun]
  exact Complex.reCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul hdp)

/-- If `ψ` is `C²` everywhere, then `berryConnCoeff ψ j` is `C¹` everywhere. -/
theorem contDiff_berryConnCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {ψ : (ι → ℝ) → Fin m → ℂ} (j : ι) (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (berryConnCoeff ψ j) :=
  contDiff_iff_contDiffAt.2 fun x ↦ contDiffAt_berryConnCoeff j x hψ.contDiffAt

/-- Symmetry-cancelled formula for the Berry curvature
`F_{jk} = Re(i(⟨∂_j ψ, ∂_k ψ⟩ - ⟨∂_k ψ, ∂_j ψ⟩))`. -/
theorem berryCurvCoeff_eq_re_inner {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {ψ : (ι → ℝ) → Fin m → ℂ} (j k : ι) (x : ι → ℝ) (hψ : ContDiffAt ℝ 2 ψ x) :
    berryCurvCoeff ψ j k x =
      (Complex.I *
        (dotProduct (star (fderiv ℝ ψ x (Pi.single j 1))) (fderiv ℝ ψ x (Pi.single k 1)) -
          dotProduct (star (fderiv ℝ ψ x (Pi.single k 1))) (fderiv ℝ ψ x (Pi.single j 1)))).re := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ ψ) x := hψ.fderiv_right_succ.differentiableAt one_ne_zero
  have hsym := hψ.isSymmSndFDerivAt (by norm_num) (Pi.single j 1) (Pi.single k 1)
  have hdiff_d (d : ι) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single d 1)) x := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ (Fin m → ℂ) (Pi.single d 1)).differentiableAt.comp x hdf
  have hderiv_d (d w : ι) :
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y (Pi.single d 1)) x (Pi.single w 1) =
        fderiv ℝ (fderiv ℝ ψ) x (Pi.single w 1) (Pi.single d 1) := by
    have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ ψ y (Pi.single d 1))
        ((ContinuousLinearMap.apply ℝ (Fin m → ℂ) (Pi.single d 1)).comp
          (fderiv ℝ (fderiv ℝ ψ) x)) x := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ (Fin m → ℂ) (Pi.single d 1)).hasFDerivAt.comp x
          hdf.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  have hψ1 : DifferentiableAt ℝ ψ x := hψ.differentiableAt two_ne_zero
  have hderiv_A (a b : ι) :
      fderiv ℝ (berryConnCoeff ψ b) x (Pi.single a 1) =
        (Complex.I *
          (dotProduct (star (fderiv ℝ ψ x (Pi.single a 1))) (fderiv ℝ ψ x (Pi.single b 1)) +
            dotProduct (star (ψ x))
              (fderiv ℝ (fderiv ℝ ψ) x (Pi.single a 1) (Pi.single b 1)))).re := by
    have hdp := hasFDerivAt_dotProduct_star hψ1 (hdiff_d b)
    have hre := Complex.reCLM.hasFDerivAt.comp x (hdp.const_mul Complex.I)
    have hdp_fd : fderiv ℝ (fun y ↦ dotProduct (star (ψ y)) (fderiv ℝ ψ y (Pi.single b 1))) x =
        _ := hdp.fderiv
    have hfun : berryConnCoeff ψ b =
        (Complex.reCLM ∘
          fun y ↦ Complex.I * dotProduct (star (ψ y)) (fderiv ℝ ψ y (Pi.single b 1))) :=
      funext fun y ↦ berryConnCoeff_def ψ b y
    rw [hfun, hre.fderiv, ← hdp_fd]
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, smul_apply, smul_eq_mul,
      fderiv_dotProduct_star_apply hψ1 (hdiff_d b) (Pi.single a 1), hderiv_d b a]
  rw [berryCurvCoeff_def, hderiv_A j k, hderiv_A k j, hsym, ← Complex.sub_re]
  congr 1
  ring

/-- Berry curvature invariance under arbitrary `C²` `U(1)`-valued phase scaling `u(y) • ψ(y)`
with `star u * u = 1` near `x`. -/
theorem berryCurvCoeff_unit_smul_invariant {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {ψ : (ι → ℝ) → Fin m → ℂ} {u : (ι → ℝ) → ℂ} (j k : ι) (x : ι → ℝ)
    (hψ : ContDiffAt ℝ 2 ψ x) (hu : ContDiffAt ℝ 2 u x)
    (hu_unit : ∀ᶠ y in 𝓝 x, star (u y) * u y = 1)
    (hnorm : ∀ᶠ y in 𝓝 x, dotProduct (star (ψ y)) (ψ y) = 1) :
    berryCurvCoeff (fun y ↦ u y • ψ y) j k x = berryCurvCoeff ψ j k x := by
  let g : ι → (ι → ℝ) → ℂ := fun d y ↦ Complex.I * star (u y) * fderiv ℝ u y (Pi.single d 1)
  have h2ne : (2 : ℕ∞ω) ≠ ∞ := by norm_num
  have hconn (d : ι) : (berryConnCoeff (fun y ↦ u y • ψ y) d) =ᶠ[𝓝 x]
      fun y ↦ berryConnCoeff ψ d y + (g d y).re := by
    filter_upwards [hψ.eventually h2ne, hu.eventually h2ne, hu_unit, hnorm] with
      y hyψ hyu hy_unit hy_norm
    exact berryConnCoeff_unit_smul d y (hyψ.differentiableAt two_ne_zero)
      (hyu.differentiableAt two_ne_zero) hy_unit hy_norm
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt two_ne_zero
  have hudf : DifferentiableAt ℝ (fderiv ℝ u) x := hu.fderiv_right_succ.differentiableAt one_ne_zero
  have hud (d : ι) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (Pi.single d 1)) x := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℂ (Pi.single d 1)).differentiableAt.comp x hudf
  have hg_fderiv (a b : ι) :
      fderiv ℝ (fun y ↦ (g b y).re) x (Pi.single a 1) =
        (Complex.I * (star (fderiv ℝ u x (Pi.single a 1)) * fderiv ℝ u x (Pi.single b 1) +
          star (u x) * fderiv ℝ (fderiv ℝ u) x (Pi.single a 1) (Pi.single b 1))).re := by
    have hsu : HasFDerivAt (fun y ↦ star (u y))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u x)) x :=
      Complex.conjCLE.hasFDerivAt.comp x hu1.hasFDerivAt
    have hdu : HasFDerivAt (fun y ↦ fderiv ℝ u y (Pi.single b 1))
        ((ContinuousLinearMap.apply ℝ ℂ (Pi.single b 1)).comp (fderiv ℝ (fderiv ℝ u) x)) x := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℂ (Pi.single b 1)).hasFDerivAt.comp x hudf.hasFDerivAt
    have hImul := ((hsu.fun_mul hdu).const_mul Complex.I).congr_of_eventuallyEq
      (show (fun y ↦ g b y) =ᶠ[𝓝 x] _ from Eventually.of_forall fun y ↦ mul_assoc _ _ _)
    have hre := Complex.reCLM.hasFDerivAt.comp x hImul
    have hre_fd : fderiv ℝ (fun y ↦ (g b y).re) x = _ := hre.fderiv
    rw [hre_fd]
    simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, smul_apply, add_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.apply_apply,
      smul_eq_mul, Complex.star_def]
    congr 1; ring
  have hBk : DifferentiableAt ℝ (berryConnCoeff ψ k) x :=
    (contDiffAt_berryConnCoeff k x hψ).differentiableAt one_ne_zero
  have hBj : DifferentiableAt ℝ (berryConnCoeff ψ j) x :=
    (contDiffAt_berryConnCoeff j x hψ).differentiableAt one_ne_zero
  have hgre (d : ι) : DifferentiableAt ℝ (fun y ↦ (g d y).re) x := by
    have hsu : DifferentiableAt ℝ (fun y ↦ star (u y)) x :=
      Complex.conjCLE.differentiableAt.comp x hu1
    exact Complex.reCLM.differentiableAt.comp x
      (((differentiableAt_const Complex.I).fun_mul hsu).fun_mul (hud d))
  rw [berryCurvCoeff_def, (hconn k).fderiv_eq, (hconn j).fderiv_eq,
    fderiv_fun_add hBk (hgre k), fderiv_fun_add hBj (hgre j),
    add_apply, add_apply, hg_fderiv j k, hg_fderiv k j]
  have hsym := hu.isSymmSndFDerivAt (by norm_num) (Pi.single j 1) (Pi.single k 1)
  have hu_deriv_unit (d : ι) :
      star (fderiv ℝ u x (Pi.single d 1)) * u x = -(star (u x) * fderiv ℝ u x (Pi.single d 1)) := by
    have hev : (fun y ↦ star (u y) * u y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := hu_unit
    have hconst : fderiv ℝ (fun y ↦ star (u y) * u y) x (Pi.single d 1) = 0 := by
      rw [hev.fderiv_eq]; simp
    have hsu : HasFDerivAt (fun y ↦ star (u y))
        (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u x)) x :=
      Complex.conjCLE.hasFDerivAt.comp x hu1.hasFDerivAt
    have hm' : fderiv ℝ (fun y ↦ star (u y) * u y) x (Pi.single d 1) =
        star (fderiv ℝ u x (Pi.single d 1)) * u x + star (u x) * fderiv ℝ u x (Pi.single d 1) := by
      rw [(hsu.fun_mul hu1.hasFDerivAt).fderiv]
      simp [smul_eq_mul]; ring
    rw [hm'] at hconst
    exact eq_neg_of_add_eq_zero_left hconst
  have hux : star (u x) * u x = 1 := hu_unit.self_of_nhds
  have hcancel :
      star (fderiv ℝ u x (Pi.single j 1)) * fderiv ℝ u x (Pi.single k 1) -
        star (fderiv ℝ u x (Pi.single k 1)) * fderiv ℝ u x (Pi.single j 1) = 0 := by
    have hmul : (star (fderiv ℝ u x (Pi.single j 1)) * fderiv ℝ u x (Pi.single k 1) -
        star (fderiv ℝ u x (Pi.single k 1)) * fderiv ℝ u x (Pi.single j 1)) *
        (u x * star (u x)) = 0 := by
      calc
        (star (fderiv ℝ u x (Pi.single j 1)) * fderiv ℝ u x (Pi.single k 1) -
            star (fderiv ℝ u x (Pi.single k 1)) * fderiv ℝ u x (Pi.single j 1)) *
            (u x * star (u x))
          = (star (fderiv ℝ u x (Pi.single j 1)) * u x) *
              (star (u x) * fderiv ℝ u x (Pi.single k 1)) -
            (star (fderiv ℝ u x (Pi.single k 1)) * u x) *
              (star (u x) * fderiv ℝ u x (Pi.single j 1)) := by ring
        _ = 0 := by rw [hu_deriv_unit j, hu_deriv_unit k]; ring
    rw [mul_comm (u x) (star (u x)), hux, mul_one] at hmul
    exact hmul
  have hdiff_zero :
      (Complex.I * (star (fderiv ℝ u x (Pi.single j 1)) * fderiv ℝ u x (Pi.single k 1) +
        star (u x) * fderiv ℝ (fderiv ℝ u) x (Pi.single j 1) (Pi.single k 1))).re -
      (Complex.I * (star (fderiv ℝ u x (Pi.single k 1)) * fderiv ℝ u x (Pi.single j 1) +
        star (u x) * fderiv ℝ (fderiv ℝ u) x (Pi.single k 1) (Pi.single j 1))).re = 0 := by
    rw [← Complex.sub_re, hsym]
    have hrew : Complex.I * (star (fderiv ℝ u x (Pi.single j 1)) * fderiv ℝ u x (Pi.single k 1) +
          star (u x) * fderiv ℝ (fderiv ℝ u) x (Pi.single k 1) (Pi.single j 1)) -
        Complex.I * (star (fderiv ℝ u x (Pi.single k 1)) * fderiv ℝ u x (Pi.single j 1) +
          star (u x) * fderiv ℝ (fderiv ℝ u) x (Pi.single k 1) (Pi.single j 1)) =
        Complex.I * (star (fderiv ℝ u x (Pi.single j 1)) * fderiv ℝ u x (Pi.single k 1) -
          star (fderiv ℝ u x (Pi.single k 1)) * fderiv ℝ u x (Pi.single j 1)) := by ring
    rw [hrew, hcancel, mul_zero, Complex.zero_re]
  rw [berryCurvCoeff_def]
  linarith

/-- Gauge invariance of the Berry curvature under `|ψ⟩ ↦ e^{i χ} |ψ⟩`. -/
theorem berryCurvCoeff_gauge_invariant {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {ψ : (ι → ℝ) → Fin m → ℂ} {χ : (ι → ℝ) → ℝ} (j k : ι) (x : ι → ℝ)
    (hψ : ContDiffAt ℝ 2 ψ x) (hχ : ContDiffAt ℝ 2 χ x)
    (hnorm : ∀ᶠ y in 𝓝 x, dotProduct (star (ψ y)) (ψ y) = 1) :
    berryCurvCoeff (fun y ↦ Complex.exp (Complex.I * (χ y : ℂ)) • ψ y) j k x =
      berryCurvCoeff ψ j k x :=
  berryCurvCoeff_unit_smul_invariant j k x hψ
    ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x hχ)).cexp)
    (Eventually.of_forall fun y ↦ star_exp_I_mul_self (χ y)) hnorm

private theorem orthonormal_completeness {m : ℕ} {e : Fin m → Fin m → ℂ}
    (he : ∀ p q, dotProduct (star (e p)) (e q) = if p = q then 1 else 0)
    (u v : Fin m → ℂ) :
    ∑ p : Fin m, dotProduct (star u) (e p) * dotProduct (star (e p)) v =
      dotProduct (star u) v := by
  let U : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r p ↦ e p r
  have hU1 : Uᴴ * U = 1 := by
    ext p q
    simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply] using
      he p q
  have hU2 : U * Uᴴ = 1 := _root_.mul_eq_one_comm.mp hU1
  have hcoord (r s : Fin m) : ∑ p : Fin m, e p r * star (e p s) = if r = s then 1 else 0 := by
    simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun₂ hU2 r s
  calc
    ∑ p : Fin m, dotProduct (star u) (e p) * dotProduct (star (e p)) v
      = ∑ p : Fin m, ∑ r : Fin m, ∑ s : Fin m, star (u r) * (e p r * star (e p s)) * v s := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [dotProduct, Pi.star_apply]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ r : Fin m, ∑ s : Fin m, star (u r) * (∑ p : Fin m, e p r * star (e p s)) * v s := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = dotProduct (star u) v := by
          simp only [hcoord, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true, dotProduct, Pi.star_apply]

private def matrixEntryCLM {m : ℕ} (i j : Fin m) : Matrix (Fin m) (Fin m) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      dsimp
      rw [one_mul, Matrix.linfty_opNorm_def]
      exact_mod_cast (Finset.single_le_sum (f := fun k : Fin m ↦ ‖M i k‖₊)
        (fun _ _ ↦ bot_le) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun r ↦ ∑ k : Fin m, ‖M r k‖₊) (Finset.mem_univ i))

private theorem matrixEntryCLM_apply {m : ℕ} (i j : Fin m) (M : Matrix (Fin m) (Fin m) ℂ) :
    matrixEntryCLM i j M = M i j := rfl

private theorem fderiv_matrix_mulVec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {H : E → Matrix (Fin m) (Fin m) ℂ} {ψ : E → Fin m → ℂ} {x : E}
    (hH : DifferentiableAt ℝ H x) (hψ : DifferentiableAt ℝ ψ x) (w : E) :
    fderiv ℝ (fun y ↦ H y *ᵥ ψ y) x w = fderiv ℝ H x w *ᵥ ψ x + H x *ᵥ fderiv ℝ ψ x w := by
  have hcomp (i : Fin m) : HasFDerivAt (fun y ↦ (H y *ᵥ ψ y) i)
      (∑ j : Fin m,
        ((ψ x j) • (matrixEntryCLM i j).comp (fderiv ℝ H x) +
          (H x i j) • ((ContinuousLinearMap.proj (R := ℝ) j).comp (fderiv ℝ ψ x)))) x := by
    have hterm (j : Fin m) : HasFDerivAt (fun y ↦ H y i j * ψ y j)
        ((ψ x j) • (matrixEntryCLM i j).comp (fderiv ℝ H x) +
          (H x i j) • ((ContinuousLinearMap.proj (R := ℝ) j).comp (fderiv ℝ ψ x))) x := by
      have hH_ij : HasFDerivAt (fun y ↦ H y i j) ((matrixEntryCLM i j).comp (fderiv ℝ H x)) x :=
        (matrixEntryCLM i j).hasFDerivAt.comp x hH.hasFDerivAt
      have hψ_j : HasFDerivAt (fun y ↦ ψ y j)
          ((ContinuousLinearMap.proj (R := ℝ) j).comp (fderiv ℝ ψ x)) x := by
        change HasFDerivAt (ContinuousLinearMap.proj (R := ℝ) j ∘ ψ) _ x
        exact (ContinuousLinearMap.proj (R := ℝ) j).hasFDerivAt.comp x hψ.hasFDerivAt
      exact (hH_ij.fun_mul hψ_j).congr_fderiv
        (by ext u; simp [add_comm, smul_eq_mul, matrixEntryCLM_apply])
    simpa [Matrix.mulVec, dotProduct] using HasFDerivAt.fun_sum fun j _ ↦ hterm j
  rw [(hasFDerivAt_pi.2 hcomp).fderiv]
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, matrixEntryCLM_apply, mul_comm]

private theorem isHermitian_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {H : E → Matrix (Fin m) (Fin m) ℂ} {x : E}
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian) (hH : DifferentiableAt ℝ H x) (w : E) :
    (fderiv ℝ H x w).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  have hev : (fun y ↦ star (H y j i)) =ᶠ[𝓝 x] fun y ↦ H y i j := by
    filter_upwards [hHerm] with y hy
    simpa [Matrix.conjTranspose_apply] using congrFun₂ hy.eq i j
  have hL : HasFDerivAt (fun y ↦ star (H y j i))
      (Complex.conjCLE.toContinuousLinearMap.comp
        ((matrixEntryCLM j i).comp (fderiv ℝ H x))) x :=
    Complex.conjCLE.hasFDerivAt.comp x ((matrixEntryCLM j i).hasFDerivAt.comp x hH.hasFDerivAt)
  have hR : HasFDerivAt (fun y ↦ H y i j) ((matrixEntryCLM i j).comp (fderiv ℝ H x)) x :=
    (matrixEntryCLM i j).hasFDerivAt.comp x hH.hasFDerivAt
  have heq := DFunLike.congr_fun ((hL.congr_of_eventuallyEq hev.symm).fderiv.symm.trans hR.fderiv) w
  simpa [matrixEntryCLM_apply] using heq

/-- Hellmann–Feynman Berry curvature formula (`eq:practical_Berry` repaired; `eq:formule_Berry`)
for a single `C²` eigenstate `ψ` given an orthonormal eigenbasis `e` of `H(x)` at `x`. -/
theorem hellmann_feynman_berryCurvCoeff_of_eigenbasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (H : (ι → ℝ) → Matrix (Fin m) (Fin m) ℂ)
    (ψ : (ι → ℝ) → Fin m → ℂ) (E : (ι → ℝ) → ℝ)
    (n : Fin m) (e : Fin m → Fin m → ℂ) (eVal : Fin m → ℝ) (j k : ι) (x : ι → ℝ)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian)
    (hH : DifferentiableAt ℝ H x) (hψ : ContDiffAt ℝ 2 ψ x) (hE : DifferentiableAt ℝ E x)
    (hnorm : ∀ᶠ y in 𝓝 x, dotProduct (star (ψ y)) (ψ y) = 1)
    (heig_near : ∀ᶠ y in 𝓝 x, H y *ᵥ ψ y = (E y : ℂ) • ψ y)
    (hen : e n = ψ x) (he_orth : ∀ p q, dotProduct (star (e p)) (e q) = if p = q then 1 else 0)
    (he_eig : ∀ p, H x *ᵥ e p = (eVal p : ℂ) • e p)
    (hgap : ∀ p, p ≠ n → eVal p ≠ E x) :
    berryCurvCoeff ψ j k x =
      (Complex.I * ∑ p ∈ Finset.univ.erase n,
        (dotProduct (star (ψ x)) (fderiv ℝ H x (Pi.single j 1) *ᵥ e p) *
          dotProduct (star (e p)) (fderiv ℝ H x (Pi.single k 1) *ᵥ ψ x) -
         dotProduct (star (ψ x)) (fderiv ℝ H x (Pi.single k 1) *ᵥ e p) *
          dotProduct (star (e p)) (fderiv ℝ H x (Pi.single j 1) *ᵥ ψ x)) /
          ((E x - eVal p : ℝ) : ℂ) ^ 2).re := by
  have hψ1 : DifferentiableAt ℝ ψ x := hψ.differentiableAt two_ne_zero
  have hE_diff : DifferentiableAt ℝ (fun y ↦ (E y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hE
  have heig' : (fun y ↦ H y *ᵥ ψ y) =ᶠ[𝓝 x] fun y ↦ (E y : ℂ) • ψ y := heig_near
  have hRHS_deriv (d : ι) :
      fderiv ℝ (fun y ↦ (E y : ℂ) • ψ y) x (Pi.single d 1) =
        (fderiv ℝ E x (Pi.single d 1) : ℂ) • ψ x + (E x : ℂ) • fderiv ℝ ψ x (Pi.single d 1) := by
    have hsmul := hE_diff.hasFDerivAt.fun_smul hψ1.hasFDerivAt
    have hc := Complex.ofRealCLM.hasFDerivAt.comp x hE.hasFDerivAt
    have hec : fderiv ℝ (fun y ↦ (E y : ℂ)) x (Pi.single d 1) =
        (fderiv ℝ E x (Pi.single d 1) : ℂ) := by
      exact DFunLike.congr_fun hc.fderiv (Pi.single d 1)
    rw [hsmul.fderiv]
    simp [hec, add_comm]
  have hHF (p : Fin m) (hp : p ≠ n) (d : ι) :
      dotProduct (star (e p)) (fderiv ℝ H x (Pi.single d 1) *ᵥ ψ x) =
        ((E x - eVal p : ℝ) : ℂ) * dotProduct (star (e p)) (fderiv ℝ ψ x (Pi.single d 1)) := by
    have heq := congrArg (fun F : (ι → ℝ) →L[ℝ] Fin m → ℂ ↦ F (Pi.single d 1)) heig'.fderiv_eq
    have hvec : fderiv ℝ H x (Pi.single d 1) *ᵥ ψ x + H x *ᵥ fderiv ℝ ψ x (Pi.single d 1) =
        (fderiv ℝ E x (Pi.single d 1) : ℂ) • ψ x + (E x : ℂ) • fderiv ℝ ψ x (Pi.single d 1) := by
      rw [← fderiv_matrix_mulVec_apply hH hψ1 (Pi.single d 1), ← hRHS_deriv d, heq]
    have hdp := congrArg (dotProduct (star (e p))) hvec
    have h0 : dotProduct (star (e p)) (ψ x) = 0 := by
      rw [← hen, he_orth p n]; simp [hp]
    have hH_ep : dotProduct (star (e p)) (H x *ᵥ fderiv ℝ ψ x (Pi.single d 1)) =
        (eVal p : ℂ) * dotProduct (star (e p)) (fderiv ℝ ψ x (Pi.single d 1)) := by
      rw [dotProduct_star_hermitian_mulVec hHerm.self_of_nhds, he_eig p, star_smul_vec,
        smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, h0, mul_zero, zero_add, hH_ep] at hdp
    rw [Complex.ofReal_sub]
    linear_combination hdp
  have hHF_pair (p : Fin m) (hp : p ≠ n) (a b : ι) :
      dotProduct (star (fderiv ℝ ψ x (Pi.single a 1))) (e p) *
          dotProduct (star (e p)) (fderiv ℝ ψ x (Pi.single b 1)) =
        dotProduct (star (ψ x)) (fderiv ℝ H x (Pi.single a 1) *ᵥ e p) *
          dotProduct (star (e p)) (fderiv ℝ H x (Pi.single b 1) *ᵥ ψ x) /
          ((E x - eVal p : ℝ) : ℂ) ^ 2 := by
    have hΔ : ((E x - eVal p : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm (hgap p hp)))
    have ha : ((E x - eVal p : ℝ) : ℂ) *
        dotProduct (star (fderiv ℝ ψ x (Pi.single a 1))) (e p) =
        dotProduct (star (ψ x)) (fderiv ℝ H x (Pi.single a 1) *ᵥ e p) := by
      have hst := congrArg star (hHF p hp a)
      rw [star_mul, Complex.star_def, Complex.conj_ofReal] at hst
      simp only [← Complex.star_def] at hst
      rw [dotProduct_star_conj, dotProduct_star_conj,
        ← dotProduct_star_hermitian_mulVec (isHermitian_fderiv hHerm hH (Pi.single a 1))] at hst
      rw [mul_comm] at hst
      exact hst.symm
    refine eq_div_of_mul_eq (pow_ne_zero 2 hΔ) ?_
    calc
      dotProduct (star (fderiv ℝ ψ x (Pi.single a 1))) (e p) *
          dotProduct (star (e p)) (fderiv ℝ ψ x (Pi.single b 1)) *
          ((E x - eVal p : ℝ) : ℂ) ^ 2
        = (((E x - eVal p : ℝ) : ℂ) *
            dotProduct (star (fderiv ℝ ψ x (Pi.single a 1))) (e p)) *
          (((E x - eVal p : ℝ) : ℂ) *
            dotProduct (star (e p)) (fderiv ℝ ψ x (Pi.single b 1))) := by ring
      _ = dotProduct (star (ψ x)) (fderiv ℝ H x (Pi.single a 1) *ᵥ e p) *
          dotProduct (star (e p)) (fderiv ℝ H x (Pi.single b 1) *ᵥ ψ x) := by
          rw [ha, hHF p hp b]
  have hcomp_eq (a b : ι) :
      dotProduct (star (fderiv ℝ ψ x (Pi.single a 1))) (fderiv ℝ ψ x (Pi.single b 1)) =
        dotProduct (star (fderiv ℝ ψ x (Pi.single a 1))) (ψ x) *
          dotProduct (star (ψ x)) (fderiv ℝ ψ x (Pi.single b 1)) +
        ∑ p ∈ Finset.univ.erase n,
          dotProduct (star (fderiv ℝ ψ x (Pi.single a 1))) (e p) *
            dotProduct (star (e p)) (fderiv ℝ ψ x (Pi.single b 1)) := by
    rw [← orthonormal_completeness he_orth, ← Finset.add_sum_erase _ _ (Finset.mem_univ n), hen]
  have hn_cancel :
      dotProduct (star (fderiv ℝ ψ x (Pi.single j 1))) (ψ x) *
          dotProduct (star (ψ x)) (fderiv ℝ ψ x (Pi.single k 1)) -
        dotProduct (star (fderiv ℝ ψ x (Pi.single k 1))) (ψ x) *
          dotProduct (star (ψ x)) (fderiv ℝ ψ x (Pi.single j 1)) = 0 := by
    rw [dotProduct_star_self_deriv_eq_zero hψ1 hnorm (Pi.single j 1),
      dotProduct_star_self_deriv_eq_zero hψ1 hnorm (Pi.single k 1)]
    ring
  rw [berryCurvCoeff_eq_re_inner j k x hψ, hcomp_eq j k, hcomp_eq k j,
    show ∀ A B C D : ℂ, (A + B) - (C + D) = (A - C) + (B - D) by intros; ring,
    hn_cancel, zero_add, ← Finset.sum_sub_distrib]
  congr 2
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_ne : p ≠ n := (Finset.mem_erase.mp hp).1
  rw [hHF_pair p hp_ne j k, hHF_pair p hp_ne k j, sub_div]

/-- Hellmann–Feynman Berry curvature formula (`eq:practical_Berry` repaired; `eq:formule_Berry`)
for an orthonormal `C²` eigenbasis family `ψ : Fin m → (ι → ℝ) → Fin m → ℂ`. -/
theorem hellmann_feynman_berryCurvCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (H : (ι → ℝ) → Matrix (Fin m) (Fin m) ℂ)
    (ψ : Fin m → (ι → ℝ) → Fin m → ℂ) (E : Fin m → (ι → ℝ) → ℝ)
    (n : Fin m) (j k : ι) (x : ι → ℝ)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian)
    (hH : DifferentiableAt ℝ H x) (hψ : ContDiffAt ℝ 2 (ψ n) x) (hE : DifferentiableAt ℝ (E n) x)
    (hnorm : ∀ᶠ y in 𝓝 x, dotProduct (star (ψ n y)) (ψ n y) = 1)
    (heig_near : ∀ᶠ y in 𝓝 x, H y *ᵥ ψ n y = (E n y : ℂ) • ψ n y)
    (he_orth : ∀ p q, dotProduct (star (ψ p x)) (ψ q x) = if p = q then 1 else 0)
    (he_eig : ∀ p, H x *ᵥ ψ p x = (E p x : ℂ) • ψ p x)
    (hgap : ∀ p, p ≠ n → E p x ≠ E n x) :
    berryCurvCoeff (ψ n) j k x =
      (Complex.I * ∑ p ∈ Finset.univ.erase n,
        (dotProduct (star (ψ n x)) (fderiv ℝ H x (Pi.single j 1) *ᵥ ψ p x) *
          dotProduct (star (ψ p x)) (fderiv ℝ H x (Pi.single k 1) *ᵥ ψ n x) -
         dotProduct (star (ψ n x)) (fderiv ℝ H x (Pi.single k 1) *ᵥ ψ p x) *
          dotProduct (star (ψ p x)) (fderiv ℝ H x (Pi.single j 1) *ᵥ ψ n x)) /
          ((E n x - E p x : ℝ) : ℂ) ^ 2).re :=
  hellmann_feynman_berryCurvCoeff_of_eigenbasis H (ψ n) (E n) n (fun p ↦ ψ p x) (fun p ↦ E p x)
    j k x hHerm hH hψ hE hnorm heig_near rfl he_orth he_eig hgap

/-- Conservation / zero-sum constraint for the Berry curvature over all bands
(`eq:chern_constraint`): `∑ n, F^{(n)}_{jk}(x) = 0`. -/
theorem sum_berryCurvCoeff_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (H : (ι → ℝ) → Matrix (Fin m) (Fin m) ℂ)
    (ψ : Fin m → (ι → ℝ) → Fin m → ℂ) (E : Fin m → (ι → ℝ) → ℝ) (j k : ι) (x : ι → ℝ)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian)
    (hH : DifferentiableAt ℝ H x) (hψ : ∀ n, ContDiffAt ℝ 2 (ψ n) x)
    (hE : ∀ n, DifferentiableAt ℝ (E n) x)
    (hnorm : ∀ n, ∀ᶠ y in 𝓝 x, dotProduct (star (ψ n y)) (ψ n y) = 1)
    (heig_near : ∀ n, ∀ᶠ y in 𝓝 x, H y *ᵥ ψ n y = (E n y : ℂ) • ψ n y)
    (he_orth : ∀ p q, dotProduct (star (ψ p x)) (ψ q x) = if p = q then 1 else 0)
    (he_eig : ∀ p, H x *ᵥ ψ p x = (E p x : ℂ) • ψ p x)
    (hgap : ∀ p n, p ≠ n → E p x ≠ E n x) :
    ∑ n : Fin m, berryCurvCoeff (ψ n) j k x = 0 := by
  let term : Fin m → Fin m → ℂ := fun n p ↦
    (dotProduct (star (ψ n x)) (fderiv ℝ H x (Pi.single j 1) *ᵥ ψ p x) *
      dotProduct (star (ψ p x)) (fderiv ℝ H x (Pi.single k 1) *ᵥ ψ n x) -
     dotProduct (star (ψ n x)) (fderiv ℝ H x (Pi.single k 1) *ᵥ ψ p x) *
      dotProduct (star (ψ p x)) (fderiv ℝ H x (Pi.single j 1) *ᵥ ψ n x)) /
      ((E n x - E p x : ℝ) : ℂ) ^ 2
  have hterm_diag (n : Fin m) : term n n = 0 := by simp [term]
  have hterm_anti (n p : Fin m) : term p n = -term n p := by
    dsimp [term]
    rw [show ((E p x - E n x : ℝ) : ℂ) ^ 2 = ((E n x - E p x : ℝ) : ℂ) ^ 2 by push_cast; ring,
      ← neg_div]
    congr 1
    ring
  have hsum_zero : ∑ n : Fin m, ∑ p : Fin m, term n p = 0 := by
    have h2 : ∑ n : Fin m, ∑ p : Fin m, term n p = -(∑ n : Fin m, ∑ p : Fin m, term n p) := by
      calc ∑ n : Fin m, ∑ p : Fin m, term n p
          = ∑ p : Fin m, ∑ n : Fin m, term n p := Finset.sum_comm
        _ = ∑ p : Fin m, ∑ n : Fin m, (-term p n) :=
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun n _ ↦ hterm_anti p n
        _ = -(∑ p : Fin m, ∑ n : Fin m, term p n) := by simp [Finset.sum_neg_distrib]
    have : (2 : ℂ) * ∑ n : Fin m, ∑ p : Fin m, term n p = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hband (n : Fin m) :
      berryCurvCoeff (ψ n) j k x = (Complex.I * ∑ p : Fin m, term n p).re := by
    rw [hellmann_feynman_berryCurvCoeff H ψ E n j k x hHerm hH (hψ n) (hE n) (hnorm n)
      (heig_near n) he_orth he_eig (fun p hp ↦ hgap p n hp)]
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (term n) (Finset.mem_univ n),
      hterm_diag, zero_add]
  calc
    ∑ n : Fin m, berryCurvCoeff (ψ n) j k x
      = ∑ n : Fin m, (Complex.I * ∑ p : Fin m, term n p).re :=
          Finset.sum_congr rfl fun n _ ↦ hband n
    _ = (∑ n : Fin m, Complex.I * ∑ p : Fin m, term n p).re :=
          (map_sum Complex.reCLM
            (fun n : Fin m ↦ Complex.I * ∑ p : Fin m, term n p) Finset.univ).symm
    _ = (Complex.I * ∑ n : Fin m, ∑ p : Fin m, term n p).re := by rw [← Finset.mul_sum]
    _ = 0 := by rw [hsum_zero, mul_zero, Complex.zero_re]

end Papers.arxiv_2110_13024

end
