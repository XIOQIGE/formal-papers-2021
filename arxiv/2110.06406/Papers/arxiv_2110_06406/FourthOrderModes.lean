module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semion Gutman, Junhong Ha, Sudeok Shon,
   "Variational setting for cracked beams and shallow arches", arXiv:2110.06406 (v1),
   https://arxiv.org/abs/2110.06406, DOI: https://doi.org/10.1007/s00419-022-02174-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2110_06406.PartitionSpaces

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Fourth-Order Modes, Transition Matrices, and Modified Shifrin Method

Fourth-order ODE mode calculus, subinterval crack transition matrices, Modified Shifrin
convolution integrals and linear system matrix `U(λ)`, natural beam frequency rescaling, and
rotational spring flexibility formulas from Section 5 of S. Gutman, J. Ha,
and S. Shon, *Variational setting for cracked beams and shallow arches* (`arXiv:2110.06406v1`).

## Main declarations

* `Papers.arxiv_2110_06406.subintervalMode`, `Papers.arxiv_2110_06406.shifrinComplementary`,
  `Papers.arxiv_2110_06406.jetAtLeftEquiv`, `Papers.arxiv_2110_06406.jetAtZeroEquiv`,
  `Papers.arxiv_2110_06406.eq_zero_on_Icc_of_iteratedDerivWithin_four_eq`,
  `Papers.arxiv_2110_06406.existsUnique_subintervalMode_of_ode`,
  `Papers.arxiv_2110_06406.existsUnique_shifrinComplementary_of_ode`: 4th-order mode bases,
  exponential Grönwall IVP uniqueness on `[a, b]`, and general solution theorems.
* `Papers.arxiv_2110_06406.transitionMatrix`, `Papers.arxiv_2110_06406.chainTransitionMatrix`,
  `Papers.arxiv_2110_06406.totalTransitionMatrix`, `Papers.arxiv_2110_06406.hingedLeftEmbed`,
  `Papers.arxiv_2110_06406.rightBoundaryMatrix`,
  `Papers.arxiv_2110_06406.hingedTransitionMatrix`:
  crack junction transition matrices and the hinged `2 × 2` determinant criterion.
* `Papers.arxiv_2110_06406.tentFun`, `Papers.arxiv_2110_06406.shifrinM`,
  `Papers.arxiv_2110_06406.shifrinParticular`, `Papers.arxiv_2110_06406.shifrinSmoothSol`,
  `Papers.arxiv_2110_06406.shifrinBasis`, `Papers.arxiv_2110_06406.shifrinMatrix`:
  piecewise-linear
  tent functions matching `VSpace.tent`, `C⁴` convolution integrals `Mᵢ(x; λ)`, nonhomogeneous
  general solution uniqueness, and the `(m + 4) × (m + 4)` Shifrin matrix `U(λ)`.
* `Papers.arxiv_2110_06406.beamTimeScale`, `Papers.arxiv_2110_06406.radiusOfGyration`,
  `Papers.arxiv_2110_06406.naturalBeamFrequency`, `Papers.arxiv_2110_06406.springFlexibility`,
  `Papers.arxiv_2110_06406.doubleSidedFlexibility`,
  `Papers.arxiv_2110_06406.singleSidedFlexibility`:
  physical-to-nondimensional beam ODE rescaling and rotational spring flexibility formulas.

## Source correspondence

* `g37ar.tex` (`arXiv:2110.06406v1`, Section 5):
  * `\label{eig:eq4}`, `\label{eig:eq40}`: `subintervalMode`, `shifrinComplementary`,
    `existsUnique_subintervalMode_of_ode`, `existsUnique_shifrinComplementary_of_ode`.
  * `\label{eig:eq8}`, `\label{eig:eq10}`: `transitionMatrix`, `chainTransitionMatrix`,
    `totalTransitionMatrix`, `hingedLeftEmbed`, `rightBoundaryMatrix`, `hingedTransitionMatrix`.
  * `\label{eig:eq26}`, `\label{eig:eq42}`–`\label{eig:eq62}`:
    `tentFun`, `shifrinM`, `shifrinParticular`, `shifrinSmoothSol`, `shifrinMatrix`.
  * `\label{phys:eq100}`, `\label{phys:eq110}`:
    `beamTimeScale`, `radiusOfGyration`, `naturalBeamFrequency`, `physical_ode_iff_nondim_ode`,
    `physical_ode_iff_nondim_ode_of_naturalBeamFrequency`.
  * `\label{phys:eq22}`, `\label{phys:eq26}`: `springFlexibility`,
    `doubleSidedFlexibility`, `singleSidedFlexibility`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Matrix Real Topology

namespace Papers.arxiv_2110_06406

open TauCeti

/-! ### Section 1: Fourth-Order Mode Bases and `C⁴` ODE Uniqueness -/

section ModeBasis

/-- Subinterval fourth-order mode basis `wᵢ^λ(x)` on `[xᵢ₋₁, xᵢ]`:
`A sin(λ(x - xLeft)) + B cos(λ(x - xLeft)) + C sinh(λ(x - xLeft)) + D cosh(λ(x - xLeft))`. -/
@[expose] def subintervalMode (xLeft lam : ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) : ℝ :=
  coeff 0 * Real.sin (lam * (x - xLeft)) + coeff 1 * Real.cos (lam * (x - xLeft)) +
    coeff 2 * Real.sinh (lam * (x - xLeft)) + coeff 3 * Real.cosh (lam * (x - xLeft))

theorem subintervalMode_def (xLeft lam : ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    subintervalMode xLeft lam coeff x =
      coeff 0 * Real.sin (lam * (x - xLeft)) + coeff 1 * Real.cos (lam * (x - xLeft)) +
        coeff 2 * Real.sinh (lam * (x - xLeft)) + coeff 3 * Real.cosh (lam * (x - xLeft)) := rfl
@[simp] theorem subintervalMode_zero (xLeft lam x : ℝ) : subintervalMode xLeft lam 0 x = 0 := by
  simp [subintervalMode]
@[simp] theorem subintervalMode_add (xLeft lam : ℝ) (c d : Fin 4 → ℝ) (x : ℝ) :
    subintervalMode xLeft lam (c + d) x =
      subintervalMode xLeft lam c x + subintervalMode xLeft lam d x := by
  simp only [subintervalMode, Pi.add_apply]; ring
@[simp] theorem subintervalMode_sub (xLeft lam : ℝ) (c d : Fin 4 → ℝ) (x : ℝ) :
    subintervalMode xLeft lam (c - d) x =
      subintervalMode xLeft lam c x - subintervalMode xLeft lam d x := by
  simp only [subintervalMode, Pi.sub_apply]; ring
@[simp] theorem subintervalMode_smul (xLeft lam a : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    subintervalMode xLeft lam (a • c) x = a * subintervalMode xLeft lam c x := by
  simp only [subintervalMode, Pi.smul_apply, smul_eq_mul]; ring

/-- Complementary Shifrin fourth-order mode basis `(φ_s)_c(x; λ)`:
`A cos(λx) + B sin(λx) + C cosh(λx) + D sinh(λx)`. -/
@[expose] def shifrinComplementary (lam : ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) : ℝ :=
  coeff 0 * Real.cos (lam * x) + coeff 1 * Real.sin (lam * x) +
    coeff 2 * Real.cosh (lam * x) + coeff 3 * Real.sinh (lam * x)
theorem shifrinComplementary_def (lam : ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    shifrinComplementary lam coeff x =
      coeff 0 * Real.cos (lam * x) + coeff 1 * Real.sin (lam * x) +
        coeff 2 * Real.cosh (lam * x) + coeff 3 * Real.sinh (lam * x) := rfl
@[simp] theorem shifrinComplementary_zero (lam x : ℝ) : shifrinComplementary lam 0 x = 0 := by
  simp [shifrinComplementary]
@[simp] theorem shifrinComplementary_add (lam : ℝ) (c d : Fin 4 → ℝ) (x : ℝ) :
    shifrinComplementary lam (c + d) x =
      shifrinComplementary lam c x + shifrinComplementary lam d x := by
  simp only [shifrinComplementary, Pi.add_apply]; ring
@[simp] theorem shifrinComplementary_sub (lam : ℝ) (c d : Fin 4 → ℝ) (x : ℝ) :
    shifrinComplementary lam (c - d) x =
      shifrinComplementary lam c x - shifrinComplementary lam d x := by
  simp only [shifrinComplementary, Pi.sub_apply]; ring
@[simp] theorem shifrinComplementary_smul (lam a : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    shifrinComplementary lam (a • c) x = a * shifrinComplementary lam c x := by
  simp only [shifrinComplementary, Pi.smul_apply, smul_eq_mul]; ring
private def swapPairs (c : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => c 1 | 1 => c 0 | 2 => c 3 | 3 => c 2
private theorem shifrinComplementary_eq_subintervalMode (lam : ℝ) (c : Fin 4 → ℝ) :
    shifrinComplementary lam c = subintervalMode 0 lam (swapPairs c) := by
  ext x; dsimp only [shifrinComplementary, subintervalMode, swapPairs]; simp only [sub_zero]; ring
private def stepModeCoeff (c : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => -c 1 | 1 => c 0 | 2 => c 3 | 3 => c 2
private theorem stepModeCoeff_iterate_four (c : Fin 4 → ℝ) : stepModeCoeff^[4] c = c := by
  ext i; fin_cases i <;> simp [stepModeCoeff]
private theorem hasDerivAt_subintervalMode (xLeft lam : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    HasDerivAt (subintervalMode xLeft lam c)
      (lam * subintervalMode xLeft lam (stepModeCoeff c) x) x := by
  have hu : HasDerivAt (fun y ↦ lam * (y - xLeft)) lam x := by
    simpa using ((hasDerivAt_id x).sub_const xLeft).const_mul lam
  convert ((((hu.sin.const_mul (c 0)).fun_add (hu.cos.const_mul (c 1))).fun_add
    (hu.sinh.const_mul (c 2))).fun_add (hu.cosh.const_mul (c 3))) using 1
  · ext y; dsimp only [subintervalMode]
  · dsimp only [subintervalMode, stepModeCoeff]; ring
private theorem iteratedDeriv_subintervalMode (n : ℕ) (xLeft lam : ℝ) (c : Fin 4 → ℝ) :
    iteratedDeriv n (subintervalMode xLeft lam c) =
      fun x ↦ lam ^ n * subintervalMode xLeft lam (stepModeCoeff^[n] c) x := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    ext x; rw [iteratedDeriv_succ, ih, deriv_const_mul _
      (hasDerivAt_subintervalMode xLeft lam _ x).differentiableAt,
      (hasDerivAt_subintervalMode xLeft lam _ x).deriv, Function.iterate_succ_apply']; ring

/-- Every subinterval mode function is `C^∞` on `ℝ`. -/
theorem contDiff_subintervalMode (xLeft lam : ℝ) (coeff : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (subintervalMode xLeft lam coeff) := by
  unfold subintervalMode
  have hlin : ContDiff ℝ ∞ (fun x : ℝ ↦ lam * (x - xLeft)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact (((contDiff_const.mul (Real.contDiff_sin.comp hlin)).add
    (contDiff_const.mul (Real.contDiff_cos.comp hlin))).add
    (contDiff_const.mul (Real.contDiff_sinh.comp hlin))).add
    (contDiff_const.mul (Real.contDiff_cosh.comp hlin))

/-- First derivative formula for `subintervalMode`. -/
theorem deriv_subintervalMode (xLeft lam : ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    deriv (subintervalMode xLeft lam coeff) x =
      lam * (coeff 0 * Real.cos (lam * (x - xLeft)) - coeff 1 * Real.sin (lam * (x - xLeft)) +
        coeff 2 * Real.cosh (lam * (x - xLeft)) + coeff 3 * Real.sinh (lam * (x - xLeft))) := by
  rw [(hasDerivAt_subintervalMode xLeft lam coeff x).deriv]
  dsimp only [subintervalMode, stepModeCoeff]; ring
/-- Second derivative formula for `subintervalMode`. -/
theorem iteratedDeriv_two_subintervalMode (xLeft lam : ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    iteratedDeriv 2 (subintervalMode xLeft lam coeff) x =
      lam ^ 2 * (-coeff 0 * Real.sin (lam * (x - xLeft)) -
        coeff 1 * Real.cos (lam * (x - xLeft)) + coeff 2 * Real.sinh (lam * (x - xLeft)) +
        coeff 3 * Real.cosh (lam * (x - xLeft))) := by
  rw [iteratedDeriv_subintervalMode]
  dsimp only [Function.iterate_succ, Function.iterate_zero, comp_apply, id_eq, subintervalMode,
    stepModeCoeff]; ring
/-- Third derivative formula for `subintervalMode`. -/
theorem iteratedDeriv_three_subintervalMode (xLeft lam : ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    iteratedDeriv 3 (subintervalMode xLeft lam coeff) x =
      lam ^ 3 * (-coeff 0 * Real.cos (lam * (x - xLeft)) +
        coeff 1 * Real.sin (lam * (x - xLeft)) + coeff 2 * Real.cosh (lam * (x - xLeft)) +
        coeff 3 * Real.sinh (lam * (x - xLeft))) := by
  rw [iteratedDeriv_subintervalMode]
  dsimp only [Function.iterate_succ, Function.iterate_zero, comp_apply, id_eq, subintervalMode,
    stepModeCoeff]; ring
/-- Fourth derivative equation `w'''' = λ⁴ w` for `subintervalMode`. -/
theorem iteratedDeriv_four_subintervalMode (xLeft lam : ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    iteratedDeriv 4 (subintervalMode xLeft lam coeff) x =
      lam ^ 4 * subintervalMode xLeft lam coeff x := by
  rw [iteratedDeriv_subintervalMode, stepModeCoeff_iterate_four]

/-- Every complementary Shifrin mode function is `C^∞` on `ℝ`. -/
theorem contDiff_shifrinComplementary (lam : ℝ) (coeff : Fin 4 → ℝ) :
    ContDiff ℝ ∞ (shifrinComplementary lam coeff) := by
  rw [shifrinComplementary_eq_subintervalMode]; exact contDiff_subintervalMode 0 lam _
/-- First derivative formula for `shifrinComplementary`. -/
theorem deriv_shifrinComplementary (lam : ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    deriv (shifrinComplementary lam coeff) x =
      lam * (-coeff 0 * Real.sin (lam * x) + coeff 1 * Real.cos (lam * x) +
        coeff 2 * Real.sinh (lam * x) + coeff 3 * Real.cosh (lam * x)) := by
  rw [shifrinComplementary_eq_subintervalMode, deriv_subintervalMode]
  dsimp [swapPairs]; simp only [sub_zero]; ring
/-- Second derivative formula for `shifrinComplementary`. -/
theorem iteratedDeriv_two_shifrinComplementary (lam : ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    iteratedDeriv 2 (shifrinComplementary lam coeff) x =
      lam ^ 2 * (-coeff 0 * Real.cos (lam * x) - coeff 1 * Real.sin (lam * x) +
        coeff 2 * Real.cosh (lam * x) + coeff 3 * Real.sinh (lam * x)) := by
  rw [shifrinComplementary_eq_subintervalMode, iteratedDeriv_two_subintervalMode]
  dsimp [swapPairs]; simp only [sub_zero]; ring
/-- Third derivative formula for `shifrinComplementary`. -/
theorem iteratedDeriv_three_shifrinComplementary (lam : ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    iteratedDeriv 3 (shifrinComplementary lam coeff) x =
      lam ^ 3 * (coeff 0 * Real.sin (lam * x) - coeff 1 * Real.cos (lam * x) +
        coeff 2 * Real.sinh (lam * x) + coeff 3 * Real.cosh (lam * x)) := by
  rw [shifrinComplementary_eq_subintervalMode, iteratedDeriv_three_subintervalMode]
  dsimp [swapPairs]; simp only [sub_zero]; ring
/-- Fourth derivative equation `φ_c'''' = λ⁴ φ_c` for `shifrinComplementary`. -/
theorem iteratedDeriv_four_shifrinComplementary (lam : ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    iteratedDeriv 4 (shifrinComplementary lam coeff) x =
      lam ^ 4 * shifrinComplementary lam coeff x := by
  rw [shifrinComplementary_eq_subintervalMode, iteratedDeriv_four_subintervalMode]

/-- Initial-jet linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)` sending subinterval mode
coefficients `coeff` to `(w(xLeft), w'(xLeft), w''(xLeft), w'''(xLeft))` for `0 < lam`. -/
@[expose] def jetAtLeftEquiv (xLeft lam : ℝ) (hlam : 0 < lam) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun c k := iteratedDeriv k.val (subintervalMode xLeft lam c) xLeft
  invFun y := fun
    | 0 => (y 1 / lam - y 3 / lam ^ 3) / 2 | 1 => (y 0 - y 2 / lam ^ 2) / 2
    | 2 => (y 1 / lam + y 3 / lam ^ 3) / 2 | 3 => (y 0 + y 2 / lam ^ 2) / 2
  map_add' c d := by
    ext k
    have hc := ((contDiff_subintervalMode xLeft lam c).of_le (by simp)).contDiffAt
      (n := k.val) (x := xLeft)
    have hd := ((contDiff_subintervalMode xLeft lam d).of_le (by simp)).contDiffAt
      (n := k.val) (x := xLeft)
    rw [show subintervalMode xLeft lam (c + d) =
        subintervalMode xLeft lam c + subintervalMode xLeft lam d from
      funext (subintervalMode_add xLeft lam c d), iteratedDeriv_add hc hd]; rfl
  map_smul' a c := by
    ext k
    have hc := ((contDiff_subintervalMode xLeft lam c).of_le (by simp)).contDiffAt
      (n := k.val) (x := xLeft)
    rw [show subintervalMode xLeft lam (a • c) = a • subintervalMode xLeft lam c from
      funext (subintervalMode_smul xLeft lam a c), iteratedDeriv_const_smul hc a, smul_eq_mul]; rfl
  left_inv c := by
    ext k; have hl : lam ≠ 0 := hlam.ne'
    have h0 : subintervalMode xLeft lam c xLeft = c 1 + c 3 := by simp [subintervalMode]
    have h1 : deriv (subintervalMode xLeft lam c) xLeft = lam * (c 0 + c 2) := by
      rw [deriv_subintervalMode]; simp [sub_self]
    have h2 : iteratedDeriv 2 (subintervalMode xLeft lam c) xLeft = lam ^ 2 * (-c 1 + c 3) := by
      rw [iteratedDeriv_two_subintervalMode]; simp [sub_self]
    have h3 : iteratedDeriv 3 (subintervalMode xLeft lam c) xLeft = lam ^ 3 * (-c 0 + c 2) := by
      rw [iteratedDeriv_three_subintervalMode]; simp [sub_self]
    fin_cases k
    · change (iteratedDeriv 1 (subintervalMode xLeft lam c) xLeft / lam -
          iteratedDeriv 3 (subintervalMode xLeft lam c) xLeft / lam ^ 3) / 2 = c 0
      rw [iteratedDeriv_one, h1, h3]; field_simp; ring
    · change (iteratedDeriv 0 (subintervalMode xLeft lam c) xLeft -
          iteratedDeriv 2 (subintervalMode xLeft lam c) xLeft / lam ^ 2) / 2 = c 1
      rw [iteratedDeriv_zero, h0, h2]; field_simp; ring
    · change (iteratedDeriv 1 (subintervalMode xLeft lam c) xLeft / lam +
          iteratedDeriv 3 (subintervalMode xLeft lam c) xLeft / lam ^ 3) / 2 = c 2
      rw [iteratedDeriv_one, h1, h3]; field_simp; ring
    · change (iteratedDeriv 0 (subintervalMode xLeft lam c) xLeft +
          iteratedDeriv 2 (subintervalMode xLeft lam c) xLeft / lam ^ 2) / 2 = c 3
      rw [iteratedDeriv_zero, h0, h2]; field_simp; ring
  right_inv y := by
    ext k; have hl : lam ≠ 0 := hlam.ne'
    fin_cases k
    · dsimp only; rw [iteratedDeriv_zero, subintervalMode_def]
      simp only [sub_self, mul_zero, Real.sin_zero, Real.cos_zero, Real.sinh_zero, Real.cosh_zero]
      change _ = y 0; ring
    · dsimp only; rw [iteratedDeriv_one, deriv_subintervalMode]
      simp only [sub_self, mul_zero, Real.sin_zero, Real.cos_zero, Real.sinh_zero, Real.cosh_zero]
      change _ = y 1; field_simp; ring
    · dsimp only; rw [iteratedDeriv_two_subintervalMode]
      simp only [sub_self, mul_zero, Real.sin_zero, Real.cos_zero, Real.sinh_zero, Real.cosh_zero]
      change _ = y 2; field_simp; ring
    · dsimp only; rw [iteratedDeriv_three_subintervalMode]
      simp only [sub_self, mul_zero, Real.sin_zero, Real.cos_zero, Real.sinh_zero, Real.cosh_zero]
      change _ = y 3; field_simp; ring
@[simp] theorem jetAtLeftEquiv_apply (xLeft lam : ℝ) (hlam : 0 < lam) (c : Fin 4 → ℝ)
    (k : Fin 4) :
    jetAtLeftEquiv xLeft lam hlam c k = iteratedDeriv k.val (subintervalMode xLeft lam c) xLeft :=
  rfl
@[simp] theorem jetAtLeftEquiv_symm_apply_zero (xLeft lam : ℝ) (hlam : 0 < lam) (y : Fin 4 → ℝ) :
    (jetAtLeftEquiv xLeft lam hlam).symm y 0 = (y 1 / lam - y 3 / lam ^ 3) / 2 := rfl
@[simp] theorem jetAtLeftEquiv_symm_apply_one (xLeft lam : ℝ) (hlam : 0 < lam) (y : Fin 4 → ℝ) :
    (jetAtLeftEquiv xLeft lam hlam).symm y 1 = (y 0 - y 2 / lam ^ 2) / 2 := rfl
@[simp] theorem jetAtLeftEquiv_symm_apply_two (xLeft lam : ℝ) (hlam : 0 < lam) (y : Fin 4 → ℝ) :
    (jetAtLeftEquiv xLeft lam hlam).symm y 2 = (y 1 / lam + y 3 / lam ^ 3) / 2 := rfl
@[simp] theorem jetAtLeftEquiv_symm_apply_three (xLeft lam : ℝ) (hlam : 0 < lam) (y : Fin 4 → ℝ) :
    (jetAtLeftEquiv xLeft lam hlam).symm y 3 = (y 0 + y 2 / lam ^ 2) / 2 := rfl
private def swapPairsLE : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := swapPairs
  invFun := swapPairs
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv c := by ext i; fin_cases i <;> rfl
  right_inv c := by ext i; fin_cases i <;> rfl

/-- Initial-jet linear equivalence `(Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)` sending Shifrin complementary
coefficients `(A, B, C, D)` to `(φ_c(0), φ_c'(0), φ_c''(0), φ_c'''(0))` for `0 < lam`. -/
def jetAtZeroEquiv (lam : ℝ) (hlam : 0 < lam) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  swapPairsLE.trans (jetAtLeftEquiv 0 lam hlam)
@[simp] theorem jetAtZeroEquiv_apply (lam : ℝ) (hlam : 0 < lam) (c : Fin 4 → ℝ) (k : Fin 4) :
    jetAtZeroEquiv lam hlam c k = iteratedDeriv k.val (shifrinComplementary lam c) 0 := by
  dsimp [jetAtZeroEquiv, swapPairsLE]; rw [shifrinComplementary_eq_subintervalMode]
@[simp] theorem jetAtZeroEquiv_symm_apply_zero (lam : ℝ) (hlam : 0 < lam) (y : Fin 4 → ℝ) :
    (jetAtZeroEquiv lam hlam).symm y 0 = (y 0 - y 2 / lam ^ 2) / 2 := by
  dsimp [jetAtZeroEquiv, swapPairsLE, swapPairs]
@[simp] theorem jetAtZeroEquiv_symm_apply_one (lam : ℝ) (hlam : 0 < lam) (y : Fin 4 → ℝ) :
    (jetAtZeroEquiv lam hlam).symm y 1 = (y 1 / lam - y 3 / lam ^ 3) / 2 := by
  dsimp [jetAtZeroEquiv, swapPairsLE, swapPairs]
@[simp] theorem jetAtZeroEquiv_symm_apply_two (lam : ℝ) (hlam : 0 < lam) (y : Fin 4 → ℝ) :
    (jetAtZeroEquiv lam hlam).symm y 2 = (y 0 + y 2 / lam ^ 2) / 2 := by
  dsimp [jetAtZeroEquiv, swapPairsLE, swapPairs]
@[simp] theorem jetAtZeroEquiv_symm_apply_three (lam : ℝ) (hlam : 0 < lam) (y : Fin 4 → ℝ) :
    (jetAtZeroEquiv lam hlam).symm y 3 = (y 1 / lam + y 3 / lam ^ 3) / 2 := by
  dsimp [jetAtZeroEquiv, swapPairsLE, swapPairs]

/-- **Fourth-order ODE IVP uniqueness on closed intervals `[a, b]` (`a < b`)**:
if `z` is `C⁴` on `[a, b]` solving `z⁽⁴⁾ = c * z` on `[a, b]` with vanishing initial 3-jet at `a`,
then `z = 0` identically on `[a, b]`. -/
theorem eq_zero_on_Icc_of_iteratedDerivWithin_four_eq {a b c : ℝ} (hab : a < b) {z : ℝ → ℝ}
    (hz : ContDiffOn ℝ 4 z (Set.Icc a b))
    (hode : ∀ x ∈ Set.Icc a b, iteratedDerivWithin 4 z (Set.Icc a b) x = c * z x)
    (hinit : ∀ k : Fin 4, iteratedDerivWithin k.val z (Set.Icc a b) a = 0) :
    ∀ x ∈ Set.Icc a b, z x = 0 := by
  let s : Set ℝ := Set.Icc a b
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  let zk : ℕ → ℝ → ℝ := fun k x ↦ iteratedDerivWithin k z s x
  have hcont : ∀ k ≤ 4, ContinuousOn (zk k) s := fun k hk ↦
    hz.continuousOn_iteratedDerivWithin (mod_cast hk) hs
  have hderiv_Ioo : ∀ k < 4, ∀ x ∈ Set.Ioo a b, HasDerivAt (zk k) (zk (k + 1) x) x :=
    fun k hk x hx ↦ by
      have hnhds : s ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
      have hd : deriv (zk k) x = zk (k + 1) x := by
        dsimp [zk]; rw [iteratedDerivWithin_succ]; exact (derivWithin_of_mem_nhds hnhds).symm
      rw [← hd]
      exact (((hz.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hk) hs) x
        (Set.Ioo_subset_Icc_self hx)).differentiableAt hnhds).hasDerivAt
  let E : ℝ → ℝ := fun x ↦ zk 0 x ^ 2 + zk 1 x ^ 2 + zk 2 x ^ 2 + zk 3 x ^ 2
  let M : ℝ := 2 + c ^ 2
  let F : ℝ → ℝ := fun x ↦ Real.exp (-M * (x - a)) * E x
  have hF_cont : ContinuousOn F s :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
      ((((hcont 0 (by omega)).pow 2).add ((hcont 1 (by omega)).pow 2)).add
        ((hcont 2 (by omega)).pow 2) |>.add ((hcont 3 (by omega)).pow 2))
  have hF_deriv : ∀ x ∈ interior s, HasDerivWithinAt F
      (Real.exp (-M * (x - a)) * ((2 * zk 0 x * zk 1 x + 2 * zk 1 x * zk 2 x +
        2 * zk 2 x * zk 3 x + 2 * zk 3 x * (c * zk 0 x)) - M * E x))
      (interior s) x := fun x hx ↦ by
    rw [interior_Icc] at hx
    have hE' : HasDerivAt E (2 * zk 0 x * zk 1 x + 2 * zk 1 x * zk 2 x +
        2 * zk 2 x * zk 3 x + 2 * zk 3 x * (c * zk 0 x)) x := by
      have h0 := hderiv_Ioo 0 (by omega) x hx; have h1 := hderiv_Ioo 1 (by omega) x hx
      have h2 := hderiv_Ioo 2 (by omega) x hx; have h3 := hderiv_Ioo 3 (by omega) x hx
      rw [show zk 4 x = c * zk 0 x from by simpa [zk] using hode x (Set.Ioo_subset_Icc_self hx)]
        at h3
      convert (((h0.mul h0).add (h1.mul h1)).add (h2.mul h2)).add (h3.mul h3) using 1
      · ext y; dsimp [E]; ring
      · simp; ring
    have hexp : HasDerivAt (fun y ↦ Real.exp (-M * (y - a))) (Real.exp (-M * (x - a)) * (-M)) x :=
      by simpa using (((hasDerivAt_id x).sub_const a).const_mul (-M)).exp
    convert (hexp.mul hE').hasDerivWithinAt using 1; ring
  have hanti : AntitoneOn F s :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hF_cont hF_deriv fun x _ ↦ by
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      dsimp only [E, M]
      nlinarith [sq_nonneg (zk 0 x - zk 1 x), sq_nonneg (zk 1 x - zk 2 x),
        sq_nonneg (zk 2 x - zk 3 x), sq_nonneg (c * zk 0 x - zk 3 x), sq_nonneg (zk 0 x)]
  have hEa : E a = 0 := by
    have k0 : zk 0 a = 0 := hinit 0; have k1 : zk 1 a = 0 := hinit 1
    have k2 : zk 2 a = 0 := hinit 2; have k3 : zk 3 a = 0 := hinit 3
    dsimp [E]; rw [k0, k1, k2, k3]; ring
  intro x hx
  have hFx : F x ≤ F a := hanti (Set.left_mem_Icc.2 hab.le) hx hx.1
  have hEx0 : E x = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by simpa [F, hEa] using hFx) (Real.exp_pos _))
    (by dsimp [E]; positivity)
  have hz0sq : zk 0 x ^ 2 = 0 := by
    dsimp [E] at hEx0
    nlinarith [sq_nonneg (zk 0 x), sq_nonneg (zk 1 x), sq_nonneg (zk 2 x), sq_nonneg (zk 3 x)]
  simpa [zk] using sq_eq_zero_iff.1 hz0sq

/-- **General solution theorem on `[a, b]`**:
for `a < b` and `0 < lam`, every `C⁴` solution of `z⁽⁴⁾ = λ⁴ z` on `[a, b]` equals
`subintervalMode a lam coeff` on `[a, b]` for a unique `coeff : Fin 4 → ℝ`. -/
theorem existsUnique_subintervalMode_of_ode {a b lam : ℝ} (hab : a < b) (hlam : 0 < lam)
    {z : ℝ → ℝ} (hz : ContDiffOn ℝ 4 z (Set.Icc a b))
    (hode : ∀ x ∈ Set.Icc a b, iteratedDerivWithin 4 z (Set.Icc a b) x = lam ^ 4 * z x) :
    ∃! coeff : Fin 4 → ℝ, ∀ x ∈ Set.Icc a b, z x = subintervalMode a lam coeff x := by
  let s : Set ℝ := Set.Icc a b; have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have ha : a ∈ s := Set.left_mem_Icc.2 hab.le
  let jet : Fin 4 → ℝ := fun k ↦ iteratedDerivWithin k.val z s a
  let coeff0 : Fin 4 → ℝ := (jetAtLeftEquiv a lam hlam).symm jet
  have hmeq : ∀ (c : Fin 4 → ℝ) (k : ℕ) {x : ℝ}, x ∈ s →
      iteratedDerivWithin k (subintervalMode a lam c) s x =
        iteratedDeriv k (subintervalMode a lam c) x := fun c k _ hx ↦
    iteratedDerivWithin_eq_iteratedDeriv hs
      (((contDiff_subintervalMode a lam c).of_le (by simp)).contDiffAt) hx
  have h0 : ∀ k : Fin 4, iteratedDeriv k.val (subintervalMode a lam coeff0) a = jet k := fun k ↦ by
    simpa [coeff0] using congrArg (fun f ↦ f k) ((jetAtLeftEquiv a lam hlam).apply_symm_apply jet)
  refine ⟨coeff0, ?_, ?_⟩
  · let w : ℝ → ℝ := fun x ↦ z x - subintervalMode a lam coeff0 x
    have hm_cd : ContDiffOn ℝ 4 (subintervalMode a lam coeff0) s :=
      ((contDiff_subintervalMode a lam coeff0).of_le (by simp)).contDiffOn
    have hw_ode : ∀ x ∈ s, iteratedDerivWithin 4 w s x = lam ^ 4 * w x := fun x hx ↦ by
      have hsub := iteratedDerivWithin_sub hx hs (hz x hx) (hm_cd x hx)
      change iteratedDerivWithin 4 (z - subintervalMode a lam coeff0) s x = _ at hsub
      rw [show w = z - subintervalMode a lam coeff0 from rfl, hsub, hode x hx, hmeq coeff0 4 hx,
        iteratedDeriv_four_subintervalMode]; dsimp [w]; ring
    have hw_init : ∀ k : Fin 4, iteratedDerivWithin k.val w s a = 0 := fun k ↦ by
      have hk4 : (k.val : ℕ∞ω) ≤ 4 := mod_cast k.isLt.le
      have hsub := iteratedDerivWithin_sub ha hs ((hz a ha).of_le hk4) ((hm_cd a ha).of_le hk4)
      rw [show w = z - subintervalMode a lam coeff0 from rfl, hsub, hmeq coeff0 k.val ha, h0 k,
        sub_self]
    intro x hx
    exact sub_eq_zero.1
      (eq_zero_on_Icc_of_iteratedDerivWithin_four_eq hab (hz.sub hm_cd) hw_ode hw_init x hx)
  · intro coeff' hcoeff'
    refine (jetAtLeftEquiv a lam hlam).injective (funext fun k ↦ ?_)
    have hcongr := iteratedDerivWithin_congr (n := k.val) (fun x hx ↦ hcoeff' x hx) ha
    rw [jetAtLeftEquiv_apply, ← hmeq coeff' k.val ha, ← hcongr]; exact (h0 k).symm

/-- **General solution theorem on `[0, π]`**:
for `0 < lam`, every `C⁴` solution of `z⁽⁴⁾ = λ⁴ z` on `[0, π]` equals
`shifrinComplementary lam coeff` on `[0, π]` for a unique `coeff : Fin 4 → ℝ`. -/
theorem existsUnique_shifrinComplementary_of_ode {lam : ℝ} (hlam : 0 < lam) {z : ℝ → ℝ}
    (hz : ContDiffOn ℝ 4 z (Set.Icc 0 Real.pi))
    (hode : ∀ x ∈ Set.Icc 0 Real.pi,
      iteratedDerivWithin 4 z (Set.Icc 0 Real.pi) x = lam ^ 4 * z x) :
    ∃! coeff : Fin 4 → ℝ, ∀ x ∈ Set.Icc 0 Real.pi, z x = shifrinComplementary lam coeff x := by
  obtain ⟨c0, hc0, huniq⟩ := existsUnique_subintervalMode_of_ode Real.pi_pos hlam hz hode
  refine ⟨swapPairsLE.symm c0, fun x hx ↦ ?_, fun c' hc' ↦ ?_⟩
  · rw [shifrinComplementary_eq_subintervalMode]
    change z x = subintervalMode 0 lam (swapPairsLE (swapPairsLE.symm c0)) x
    rw [swapPairsLE.apply_symm_apply]; exact hc0 x hx
  · have hc's : ∀ x ∈ Set.Icc 0 Real.pi, z x = subintervalMode 0 lam (swapPairsLE c') x :=
      fun x hx ↦ by simpa [shifrinComplementary_eq_subintervalMode, swapPairsLE] using hc' x hx
    exact swapPairsLE.injective ((huniq (swapPairsLE c') hc's).trans
      (swapPairsLE.apply_symm_apply c0).symm)

end ModeBasis

/-! ### Section 2: Transition Matrices Method -/

section TransitionMatrices

/-- Explicit `4 × 4` crack transition matrix `T^{(j+1)}(λ)` mapping subinterval mode coefficients
on `l_{j+1}` to those on `l_{j+2}` across `x_{j+1}`. -/
@[expose] def transitionMatrix {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ)
    (j : Fin m) : Matrix (Fin 4) (Fin 4) ℝ :=
  let h := P.subintervalLength j.castSucc; let k := θ j * lam / 2
  let s := Real.sin (lam * h); let c := Real.cos (lam * h)
  let sh := Real.sinh (lam * h); let ch := Real.cosh (lam * h)
  Matrix.of fun r col ↦ match r, col with
    | 0, 0 => c - k * s | 0, 1 => -s - k * c | 0, 2 => k * sh | 0, 3 => k * ch
    | 1, 0 => s | 1, 1 => c | 1, 2 => 0 | 1, 3 => 0
    | 2, 0 => -k * s | 2, 1 => -k * c | 2, 2 => ch + k * sh | 2, 3 => sh + k * ch
    | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => sh | 3, 3 => ch
private theorem forall_fin_four {p : Fin 4 → Prop} :
    (∀ i : Fin 4, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

/-- **Crack junction characterization**: for `0 < lam`, `coeffNext` equals
`transitionMatrix P θ lam j *ᵥ coeffPrev` if and only if the adjacent subinterval modes satisfy the
displacement, slope-jump, bending-moment, and shear-force junction conditions at
`x = P.crackPoint j`. -/
theorem coeffNext_eq_transitionMatrix_mulVec_iff {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (j : Fin m) (coeffPrev coeffNext : Fin 4 → ℝ) :
    coeffNext = (transitionMatrix P θ lam j).mulVec coeffPrev ↔
      let x := P.crackPoint j
      let wPrev := subintervalMode (P.node j.castSucc.castSucc) lam coeffPrev
      let wNext := subintervalMode (P.crackPoint j) lam coeffNext
      wNext x = wPrev x ∧ deriv wNext x - deriv wPrev x = θ j * iteratedDeriv 2 wNext x ∧
        iteratedDeriv 2 wNext x = iteratedDeriv 2 wPrev x ∧
        iteratedDeriv 3 wNext x = iteratedDeriv 3 wPrev x := by
  have hx_len : P.crackPoint j - P.node j.castSucc.castSucc = P.subintervalLength j.castSucc := by
    rw [P.crackPoint_def, P.subintervalLength_def, Fin.succ_castSucc]
  have hmul : ∀ r : Fin 4, (transitionMatrix P θ lam j).mulVec coeffPrev r =
      ∑ col : Fin 4, transitionMatrix P θ lam j r col * coeffPrev col := fun _ ↦ rfl
  have hl : lam ≠ 0 := hlam.ne'; dsimp only
  rw [funext_iff, forall_fin_four, hmul 0, hmul 1, hmul 2, hmul 3]
  simp only [Fin.sum_univ_four, transitionMatrix, Matrix.of_apply, subintervalMode,
    deriv_subintervalMode, iteratedDeriv_two_subintervalMode, iteratedDeriv_three_subintervalMode,
    sub_self, mul_zero, Real.sin_zero, Real.cos_zero, Real.sinh_zero, Real.cosh_zero, hx_len]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by rw [h1, h3]; ring, by rw [h0, h1, h2, h3]; ring,
      by rw [h1, h3]; ring, by rw [h0, h2]; ring⟩
  · rintro ⟨e0, e1, e2, e3⟩
    let h := P.subintervalLength j.castSucc
    have h2_eq : -coeffNext 1 + coeffNext 3 =
        -coeffPrev 0 * Real.sin (lam * h) - coeffPrev 1 * Real.cos (lam * h) +
          coeffPrev 2 * Real.sinh (lam * h) + coeffPrev 3 * Real.cosh (lam * h) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hl); linear_combination e2
    have h0_eq : coeffNext 1 + coeffNext 3 =
        coeffPrev 0 * Real.sin (lam * h) + coeffPrev 1 * Real.cos (lam * h) +
          coeffPrev 2 * Real.sinh (lam * h) + coeffPrev 3 * Real.cosh (lam * h) := by
      linear_combination e0
    have h3_eq : -coeffNext 0 + coeffNext 2 =
        -coeffPrev 0 * Real.cos (lam * h) + coeffPrev 1 * Real.sin (lam * h) +
          coeffPrev 2 * Real.cosh (lam * h) + coeffPrev 3 * Real.sinh (lam * h) := by
      apply mul_left_cancel₀ (pow_ne_zero 3 hl); linear_combination e3
    have h1_eq : coeffNext 0 + coeffNext 2 =
        coeffPrev 0 * Real.cos (lam * h) - coeffPrev 1 * Real.sin (lam * h) +
          coeffPrev 2 * Real.cosh (lam * h) + coeffPrev 3 * Real.sinh (lam * h) +
          θ j * lam * (-coeffNext 1 + coeffNext 3) := by
      apply mul_left_cancel₀ hl; linear_combination e1
    rw [h2_eq] at h1_eq; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
private def chainTransitionMatrixAux {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ) :
    (k : ℕ) → k ≤ m → Matrix (Fin 4) (Fin 4) ℝ
  | 0, _ => 1
  | k + 1, hk =>
    transitionMatrix P θ lam ⟨k, hk⟩ * chainTransitionMatrixAux P θ lam k (Nat.le_of_lt hk)
/-- Cumulative crack transition matrix `T^{(i)} ⋯ T^{(1)}` from subinterval `l₁` to `l_{i+1}`. -/
def chainTransitionMatrix {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ)
    (i : Fin (m + 1)) : Matrix (Fin 4) (Fin 4) ℝ :=
  chainTransitionMatrixAux P θ lam i.val (Fin.is_le i)
@[simp] theorem chainTransitionMatrix_zero {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (lam : ℝ) : chainTransitionMatrix P θ lam 0 = 1 := by
  dsimp [chainTransitionMatrix, chainTransitionMatrixAux]
@[simp] theorem chainTransitionMatrix_succ {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (lam : ℝ) (j : Fin m) :
    chainTransitionMatrix P θ lam j.succ =
      transitionMatrix P θ lam j * chainTransitionMatrix P θ lam j.castSucc := by
  dsimp [chainTransitionMatrix, chainTransitionMatrixAux]
/-- Total transition matrix `T^{(m)} ⋯ T^{(1)}` mapping `l₁` coefficients to `l_{m+1}`
coefficients. -/
def totalTransitionMatrix {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ := chainTransitionMatrix P θ lam (Fin.last m)
theorem totalTransitionMatrix_def {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ) :
    totalTransitionMatrix P θ lam = chainTransitionMatrix P θ lam (Fin.last m) := by
  dsimp [totalTransitionMatrix]
/-- **Recursive propagation equivalence**:
`coeff j.succ = transitionMatrix P θ lam j *ᵥ coeff j.castSucc` for all `j : Fin m` if and only if
`coeff i = chainTransitionMatrix P θ lam i *ᵥ coeff 0` for all `i : Fin (m + 1)`. -/
theorem chainTransitionMatrix_iff {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ)
    (coeff : Fin (m + 1) → Fin 4 → ℝ) :
    (∀ j : Fin m, coeff j.succ = (transitionMatrix P θ lam j).mulVec (coeff j.castSucc)) ↔
      ∀ i : Fin (m + 1), coeff i = (chainTransitionMatrix P θ lam i).mulVec (coeff 0) := by
  constructor
  · intro hstep; refine Fin.induction (by simp) fun j ih ↦ ?_
    rw [hstep j, ih, chainTransitionMatrix_succ, Matrix.mulVec_mulVec]
  · intro hall j
    rw [hall j.succ, hall j.castSucc, chainTransitionMatrix_succ, Matrix.mulVec_mulVec]
/-- Under step-wise crack transitions, the rightmost subinterval coefficients satisfy
`coeff (Fin.last m) = totalTransitionMatrix P θ lam *ᵥ coeff 0`. -/
theorem totalTransitionMatrix_eq_of_step {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ)
    {coeff : Fin (m + 1) → Fin 4 → ℝ}
    (hstep : ∀ j : Fin m, coeff j.succ = (transitionMatrix P θ lam j).mulVec (coeff j.castSucc)) :
    coeff (Fin.last m) = (totalTransitionMatrix P θ lam).mulVec (coeff 0) :=
  (chainTransitionMatrix_iff P θ lam coeff).1 hstep (Fin.last m)
/-- Hinged left-end condition characterization: for `0 < lam`, `w₁(0) = w₁''(0) = 0`
if and only if `B₁ = D₁ = 0`. -/
theorem hingedLeft_iff_eq_zero {lam : ℝ} (hlam : 0 < lam) (c : Fin 4 → ℝ) :
    (subintervalMode 0 lam c 0 = 0 ∧ iteratedDeriv 2 (subintervalMode 0 lam c) 0 = 0) ↔
      c 1 = 0 ∧ c 3 = 0 := by
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  simp only [subintervalMode, iteratedDeriv_two_subintervalMode, sub_zero, mul_zero,
    Real.sin_zero, Real.cos_zero, Real.sinh_zero, Real.cosh_zero, mul_one, zero_add]
  constructor
  · rintro ⟨h0, h2⟩
    have h2' : -c 1 + c 3 = 0 := by have h2'' := (mul_eq_zero.1 h2).resolve_left hl2; linarith
    constructor <;> linarith
  · rintro ⟨h1, h3⟩; simp [h1, h3]
/-- Embedding `[A₁, C₁]^T ↦ [A₁, 0, C₁, 0]^T` of hinged left-end mode coefficients. -/
@[expose] def hingedLeftEmbed (v : Fin 2 → ℝ) : Fin 4 → ℝ
  | 0 => v 0 | 1 => 0 | 2 => v 1 | 3 => 0
@[simp] theorem hingedLeftEmbed_apply_zero (v : Fin 2 → ℝ) : hingedLeftEmbed v 0 = v 0 := rfl
@[simp] theorem hingedLeftEmbed_apply_one (v : Fin 2 → ℝ) : hingedLeftEmbed v 1 = 0 := rfl
@[simp] theorem hingedLeftEmbed_apply_two (v : Fin 2 → ℝ) : hingedLeftEmbed v 2 = v 1 := rfl
@[simp] theorem hingedLeftEmbed_apply_three (v : Fin 2 → ℝ) : hingedLeftEmbed v 3 = 0 := rfl
theorem hingedLeftEmbed_injective : Function.Injective hingedLeftEmbed := fun u v h ↦ by
  ext i; fin_cases i <;> [exact congrFun h 0; exact congrFun h 2]
theorem hingedLeft_iff_exists_hingedLeftEmbed {lam : ℝ} (hlam : 0 < lam) (c : Fin 4 → ℝ) :
    (subintervalMode 0 lam c 0 = 0 ∧ iteratedDeriv 2 (subintervalMode 0 lam c) 0 = 0) ↔
      ∃ v : Fin 2 → ℝ, c = hingedLeftEmbed v := by
  rw [hingedLeft_iff_eq_zero hlam]
  constructor
  · rintro ⟨h1, h3⟩; refine ⟨![c 0, c 2], ?_⟩; ext i
    fin_cases i <;> simp [hingedLeftEmbed, h1, h3]
  · rintro ⟨v, rfl⟩; simp
private def hingedLeftMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ match r, c with | 0, 0 => 1 | 2, 1 => 1 | _, _ => 0
private theorem hingedLeftMatrix_mulVec (v : Fin 2 → ℝ) :
    hingedLeftMatrix.mulVec v = hingedLeftEmbed v := by
  ext i; have hm : hingedLeftMatrix.mulVec v i = ∑ j : Fin 2, hingedLeftMatrix i j * v j := rfl
  rw [hm, Fin.sum_univ_two]
  fin_cases i <;> simp [hingedLeftMatrix, Matrix.of_apply, hingedLeftEmbed]
/-- Right boundary evaluation matrix `B^{(m+1)}` sending `l_{m+1}` mode coefficients `c` to
`[w_{m+1}(π), w_{m+1}''(π)]^T`. -/
@[expose] def rightBoundaryMatrix {m : ℕ} (P : CrackPartition m) (lam : ℝ) :
    Matrix (Fin 2) (Fin 4) ℝ :=
  let h := P.subintervalLength (Fin.last m)
  let s := Real.sin (lam * h); let c := Real.cos (lam * h)
  let sh := Real.sinh (lam * h); let ch := Real.cosh (lam * h)
  Matrix.of fun r col ↦ match r, col with
    | 0, 0 => s | 0, 1 => c | 0, 2 => sh | 0, 3 => ch
    | 1, 0 => -lam ^ 2 * s | 1, 1 => -lam ^ 2 * c
    | 1, 2 => lam ^ 2 * sh | 1, 3 => lam ^ 2 * ch
private theorem pi_sub_last_node {m : ℕ} (P : CrackPartition m) :
    Real.pi - P.node (Fin.last m).castSucc = P.subintervalLength (Fin.last m) := by
  rw [P.subintervalLength_def, Fin.succ_last, P.node_last]
theorem rightBoundaryMatrix_mulVec_zero {m : ℕ} (P : CrackPartition m) (lam : ℝ) (c : Fin 4 → ℝ) :
    (rightBoundaryMatrix P lam).mulVec c 0 =
      subintervalMode (P.node (Fin.last m).castSucc) lam c Real.pi := by
  have hm : (rightBoundaryMatrix P lam).mulVec c 0 =
      ∑ col : Fin 4, rightBoundaryMatrix P lam 0 col * c col := rfl
  rw [hm, Fin.sum_univ_four, subintervalMode_def, pi_sub_last_node]
  dsimp [rightBoundaryMatrix, Matrix.of_apply]; ring
theorem rightBoundaryMatrix_mulVec_one {m : ℕ} (P : CrackPartition m) (lam : ℝ) (c : Fin 4 → ℝ) :
    (rightBoundaryMatrix P lam).mulVec c 1 =
      iteratedDeriv 2 (subintervalMode (P.node (Fin.last m).castSucc) lam c) Real.pi := by
  have hm : (rightBoundaryMatrix P lam).mulVec c 1 =
      ∑ col : Fin 4, rightBoundaryMatrix P lam 1 col * c col := rfl
  rw [hm, Fin.sum_univ_four, iteratedDeriv_two_subintervalMode, pi_sub_last_node]
  dsimp [rightBoundaryMatrix, Matrix.of_apply]; ring
theorem rightBoundaryMatrix_mulVec_eq_zero_iff {m : ℕ} (P : CrackPartition m) (lam : ℝ)
    (c : Fin 4 → ℝ) :
    (rightBoundaryMatrix P lam).mulVec c = 0 ↔
      subintervalMode (P.node (Fin.last m).castSucc) lam c Real.pi = 0 ∧
        iteratedDeriv 2 (subintervalMode (P.node (Fin.last m).castSucc) lam c) Real.pi = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [Pi.zero_apply, rightBoundaryMatrix_mulVec_zero, rightBoundaryMatrix_mulVec_one]
/-- Combined `2 × 2` hinged-beam transition matrix `B^{(m+1)} T^{(m)} ⋯ T^{(1)} [·, 0, ·, 0]^T`
for the hinged boundary value problem. -/
def hingedTransitionMatrix {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  rightBoundaryMatrix P lam * totalTransitionMatrix P θ lam * hingedLeftMatrix
theorem hingedTransitionMatrix_mulVec {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ)
    (v : Fin 2 → ℝ) :
    (hingedTransitionMatrix P θ lam).mulVec v =
      (rightBoundaryMatrix P lam).mulVec
        ((totalTransitionMatrix P θ lam).mulVec (hingedLeftEmbed v)) := by
  rw [hingedTransitionMatrix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hingedLeftMatrix_mulVec]
/-- Determinant criterion for the hinged transition matrix:
`det(B^{(m+1)} T^{(m)} ⋯ T^{(1)} [·,0,·,0]^T) = 0` iff the `2 × 2` system has a nonzero
solution. -/
theorem hingedTransitionMatrix_det_eq_zero_iff {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (lam : ℝ) :
    (hingedTransitionMatrix P θ lam).det = 0 ↔
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ (hingedTransitionMatrix P θ lam).mulVec v = 0 := by
  simpa only [ne_eq, exists_prop] using (Matrix.exists_mulVec_eq_zero_iff
    (M := hingedTransitionMatrix P θ lam)).symm

end TransitionMatrices

/-! ### Section 3: Shifrin Convolution Integrals and Linear System `U(λ)` -/

section ShifrinMethod

/-- Piecewise-linear cracked tent basis function `w_j(x)` on `[0, π]`. -/
@[expose] def tentFun {m : ℕ} (P : CrackPartition m) (j : Fin m) (x : ℝ) : ℝ :=
  if x ≤ P.crackPoint j then ((P.crackPoint j - Real.pi) / Real.pi) * x
  else (P.crackPoint j / Real.pi) * (x - Real.pi)

theorem tentFun_def {m : ℕ} (P : CrackPartition m) (j : Fin m) (x : ℝ) :
    tentFun P j x = if x ≤ P.crackPoint j then ((P.crackPoint j - Real.pi) / Real.pi) * x
      else (P.crackPoint j / Real.pi) * (x - Real.pi) := rfl
@[simp] theorem tentFun_zero {m : ℕ} (P : CrackPartition m) (j : Fin m) : tentFun P j 0 = 0 := by
  rw [tentFun_def, ite_eq_left_iff.2 fun h ↦ absurd (P.crackPoint_pos j).le h, mul_zero]
@[simp] theorem tentFun_pi {m : ℕ} (P : CrackPartition m) (j : Fin m) :
    tentFun P j Real.pi = 0 := by
  rw [tentFun_def, ite_eq_right_iff.2 fun h ↦ absurd h (not_le.2 (P.crackPoint_lt_pi j)),
    sub_self, mul_zero]

/-- Continuity of `tentFun P j` on all of `ℝ`. -/
theorem continuous_tentFun {m : ℕ} (P : CrackPartition m) (j : Fin m) :
    Continuous (tentFun P j) :=
  Continuous.if_le (continuous_const.mul continuous_id)
    (continuous_const.mul (continuous_id.sub continuous_const)) continuous_id continuous_const
    fun _ hx ↦ by rw [hx]; ring

/-- `tentFun P j` is strictly negative on the open interval `(0, π)`. -/
theorem tentFun_neg_of_mem_Ioo {m : ℕ} (P : CrackPartition m) (j : Fin m) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 Real.pi) : tentFun P j x < 0 := by
  rw [tentFun_def]; split_ifs with hle
  · exact mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (sub_neg.2 (P.crackPoint_lt_pi j)) Real.pi_pos) hx.1
  · exact mul_neg_of_pos_of_neg (div_pos (P.crackPoint_pos j) Real.pi_pos) (sub_neg.2 hx.2)
private theorem repValL_eq_intervalRepresentativeL_public {m : ℕ} (P : CrackPartition m)
    (i : Fin (m + 1)) (u : PiecewiseH2 P) :
    repValL P i u =
      TauCeti.W1p.intervalRepresentativeL (p := 2) (P.node_lt_succ i)
        (TauCeti.Wkp.lowerOrder 1 (u i).wkp) := by
  refine ((TauCeti.W1p.intervalRepresentativeL_eq_iff (p := 2) (P.node_lt_succ i)
    (TauCeti.Wkp.lowerOrder 1 (u i).wkp) (repValL P i u)).2 ?_).symm
  have h := repValL_ae_eq P i u
  rwa [valH_apply, SubintervalH2.val_def, ← TauCeti.Wkp.value_lowerOrder_one] at h
private theorem repDeriv1L_eq_derivIntervalRepresentativeL_public {m : ℕ} (P : CrackPartition m)
    (i : Fin (m + 1)) (u : PiecewiseH2 P) :
    repDeriv1L P i u =
      TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) (P.node_lt_succ i) (u i).wkp := by
  rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
  refine ((TauCeti.W1p.intervalRepresentativeL_eq_iff (p := 2) (P.node_lt_succ i)
    (TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2 (u i).wkp)
    (repDeriv1L P i u)).2 ?_).symm
  have h := repDeriv1L_ae_eq P i u
  rwa [deriv1H_apply, SubintervalH2.deriv1_def, ← TauCeti.Wkp.value_derivW1pL] at h
private theorem subinterval_rep_sub_of_grad_ae_const {a b : ℝ} (hab : a < b)
    (w : TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) {c : ℝ}
    (hgrad : (TauCeti.W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] fun _ ↦ c)
    (s t : Set.Icc a b) (hst : s.1 ≤ t.1) :
    TauCeti.W1p.intervalRepresentativeL (p := 2) hab w t -
      TauCeti.W1p.intervalRepresentativeL (p := 2) hab w s = c * (t.1 - s.1) := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub (p := 2) hab w s t
  have hae : ∀ᵐ r ∂volume, r ∈ Set.uIoc s.1 t.1 → TauCeti.W1p.gradient w r = c := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hgrad, volume.ae_ne t.1]
      with r hr hne hru
    rw [Set.uIoc_of_le hst] at hru
    exact hr ⟨s.2.1.trans_lt hru.1, (lt_of_le_of_ne hru.2 hne).trans_le t.2.2⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
    mul_comm] at hftc
  exact hftc.symm

/-- Agreement of the explicit piecewise-linear formula `tentFun P j` with
`(VSpace.tent P j).evalVal` on `[0, π]`. -/
theorem tentFun_eq_tent_evalVal {m : ℕ} (P : CrackPartition m) (j : Fin m) :
    ∀ x ∈ Set.Icc 0 Real.pi, tentFun P j x = (VSpace.tent P j).evalVal x := by
  let u := VSpace.tent P j
  have hconst_rep1 : ∀ (i : Fin (m + 1)) (t : P.closedSubinterval i),
      repDeriv1L P i u.toPiecewiseH2 t =
        repDeriv1L P i u.toPiecewiseH2 ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ := by
    intro i t
    have hdi : (u.toPiecewiseH2 i).deriv2 = 0 := by
      have h2 := congrArg (fun z : HSpace P ↦ z i) (VSpace.deriv2H_tent P j)
      simpa only [VSpace.deriv2H_def, deriv2H_apply, PiLp.zero_apply] using h2
    have hgrad_ae : (TauCeti.W1p.gradient
        (TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2 (u.toPiecewiseH2 i).wkp) :
          ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] fun _ ↦ 0 := by
      have hg := TauCeti.Wkp.gradient_derivW1pL_ae (p := 2) (a := P.node i.castSucc)
        (b := P.node i.succ) (u.toPiecewiseH2 i).wkp
      have hcomp := SubintervalH2.evalOneCLM.coeFn_compLpL
        (μ := volume.restrict (P.subinterval i)) (p := 2)
        (TauCeti.Wkp.iteratedGradient 1 (u.toPiecewiseH2 i).wkp)
      have hzero : ((u.toPiecewiseH2 i).deriv2 : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
          fun _ ↦ 0 := by rw [hdi]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (P.subinterval i))
      refine hg.trans ?_; filter_upwards [hcomp, hzero] with x hx1 hx2
      rw [SubintervalH2.deriv2_def] at hx2; exact hx1.symm.trans hx2
    have hsub := subinterval_rep_sub_of_grad_ae_const (P.node_lt_succ i)
      (TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2 (u.toPiecewiseH2 i).wkp)
      hgrad_ae ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ t t.2.1
    rw [zero_mul, sub_eq_zero] at hsub
    rw [repDeriv1L_eq_derivIntervalRepresentativeL_public,
      TauCeti.Wkp.derivIntervalRepresentativeL_def]
    exact hsub
  let slope : Fin (m + 1) → ℝ := fun i ↦
    repDeriv1L P i u.toPiecewiseH2 ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩
  have hslope_eq : ∀ i : Fin (m + 1),
      slope i = slope 0 + (if i.val ≤ j.val then 0 else 1) := by
    refine Fin.induction (by simp) fun k ih ↦ ?_
    have hk := VSpace.jumpDeriv1_tent P j k
    rw [VSpace.jumpDeriv1_def, jumpDeriv1L_apply, hconst_rep1 k.succ, hconst_rep1 k.castSucc] at hk
    change slope k.succ - slope k.castSucc = if k = j then 1 else 0 at hk
    rw [eq_add_of_sub_eq hk, ih]
    by_cases hlt : k.val < j.val
    · have hne : k ≠ j := fun h ↦ by subst h; exact hlt.false
      simp [hne, hlt.le, hlt]
    · by_cases heq : k = j
      · subst heq; simp only [Fin.val_castSucc, le_refl, ↓reduceIte, Fin.val_succ,
          add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero]; ring
      · have hgt : j.val < k.val := lt_of_le_of_ne (not_lt.1 hlt) (Fin.val_ne_of_ne heq).symm
        simp [heq, hgt.not_ge, (Nat.lt_succ_of_lt hgt).not_ge]
  have hgrad1_ae : ∀ i : Fin (m + 1),
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u.toPiecewiseH2 i).wkp) : ℝ → ℝ) =ᵐ[
        volume.restrict (P.subinterval i)] fun _ ↦ slope i := fun i ↦ by
    filter_upwards [TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL (p := 2)
      (P.node_lt_succ i) (u.toPiecewiseH2 i).wkp] with r hr
    rw [← repDeriv1L_eq_derivIntervalRepresentativeL_public] at hr
    exact hr.trans (hconst_rep1 i _)
  have hinterval_eval : ∀ (i : Fin (m + 1)) (t : P.closedSubinterval i),
      u.evalVal t.1 - u.evalVal (P.node i.castSucc) = slope i * (t.1 - P.node i.castSucc) := by
    intro i t
    have hsub := subinterval_rep_sub_of_grad_ae_const (P.node_lt_succ i)
      (TauCeti.Wkp.lowerOrder 1 (u.toPiecewiseH2 i).wkp) (hgrad1_ae i)
      ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ t t.2.1
    rwa [← repValL_eq_intervalRepresentativeL_public, ← u.evalVal_eq_repValL i t.2,
      ← u.evalVal_eq_repValL i (P.left_mem_closedSubinterval i)] at hsub
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heval_node : ∀ k : Fin (m + 2),
      u.evalVal (P.node k) = slope 0 * P.node k +
        (if k.val ≤ j.val + 1 then 0 else P.node k - P.crackPoint j) := by
    refine Fin.induction (by simp [P.node_zero, u, VSpace.evalVal_zero_point]) fun i ih ↦ ?_
    have hstep := hinterval_eval i ⟨P.node i.succ, P.right_mem_closedSubinterval i⟩
    have hsucc : u.evalVal (P.node i.succ) =
        u.evalVal (P.node i.castSucc) + slope i * (P.node i.succ - P.node i.castSucc) := by
      linarith
    rw [hsucc, ih, hslope_eq i]
    by_cases hij : i.val ≤ j.val
    · have h1 : (i.castSucc : Fin (m + 2)).val ≤ j.val + 1 := by simp; omega
      have h2 : (i.succ : Fin (m + 2)).val ≤ j.val + 1 := by simp; omega
      simp only [hij, ↓reduceIte, h1, h2]; ring
    · have h1 : ¬ ((i.succ : Fin (m + 2)).val ≤ j.val + 1) := by simp; omega
      by_cases heq1 : i.val = j.val + 1
      · have hcp : P.node i.castSucc = P.crackPoint j := by
          rw [P.crackPoint_def]
          exact congrArg P.node (Fin.ext (by simp [Fin.val_castSucc, heq1]))
        have h2 : (i.castSucc : Fin (m + 2)).val ≤ j.val + 1 := by simp [heq1]
        simp only [hij, ↓reduceIte, h1, h2, hcp]; ring
      · have h2 : ¬ ((i.castSucc : Fin (m + 2)).val ≤ j.val + 1) := by simp; omega
        simp only [hij, ↓reduceIte, h1, h2]; ring
  have hslope0 : slope 0 = (P.crackPoint j - Real.pi) / Real.pi := by
    have hlast := heval_node (Fin.last (m + 1))
    have hnot : ¬ ((Fin.last (m + 1) : Fin (m + 2)).val ≤ j.val + 1) := by
      simp only [Fin.val_last]; omega
    rw [ite_eq_right_iff.2 fun h ↦ absurd h hnot, P.node_last, u.evalVal_pi] at hlast
    field_simp; linarith
  have htent_eq : ∀ y : ℝ, tentFun P j y =
      slope 0 * y + (if y ≤ P.crackPoint j then 0 else y - P.crackPoint j) := fun y ↦ by
    rw [tentFun_def, hslope0]; split_ifs <;> [ring; (field_simp; ring)]
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [tentFun_pi, u.evalVal_pi]
  · obtain ⟨i, hi, -⟩ := P.existsUnique_Ico_subinterval ⟨hx.1, hlt⟩
    have hx_sub := hinterval_eval i ⟨x, Set.Ico_subset_Icc_self hi⟩
    have hux : u.evalVal x = u.evalVal (P.node i.castSucc) + slope i * (x - P.node i.castSucc) :=
      by linarith
    rw [hux, heval_node i.castSucc, hslope_eq i, htent_eq x]
    by_cases hij : i.val ≤ j.val
    · have hx_le : x ≤ P.crackPoint j := hi.2.le.trans (by
        rw [P.crackPoint_def]
        exact P.strictMono_node.monotone (Fin.le_iff_val_le_val.2 (by simp; omega)))
      have h2 : (i.castSucc : Fin (m + 2)).val ≤ j.val + 1 := by simp; omega
      simp only [hx_le, hij, h2, ↓reduceIte]; ring
    · have hcp_le : P.crackPoint j ≤ x := le_trans (by
        rw [P.crackPoint_def]
        exact P.strictMono_node.monotone (Fin.le_iff_val_le_val.2 (by simp; omega))) hi.1
      have hright : slope 0 * P.node i.castSucc +
          (if (i.castSucc : Fin (m + 2)).val ≤ j.val + 1 then 0
            else P.node i.castSucc - P.crackPoint j) +
          (slope 0 + if i.val ≤ j.val then 0 else 1) * (x - P.node i.castSucc) =
          slope 0 * x + (x - P.crackPoint j) := by
        by_cases heq1 : i.val = j.val + 1
        · have hcp : P.node i.castSucc = P.crackPoint j := by
            rw [P.crackPoint_def]
            exact congrArg P.node (Fin.ext (by simp [Fin.val_castSucc, heq1]))
          simp only [hij, show (i.castSucc : Fin (m + 2)).val ≤ j.val + 1 by simp [heq1],
            ↓reduceIte, hcp]; ring
        · simp only [hij, show ¬ ((i.castSucc : Fin (m + 2)).val ≤ j.val + 1) by simp; omega,
            ↓reduceIte]; ring
      rw [hright]; split_ifs with hx_le
      · rw [le_antisymm hx_le hcp_le]; ring
      · rfl

/-- Shifrin convolution integral `M_j(x; λ) = ∫₀^x (sinh(λ(x - s)) - sin(λ(x - s))) w_j(s) ds`. -/
@[expose] def shifrinM {m : ℕ} (P : CrackPartition m) (j : Fin m) (lam x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, (Real.sinh (lam * (x - s)) - Real.sin (lam * (x - s))) * tentFun P j s

theorem shifrinM_def {m : ℕ} (P : CrackPartition m) (j : Fin m) (lam x : ℝ) :
    shifrinM P j lam x =
      ∫ s in (0 : ℝ)..x,
        (Real.sinh (lam * (x - s)) - Real.sin (lam * (x - s))) * tentFun P j s := rfl

section ConvolutionCalculus
private def intCh (g : ℝ → ℝ) (lam x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.cosh (lam * s) * g s
private def intSh (g : ℝ → ℝ) (lam x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.sinh (lam * s) * g s
private def intC (g : ℝ → ℝ) (lam x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.cos (lam * s) * g s
private def intS (g : ℝ → ℝ) (lam x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.sin (lam * s) * g s
private def kerInt (g : ℝ → ℝ) (lam s₁ s₂ s₃ s₄ x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, (s₁ * Real.cosh (lam * (x - s)) + s₂ * Real.sinh (lam * (x - s)) +
    s₃ * Real.cos (lam * (x - s)) + s₄ * Real.sin (lam * (x - s))) * g s
private theorem kerInt_factor {g : ℝ → ℝ} (hg : Continuous g) (lam s₁ s₂ s₃ s₄ x : ℝ) :
    kerInt g lam s₁ s₂ s₃ s₄ x =
      (s₁ * Real.cosh (lam * x) + s₂ * Real.sinh (lam * x)) * intCh g lam x -
        (s₁ * Real.sinh (lam * x) + s₂ * Real.cosh (lam * x)) * intSh g lam x +
        (s₃ * Real.cos (lam * x) + s₄ * Real.sin (lam * x)) * intC g lam x +
        (s₃ * Real.sin (lam * x) - s₄ * Real.cos (lam * x)) * intS g lam x := by
  have hi : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable (fun s ↦ f (lam * s) * g s)
      volume 0 x := fun hf ↦
    ((hf.comp (continuous_const.mul continuous_id)).mul hg).intervalIntegrable 0 x
  have h1 := hi Real.continuous_cosh; have h2 := hi Real.continuous_sinh
  have h3 := hi Real.continuous_cos; have h4 := hi Real.continuous_sin
  let a := s₁ * Real.cosh (lam * x) + s₂ * Real.sinh (lam * x)
  let b := -(s₁ * Real.sinh (lam * x) + s₂ * Real.cosh (lam * x))
  let c := s₃ * Real.cos (lam * x) + s₄ * Real.sin (lam * x)
  let d := s₃ * Real.sin (lam * x) - s₄ * Real.cos (lam * x)
  have hcomb : (fun s ↦ (s₁ * Real.cosh (lam * (x - s)) + s₂ * Real.sinh (lam * (x - s)) +
      s₃ * Real.cos (lam * (x - s)) + s₄ * Real.sin (lam * (x - s))) * g s) =
      fun s ↦ a * (Real.cosh (lam * s) * g s) + b * (Real.sinh (lam * s) * g s) +
        c * (Real.cos (lam * s) * g s) + d * (Real.sin (lam * s) * g s) := by
    ext s; rw [mul_sub lam x s, Real.cosh_sub, Real.sinh_sub, Real.cos_sub, Real.sin_sub]
    dsimp [a, b, c, d]; ring
  rw [kerInt, hcomb, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · dsimp [a, b, c, d, intCh, intSh, intC, intS]; ring
  · exact h1.const_mul a
  · exact h2.const_mul b
  · exact (h1.const_mul a).add (h2.const_mul b)
  · exact h3.const_mul c
  · exact ((h1.const_mul a).add (h2.const_mul b)).add (h3.const_mul c)
  · exact h4.const_mul d
private theorem hasDerivAt_kerInt {g : ℝ → ℝ} (hg : Continuous g) (lam s₁ s₂ s₃ s₄ x : ℝ) :
    HasDerivAt (kerInt g lam s₁ s₂ s₃ s₄)
      (lam * kerInt g lam s₂ s₁ s₄ (-s₃) x + (s₁ + s₃) * g x) x := by
  rw [show kerInt g lam s₁ s₂ s₃ s₄ = fun y ↦
      (s₁ * Real.cosh (lam * y) + s₂ * Real.sinh (lam * y)) * intCh g lam y -
        (s₁ * Real.sinh (lam * y) + s₂ * Real.cosh (lam * y)) * intSh g lam y +
        (s₃ * Real.cos (lam * y) + s₄ * Real.sin (lam * y)) * intC g lam y +
        (s₃ * Real.sin (lam * y) - s₄ * Real.cos (lam * y)) * intS g lam y from
    funext (kerInt_factor hg lam s₁ s₂ s₃ s₄)]
  have hu : HasDerivAt (fun y ↦ lam * y) lam x := by simpa using (hasDerivAt_id x).const_mul lam
  have hi : ∀ {f : ℝ → ℝ}, Continuous f →
      HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, f (lam * s) * g s) (f (lam * x) * g x) x :=
    fun hf ↦ (((hf.comp (continuous_const.mul continuous_id)).mul
      hg).integral_hasStrictDerivAt 0 x).hasDerivAt
  have d1 :=
    ((hu.cosh.const_mul s₁).fun_add (hu.sinh.const_mul s₂)).fun_mul (hi Real.continuous_cosh)
  have d2 :=
    ((hu.sinh.const_mul s₁).fun_add (hu.cosh.const_mul s₂)).fun_mul (hi Real.continuous_sinh)
  have d3 := ((hu.cos.const_mul s₃).fun_add (hu.sin.const_mul s₄)).fun_mul (hi Real.continuous_cos)
  have d4 := ((hu.sin.const_mul s₃).fun_sub (hu.cos.const_mul s₄)).fun_mul (hi Real.continuous_sin)
  convert (((d1.fun_sub d2).fun_add d3).fun_add d4) using 1
  · rfl
  · rw [kerInt_factor hg lam s₂ s₁ s₄ (-s₃) x]
    dsimp only [intCh, intSh, intC, intS]
    linear_combination -(s₁ * g x) * Real.cosh_sq_sub_sinh_sq (lam * x) -
      (s₃ * g x) * Real.cos_sq_add_sin_sq (lam * x)

end ConvolutionCalculus
private theorem shifrinM_eq_kerInt {m : ℕ} (P : CrackPartition m) (j : Fin m) (lam : ℝ) :
    shifrinM P j lam = kerInt (tentFun P j) lam 0 1 0 (-1) := by
  ext x; simp only [shifrinM_def, kerInt]; congr 1; ext s; ring
private theorem deriv_shifrinM_fn {m : ℕ} (P : CrackPartition m) (j : Fin m) (lam : ℝ) :
    deriv (shifrinM P j lam) = fun x ↦ lam * kerInt (tentFun P j) lam 1 0 (-1) 0 x := by
  ext x
  rw [shifrinM_eq_kerInt, (hasDerivAt_kerInt (continuous_tentFun P j) lam 0 1 0 (-1) x).deriv]
  simp
private theorem iteratedDeriv_two_shifrinM_fn {m : ℕ} (P : CrackPartition m) (j : Fin m) (lam : ℝ) :
    iteratedDeriv 2 (shifrinM P j lam) =
      fun x ↦ lam ^ 2 * kerInt (tentFun P j) lam 0 1 0 1 x := by
  ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_shifrinM_fn]
  have hd := ((hasDerivAt_kerInt (continuous_tentFun P j) lam 1 0 (-1) 0 x).const_mul lam).deriv
  rw [hd]; ring_nf
private theorem iteratedDeriv_three_shifrinM_fn {m : ℕ} (P : CrackPartition m) (j : Fin m)
    (lam : ℝ) :
    iteratedDeriv 3 (shifrinM P j lam) =
      fun x ↦ lam ^ 3 * kerInt (tentFun P j) lam 1 0 1 0 x := by
  ext x; rw [iteratedDeriv_succ, iteratedDeriv_two_shifrinM_fn]
  have hd := ((hasDerivAt_kerInt (continuous_tentFun P j) lam 0 1 0 1 x).const_mul (lam ^ 2)).deriv
  rw [hd]; ring_nf
@[simp] theorem shifrinM_zero {m : ℕ} (P : CrackPartition m) (j : Fin m) (lam : ℝ) :
    shifrinM P j lam 0 = 0 := by rw [shifrinM_def, intervalIntegral.integral_same]
/-- Exact first derivative formula for `shifrinM P j lam`. -/
theorem deriv_shifrinM {m : ℕ} (P : CrackPartition m) (j : Fin m) (lam x : ℝ) :
    deriv (shifrinM P j lam) x =
      lam * ∫ s in (0 : ℝ)..x,
        (Real.cosh (lam * (x - s)) - Real.cos (lam * (x - s))) * tentFun P j s := by
  rw [deriv_shifrinM_fn]; dsimp only [kerInt]; congr 2; ext s; ring
@[simp] theorem deriv_shifrinM_zero {m : ℕ} (P : CrackPartition m) (j : Fin m) (lam : ℝ) :
    deriv (shifrinM P j lam) 0 = 0 := by
  rw [deriv_shifrinM, intervalIntegral.integral_same, mul_zero]
/-- Exact second derivative formula for `shifrinM P j lam`. -/
theorem iteratedDeriv_two_shifrinM {m : ℕ} (P : CrackPartition m) (j : Fin m) (lam x : ℝ) :
    iteratedDeriv 2 (shifrinM P j lam) x =
      lam ^ 2 * ∫ s in (0 : ℝ)..x,
        (Real.sinh (lam * (x - s)) + Real.sin (lam * (x - s))) * tentFun P j s := by
  rw [iteratedDeriv_two_shifrinM_fn]; dsimp only [kerInt]; congr 2; ext s; ring
@[simp] theorem iteratedDeriv_two_shifrinM_zero {m : ℕ} (P : CrackPartition m) (j : Fin m)
    (lam : ℝ) : iteratedDeriv 2 (shifrinM P j lam) 0 = 0 := by
  rw [iteratedDeriv_two_shifrinM, intervalIntegral.integral_same, mul_zero]
/-- Exact third derivative formula for `shifrinM P j lam`. -/
theorem iteratedDeriv_three_shifrinM {m : ℕ} (P : CrackPartition m) (j : Fin m) (lam x : ℝ) :
    iteratedDeriv 3 (shifrinM P j lam) x =
      lam ^ 3 * ∫ s in (0 : ℝ)..x,
        (Real.cosh (lam * (x - s)) + Real.cos (lam * (x - s))) * tentFun P j s := by
  rw [iteratedDeriv_three_shifrinM_fn]; dsimp only [kerInt]; congr 2; ext s; ring
@[simp] theorem iteratedDeriv_three_shifrinM_zero {m : ℕ} (P : CrackPartition m) (j : Fin m)
    (lam : ℝ) : iteratedDeriv 3 (shifrinM P j lam) 0 = 0 := by
  rw [iteratedDeriv_three_shifrinM, intervalIntegral.integral_same, mul_zero]
/-- Fourth derivative ODE identity for `shifrinM P j lam`:
`M_j''''(x; λ) = 2 λ³ w_j(x) + λ⁴ M_j(x; λ)`. -/
theorem iteratedDeriv_four_shifrinM {m : ℕ} (P : CrackPartition m) (j : Fin m) (lam x : ℝ) :
    iteratedDeriv 4 (shifrinM P j lam) x =
      2 * lam ^ 3 * tentFun P j x + lam ^ 4 * shifrinM P j lam x := by
  rw [iteratedDeriv_succ, iteratedDeriv_three_shifrinM_fn]
  have hd := ((hasDerivAt_kerInt (continuous_tentFun P j) lam 1 0 1 0 x).const_mul (lam ^ 3)).deriv
  rw [hd, shifrinM_eq_kerInt]; ring

/-- `shifrinM P j lam` is `C⁴` on `ℝ`. -/
theorem contDiff_shifrinM {m : ℕ} (P : CrackPartition m) (j : Fin m) (lam : ℝ) :
    ContDiff ℝ 4 (shifrinM P j lam) := by
  have hg := continuous_tentFun P j
  have hd0 : Differentiable ℝ (iteratedDeriv 0 (shifrinM P j lam)) := fun x ↦ by
    rw [iteratedDeriv_zero, shifrinM_eq_kerInt]
    exact (hasDerivAt_kerInt hg lam 0 1 0 (-1) x).differentiableAt
  have hd1 : Differentiable ℝ (iteratedDeriv 1 (shifrinM P j lam)) := fun x ↦ by
    rw [iteratedDeriv_one, deriv_shifrinM_fn]
    exact ((hasDerivAt_kerInt hg lam 1 0 (-1) 0 x).const_mul lam).differentiableAt
  have hd2 : Differentiable ℝ (iteratedDeriv 2 (shifrinM P j lam)) := fun x ↦ by
    rw [iteratedDeriv_two_shifrinM_fn]
    exact ((hasDerivAt_kerInt hg lam 0 1 0 1 x).const_mul (lam ^ 2)).differentiableAt
  have hd3 : Differentiable ℝ (iteratedDeriv 3 (shifrinM P j lam)) := fun x ↦ by
    rw [iteratedDeriv_three_shifrinM_fn]
    exact ((hasDerivAt_kerInt hg lam 1 0 1 0 x).const_mul (lam ^ 3)).differentiableAt
  have hc4 : Continuous (iteratedDeriv 4 (shifrinM P j lam)) := by
    rw [show iteratedDeriv 4 (shifrinM P j lam) =
        fun x ↦ 2 * lam ^ 3 * tentFun P j x + lam ^ 4 * shifrinM P j lam x from
      funext (iteratedDeriv_four_shifrinM P j lam)]
    exact (continuous_const.mul hg).add (continuous_const.mul (by simpa using hd0.continuous))
  rw [show (4 : ℕ∞ω) = ((4 : ℕ) : ℕ∞ω) from rfl, contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · interval_cases k <;> [exact hd0.continuous; exact hd1.continuous; exact hd2.continuous;
      exact hd3.continuous; exact hc4]
  · interval_cases k <;> assumption

/-- Particular Shifrin convolution solution `(φ_s)_p(x; λ) = (λ/2) ∑_j Δ_j M_j(x; λ)`. -/
@[expose] def shifrinParticular {m : ℕ} (P : CrackPartition m) (lam : ℝ) (delta : Fin m → ℝ)
    (x : ℝ) : ℝ :=
  (lam / 2) * ∑ j : Fin m, delta j * shifrinM P j lam x

theorem shifrinParticular_def {m : ℕ} (P : CrackPartition m) (lam : ℝ) (delta : Fin m → ℝ)
    (x : ℝ) :
    shifrinParticular P lam delta x = (lam / 2) * ∑ j : Fin m, delta j * shifrinM P j lam x := rfl
@[simp] theorem shifrinParticular_zero {m : ℕ} (P : CrackPartition m) (lam : ℝ)
    (delta : Fin m → ℝ) : shifrinParticular P lam delta 0 = 0 := by simp [shifrinParticular]

theorem contDiff_shifrinParticular {m : ℕ} (P : CrackPartition m) (lam : ℝ) (delta : Fin m → ℝ) :
    ContDiff ℝ 4 (shifrinParticular P lam delta) := by
  unfold shifrinParticular
  exact contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_shifrinM P j lam))

theorem iteratedDeriv_shifrinParticular {m : ℕ} (P : CrackPartition m) (lam : ℝ)
    (delta : Fin m → ℝ) {k : ℕ} (hk : k ≤ 4) (x : ℝ) :
    iteratedDeriv k (shifrinParticular P lam delta) x =
      (lam / 2) * ∑ j : Fin m, delta j * iteratedDeriv k (shifrinM P j lam) x := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      ContDiffAt ℝ k (fun y ↦ delta j * shifrinM P j lam y) x := fun j _ ↦
    contDiffAt_const.mul (((contDiff_shifrinM P j lam).of_le (mod_cast hk)).contDiffAt)
  change iteratedDeriv k (fun y ↦ (lam / 2) * ∑ j : Fin m, delta j * shifrinM P j lam y) x = _
  rw [iteratedDeriv_const_mul (lam / 2) (ContDiffAt.sum hterm), iteratedDeriv_fun_sum hterm]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact iteratedDeriv_const_mul (delta j)
    (((contDiff_shifrinM P j lam).of_le (mod_cast hk)).contDiffAt)
@[simp] theorem iteratedDeriv_two_shifrinParticular_zero {m : ℕ} (P : CrackPartition m) (lam : ℝ)
    (delta : Fin m → ℝ) : iteratedDeriv 2 (shifrinParticular P lam delta) 0 = 0 := by
  rw [iteratedDeriv_shifrinParticular P lam delta (by omega) 0]; simp

/-- Fourth derivative ODE for `shifrinParticular`. -/
theorem iteratedDeriv_four_shifrinParticular {m : ℕ} (P : CrackPartition m) (lam : ℝ)
    (delta : Fin m → ℝ) (x : ℝ) :
    iteratedDeriv 4 (shifrinParticular P lam delta) x =
      lam ^ 4 * shifrinParticular P lam delta x +
        lam ^ 4 * ∑ j : Fin m, delta j * tentFun P j x := by
  rw [iteratedDeriv_shifrinParticular P lam delta le_rfl x, shifrinParticular_def]
  simp_rw [iteratedDeriv_four_shifrinM, mul_add, Finset.sum_add_distrib]
  simp only [mul_add, Finset.mul_sum]; rw [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Complete smooth part `φ_s(x; λ) = (φ_s)_c(x; λ) + (φ_s)_p(x; λ)`. -/
@[expose] def shifrinSmoothSol {m : ℕ} (P : CrackPartition m) (lam : ℝ) (delta : Fin m → ℝ)
    (coeff : Fin 4 → ℝ) (x : ℝ) : ℝ :=
  shifrinComplementary lam coeff x + shifrinParticular P lam delta x

theorem shifrinSmoothSol_def {m : ℕ} (P : CrackPartition m) (lam : ℝ) (delta : Fin m → ℝ)
    (coeff : Fin 4 → ℝ) (x : ℝ) :
    shifrinSmoothSol P lam delta coeff x =
      shifrinComplementary lam coeff x + shifrinParticular P lam delta x := rfl

theorem contDiff_shifrinSmoothSol {m : ℕ} (P : CrackPartition m) (lam : ℝ) (delta : Fin m → ℝ)
    (coeff : Fin 4 → ℝ) : ContDiff ℝ 4 (shifrinSmoothSol P lam delta coeff) :=
  ((contDiff_shifrinComplementary lam coeff).of_le (by simp)).add
    (contDiff_shifrinParticular P lam delta)

/-- Nonhomogeneous fourth-order ODE satisfied by `shifrinSmoothSol`:
`φ_s''''(x) = λ⁴ φ_s(x) + λ⁴ ∑_j Δ_j w_j(x)`. -/
theorem iteratedDeriv_four_shifrinSmoothSol {m : ℕ} (P : CrackPartition m) (lam : ℝ)
    (delta : Fin m → ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    iteratedDeriv 4 (shifrinSmoothSol P lam delta coeff) x =
      lam ^ 4 * shifrinSmoothSol P lam delta coeff x +
        lam ^ 4 * ∑ j : Fin m, delta j * tentFun P j x := by
  have hc := ((contDiff_shifrinComplementary lam coeff).of_le (by simp)).contDiffAt
    (n := 4) (x := x)
  have hp := (contDiff_shifrinParticular P lam delta).contDiffAt (x := x)
  rw [show shifrinSmoothSol P lam delta coeff =
      shifrinComplementary lam coeff + shifrinParticular P lam delta from rfl,
    iteratedDeriv_add hc hp, iteratedDeriv_four_shifrinComplementary,
    iteratedDeriv_four_shifrinParticular]
  simp only [Pi.add_apply]; ring

/-- **Completeness and uniqueness of the Modified Shifrin smooth representation**: for `0 < lam`,
every `C⁴` solution `φ_s` of the nonhomogeneous fourth-order ODE on
`[0, π]` equals `shifrinSmoothSol P lam delta coeff` on `[0, π]` for a unique
`coeff : Fin 4 → ℝ`. -/
theorem existsUnique_shifrinSmoothSol_of_ode {m : ℕ} (P : CrackPartition m) {lam : ℝ}
    (hlam : 0 < lam) (delta : Fin m → ℝ) {phiS : ℝ → ℝ}
    (hphi : ContDiffOn ℝ 4 phiS (Set.Icc 0 Real.pi))
    (hode : ∀ x ∈ Set.Icc 0 Real.pi,
      iteratedDerivWithin 4 phiS (Set.Icc 0 Real.pi) x =
        lam ^ 4 * phiS x + lam ^ 4 * ∑ j : Fin m, delta j * tentFun P j x) :
    ∃! coeff : Fin 4 → ℝ, ∀ x ∈ Set.Icc 0 Real.pi,
      phiS x = shifrinSmoothSol P lam delta coeff x := by
  let s : Set ℝ := Set.Icc 0 Real.pi
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc Real.pi_pos
  let psi : ℝ → ℝ := fun x ↦ phiS x - shifrinParticular P lam delta x
  have hp_cd : ContDiffOn ℝ 4 (shifrinParticular P lam delta) s :=
    (contDiff_shifrinParticular P lam delta).contDiffOn
  have hpsi_cd : ContDiffOn ℝ 4 psi s := hphi.sub hp_cd
  have hpsi_ode : ∀ x ∈ s, iteratedDerivWithin 4 psi s x = lam ^ 4 * psi x := fun x hx ↦ by
    have hsub := iteratedDerivWithin_sub hx hs (hphi x hx) (hp_cd x hx)
    have hpeq : iteratedDerivWithin 4 (shifrinParticular P lam delta) s x =
        iteratedDeriv 4 (shifrinParticular P lam delta) x :=
      iteratedDerivWithin_eq_iteratedDeriv hs (contDiff_shifrinParticular P lam delta).contDiffAt hx
    change iteratedDerivWithin 4 (phiS - shifrinParticular P lam delta) s x = _ at hsub
    rw [show psi = phiS - shifrinParticular P lam delta from rfl, hsub, hode x hx, hpeq,
      iteratedDeriv_four_shifrinParticular]; dsimp [psi]; ring
  obtain ⟨c0, hc0, huniq⟩ := existsUnique_shifrinComplementary_of_ode hlam hpsi_cd hpsi_ode
  refine ⟨c0, fun x hx ↦ ?_, fun c' hc' ↦ huniq c' fun x hx ↦ ?_⟩
  · have h := hc0 x hx; dsimp [psi] at h; rw [shifrinSmoothSol_def]; linarith
  · have h := hc' x hx; rw [shifrinSmoothSol_def] at h; dsimp [psi]; linarith

/-- Basis of `m + 4` smooth functions `{(λ/2) M_i(·; λ)}_{i=1}^m ∪ {cos(λ·), sin(λ·), cosh(λ·),
sinh(λ·)}` spanning `shifrinSmoothSol`. -/
@[expose] def shifrinBasis {m : ℕ} (P : CrackPartition m) (lam : ℝ) : Fin m ⊕ Fin 4 → ℝ → ℝ
  | Sum.inl i => fun x ↦ (lam / 2) * shifrinM P i lam x
  | Sum.inr 0 => fun x ↦ Real.cos (lam * x)
  | Sum.inr 1 => fun x ↦ Real.sin (lam * x)
  | Sum.inr 2 => fun x ↦ Real.cosh (lam * x)
  | Sum.inr 3 => fun x ↦ Real.sinh (lam * x)
private theorem contDiff_shifrinBasis {m : ℕ} (P : CrackPartition m) (lam : ℝ)
    (k : Fin m ⊕ Fin 4) : ContDiff ℝ 4 (shifrinBasis P lam k) := by
  rcases k with i | r
  · exact contDiff_const.mul (contDiff_shifrinM P i lam)
  · fin_cases r
    · exact (Real.contDiff_cos (n := 4)).comp (contDiff_const.mul contDiff_id)
    · exact (Real.contDiff_sin (n := 4)).comp (contDiff_const.mul contDiff_id)
    · exact (Real.contDiff_cosh (n := 4)).comp (contDiff_const.mul contDiff_id)
    · exact (Real.contDiff_sinh (n := 4)).comp (contDiff_const.mul contDiff_id)
private theorem shifrinSmoothSol_eq_sum_shifrinBasis {m : ℕ} (P : CrackPartition m) (lam : ℝ)
    (delta : Fin m → ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    shifrinSmoothSol P lam delta coeff x =
      ∑ k : Fin m ⊕ Fin 4, Sum.elim delta coeff k * shifrinBasis P lam k x := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_four]
  simp only [Sum.elim_inl, Sum.elim_inr, shifrinBasis, shifrinSmoothSol_def,
    shifrinComplementary_def, shifrinParticular_def, Finset.mul_sum]
  ring_nf
private theorem iteratedDeriv_two_shifrinSmoothSol_eq_sum {m : ℕ} (P : CrackPartition m) (lam : ℝ)
    (delta : Fin m → ℝ) (coeff : Fin 4 → ℝ) (x : ℝ) :
    iteratedDeriv 2 (shifrinSmoothSol P lam delta coeff) x =
      ∑ k : Fin m ⊕ Fin 4,
        Sum.elim delta coeff k * iteratedDeriv 2 (shifrinBasis P lam k) x := by
  have hfun : shifrinSmoothSol P lam delta coeff =
      fun y ↦ ∑ k : Fin m ⊕ Fin 4, Sum.elim delta coeff k * shifrinBasis P lam k y :=
    funext (shifrinSmoothSol_eq_sum_shifrinBasis P lam delta coeff)
  have hcd : ∀ k ∈ (Finset.univ : Finset (Fin m ⊕ Fin 4)),
      ContDiffAt ℝ 2 (fun y ↦ Sum.elim delta coeff k * shifrinBasis P lam k y) x := fun k _ ↦
    contDiffAt_const.mul (((contDiff_shifrinBasis P lam k).of_le (by norm_num)).contDiffAt)
  rw [hfun, iteratedDeriv_fun_sum hcd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact iteratedDeriv_const_mul (Sum.elim delta coeff k)
    (((contDiff_shifrinBasis P lam k).of_le (by norm_num)).contDiffAt)

/-- Explicit `(m + 4) × (m + 4)` Modified Shifrin linear system matrix `U(λ)` encoding the `m`
crack jump equations and the `4` hinged boundary equations. -/
@[expose] def shifrinMatrix {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ) :
    Matrix (Fin m ⊕ Fin 4) (Fin m ⊕ Fin 4) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl j =>
      (if c = Sum.inl j then 1 else 0) -
        θ j * iteratedDeriv 2 (shifrinBasis P lam c) (P.crackPoint j)
    | Sum.inr 0 => shifrinBasis P lam c 0
    | Sum.inr 1 => iteratedDeriv 2 (shifrinBasis P lam c) 0
    | Sum.inr 2 => shifrinBasis P lam c Real.pi
    | Sum.inr 3 => iteratedDeriv 2 (shifrinBasis P lam c) Real.pi

/-- Explicit simplification at `x = 0`: `φ_s(0; λ) = A + C`. -/
@[simp] theorem shifrinSmoothSol_zero_eq {m : ℕ} (P : CrackPartition m) (lam : ℝ)
    (delta : Fin m → ℝ) (coeff : Fin 4 → ℝ) :
    shifrinSmoothSol P lam delta coeff 0 = coeff 0 + coeff 2 := by
  simp [shifrinSmoothSol, shifrinComplementary]

/-- Explicit simplification of the second derivative at `x = 0`: `φ_s''(0; λ) = -λ² A + λ² C`. -/
@[simp] theorem iteratedDeriv_two_shifrinSmoothSol_zero_eq {m : ℕ} (P : CrackPartition m)
    (lam : ℝ) (delta : Fin m → ℝ) (coeff : Fin 4 → ℝ) :
    iteratedDeriv 2 (shifrinSmoothSol P lam delta coeff) 0 =
      -lam ^ 2 * coeff 0 + lam ^ 2 * coeff 2 := by
  have hc : ContDiffAt ℝ 2 (shifrinComplementary lam coeff) 0 :=
    ((contDiff_shifrinComplementary lam coeff).of_le (by simp)).contDiffAt (n := 2) (x := 0)
  have hp : ContDiffAt ℝ 2 (shifrinParticular P lam delta) 0 :=
    ((contDiff_shifrinParticular P lam delta).of_le (by norm_num)).contDiffAt
  change iteratedDeriv 2 (shifrinComplementary lam coeff + shifrinParticular P lam delta) 0 = _
  rw [iteratedDeriv_add hc hp, iteratedDeriv_two_shifrinComplementary,
    iteratedDeriv_two_shifrinParticular_zero]
  simp; ring

/-- Equivalence between `U(λ) [Δ, A, B, C, D]^T = 0` and the `m` crack jump equations
together with the `4` hinged boundary equations. -/
theorem shifrinMatrix_mulVec_eq_zero_iff {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (lam : ℝ) (delta : Fin m → ℝ) (coeff : Fin 4 → ℝ) :
    (shifrinMatrix P θ lam).mulVec (Sum.elim delta coeff) = 0 ↔
      (∀ j : Fin m,
        delta j - θ j * iteratedDeriv 2 (shifrinSmoothSol P lam delta coeff) (P.crackPoint j) =
          0) ∧
        shifrinSmoothSol P lam delta coeff 0 = 0 ∧
        iteratedDeriv 2 (shifrinSmoothSol P lam delta coeff) 0 = 0 ∧
        shifrinSmoothSol P lam delta coeff Real.pi = 0 ∧
        iteratedDeriv 2 (shifrinSmoothSol P lam delta coeff) Real.pi = 0 := by
  have hmul : ∀ r : Fin m ⊕ Fin 4,
      (shifrinMatrix P θ lam).mulVec (Sum.elim delta coeff) r =
        ∑ c : Fin m ⊕ Fin 4, shifrinMatrix P θ lam r c * Sum.elim delta coeff c := fun _ ↦ rfl
  have hrow_inl : ∀ j : Fin m,
      (shifrinMatrix P θ lam).mulVec (Sum.elim delta coeff) (Sum.inl j) =
        delta j - θ j * iteratedDeriv 2 (shifrinSmoothSol P lam delta coeff) (P.crackPoint j) := by
    intro j; rw [hmul]
    simp only [shifrinMatrix, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Sum.elim_inl]
    have hmul2 : (∑ x : Fin m ⊕ Fin 4,
        θ j * iteratedDeriv 2 (shifrinBasis P lam x) (P.crackPoint j) * Sum.elim delta coeff x) =
        θ j * iteratedDeriv 2 (shifrinSmoothSol P lam delta coeff) (P.crackPoint j) := by
      rw [iteratedDeriv_two_shifrinSmoothSol_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_; ring
    rw [hmul2]
  have hval : ∀ (r : Fin 4) (x : ℝ),
      (∀ c, shifrinMatrix P θ lam (Sum.inr r) c = shifrinBasis P lam c x) →
      (shifrinMatrix P θ lam).mulVec (Sum.elim delta coeff) (Sum.inr r) =
        shifrinSmoothSol P lam delta coeff x := fun r x hr ↦ by
    rw [hmul, shifrinSmoothSol_eq_sum_shifrinBasis]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [hr c]; ring
  have hd2 : ∀ (r : Fin 4) (x : ℝ),
      (∀ c, shifrinMatrix P θ lam (Sum.inr r) c = iteratedDeriv 2 (shifrinBasis P lam c) x) →
      (shifrinMatrix P θ lam).mulVec (Sum.elim delta coeff) (Sum.inr r) =
        iteratedDeriv 2 (shifrinSmoothSol P lam delta coeff) x := fun r x hr ↦ by
    rw [hmul, iteratedDeriv_two_shifrinSmoothSol_eq_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [hr c]; ring
  have hrow_0 := hval 0 0 fun c ↦ by rw [shifrinMatrix, Matrix.of_apply]
  have hrow_1 := hd2 1 0 fun c ↦ by rw [shifrinMatrix, Matrix.of_apply]
  have hrow_2 := hval 2 Real.pi fun c ↦ by rw [shifrinMatrix, Matrix.of_apply]
  have hrow_3 := hd2 3 Real.pi fun c ↦ by rw [shifrinMatrix, Matrix.of_apply]
  rw [funext_iff, Sum.forall, forall_fin_four]
  simp only [Pi.zero_apply, hrow_inl, hrow_0, hrow_1, hrow_2, hrow_3]

/-- Determinant criterion: `det(U(λ)) = 0` if and only if `U(λ) x = 0` admits a
nonzero solution `x : Fin m ⊕ Fin 4 → ℝ`. -/
theorem shifrinMatrix_det_eq_zero_iff {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (lam : ℝ) :
    (shifrinMatrix P θ lam).det = 0 ↔
      ∃ x : Fin m ⊕ Fin 4 → ℝ, x ≠ 0 ∧ (shifrinMatrix P θ lam).mulVec x = 0 := by
  simpa only [ne_eq, exists_prop] using (Matrix.exists_mulVec_eq_zero_iff
    (M := shifrinMatrix P θ lam)).symm

end ShifrinMethod

/-! ### Section 4: Natural Beam Frequencies and Rotational Spring Flexibilities -/

section PhysicalScaling

/-- Characteristic time scale `ω₀ = (π / L)² √(E I / (ρ A))`. -/
@[expose] def beamTimeScale (L E I rho A : ℝ) : ℝ :=
  (Real.pi / L) ^ 2 * Real.sqrt (E * I / (rho * A))

theorem beamTimeScale_def (L E I rho A : ℝ) :
    beamTimeScale L E I rho A = (Real.pi / L) ^ 2 * Real.sqrt (E * I / (rho * A)) := rfl
theorem beamTimeScale_pos {L E I rho A : ℝ} (hL : 0 < L) (hE : 0 < E) (hI : 0 < I)
    (hrho : 0 < rho) (hA : 0 < A) : 0 < beamTimeScale L E I rho A := by
  rw [beamTimeScale_def]; exact mul_pos (pow_pos (div_pos Real.pi_pos hL) 2)
    (Real.sqrt_pos.2 (div_pos (mul_pos hE hI) (mul_pos hrho hA)))
/-- Cross-sectional radius of gyration `r = √(I / A)`. -/
@[expose] def radiusOfGyration (I A : ℝ) : ℝ := Real.sqrt (I / A)
theorem radiusOfGyration_def (I A : ℝ) : radiusOfGyration I A = Real.sqrt (I / A) := rfl
theorem radiusOfGyration_pos {I A : ℝ} (hI : 0 < I) (hA : 0 < A) : 0 < radiusOfGyration I A :=
  Real.sqrt_pos.2 (div_pos hI hA)
/-- Natural beam frequency `ω = λ² (π / L)² √(E I / (ρ A))`. -/
@[expose] def naturalBeamFrequency (L E I rho A lam : ℝ) : ℝ :=
  lam ^ 2 * (Real.pi / L) ^ 2 * Real.sqrt (E * I / (rho * A))
theorem naturalBeamFrequency_def (L E I rho A lam : ℝ) :
    naturalBeamFrequency L E I rho A lam =
      lam ^ 2 * (Real.pi / L) ^ 2 * Real.sqrt (E * I / (rho * A)) := rfl
private theorem iteratedDeriv_comp_const_mul_at (c : ℝ) :
    ∀ (n : ℕ) (f : ℝ → ℝ) (x : ℝ), ContDiffAt ℝ n f (c * x) →
      iteratedDeriv n (fun z ↦ f (c * z)) x = c ^ n * iteratedDeriv n f (c * x) := by
  intro n; induction n with
  | zero => intro f x _; simp
  | succ n ih =>
    intro f x hf
    have hcont : ContinuousAt (fun z : ℝ ↦ c * z) x :=
      (continuous_const.mul continuous_id).continuousAt
    have hmem : ∀ᶠ y in 𝓝 (c * x), ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f y :=
      hf.eventually (by simp)
    have hev : (fun y ↦ iteratedDeriv n (fun z ↦ f (c * z)) y) =ᶠ[𝓝 x]
        fun y ↦ c ^ n * iteratedDeriv n f (c * y) := by
      filter_upwards [hcont.preimage_mem_nhds hmem] with y hy
      change ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f (c * y) at hy
      exact ih f y (hy.of_le (by norm_cast; omega))
    have hd_it : DifferentiableAt ℝ (iteratedDeriv n f) (c * x) := by
      obtain ⟨u, hu_open, hx_u, hu_cd⟩ :=
        (hf : ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) f (c * x)).contDiffOn' le_rfl (by simp)
      have hu_cd' : ContDiffOn ℝ (n + 1 : ℕ) f u := by simpa using hu_cd
      have hda := ((hu_cd'.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr n.lt_succ_self)
        hu_open.uniqueDiffOn) (c * x) hx_u).differentiableAt (hu_open.mem_nhds hx_u)
      refine hda.congr_of_eventuallyEq ?_
      filter_upwards [hu_open.mem_nhds hx_u] with y hy
      exact (iteratedDerivWithin_of_isOpen hu_open hy).symm
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ]
    have hlin : HasDerivAt (fun y ↦ c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
    have hcomp : HasDerivAt (fun y ↦ iteratedDeriv n f (c * y))
        (deriv (iteratedDeriv n f) (c * x) * c) x := hd_it.hasDerivAt.comp x hlin
    rw [(hcomp.const_mul (c ^ n)).deriv]; ring

/-- **Physical-to-nondimensional ODE rescaling**:
under `v(x) = r v_n(π x / L)`, the dimensional equation `E I v''''(x) = ω² ρ A v(x)` is
equivalent to `v_n''''(π x / L) = ω² (L / π)⁴ (ρ A / (E I)) v_n(π x / L)`. -/
theorem physical_ode_iff_nondim_ode {L E I rho A omega x : ℝ} (hL : 0 < L) (hE : 0 < E)
    (hI : 0 < I) (hrho : 0 < rho) (hA : 0 < A) {vn : ℝ → ℝ}
    (hvn : ContDiffAt ℝ 4 vn (Real.pi * x / L)) :
    E * I * iteratedDeriv 4 (fun y ↦ radiusOfGyration I A * vn (Real.pi * y / L)) x =
        omega ^ 2 * rho * A * (radiusOfGyration I A * vn (Real.pi * x / L)) ↔
      iteratedDeriv 4 vn (Real.pi * x / L) =
        (omega ^ 2 * (L / Real.pi) ^ 4 * (rho * A / (E * I))) * vn (Real.pi * x / L) := by
  have hr : 0 < radiusOfGyration I A := radiusOfGyration_pos hI hA
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hL0 : L ≠ 0 := hL.ne'; have hE0 : E ≠ 0 := hE.ne'; have hI0 : I ≠ 0 := hI.ne'
  have hvn' : ContDiffAt ℝ 4 vn ((Real.pi / L) * x) := by
    rwa [show (Real.pi / L) * x = Real.pi * x / L by ring]
  have hmul : (fun y ↦ vn (Real.pi * y / L)) = fun y ↦ vn ((Real.pi / L) * y) := by ext y; ring_nf
  have hit : iteratedDeriv 4 (fun y ↦ radiusOfGyration I A * vn (Real.pi * y / L)) x =
      radiusOfGyration I A * (Real.pi / L) ^ 4 * iteratedDeriv 4 vn (Real.pi * x / L) := by
    rw [iteratedDeriv_const_mul _ (hmul ▸ hvn'.comp x (contDiffAt_const.mul contDiffAt_id)), hmul,
      iteratedDeriv_comp_const_mul_at (Real.pi / L) 4 vn x hvn',
      show (Real.pi / L) * x = Real.pi * x / L by ring]; ring
  rw [hit]
  have hpos_lhs : 0 < E * I * radiusOfGyration I A * (Real.pi / L) ^ 4 := by positivity
  constructor
  · intro h; refine mul_left_cancel₀ hpos_lhs.ne' ?_
    calc (E * I * radiusOfGyration I A * (Real.pi / L) ^ 4) *
          iteratedDeriv 4 vn (Real.pi * x / L)
        = E * I * (radiusOfGyration I A * (Real.pi / L) ^ 4 *
            iteratedDeriv 4 vn (Real.pi * x / L)) := by ring
      _ = omega ^ 2 * rho * A * (radiusOfGyration I A * vn (Real.pi * x / L)) := h
      _ = _ := by field_simp
  · intro h; rw [h]; field_simp

/-- **Natural beam frequency equivalence**:
when `ω = naturalBeamFrequency L E I rho A λ`, the physical 4th-order ODE
`E I v''''(x) = ω² ρ A v(x)` is equivalent to `v_n''''(π x / L) = λ⁴ v_n(π x / L)`. -/
theorem physical_ode_iff_nondim_ode_of_naturalBeamFrequency {L E I rho A lam x : ℝ}
    (hL : 0 < L) (hE : 0 < E) (hI : 0 < I) (hrho : 0 < rho) (hA : 0 < A) {vn : ℝ → ℝ}
    (hvn : ContDiffAt ℝ 4 vn (Real.pi * x / L)) :
    let v := fun y ↦ radiusOfGyration I A * vn (Real.pi * y / L)
    let omega := naturalBeamFrequency L E I rho A lam
    E * I * iteratedDeriv 4 v x = omega ^ 2 * rho * A * v x ↔
      iteratedDeriv 4 vn (Real.pi * x / L) = lam ^ 4 * vn (Real.pi * x / L) := by
  intro v omega; dsimp only [v]; rw [physical_ode_iff_nondim_ode hL hE hI hrho hA hvn]
  have hsq : omega ^ 2 = lam ^ 4 * (Real.pi / L) ^ 4 * (E * I / (rho * A)) := by
    dsimp [omega, naturalBeamFrequency]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hpi := Real.pi_ne_zero; have hL0 := hL.ne'; have hE0 := hE.ne'
  have hI0 := hI.ne'; have hrho0 := hrho.ne'; have hA0 := hA.ne'
  rw [show omega ^ 2 * (L / Real.pi) ^ 4 * (rho * A / (E * I)) = lam ^ 4 by rw [hsq]; field_simp]

/-- **Natural beam frequency equivalence on `(0, L)`**:
for a `C⁴` nondimensional mode `v_n` on `(0, π)`, `v(x) = r v_n(π x / L)` satisfies
`E I v''''(x) = ω² ρ A v(x)` on `(0, L)` iff `v_n'''' = λ⁴ v_n` on `(0, π)`. -/
theorem physical_ode_on_Ioo_iff_nondim_ode {L E I rho A lam : ℝ} (hL : 0 < L) (hE : 0 < E)
    (hI : 0 < I) (hrho : 0 < rho) (hA : 0 < A) {vn : ℝ → ℝ}
    (hvn : ContDiffOn ℝ 4 vn (Set.Ioo 0 Real.pi)) :
    let v := fun y ↦ radiusOfGyration I A * vn (Real.pi * y / L)
    let omega := naturalBeamFrequency L E I rho A lam
    (∀ x ∈ Set.Ioo 0 L, E * I * iteratedDeriv 4 v x = omega ^ 2 * rho * A * v x) ↔
      (∀ y ∈ Set.Ioo 0 Real.pi, iteratedDeriv 4 vn y = lam ^ 4 * vn y) := by
  intro v omega
  have hmem : ∀ x ∈ Set.Ioo 0 L, Real.pi * x / L ∈ Set.Ioo 0 Real.pi := fun x hx ↦
    ⟨div_pos (mul_pos Real.pi_pos hx.1) hL,
      (div_lt_iff₀ hL).2 (mul_lt_mul_of_pos_left hx.2 Real.pi_pos)⟩
  constructor
  · intro h y hy
    let x := L * y / Real.pi
    have hx : x ∈ Set.Ioo 0 L :=
      ⟨div_pos (mul_pos hL hy.1) Real.pi_pos,
        (div_lt_iff₀ Real.pi_pos).2 (by simpa [mul_comm] using mul_lt_mul_of_pos_left hy.2 hL)⟩
    have hxy : Real.pi * x / L = y := by
      dsimp [x]; field_simp [Real.pi_ne_zero, hL.ne']
    have hvn_at : ContDiffAt ℝ 4 vn (Real.pi * x / L) := by
      rw [hxy]; exact hvn.contDiffAt (isOpen_Ioo.mem_nhds hy)
    have heq := (physical_ode_iff_nondim_ode_of_naturalBeamFrequency hL hE hI hrho hA hvn_at).1
      (h x hx)
    rwa [hxy] at heq
  · intro h y hy
    have hyn := hmem y hy
    exact (physical_ode_iff_nondim_ode_of_naturalBeamFrequency hL hE hI hrho hA
      (hvn.contDiffAt (isOpen_Ioo.mem_nhds hyn))).2 (h _ hyn)

/-- Rotational spring flexibility `θ = E I / k`. -/
@[expose] def springFlexibility (E I k : ℝ) : ℝ := E * I / k
theorem springFlexibility_def (E I k : ℝ) : springFlexibility E I k = E * I / k := rfl
theorem springFlexibility_pos {E I k : ℝ} (hE : 0 < E) (hI : 0 < I) (hk : 0 < k) :
    0 < springFlexibility E I k := div_pos (mul_pos hE hI) hk
/-- Torque-rotation relation `E I v'' = k J[v'] ↔ J[v'] = θ v''`. -/
theorem torque_rotation_iff_flexibility {E I k v2 j1 : ℝ} (hk : k ≠ 0) :
    E * I * v2 = k * j1 ↔ j1 = springFlexibility E I k * v2 := by
  rw [springFlexibility_def]
  exact ⟨fun h ↦ mul_left_cancel₀ hk (by calc k * j1 = E * I * v2 := h.symm
      _ = k * (E * I / k * v2) := by field_simp), fun h ↦ by rw [h]; field_simp⟩
/-- Double-sided rectangular crack flexibility `θ(H, μ̂)`. -/
@[expose] def doubleSidedFlexibility (H muHat : ℝ) : ℝ :=
  6 * Real.pi * H * muHat ^ 2 *
    ((535 : ℝ) / 1000 - (929 / 1000) * muHat + (3500 / 1000) * muHat ^ 2 -
      (3181 / 1000) * muHat ^ 3 + (5793 / 1000) * muHat ^ 4)
theorem doubleSidedFlexibility_def (H muHat : ℝ) :
    doubleSidedFlexibility H muHat =
      6 * Real.pi * H * muHat ^ 2 *
        ((535 : ℝ) / 1000 - (929 / 1000) * muHat + (3500 / 1000) * muHat ^ 2 -
          (3181 / 1000) * muHat ^ 3 + (5793 / 1000) * muHat ^ 4) := rfl
@[simp] theorem doubleSidedFlexibility_zero (H : ℝ) : doubleSidedFlexibility H 0 = 0 := by
  simp [doubleSidedFlexibility]
/-- Double-sided flexibility is strictly positive for `0 < H` and `μ̂ ≠ 0`. -/
theorem doubleSidedFlexibility_pos {H muHat : ℝ} (hH : 0 < H) (hmu : muHat ≠ 0) :
    0 < doubleSidedFlexibility H muHat := by
  rw [doubleSidedFlexibility_def]
  refine mul_pos (mul_pos (by positivity) (sq_pos_of_ne_zero hmu)) ?_
  nlinarith [sq_nonneg (muHat - 929 / 900), sq_nonneg (muHat * (muHat - 3181 / 11586))]
/-- Single-sided rectangular crack flexibility `θ(H, μ̂)`. -/
@[expose] def singleSidedFlexibility (H muHat : ℝ) : ℝ :=
  6 * Real.pi * H * muHat ^ 2 *
    ((6384 : ℝ) / 10000 - (1035 / 1000) * muHat + (37201 / 10000) * muHat ^ 2 -
      (51773 / 10000) * muHat ^ 3 + (7553 / 1000) * muHat ^ 4 - (7332 / 1000) * muHat ^ 5)
theorem singleSidedFlexibility_def (H muHat : ℝ) :
    singleSidedFlexibility H muHat =
      6 * Real.pi * H * muHat ^ 2 *
        ((6384 : ℝ) / 10000 - (1035 / 1000) * muHat + (37201 / 10000) * muHat ^ 2 -
          (51773 / 10000) * muHat ^ 3 + (7553 / 1000) * muHat ^ 4 -
          (7332 / 1000) * muHat ^ 5) := rfl
@[simp] theorem singleSidedFlexibility_zero (H : ℝ) : singleSidedFlexibility H 0 = 0 := by
  simp [singleSidedFlexibility]
/-- Single-sided flexibility is strictly positive for `0 < H` and `0 < μ̂ ≤ 4 / 5`. -/
theorem singleSidedFlexibility_pos {H muHat : ℝ} (hH : 0 < H) (hmu0 : 0 < muHat)
    (hmu1 : muHat ≤ 4 / 5) : 0 < singleSidedFlexibility H muHat := by
  rw [singleSidedFlexibility_def]
  refine mul_pos (mul_pos (by positivity) (sq_pos_of_pos hmu0)) ?_
  have hpoly :
      (6384 : ℝ) / 10000 - (1035 / 1000) * muHat + (37201 / 10000) * muHat ^ 2 -
          (51773 / 10000) * muHat ^ 3 + (7553 / 1000) * muHat ^ 4 - (7332 / 1000) * muHat ^ 5 =
        (1995 / 1024) * (4 / 5 - muHat) ^ 5 + (14775 / 2048) * muHat * (4 / 5 - muHat) ^ 4 +
          (85201 / 5120) * muHat ^ 2 * (4 / 5 - muHat) ^ 3 +
          (115387 / 6400) * muHat ^ 3 * (4 / 5 - muHat) ^ 2 +
          (47019 / 3200) * muHat ^ 4 * (4 / 5 - muHat) + (180973 / 256000) * muHat ^ 5 := by
    ring
  rw [hpoly]; have hrem : 0 ≤ 4 / 5 - muHat := sub_nonneg.2 hmu1
  have ht5 : 0 < (180973 / 256000) * muHat ^ 5 := by positivity
  positivity

end PhysicalScaling
end Papers.arxiv_2110_06406
end
