module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jose F. Cariñena, Manuel F. Rañada, Mariano Santander, "Superintegrability on the
   3-dimensional spaces with curvature. Oscillator-related and Kepler-related systems on the Sphere
   $S^3$ and on the Hyperbolic space $H^3$", arXiv:2109.03716,
   https://arxiv.org/abs/2109.03716. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2109_03716.KeplerNonlinearRungeLenz
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curved Kepler Problem with Nonlinear Terms: Quartic Integrals and Superintegrability

Complex factorization functions `(N_{1κ}, N_{2κ}, N_{3κ})` (`Proposition 5`) with sign repair and
counterexample, quartic constants of motion `(K_{R1}, K_{R2}, K_{R3})`, conservation, 5-integral
functional independence, and maximal superintegrability (`Proposition 6` / `Prop KNL`) of
`H_{K123}(κ)` on `regularOctantOpen κ`, proved under standard Lean axioms.

## Main declarations

* Complex factorization and Proposition 5: `Papers.arxiv_2109_03716.keplerNLComplexN1`..`3`,
  `pbComplex_keplerNLComplexN1`..`3`, `keplerNLComplexN1_pbComplex_neg_sign_ne`.
* Quartic constants of motion: `keplerNLKR1`..`3`, `keplerNLKR1_eq_normSq_of_nonneg`..`3`,
  `pb_keplerNLKR1_keplerNLHamiltonian`..`3`, `contDiffOn_keplerNLKR1`..`3`,
  `hasFiberPolyFDeriv_keplerNLKR1`..`3`, `isFirstIntegral_keplerNLKR1`..`3`.
* Maximal superintegrability: `dense_isRegularPoint_keplerNL_super`,
  `isMaximallySuperintegrableOn_keplerNL_1`..`3`, `exists_keplerNL_five_independent`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 4.2 (``, Proposition 5 ``, and
  Proposition 6 ``).

## Formalization Notes

Section 4.2, Proposition 5 (lines 1065–1067) writes `d/dt N_{jκ} = -i √(2 k_j) λ_{jκ} N_{jκ}`;
under the paper's convention `d/dt = {·, H}`, `{R_{jκ}, H_{K123}} = -2 k_j λ_{jκ} (p_r S_κ)/x_{jκ}`
and `{(p_r S_κ)/x_{jκ}, H_{K123}} = +λ_{jκ} R_{jκ}` yield `+i √(2 k_j) λ_{jκ} N_{jκ}`
(`pbComplex_keplerNLComplexN1`..`3`, counterexample `keplerNLComplexN1_pbComplex_neg_sign_ne`);
see `README.md#formalization-notes`.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

private theorem xCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    xCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).xCurv_ne_zero
private theorem yCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    yCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).yCurv_ne_zero
private theorem zCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    zCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).zCurv_ne_zero

private theorem diffAt_of_cdo {κ : ℝ} {f : PhaseSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ f (regularOctantOpen κ)) {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt ((regularOctantOpen κ).isOpen.mem_nhds
    (mem_regularOctantOpen.mpr hz))).differentiableAt (by simp)

private theorem cdo_cage (κ k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (fun z ↦ k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 + k₃ / zCurv κ z ^ 2)
      (regularOctantOpen κ) :=
  ((contDiffOn_const.div ((contDiff_xCurv κ).pow 2).contDiffOn
      fun z hz ↦ pow_ne_zero 2 (xCurv_ne_oct z hz)).add
    (contDiffOn_const.div ((contDiff_yCurv κ).pow 2).contDiffOn
      fun z hz ↦ pow_ne_zero 2 (yCurv_ne_oct z hz))).add
    (contDiffOn_const.div ((contDiff_zCurv κ).pow 2).contDiffOn
      fun z hz ↦ pow_ne_zero 2 (zCurv_ne_oct z hz))

private theorem cdo_keplerNLRPot {κ k₁ k₂ k₃ : ℝ} {coord : PhaseSpace → ℝ}
    (hc : ContDiff ℝ ∞ coord) :
    ContDiffOn ℝ ∞ (fun y ↦ 2 * curvatureCosine κ (rCoord y) * coord y *
      (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)) (regularOctantOpen κ) :=
  ((contDiffOn_const.mul ((contDiff_curvatureCosine κ).comp contDiff_rCoord).contDiffOn).mul
    hc.contDiffOn).mul (cdo_cage κ k₁ k₂ k₃)

/-! ### Complex functions `N_{jκ}`, Proposition 5 sign repair, and quartic integrals `K_{Rj}` -/

/-- First complex function `N_{1κ} = R_{1κ} + i √(2 k₁) ((p_r Sin_κ(r)) / x_κ)`. -/
def keplerNLComplexN1 (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) : ℂ :=
  Complex.ofReal (keplerNLR1 κ k k₁ k₂ k₃ z) +
    Complex.I * Complex.ofReal (Real.sqrt (2 * k₁) * keplerNLRad1 κ z)

/-- Second complex function `N_{2κ} = R_{2κ} + i √(2 k₂) ((p_r Sin_κ(r)) / y_κ)`. -/
def keplerNLComplexN2 (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) : ℂ :=
  Complex.ofReal (keplerNLR2 κ k k₁ k₂ k₃ z) +
    Complex.I * Complex.ofReal (Real.sqrt (2 * k₂) * keplerNLRad2 κ z)

/-- Third complex function `N_{3κ} = R_{3κ} + i √(2 k₃) ((p_r Sin_κ(r)) / z_κ)`. -/
def keplerNLComplexN3 (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) : ℂ :=
  Complex.ofReal (keplerNLR3 κ k k₁ k₂ k₃ z) +
    Complex.I * Complex.ofReal (Real.sqrt (2 * k₃) * keplerNLRad3 κ z)

@[simp] theorem keplerNLComplexN1_re (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    (keplerNLComplexN1 κ k k₁ k₂ k₃ z).re = keplerNLR1 κ k k₁ k₂ k₃ z := by
  simp [keplerNLComplexN1]
@[simp] theorem keplerNLComplexN1_im (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    (keplerNLComplexN1 κ k k₁ k₂ k₃ z).im = Real.sqrt (2 * k₁) * keplerNLRad1 κ z := by
  simp [keplerNLComplexN1]
@[simp] theorem keplerNLComplexN2_re (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    (keplerNLComplexN2 κ k k₁ k₂ k₃ z).re = keplerNLR2 κ k k₁ k₂ k₃ z := by
  simp [keplerNLComplexN2]
@[simp] theorem keplerNLComplexN2_im (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    (keplerNLComplexN2 κ k k₁ k₂ k₃ z).im = Real.sqrt (2 * k₂) * keplerNLRad2 κ z := by
  simp [keplerNLComplexN2]
@[simp] theorem keplerNLComplexN3_re (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    (keplerNLComplexN3 κ k k₁ k₂ k₃ z).re = keplerNLR3 κ k k₁ k₂ k₃ z := by
  simp [keplerNLComplexN3]
@[simp] theorem keplerNLComplexN3_im (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    (keplerNLComplexN3 κ k k₁ k₂ k₃ z).im = Real.sqrt (2 * k₃) * keplerNLRad3 κ z := by
  simp [keplerNLComplexN3]

/-- First quartic integral `K_{R1} = R_{1κ}² + 2 k₁ ((p_r Sin_κ(r)) / x_κ)²`. -/
def keplerNLKR1 (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) : ℝ :=
  keplerNLR1 κ k k₁ k₂ k₃ z ^ 2 + 2 * k₁ * keplerNLRad1 κ z ^ 2

/-- Second quartic integral `K_{R2} = R_{2κ}² + 2 k₂ ((p_r Sin_κ(r)) / y_κ)²`. -/
def keplerNLKR2 (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) : ℝ :=
  keplerNLR2 κ k k₁ k₂ k₃ z ^ 2 + 2 * k₂ * keplerNLRad2 κ z ^ 2

/-- Third quartic integral `K_{R3} = R_{3κ}² + 2 k₃ ((p_r Sin_κ(r)) / z_κ)²`. -/
def keplerNLKR3 (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) : ℝ :=
  keplerNLR3 κ k k₁ k₂ k₃ z ^ 2 + 2 * k₃ * keplerNLRad3 κ z ^ 2

theorem keplerNLKR1_def (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    keplerNLKR1 κ k k₁ k₂ k₃ z =
      keplerNLR1 κ k k₁ k₂ k₃ z ^ 2 + 2 * k₁ * keplerNLRad1 κ z ^ 2 := by rfl
theorem keplerNLKR2_def (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    keplerNLKR2 κ k k₁ k₂ k₃ z =
      keplerNLR2 κ k k₁ k₂ k₃ z ^ 2 + 2 * k₂ * keplerNLRad2 κ z ^ 2 := by rfl
theorem keplerNLKR3_def (κ k k₁ k₂ k₃ : ℝ) (z : PhaseSpace) :
    keplerNLKR3 κ k k₁ k₂ k₃ z =
      keplerNLR3 κ k k₁ k₂ k₃ z ^ 2 + 2 * k₃ * keplerNLRad3 κ z ^ 2 := by rfl

theorem keplerNLKR1_eq_normSq_of_nonneg {κ k k₁ k₂ k₃ : ℝ} (hk : 0 ≤ k₁) (z : PhaseSpace) :
    keplerNLKR1 κ k k₁ k₂ k₃ z = Complex.normSq (keplerNLComplexN1 κ k k₁ k₂ k₃ z) := by
  simp only [Complex.normSq_apply, keplerNLComplexN1_re, keplerNLComplexN1_im, keplerNLKR1_def]
  ring_nf
  rw [Real.sq_sqrt (by linarith)]
  ring

theorem keplerNLKR2_eq_normSq_of_nonneg {κ k k₁ k₂ k₃ : ℝ} (hk : 0 ≤ k₂) (z : PhaseSpace) :
    keplerNLKR2 κ k k₁ k₂ k₃ z = Complex.normSq (keplerNLComplexN2 κ k k₁ k₂ k₃ z) := by
  simp only [Complex.normSq_apply, keplerNLComplexN2_re, keplerNLComplexN2_im, keplerNLKR2_def]
  ring_nf
  rw [Real.sq_sqrt (by linarith)]
  ring

theorem keplerNLKR3_eq_normSq_of_nonneg {κ k k₁ k₂ k₃ : ℝ} (hk : 0 ≤ k₃) (z : PhaseSpace) :
    keplerNLKR3 κ k k₁ k₂ k₃ z = Complex.normSq (keplerNLComplexN3 κ k k₁ k₂ k₃ z) := by
  simp only [Complex.normSq_apply, keplerNLComplexN3_re, keplerNLComplexN3_im, keplerNLKR3_def]
  ring_nf
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- Corrected complex Poisson bracket for Proposition 5: `{N_{1κ}, H_{K123}} = +i √(2 k₁) λ_{1κ}
N_{1κ}` when `0 ≤ k₁`. -/
theorem pbComplex_keplerNLComplexN1 {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hk : 0 ≤ k₁) (hz : IsRegularOctant κ z) :
    pbComplex (keplerNLComplexN1 κ k k₁ k₂ k₃) (keplerNLHamiltonian κ k k₁ k₂ k₃) z =
      Complex.I * Complex.ofReal (Real.sqrt (2 * k₁) * (1 / xCurv κ z ^ 2)) *
        keplerNLComplexN1 κ k k₁ k₂ k₃ z := by
  have hsq : Real.sqrt (2 * k₁) * Real.sqrt (2 * k₁) = 2 * k₁ := Real.mul_self_sqrt (by linarith)
  refine Complex.ext ?_ ?_
  · rw [pbComplex_re]
    simp only [keplerNLComplexN1_re, keplerNLComplexN1_im, pb_keplerNLR1_keplerNLHamiltonian hz,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    calc
      -2 * k₁ * (1 / xCurv κ z ^ 2) * keplerNLRad1 κ z
          = -(2 * k₁) * (1 / xCurv κ z ^ 2) * keplerNLRad1 κ z := by ring
      _ = -(Real.sqrt (2 * k₁) * Real.sqrt (2 * k₁)) * (1 / xCurv κ z ^ 2) *
            keplerNLRad1 κ z := by rw [hsq]
      _ = _ := by ring
  · rw [pbComplex_im]
    simp only [keplerNLComplexN1_im, keplerNLComplexN1_re, pb_const_mul_left,
      pb_keplerNLRad1_keplerNLHamiltonian hz, Complex.mul_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Corrected complex Poisson bracket for Proposition 5: `{N_{2κ}, H_{K123}} = +i √(2 k₂) λ_{2κ}
N_{2κ}` when `0 ≤ k₂`. -/
theorem pbComplex_keplerNLComplexN2 {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hk : 0 ≤ k₂) (hz : IsRegularOctant κ z) :
    pbComplex (keplerNLComplexN2 κ k k₁ k₂ k₃) (keplerNLHamiltonian κ k k₁ k₂ k₃) z =
      Complex.I * Complex.ofReal (Real.sqrt (2 * k₂) * (1 / yCurv κ z ^ 2)) *
        keplerNLComplexN2 κ k k₁ k₂ k₃ z := by
  have hsq : Real.sqrt (2 * k₂) * Real.sqrt (2 * k₂) = 2 * k₂ := Real.mul_self_sqrt (by linarith)
  refine Complex.ext ?_ ?_
  · rw [pbComplex_re]
    simp only [keplerNLComplexN2_re, keplerNLComplexN2_im, pb_keplerNLR2_keplerNLHamiltonian hz,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    calc
      -2 * k₂ * (1 / yCurv κ z ^ 2) * keplerNLRad2 κ z
          = -(2 * k₂) * (1 / yCurv κ z ^ 2) * keplerNLRad2 κ z := by ring
      _ = -(Real.sqrt (2 * k₂) * Real.sqrt (2 * k₂)) * (1 / yCurv κ z ^ 2) *
            keplerNLRad2 κ z := by rw [hsq]
      _ = _ := by ring
  · rw [pbComplex_im]
    simp only [keplerNLComplexN2_im, keplerNLComplexN2_re, pb_const_mul_left,
      pb_keplerNLRad2_keplerNLHamiltonian hz, Complex.mul_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Corrected complex Poisson bracket for Proposition 5: `{N_{3κ}, H_{K123}} = +i √(2 k₃) λ_{3κ}
N_{3κ}` when `0 ≤ k₃`. -/
theorem pbComplex_keplerNLComplexN3 {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hk : 0 ≤ k₃) (hz : IsRegularOctant κ z) :
    pbComplex (keplerNLComplexN3 κ k k₁ k₂ k₃) (keplerNLHamiltonian κ k k₁ k₂ k₃) z =
      Complex.I * Complex.ofReal (Real.sqrt (2 * k₃) * (1 / zCurv κ z ^ 2)) *
        keplerNLComplexN3 κ k k₁ k₂ k₃ z := by
  have hsq : Real.sqrt (2 * k₃) * Real.sqrt (2 * k₃) = 2 * k₃ := Real.mul_self_sqrt (by linarith)
  refine Complex.ext ?_ ?_
  · rw [pbComplex_re]
    simp only [keplerNLComplexN3_re, keplerNLComplexN3_im, pb_keplerNLR3_keplerNLHamiltonian hz,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    calc
      -2 * k₃ * (1 / zCurv κ z ^ 2) * keplerNLRad3 κ z
          = -(2 * k₃) * (1 / zCurv κ z ^ 2) * keplerNLRad3 κ z := by ring
      _ = -(Real.sqrt (2 * k₃) * Real.sqrt (2 * k₃)) * (1 / zCurv κ z ^ 2) *
            keplerNLRad3 κ z := by rw [hsq]
      _ = _ := by ring
  · rw [pbComplex_im]
    simp only [keplerNLComplexN3_im, keplerNLComplexN3_re, pb_const_mul_left,
      pb_keplerNLRad3_keplerNLHamiltonian hz, Complex.mul_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Counterexample showing Proposition 5's `-i` sign fails on `regularOctantOpen 1` at
`z = mkPhase (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) 1 0 0` with `k = 1`, `k₁ = 1 / 2`,
`k₂ = 0`, `k₃ = 0`. -/
theorem keplerNLComplexN1_pbComplex_neg_sign_ne :
    let z := mkPhase (Real.pi / 4) (Real.pi / 4) (Real.pi / 4) 1 0 0
    z ∈ regularOctantOpen 1 ∧
      pbComplex (keplerNLComplexN1 1 1 (1 / 2) 0 0) (keplerNLHamiltonian 1 1 (1 / 2) 0 0) z ≠
        -Complex.I * Complex.ofReal (Real.sqrt (2 * (1 / 2)) * (1 / xCurv 1 z ^ 2)) *
          keplerNLComplexN1 1 1 (1 / 2) 0 0 z := by
  intro z
  have hz : IsRegularOctant 1 z := by
    rw [isRegularOctant_iff, isRegularHemisphere_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [z, curvatureSine_of_pos one_pos, curvatureCosine_of_pos one_pos]
  refine ⟨mem_regularOctantOpen.mpr hz, fun heq ↦ ?_⟩
  have hre := congrArg Complex.re heq
  rw [pbComplex_keplerNLComplexN1 (by norm_num) hz] at hre
  have hrad : keplerNLRad1 1 z ≠ 0 := by
    rw [keplerNLRad1_def, xCurv_def]
    simp [z, curvatureSine_of_pos one_pos]
  have hx0 : xCurv 1 z ^ 2 ≠ 0 := pow_ne_zero 2 hz.xCurv_ne_zero
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, keplerNLComplexN1_im] at hre
  have hprod : Real.sqrt (2 * (1 / 2)) * (1 / xCurv 1 z ^ 2) *
      (Real.sqrt (2 * (1 / 2)) * keplerNLRad1 1 z) = 0 := by linarith
  have hsqrt : Real.sqrt (2 * (1 / 2)) = 1 := by norm_num
  rw [hsqrt, one_mul, one_mul] at hprod
  exact (mul_ne_zero (one_div_ne_zero hx0) hrad) hprod

/-- Conservation `{K_{R1}, H_{K123}(κ)} = 0` on `IsRegularOctant κ` for all parameters. -/
theorem pb_keplerNLKR1_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (keplerNLKR1 κ k k₁ k₂ k₃) (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0 := by
  have dR := differentiableAt_keplerNLR1 (k := k) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) hz
  have dRad := differentiableAt_keplerNLRad1 hz
  rw [funext (keplerNLKR1_def κ k k₁ k₂ k₃),
    pb_add_left _ (dR.fun_pow 2) ((dRad.fun_pow 2).const_mul (2 * k₁)),
    pb_sq_left _ dR, pb_const_mul_left, pb_sq_left _ dRad,
    pb_keplerNLR1_keplerNLHamiltonian hz, pb_keplerNLRad1_keplerNLHamiltonian hz]
  ring

/-- Conservation `{K_{R2}, H_{K123}(κ)} = 0` on `IsRegularOctant κ` for all parameters. -/
theorem pb_keplerNLKR2_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (keplerNLKR2 κ k k₁ k₂ k₃) (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0 := by
  have dR := differentiableAt_keplerNLR2 (k := k) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) hz
  have dRad := differentiableAt_keplerNLRad2 hz
  rw [funext (keplerNLKR2_def κ k k₁ k₂ k₃),
    pb_add_left _ (dR.fun_pow 2) ((dRad.fun_pow 2).const_mul (2 * k₂)),
    pb_sq_left _ dR, pb_const_mul_left, pb_sq_left _ dRad,
    pb_keplerNLR2_keplerNLHamiltonian hz, pb_keplerNLRad2_keplerNLHamiltonian hz]
  ring

/-- Conservation `{K_{R3}, H_{K123}(κ)} = 0` on `IsRegularOctant κ` for all parameters. -/
theorem pb_keplerNLKR3_keplerNLHamiltonian {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (keplerNLKR3 κ k k₁ k₂ k₃) (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0 := by
  have dR := differentiableAt_keplerNLR3 (k := k) (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) hz
  have dRad := differentiableAt_keplerNLRad3 hz
  rw [funext (keplerNLKR3_def κ k k₁ k₂ k₃),
    pb_add_left _ (dR.fun_pow 2) ((dRad.fun_pow 2).const_mul (2 * k₃)),
    pb_sq_left _ dR, pb_const_mul_left, pb_sq_left _ dRad,
    pb_keplerNLR3_keplerNLHamiltonian hz, pb_keplerNLRad3_keplerNLHamiltonian hz]
  ring

theorem contDiffOn_keplerNLKR1 (κ k k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (keplerNLKR1 κ k k₁ k₂ k₃) (regularOctantOpen κ) := by
  have heq : keplerNLKR1 κ k k₁ k₂ k₃ =
      fun y ↦ keplerNLR1 κ k k₁ k₂ k₃ y ^ 2 + 2 * k₁ * keplerNLRad1 κ y ^ 2 :=
    funext fun y ↦ keplerNLKR1_def κ k k₁ k₂ k₃ y
  rw [heq]
  exact ((contDiffOn_keplerNLR1 κ k k₁ k₂ k₃).pow 2).add
    (contDiffOn_const.mul ((contDiffOn_keplerNLRad1 κ).pow 2))

theorem contDiffOn_keplerNLKR2 (κ k k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (keplerNLKR2 κ k k₁ k₂ k₃) (regularOctantOpen κ) := by
  have heq : keplerNLKR2 κ k k₁ k₂ k₃ =
      fun y ↦ keplerNLR2 κ k k₁ k₂ k₃ y ^ 2 + 2 * k₂ * keplerNLRad2 κ y ^ 2 :=
    funext fun y ↦ keplerNLKR2_def κ k k₁ k₂ k₃ y
  rw [heq]
  exact ((contDiffOn_keplerNLR2 κ k k₁ k₂ k₃).pow 2).add
    (contDiffOn_const.mul ((contDiffOn_keplerNLRad2 κ).pow 2))

theorem contDiffOn_keplerNLKR3 (κ k k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (keplerNLKR3 κ k k₁ k₂ k₃) (regularOctantOpen κ) := by
  have heq : keplerNLKR3 κ k k₁ k₂ k₃ =
      fun y ↦ keplerNLR3 κ k k₁ k₂ k₃ y ^ 2 + 2 * k₃ * keplerNLRad3 κ y ^ 2 :=
    funext fun y ↦ keplerNLKR3_def κ k k₁ k₂ k₃ y
  rw [heq]
  exact ((contDiffOn_keplerNLR3 κ k k₁ k₂ k₃).pow 2).add
    (contDiffOn_const.mul ((contDiffOn_keplerNLRad3 κ).pow 2))

theorem differentiableAt_keplerNLKR1 {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) : DifferentiableAt ℝ (keplerNLKR1 κ k k₁ k₂ k₃) z :=
  diffAt_of_cdo (contDiffOn_keplerNLKR1 κ k k₁ k₂ k₃) hz

theorem differentiableAt_keplerNLKR2 {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) : DifferentiableAt ℝ (keplerNLKR2 κ k k₁ k₂ k₃) z :=
  diffAt_of_cdo (contDiffOn_keplerNLKR2 κ k k₁ k₂ k₃) hz

theorem differentiableAt_keplerNLKR3 {κ k k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) : DifferentiableAt ℝ (keplerNLKR3 κ k k₁ k₂ k₃) z :=
  diffAt_of_cdo (contDiffOn_keplerNLKR3 κ k k₁ k₂ k₃) hz

theorem hasFiberPolyFDeriv_keplerNLKR1 (κ k k₁ k₂ k₃ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (keplerNLKR1 κ k k₁ k₂ k₃) := by
  have heq : keplerNLKR1 κ k k₁ k₂ k₃ =
      fun y ↦ keplerNLR1 κ k k₁ k₂ k₃ y ^ 2 + 2 * k₁ * keplerNLRad1 κ y ^ 2 :=
    funext fun y ↦ keplerNLKR1_def κ k k₁ k₂ k₃ y
  rw [heq]
  exact ((hasFiberPolyFDeriv_keplerNLR1 κ k k₁ k₂ k₃).sq (mem_regularOctantOpen_snd κ)).add
    (((hasFiberPolyFDeriv_keplerNLRad1 κ).sq (mem_regularOctantOpen_snd κ)).const_mul (2 * k₁)
      (mem_regularOctantOpen_snd κ))
    (mem_regularOctantOpen_snd κ)

theorem hasFiberPolyFDeriv_keplerNLKR2 (κ k k₁ k₂ k₃ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (keplerNLKR2 κ k k₁ k₂ k₃) := by
  have heq : keplerNLKR2 κ k k₁ k₂ k₃ =
      fun y ↦ keplerNLR2 κ k k₁ k₂ k₃ y ^ 2 + 2 * k₂ * keplerNLRad2 κ y ^ 2 :=
    funext fun y ↦ keplerNLKR2_def κ k k₁ k₂ k₃ y
  rw [heq]
  exact ((hasFiberPolyFDeriv_keplerNLR2 κ k k₁ k₂ k₃).sq (mem_regularOctantOpen_snd κ)).add
    (((hasFiberPolyFDeriv_keplerNLRad2 κ).sq (mem_regularOctantOpen_snd κ)).const_mul (2 * k₂)
      (mem_regularOctantOpen_snd κ))
    (mem_regularOctantOpen_snd κ)

theorem hasFiberPolyFDeriv_keplerNLKR3 (κ k k₁ k₂ k₃ : ℝ) :
    HasFiberPolyFDeriv (regularOctantOpen κ) (keplerNLKR3 κ k k₁ k₂ k₃) := by
  have heq : keplerNLKR3 κ k k₁ k₂ k₃ =
      fun y ↦ keplerNLR3 κ k k₁ k₂ k₃ y ^ 2 + 2 * k₃ * keplerNLRad3 κ y ^ 2 :=
    funext fun y ↦ keplerNLKR3_def κ k k₁ k₂ k₃ y
  rw [heq]
  exact ((hasFiberPolyFDeriv_keplerNLR3 κ k k₁ k₂ k₃).sq (mem_regularOctantOpen_snd κ)).add
    (((hasFiberPolyFDeriv_keplerNLRad3 κ).sq (mem_regularOctantOpen_snd κ)).const_mul (2 * k₃)
      (mem_regularOctantOpen_snd κ))
    (mem_regularOctantOpen_snd κ)

private theorem isFirstIntegral_keplerNL_aux {κ k k₁ k₂ k₃ : ℝ} {g : PhaseSpace → ℝ}
    (hg : ContDiffOn ℝ ∞ g (regularOctantOpen κ))
    (hpb : ∀ z, IsRegularOctant κ z → pb g (keplerNLHamiltonian κ k k₁ k₂ k₃) z = 0) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (keplerNLHamiltonian κ k k₁ k₂ k₃ ∘ Subtype.val) (g ∘ Subtype.val) :=
  isFirstIntegral_openSympForm _
    (fun _ hz ↦ differentiableAt_keplerNLHamiltonian (mem_regularOctantOpen.mp hz))
    (fun _ hz ↦ diffAt_of_cdo hg (mem_regularOctantOpen.mp hz))
    fun z hz ↦ hpb z (mem_regularOctantOpen.mp hz)

/-- `K_{R1}` is a symplectic first integral of `keplerNLHamiltonian` on `regularOctantOpen κ`. -/
theorem isFirstIntegral_keplerNLKR1 (κ k k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (keplerNLHamiltonian κ k k₁ k₂ k₃ ∘ Subtype.val) (keplerNLKR1 κ k k₁ k₂ k₃ ∘ Subtype.val) :=
  isFirstIntegral_keplerNL_aux (contDiffOn_keplerNLKR1 κ k k₁ k₂ k₃)
    fun _ ↦ pb_keplerNLKR1_keplerNLHamiltonian

/-- `K_{R2}` is a symplectic first integral of `keplerNLHamiltonian` on `regularOctantOpen κ`. -/
theorem isFirstIntegral_keplerNLKR2 (κ k k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (keplerNLHamiltonian κ k k₁ k₂ k₃ ∘ Subtype.val) (keplerNLKR2 κ k k₁ k₂ k₃ ∘ Subtype.val) :=
  isFirstIntegral_keplerNL_aux (contDiffOn_keplerNLKR2 κ k k₁ k₂ k₃)
    fun _ ↦ pb_keplerNLKR2_keplerNLHamiltonian

/-- `K_{R3}` is a symplectic first integral of `keplerNLHamiltonian` on `regularOctantOpen κ`. -/
theorem isFirstIntegral_keplerNLKR3 (κ k k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (keplerNLHamiltonian κ k k₁ k₂ k₃ ∘ Subtype.val) (keplerNLKR3 κ k k₁ k₂ k₃ ∘ Subtype.val) :=
  isFirstIntegral_keplerNL_aux (contDiffOn_keplerNLKR3 κ k k₁ k₂ k₃)
    fun _ ↦ pb_keplerNLKR3_keplerNLHamiltonian

/-! ### 5-integral functional independence and maximal superintegrability (`Prop KNL`) -/

private def fiberScaleCLM (s : ℝ) : PhaseSpace →L[ℝ] PhaseSpace :=
  (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace).prod
    (s • ContinuousLinearMap.snd ℝ ConfigSpace ConfigSpace)

@[simp] private theorem fiberScaleCLM_apply (s : ℝ) (y : PhaseSpace) :
    fiberScaleCLM s y = (y.1, s • y.2) := rfl

private theorem fderiv_fiberHomog {f : PhaseSpace → ℝ} {d : ℕ} {q p₀ : ConfigSpace}
    {v₀ : PhaseSpace} (s : ℝ) (hd0 : DifferentiableAt ℝ f (q, p₀))
    (hds : DifferentiableAt ℝ f (q, s • p₀))
    (hhom : ∀ y : PhaseSpace, f (y.1, s • y.2) = s ^ d * f y) :
    fderiv ℝ f (q, s • p₀) (v₀.1, s • v₀.2) = s ^ d * fderiv ℝ f (q, p₀) v₀ := by
  have hL : HasFDerivAt (f ∘ fiberScaleCLM s)
      ((fderiv ℝ f (q, s • p₀)).comp (fiberScaleCLM s)) (q, p₀) :=
    hds.hasFDerivAt.comp (q, p₀) (fiberScaleCLM s).hasFDerivAt
  have heq : f ∘ fiberScaleCLM s = fun y ↦ s ^ d * f y := funext hhom
  have hR : HasFDerivAt (f ∘ fiberScaleCLM s) (s ^ d • fderiv ℝ f (q, p₀)) (q, p₀) := by
    rw [heq]; exact hd0.hasFDerivAt.const_mul (s ^ d)
  have hfd := ContinuousLinearMap.ext_iff.mp (hL.unique hR) v₀
  simpa only [ContinuousLinearMap.comp_apply, fiberScaleCLM_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul] using hfd

private theorem angMomJ1_fiberHomog (s : ℝ) (y : PhaseSpace) :
    angMomJ1 (y.1, s • y.2) = s ^ 1 * angMomJ1 y := by
  rw [angMomJ1_def, angMomJ1_def, thetaCoord_pair, thetaCoord_def, phiCoord_pair, phiCoord_def,
    pthetaCoord_pair, pthetaCoord_def, pphiCoord_pair, pphiCoord_def]
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

private theorem angMomJ2_fiberHomog (s : ℝ) (y : PhaseSpace) :
    angMomJ2 (y.1, s • y.2) = s ^ 1 * angMomJ2 y := by
  rw [angMomJ2_def, angMomJ2_def, thetaCoord_pair, thetaCoord_def, phiCoord_pair, phiCoord_def,
    pthetaCoord_pair, pthetaCoord_def, pphiCoord_pair, pphiCoord_def]
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

private theorem angMomJ3_fiberHomog (s : ℝ) (y : PhaseSpace) :
    angMomJ3 (y.1, s • y.2) = s ^ 1 * angMomJ3 y := by
  rw [angMomJ3_def, angMomJ3_def, pphiCoord_pair, pphiCoord_def]
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

private theorem noetherP1_fiberHomog (κ s : ℝ) (y : PhaseSpace) :
    noetherP1 κ (y.1, s • y.2) = s ^ 1 * noetherP1 κ y := by
  rw [noetherP1_def, noetherP1_def, rCoord_pair, rCoord_def, thetaCoord_pair, thetaCoord_def,
    phiCoord_pair, phiCoord_def, prCoord_pair, prCoord_def, pthetaCoord_pair, pthetaCoord_def,
    pphiCoord_pair, pphiCoord_def]
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

private theorem noetherP2_fiberHomog (κ s : ℝ) (y : PhaseSpace) :
    noetherP2 κ (y.1, s • y.2) = s ^ 1 * noetherP2 κ y := by
  rw [noetherP2_def, noetherP2_def, rCoord_pair, rCoord_def, thetaCoord_pair, thetaCoord_def,
    phiCoord_pair, phiCoord_def, prCoord_pair, prCoord_def, pthetaCoord_pair, pthetaCoord_def,
    pphiCoord_pair, pphiCoord_def]
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

private theorem noetherP3_fiberHomog (κ s : ℝ) (y : PhaseSpace) :
    noetherP3 κ (y.1, s • y.2) = s ^ 1 * noetherP3 κ y := by
  rw [noetherP3_def, noetherP3_def, rCoord_pair, rCoord_def, thetaCoord_pair, thetaCoord_def,
    prCoord_pair, prCoord_def, pthetaCoord_pair, pthetaCoord_def]
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

private theorem keplerRL1_zero_fiberHomog (κ s : ℝ) (y : PhaseSpace) :
    keplerRL1 κ 0 (y.1, s • y.2) = s ^ 2 * keplerRL1 κ 0 y := by
  rw [keplerRL1_def, keplerRL1_def, noetherP2_fiberHomog, noetherP3_fiberHomog,
    angMomJ2_fiberHomog, angMomJ3_fiberHomog]
  ring

private theorem keplerRL2_zero_fiberHomog (κ s : ℝ) (y : PhaseSpace) :
    keplerRL2 κ 0 (y.1, s • y.2) = s ^ 2 * keplerRL2 κ 0 y := by
  rw [keplerRL2_def, keplerRL2_def, noetherP3_fiberHomog, noetherP1_fiberHomog,
    angMomJ1_fiberHomog, angMomJ3_fiberHomog]
  ring

private theorem keplerNLRad1_fiberHomog (κ s : ℝ) (y : PhaseSpace) :
    keplerNLRad1 κ (y.1, s • y.2) = s ^ 1 * keplerNLRad1 κ y := by
  rw [keplerNLRad1_def, keplerNLRad1_def, xCurv_def, xCurv_def, prCoord_pair, prCoord_def,
    rCoord_pair, rCoord_def, thetaCoord_pair, thetaCoord_def, phiCoord_pair, phiCoord_def]
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

private theorem keplerNLRad2_fiberHomog (κ s : ℝ) (y : PhaseSpace) :
    keplerNLRad2 κ (y.1, s • y.2) = s ^ 1 * keplerNLRad2 κ y := by
  rw [keplerNLRad2_def, keplerNLRad2_def, yCurv_def, yCurv_def, prCoord_pair, prCoord_def,
    rCoord_pair, rCoord_def, thetaCoord_pair, thetaCoord_def, phiCoord_pair, phiCoord_def]
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

private theorem tendsto_swKJ_row {κ a b : ℝ} {K J f g : PhaseSpace → ℝ}
    {q p₀ : ConfigSpace} {v₀ : PhaseSpace}
    (hq0 : IsRegularOctant κ (q, 0))
    (hK : ∀ y, K y = J y ^ 2 + 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
    (hJd : ∀ z, IsRegularOctant κ z → DifferentiableAt ℝ J z)
    (hJhom : ∀ s y, J (y.1, s • y.2) = s ^ 1 * J y)
    (hcdo : ContDiffOn ℝ ∞ (fun y ↦ 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
      (regularOctantOpen κ))
    (hVhom : ∀ s (y : PhaseSpace),
      2 * (a * (f (y.1, s • y.2) ^ 2 / g (y.1, s • y.2) ^ 2) +
        b * (g (y.1, s • y.2) ^ 2 / f (y.1, s • y.2) ^ 2)) =
      s ^ 0 * (2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 2 * fderiv ℝ K (q, s • p₀) (v₀.1, s • v₀.2)) atTop
      (𝓝 (2 * J (q, p₀) * fderiv ℝ J (q, p₀) v₀)) := by
  let V : PhaseSpace → ℝ := fun y ↦ 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2))
  have hp₀ : IsRegularOctant κ (q, p₀) := mem_regularOctantOpen.mp
    (mem_regularOctantOpen_snd κ q 0 p₀ (mem_regularOctantOpen.mpr hq0))
  have hps (s : ℝ) : IsRegularOctant κ (q, s • p₀) := mem_regularOctantOpen.mp
    (mem_regularOctantOpen_snd κ q 0 (s • p₀) (mem_regularOctantOpen.mpr hq0))
  have hrew : ∀ᶠ s : ℝ in atTop,
      s⁻¹ ^ 2 * fderiv ℝ K (q, s • p₀) (v₀.1, s • v₀.2) =
        2 * J (q, p₀) * fderiv ℝ J (q, p₀) v₀ + s⁻¹ ^ 2 * fderiv ℝ V (q, p₀) v₀ := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with s hs
    have hs2 : s⁻¹ ^ 2 * s ^ 2 = 1 := by field_simp [hs]
    have hdJ0 := hJd (q, p₀) hp₀
    have hdJs := hJd (q, s • p₀) (hps s)
    have hdJsq : HasFDerivAt (fun y ↦ J y ^ 2) ((2 * J (q, s • p₀)) • fderiv ℝ J (q, s • p₀))
        (q, s • p₀) := by simpa [pow_one] using hdJs.hasFDerivAt.pow 2
    have hV0 := diffAt_of_cdo hcdo hp₀
    have hVs := diffAt_of_cdo hcdo (hps s)
    have hfJ := fderiv_fiberHomog (d := 1) (p₀ := p₀) (v₀ := v₀) s hdJ0 hdJs (hJhom s)
    have hfV := fderiv_fiberHomog (d := 0) (p₀ := p₀) (v₀ := v₀) s hV0 hVs (hVhom s)
    rw [funext hK, fderiv_fun_add hdJsq.differentiableAt hVs, FunLike.coe_add, Pi.add_apply,
      hdJsq.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hJhom s (q, p₀), hfJ, hfV]
    simp only [pow_zero, pow_one, one_mul]
    linear_combination (2 * J (q, p₀) * fderiv ℝ J (q, p₀) v₀) * hs2
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hlim : Tendsto
      (fun x : ℝ ↦ 2 * J (q, p₀) * fderiv ℝ J (q, p₀) v₀ + x⁻¹ ^ 2 * fderiv ℝ V (q, p₀) v₀)
      atTop (𝓝 (2 * J (q, p₀) * fderiv ℝ J (q, p₀) v₀)) := by
    have ht := (tendsto_const_nhds (x := 2 * J (q, p₀) * fderiv ℝ J (q, p₀) v₀)).add
      ((tendsto_inv_atTop_zero.pow 2).mul_const (fderiv ℝ V (q, p₀) v₀))
    simpa only [zero_pow two_ne_zero, zero_mul, add_zero] using ht
  exact hlim

private theorem tendsto_keplerNLKR_row {κ kc : ℝ} {KR R Q Rad : PhaseSpace → ℝ}
    {q p₀ : ConfigSpace} {v₀ : PhaseSpace}
    (hq0 : IsRegularOctant κ (q, 0))
    (hKR : ∀ y, KR y = R y ^ 2 + 2 * kc * Rad y ^ 2)
    (hR : ∀ y, R y = Q y + (R y - Q y))
    (hQd : ∀ z, IsRegularOctant κ z → DifferentiableAt ℝ Q z)
    (hQhom : ∀ s y, Q (y.1, s • y.2) = s ^ 2 * Q y)
    (hcdoVR : ContDiffOn ℝ ∞ (fun y ↦ R y - Q y) (regularOctantOpen κ))
    (hVRhom : ∀ s y, (R (y.1, s • y.2) - Q (y.1, s • y.2)) = s ^ 0 * (R y - Q y))
    (hRadd : ∀ z, IsRegularOctant κ z → DifferentiableAt ℝ Rad z)
    (hRadhom : ∀ s y, Rad (y.1, s • y.2) = s ^ 1 * Rad y) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 4 * fderiv ℝ KR (q, s • p₀) (v₀.1, s • v₀.2)) atTop
      (𝓝 (2 * Q (q, p₀) * fderiv ℝ Q (q, p₀) v₀)) := by
  let VR : PhaseSpace → ℝ := fun y ↦ R y - Q y
  have hp₀ : IsRegularOctant κ (q, p₀) := mem_regularOctantOpen.mp
    (mem_regularOctantOpen_snd κ q 0 p₀ (mem_regularOctantOpen.mpr hq0))
  have hps (s : ℝ) : IsRegularOctant κ (q, s • p₀) := mem_regularOctantOpen.mp
    (mem_regularOctantOpen_snd κ q 0 (s • p₀) (mem_regularOctantOpen.mpr hq0))
  have hrew : ∀ᶠ s : ℝ in atTop,
      s⁻¹ ^ 4 * fderiv ℝ KR (q, s • p₀) (v₀.1, s • v₀.2) =
        2 * (Q (q, p₀) + s⁻¹ ^ 2 * VR (q, p₀)) *
            (fderiv ℝ Q (q, p₀) v₀ + s⁻¹ ^ 2 * fderiv ℝ VR (q, p₀) v₀) +
          4 * kc * s⁻¹ ^ 2 * Rad (q, p₀) * fderiv ℝ Rad (q, p₀) v₀ := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with s hs
    have hs4 : s⁻¹ ^ 4 * s ^ 4 = 1 := by field_simp [hs]
    have hs2 : s⁻¹ ^ 4 * s ^ 2 = s⁻¹ ^ 2 := by field_simp [hs]
    have hdQ0 := hQd (q, p₀) hp₀
    have hdQs := hQd (q, s • p₀) (hps s)
    have hdVR0 := diffAt_of_cdo hcdoVR hp₀
    have hdVRs := diffAt_of_cdo hcdoVR (hps s)
    have hdR0 := hRadd (q, p₀) hp₀
    have hdRs := hRadd (q, s • p₀) (hps s)
    have hdR : DifferentiableAt ℝ R (q, s • p₀) := by
      rw [funext hR]; exact hdQs.fun_add hdVRs
    have hdRsq : HasFDerivAt (fun y ↦ R y ^ 2) ((2 * R (q, s • p₀)) • fderiv ℝ R (q, s • p₀))
        (q, s • p₀) := by simpa [pow_one] using hdR.hasFDerivAt.pow 2
    have hdRadsq : HasFDerivAt (fun y ↦ 2 * kc * Rad y ^ 2)
        ((4 * kc * Rad (q, s • p₀)) • fderiv ℝ Rad (q, s • p₀)) (q, s • p₀) := by
      have hp2 := (hdRs.hasFDerivAt.pow 2).const_mul (2 * kc)
      refine hp2.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hfQ := fderiv_fiberHomog (d := 2) (p₀ := p₀) (v₀ := v₀) s hdQ0 hdQs (hQhom s)
    have hfVR := fderiv_fiberHomog (d := 0) (p₀ := p₀) (v₀ := v₀) s hdVR0 hdVRs (hVRhom s)
    have hfRad := fderiv_fiberHomog (d := 1) (p₀ := p₀) (v₀ := v₀) s hdR0 hdRs (hRadhom s)
    have hfR : fderiv ℝ R (q, s • p₀) (v₀.1, s • v₀.2) =
        s ^ 2 * fderiv ℝ Q (q, p₀) v₀ + fderiv ℝ VR (q, p₀) v₀ := by
      rw [funext hR, fderiv_fun_add hdQs hdVRs, FunLike.coe_add, Pi.add_apply, hfQ, hfVR]
      simp [VR]
    have hVRp : R (q, s • p₀) - Q (q, s • p₀) = VR (q, p₀) := by
      simpa [VR] using hVRhom s (q, p₀)
    rw [funext hKR, fderiv_fun_add hdRsq.differentiableAt hdRadsq.differentiableAt,
      FunLike.coe_add, Pi.add_apply, hdRsq.fderiv, hdRadsq.fderiv,
      FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hR (q, s • p₀), hVRp, hQhom s (q, p₀), hRadhom s (q, p₀), hfR, hfRad]
    simp only [pow_one]
    linear_combination
      (2 * Q (q, p₀) * fderiv ℝ Q (q, p₀) v₀) * hs4 +
      (2 * Q (q, p₀) * fderiv ℝ VR (q, p₀) v₀ + 2 * VR (q, p₀) * fderiv ℝ Q (q, p₀) v₀ +
        4 * kc * Rad (q, p₀) * fderiv ℝ Rad (q, p₀) v₀) * hs2
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have h1 : Tendsto (fun s : ℝ ↦ Q (q, p₀) + s⁻¹ ^ 2 * VR (q, p₀)) atTop (𝓝 (Q (q, p₀))) := by
    have ht := (tendsto_const_nhds (x := Q (q, p₀))).add
      ((tendsto_inv_atTop_zero.pow 2).mul_const (VR (q, p₀)))
    simpa only [zero_pow two_ne_zero, zero_mul, add_zero] using ht
  have h2 : Tendsto (fun s : ℝ ↦ fderiv ℝ Q (q, p₀) v₀ + s⁻¹ ^ 2 * fderiv ℝ VR (q, p₀) v₀)
      atTop (𝓝 (fderiv ℝ Q (q, p₀) v₀)) := by
    have ht := (tendsto_const_nhds (x := fderiv ℝ Q (q, p₀) v₀)).add
      ((tendsto_inv_atTop_zero.pow 2).mul_const (fderiv ℝ VR (q, p₀) v₀))
    simpa only [zero_pow two_ne_zero, zero_mul, add_zero] using ht
  have h3 : Tendsto (fun s : ℝ ↦ 4 * kc * s⁻¹ ^ 2 * Rad (q, p₀) * fderiv ℝ Rad (q, p₀) v₀)
      atTop (𝓝 0) := by
    have ht := (((tendsto_inv_atTop_zero.pow 2).const_mul (4 * kc)).mul_const
      (Rad (q, p₀))).mul_const (fderiv ℝ Rad (q, p₀) v₀)
    simpa only [zero_pow two_ne_zero, mul_zero, zero_mul] using ht
  simpa using (((h1.const_mul 2).mul h2).add h3)

private theorem exists_ne_four_affines {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (ha₄ : a₄ ≠ 0) :
    ∃ t : ℝ, t ≠ 0 ∧ a₁ * t + b₁ ≠ 0 ∧ a₂ * t + b₂ ≠ 0 ∧ a₃ * t + b₃ ≠ 0 ∧ a₄ * t + b₄ ≠ 0 := by
  let t : ℝ := 1 + |b₁ / a₁| + |b₂ / a₂| + |b₃ / a₃| + |b₄ / a₄|
  have ha1 : 0 ≤ |b₁ / a₁| := abs_nonneg _
  have ha2 : 0 ≤ |b₂ / a₂| := abs_nonneg _
  have ha3 : 0 ≤ |b₃ / a₃| := abs_nonneg _
  have ha4 : 0 ≤ |b₄ / a₄| := abs_nonneg _
  have h1 : |b₁ / a₁| < t := by linarith
  have h2 : |b₂ / a₂| < t := by linarith
  have h3 : |b₃ / a₃| < t := by linarith
  have h4 : |b₄ / a₄| < t := by linarith
  have htpos : 0 < t := by linarith
  refine ⟨t, htpos.ne', ?_, ?_, ?_, ?_⟩
  · intro h; have heq : t = -(b₁ / a₁) := by field_simp [ha₁]; linarith
    linarith [neg_le_abs (b₁ / a₁)]
  · intro h; have heq : t = -(b₂ / a₂) := by field_simp [ha₂]; linarith
    linarith [neg_le_abs (b₂ / a₂)]
  · intro h; have heq : t = -(b₃ / a₃) := by field_simp [ha₃]; linarith
    linarith [neg_le_abs (b₃ / a₃)]
  · intro h; have heq : t = -(b₄ / a₄) := by field_simp [ha₄]; linarith
    linarith [neg_le_abs (b₄ / a₄)]

private theorem exists_ne_two_affines {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    ∃ t : ℝ, a₁ * t + b₁ ≠ 0 ∧ a₂ * t + b₂ ≠ 0 := by
  let t : ℝ := 1 + |b₁ / a₁| + |b₂ / a₂|
  have h1 : |b₁ / a₁| < t := by linarith [abs_nonneg (b₂ / a₂)]
  have h2 : |b₂ / a₂| < t := by linarith [abs_nonneg (b₁ / a₁)]
  refine ⟨t, ?_, ?_⟩
  · intro h; have heq : t = -(b₁ / a₁) := by field_simp [ha₁]; linarith
    linarith [neg_le_abs (b₁ / a₁)]
  · intro h; have heq : t = -(b₂ / a₂) := by field_simp [ha₂]; linarith
    linarith [neg_le_abs (b₂ / a₂)]

private theorem keplerRL1_zero_affine_pr (κ : ℝ) {q : ConfigSpace} (hsθ : sin (q 1) ≠ 0)
    (pr pt : ℝ) :
    keplerRL1 κ 0 (q, !₂[pr, pt, 1]) =
      (sin (q 2) / sin (q 1) - cos (q 1) * cos (q 2) * pt) * pr +
        keplerRL1 κ 0 (q, !₂[0, pt, 1]) := by
  simp only [keplerRL1_def, noetherP2_def, noetherP3_def, angMomJ2_def, angMomJ3_def,
    rCoord_pair, thetaCoord_pair, phiCoord_pair, prCoord_pair, pthetaCoord_pair,
    pphiCoord_pair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hsθ]; ring_nf; rw [cos_sq' (q 1)]; ring

private theorem keplerRL2_zero_affine_pr (κ : ℝ) {q : ConfigSpace} (hsθ : sin (q 1) ≠ 0)
    (pr pt : ℝ) :
    keplerRL2 κ 0 (q, !₂[pr, pt, 1]) =
      (-(cos (q 2) / sin (q 1)) - cos (q 1) * sin (q 2) * pt) * pr +
        keplerRL2 κ 0 (q, !₂[0, pt, 1]) := by
  simp only [keplerRL2_def, noetherP1_def, noetherP3_def, angMomJ1_def, angMomJ3_def,
    rCoord_pair, thetaCoord_pair, phiCoord_pair, prCoord_pair, pthetaCoord_pair,
    pphiCoord_pair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hsθ]; ring_nf; rw [cos_sq' (q 1)]; ring

private theorem cdo_keplerNLSuper (κ k k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (fun y ↦ ![swKJ3 κ k₁ k₂ y, swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y,
      keplerNLKR1 κ k k₁ k₂ k₃ y, keplerNLKR2 κ k k₁ k₂ k₃ y]) (regularOctantOpen κ) :=
  contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiffOn_swKJ3 κ k₁ k₂
    · exact contDiffOn_swKJ1 κ k₂ k₃
    · exact contDiffOn_swKJ2 κ k₁ k₃
    · exact contDiffOn_keplerNLKR1 κ k k₁ k₂ k₃
    · exact contDiffOn_keplerNLKR2 κ k k₁ k₂ k₃

/-- Density of regular points of the five integrals
`(K_{J3}, K_{J1}, K_{J2}, K_{R1}, K_{R2})` on `regularOctantOpen κ`. -/
theorem dense_isRegularPoint_keplerNL_super (κ k k₁ k₂ k₃ : ℝ) :
    Dense {z : regularOctantOpen κ | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin 5 → ℝ)
      ((fun y ↦ ![swKJ3 κ k₁ k₂ y, swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y,
        keplerNLKR1 κ k k₁ k₂ k₃ y, keplerNLKR2 κ k k₁ k₂ k₃ y]) ∘ Subtype.val) z} := by
  let G : PhaseSpace → Fin 5 → ℝ := fun y ↦ ![swKJ3 κ k₁ k₂ y, swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y,
    keplerNLKR1 κ k k₁ k₂ k₃ y, keplerNLKR2 κ k k₁ k₂ k₃ y]
  refine dense_isRegularPoint_of_fiber_poly (cdo_keplerNLSuper κ k k₁ k₂ k₃)
    (mem_regularOctantOpen_snd κ) (fun i ↦ ?_) fun q hq0_mem ↦ ?_
  · fin_cases i
    · exact hasFiberPolyFDeriv_swKJ3 κ k₁ k₂
    · exact hasFiberPolyFDeriv_swKJ1 κ k₂ k₃
    · exact hasFiberPolyFDeriv_swKJ2 κ k₁ k₃
    · exact hasFiberPolyFDeriv_keplerNLKR1 κ k k₁ k₂ k₃
    · exact hasFiberPolyFDeriv_keplerNLKR2 κ k k₁ k₂ k₃
  · have hq0 : IsRegularOctant κ (q, 0) := mem_regularOctantOpen.mp hq0_mem
    have ⟨hhem, hcθ, hcφ, hsφ⟩ := isRegularOctant_iff.mp hq0
    have ⟨hs0, _, hsθ⟩ := isRegularHemisphere_iff.mp hhem
    simp only [rCoord_pair, thetaCoord_pair, phiCoord_pair] at hs0 hsθ hcθ hcφ hsφ
    obtain ⟨pt, hpt_ne, hJ1_pt, hJ2_pt, hc1_ne, hc2_ne⟩ := exists_ne_four_affines
      (a₁ := -sin (q 2)) (b₁ := -(cos (q 1) / sin (q 1) * cos (q 2)))
      (a₂ := cos (q 2)) (b₂ := -(cos (q 1) / sin (q 1) * sin (q 2)))
      (a₃ := -(cos (q 1) * cos (q 2))) (b₃ := sin (q 2) / sin (q 1))
      (a₄ := -(cos (q 1) * sin (q 2))) (b₄ := -(cos (q 2) / sin (q 1)))
      (neg_ne_zero.mpr hsφ) hcφ (neg_ne_zero.mpr (mul_ne_zero hcθ hcφ))
      (neg_ne_zero.mpr (mul_ne_zero hcθ hsφ))
    obtain ⟨pr, hQ1_ne0, hQ2_ne0⟩ := exists_ne_two_affines
      (a₁ := sin (q 2) / sin (q 1) - cos (q 1) * cos (q 2) * pt)
      (b₁ := keplerRL1 κ 0 (q, !₂[0, pt, 1]))
      (a₂ := -(cos (q 2) / sin (q 1)) - cos (q 1) * sin (q 2) * pt)
      (b₂ := keplerRL2 κ 0 (q, !₂[0, pt, 1]))
      (fun h ↦ hc1_ne (by linarith)) (fun h ↦ hc2_ne (by linarith))
    let p₀ : ConfigSpace := !₂[pr, pt, 1]
    let z₀ : PhaseSpace := (q, p₀)
    have hz₀_oct : IsRegularOctant κ z₀ := mem_regularOctantOpen.mp
      (mem_regularOctantOpen_snd κ q 0 p₀ hq0_mem)
    have hz₀ : IsRegularSpherical κ z₀ := hz₀_oct.isRegularSpherical
    have ⟨hs₀, hθ₀⟩ := isRegularSpherical_iff.mp hz₀
    have hJ3_ne : angMomJ3 z₀ ≠ 0 := by simp [z₀, p₀, angMomJ3_def]
    have hJ1_ne : angMomJ1 z₀ ≠ 0 := by
      rw [show z₀ = (q, p₀) from rfl, angMomJ1_def]
      simp only [p₀, thetaCoord_pair, phiCoord_pair, pthetaCoord_pair, pphiCoord_pair,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      intro h; apply hJ1_pt; linarith
    have hJ2_ne : angMomJ2 z₀ ≠ 0 := by
      rw [show z₀ = (q, p₀) from rfl, angMomJ2_def]
      simp only [p₀, thetaCoord_pair, phiCoord_pair, pthetaCoord_pair, pphiCoord_pair,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      intro h; apply hJ2_pt; linarith
    have hQ1_ne : keplerRL1 κ 0 z₀ ≠ 0 := by
      rw [show z₀ = (q, !₂[pr, pt, 1]) from rfl, keplerRL1_zero_affine_pr κ hsθ]
      exact hQ1_ne0
    have hQ2_ne : keplerRL2 κ 0 z₀ ≠ 0 := by
      rw [show z₀ = (q, !₂[pr, pt, 1]) from rfl, keplerRL2_zero_affine_pr κ hsθ]
      exact hQ2_ne0
    let v₀ : Fin 5 → PhaseSpace :=
      ![mkPhase 0 0 0 0 0 1, mkPhase 0 0 0 0 1 0, mkPhase 0 0 1 0 0 0,
        mkPhase 0 0 0 1 0 0, mkPhase 1 0 0 0 0 0]
    let L : Fin 5 → PhaseSpace → ℝ := ![angMomJ3, angMomJ1, angMomJ2, keplerRL1 κ 0, keplerRL2 κ 0]
    let M : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j : Fin 5 ↦
      2 * L i z₀ * fderiv ℝ (L i) z₀ (v₀ j)
    have hMdet : M.det ≠ 0 := by
      intro hdet
      obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hLne : ∀ i : Fin 5, 2 * L i z₀ ≠ 0 := fun i ↦ by
        fin_cases i <;> exact mul_ne_zero two_ne_zero ‹_›
      have hrow (i : Fin 5) : ∑ j : Fin 5, fderiv ℝ (L i) z₀ (v₀ j) * c j = 0 := by
        have hi := congr_fun hc_mul i
        have hsum : 2 * L i z₀ * ∑ j : Fin 5, fderiv ℝ (L i) z₀ (v₀ j) * c j = 0 := by
          simpa [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, mul_assoc] using hi
        exact (mul_eq_zero.mp hsum).resolve_left (hLne i)
      have hJ3j (j : Fin 5) : fderiv ℝ angMomJ3 z₀ (v₀ j) = ![1, 0, 0, 0, 0] j := by
        rw [(hasFDerivAt_angMomJ3 z₀).fderiv]
        fin_cases j <;> simp [v₀]
      have hJ1j (j : Fin 5) : fderiv ℝ angMomJ1 z₀ (v₀ j) =
          ![-(cos (q 1) / sin (q 1)) * cos (q 2), -sin (q 2),
            -cos (q 2) * pt + (cos (q 1) / sin (q 1)) * sin (q 2), 0, 0] j := by
        rw [(hasFDerivAt_angMomJ1 hθ₀).fderiv]
        fin_cases j <;> simp [v₀, z₀, p₀]
      have hJ2j (j : Fin 5) : fderiv ℝ angMomJ2 z₀ (v₀ j) =
          ![-(cos (q 1) / sin (q 1)) * sin (q 2), cos (q 2),
            -sin (q 2) * pt - (cos (q 1) / sin (q 1)) * cos (q 2), 0, 0] j := by
        rw [(hasFDerivAt_angMomJ2 hθ₀).fderiv]
        fin_cases j <;> simp [v₀, z₀, p₀]
      have hc0 : c 0 = 0 := by
        simpa [L, Fin.sum_univ_five, hJ3j] using hrow 0
      have hr1 : (-sin (q 2)) * c 1 +
          (-cos (q 2) * pt + (cos (q 1) / sin (q 1)) * sin (q 2)) * c 2 = 0 := by
        simpa [L, Fin.sum_univ_five, hc0, hJ1j] using hrow 1
      have hr2 : cos (q 2) * c 1 +
          (-sin (q 2) * pt - (cos (q 1) / sin (q 1)) * cos (q 2)) * c 2 = 0 := by
        simpa [L, Fin.sum_univ_five, hc0, hJ2j] using hrow 2
      have hptc2 : pt * c 2 = 0 := by
        linear_combination -cos (q 2) * hr1 - sin (q 2) * hr2 -
          pt * c 2 * sin_sq_add_cos_sq (q 2)
      have hc2 : c 2 = 0 := (mul_eq_zero.mp hptc2).resolve_left hpt_ne
      have hc1 : c 1 = 0 := by
        rw [hc2, mul_zero, add_zero] at hr1 hr2
        linear_combination -sin (q 2) * hr1 + cos (q 2) * hr2 - c 1 * sin_sq_add_cos_sq (q 2)
      have hfdRL1 (w : PhaseSpace) : fderiv ℝ (keplerRL1 κ 0) z₀ w =
          fderiv ℝ (noetherP2 κ) z₀ w * angMomJ3 z₀ + noetherP2 κ z₀ * fderiv ℝ angMomJ3 z₀ w -
            (fderiv ℝ (noetherP3 κ) z₀ w * angMomJ2 z₀ +
              noetherP3 κ z₀ * fderiv ℝ angMomJ2 z₀ w) := by
        have hd2 := differentiableAt_noetherP2 hz₀
        have hd3 := differentiableAt_noetherP3 hs₀
        have hj2 := differentiableAt_angMomJ2 hθ₀
        have hj3 := differentiableAt_angMomJ3 z₀
        have heq : keplerRL1 κ 0 =
            fun y ↦ noetherP2 κ y * angMomJ3 y - noetherP3 κ y * angMomJ2 y :=
          funext fun y ↦ by simp [keplerRL1_def]
        rw [heq, fderiv_fun_sub (hd2.fun_mul hj3) (hd3.fun_mul hj2),
          FunLike.coe_sub, Pi.sub_apply, fderiv_fun_mul hd2 hj3,
          fderiv_fun_mul hd3 hj2]
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hfdRL2 (w : PhaseSpace) : fderiv ℝ (keplerRL2 κ 0) z₀ w =
          fderiv ℝ (noetherP3 κ) z₀ w * angMomJ1 z₀ + noetherP3 κ z₀ * fderiv ℝ angMomJ1 z₀ w -
            (fderiv ℝ (noetherP1 κ) z₀ w * angMomJ3 z₀ +
              noetherP1 κ z₀ * fderiv ℝ angMomJ3 z₀ w) := by
        have hd1 := differentiableAt_noetherP1 hz₀
        have hd3 := differentiableAt_noetherP3 hs₀
        have hj1 := differentiableAt_angMomJ1 hθ₀
        have hj3 := differentiableAt_angMomJ3 z₀
        have heq : keplerRL2 κ 0 =
            fun y ↦ noetherP3 κ y * angMomJ1 y - noetherP1 κ y * angMomJ3 y :=
          funext fun y ↦ by simp [keplerRL2_def]
        rw [heq, fderiv_fun_sub (hd3.fun_mul hj1) (hd1.fun_mul hj3),
          FunLike.coe_sub, Pi.sub_apply, fderiv_fun_mul hd3 hj1,
          fderiv_fun_mul hd1 hj3]
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      let m33 : ℝ := sin (q 2) / sin (q 1) - cos (q 1) * cos (q 2) * pt
      let m34 : ℝ :=
        -(cos (q 2) * (sin (q 1) * pt ^ 2 + 1 / sin (q 1)) / curvatureSine κ (q 0) ^ 2)
      let m43 : ℝ := -(cos (q 1) * sin (q 2) * pt + cos (q 2) / sin (q 1))
      let m44 : ℝ :=
        -(sin (q 2) * (sin (q 1) * pt ^ 2 + 1 / sin (q 1)) / curvatureSine κ (q 0) ^ 2)
      have hM33 : fderiv ℝ (keplerRL1 κ 0) z₀ (v₀ 3) = m33 := by
        rw [hfdRL1, (hasFDerivAt_noetherP2 hz₀).fderiv, (hasFDerivAt_noetherP3 hs₀).fderiv,
          (hasFDerivAt_angMomJ2 hθ₀).fderiv, (hasFDerivAt_angMomJ3 z₀).fderiv,
          noetherP2_def, noetherP3_def, angMomJ2_def, angMomJ3_def]
        simp [v₀, z₀, p₀, m33]; field_simp [hsθ]; ring_nf; rw [cos_sq' (q 1)]; ring
      have hM34 : fderiv ℝ (keplerRL1 κ 0) z₀ (v₀ 4) = m34 := by
        rw [hfdRL1, (hasFDerivAt_noetherP2 hz₀).fderiv, (hasFDerivAt_noetherP3 hs₀).fderiv,
          (hasFDerivAt_angMomJ2 hθ₀).fderiv, (hasFDerivAt_angMomJ3 z₀).fderiv,
          noetherP2_def, noetherP3_def, angMomJ2_def, angMomJ3_def]
        simp [v₀, z₀, p₀, m34]; field_simp [hs₀, hsθ]; ring
      have hM43 : fderiv ℝ (keplerRL2 κ 0) z₀ (v₀ 3) = m43 := by
        rw [hfdRL2, (hasFDerivAt_noetherP1 hz₀).fderiv, (hasFDerivAt_noetherP3 hs₀).fderiv,
          (hasFDerivAt_angMomJ1 hθ₀).fderiv, (hasFDerivAt_angMomJ3 z₀).fderiv,
          noetherP1_def, noetherP3_def, angMomJ1_def, angMomJ3_def]
        simp [v₀, z₀, p₀, m43]; field_simp [hsθ]; ring_nf; rw [cos_sq' (q 1)]; ring
      have hM44 : fderiv ℝ (keplerRL2 κ 0) z₀ (v₀ 4) = m44 := by
        rw [hfdRL2, (hasFDerivAt_noetherP1 hz₀).fderiv, (hasFDerivAt_noetherP3 hs₀).fderiv,
          (hasFDerivAt_angMomJ1 hθ₀).fderiv, (hasFDerivAt_angMomJ3 z₀).fderiv,
          noetherP1_def, noetherP3_def, angMomJ1_def, angMomJ3_def]
        simp [v₀, z₀, p₀, m44]; field_simp [hs₀, hsθ]; ring
      have hr3 : m33 * c 3 + m34 * c 4 = 0 := by
        simpa [L, Fin.sum_univ_five, hc0, hc1, hc2, hM33, hM34] using hrow 3
      have hr4 : m43 * c 3 + m44 * c 4 = 0 := by
        simpa [L, Fin.sum_univ_five, hc0, hc1, hc2, hM43, hM44] using hrow 4
      have hdet2 : m33 * m44 - m34 * m43 =
          -(pt ^ 2 + 1 / sin (q 1) ^ 2) / curvatureSine κ (q 0) ^ 2 := by
        dsimp only [m33, m34, m43, m44]
        field_simp [hs₀, hsθ]
        ring_nf
        rw [cos_sq' (q 2)]
        ring
      have hnum : (pt ^ 2 + 1 / sin (q 1) ^ 2 : ℝ) ≠ 0 := by positivity
      have hdet2_ne : m33 * m44 - m34 * m43 ≠ 0 := by
        rw [hdet2]
        exact div_ne_zero (neg_ne_zero.mpr hnum) (pow_ne_zero 2 hs0)
      have hc3 : c 3 = 0 :=
        mul_left_cancel₀ hdet2_ne (by linear_combination m44 * hr3 - m34 * hr4)
      have hc4 : c 4 = 0 :=
        mul_left_cancel₀ hdet2_ne (by linear_combination -m43 * hr3 + m33 * hr4)
      exact hc_ne (funext fun i ↦ by fin_cases i <;> assumption)
    refine exists_det_ne_zero_of_tendsto_atTop (F := G) (p := fun s : ℝ ↦ s • p₀)
      (v := fun s j ↦ ((v₀ j).1, s • (v₀ j).2))
      ![fun s ↦ s⁻¹ ^ 2, fun s ↦ s⁻¹ ^ 2, fun s ↦ s⁻¹ ^ 2, fun s ↦ s⁻¹ ^ 4, fun s ↦ s⁻¹ ^ 4]
      hMdet fun i j ↦ ?_
    have hcdoV12 : ContDiffOn ℝ ∞
        (fun y ↦ 2 * (k₁ * (yCurv κ y ^ 2 / xCurv κ y ^ 2) +
          k₂ * (xCurv κ y ^ 2 / yCurv κ y ^ 2))) (regularOctantOpen κ) :=
      (contDiffOn_const.mul ((contDiffOn_const.mul ((contDiff_yCurv κ).pow 2 |>.contDiffOn.div
          ((contDiff_xCurv κ).pow 2).contDiffOn fun z hz ↦ pow_ne_zero 2 (xCurv_ne_oct z hz))).add
        (contDiffOn_const.mul ((contDiff_xCurv κ).pow 2 |>.contDiffOn.div
          ((contDiff_yCurv κ).pow 2).contDiffOn fun z hz ↦ pow_ne_zero 2 (yCurv_ne_oct z hz)))))
    have hcdoV23 : ContDiffOn ℝ ∞
        (fun y ↦ 2 * (k₂ * (zCurv κ y ^ 2 / yCurv κ y ^ 2) +
          k₃ * (yCurv κ y ^ 2 / zCurv κ y ^ 2))) (regularOctantOpen κ) :=
      (contDiffOn_const.mul ((contDiffOn_const.mul ((contDiff_zCurv κ).pow 2 |>.contDiffOn.div
          ((contDiff_yCurv κ).pow 2).contDiffOn fun z hz ↦ pow_ne_zero 2 (yCurv_ne_oct z hz))).add
        (contDiffOn_const.mul ((contDiff_yCurv κ).pow 2 |>.contDiffOn.div
          ((contDiff_zCurv κ).pow 2).contDiffOn fun z hz ↦ pow_ne_zero 2 (zCurv_ne_oct z hz)))))
    have hcdoV13 : ContDiffOn ℝ ∞
        (fun y ↦ 2 * (k₁ * (zCurv κ y ^ 2 / xCurv κ y ^ 2) +
          k₃ * (xCurv κ y ^ 2 / zCurv κ y ^ 2))) (regularOctantOpen κ) :=
      (contDiffOn_const.mul ((contDiffOn_const.mul ((contDiff_zCurv κ).pow 2 |>.contDiffOn.div
          ((contDiff_xCurv κ).pow 2).contDiffOn fun z hz ↦ pow_ne_zero 2 (xCurv_ne_oct z hz))).add
        (contDiffOn_const.mul ((contDiff_xCurv κ).pow 2 |>.contDiffOn.div
          ((contDiff_zCurv κ).pow 2).contDiffOn fun z hz ↦ pow_ne_zero 2 (zCurv_ne_oct z hz)))))
    fin_cases i
    · simpa [G, L, M] using tendsto_swKJ_row (a := k₁) (b := k₂) (f := yCurv κ) (g := xCurv κ)
        hq0 (swKJ3_def κ k₁ k₂) (fun z _ ↦ differentiableAt_angMomJ3 z) angMomJ3_fiberHomog
        hcdoV12 fun s y ↦ by
          rw [xCurv_def, xCurv_def, yCurv_def, yCurv_def, rCoord_pair, rCoord_def,
            thetaCoord_pair, thetaCoord_def, phiCoord_pair, phiCoord_def]
          ring
    · simpa [G, L, M] using tendsto_swKJ_row (a := k₂) (b := k₃) (f := zCurv κ) (g := yCurv κ)
        hq0 (swKJ1_def κ k₂ k₃)
        (fun z hz ↦ differentiableAt_angMomJ1 (isRegularSpherical_iff.mp hz.isRegularSpherical).2)
        angMomJ1_fiberHomog hcdoV23 fun s y ↦ by
          rw [yCurv_def, yCurv_def, zCurv_def, zCurv_def, rCoord_pair, rCoord_def,
            thetaCoord_pair, thetaCoord_def, phiCoord_pair, phiCoord_def]
          ring
    · simpa [G, L, M] using tendsto_swKJ_row (a := k₁) (b := k₃) (f := zCurv κ) (g := xCurv κ)
        hq0 (swKJ2_def κ k₁ k₃)
        (fun z hz ↦ differentiableAt_angMomJ2 (isRegularSpherical_iff.mp hz.isRegularSpherical).2)
        angMomJ2_fiberHomog hcdoV13 fun s y ↦ by
          rw [xCurv_def, xCurv_def, zCurv_def, zCurv_def, rCoord_pair, rCoord_def,
            thetaCoord_pair, thetaCoord_def, phiCoord_pair, phiCoord_def]
          ring
    · have hR1 : ∀ y, keplerNLR1 κ k k₁ k₂ k₃ y =
          keplerRL1 κ 0 y + (keplerNLR1 κ k k₁ k₂ k₃ y - keplerRL1 κ 0 y) := fun _ ↦ by ring
      have hcdoVR1 : ContDiffOn ℝ ∞ (fun y ↦ keplerNLR1 κ k k₁ k₂ k₃ y - keplerRL1 κ 0 y)
          (regularOctantOpen κ) := by
        have heq : (fun y ↦ keplerNLR1 κ k k₁ k₂ k₃ y - keplerRL1 κ 0 y) = fun y ↦
            k * (sin (thetaCoord y) * cos (phiCoord y)) +
              2 * curvatureCosine κ (rCoord y) * xCurv κ y *
                (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2) :=
          funext fun y ↦ by rw [keplerNLR1_eq_xCurv, keplerRL1_def, keplerRL1_def]; ring
        rw [heq]
        exact (contDiffOn_const.mul ((contDiff_sin.comp contDiff_thetaCoord).mul
          (contDiff_cos.comp contDiff_phiCoord)).contDiffOn).add
          (cdo_keplerNLRPot (contDiff_xCurv κ))
      simpa [G, L, M] using tendsto_keplerNLKR_row (kc := k₁) hq0 (keplerNLKR1_def κ k k₁ k₂ k₃) hR1
        (fun _ hz ↦ differentiableAt_keplerRL1 hz.isRegularSpherical)
        (keplerRL1_zero_fiberHomog κ) hcdoVR1
        (fun s y ↦ by
          simp only [keplerNLR1_def, keplerRL1_def,
            noetherP2_fiberHomog, noetherP3_fiberHomog, angMomJ2_fiberHomog, angMomJ3_fiberHomog,
            xCurv_def, yCurv_def, zCurv_def, rCoord_def,
            thetaCoord_def, phiCoord_def, pow_zero, one_mul]
          ring)
        (fun _ hz ↦ differentiableAt_keplerNLRad1 hz) (keplerNLRad1_fiberHomog κ)
    · have hR2 : ∀ y, keplerNLR2 κ k k₁ k₂ k₃ y =
          keplerRL2 κ 0 y + (keplerNLR2 κ k k₁ k₂ k₃ y - keplerRL2 κ 0 y) := fun _ ↦ by ring
      have hcdoVR2 : ContDiffOn ℝ ∞ (fun y ↦ keplerNLR2 κ k k₁ k₂ k₃ y - keplerRL2 κ 0 y)
          (regularOctantOpen κ) := by
        have heq : (fun y ↦ keplerNLR2 κ k k₁ k₂ k₃ y - keplerRL2 κ 0 y) = fun y ↦
            k * (sin (thetaCoord y) * sin (phiCoord y)) +
              2 * curvatureCosine κ (rCoord y) * yCurv κ y *
                (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2) :=
          funext fun y ↦ by rw [keplerNLR2_eq_yCurv, keplerRL2_def, keplerRL2_def]; ring
        rw [heq]
        exact (contDiffOn_const.mul ((contDiff_sin.comp contDiff_thetaCoord).mul
          (contDiff_sin.comp contDiff_phiCoord)).contDiffOn).add
          (cdo_keplerNLRPot (contDiff_yCurv κ))
      simpa [G, L, M] using tendsto_keplerNLKR_row (kc := k₂) hq0 (keplerNLKR2_def κ k k₁ k₂ k₃) hR2
        (fun _ hz ↦ differentiableAt_keplerRL2 hz.isRegularSpherical)
        (keplerRL2_zero_fiberHomog κ) hcdoVR2
        (fun s y ↦ by
          simp only [keplerNLR2_def, keplerRL2_def,
            noetherP1_fiberHomog, noetherP3_fiberHomog, angMomJ1_fiberHomog, angMomJ3_fiberHomog,
            xCurv_def, yCurv_def, zCurv_def, rCoord_def,
            thetaCoord_def, phiCoord_def, pow_zero, one_mul]
          ring)
        (fun _ hz ↦ differentiableAt_keplerNLRad2 hz) (keplerNLRad2_fiberHomog κ)

private theorem isMaximallySuperintegrableOn_keplerNL_of {κ k k₁ k₂ k₃ : ℝ}
    {F : PhaseSpace → Fin 3 → ℝ}
    (hInt : (openSympForm (regularOctantOpen κ)).IsIntegrableSystem (F ∘ Subtype.val))
    (hFirst : ∀ i : Fin 3, (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (keplerNLHamiltonian κ k k₁ k₂ k₃ ∘ Subtype.val) ((fun y ↦ F y i) ∘ Subtype.val)) :
    IsMaximallySuperintegrableOn (regularOctantOpen κ) (keplerNLHamiltonian κ k k₁ k₂ k₃) F
      (fun z ↦ ![swKJ3 κ k₁ k₂ z, swKJ1 κ k₂ k₃ z, swKJ2 κ k₁ k₃ z,
        keplerNLKR1 κ k k₁ k₂ k₃ z, keplerNLKR2 κ k k₁ k₂ k₃ z]) where
  integrableSystem := hInt
  firstIntegral_liouville := hFirst
  contMDiff_super :=
    (contMDiffOn_iff_contDiffOn.2 (cdo_keplerNLSuper κ k k₁ k₂ k₃)).comp_contMDiff
      contMDiff_subtype_val Subtype.prop
  firstIntegral_super j := by
    fin_cases j
    · exact isFirstIntegral_swKJ3_keplerNL κ k k₁ k₂ k₃
    · exact isFirstIntegral_swKJ1_keplerNL κ k k₁ k₂ k₃
    · exact isFirstIntegral_swKJ2_keplerNL κ k k₁ k₂ k₃
    · exact isFirstIntegral_keplerNLKR1 κ k k₁ k₂ k₃
    · exact isFirstIntegral_keplerNLKR2 κ k k₁ k₂ k₃
  dense_isRegularPoint_super := dense_isRegularPoint_keplerNL_super κ k k₁ k₂ k₃

/-- Maximal superintegrability (`Prop KNL`) of `keplerNLHamiltonian` via the first Liouville
triple `(H_{K123}(κ), K_{J1}, K_{J2} + K_{J3})` on `regularOctantOpen κ`. -/
theorem isMaximallySuperintegrableOn_keplerNL_1 (κ k k₁ k₂ k₃ : ℝ) :
    IsMaximallySuperintegrableOn (regularOctantOpen κ) (keplerNLHamiltonian κ k k₁ k₂ k₃)
      (fun z ↦ ![keplerNLHamiltonian κ k k₁ k₂ k₃ z, swKJ1 κ k₂ k₃ z,
        swKJ2 κ k₁ k₃ z + swKJ3 κ k₁ k₂ z])
      (fun z ↦ ![swKJ3 κ k₁ k₂ z, swKJ1 κ k₂ k₃ z, swKJ2 κ k₁ k₃ z,
        keplerNLKR1 κ k k₁ k₂ k₃ z, keplerNLKR2 κ k k₁ k₂ k₃ z]) :=
  isMaximallySuperintegrableOn_keplerNL_of (isIntegrableSystem_keplerNL_1 κ k k₁ k₂ k₃) fun i ↦ by
    fin_cases i
    · exact isFirstIntegral_keplerNL_aux (contDiffOn_keplerNLHamiltonian κ k k₁ k₂ k₃)
        fun z _ ↦ pb_self _ z
    · exact isFirstIntegral_swKJ1_keplerNL κ k k₁ k₂ k₃
    · change (openSympForm (regularOctantOpen κ)).IsFirstIntegral
        (keplerNLHamiltonian κ k k₁ k₂ k₃ ∘ Subtype.val)
        ((fun y ↦ swKJ2 κ k₁ k₃ y + swKJ3 κ k₁ k₂ y) ∘ Subtype.val)
      exact isFirstIntegral_keplerNL_aux ((contDiffOn_swKJ2 κ k₁ k₃).add (contDiffOn_swKJ3 κ k₁ k₂))
        fun z hz ↦ by
          rw [pb_add_left _ (diffAt_of_cdo (contDiffOn_swKJ2 κ k₁ k₃) hz)
              (diffAt_of_cdo (contDiffOn_swKJ3 κ k₁ k₂) hz),
            pb_swKJ2_keplerNLHamiltonian hz, pb_swKJ3_keplerNLHamiltonian hz, add_zero]

/-- Maximal superintegrability (`Prop KNL`) of `keplerNLHamiltonian` via the second Liouville
triple `(H_{K123}(κ), K_{J2}, K_{J1} + K_{J3})` on `regularOctantOpen κ`. -/
theorem isMaximallySuperintegrableOn_keplerNL_2 (κ k k₁ k₂ k₃ : ℝ) :
    IsMaximallySuperintegrableOn (regularOctantOpen κ) (keplerNLHamiltonian κ k k₁ k₂ k₃)
      (fun z ↦ ![keplerNLHamiltonian κ k k₁ k₂ k₃ z, swKJ2 κ k₁ k₃ z,
        swKJ1 κ k₂ k₃ z + swKJ3 κ k₁ k₂ z])
      (fun z ↦ ![swKJ3 κ k₁ k₂ z, swKJ1 κ k₂ k₃ z, swKJ2 κ k₁ k₃ z,
        keplerNLKR1 κ k k₁ k₂ k₃ z, keplerNLKR2 κ k k₁ k₂ k₃ z]) :=
  isMaximallySuperintegrableOn_keplerNL_of (isIntegrableSystem_keplerNL_2 κ k k₁ k₂ k₃) fun i ↦ by
    fin_cases i
    · exact isFirstIntegral_keplerNL_aux (contDiffOn_keplerNLHamiltonian κ k k₁ k₂ k₃)
        fun z _ ↦ pb_self _ z
    · exact isFirstIntegral_swKJ2_keplerNL κ k k₁ k₂ k₃
    · change (openSympForm (regularOctantOpen κ)).IsFirstIntegral
        (keplerNLHamiltonian κ k k₁ k₂ k₃ ∘ Subtype.val)
        ((fun y ↦ swKJ1 κ k₂ k₃ y + swKJ3 κ k₁ k₂ y) ∘ Subtype.val)
      exact isFirstIntegral_keplerNL_aux ((contDiffOn_swKJ1 κ k₂ k₃).add (contDiffOn_swKJ3 κ k₁ k₂))
        fun z hz ↦ by
          rw [pb_add_left _ (diffAt_of_cdo (contDiffOn_swKJ1 κ k₂ k₃) hz)
              (diffAt_of_cdo (contDiffOn_swKJ3 κ k₁ k₂) hz),
            pb_swKJ1_keplerNLHamiltonian hz, pb_swKJ3_keplerNLHamiltonian hz, add_zero]

/-- Maximal superintegrability (`Prop KNL`) of `keplerNLHamiltonian` via the third Liouville
triple `(H_{K123}(κ), K_{J3}, K_{J1} + K_{J2})` on `regularOctantOpen κ`. -/
theorem isMaximallySuperintegrableOn_keplerNL_3 (κ k k₁ k₂ k₃ : ℝ) :
    IsMaximallySuperintegrableOn (regularOctantOpen κ) (keplerNLHamiltonian κ k k₁ k₂ k₃)
      (fun z ↦ ![keplerNLHamiltonian κ k k₁ k₂ k₃ z, swKJ3 κ k₁ k₂ z,
        swKJ1 κ k₂ k₃ z + swKJ2 κ k₁ k₃ z])
      (fun z ↦ ![swKJ3 κ k₁ k₂ z, swKJ1 κ k₂ k₃ z, swKJ2 κ k₁ k₃ z,
        keplerNLKR1 κ k k₁ k₂ k₃ z, keplerNLKR2 κ k k₁ k₂ k₃ z]) :=
  isMaximallySuperintegrableOn_keplerNL_of (isIntegrableSystem_keplerNL_3 κ k k₁ k₂ k₃) fun i ↦ by
    fin_cases i
    · exact isFirstIntegral_keplerNL_aux (contDiffOn_keplerNLHamiltonian κ k k₁ k₂ k₃)
        fun z _ ↦ pb_self _ z
    · exact isFirstIntegral_swKJ3_keplerNL κ k k₁ k₂ k₃
    · change (openSympForm (regularOctantOpen κ)).IsFirstIntegral
        (keplerNLHamiltonian κ k k₁ k₂ k₃ ∘ Subtype.val)
        ((fun y ↦ swKJ1 κ k₂ k₃ y + swKJ2 κ k₁ k₃ y) ∘ Subtype.val)
      exact isFirstIntegral_keplerNL_aux ((contDiffOn_swKJ1 κ k₂ k₃).add (contDiffOn_swKJ2 κ k₁ k₃))
        fun z hz ↦ by
          rw [pb_add_left _ (diffAt_of_cdo (contDiffOn_swKJ1 κ k₂ k₃) hz)
              (diffAt_of_cdo (contDiffOn_swKJ2 κ k₁ k₃) hz),
            pb_swKJ1_keplerNLHamiltonian hz, pb_swKJ2_keplerNLHamiltonian hz, add_zero]

/-- Non-vacuity witness: there exists a point in `regularOctantOpen κ` at which the five first
integrals `(K_{J3}, K_{J1}, K_{J2}, K_{R1}, K_{R2})` are functionally independent. -/
theorem exists_keplerNL_five_independent (κ k k₁ k₂ k₃ : ℝ) :
    ∃ z ∈ regularOctantOpen κ, IsFunctionallyIndependentAt
      (fun y ↦ ![swKJ3 κ k₁ k₂ y, swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y,
        keplerNLKR1 κ k k₁ k₂ k₃ y, keplerNLKR2 κ k k₁ k₂ k₃ y]) z :=
  (isMaximallySuperintegrableOn_keplerNL_3 κ k k₁ k₂ k₃).exists_isFunctionallyIndependentAt
    ⟨octantWitness κ 0 0 0, mem_regularOctantOpen.mpr (octantWitness_isRegularOctant κ 0 0 0)⟩

end Papers.arxiv_2109_03716
