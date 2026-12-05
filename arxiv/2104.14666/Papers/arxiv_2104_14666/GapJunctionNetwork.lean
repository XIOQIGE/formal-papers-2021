module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo R. Laing, "The effects of degree
   distributions in random networks of Type-I neurons", arXiv:2104.14666,
   https://arxiv.org/abs/2104.14666, DOI: https://doi.org/10.1103/PhysRevE.103.052305. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2104_14666.ThetaNeuron
public import Papers.arxiv_2104_14666.MorrisLecar

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gap-Junction Coupled QIF and Theta Networks, Pulse Series, and Firing-Rate / Voltage Reductions

This module formalizes under standard Lean axioms Section III of Carlo R. Laing, *"The effects of
degree distributions in random networks of Type-I neurons"*, Phys. Rev. E 103, 052305
(`arXiv:2104.14666`), covering finite gap-junction coupled QIF and theta-neuron networks, the
Fourier series and singular `ε → 0⁺` limit of the regularized gap-junction pulse, the Ott/Antonsen
continuum reduction, the Cayley/Möbius equivalence between order-parameter and firing-rate /
mean-voltage dynamics, neutral assortativity, scale invariance, and quiescent equilibria.

## Main declarations

* `discreteGapJunctionQifVelocity_eq_degree_split`, `discreteGapJunctionThetaVelocityTan`,
  `discreteGapJunctionThetaVelocityReg`, `discreteGapJunctionThetaVelocityTan_eq`,
  `discreteGapJunctionTheta_of_qif`: degree-split QIF network identity, equivalence of tangent and
  sine theta-network formulations, regularized velocity, and reverse QIF-to-theta transformation.
* `pulseRoot`, `pulseFourierCoeff`, `gapExpectedPulse`, `gapLimitingPulseOrderParam`,
  `pulseFourierCoeff_eq_pow`, `hasSum_regularizedGapPulse`, `gapExpectedPulse_eq_tsum`,
  `tendsto_pulseFourierCoeff_zero`, `hasSum_gapLimitingPulseOrderParam`,
  `tendsto_gapExpectedPulse_zero`: Fourier expansion of `q(θ) = sin θ / (1 + cos θ + ε)`, exact
  evaluation of the expected pulse `Q(k', t)`, and singular limit `ε → 0⁺`.
* `gapOrderParamRHS`, `gapPrintedOrderParamRHS`, `gapScaledOrderParamRHS`,
  `ottAntonsen_gapJunction_orderParam_reduction`, `gapScaledOrderParamRHS_ne_printed`,
  `erratum2_twoDegree_counterexample`: Ott/Antonsen reduction of the continuum gap-junction PDE,
  homogeneous agreement, and general plus 2-degree discrepancy when `k ≠ mk`.
* `cayleyOrderToW`, `cayleyWToOrder`, `gapWParamRHS`, `gapFiringRateRHS`, `gapMeanVoltageRHS`,
  `hasDerivAt_gapOrderParam_iff_w`, `hasDerivAt_gapWParam_iff_firingRate_voltage`,
  `hasDerivAt_gapOrderParam_iff_firingRate_voltage`: Cayley bijection, identity `Q = V`, and
  complete equivalence of the `b`, `w`, and `(φ, V)` evolution equations.
* `gapAssortativeCoupling`, `neutralUndirectedAssortativity`, `gapNeutralCoupling`,
  `gapAssortativeCoupling_neutral`, `gapNeutralCoupling_homogeneous_reduction`,
  `gapNeutralCoupling_scale_invariant`, `gapNeutralCoupling_continuous_scale_invariant`,
  `exists_stable_quiescent_fixedPoint_pos_drive`: neutral assortativity, homogeneous 2D reduction,
  degree-scaling invariance, and linearly stable quiescent fixed point at `η₀ = 1 / 2000 > 0`.

## Source correspondence

* `revised.tex` lines 517–565 (`eq:dVdta`, `eq:dth1`, `eq:dth2`):
  `discreteGapJunctionQifVelocity_eq_degree_split`, `discreteGapJunctionThetaVelocityTan`,
  `discreteGapJunctionThetaVelocityTan_eq`, `discreteGapJunctionTheta_of_qif`.
* `revised.tex` lines 580–596, 609–626 (`eq:Q`): `pulseRoot`, `pulseFourierCoeff`,
  `hasSum_regularizedGapPulse`, `gapExpectedPulse_eq_tsum`, `tendsto_gapExpectedPulse_zero`.
* `revised.tex` lines 570–607, 630–654 (`eq:cont`, `eq:v`, `eq:dzdt`, `eq:w`, `eq:dwdt`,
  `eq:dfdt`, `eq:dvdt`): `ottAntonsen_gapJunction_orderParam_reduction`, `cayleyOrderToW`,
  `hasDerivAt_gapOrderParam_iff_w`, `hasDerivAt_gapOrderParam_iff_firingRate_voltage`.
* `revised.tex` lines 655–684 (`eq:T` and Sec. III.B): `gapAssortativeCoupling_neutral`,
  `gapNeutralCoupling_homogeneous_reduction`, `gapNeutralCoupling_scale_invariant`,
  `gapNeutralCoupling_continuous_scale_invariant`, `exists_stable_quiescent_fixedPoint_pos_drive`.

## Formalization Notes

* In `revised.tex` lines 600–601 (`eq:dzdt`), 636 (`eq:dwdt`), and 641–643 (`eq:dfdt`–`eq:dvdt`),
  the self-conductance coefficient from `eq:v` (line 574, `-(g k_{in} / \bar{k}) \sin \theta`) is
  printed without the relative-degree factor `k / \bar{k}` (retaining all-to-all `g` from Ref.
  [25]). They coincide when `k = \bar{k}` (`gapScaledOrderParamRHS_eq_printed`) and differ when
  `g ≠ 0`, `k ≠ \bar{k}`, and `b^2 ≠ 1` (`gapScaledOrderParamRHS_ne_printed`,
  `erratum2_twoDegree_counterexample`). Both `γ = g` and `γ = g * k / mk` are proved in full.
-/

public section

namespace Papers.arxiv_2104_14666

open Complex Filter MeasureTheory Metric Real Set
open scoped BigOperators Topology

/-! ### Section 1: Discrete Gap-Junction QIF and Theta Network Transformations -/

/-- Degree-split representation of the discrete gap-junction QIF velocity separating local leak
`-g * k_j * V_j / kBar` from incoming weighted sum `(g / kBar) * ∑ l, A_{jl} V_l`. -/
theorem discreteGapJunctionQifVelocity_eq_degree_split {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η V : Fin N → ℝ) (j : Fin N) :
    discreteGapJunctionQifVelocity g kBar A η V j =
      η j + V j ^ 2 - g * inDegree A j * V j / kBar + (g / kBar) * ∑ l : Fin N, A j l * V l := by
  rw [discreteGapJunctionQifVelocity_def, inDegree_def]
  have hsum : (∑ l : Fin N, A j l * (V l - V j)) =
      (∑ l : Fin N, A j l * V l) - (∑ l : Fin N, A j l) * V j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsum]; ring

/-- On a synchronized state `V = fun _ ↦ V₀`, discrete QIF gap-junction coupling vanishes. -/
theorem discreteGapJunctionQifVelocity_const {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η : Fin N → ℝ) (V₀ : ℝ) (j : Fin N) :
    discreteGapJunctionQifVelocity g kBar A η (fun _ ↦ V₀) j = qifVelocity (η j) V₀ := by
  rw [discreteGapJunctionQifVelocity_def, qifVelocity_def]
  simp only [sub_self, mul_zero, Finset.sum_const_zero, add_zero]

/-- Tangent-form discrete gap-junction theta-neuron phase velocity before applying the half-angle
identity `tan (θ_j / 2) = sin θ_j / (1 + cos θ_j)`. -/
noncomputable def discreteGapJunctionThetaVelocityTan {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  1 - Real.cos (θ j) + (1 + Real.cos (θ j)) *
    (η j - (g * inDegree A j / kBar) * Real.tan (θ j / 2) +
      (g / kBar) * ∑ l : Fin N, A j l * Real.tan (θ l / 2))
theorem discreteGapJunctionThetaVelocityTan_def {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η θ : Fin N → ℝ) (j : Fin N) :
    discreteGapJunctionThetaVelocityTan g kBar A η θ j = 1 - Real.cos (θ j) + (1 + Real.cos (θ j)) *
      (η j - (g * inDegree A j / kBar) * Real.tan (θ j / 2) +
        (g / kBar) * ∑ l : Fin N, A j l * Real.tan (θ l / 2)) := by rfl
@[simp] theorem discreteGapJunctionThetaVelocityTan_apply {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η θ : Fin N → ℝ) (j : Fin N) :
    discreteGapJunctionThetaVelocityTan g kBar A η θ j = 1 - Real.cos (θ j) + (1 + Real.cos (θ j)) *
      (η j - (g * inDegree A j / kBar) * Real.tan (θ j / 2) +
        (g / kBar) * ∑ l : Fin N, A j l * Real.tan (θ l / 2)) := by rfl

/-- Away from `cos (θ_j / 2) = 0`, tangent-form and sine-form discrete theta velocities agree. -/
theorem discreteGapJunctionThetaVelocityTan_eq {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η θ : Fin N → ℝ) {j : Fin N}
    (hcos : Real.cos (θ j / 2) ≠ 0) :
    discreteGapJunctionThetaVelocityTan g kBar A η θ j =
      discreteGapJunctionThetaVelocity g kBar A η θ j := by
  have hcancel : (1 + Real.cos (θ j)) * (Real.sin (θ j) / (1 + Real.cos (θ j))) = Real.sin (θ j) :=
    mul_div_cancel₀ _ (cos_half_ne_zero_iff.mp hcos)
  rw [discreteGapJunctionThetaVelocityTan_def, discreteGapJunctionThetaVelocity_def,
    inDegree_def, tan_half_eq_sin_div_one_add_cos hcos]
  linear_combination -(g * (∑ l : Fin N, A j l) / kBar) * hcancel

/-- Regularized discrete gap-junction theta velocity replacing `tan (θ_l / 2)` by
`regularizedGapPulse ε (θ_l) = sin θ_l / (1 + cos θ_l + ε)`. -/
noncomputable def discreteGapJunctionThetaVelocityReg {N : ℕ} (g kBar ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  1 - Real.cos (θ j) - (g * inDegree A j / kBar) * Real.sin (θ j) +
    (1 + Real.cos (θ j)) * (η j + (g / kBar) * ∑ l : Fin N, A j l * regularizedGapPulse ε (θ l))
theorem discreteGapJunctionThetaVelocityReg_def {N : ℕ} (g kBar ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η θ : Fin N → ℝ) (j : Fin N) :
    discreteGapJunctionThetaVelocityReg g kBar ε A η θ j =
      1 - Real.cos (θ j) - (g * inDegree A j / kBar) * Real.sin (θ j) + (1 + Real.cos (θ j)) *
        (η j + (g / kBar) * ∑ l : Fin N, A j l * regularizedGapPulse ε (θ l)) := by rfl
@[simp] theorem discreteGapJunctionThetaVelocityReg_apply {N : ℕ} (g kBar ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η θ : Fin N → ℝ) (j : Fin N) :
    discreteGapJunctionThetaVelocityReg g kBar ε A η θ j =
      1 - Real.cos (θ j) - (g * inDegree A j / kBar) * Real.sin (θ j) + (1 + Real.cos (θ j)) *
        (η j + (g / kBar) * ∑ l : Fin N, A j l * regularizedGapPulse ε (θ l)) := by rfl

/-- Representation of `discreteGapJunctionThetaVelocityReg` via `gapJunctionPhaseVelocity`. -/
theorem discreteGapJunctionThetaVelocityReg_eq_phaseVelocity {N : ℕ} (g kBar ε : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η θ : Fin N → ℝ) (j : Fin N) :
    discreteGapJunctionThetaVelocityReg g kBar ε A η θ j =
      gapJunctionPhaseVelocity (g * inDegree A j / kBar)
        (η j + (g / kBar) * ∑ l : Fin N, A j l * regularizedGapPulse ε (θ l)) (θ j) := by
  rw [discreteGapJunctionThetaVelocityReg_def, gapJunctionPhaseVelocity_def]

/-- For `0 < ε`, `discreteGapJunctionThetaVelocityReg` is globally continuous on `Fin N → ℝ`. -/
theorem continuous_discreteGapJunctionThetaVelocityReg {N : ℕ} (g kBar : ℝ) {ε : ℝ}
    (hε : 0 < ε) (A : Matrix (Fin N) (Fin N) ℝ) (η : Fin N → ℝ) (j : Fin N) :
    Continuous (fun θ : Fin N → ℝ ↦ discreteGapJunctionThetaVelocityReg g kBar ε A η θ j) := by
  have hpulse := continuous_regularizedGapPulse hε
  rw [funext (fun θ ↦ discreteGapJunctionThetaVelocityReg_def g kBar ε A η θ j)]; fun_prop

/-- When `cos (θ_l / 2) ≠ 0` for all `l`, the regularized theta velocity converges as `ε → 0` to
`discreteGapJunctionThetaVelocity`. -/
theorem tendsto_discreteGapJunctionThetaVelocityReg_zero {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η θ : Fin N → ℝ) (j : Fin N)
    (hcos : ∀ l : Fin N, Real.cos (θ l / 2) ≠ 0) :
    Tendsto (fun ε : ℝ ↦ discreteGapJunctionThetaVelocityReg g kBar ε A η θ j)
      (𝓝 0) (𝓝 (discreteGapJunctionThetaVelocity g kBar A η θ j)) := by
  have hsum : ∀ s : Finset (Fin N),
      Tendsto (fun ε : ℝ ↦ ∑ l ∈ s, A j l * regularizedGapPulse ε (θ l))
        (𝓝 0) (𝓝 (∑ l ∈ s, A j l * Real.tan (θ l / 2))) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert l s hl ih =>
      simp_rw [Finset.sum_insert hl]
      exact (tendsto_const_nhds.mul (tendsto_regularizedGapPulse_zero (hcos l))).add ih
  have h1 := ((hsum Finset.univ).const_mul (g / kBar)).const_add (η j)
  have h2 := (h1.const_mul (1 + Real.cos (θ j))).const_add
    (1 - Real.cos (θ j) - (g * inDegree A j / kBar) * Real.sin (θ j))
  simpa only [discreteGapJunctionThetaVelocityReg_def, discreteGapJunctionThetaVelocity_def,
    inDegree_def] using h2

/-- **Reverse QIF-to-Theta Network Transformation**: if `V : Fin N → ℝ → ℝ` solves the discrete
gap-junction QIF ODE at neuron `j` and time `t`, then `θ l s := 2 * arctan (V l s)` satisfies
`tan (θ j t / 2) = V j t`, `cos (θ j t / 2) ≠ 0`, and solves the discrete gap-junction theta ODE. -/
theorem discreteGapJunctionTheta_of_qif {N : ℕ} (g kBar : ℝ)
    (A : Matrix (Fin N) (Fin N) ℝ) (η : Fin N → ℝ) (V : Fin N → ℝ → ℝ) {j : Fin N} {t : ℝ}
    (hV : HasDerivAt (V j) (discreteGapJunctionQifVelocity g kBar A η (fun l ↦ V l t) j) t) :
    let θ : Fin N → ℝ → ℝ := fun l s ↦ 2 * Real.arctan (V l s)
    Real.tan (θ j t / 2) = V j t ∧ Real.cos (θ j t / 2) ≠ 0 ∧
      HasDerivAt (θ j) (discreteGapJunctionThetaVelocity g kBar A η (fun l ↦ θ l t) j) t ∧
      HasDerivAt (θ j) (discreteGapJunctionThetaVelocityTan g kBar A η (fun l ↦ θ l t) j) t := by
  intro θ
  have hhalf : ∀ l : Fin N, θ l t / 2 = Real.arctan (V l t) := fun l ↦ by dsimp [θ]; ring
  have htan : ∀ l : Fin N, Real.tan (θ l t / 2) = V l t := fun l ↦ by rw [hhalf l, Real.tan_arctan]
  have hcos : Real.cos (θ j t / 2) ≠ 0 := by rw [hhalf j]; exact (Real.cos_arctan_pos (V j t)).ne'
  have hθ_deriv : HasDerivAt (θ j)
      (discreteGapJunctionThetaVelocity g kBar A η (fun l ↦ θ l t) j) t := by
    convert hV.arctan.const_mul 2 using 1
    set x := V j t
    have hx_pos : 0 < 1 + x ^ 2 := by positivity
    have hx_ne : 1 + x ^ 2 ≠ 0 := hx_pos.ne'
    have hsqrt_ne : Real.sqrt (1 + (V j t) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    have hcos2 : Real.cos (θ j t) = (1 - x ^ 2) / (1 + x ^ 2) := by
      dsimp [θ, x]; rw [Real.cos_two_mul, Real.cos_sq_arctan]; field_simp; ring
    have hsin2 : Real.sin (θ j t) = 2 * x / (1 + x ^ 2) := by
      dsimp [θ, x]; rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
      field_simp [hsqrt_ne, hx_ne]; rw [Real.sq_sqrt hx_pos.le]
    have hsum_tan : (∑ l : Fin N, A j l * Real.tan (θ l t / 2)) = ∑ l : Fin N, A j l * V l t :=
      Finset.sum_congr rfl fun l _ ↦ by rw [htan l]
    have hsum_diff : (∑ l : Fin N, A j l * (V l t - V j t)) =
        (∑ l : Fin N, A j l * V l t) - (∑ l : Fin N, A j l) * V j t := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [discreteGapJunctionThetaVelocity_def, discreteGapJunctionQifVelocity_def,
      hcos2, hsin2, hsum_tan, hsum_diff]
    dsimp only [x]; field_simp [hx_ne]; ring
  exact ⟨htan j, hcos, hθ_deriv, by
    rwa [discreteGapJunctionThetaVelocityTan_eq g kBar A η (fun l ↦ θ l t) hcos]⟩

/-! ### Section 2: Regularized Pulse Fourier Series and Singular `ε → 0⁺` Limit -/

/-- Characteristic disk root `√(2ε + ε^2) - 1 - ε` of the regularized gap-junction pulse. -/
noncomputable def pulseRoot (ε : ℝ) : ℝ := Real.sqrt (2 * ε + ε ^ 2) - 1 - ε
theorem pulseRoot_def (ε : ℝ) : pulseRoot ε = Real.sqrt (2 * ε + ε ^ 2) - 1 - ε := by rfl
@[simp] theorem pulseRoot_apply (ε : ℝ) : pulseRoot ε = Real.sqrt (2 * ε + ε ^ 2) - 1 - ε := by rfl

/-- Complex `m`-th Fourier coefficient `c_m` of the regularized gap-junction pulse `q(θ)`. -/
noncomputable def pulseFourierCoeff (ε : ℝ) (m : ℕ) : ℂ :=
  Complex.I * (((pulseRoot ε : ℂ) ^ (m + 1) - (pulseRoot ε : ℂ) ^ (m - 1)) /
    (2 * ↑(Real.sqrt (2 * ε + ε ^ 2))))
theorem pulseFourierCoeff_def (ε : ℝ) (m : ℕ) :
    pulseFourierCoeff ε m = Complex.I *
      (((pulseRoot ε : ℂ) ^ (m + 1) - (pulseRoot ε : ℂ) ^ (m - 1)) /
        (2 * ↑(Real.sqrt (2 * ε + ε ^ 2)))) := by rfl
@[simp] theorem pulseFourierCoeff_apply (ε : ℝ) (m : ℕ) :
    pulseFourierCoeff ε m = Complex.I *
      (((pulseRoot ε : ℂ) ^ (m + 1) - (pulseRoot ε : ℂ) ^ (m - 1)) /
        (2 * ↑(Real.sqrt (2 * ε + ε ^ 2)))) := by rfl

private lemma pulseRoot_quad {ε : ℝ} (hε : 0 < ε) :
    pulseRoot ε ^ 2 + 2 * (1 + ε) * pulseRoot ε + 1 = 0 := by
  have hsq : (pulseRoot ε + 1 + ε) ^ 2 = 2 * ε + ε ^ 2 := by
    rw [pulseRoot_def, show Real.sqrt (2 * ε + ε ^ 2) - 1 - ε + 1 + ε =
      Real.sqrt (2 * ε + ε ^ 2) by ring, Real.sq_sqrt (by positivity)]
  linear_combination hsq

private lemma pulseRoot_sq_sub_one {ε : ℝ} (hε : 0 < ε) :
    pulseRoot ε ^ 2 - 1 = 2 * Real.sqrt (2 * ε + ε ^ 2) * pulseRoot ε := by
  have hsq : Real.sqrt (2 * ε + ε ^ 2) ^ 2 = 2 * ε + ε ^ 2 := Real.sq_sqrt (by positivity)
  rw [pulseRoot_def]; linear_combination -hsq

/-- For `0 < ε`, the characteristic root `pulseRoot ε` lies strictly in `(-1, 0)`. -/
theorem pulseRoot_bounds {ε : ℝ} (hε : 0 < ε) : -1 < pulseRoot ε ∧ pulseRoot ε < 0 := by
  rw [pulseRoot_def]
  have hlo : ε < Real.sqrt (2 * ε + ε ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hhi : Real.sqrt (2 * ε + ε ^ 2) < 1 + ε := by
    conv_rhs => rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + ε)]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  exact ⟨by linarith, by linarith⟩

/-- For `0 < ε`, `pulseRoot ε` lies strictly inside the open complex unit disk. -/
theorem norm_pulseRoot_lt_one {ε : ℝ} (hε : 0 < ε) : ‖(pulseRoot ε : ℂ)‖ < 1 := by
  rcases pulseRoot_bounds hε with ⟨hlo, hhi⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hlo, by linarith⟩

/-- Factorization of `1 + ε + cos θ` as a norm square on the unit circle for `0 < ε`. -/
theorem one_add_eps_add_cos_eq_norm_sq {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    1 + ε + Real.cos θ = -(1 / (2 * pulseRoot ε)) *
      ‖1 - ↑(pulseRoot ε) * Complex.exp (Complex.I * ↑θ)‖ ^ 2 := by
  have hr_ne : pulseRoot ε ≠ 0 := (pulseRoot_bounds hε).2.ne
  have hexp : Complex.exp (Complex.I * ↑θ) = ↑(Real.cos θ) + Complex.I * ↑(Real.sin θ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hnsq : ‖1 - ↑(pulseRoot ε) * Complex.exp (Complex.I * ↑θ)‖ ^ 2 =
      1 + pulseRoot ε ^ 2 - 2 * pulseRoot ε * Real.cos θ := by
    rw [← Complex.normSq_eq_norm_sq, hexp]
    have hre : (1 - ↑(pulseRoot ε) * (↑(Real.cos θ) + Complex.I * ↑(Real.sin θ))).re =
        1 - pulseRoot ε * Real.cos θ := by simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have him : (1 - ↑(pulseRoot ε) * (↑(Real.cos θ) + Complex.I * ↑(Real.sin θ))).im =
        -(pulseRoot ε * Real.sin θ) := by simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    rw [Complex.normSq_apply, hre, him]
    linear_combination (pulseRoot ε ^ 2) * Real.sin_sq_add_cos_sq θ
  rw [hnsq]; field_simp [hr_ne]; linear_combination pulseRoot_quad hε

/-- **Algebraic Simplification of `pulseFourierCoeff`**: for `0 < ε` and `1 ≤ m`,
`pulseFourierCoeff ε m = i * (pulseRoot ε)^m`. -/
theorem pulseFourierCoeff_eq_pow {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    pulseFourierCoeff ε m = Complex.I * (pulseRoot ε : ℂ) ^ m := by
  rw [pulseFourierCoeff_def]; congr 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; simp only [Nat.add_sub_cancel_left]
  have hs_ne : (2 * ↑(Real.sqrt (2 * ε + ε ^ 2)) : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hsq_c : (pulseRoot ε : ℂ) ^ 2 - 1 =
      2 * ↑(Real.sqrt (2 * ε + ε ^ 2)) * (pulseRoot ε : ℂ) := by
    exact_mod_cast pulseRoot_sq_sub_one hε
  have hnum : (pulseRoot ε : ℂ) ^ (1 + k + 1) - (pulseRoot ε : ℂ) ^ k =
      (2 * ↑(Real.sqrt (2 * ε + ε ^ 2))) * (pulseRoot ε : ℂ) ^ (1 + k) := by
    rw [show 1 + k + 1 = k + 2 by omega, pow_add,
      show (pulseRoot ε : ℂ) ^ k * (pulseRoot ε : ℂ) ^ 2 - (pulseRoot ε : ℂ) ^ k =
        (pulseRoot ε : ℂ) ^ k * ((pulseRoot ε : ℂ) ^ 2 - 1) by ring, hsq_c, add_comm 1 k,
      pow_succ]; ring
  rw [hnum, mul_div_cancel_left₀ _ hs_ne]

private noncomputable def pulseHolomorphicKernel (ε : ℝ) (w : ℂ) : ℂ :=
  Complex.I * ↑(pulseRoot ε) * w / (1 - ↑(pulseRoot ε) * w)

private lemma one_sub_pulseRoot_mul_ne_zero {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 - ↑(pulseRoot ε) * w ≠ 0 := fun h0 ↦ by
  have hn := congrArg (‖·‖) (sub_eq_zero.mp h0); rw [norm_one, norm_mul] at hn
  linarith [(mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_lt
    (by rw [mul_one]; exact norm_pulseRoot_lt_one hε)]

private lemma hasSum_pulseHolomorphicKernel {ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ pulseFourierCoeff ε (n + 1) * w ^ (n + 1))
      (pulseHolomorphicKernel ε w) := by
  set z : ℂ := ↑(pulseRoot ε) * w
  have hz : ‖z‖ < 1 := by
    dsimp [z]; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans_lt
      (by rw [mul_one]; exact norm_pulseRoot_lt_one hε)
  convert (hasSum_geometric_of_norm_lt_one hz).mul_left (Complex.I * z) using 1
  · ext n; rw [pulseFourierCoeff_eq_pow hε (Nat.le_add_left 1 n)]
    dsimp [z]; rw [mul_pow, pow_succ]; ring
  · dsimp [pulseHolomorphicKernel, z]; ring

private lemma hasSum_star_complex {f : ℕ → ℂ} {S : ℂ} (hf : HasSum f S) :
    HasSum (fun n : ℕ ↦ star (f n)) (star S) := by
  convert Complex.conjCLE.toContinuousLinearMap.hasSum hf using 1
  · ext n; simp [RCLike.star_def]
  · simp [RCLike.star_def]

private lemma two_mul_re_pulseHolomorphicKernel_exp {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    2 * (pulseHolomorphicKernel ε (Complex.exp (Complex.I * ↑θ))).re =
      regularizedGapPulse ε θ := by
  set r := pulseRoot ε; set ζ := Complex.exp (Complex.I * ↑θ)
  have hr_ne : pulseRoot ε ≠ 0 := (pulseRoot_bounds hε).2.ne
  have hζ_norm : ‖ζ‖ = 1 := by dsimp [ζ]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hden_ne : 1 - ↑r * ζ ≠ 0 := one_sub_pulseRoot_mul_ne_zero hε hζ_norm.le
  have hdiv : pulseHolomorphicKernel ε ζ =
      ((Complex.I * ↑r * ζ) * star (1 - ↑r * ζ)) / ↑(‖1 - ↑r * ζ‖ ^ 2) := by
    dsimp [pulseHolomorphicKernel, r]
    rw [← mul_div_mul_right (Complex.I * ↑r * ζ) (1 - ↑r * ζ) (star_ne_zero.mpr hden_ne),
      RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hζ_mul : ζ * star ζ = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]; norm_num
  have hexp : ζ = ↑(Real.cos θ) + Complex.I * ↑(Real.sin θ) := by
    dsimp [ζ]; rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hnum_re : ((Complex.I * ↑r * ζ) * star (1 - ↑r * ζ)).re = -r * Real.sin θ := by
    have hexpand : (Complex.I * ↑r * ζ) * star (1 - ↑r * ζ) =
        Complex.I * ↑r * ζ - Complex.I * ↑(r ^ 2) * (ζ * star ζ) := by
      simp only [star_sub, star_one, star_mul, RCLike.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [hexpand, hζ_mul, mul_one, hexp]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin, pow_two]
  have hden_eq : ‖1 - ↑r * ζ‖ ^ 2 = -2 * r * (1 + Real.cos θ + ε) := by
    have h1 := congrArg (fun x ↦ -2 * pulseRoot ε * x) (one_add_eps_add_cos_eq_norm_sq hε θ)
    dsimp only [r, ζ]
    have hcancel : -2 * pulseRoot ε * (-(1 / (2 * pulseRoot ε)) *
        ‖1 - ↑(pulseRoot ε) * Complex.exp (Complex.I * ↑θ)‖ ^ 2) =
        ‖1 - ↑(pulseRoot ε) * Complex.exp (Complex.I * ↑θ)‖ ^ 2 := by field_simp [hr_ne]
    linarith
  rw [hdiv, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, ← div_eq_mul_inv,
    hnum_re, hden_eq, regularizedGapPulse_def]
  have hc_pos : 0 < 1 + Real.cos θ + ε := by linarith [Real.neg_one_le_cos θ]
  dsimp only [r]; field_simp [hr_ne, hc_pos.ne']

/-- **Fourier Series Expansion of `regularizedGapPulse`**: for all `0 < ε` and `θ : ℝ`,
`regularizedGapPulse ε θ = ∑_{m=1}^∞ (c_m e^{i m θ} + c.c.)`. -/
theorem hasSum_regularizedGapPulse {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    HasSum (fun n : ℕ ↦
      pulseFourierCoeff ε (n + 1) * Complex.exp (Complex.I * ↑(n + 1) * ↑θ) +
        star (pulseFourierCoeff ε (n + 1) * Complex.exp (Complex.I * ↑(n + 1) * ↑θ)))
      (regularizedGapPulse ε θ : ℂ) := by
  set ζ : ℂ := Complex.exp (Complex.I * ↑θ)
  have hζ_norm : ‖ζ‖ ≤ 1 := by dsimp [ζ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hpos' : HasSum
      (fun n : ℕ ↦ pulseFourierCoeff ε (n + 1) * Complex.exp (Complex.I * ↑(n + 1) * ↑θ))
      (pulseHolomorphicKernel ε ζ) := by
    convert hasSum_pulseHolomorphicKernel hε hζ_norm using 2 with n
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring
  convert hpos'.add (hasSum_star_complex hpos') using 1
  have hre := two_mul_re_pulseHolomorphicKernel_exp hε θ
  exact Complex.ext (by simp [RCLike.star_def, ← hre]; ring) (by simp [RCLike.star_def])

/-- Expected value `Q = ∫ η, ∫ θ in 0..2π, f(η, θ) q(θ) dθ dη` of the regularized pulse. -/
noncomputable def gapExpectedPulse (η₀ Δ ε : ℝ) (α : ℝ → ℂ) : ℝ :=
  ∫ η : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
    ottAntonsenJointDensity η₀ Δ α θ η * regularizedGapPulse ε θ
theorem gapExpectedPulse_def (η₀ Δ ε : ℝ) (α : ℝ → ℂ) :
    gapExpectedPulse η₀ Δ ε α = ∫ η : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ottAntonsenJointDensity η₀ Δ α θ η * regularizedGapPulse ε θ := by rfl
@[simp] theorem gapExpectedPulse_apply (η₀ Δ ε : ℝ) (α : ℝ → ℂ) :
    gapExpectedPulse η₀ Δ ε α = ∫ η : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ottAntonsenJointDensity η₀ Δ α θ η * regularizedGapPulse ε θ := by rfl

private lemma ottAntonsenPhaseDensity_eq_poisson (α : ℂ) (θ : ℝ) :
    ottAntonsenPhaseDensity α θ = (1 / (2 * Real.pi)) * poissonKernel 0 α (circleMap 0 1 θ) := by
  have hmul : Complex.exp (Complex.I * ↑θ) * (1 - α * Complex.exp (-Complex.I * ↑θ)) =
      Complex.exp (Complex.I * ↑θ) - α := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (Complex.exp (Complex.I * ↑θ)) α, mul_assoc,
      ← Complex.exp_add, (by ring : Complex.I * ↑θ + -Complex.I * ↑θ = 0), Complex.exp_zero,
      mul_one]
  have hnorm : ‖1 - α * Complex.exp (-Complex.I * ↑θ)‖ = ‖Complex.exp (Complex.I * ↑θ) - α‖ := by
    rw [← hmul, norm_mul, mul_comm Complex.I ↑θ, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [ottAntonsenPhaseDensity_def, poissonKernel_def, hnorm]; simp [circleMap, mul_comm]

/-- Closed-form Poisson evaluation of the phase-averaged regularized pulse against
`ottAntonsenPhaseDensity α` for `‖α‖ < 1` and `0 < ε`. -/
theorem integral_ottAntonsenPhaseDensity_mul_regularizedGapPulse {α : ℂ} (hα : ‖α‖ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ottAntonsenPhaseDensity α θ * regularizedGapPulse ε θ) =
      2 * (Complex.I * ↑(pulseRoot ε) * α / (1 - ↑(pulseRoot ε) * α)).re := by
  have hd_closed : ∀ w ∈ closedBall (0 : ℂ) 1,
      DifferentiableAt ℂ (pulseHolomorphicKernel ε) w := fun w hw ↦ by
    rw [mem_closedBall_zero_iff] at hw
    have hden := one_sub_pulseRoot_mul_ne_zero hε hw
    change DifferentiableAt ℂ
      (fun z ↦ Complex.I * ↑(pulseRoot ε) * z / (1 - ↑(pulseRoot ε) * z)) w
    fun_prop (disch := exact hden)
  have hdf : DiffContOnCl ℂ (pulseHolomorphicKernel ε) (ball 0 1) :=
    ⟨fun w hw ↦ (hd_closed w (ball_subset_closedBall hw)).differentiableWithinAt,
      fun w hw ↦ (hd_closed w (closure_ball_subset_closedBall hw)).continuousAt.continuousWithinAt⟩
  have hp := hdf.circleAverage_poissonKernel_smul (by simpa using hα : α ∈ ball (0 : ℂ) 1)
  rw [Real.circleAverage_def] at hp
  have hsmul : (2 * Real.pi)⁻¹ • (∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 α (circleMap 0 1 θ) • pulseHolomorphicKernel ε (circleMap 0 1 θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (ottAntonsenPhaseDensity α θ : ℂ) *
        pulseHolomorphicKernel ε (Complex.exp (Complex.I * ↑θ)) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [ottAntonsenPhaseDensity_eq_poisson, show circleMap 0 1 θ = Complex.exp (Complex.I * ↑θ) by
      simp [circleMap, mul_comm], real_smul, real_smul]; push_cast; ring
  have hcpx := hsmul.symm.trans hp
  have hint : IntervalIntegrable (fun θ : ℝ ↦ (ottAntonsenPhaseDensity α θ : ℂ) *
      pulseHolomorphicKernel ε (Complex.exp (Complex.I * ↑θ))) volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
    have hcont_P : Continuous (ottAntonsenPhaseDensity α) := by
      rw [funext (ottAntonsenPhaseDensity_eq_poisson α)]
      refine continuous_const.mul ?_
      simp only [poissonKernel_def, sub_zero, norm_circleMap_zero, abs_one, one_pow]
      refine continuous_const.div (((continuous_circleMap 0 1).sub continuous_const).norm.pow 2)
        fun θ ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h0 ↦ ?_)
      have hn := congrArg (‖·‖) (sub_eq_zero.mp h0)
      rw [norm_circleMap_zero, abs_one] at hn; linarith
    have hcont_K : Continuous (fun θ : ℝ ↦
        pulseHolomorphicKernel ε (Complex.exp (Complex.I * ↑θ))) := by
      dsimp [pulseHolomorphicKernel]
      refine (continuous_const.mul (by fun_prop)).div (continuous_const.sub (by fun_prop))
        fun θ ↦ one_sub_pulseRoot_mul_ne_zero hε ?_
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    exact (Complex.continuous_ofReal.comp hcont_P).mul hcont_K
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at hcomm
  have hre : 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi), ((ottAntonsenPhaseDensity α θ : ℂ) *
      pulseHolomorphicKernel ε (Complex.exp (Complex.I * ↑θ))).re) =
      2 * (pulseHolomorphicKernel ε α).re := by rw [hcomm, hcpx]
  rw [← intervalIntegral.integral_const_mul] at hre
  refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans hre
  rw [Complex.re_ofReal_mul, ← two_mul_re_pulseHolomorphicKernel_exp hε θ]; ring

private lemma gapExpectedPulse_eq_closed_form (η₀ : ℝ) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    {α : ℂ → ℂ} (hcont : ContinuousOn α {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ α {z : ℂ | 0 < z.im})
    (hbdd : ∃ r₀ < 1, ∀ z : ℂ, 0 ≤ z.im → ‖α z‖ ≤ r₀) :
    gapExpectedPulse η₀ Δ ε (fun x : ℝ ↦ α ↑x) =
      2 * (pulseHolomorphicKernel ε (α (↑η₀ + ↑Δ * Complex.I))).re := by
  obtain ⟨r₀, hr1, hr⟩ := hbdd; set G : ℂ → ℂ := fun z ↦ 2 * pulseHolomorphicKernel ε (α z)
  have hr_abs : |pulseRoot ε| < 1 :=
    abs_lt.mpr ⟨(pulseRoot_bounds hε).1, by linarith [(pulseRoot_bounds hε).2]⟩
  have hden_ge : ∀ z : ℂ, 0 ≤ z.im → 1 - |pulseRoot ε| ≤ ‖1 - ↑(pulseRoot ε) * α z‖ := fun z hz ↦ by
    have htri := norm_sub_norm_le (1 : ℂ) (↑(pulseRoot ε) * α z)
    have hmul : ‖(pulseRoot ε : ℂ) * α z‖ ≤ |pulseRoot ε| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ((hr z hz).trans hr1.le) (abs_nonneg _)).trans_eq (mul_one _)
    rw [norm_one] at htri; linarith
  have hden_ne : ∀ z : ℂ, 0 ≤ z.im → 1 - ↑(pulseRoot ε) * α z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp ((sub_pos.mpr hr_abs).trans_le (hden_ge z hz))
  have hG_cont : ContinuousOn G {z : ℂ | 0 ≤ z.im} := continuousOn_const.mul <|
    (continuousOn_const.mul hcont).div (continuousOn_const.sub (continuousOn_const.mul hcont))
      hden_ne
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} := (differentiableOn_const _).mul <|
    ((differentiableOn_const _).mul hdiff).div
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul hdiff)) fun z hz ↦
        hden_ne z hz.le
  have hG_bdd : ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ M := ⟨2 / (1 - |pulseRoot ε|), fun z hz ↦ by
    dsimp [G, pulseHolomorphicKernel]
    rw [norm_mul, norm_div, Complex.norm_ofNat, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, ← mul_div_assoc]
    exact div_le_div₀ zero_le_two
      (by
        nlinarith [(hr z hz).trans hr1.le, hr_abs.le, abs_nonneg (pulseRoot ε),
          norm_nonneg (α z)])
      (sub_pos.mpr hr_abs) (hden_ge z hz)⟩
  have hcomm := Complex.reCLM.integral_comp_comm
    (integrable_uhp_mul_lorentzianPdf η₀ hΔ hG_cont hG_bdd)
  simp only [Complex.reCLM_apply] at hcomm
  have hlhs : (fun η : ℝ ↦ (G ↑η * (lorentzianPdf η₀ Δ η : ℂ)).re) = fun η : ℝ ↦
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α ↑x) θ η * regularizedGapPulse ε θ := by
    ext η; have hlt : ‖α ↑η‖ < 1 := (hr ↑η (by simp)).trans_lt hr1
    have hcongr : (fun θ : ℝ ↦
        ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α ↑x) θ η * regularizedGapPulse ε θ) =
        fun θ : ℝ ↦ lorentzianPdf η₀ Δ η *
          (ottAntonsenPhaseDensity (α ↑η) θ * regularizedGapPulse ε θ) := by
      ext θ; rw [ottAntonsenJointDensity_def]; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_ottAntonsenPhaseDensity_mul_regularizedGapPulse hlt hε]
    dsimp [G, pulseHolomorphicKernel]
    rw [Complex.re_mul_ofReal, show (2 : ℂ) = ↑(2 : ℝ) by norm_num, Complex.re_ofReal_mul]; ring
  rw [gapExpectedPulse_def, ← hlhs, hcomm,
    integral_uhp_mul_lorentzianPdf η₀ hΔ hG_cont hG_diff hG_bdd]
  dsimp [G]; rw [show (2 : ℂ) = ↑(2 : ℝ) by norm_num, Complex.re_ofReal_mul]

/-- **Expected Pulse Power-Series Theorem**: for `0 < Δ`, `0 < ε`, and any UHP-holomorphic
`α : ℂ → ℂ` uniformly bounded by `r₀ < 1`, `gapExpectedPulse` equals `∑_{m=1}^∞ (c_m b^m + c.c.)`
at `b = α (η₀ + i Δ)`. -/
theorem gapExpectedPulse_eq_tsum (η₀ : ℝ) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) {α : ℂ → ℂ}
    (hcont : ContinuousOn α {z : ℂ | 0 ≤ z.im}) (hdiff : DifferentiableOn ℂ α {z : ℂ | 0 < z.im})
    (hbdd : ∃ r₀ < 1, ∀ z : ℂ, 0 ≤ z.im → ‖α z‖ ≤ r₀) :
    (gapExpectedPulse η₀ Δ ε (fun x : ℝ ↦ α ↑x) : ℂ) = ∑' n : ℕ,
      (pulseFourierCoeff ε (n + 1) * α (↑η₀ + ↑Δ * Complex.I) ^ (n + 1) +
        star (pulseFourierCoeff ε (n + 1) * α (↑η₀ + ↑Δ * Complex.I) ^ (n + 1))) := by
  set b := α (↑η₀ + ↑Δ * Complex.I)
  have hb : ‖b‖ ≤ 1 := (norm_uhp_orderParam_lt_one η₀ hΔ hbdd).le
  have hsum := (hasSum_pulseHolomorphicKernel hε hb).add
    (hasSum_star_complex (hasSum_pulseHolomorphicKernel hε hb))
  rw [gapExpectedPulse_eq_closed_form η₀ hΔ hε hcont hdiff hbdd]; conv_rhs => rw [hsum.tsum_eq]
  dsimp only [b]; exact Complex.ext (by simp [RCLike.star_def]; ring) (by simp [RCLike.star_def])

/-- **Singular Limit of `pulseFourierCoeff`**: for `1 ≤ m`, `c_m(ε) → i (-1)^m` as `ε → 0⁺`. -/
theorem tendsto_pulseFourierCoeff_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun ε : ℝ ↦ pulseFourierCoeff ε m) (𝓝[>] 0) (𝓝 (Complex.I * (-1 : ℂ) ^ m)) := by
  have hc : Continuous (fun ε : ℝ ↦ Complex.I * (pulseRoot ε : ℂ) ^ m) := by
    rw [show (fun ε : ℝ ↦ Complex.I * (pulseRoot ε : ℂ) ^ m) =
      fun ε ↦ Complex.I * (↑(pulseRoot ε)) ^ m from rfl, funext pulseRoot_def]; fun_prop
  have h0 : Complex.I * (pulseRoot 0 : ℂ) ^ m = Complex.I * (-1 : ℂ) ^ m := by simp
  have htend : Tendsto (fun ε : ℝ ↦ Complex.I * (pulseRoot ε : ℂ) ^ m)
      (𝓝 0) (𝓝 (Complex.I * (-1 : ℂ) ^ m)) := h0 ▸ hc.tendsto 0
  refine (htend.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (pulseFourierCoeff_eq_pow hε hm).symm

/-- Limiting expected pulse `2 Im(b) / Re((1 + b)(1 + b̄))` in the singular limit `ε → 0⁺`. -/
noncomputable def gapLimitingPulseOrderParam (b : ℂ) : ℝ := 2 * b.im / ((1 + b) * (1 + star b)).re
theorem gapLimitingPulseOrderParam_def (b : ℂ) :
    gapLimitingPulseOrderParam b = 2 * b.im / ((1 + b) * (1 + star b)).re := by rfl
@[simp] theorem gapLimitingPulseOrderParam_apply (b : ℂ) :
    gapLimitingPulseOrderParam b = 2 * b.im / ((1 + b) * (1 + star b)).re := by rfl

/-- Norm-square representation `2 * b.im / ‖1 + b‖ ^ 2` of `gapLimitingPulseOrderParam b`. -/
theorem gapLimitingPulseOrderParam_eq_norm (b : ℂ) :
    gapLimitingPulseOrderParam b = 2 * b.im / ‖1 + b‖ ^ 2 := by
  rw [gapLimitingPulseOrderParam_def]
  rw [show (1 : ℂ) + star b = star (1 + b) by simp, RCLike.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma one_add_ne_zero_of_norm_lt_one {b : ℂ} (hb : ‖b‖ < 1) : 1 + b ≠ 0 := fun h0 ↦ by
  rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at hb; exact lt_irrefl 1 hb

/-- **Geometric Series Evaluation of `gapLimitingPulseOrderParam`**: for `‖b‖ < 1`,
`i ∑_{m=1}^∞ (-1)^m (b^m - b̄^m) = 2 Im(b) / ((1 + b)(1 + b̄))`. -/
theorem hasSum_gapLimitingPulseOrderParam {b : ℂ} (hb : ‖b‖ < 1) :
    HasSum (fun n : ℕ ↦ Complex.I * (-1 : ℂ) ^ (n + 1) * (b ^ (n + 1) - star b ^ (n + 1)))
      (gapLimitingPulseOrderParam b : ℂ) := by
  have hs1 := (hasSum_geometric_of_norm_lt_one (by simpa using hb : ‖-b‖ < 1)).mul_left (-b)
  have hs2 :=
    (hasSum_geometric_of_norm_lt_one (by simpa using hb : ‖-star b‖ < 1)).mul_left (-star b)
  convert (hs1.sub hs2).mul_left Complex.I using 1
  · ext n; rw [← pow_succ', ← pow_succ', neg_eq_neg_one_mul b, neg_eq_neg_one_mul (star b),
      mul_pow, mul_pow]; ring
  · have h1b := one_add_ne_zero_of_norm_lt_one hb
    have h1sb : 1 + star b ≠ 0 := fun h0 ↦ h1b (by simpa using congrArg star h0)
    rw [sub_neg_eq_add, sub_neg_eq_add, ← div_eq_mul_inv, ← div_eq_mul_inv]
    have hdiff :
        -b / (1 + b) - -star b / (1 + star b) = (star b - b) / ((1 + b) * (1 + star b)) := by
      field_simp [h1b, h1sb]; ring
    have hnum : Complex.I * (star b - b) = ↑(2 * b.im) :=
      Complex.ext (by simp [RCLike.star_def]; ring) (by simp [RCLike.star_def])
    have hden : (1 + b) * (1 + star b) = ↑(((1 + b) * (1 + star b)).re) :=
      Complex.ext (by simp) (by simp [RCLike.star_def]; ring)
    rw [hdiff, mul_div_assoc', hnum, hden, ← Complex.ofReal_div, gapLimitingPulseOrderParam_def]

/-- **Singular `ε → 0⁺` Limit of `gapExpectedPulse`**: for `0 < Δ` and UHP-holomorphic `α`
uniformly bounded by `r₀ < 1`, `gapExpectedPulse` converges as `ε → 0⁺` to
`gapLimitingPulseOrderParam (α (η₀ + i Δ))`. -/
theorem tendsto_gapExpectedPulse_zero (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {α : ℂ → ℂ}
    (hcont : ContinuousOn α {z : ℂ | 0 ≤ z.im}) (hdiff : DifferentiableOn ℂ α {z : ℂ | 0 < z.im})
    (hbdd : ∃ r₀ < 1, ∀ z : ℂ, 0 ≤ z.im → ‖α z‖ ≤ r₀) :
    Tendsto (fun ε : ℝ ↦ gapExpectedPulse η₀ Δ ε (fun x : ℝ ↦ α ↑x))
      (𝓝[>] 0) (𝓝 (gapLimitingPulseOrderParam (α (↑η₀ + ↑Δ * Complex.I)))) := by
  set b := α (↑η₀ + ↑Δ * Complex.I); have hb := norm_uhp_orderParam_lt_one η₀ hΔ hbdd
  have h1b' := one_add_ne_zero_of_norm_lt_one hb
  have hr_lim : Tendsto (fun ε : ℝ ↦ (pulseRoot ε : ℂ)) (𝓝[>] 0) (𝓝 (-1 : ℂ)) := by
    have hc : Continuous (fun ε : ℝ ↦ (pulseRoot ε : ℂ)) := by
      rw [show (fun ε : ℝ ↦ (pulseRoot ε : ℂ)) = fun ε ↦ ↑(pulseRoot ε) from rfl,
        funext pulseRoot_def]; fun_prop
    simpa [pulseRoot_def] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hk_lim : Tendsto (fun ε : ℝ ↦ pulseHolomorphicKernel ε b)
      (𝓝[>] 0) (𝓝 (Complex.I * (-1 : ℂ) * b / (1 - (-1 : ℂ) * b))) :=
    ((tendsto_const_nhds.mul hr_lim).mul tendsto_const_nhds).div
      (tendsto_const_nhds.sub (hr_lim.mul tendsto_const_nhds)) (by simpa using h1b')
  have hre_lim := tendsto_const_nhds (x := (2 : ℝ)).mul
    (Complex.continuous_re.continuousAt.tendsto.comp hk_lim)
  have htarget : 2 * (Complex.I * (-1 : ℂ) * b / (1 - (-1 : ℂ) * b)).re =
      gapLimitingPulseOrderParam b := by
    have h1sb' : 1 + star b ≠ 0 := fun h0 ↦ h1b' (by simpa using congrArg star h0)
    have hrew : Complex.I * (-1 : ℂ) * b / (1 - (-1 : ℂ) * b) =
        ((-Complex.I * b) * (1 + star b)) / ((1 + b) * (1 + star b)) := by
      field_simp [h1b', h1sb']; ring
    have hden : (1 + b) * (1 + star b) = ↑(((1 + b) * (1 + star b)).re) :=
      Complex.ext (by simp) (by simp [RCLike.star_def]; ring)
    rw [hrew, hden, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, ← div_eq_mul_inv,
      show ((-Complex.I * b) * (1 + star b)).re = b.im by simp [RCLike.star_def]; ring,
      gapLimitingPulseOrderParam_def]; ring
  rw [htarget] at hre_lim; refine hre_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (gapExpectedPulse_eq_closed_form η₀ hΔ hε hcont hdiff hbdd).symm

/-! ### Section 3: Ott/Antonsen Reduction, Degree-Scaled Discrepancy, and `b ↔ w ↔ (φ, V)` -/

/-- General gap-junction Ott/Antonsen order-parameter vector field with local conductance `γ`. -/
noncomputable def gapOrderParamRHS (η₀ Δ g γ T_val : ℝ) (b : ℂ) : ℂ :=
  ((Complex.I * ↑η₀ - ↑Δ) * (1 + b) ^ 2 - Complex.I * (1 - b) ^ 2) / 2 +
    (Complex.I * (1 + b) ^ 2 * ↑(g * T_val) + ↑γ * (1 - b ^ 2)) / 2
theorem gapOrderParamRHS_def (η₀ Δ g γ T_val : ℝ) (b : ℂ) :
    gapOrderParamRHS η₀ Δ g γ T_val b =
      ((Complex.I * ↑η₀ - ↑Δ) * (1 + b) ^ 2 - Complex.I * (1 - b) ^ 2) / 2 +
        (Complex.I * (1 + b) ^ 2 * ↑(g * T_val) + ↑γ * (1 - b ^ 2)) / 2 := by rfl
@[simp] theorem gapOrderParamRHS_apply (η₀ Δ g γ T_val : ℝ) (b : ℂ) :
    gapOrderParamRHS η₀ Δ g γ T_val b =
      ((Complex.I * ↑η₀ - ↑Δ) * (1 + b) ^ 2 - Complex.I * (1 - b) ^ 2) / 2 +
        (Complex.I * (1 + b) ^ 2 * ↑(g * T_val) + ↑γ * (1 - b ^ 2)) / 2 := by rfl

/-- Printed order-parameter vector field using unscaled self-conductance `γ = g`. -/
noncomputable def gapPrintedOrderParamRHS (η₀ Δ g T_val : ℝ) (b : ℂ) : ℂ :=
  gapOrderParamRHS η₀ Δ g g T_val b
theorem gapPrintedOrderParamRHS_def (η₀ Δ g T_val : ℝ) (b : ℂ) :
    gapPrintedOrderParamRHS η₀ Δ g T_val b = gapOrderParamRHS η₀ Δ g g T_val b := by rfl
@[simp] theorem gapPrintedOrderParamRHS_apply (η₀ Δ g T_val : ℝ) (b : ℂ) :
    gapPrintedOrderParamRHS η₀ Δ g T_val b = gapOrderParamRHS η₀ Δ g g T_val b := by rfl

/-- Degree-scaled order-parameter vector field using `γ = g * k / mk` from continuum velocity. -/
noncomputable def gapScaledOrderParamRHS (η₀ Δ mk g k T_val : ℝ) (b : ℂ) : ℂ :=
  gapOrderParamRHS η₀ Δ g (g * k / mk) T_val b
theorem gapScaledOrderParamRHS_def (η₀ Δ mk g k T_val : ℝ) (b : ℂ) :
    gapScaledOrderParamRHS η₀ Δ mk g k T_val b =
      gapOrderParamRHS η₀ Δ g (g * k / mk) T_val b := by rfl
@[simp] theorem gapScaledOrderParamRHS_apply (η₀ Δ mk g k T_val : ℝ) (b : ℂ) :
    gapScaledOrderParamRHS η₀ Δ mk g k T_val b =
      gapOrderParamRHS η₀ Δ g (g * k / mk) T_val b := by rfl

/-- **Exact Ott/Antonsen Continuum Reduction of the Gap-Junction Continuity PDE**: when
`α(k, z, s)` is upper-half-plane holomorphic and bounded by `r < 1` at time `t` and satisfies the
complexified Riccati flow induced by `gapJunctionPhaseVelocity (g * k / mk) (η + g * T(k, t))`,
`ottAntonsenJointDensity` solves `∂f/∂t + ∂(v f)/∂θ = 0`, its expected order parameter equals
`b(k, t) = α(k, η₀ + i Δ, t)`, and `b(k)` evolves according to `gapScaledOrderParamRHS`. -/
theorem ottAntonsen_gapJunction_orderParam_reduction (η₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (mk g k : ℝ) {T_val : ℝ → ℝ → ℝ} {α : ℝ → ℂ → ℝ → ℂ} {t : ℝ}
    (hcont : ContinuousOn (fun z : ℂ ↦ α k z t) {z : ℂ | 0 ≤ z.im})
    (hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ α k z t) {z : ℂ | 0 < z.im})
    (hbdd : ∃ r < 1, ∀ z : ℂ, 0 ≤ z.im → ‖α k z t‖ ≤ r)
    (hriccati : ∀ z : ℂ, 0 ≤ z.im → HasDerivAt (fun s : ℝ ↦ α k z s)
      ((Complex.I * (z + ↑(g * T_val k t)) * (1 + α k z t) ^ 2 -
        Complex.I * (1 - α k z t) ^ 2 + ↑(g * k / mk) * (1 - α k z t ^ 2)) / 2) t) :
    let b : ℝ → ℝ → ℂ := fun k' s ↦ α k' (↑η₀ + ↑Δ * Complex.I) s
    (∀ η θ : ℝ, ∃ df_dt dFlux_dθ : ℝ,
      HasDerivAt (fun s : ℝ ↦ ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α k ↑x s) θ η) df_dt t ∧
      HasDerivAt (fun φ : ℝ ↦ gapJunctionPhaseVelocity (g * k / mk) (η + g * T_val k t) φ *
        ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α k ↑x t) φ η) dFlux_dθ θ ∧
      df_dt + dFlux_dθ = 0) ∧
    (∫ η : ℝ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (ottAntonsenJointDensity η₀ Δ (fun x : ℝ ↦ α k ↑x t) θ η : ℂ) *
        Complex.exp (Complex.I * ↑θ)) = b k t ∧
    HasDerivAt (b k) (gapScaledOrderParamRHS η₀ Δ mk g k (T_val k t) (b k t)) t := by
  intro b; obtain ⟨r, hr1, hr⟩ := hbdd
  refine ⟨fun η θ ↦ ?_,
    integral_ottAntonsenJointDensity_orderParam η₀ hΔ hcont hdiff ⟨r, hr1, hr⟩, ?_⟩
  · have hnorm_η : ‖α k ↑η t‖ < 1 := (hr ↑η (by simp)).trans_lt hr1
    have hderiv_η : HasDerivAt (fun s : ℝ ↦ α k ↑η s)
        ((Complex.I * ↑(η + g * T_val k t) * (1 + α k ↑η t) ^ 2 -
          Complex.I * (1 - α k ↑η t) ^ 2 + ↑(g * k / mk) * (1 - α k ↑η t ^ 2)) / 2) t := by
      simpa only [Complex.ofReal_add] using hriccati ↑η (by simp)
    obtain ⟨dP_dt, dFlux_dθ, h1, h2, hsum⟩ := ottAntonsen_gapJunction_continuity_pde
      (γ := fun _ ↦ g * k / mk) (drive := fun s ↦ η + g * T_val k s) hnorm_η hderiv_η θ
    refine ⟨lorentzianPdf η₀ Δ η * dP_dt, lorentzianPdf η₀ Δ η * dFlux_dθ, ?_, ?_,
      by linear_combination lorentzianPdf η₀ Δ η * hsum⟩
    · convert h1.const_mul (lorentzianPdf η₀ Δ η) using 1
      ext s; exact ottAntonsenJointDensity_def η₀ Δ (fun x : ℝ ↦ α k ↑x s) θ η
    · convert h2.const_mul (lorentzianPdf η₀ Δ η) using 1
      ext φ; rw [ottAntonsenJointDensity_def]; ring
  · convert hriccati (↑η₀ + ↑Δ * Complex.I) (by simp [hΔ.le]) using 1
    rw [gapScaledOrderParamRHS_def, gapOrderParamRHS_def]
    exact (gapJunctionRiccati_at_uhp_pole η₀ Δ (g * k / mk) (g * T_val k t) (b k t)).symm

/-- Agreement of degree-scaled and printed order-parameter RHSs when `k = mk ≠ 0`. -/
theorem gapScaledOrderParamRHS_eq_printed (η₀ Δ mk g k T_val : ℝ) (b : ℂ)
    (hk : k = mk) (hmk : mk ≠ 0) :
    gapScaledOrderParamRHS η₀ Δ mk g k T_val b = gapPrintedOrderParamRHS η₀ Δ g T_val b := by
  rw [gapScaledOrderParamRHS_def, gapPrintedOrderParamRHS_def, hk, mul_div_cancel_right₀ g hmk]

/-- Algebraic difference between the degree-scaled and printed order-parameter RHSs. -/
theorem gapScaledOrderParamRHS_sub_printed (η₀ Δ mk g k T_val : ℝ) (b : ℂ) :
    gapScaledOrderParamRHS η₀ Δ mk g k T_val b - gapPrintedOrderParamRHS η₀ Δ g T_val b =
      ↑(g * (k / mk - 1)) * (1 - b ^ 2) / 2 := by
  rw [gapScaledOrderParamRHS_def, gapPrintedOrderParamRHS_def, gapOrderParamRHS_def,
    gapOrderParamRHS_def]; push_cast; ring

/-- Whenever `g ≠ 0`, `mk ≠ 0`, `k ≠ mk`, and `b^2 ≠ 1`, the degree-scaled and printed RHSs
strictly differ. -/
theorem gapScaledOrderParamRHS_ne_printed (η₀ Δ mk g k T_val : ℝ) (b : ℂ)
    (hg : g ≠ 0) (hmk : mk ≠ 0) (hk : k ≠ mk) (hb : b ^ 2 ≠ 1) :
    gapScaledOrderParamRHS η₀ Δ mk g k T_val b ≠ gapPrintedOrderParamRHS η₀ Δ g T_val b := by
  intro heq; have hdiff := sub_eq_zero.mpr heq; rw [gapScaledOrderParamRHS_sub_printed] at hdiff
  have hkm : k / mk - 1 ≠ 0 := fun h0 ↦ hk ((div_eq_one_iff_eq hmk).mp (sub_eq_zero.mp h0))
  have hcoef : (↑(g * (k / mk - 1)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hg hkm)
  exact div_ne_zero (mul_ne_zero hcoef (sub_ne_zero.mpr hb.symm)) two_ne_zero hdiff

/-- On `{‖b‖ < 1}`, `gapScaledOrderParamRHS` differs from `gapPrintedOrderParamRHS` whenever
`g ≠ 0`, `mk ≠ 0`, and `k ≠ mk`. -/
theorem gapScaledOrderParamRHS_ne_printed_of_norm_lt_one (η₀ Δ mk g k T_val : ℝ) {b : ℂ}
    (hg : g ≠ 0) (hmk : mk ≠ 0) (hk : k ≠ mk) (hb : ‖b‖ < 1) :
    gapScaledOrderParamRHS η₀ Δ mk g k T_val b ≠ gapPrintedOrderParamRHS η₀ Δ g T_val b :=
  gapScaledOrderParamRHS_ne_printed η₀ Δ mk g k T_val b hg hmk hk fun hb2 ↦ by
    have hn := congrArg (‖·‖) hb2; rw [norm_pow, norm_one] at hn; nlinarith [norm_nonneg b]

/-- Cayley/Möbius map `w = (1 - b̄) / (1 + b̄)` sending `{‖b‖ < 1}` onto `{0 < Re(w)}`. -/
noncomputable def cayleyOrderToW (b : ℂ) : ℂ := (1 - star b) / (1 + star b)
theorem cayleyOrderToW_def (b : ℂ) : cayleyOrderToW b = (1 - star b) / (1 + star b) := by rfl
@[simp] theorem cayleyOrderToW_apply (b : ℂ) :
    cayleyOrderToW b = (1 - star b) / (1 + star b) := by rfl

/-- Inverse Cayley/Möbius map `b = (1 - w̄) / (1 + w̄)` sending `{0 < Re(w)}` onto `{‖b‖ < 1}`. -/
noncomputable def cayleyWToOrder (w : ℂ) : ℂ := (1 - star w) / (1 + star w)
theorem cayleyWToOrder_def (w : ℂ) : cayleyWToOrder w = (1 - star w) / (1 + star w) := by rfl
@[simp] theorem cayleyWToOrder_apply (w : ℂ) :
    cayleyWToOrder w = (1 - star w) / (1 + star w) := by rfl

private lemma cayley_involution_of_ne_zero {z : ℂ} (hz : 1 + z ≠ 0) :
    (1 - star ((1 - star z) / (1 + star z))) / (1 + star ((1 - star z) / (1 + star z))) = z := by
  have hstar : star ((1 - star z) / (1 + star z)) = (1 - z) / (1 + z) := by simp
  rw [hstar]; field_simp [hz]; ring

/-- For `‖b‖ < 1`, `cayleyOrderToW b` has strictly positive real part. -/
theorem cayleyOrderToW_re_pos {b : ℂ} (hb : ‖b‖ < 1) : 0 < (cayleyOrderToW b).re := by
  have hpos := firingRateFromOrderParam_pos hb
  rw [firingRateFromOrderParam_def] at hpos; rw [cayleyOrderToW_def]
  exact pos_of_mul_pos_right hpos (by positivity : 0 ≤ 1 / Real.pi)

/-- Left-inverse property `cayleyWToOrder (cayleyOrderToW b) = b` on `{‖b‖ < 1}`. -/
theorem cayleyWToOrder_cayleyOrderToW {b : ℂ} (hb : ‖b‖ < 1) :
    cayleyWToOrder (cayleyOrderToW b) = b := by
  rw [cayleyWToOrder_def, cayleyOrderToW_def]
  exact cayley_involution_of_ne_zero (one_add_ne_zero_of_norm_lt_one hb)

/-- For `0 < w.re`, `cayleyWToOrder w` lies strictly inside the open unit disk `‖b‖ < 1`. -/
theorem norm_cayleyWToOrder_lt_one {w : ℂ} (hw : 0 < w.re) : ‖cayleyWToOrder w‖ < 1 := by
  rw [cayleyWToOrder_def, norm_div]
  have hden_pos : 0 < ‖1 + star w‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, RCLike.star_def, Complex.conj_re,
      Complex.zero_re] at hre; linarith
  rw [div_lt_one hden_pos]
  have hsq : ‖1 - star w‖ ^ 2 < ‖1 + star w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re,
      Complex.add_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]; nlinarith
  nlinarith [norm_nonneg (1 - star w), norm_nonneg (1 + star w)]

/-- Right-inverse property `cayleyOrderToW (cayleyWToOrder w) = w` on `{0 < w.re}`. -/
theorem cayleyOrderToW_cayleyWToOrder {w : ℂ} (hw : 0 < w.re) :
    cayleyOrderToW (cayleyWToOrder w) = w := by
  have h1w : 1 + w ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; simp at hre; linarith
  rw [cayleyOrderToW_def, cayleyWToOrder_def]; exact cayley_involution_of_ne_zero h1w

/-- Real-part identity `(cayleyOrderToW b).re / π = firingRateFromOrderParam b`. -/
theorem cayleyOrderToW_re_div_pi (b : ℂ) :
    (cayleyOrderToW b).re / Real.pi = firingRateFromOrderParam b := by
  rw [cayleyOrderToW_def, firingRateFromOrderParam_def]; ring

/-- Imaginary-part identity `(cayleyOrderToW b).im = gapLimitingPulseOrderParam b` (`Q = V`). -/
theorem cayleyOrderToW_im_eq_gapLimitingPulseOrderParam (b : ℂ) :
    (cayleyOrderToW b).im = gapLimitingPulseOrderParam b := by
  rw [cayleyOrderToW_def, gapLimitingPulseOrderParam_eq_norm]
  by_cases h1b : 1 + b = 0
  · have hsb : 1 + star b = 0 := by simpa using congrArg star h1b
    rw [h1b, hsb]; simp
  · have hmul : (1 - star b) / (1 + star b) = ((1 - star b) * (1 + b)) / ↑(‖1 + b‖ ^ 2) := by
      rw [← mul_div_mul_right (1 - star b) (1 + star b) h1b]
      have hs : (1 : ℂ) + star b = star (1 + b) := by simp
      rw [hs, mul_comm (star (1 + b)) (1 + b), RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    have hnum_im : ((1 - star b) * (1 + b)).im = 2 * b.im := by simp [RCLike.star_def]; ring
    rw [hmul, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.im_mul_ofReal, hnum_im,
      ← div_eq_mul_inv]

/-- Decomposition `cayleyOrderToW b = π φ + i V` into firing rate and mean QIF voltage. -/
theorem cayleyOrderToW_eq_pi_firingRate_add_I_pulse (b : ℂ) :
    cayleyOrderToW b =
      ↑(Real.pi * firingRateFromOrderParam b) + Complex.I * ↑(gapLimitingPulseOrderParam b) := by
  have hre : (cayleyOrderToW b).re = Real.pi * firingRateFromOrderParam b := by
    rw [← cayleyOrderToW_re_div_pi]; have := Real.pi_ne_zero; field_simp
  rw [← hre, ← cayleyOrderToW_im_eq_gapLimitingPulseOrderParam]
  exact (Complex.re_add_im (cayleyOrderToW b)).symm.trans (by ring)

/-- Transformed complex Riccati vector field `i η₀ + Δ - i w^2 + i g T - γ w`. -/
noncomputable def gapWParamRHS (η₀ Δ g γ T_val : ℝ) (w : ℂ) : ℂ :=
  Complex.I * ↑η₀ + ↑Δ - Complex.I * w ^ 2 + Complex.I * ↑(g * T_val) - ↑γ * w
theorem gapWParamRHS_def (η₀ Δ g γ T_val : ℝ) (w : ℂ) :
    gapWParamRHS η₀ Δ g γ T_val w =
      Complex.I * ↑η₀ + ↑Δ - Complex.I * w ^ 2 + Complex.I * ↑(g * T_val) - ↑γ * w := by rfl
@[simp] theorem gapWParamRHS_apply (η₀ Δ g γ T_val : ℝ) (w : ℂ) :
    gapWParamRHS η₀ Δ g γ T_val w =
      Complex.I * ↑η₀ + ↑Δ - Complex.I * w ^ 2 + Complex.I * ↑(g * T_val) - ↑γ * w := by rfl

/-- Expected firing-rate vector field `Δ / π + 2 φ V - γ φ` for gap-junction coupled neurons. -/
noncomputable def gapFiringRateRHS (Δ γ φ V : ℝ) : ℝ := Δ / Real.pi + 2 * φ * V - γ * φ
theorem gapFiringRateRHS_def (Δ γ φ V : ℝ) :
    gapFiringRateRHS Δ γ φ V = Δ / Real.pi + 2 * φ * V - γ * φ := by rfl
@[simp] theorem gapFiringRateRHS_apply (Δ γ φ V : ℝ) :
    gapFiringRateRHS Δ γ φ V = Δ / Real.pi + 2 * φ * V - γ * φ := by rfl

/-- Mean QIF voltage vector field `η₀ - π^2 φ^2 + V^2 + (g T - γ V)`. -/
noncomputable def gapMeanVoltageRHS (η₀ g γ T_val φ V : ℝ) : ℝ :=
  η₀ - Real.pi ^ 2 * φ ^ 2 + V ^ 2 + (g * T_val - γ * V)
theorem gapMeanVoltageRHS_def (η₀ g γ T_val φ V : ℝ) :
    gapMeanVoltageRHS η₀ g γ T_val φ V =
      η₀ - Real.pi ^ 2 * φ ^ 2 + V ^ 2 + (g * T_val - γ * V) := by rfl
@[simp] theorem gapMeanVoltageRHS_apply (η₀ g γ T_val φ V : ℝ) :
    gapMeanVoltageRHS η₀ g γ T_val φ V =
      η₀ - Real.pi ^ 2 * φ ^ 2 + V ^ 2 + (g * T_val - γ * V) := by rfl

private lemma hasDerivAt_cayley_map {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hden : 1 + star (f t) ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (1 - star (f s)) / (1 + star (f s)))
      (-2 * star f' / (1 + star (f t)) ^ 2) t := by
  have hstar : HasDerivAt (fun s : ℝ ↦ star (f s)) (star f') t := by
    change HasDerivAt (fun s : ℝ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ) (f s)) (Complex.conjCLE f') t
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf
  convert ((hasDerivAt_const t (1 : ℂ)).sub hstar).fun_div
    ((hasDerivAt_const t (1 : ℂ)).add hstar) hden using 1
  simp only [Pi.add_apply, Pi.sub_apply]; field_simp [hden]; ring

private lemma gapOrderParamRHS_to_gapWParamRHS_algebra (η₀ Δ g γ T_val : ℝ) {b : ℂ}
    (hden : 1 + star b ≠ 0) :
    -2 * star (gapOrderParamRHS η₀ Δ g γ T_val b) / (1 + star b) ^ 2 =
      gapWParamRHS η₀ Δ g γ T_val (cayleyOrderToW b) := by
  rw [gapOrderParamRHS_def, gapWParamRHS_def, cayleyOrderToW_def]
  have hstar_I : star (Complex.I : ℂ) = -Complex.I := by rw [RCLike.star_def, Complex.conj_I]
  have hstar_2 : star (2 : ℂ) = 2 := by simp
  have hstar_ofReal : ∀ x : ℝ, star (x : ℂ) = ↑x := fun x ↦ by
    rw [RCLike.star_def, Complex.conj_ofReal]
  simp only [star_add, star_sub, star_mul, star_div₀, star_pow, star_one, hstar_I, hstar_2,
    hstar_ofReal]; field_simp [hden]; push_cast; ring

/-- **Equivalence `b ↔ w` (General `γ`)**: for `b : ℝ → ℂ` with `‖b t‖ < 1`, `b` solves the
order-parameter ODE at `t` iff `w(s) = cayleyOrderToW (b s)` solves the `w`-ODE at `t`. -/
theorem hasDerivAt_gapOrderParam_iff_w (η₀ Δ g γ T_val : ℝ) {b : ℝ → ℂ} {t : ℝ}
    (hb : ‖b t‖ < 1) :
    HasDerivAt b (gapOrderParamRHS η₀ Δ g γ T_val (b t)) t ↔
      HasDerivAt (fun s ↦ cayleyOrderToW (b s))
        (gapWParamRHS η₀ Δ g γ T_val (cayleyOrderToW (b t))) t := by
  have h1b := one_add_ne_zero_of_norm_lt_one hb
  have h1sb : 1 + star (b t) ≠ 0 := fun h0 ↦ h1b (by simpa using congrArg star h0)
  constructor
  · intro hdb
    convert hasDerivAt_cayley_map hdb h1sb using 1
    · ext s; exact cayleyOrderToW_def (b s)
    · exact (gapOrderParamRHS_to_gapWParamRHS_algebra η₀ Δ g γ T_val h1sb).symm
  · intro hdw
    set w : ℝ → ℂ := fun s ↦ cayleyOrderToW (b s)
    have hw_re_pos : 0 < (w t).re := cayleyOrderToW_re_pos hb
    have h1sw : 1 + star (w t) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, RCLike.star_def, Complex.conj_re,
        Complex.zero_re] at hre; linarith
    have hev_pos : ∀ᶠ s in 𝓝 t, 0 < (w s).re :=
      (Complex.continuous_re.continuousAt.comp hdw.continuousAt).eventually
        (isOpen_lt continuous_const continuous_id |>.mem_nhds hw_re_pos)
    have hev_eq : (fun s ↦ cayleyWToOrder (w s)) =ᶠ[𝓝 t] b := by
      filter_upwards [hev_pos] with s hs
      have h1s_sb : 1 + star (b s) ≠ 0 := fun h0 ↦ by
        dsimp [w] at hs; rw [cayleyOrderToW_def, h0, div_zero, Complex.zero_re] at hs
        exact lt_irrefl 0 hs
      rw [cayleyWToOrder_def]; dsimp [w]; rw [cayleyOrderToW_def]
      exact cayley_involution_of_ne_zero fun h0 ↦ h1s_sb (by simpa using congrArg star h0)
    have hdb_w : HasDerivAt (fun s ↦ cayleyWToOrder (w s))
        (-2 * star (gapWParamRHS η₀ Δ g γ T_val (w t)) / (1 + star (w t)) ^ 2) t := by
      convert hasDerivAt_cayley_map hdw h1sw using 1; ext s; exact cayleyWToOrder_def (w s)
    refine (hdb_w.congr_of_eventuallyEq hev_eq.symm).congr_deriv ?_
    have halg := gapOrderParamRHS_to_gapWParamRHS_algebra η₀ Δ g γ T_val h1sb
    have hw_def : star (w t) = (1 - b t) / (1 + b t) := by dsimp [w]; rw [cayleyOrderToW_def]; simp
    rw [← halg, hw_def]
    simp only [star_div₀, star_mul, star_neg, star_ofNat, star_pow, star_add, star_one, star_star]
    field_simp [h1b]; ring

private lemma re_im_ofReal_add_I_mul_ofReal (x y : ℝ) :
    (↑x + Complex.I * ↑y : ℂ).re = x ∧ (↑x + Complex.I * ↑y : ℂ).im = y := by simp

/-- **Equivalence `w ↔ (φ, V)` (General `γ`)**: `w(s) = π φ(s) + i V(s)` solves the `w`-ODE at `t`
iff `(φ, V)` solves the coupled firing-rate / mean-voltage ODEs at `t`. -/
theorem hasDerivAt_gapWParam_iff_firingRate_voltage (η₀ Δ g γ T_val : ℝ)
    (φ V : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ ↑(Real.pi * φ s) + Complex.I * ↑(V s))
        (gapWParamRHS η₀ Δ g γ T_val (↑(Real.pi * φ t) + Complex.I * ↑(V t))) t ↔
      (HasDerivAt φ (gapFiringRateRHS Δ γ (φ t) (V t)) t ∧
        HasDerivAt V (gapMeanVoltageRHS η₀ g γ T_val (φ t) (V t)) t) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrhs : gapWParamRHS η₀ Δ g γ T_val (↑(Real.pi * φ t) + Complex.I * ↑(V t)) =
      ↑(Real.pi * gapFiringRateRHS Δ γ (φ t) (V t)) +
        Complex.I * ↑(gapMeanVoltageRHS η₀ g γ T_val (φ t) (V t)) := by
    rw [gapWParamRHS_def, gapFiringRateRHS_def, gapMeanVoltageRHS_def]
    have h1 : Real.pi * (Δ / Real.pi + 2 * φ t * V t - γ * φ t) =
        Δ + 2 * Real.pi * φ t * V t - γ * Real.pi * φ t := by field_simp [hpi]
    rw [h1]; apply Complex.ext <;> simp [pow_two] <;> ring
  constructor
  · intro hw
    have hw_re := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw
    have hw_im := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hw_re hw_im
    refine ⟨?_, ?_⟩
    · convert hw_re.div_const Real.pi using 1
      · ext s
        exact ((mul_div_cancel_left₀ (φ s) hpi).symm.trans
          (congrArg (· / Real.pi) (re_im_ofReal_add_I_mul_ofReal _ _).1.symm))
      · rw [hrhs, (re_im_ofReal_add_I_mul_ofReal _ _).1, mul_div_cancel_left₀ _ hpi]
    · convert hw_im using 1
      · ext s; exact (re_im_ofReal_add_I_mul_ofReal _ _).2.symm
      · rw [hrhs, (re_im_ofReal_add_I_mul_ofReal _ _).2]
  · rintro ⟨hφ, hV⟩
    have hc1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hφ.const_mul Real.pi)
    have hc2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hV).const_mul Complex.I
    convert hc1.add hc2 using 1
    · ext s; simp [Complex.ofRealCLM_apply]
    · simp only [Complex.ofRealCLM_apply]; exact hrhs

/-- **Direct End-to-End Equivalence `b ↔ (φ, V)` from Order Parameter (General `γ`)**: for
`b : ℝ → ℂ` with `‖b t‖ < 1`, `φ(s) = firingRateFromOrderParam (b s)` satisfies `0 < φ t` and `b`
solves the order-parameter ODE at `t` iff `(φ, V)` with `V(s) = gapLimitingPulseOrderParam (b s)`
solves the firing-rate / mean-voltage system at `t`. -/
theorem hasDerivAt_gapOrderParam_iff_firingRate_voltage (η₀ Δ g γ T_val : ℝ)
    {b : ℝ → ℂ} {t : ℝ} (hb : ‖b t‖ < 1) :
    let φ : ℝ → ℝ := fun s ↦ firingRateFromOrderParam (b s)
    let V : ℝ → ℝ := fun s ↦ gapLimitingPulseOrderParam (b s)
    0 < φ t ∧ b t = cayleyWToOrder (↑(Real.pi * φ t) + Complex.I * ↑(V t)) ∧
      (HasDerivAt b (gapOrderParamRHS η₀ Δ g γ T_val (b t)) t ↔
        (HasDerivAt φ (gapFiringRateRHS Δ γ (φ t) (V t)) t ∧
          HasDerivAt V (gapMeanVoltageRHS η₀ g γ T_val (φ t) (V t)) t)) := by
  intro φ V
  have hfun : (fun s : ℝ ↦ cayleyOrderToW (b s)) =
      fun s : ℝ ↦ ↑(Real.pi * φ s) + Complex.I * ↑(V s) :=
    funext fun s ↦ cayleyOrderToW_eq_pi_firingRate_add_I_pulse (b s)
  refine ⟨firingRateFromOrderParam_pos hb,
    by rw [← cayleyOrderToW_eq_pi_firingRate_add_I_pulse (b t), cayleyWToOrder_cayleyOrderToW hb],
    ?_⟩
  rw [hasDerivAt_gapOrderParam_iff_w η₀ Δ g γ T_val hb, hfun,
    cayleyOrderToW_eq_pi_firingRate_add_I_pulse (b t)]
  exact hasDerivAt_gapWParam_iff_firingRate_voltage η₀ Δ g γ T_val φ V t

/-- **Direct End-to-End Equivalence `(φ, V) ↔ b` via `cayleyWToOrder` (General `γ`)**: when
`0 < φ t` and `∀ᶠ s in 𝓝 t, 0 < φ s`, setting `b(s) = cayleyWToOrder (π φ(s) + i V(s))` yields
`‖b t‖ < 1` and equivalence between the `b` and `(φ, V)` ODEs at `t`. -/
theorem hasDerivAt_cayleyWToOrder_iff_firingRate_voltage (η₀ Δ g γ T_val : ℝ)
    {φ V : ℝ → ℝ} {t : ℝ} (hφ_t : 0 < φ t) (hφ_nhds : ∀ᶠ s in 𝓝 t, 0 < φ s) :
    let b : ℝ → ℂ := fun s ↦ cayleyWToOrder (↑(Real.pi * φ s) + Complex.I * ↑(V s))
    ‖b t‖ < 1 ∧ (HasDerivAt b (gapOrderParamRHS η₀ Δ g γ T_val (b t)) t ↔
      (HasDerivAt φ (gapFiringRateRHS Δ γ (φ t) (V t)) t ∧
        HasDerivAt V (gapMeanVoltageRHS η₀ g γ T_val (φ t) (V t)) t)) := by
  intro b; set w : ℝ → ℂ := fun s ↦ ↑(Real.pi * φ s) + Complex.I * ↑(V s)
  have hw_t : 0 < (w t).re := by
    dsimp only [w]; rw [(re_im_ofReal_add_I_mul_ofReal _ _).1]; exact mul_pos Real.pi_pos hφ_t
  have hb_t : ‖b t‖ < 1 := norm_cayleyWToOrder_lt_one hw_t
  have hev_inv : (fun s ↦ cayleyOrderToW (b s)) =ᶠ[𝓝 t] w := by
    filter_upwards [hφ_nhds] with s hs; apply cayleyOrderToW_cayleyWToOrder
    rw [(re_im_ofReal_add_I_mul_ofReal _ _).1]; exact mul_pos Real.pi_pos hs
  refine ⟨hb_t, ?_⟩
  rw [hasDerivAt_gapOrderParam_iff_w η₀ Δ g γ T_val hb_t, cayleyOrderToW_cayleyWToOrder hw_t,
    ← hasDerivAt_gapWParam_iff_firingRate_voltage η₀ Δ g γ T_val φ V t]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq hev_inv.symm, fun h ↦ h.congr_of_eventuallyEq hev_inv⟩

/-- Specialization of `b ↔ w ↔ (φ, V)` to the printed unscaled self-conductance `γ = g`. -/
theorem hasDerivAt_gapPrintedOrderParam_iff_firingRate_voltage (η₀ Δ g T_val : ℝ)
    {b : ℝ → ℂ} {t : ℝ} (hb : ‖b t‖ < 1) :
    (HasDerivAt b (gapPrintedOrderParamRHS η₀ Δ g T_val (b t)) t ↔
      HasDerivAt (fun s ↦ cayleyOrderToW (b s))
        (gapWParamRHS η₀ Δ g g T_val (cayleyOrderToW (b t))) t) ∧
    (HasDerivAt b (gapPrintedOrderParamRHS η₀ Δ g T_val (b t)) t ↔
      (HasDerivAt (fun s ↦ firingRateFromOrderParam (b s))
        (gapFiringRateRHS Δ g (firingRateFromOrderParam (b t))
          (gapLimitingPulseOrderParam (b t))) t ∧
      HasDerivAt (fun s ↦ gapLimitingPulseOrderParam (b s))
        (gapMeanVoltageRHS η₀ g g T_val (firingRateFromOrderParam (b t))
          (gapLimitingPulseOrderParam (b t))) t)) := by
  rw [gapPrintedOrderParamRHS_def]
  exact ⟨hasDerivAt_gapOrderParam_iff_w η₀ Δ g g T_val hb,
    (hasDerivAt_gapOrderParam_iff_firingRate_voltage η₀ Δ g g T_val hb).2.2⟩

/-- Specialization of `b ↔ w ↔ (φ, V)` to the degree-scaled self-conductance `γ = g * k / mk`. -/
theorem hasDerivAt_gapScaledOrderParam_iff_firingRate_voltage (η₀ Δ mk g k T_val : ℝ)
    {b : ℝ → ℂ} {t : ℝ} (hb : ‖b t‖ < 1) :
    (HasDerivAt b (gapScaledOrderParamRHS η₀ Δ mk g k T_val (b t)) t ↔
      HasDerivAt (fun s ↦ cayleyOrderToW (b s))
        (gapWParamRHS η₀ Δ g (g * k / mk) T_val (cayleyOrderToW (b t))) t) ∧
    (HasDerivAt b (gapScaledOrderParamRHS η₀ Δ mk g k T_val (b t)) t ↔
      (HasDerivAt (fun s ↦ firingRateFromOrderParam (b s))
        (gapFiringRateRHS Δ (g * k / mk) (firingRateFromOrderParam (b t))
          (gapLimitingPulseOrderParam (b t))) t ∧
      HasDerivAt (fun s ↦ gapLimitingPulseOrderParam (b s))
        (gapMeanVoltageRHS η₀ g (g * k / mk) T_val (firingRateFromOrderParam (b t))
          (gapLimitingPulseOrderParam (b t))) t)) := by
  rw [gapScaledOrderParamRHS_def]
  exact ⟨hasDerivAt_gapOrderParam_iff_w η₀ Δ g (g * k / mk) T_val hb,
    (hasDerivAt_gapOrderParam_iff_firingRate_voltage η₀ Δ g (g * k / mk) T_val hb).2.2⟩

/-! ### Section 4: Neutral Assortativity, Homogeneous Reduction, Scaling, and Benchmarks -/

/-- General degree-assortative gap-junction coupling `T_i = (N / mk) * ∑ j, P j * a j i * V j`. -/
noncomputable def gapAssortativeCoupling {κ : Type*} [Fintype κ] (N mk : ℝ)
    (P : κ → ℝ) (a : κ → κ → ℝ) (V : κ → ℝ) (i : κ) : ℝ := (N / mk) * ∑ j : κ, P j * a j i * V j
theorem gapAssortativeCoupling_def {κ : Type*} [Fintype κ] (N mk : ℝ)
    (P : κ → ℝ) (a : κ → κ → ℝ) (V : κ → ℝ) (i : κ) :
    gapAssortativeCoupling N mk P a V i = (N / mk) * ∑ j : κ, P j * a j i * V j := by rfl
@[simp] theorem gapAssortativeCoupling_apply {κ : Type*} [Fintype κ] (N mk : ℝ)
    (P : κ → ℝ) (a : κ → κ → ℝ) (V : κ → ℝ) (i : κ) :
    gapAssortativeCoupling N mk P a V i = (N / mk) * ∑ j : κ, P j * a j i * V j := by rfl

/-- Neutral undirected assortativity connection kernel `a(k' → k) = (k' * k) / (N * mk)`. -/
noncomputable def neutralUndirectedAssortativity (N mk k' k : ℝ) : ℝ := (k' * k) / (N * mk)
theorem neutralUndirectedAssortativity_def (N mk k' k : ℝ) :
    neutralUndirectedAssortativity N mk k' k = (k' * k) / (N * mk) := by rfl
@[simp] theorem neutralUndirectedAssortativity_apply (N mk k' k : ℝ) :
    neutralUndirectedAssortativity N mk k' k = (k' * k) / (N * mk) := by rfl

/-- Undirected symmetry `a(k' → k) = a(k → k')` of neutral undirected assortativity. -/
theorem neutralUndirectedAssortativity_symm (N mk k' k : ℝ) :
    neutralUndirectedAssortativity N mk k' k = neutralUndirectedAssortativity N mk k k' := by
  rw [neutralUndirectedAssortativity_def, neutralUndirectedAssortativity_def]; ring

/-- Neutral-assortativity gap-junction coupling `(deg i / mk^2) * ∑ j, deg j * P j * V j`. -/
noncomputable def gapNeutralCoupling {κ : Type*} [Fintype κ] (mk : ℝ)
    (deg P V : κ → ℝ) (i : κ) : ℝ := (deg i / mk ^ 2) * ∑ j : κ, deg j * P j * V j
theorem gapNeutralCoupling_def {κ : Type*} [Fintype κ] (mk : ℝ)
    (deg P V : κ → ℝ) (i : κ) :
    gapNeutralCoupling mk deg P V i = (deg i / mk ^ 2) * ∑ j : κ, deg j * P j * V j := by rfl
@[simp] theorem gapNeutralCoupling_apply {κ : Type*} [Fintype κ] (mk : ℝ)
    (deg P V : κ → ℝ) (i : κ) :
    gapNeutralCoupling mk deg P V i = (deg i / mk ^ 2) * ∑ j : κ, deg j * P j * V j := by rfl

/-- **Concrete 2-Degree Intended-Domain Discrepancy Witness**: on `deg = ![50, 150]`, `P = 1 / 2`,
`mk = 100`, `g = 2 / 5`, `Δ = 1 / 100`, `η₀ = 0`, `b = 0` (`w = 1`, `φ = 1 / π > 0`, `V = 0`,
`T = 0`), all standing positivity, normalization, and mean-degree assumptions hold while the
degree-scaled and printed vector fields disagree across the `b`, `w`, and `(φ, V)` systems at both
degree classes. -/
theorem erratum2_twoDegree_counterexample :
    let deg : Fin 2 → ℝ := ![50, 150]
    let P : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let mk : ℝ := 100; let g : ℝ := 2 / 5; let Δ : ℝ := 1 / 100; let η₀ : ℝ := 0
    (∀ i : Fin 2, 0 < deg i ∧ 0 < P i) ∧ (∑ i : Fin 2, P i) = 1 ∧
      (∑ i : Fin 2, deg i * P i) = mk ∧
      (∀ i : Fin 2,
        gapNeutralCoupling mk deg P (fun _ ↦ 0) i = 0 ∧
        gapScaledOrderParamRHS η₀ Δ mk g (deg i) 0 0 ≠ gapPrintedOrderParamRHS η₀ Δ g 0 0 ∧
        gapWParamRHS η₀ Δ g (g * deg i / mk) 0 (cayleyOrderToW 0) ≠
          gapWParamRHS η₀ Δ g g 0 (cayleyOrderToW 0) ∧
        gapFiringRateRHS Δ (g * deg i / mk) (firingRateFromOrderParam 0) 0 ≠
          gapFiringRateRHS Δ g (firingRateFromOrderParam 0) 0 ∧
        gapMeanVoltageRHS η₀ g (g * deg i / mk)
            (gapNeutralCoupling mk deg P (fun _ ↦ -1) i) (firingRateFromOrderParam 0) (-1) ≠
          gapMeanVoltageRHS η₀ g g
            (gapNeutralCoupling mk deg P (fun _ ↦ -1) i) (firingRateFromOrderParam 0) (-1)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdeg_ne : ∀ i : Fin 2, (![50, 150] : Fin 2 → ℝ) i ≠ 100 := fun i ↦ by
    fin_cases i <;> norm_num
  dsimp only
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, by rw [Fin.sum_univ_two]; norm_num,
    by rw [Fin.sum_univ_two]; norm_num, fun i ↦ ⟨by simp, ?_, ?_, ?_, ?_⟩⟩
  · exact gapScaledOrderParamRHS_ne_printed 0 (1 / 100) 100 (2 / 5) (_ ) 0 0
      (by norm_num) (by norm_num) (hdeg_ne i) (by norm_num)
  · intro heq; have hre := congrArg Complex.re heq; simp at hre
    exact hdeg_ne i (by linarith)
  · rw [firingRateFromOrderParam_zero, gapFiringRateRHS_def, gapFiringRateRHS_def]
    intro heq; field_simp [hpi] at heq; exact hdeg_ne i (by linarith)
  · rw [gapNeutralCoupling_def, Fin.sum_univ_two, gapMeanVoltageRHS_def, gapMeanVoltageRHS_def]
    intro heq; exact hdeg_ne i (by norm_num at heq; linarith)

/-- **Derivation of Neutral Gap-Junction Coupling**: for `N ≠ 0` and `mk ≠ 0`, substituting
`neutralUndirectedAssortativity` into `gapAssortativeCoupling` yields `gapNeutralCoupling`. -/
theorem gapAssortativeCoupling_neutral {κ : Type*} [Fintype κ] {N mk : ℝ}
    (hN : N ≠ 0) (hmk : mk ≠ 0) (deg P V : κ → ℝ) (i : κ) :
    gapAssortativeCoupling N mk P
      (fun j i' ↦ neutralUndirectedAssortativity N mk (deg j) (deg i')) V i =
      gapNeutralCoupling mk deg P V i := by
  rw [gapAssortativeCoupling_def, gapNeutralCoupling_def]
  have hsum : (∑ j : κ, P j * neutralUndirectedAssortativity N mk (deg j) (deg i) * V j) =
      (deg i / (N * mk)) * ∑ j : κ, deg j * P j * V j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neutralUndirectedAssortativity_def]; ring
  rw [hsum]; field_simp [hN, hmk]

/-- **Synchronized Voltage Property**: when `∑ j, deg j * P j = mk` (`mk ≠ 0`), a constant voltage
`V₀` gives `T_i = (deg i / mk) * V₀` and zero degree-scaled diffusive coupling. -/
theorem gapNeutralCoupling_const {κ : Type*} [Fintype κ] {mk : ℝ} (hmk : mk ≠ 0)
    {deg P : κ → ℝ} (hmean : (∑ j : κ, deg j * P j) = mk) (g V₀ : ℝ) (i : κ) :
    gapNeutralCoupling mk deg P (fun _ ↦ V₀) i = (deg i / mk) * V₀ ∧
      g * gapNeutralCoupling mk deg P (fun _ ↦ V₀) i - (g * deg i / mk) * V₀ = 0 := by
  have hT : gapNeutralCoupling mk deg P (fun _ ↦ V₀) i = (deg i / mk) * V₀ := by
    rw [gapNeutralCoupling_def, ← Finset.sum_mul, hmean]; field_simp [hmk]
  exact ⟨hT, by rw [hT]; ring⟩

/-- **Homogeneous-Degree 2D ODE Reduction**: when all neurons share degree `k₀ ≠ 0` and
`∑ j, P j = 1`, `gapNeutralCoupling` reduces to `T = V_hom`, printed and scaled systems agree, and
homogeneous solutions reduce to `dφ/dt = Δ / π + 2 φ V - g φ`, `dV/dt = η₀ - π^2 φ^2 + V^2`. -/
theorem gapNeutralCoupling_homogeneous_reduction {κ : Type*} [Fintype κ] [Nonempty κ]
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {P : κ → ℝ} (hP : (∑ j : κ, P j) = 1)
    (η₀ Δ g : ℝ) (φ V : ℝ → ℝ) (t : ℝ) :
    (∑ j : κ, k₀ * P j) = k₀ ∧
      (∀ i : κ, gapNeutralCoupling k₀ (fun _ ↦ k₀) P (fun _ ↦ V t) i = V t) ∧
      gapFiringRateRHS Δ (g * k₀ / k₀) (φ t) (V t) = gapFiringRateRHS Δ g (φ t) (V t) ∧
      gapMeanVoltageRHS η₀ g (g * k₀ / k₀) (V t) (φ t) (V t) =
        η₀ - Real.pi ^ 2 * φ t ^ 2 + V t ^ 2 ∧
      gapMeanVoltageRHS η₀ g g (V t) (φ t) (V t) = η₀ - Real.pi ^ 2 * φ t ^ 2 + V t ^ 2 ∧
      ((∀ i : κ, HasDerivAt φ (gapFiringRateRHS Δ (g * k₀ / k₀) (φ t) (V t)) t ∧
          HasDerivAt V (gapMeanVoltageRHS η₀ g (g * k₀ / k₀)
            (gapNeutralCoupling k₀ (fun _ ↦ k₀) P (fun _ ↦ V t) i) (φ t) (V t)) t) ↔
        (HasDerivAt φ (Δ / Real.pi + 2 * φ t * V t - g * φ t) t ∧
          HasDerivAt V (η₀ - Real.pi ^ 2 * φ t ^ 2 + V t ^ 2) t)) := by
  have hmean : (∑ j : κ, k₀ * P j) = k₀ := by rw [← Finset.mul_sum, hP, mul_one]
  have hT : ∀ i : κ, gapNeutralCoupling k₀ (fun _ ↦ k₀) P (fun _ ↦ V t) i = V t := fun i ↦ by
    rw [(gapNeutralCoupling_const hk₀ hmean g (V t) i).1, div_self hk₀, one_mul]
  have hγ : g * k₀ / k₀ = g := mul_div_cancel_right₀ g hk₀
  have hV_rhs : gapMeanVoltageRHS η₀ g g (V t) (φ t) (V t) =
      η₀ - Real.pi ^ 2 * φ t ^ 2 + V t ^ 2 := by rw [gapMeanVoltageRHS_def]; ring
  refine ⟨hmean, hT, by rw [hγ], by rw [hγ, hV_rhs], hV_rhs, ?_⟩
  constructor
  · intro hall; obtain ⟨i₀⟩ := ‹Nonempty κ›; rcases hall i₀ with ⟨hφ, hV⟩
    rw [hT i₀, hγ, hV_rhs] at hV; rw [hγ, gapFiringRateRHS_def] at hφ; exact ⟨hφ, hV⟩
  · rintro ⟨hφ, hV⟩ i; rw [hT i, hγ, hV_rhs, gapFiringRateRHS_def]; exact ⟨hφ, hV⟩

/-- **Discrete Degree-Scaling Invariance**: scaling `deg' j = α * deg j` (`α ≠ 0`, `mk ≠ 0`)
preserves relative degrees and leaves `gapNeutralCoupling` invariant. -/
theorem gapNeutralCoupling_scale_invariant {κ : Type*} [Fintype κ] {α mk : ℝ}
    (hα : α ≠ 0) (hmk : mk ≠ 0) (deg P V : κ → ℝ) (i : κ) :
    (α * deg i) / (α * mk) = deg i / mk ∧
      gapNeutralCoupling (α * mk) (fun j ↦ α * deg j) P V i = gapNeutralCoupling mk deg P V i := by
  refine ⟨mul_div_mul_left (deg i) mk hα, ?_⟩
  rw [gapNeutralCoupling_def, gapNeutralCoupling_def]
  have hsum : (∑ j : κ, (α * deg j) * P j * V j) = α * ∑ j : κ, deg j * P j * V j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; field_simp [hα, hmk]

/-- **Continuous Degree-Density Scaling Invariance**: for `0 < α` and `mk ≠ 0`, rescaling `u = α k'`
and `P_α(u) = (1 / α) P(u / α)` leaves the neutral-assortativity coupling integral invariant. -/
theorem gapNeutralCoupling_continuous_scale_invariant {α mk : ℝ} (hα : 0 < α) (hmk : mk ≠ 0)
    (k : ℝ) (P V : ℝ → ℝ) :
    (α * k / (α * mk) ^ 2) * (∫ u : ℝ, u * ((1 / α) * P (u / α)) * V (u / α)) =
      (k / mk ^ 2) * ∫ k' : ℝ, k' * P k' * V k' := by
  have hα_ne : α ≠ 0 := hα.ne'
  let f : ℝ → ℝ := fun k' ↦ k' * P k' * V k'
  have hfun : (fun u : ℝ ↦ u * ((1 / α) * P (u / α)) * V (u / α)) = fun u : ℝ ↦ f (u / α) := by
    ext u; dsimp [f]; field_simp [hα_ne]
  rw [hfun, Measure.integral_comp_div f α, smul_eq_mul, abs_of_pos hα]
  dsimp [f]; field_simp [hα_ne, hmk]

/-- Exact partial derivatives, trace `4 V - g`, and determinant `2 V (2 V - g) + 4 π^2 φ^2` of the
`2 × 2` Jacobian of the homogeneous `(φ, V)` gap-junction system. -/
theorem hasDerivAt_gapHomogeneous_jacobian (η₀ Δ g φ V : ℝ) :
    HasDerivAt (fun x : ℝ ↦ gapFiringRateRHS Δ g x V) (2 * V - g) φ ∧
      HasDerivAt (fun y : ℝ ↦ gapFiringRateRHS Δ g φ y) (2 * φ) V ∧
      HasDerivAt (fun x : ℝ ↦ η₀ - Real.pi ^ 2 * x ^ 2 + V ^ 2) (-2 * Real.pi ^ 2 * φ) φ ∧
      HasDerivAt (fun y : ℝ ↦ η₀ - Real.pi ^ 2 * φ ^ 2 + y ^ 2) (2 * V) V ∧
      (2 * V - g) + 2 * V = 4 * V - g ∧
      (2 * V - g) * (2 * V) - (2 * φ) * (-2 * Real.pi ^ 2 * φ) =
        2 * V * (2 * V - g) + 4 * Real.pi ^ 2 * φ ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, by ring, by ring⟩
  · convert ((hasDerivAt_const φ (Δ / Real.pi)).add
        (((hasDerivAt_id φ).const_mul 2).mul_const V)).sub ((hasDerivAt_id φ).const_mul g) using 1
    · ext x; exact gapFiringRateRHS_def Δ g x V
    · ring
  · convert ((hasDerivAt_const V (Δ / Real.pi)).add ((hasDerivAt_id V).const_mul (2 * φ))).sub
      (hasDerivAt_const V (g * φ)) using 1
    · ext y; exact gapFiringRateRHS_def Δ g φ y
    · ring
  · convert ((hasDerivAt_const φ η₀).sub ((hasDerivAt_pow 2 φ).const_mul (Real.pi ^ 2))).add
      (hasDerivAt_const φ (V ^ 2)) using 1; ring
  · convert (hasDerivAt_const V (η₀ - Real.pi ^ 2 * φ ^ 2)).add (hasDerivAt_pow 2 V) using 1; ring

private lemma hurwitz_two_by_two_re_neg {tr det : ℝ} (htr : tr < 0) (hdet : 0 < det)
    {μ : ℂ} (hchar : μ ^ 2 - (tr : ℂ) * μ + (det : ℂ) = 0) : μ.re < 0 := by
  have him : (μ ^ 2 - (tr : ℂ) * μ + (det : ℂ)).im = 0 := by rw [hchar, Complex.zero_im]
  have hre : (μ ^ 2 - (tr : ℂ) * μ + (det : ℂ)).re = 0 := by rw [hchar, Complex.zero_re]
  simp only [pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.add_re, Complex.sub_re, Complex.mul_re,
    sub_zero] at him hre
  rcases mul_eq_zero.mp (show μ.im * (2 * μ.re - tr) = 0 by linarith) with him0 | hre_eq
  · rw [him0] at hre
    by_contra hge; push Not at hge
    linarith [mul_nonpos_of_nonneg_of_nonpos hge (by linarith : tr - μ.re ≤ 0)]
  · linarith

/-- **Linearly Asymptotically Stable Quiescent Fixed Point at Positive Drive `η₀ = 1 / 2000 > 0`**:
at `Δ = 1 / 100`, `g = 2 / 5`, `η₀ = 1 / 2000 > 0`, and homogeneous degree (`σ = 0`), there exists
an equilibrium `(φ*, V*)` with `0 < φ*` and `V* ∈ (-1 / 50, 0)` whose `2 × 2` Jacobian has negative
trace, positive determinant, and `Re(μ) < 0` for every complex eigenvalue `μ`. -/
theorem exists_stable_quiescent_fixedPoint_pos_drive :
    let Δ : ℝ := 1 / 100; let g : ℝ := 2 / 5; let η₀ : ℝ := 1 / 2000
    0 < η₀ ∧ ∃ φ_star V_star : ℝ,
      0 < φ_star ∧ V_star ∈ Ioo (-1 / 50 : ℝ) 0 ∧
      gapFiringRateRHS Δ g φ_star V_star = 0 ∧
      η₀ - Real.pi ^ 2 * φ_star ^ 2 + V_star ^ 2 = 0 ∧
      4 * V_star - g < 0 ∧
      0 < 2 * V_star * (2 * V_star - g) + 4 * Real.pi ^ 2 * φ_star ^ 2 ∧
      (∀ μ : ℂ, μ ^ 2 - ((4 * V_star - g : ℝ) : ℂ) * μ +
        ((2 * V_star * (2 * V_star - g) + 4 * Real.pi ^ 2 * φ_star ^ 2 : ℝ) : ℂ) = 0 →
          μ.re < 0) := by
  dsimp only; refine ⟨by norm_num, ?_⟩
  let F : ℝ → ℝ := fun V ↦ (1 / 2000 : ℝ) - 1 / (40 - 200 * V) ^ 2 + V ^ 2
  have hcont : ContinuousOn F (Icc (-1 / 50 : ℝ) 0) :=
    (continuousOn_const.sub (continuousOn_const.div (by fun_prop)
      fun V hV ↦ pow_ne_zero 2 (by linarith [hV.2]))).add (continuous_pow 2).continuousOn
  have hF_left : 0 < F (-1 / 50) := by dsimp [F]; norm_num
  have hF_right : F 0 < 0 := by dsimp [F]; norm_num
  obtain ⟨V_star, hV_Icc, hFV⟩ := intermediate_value_Icc' (by norm_num : (-1 / 50 : ℝ) ≤ 0)
    hcont ⟨hF_right.le, hF_left.le⟩
  have hV_Ioo : V_star ∈ Ioo (-1 / 50 : ℝ) 0 :=
    ⟨lt_of_le_of_ne hV_Icc.1 (fun h ↦ by subst h; linarith),
      lt_of_le_of_ne hV_Icc.2 (fun h ↦ by subst h; linarith)⟩
  let φ_star : ℝ := 1 / (Real.pi * (40 - 200 * V_star))
  have hden_pos : 0 < 40 - 200 * V_star := by linarith [hV_Ioo.2]
  have hφ_pos : 0 < φ_star := by dsimp [φ_star]; positivity
  have htr_neg : 4 * V_star - 2 / 5 < 0 := by linarith [hV_Ioo.2]
  have hdet_pos : 0 < 2 * V_star * (2 * V_star - 2 / 5) + 4 * Real.pi ^ 2 * φ_star ^ 2 := by
    have h1 := mul_pos_of_neg_of_neg (by linarith [hV_Ioo.2] : 2 * V_star < 0)
      (by linarith [hV_Ioo.2] : 2 * V_star - 2 / 5 < 0)
    linarith [show 0 < 4 * Real.pi ^ 2 * φ_star ^ 2 by positivity]
  refine ⟨φ_star, V_star, hφ_pos, hV_Ioo, ?_, ?_, htr_neg, hdet_pos,
    fun μ hμ ↦ hurwitz_two_by_two_re_neg htr_neg hdet_pos hμ⟩
  · rw [gapFiringRateRHS_def]; dsimp [φ_star]
    field_simp [Real.pi_pos.ne', hden_pos.ne']; ring
  · have hpi_sq : Real.pi ^ 2 * φ_star ^ 2 = 1 / (40 - 200 * V_star) ^ 2 := by
      dsimp [φ_star]; field_simp [Real.pi_pos.ne', hden_pos.ne']
    rw [hpi_sq]; exact hFV

end Papers.arxiv_2104_14666
