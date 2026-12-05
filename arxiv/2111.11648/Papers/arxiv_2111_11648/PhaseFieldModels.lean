module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janel Chua, Vaibhav Agrawal, Timothy
   Breitzman, George Gazonas, Kaushik Dayal, "Phase-Field Modeling and Peridynamics for Defect
   Dynamics, and an Augmented Phase-Field Model with Viscous Stresses", arXiv:2111.11648,
   https://arxiv.org/abs/2111.11648, DOI: https://doi.org/10.1016/j.jmps.2021.104716. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11648.ConstitutiveResponse
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Phase-Field Models for One-Dimensional Interface Motion

Formalization of Section `` ("Interface Motion in Existing Phase-Field Models") of
`arXiv:2111.11648` (`manuscript.tex`), covering:

1. **Modulated elastic modulus and phase-field stress**: smooth interpolation `modulatedModulus`
   between `E₁` and `E₂` via `regHeaviside`, midpoint and range bounds, sharp-interface limits as
   `l → 0⁺`, derivatives, and the phase-field constitutive stress `pfStress`.
2. **Standard Phase-Field Model (SPFM)**: double-well potential `spfmWellEnergy` with symmetric
   minima at `0` and `1` and positive midpoint barrier `Theta / 16`, local energy density
   `spfmLocalDensity`, total energy functional `spfmEnergy` and its identification with
   `TauCeti.lagrangianAction` via `spfmLagrangian`, driving force `spfmDrivingForce`, rigorous
   first-variation Euler–Lagrange formulas `hasDerivAt_spfmEnergy_phi` and
   `hasDerivAt_spfmEnergy_u`, and the coupled evolution system `IsSPFMSolution`.
3. **Dynamic Phase-Field Model (DPFM)**: quadratic Taylor-branch expansions `dpfmTaylorBranch`
   about arbitrary base strains `ε₀` in phase 1 and phase 2 (independent of `ε₀`), local energy
   density `dpfmLocalDensity` and its equivalence `dpfmLocalDensity_eq_taylor`, total energy
   `dpfmEnergy`, Lagrangian `dpfmLagrangian`, driving force `dpfmDrivingForce`, rigorous first
   variations `hasDerivAt_dpfmEnergy_phi` and `hasDerivAt_dpfmEnergy_u`, evolution predicate
   `IsDPFMSolution`, linear-kinetics specialization `IsDPFMLinearSolution`, and the global
   monotonicity / non-nucleation (zero-barrier) theorem.
4. **Benchmark evaluations**: barrier vs. barrier-free behavior and non-vacuity steady-state PDE
   witnesses at `(E₁, E₂, ε₁m, ε₂m, dPsi) = (5, 1, 1, 2, 4)`.

## Main declarations

* `Papers.arxiv_2111_11648.modulatedModulus`, `Papers.arxiv_2111_11648.modulatedModulus_def`,
  `Papers.arxiv_2111_11648.modulatedModulus_half`,
  `Papers.arxiv_2111_11648.modulatedModulus_mem_Ioo`,
  `Papers.arxiv_2111_11648.tendsto_modulatedModulus_of_lt_half`,
  `Papers.arxiv_2111_11648.tendsto_modulatedModulus_of_gt_half`,
  `Papers.arxiv_2111_11648.contDiff_modulatedModulus`,
  `Papers.arxiv_2111_11648.hasDerivAt_modulatedModulus`,
  `Papers.arxiv_2111_11648.deriv_modulatedModulus`, `Papers.arxiv_2111_11648.pfStress`,
  `Papers.arxiv_2111_11648.pfStress_def`, `Papers.arxiv_2111_11648.contDiff_pfStress`.
* `Papers.arxiv_2111_11648.spfmWellEnergy`, `Papers.arxiv_2111_11648.spfmWellEnergy_def`,
  `Papers.arxiv_2111_11648.spfmWellEnergy_zero`, `Papers.arxiv_2111_11648.spfmWellEnergy_one`,
  `Papers.arxiv_2111_11648.spfmWellEnergy_symmetric_min`,
  `Papers.arxiv_2111_11648.spfmWellEnergy_symmetric_eq_zero_iff`,
  `Papers.arxiv_2111_11648.spfmWellEnergy_symmetric_half_pos`,
  `Papers.arxiv_2111_11648.contDiff_spfmWellEnergy`,
  `Papers.arxiv_2111_11648.hasDerivAt_spfmWellEnergy`,
  `Papers.arxiv_2111_11648.deriv_spfmWellEnergy`,
  `Papers.arxiv_2111_11648.deriv_spfmWellEnergy_symmetric_critical`,
  `Papers.arxiv_2111_11648.spfmLocalDensity`, `Papers.arxiv_2111_11648.spfmLocalDensity_def`,
  `Papers.arxiv_2111_11648.spfmEnergy`, `Papers.arxiv_2111_11648.spfmEnergy_def`,
  `Papers.arxiv_2111_11648.spfmLagrangian`, `Papers.arxiv_2111_11648.spfmLagrangian_def`,
  `Papers.arxiv_2111_11648.spfmEnergy_eq_lagrangianAction`,
  `Papers.arxiv_2111_11648.spfmDrivingForce`,
  `Papers.arxiv_2111_11648.spfmDrivingForce_def`, `Papers.arxiv_2111_11648.spfmDrivingForce_eq`,
  `Papers.arxiv_2111_11648.hasDerivAt_spfmEnergy_phi`,
  `Papers.arxiv_2111_11648.hasDerivAt_spfmEnergy_u`,
  `Papers.arxiv_2111_11648.IsSPFMSolution`, `Papers.arxiv_2111_11648.isSPFMSolution_def`.
* `Papers.arxiv_2111_11648.dpfmTaylorBranch`, `Papers.arxiv_2111_11648.dpfmTaylorBranch_def`,
  `Papers.arxiv_2111_11648.dpfmTaylorBranch_phase1`,
  `Papers.arxiv_2111_11648.dpfmTaylorBranch_phase2`,
  `Papers.arxiv_2111_11648.dpfmLocalDensity`, `Papers.arxiv_2111_11648.dpfmLocalDensity_def`,
  `Papers.arxiv_2111_11648.dpfmLocalDensity_eq_taylor`, `Papers.arxiv_2111_11648.dpfmEnergy`,
  `Papers.arxiv_2111_11648.dpfmEnergy_def`, `Papers.arxiv_2111_11648.dpfmLagrangian`,
  `Papers.arxiv_2111_11648.dpfmLagrangian_def`,
  `Papers.arxiv_2111_11648.dpfmEnergy_eq_lagrangianAction`,
  `Papers.arxiv_2111_11648.dpfmDrivingForce`, `Papers.arxiv_2111_11648.dpfmDrivingForce_def`,
  `Papers.arxiv_2111_11648.dpfmDrivingForce_eq`,
  `Papers.arxiv_2111_11648.hasDerivAt_dpfmEnergy_phi`,
  `Papers.arxiv_2111_11648.hasDerivAt_dpfmEnergy_u`, `Papers.arxiv_2111_11648.IsDPFMSolution`,
  `Papers.arxiv_2111_11648.isDPFMSolution_def`, `Papers.arxiv_2111_11648.IsDPFMLinearSolution`,
  `Papers.arxiv_2111_11648.isDPFMLinearSolution_def`,
  `Papers.arxiv_2111_11648.isDPFMLinearSolution_iff`.
* `Papers.arxiv_2111_11648.hasDerivAt_dpfmLocalDensity_phi`,
  `Papers.arxiv_2111_11648.deriv_dpfmLocalDensity_phi`,
  `Papers.arxiv_2111_11648.deriv_dpfmLocalDensity_phi_ne_zero`,
  `Papers.arxiv_2111_11648.strictMono_dpfmLocalDensity_of_pos`,
  `Papers.arxiv_2111_11648.strictAnti_dpfmLocalDensity_of_neg`,
  `Papers.arxiv_2111_11648.strictMono_or_strictAnti_dpfmLocalDensity`,
  `Papers.arxiv_2111_11648.dpfmLocalDensity_const_of_eq_zero`,
  `Papers.arxiv_2111_11648.spfm_benchmark_barrier_pos`,
  `Papers.arxiv_2111_11648.dpfm_benchmark_no_barrier`,
  `Papers.arxiv_2111_11648.isSPFMSolution_benchmark`,
  `Papers.arxiv_2111_11648.isDPFMLinearSolution_benchmark`.

## Source correspondence

In `manuscript.tex`:
- Section ``:
  - Subsection `` (``,
    ``, ``,
    ``): `modulatedModulus`, `pfStress`, `spfmWellEnergy`,
    `spfmLocalDensity`, `spfmEnergy`, `spfmDrivingForce`, `IsSPFMSolution`.
  - Subsection `` (``,
    ``, ``,
    ``): `dpfmTaylorBranch`, `dpfmLocalDensity`, `dpfmEnergy`,
    `dpfmDrivingForce`, `IsDPFMSolution`, `IsDPFMLinearSolution`, and the no-barrier /
    non-nucleation monotonicity theorems.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2111_11648

/-! ### Common phase-field modulus and stress -/

/-- Smoothly modulated elastic modulus interpolating between phase-1 modulus `E₁` and phase-2
modulus `E₂` via `regHeaviside l (φ - 1 / 2)`. -/
@[expose] def modulatedModulus (E₁ E₂ l φ : ℝ) : ℝ :=
  (1 - regHeaviside l (φ - 1 / 2)) * E₁ + regHeaviside l (φ - 1 / 2) * E₂

/-- Definitional formula for `Papers.arxiv_2111_11648.modulatedModulus`. -/
theorem modulatedModulus_def (E₁ E₂ l φ : ℝ) :
    modulatedModulus E₁ E₂ l φ =
      (1 - regHeaviside l (φ - 1 / 2)) * E₁ + regHeaviside l (φ - 1 / 2) * E₂ := rfl

/-- At the phase transition midpoint `φ = 1 / 2`, `modulatedModulus` equals `(E₁ + E₂) / 2`. -/
theorem modulatedModulus_half (E₁ E₂ l : ℝ) :
    modulatedModulus E₁ E₂ l (1 / 2) = (E₁ + E₂) / 2 := by
  rw [modulatedModulus_def, sub_self, regHeaviside_zero]
  ring

/-- Whenever `E₂ < E₁`, `modulatedModulus E₁ E₂ l φ` lies strictly between `E₂` and `E₁`. -/
theorem modulatedModulus_mem_Ioo {E₁ E₂ : ℝ} (hE : E₂ < E₁) (l φ : ℝ) :
    modulatedModulus E₁ E₂ l φ ∈ Ioo E₂ E₁ := by
  have hmem := regHeaviside_mem_Ioo l (φ - 1 / 2)
  rw [modulatedModulus_def]
  exact ⟨by nlinarith [hmem.1, hmem.2], by nlinarith [hmem.1, hmem.2]⟩

/-- Sharp-interface limit for `φ < 1 / 2`: `modulatedModulus E₁ E₂ l φ → E₁` as `l → 0⁺`. -/
theorem tendsto_modulatedModulus_of_lt_half {E₁ E₂ φ : ℝ} (hφ : φ < 1 / 2) :
    Tendsto (fun l ↦ modulatedModulus E₁ E₂ l φ) (𝓝[>] 0) (𝓝 E₁) := by
  have heq : (fun l ↦ modulatedModulus E₁ E₂ l φ) =
      fun l ↦ (1 - regHeaviside l (φ - 1 / 2)) * E₁ + regHeaviside l (φ - 1 / 2) * E₂ :=
    funext fun l ↦ modulatedModulus_def E₁ E₂ l φ
  rw [heq]
  have hH : Tendsto (fun l ↦ regHeaviside l (φ - 1 / 2)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_regHeaviside_nhdsWithin_zero_of_neg (sub_neg.mpr hφ)
  have hlim : Tendsto
      (fun l ↦ (1 - regHeaviside l (φ - 1 / 2)) * E₁ + regHeaviside l (φ - 1 / 2) * E₂)
      (𝓝[>] 0) (𝓝 ((1 - 0) * E₁ + 0 * E₂)) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hH).mul_const E₁).add (hH.mul_const E₂)
  simpa using hlim

/-- Sharp-interface limit for `1 / 2 < φ`: `modulatedModulus E₁ E₂ l φ → E₂` as `l → 0⁺`. -/
theorem tendsto_modulatedModulus_of_gt_half {E₁ E₂ φ : ℝ} (hφ : 1 / 2 < φ) :
    Tendsto (fun l ↦ modulatedModulus E₁ E₂ l φ) (𝓝[>] 0) (𝓝 E₂) := by
  have heq : (fun l ↦ modulatedModulus E₁ E₂ l φ) =
      fun l ↦ (1 - regHeaviside l (φ - 1 / 2)) * E₁ + regHeaviside l (φ - 1 / 2) * E₂ :=
    funext fun l ↦ modulatedModulus_def E₁ E₂ l φ
  rw [heq]
  have hH : Tendsto (fun l ↦ regHeaviside l (φ - 1 / 2)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_regHeaviside_nhdsWithin_zero_of_pos (sub_pos.mpr hφ)
  have hlim : Tendsto
      (fun l ↦ (1 - regHeaviside l (φ - 1 / 2)) * E₁ + regHeaviside l (φ - 1 / 2) * E₂)
      (𝓝[>] 0) (𝓝 ((1 - 1) * E₁ + 1 * E₂)) :=
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hH).mul_const E₁).add (hH.mul_const E₂)
  simpa using hlim

/-- The modulated elastic modulus `modulatedModulus E₁ E₂ l` is `C^n` smooth on `ℝ`. -/
@[fun_prop]
theorem contDiff_modulatedModulus (E₁ E₂ l : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (modulatedModulus E₁ E₂ l) := by
  rw [show modulatedModulus E₁ E₂ l =
      fun φ ↦ (1 - regHeaviside l (φ - 1 / 2)) * E₁ + regHeaviside l (φ - 1 / 2) * E₂ from
    funext (modulatedModulus_def E₁ E₂ l)]
  have hH : ContDiff ℝ n (fun φ : ℝ ↦ regHeaviside l (φ - 1 / 2)) :=
    (contDiff_regHeaviside l).comp (contDiff_id.sub contDiff_const)
  exact ((contDiff_const.sub hH).mul contDiff_const).add (hH.mul contDiff_const)

/-- Derivative of `modulatedModulus E₁ E₂ l` at `φ`:
`(E₂ - E₁) * deriv (regHeaviside l) (φ - 1 / 2)`. -/
theorem hasDerivAt_modulatedModulus (E₁ E₂ l φ : ℝ) :
    HasDerivAt (modulatedModulus E₁ E₂ l)
      ((E₂ - E₁) * deriv (regHeaviside l) (φ - 1 / 2)) φ := by
  rw [show modulatedModulus E₁ E₂ l =
      fun ψ ↦ (1 - regHeaviside l (ψ - 1 / 2)) * E₁ + regHeaviside l (ψ - 1 / 2) * E₂ from
    funext (modulatedModulus_def E₁ E₂ l)]
  have hH0 : HasDerivAt (regHeaviside l) (deriv (regHeaviside l) (φ - 1 / 2)) (φ - 1 / 2) :=
    (hasDerivAt_regHeaviside l (φ - 1 / 2)).differentiableAt.hasDerivAt
  have hH : HasDerivAt (fun ψ ↦ regHeaviside l (ψ - 1 / 2))
      (deriv (regHeaviside l) (φ - 1 / 2) * 1) φ := by
    simpa [Function.comp_def] using hH0.comp φ ((hasDerivAt_id' φ).sub_const (1 / 2))
  convert (((hasDerivAt_const φ (1 : ℝ)).sub hH).mul_const E₁).add (hH.mul_const E₂) using 1
  ring

/-- `deriv (modulatedModulus E₁ E₂ l) φ = (E₂ - E₁) * deriv (regHeaviside l) (φ - 1 / 2)`. -/
theorem deriv_modulatedModulus (E₁ E₂ l φ : ℝ) :
    deriv (modulatedModulus E₁ E₂ l) φ = (E₂ - E₁) * deriv (regHeaviside l) (φ - 1 / 2) :=
  (hasDerivAt_modulatedModulus E₁ E₂ l φ).deriv

/-- Phase-field constitutive stress `σ(x) = E(φ(x)) ∂_x u(x)`. -/
@[expose] def pfStress (E₁ E₂ l : ℝ) (u phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  modulatedModulus E₁ E₂ l (phi x) * deriv u x

/-- Definitional formula for `Papers.arxiv_2111_11648.pfStress`. -/
theorem pfStress_def (E₁ E₂ l : ℝ) (u phi : ℝ → ℝ) (x : ℝ) :
    pfStress E₁ E₂ l u phi x = modulatedModulus E₁ E₂ l (phi x) * deriv u x := rfl

/-- Smoothness of `pfStress`: if `u` is `C^(n+1)` and `phi` is `C^n`, then `pfStress` is `C^n`. -/
theorem contDiff_pfStress {E₁ E₂ l : ℝ} {u phi : ℝ → ℝ} {n : WithTop ℕ∞}
    (hu : ContDiff ℝ (n + 1) u) (hphi : ContDiff ℝ n phi) :
    ContDiff ℝ n (pfStress E₁ E₂ l u phi) := by
  rw [show pfStress E₁ E₂ l u phi =
      fun x ↦ modulatedModulus E₁ E₂ l (phi x) * deriv u x from
    funext (pfStress_def E₁ E₂ l u phi)]
  exact ((contDiff_modulatedModulus E₁ E₂ l).comp hphi).mul hu.deriv'

/-! ### Private first-variation and Lagrangian-action helpers -/

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

private lemma deriv_prod_pair {u phi : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hphi : DifferentiableAt ℝ phi x) :
    deriv (fun y ↦ (u y, phi y)) x = (deriv u x, deriv phi x) :=
  (HasDerivAt.prodMk hu.hasDerivAt hphi.hasDerivAt).deriv

private lemma hasDerivAt_intervalIntegral_of_continuous
    {F F' : ℝ → ℝ → ℝ} {s₀ a b : ℝ}
    (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (hdiff : ∀ s x, HasDerivAt (fun r ↦ F r x) (F' s x) s) :
    HasDerivAt (fun s ↦ ∫ x in a..b, F s x) (∫ x in a..b, F' s₀ x) s₀ := by
  have hK : IsCompact (Metric.closedBall s₀ 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall s₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (F := F) (F' := F') (x₀ := s₀)
    (bound := fun _ ↦ C) (Metric.closedBall_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun s ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b)
    (hF'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun x hx s hs ↦ by
      simpa [Function.uncurry] using hC (s, x) ⟨hs, uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun x _ s _ ↦ hdiff s x)).2

private lemma first_variation_integral_ibp
    {Efn : ℝ → ℝ} {F F' : ℝ → ℝ → ℝ} {A B B' v v' : ℝ → ℝ} {a b : ℝ}
    (hE : ∀ s, Efn s = ∫ x in a..b, F s x)
    (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (hdiff : ∀ s x, HasDerivAt (fun r ↦ F r x) (F' s x) s)
    (hF'0 : ∀ x, F' 0 x = A x * v x + B x * v' x)
    (hA : Continuous A)
    (hB : ∀ x, HasDerivAt B (B' x) x)
    (hB' : Continuous B')
    (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : Continuous v')
    (hva : v a = 0) (hvb : v b = 0) :
    HasDerivAt Efn (-(∫ x in a..b, (-(A x - B' x)) * v x)) 0 := by
  have hvar := hasDerivAt_intervalIntegral_of_continuous hF hF' hdiff (s₀ := 0) (a := a) (b := b)
  have hEeq : Efn = fun s ↦ ∫ x in a..b, F s x := funext hE
  rw [hEeq]
  refine hvar.congr_deriv ?_
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun x ↦ (hv x).continuousAt
  have hB_cont : Continuous B := continuous_iff_continuousAt.mpr fun x ↦ (hB x).continuousAt
  have hintA : IntervalIntegrable (fun x ↦ A x * v x) MeasureTheory.volume a b :=
    (hA.mul hv_cont).intervalIntegrable a b
  have hintBv' : IntervalIntegrable (fun x ↦ B x * v' x) MeasureTheory.volume a b :=
    (hB_cont.mul hv').intervalIntegrable a b
  have hintB'v : IntervalIntegrable (fun x ↦ B' x * v x) MeasureTheory.volume a b :=
    (hB'.mul hv_cont).intervalIntegrable a b
  have hibp : ∫ x in a..b, B x * v' x = B b * v b - B a * v a - ∫ x in a..b, B' x * v x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hB x) (fun x _ ↦ hv x) (hB'.intervalIntegrable a b) (hv'.intervalIntegrable a b)
  calc
    ∫ x in a..b, F' 0 x
        = ∫ x in a..b, A x * v x + B x * v' x :=
          intervalIntegral.integral_congr fun x _ ↦ hF'0 x
    _ = (∫ x in a..b, A x * v x) + ∫ x in a..b, B x * v' x :=
          intervalIntegral.integral_add hintA hintBv'
    _ = (∫ x in a..b, A x * v x) - ∫ x in a..b, B' x * v x := by
          rw [hibp, hva, hvb, mul_zero, mul_zero, sub_zero, zero_sub, ← sub_eq_add_neg]
    _ = ∫ x in a..b, (A x * v x - B' x * v x) :=
          (intervalIntegral.integral_sub hintA hintB'v).symm
    _ = ∫ x in a..b, -((-(A x - B' x)) * v x) :=
          intervalIntegral.integral_congr fun x _ ↦ by ring
    _ = -(∫ x in a..b, (-(A x - B' x)) * v x) :=
          intervalIntegral.integral_neg

private lemma energy_hasDerivAt_phi (alpha : ℝ) {W W_phi : ℝ → ℝ → ℝ}
    (hW_c : Continuous (Function.uncurry W))
    (hWp_c : Continuous (Function.uncurry W_phi))
    (hWp : ∀ ε φ, HasDerivAt (W ε) (W_phi ε φ) φ)
    {u phi eta : ℝ → ℝ} {a b : ℝ}
    (hu : ContDiff ℝ 1 u) (hphi : ContDiff ℝ 2 phi) (heta : ContDiff ℝ 1 eta)
    (ha : eta a = 0) (hb : eta b = 0) :
    HasDerivAt
      (fun s ↦ ∫ x in a..b,
        (1 / 2 : ℝ) * alpha * (deriv (fun y ↦ phi y + s * eta y) x) ^ 2 +
          W (deriv u x) (phi x + s * eta x))
      (-(∫ x in a..b,
        (-(deriv (fun p ↦ W (deriv u x) p) (phi x) - alpha * deriv^[2] phi x)) * eta x)) 0 := by
  have hphi_c : Continuous phi := hphi.continuous
  have hphi'_c : Continuous (deriv phi) := (hphi.of_le one_le_two).continuous_deriv_one
  have heta_c : Continuous eta := heta.continuous
  have heta'_c : Continuous (deriv eta) := heta.continuous_deriv_one
  have hu'_c : Continuous (deriv u) := hu.continuous_deriv_one
  have hphi_d : Differentiable ℝ phi := hphi.differentiable two_ne_zero
  have heta_d : Differentiable ℝ eta := heta.differentiable one_ne_zero
  have hphi'_d : Differentiable ℝ (deriv phi) := hphi.differentiable_deriv_two
  have hE : ∀ s,
      (∫ x in a..b, (1 / 2 : ℝ) * alpha * (deriv (fun y ↦ phi y + s * eta y) x) ^ 2 +
        W (deriv u x) (phi x + s * eta x)) =
      ∫ x in a..b, (1 / 2 : ℝ) * alpha * (deriv phi x + s * deriv eta x) ^ 2 +
        W (deriv u x) (phi x + s * eta x) := fun s ↦ by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hd : deriv (fun y ↦ phi y + s * eta y) x = deriv phi x + s * deriv eta x :=
      ((hphi_d x).hasDerivAt.add ((heta_d x).hasDerivAt.const_mul s)).deriv
    rw [hd]
  have hF_c : Continuous (Function.uncurry fun s x ↦
      (1 / 2 : ℝ) * alpha * (deriv phi x + s * deriv eta x) ^ 2 +
        W (deriv u x) (phi x + s * eta x)) := by
    change Continuous fun z : ℝ × ℝ ↦
      (1 / 2 : ℝ) * alpha * (deriv phi z.2 + z.1 * deriv eta z.2) ^ 2 +
        W (deriv u z.2) (phi z.2 + z.1 * eta z.2)
    have hgrad : Continuous (fun z : ℝ × ℝ ↦
        (1 / 2 : ℝ) * alpha * (deriv phi z.2 + z.1 * deriv eta z.2) ^ 2) :=
      continuous_const.mul
        (((hphi'_c.comp continuous_snd).add
          (continuous_fst.mul (heta'_c.comp continuous_snd))).pow 2)
    have hloc : Continuous (fun z : ℝ × ℝ ↦ W (deriv u z.2) (phi z.2 + z.1 * eta z.2)) :=
      hW_c.comp ((hu'_c.comp continuous_snd).prodMk
        ((hphi_c.comp continuous_snd).add (continuous_fst.mul (heta_c.comp continuous_snd))))
    exact hgrad.add hloc
  have hF'_c : Continuous (Function.uncurry fun s x ↦
      W_phi (deriv u x) (phi x + s * eta x) * eta x +
        alpha * (deriv phi x + s * deriv eta x) * deriv eta x) := by
    change Continuous fun z : ℝ × ℝ ↦
      W_phi (deriv u z.2) (phi z.2 + z.1 * eta z.2) * eta z.2 +
        alpha * (deriv phi z.2 + z.1 * deriv eta z.2) * deriv eta z.2
    have h1 : Continuous
        (fun z : ℝ × ℝ ↦ W_phi (deriv u z.2) (phi z.2 + z.1 * eta z.2) * eta z.2) :=
      (hWp_c.comp ((hu'_c.comp continuous_snd).prodMk
        ((hphi_c.comp continuous_snd).add (continuous_fst.mul (heta_c.comp continuous_snd))))).mul
        (heta_c.comp continuous_snd)
    have h2 : Continuous (fun z : ℝ × ℝ ↦
        alpha * (deriv phi z.2 + z.1 * deriv eta z.2) * deriv eta z.2) :=
      (continuous_const.mul
        ((hphi'_c.comp continuous_snd).add
          (continuous_fst.mul (heta'_c.comp continuous_snd)))).mul
        (heta'_c.comp continuous_snd)
    exact h1.add h2
  have hdiff : ∀ s x, HasDerivAt
      (fun r ↦ (1 / 2 : ℝ) * alpha * (deriv phi x + r * deriv eta x) ^ 2 +
        W (deriv u x) (phi x + r * eta x))
      (W_phi (deriv u x) (phi x + s * eta x) * eta x +
        alpha * (deriv phi x + s * deriv eta x) * deriv eta x) s := fun s x ↦ by
    have harg : HasDerivAt (fun r ↦ phi x + r * eta x) (eta x) s := by
      refine (((hasDerivAt_id' s).mul_const (eta x)).const_add (phi x)).congr_deriv ?_
      ring
    have harg' : HasDerivAt (fun r ↦ deriv phi x + r * deriv eta x) (deriv eta x) s := by
      refine (((hasDerivAt_id' s).mul_const (deriv eta x)).const_add (deriv phi x)).congr_deriv ?_
      ring
    have h1 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * alpha * (deriv phi x + r * deriv eta x) ^ 2)
        (alpha * (deriv phi x + s * deriv eta x) * deriv eta x) s := by
      refine (((hasDerivAt_sq (deriv phi x + s * deriv eta x)).comp s harg').const_mul
        ((1 / 2 : ℝ) * alpha)).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun r ↦ W (deriv u x) (phi x + r * eta x))
        (W_phi (deriv u x) (phi x + s * eta x) * eta x) s :=
      (hWp (deriv u x) (phi x + s * eta x)).comp s harg
    refine (h1.add h2).congr_deriv ?_
    ring
  have hA_eq : ∀ x, deriv (fun p ↦ W (deriv u x) p) (phi x) = W_phi (deriv u x) (phi x) :=
    fun x ↦ (hWp (deriv u x) (phi x)).deriv
  have hA_c : Continuous (fun x ↦ deriv (fun p ↦ W (deriv u x) p) (phi x)) := by
    simp_rw [hA_eq]
    exact hWp_c.comp (hu'_c.prodMk hphi_c)
  have hB : ∀ x, HasDerivAt (fun y ↦ alpha * deriv phi y) (alpha * deriv^[2] phi x) x :=
    fun x ↦ by simpa [Function.iterate_succ] using (hphi'_d x).hasDerivAt.const_mul alpha
  have hB'_c : Continuous (fun x ↦ alpha * deriv^[2] phi x) :=
    continuous_const.mul ((hphi.deriv' (n := 1)).continuous_deriv_one)
  exact first_variation_integral_ibp hE hF_c hF'_c hdiff
    (A := fun x ↦ deriv (fun p ↦ W (deriv u x) p) (phi x))
    (B := fun x ↦ alpha * deriv phi x) (B' := fun x ↦ alpha * deriv^[2] phi x)
    (v := eta) (v' := deriv eta)
    (fun x ↦ by simp only [zero_mul, add_zero, hA_eq]) hA_c hB hB'_c
    (fun x ↦ (heta_d x).hasDerivAt) heta'_c ha hb

private lemma energy_hasDerivAt_u (alpha E₁ E₂ l : ℝ) {W : ℝ → ℝ → ℝ}
    (hW_c : Continuous (Function.uncurry W))
    (hWe : ∀ ε φ, HasDerivAt (fun e ↦ W e φ) (modulatedModulus E₁ E₂ l φ * ε) ε)
    {u phi zeta : ℝ → ℝ} {a b : ℝ}
    (hu : ContDiff ℝ 2 u) (hphi : ContDiff ℝ 1 phi) (hzeta : ContDiff ℝ 1 zeta)
    (ha : zeta a = 0) (hb : zeta b = 0) :
    HasDerivAt
      (fun s ↦ ∫ x in a..b,
        (1 / 2 : ℝ) * alpha * (deriv phi x) ^ 2 +
          W (deriv (fun y ↦ u y + s * zeta y) x) (phi x))
      (-(∫ x in a..b, deriv (fun y ↦ pfStress E₁ E₂ l u phi y) x * zeta x)) 0 := by
  have hu'_c : Continuous (deriv u) := (hu.of_le one_le_two).continuous_deriv_one
  have hphi_c : Continuous phi := hphi.continuous
  have hphi'_c : Continuous (deriv phi) := hphi.continuous_deriv_one
  have hzeta'_c : Continuous (deriv zeta) := hzeta.continuous_deriv_one
  have hmod_c : Continuous (fun x ↦ modulatedModulus E₁ E₂ l (phi x)) :=
    (contDiff_modulatedModulus E₁ E₂ l (n := 0)).continuous.comp hphi_c
  have hu_d : Differentiable ℝ u := hu.differentiable two_ne_zero
  have hzeta_d : Differentiable ℝ zeta := hzeta.differentiable one_ne_zero
  have hE : ∀ s,
      (∫ x in a..b, (1 / 2 : ℝ) * alpha * (deriv phi x) ^ 2 +
        W (deriv (fun y ↦ u y + s * zeta y) x) (phi x)) =
      ∫ x in a..b, (1 / 2 : ℝ) * alpha * (deriv phi x) ^ 2 +
        W (deriv u x + s * deriv zeta x) (phi x) := fun s ↦ by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hd : deriv (fun y ↦ u y + s * zeta y) x = deriv u x + s * deriv zeta x :=
      ((hu_d x).hasDerivAt.add ((hzeta_d x).hasDerivAt.const_mul s)).deriv
    rw [hd]
  have hF_c : Continuous (Function.uncurry fun s x ↦
      (1 / 2 : ℝ) * alpha * (deriv phi x) ^ 2 + W (deriv u x + s * deriv zeta x) (phi x)) := by
    change Continuous fun z : ℝ × ℝ ↦
      (1 / 2 : ℝ) * alpha * (deriv phi z.2) ^ 2 + W (deriv u z.2 + z.1 * deriv zeta z.2) (phi z.2)
    have h1 : Continuous (fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * alpha * (deriv phi z.2) ^ 2) :=
      continuous_const.mul ((hphi'_c.comp continuous_snd).pow 2)
    have h2 : Continuous (fun z : ℝ × ℝ ↦ W (deriv u z.2 + z.1 * deriv zeta z.2) (phi z.2)) :=
      hW_c.comp (((hu'_c.comp continuous_snd).add
        (continuous_fst.mul (hzeta'_c.comp continuous_snd))).prodMk (hphi_c.comp continuous_snd))
    exact h1.add h2
  have hF'_c : Continuous (Function.uncurry fun s x ↦
      modulatedModulus E₁ E₂ l (phi x) * (deriv u x + s * deriv zeta x) * deriv zeta x) := by
    change Continuous fun z : ℝ × ℝ ↦
      modulatedModulus E₁ E₂ l (phi z.2) * (deriv u z.2 + z.1 * deriv zeta z.2) * deriv zeta z.2
    exact ((hmod_c.comp continuous_snd).mul
      ((hu'_c.comp continuous_snd).add (continuous_fst.mul (hzeta'_c.comp continuous_snd)))).mul
      (hzeta'_c.comp continuous_snd)
  have hdiff : ∀ s x, HasDerivAt
      (fun r ↦ (1 / 2 : ℝ) * alpha * (deriv phi x) ^ 2 +
        W (deriv u x + r * deriv zeta x) (phi x))
      (modulatedModulus E₁ E₂ l (phi x) * (deriv u x + s * deriv zeta x) * deriv zeta x) s :=
    fun s x ↦ by
      have harg : HasDerivAt (fun r ↦ deriv u x + r * deriv zeta x) (deriv zeta x) s := by
        convert ((hasDerivAt_id' s).mul_const (deriv zeta x)).const_add (deriv u x) using 1
        ring
      have hloc : HasDerivAt (fun r ↦ W (deriv u x + r * deriv zeta x) (phi x))
          (modulatedModulus E₁ E₂ l (phi x) * (deriv u x + s * deriv zeta x) * deriv zeta x) s := by
        simpa [Function.comp_def] using
          (hWe (deriv u x + s * deriv zeta x) (phi x)).comp s harg
      exact hloc.const_add _
  have hσ_c1 : ContDiff ℝ 1 (pfStress E₁ E₂ l u phi) := contDiff_pfStress hu hphi
  have hB : ∀ x, HasDerivAt (pfStress E₁ E₂ l u phi)
      (deriv (fun y ↦ pfStress E₁ E₂ l u phi y) x) x :=
    fun x ↦ (hσ_c1.differentiable one_ne_zero x).hasDerivAt
  have hres := first_variation_integral_ibp hE hF_c hF'_c hdiff
    (A := fun _ ↦ 0) (B := pfStress E₁ E₂ l u phi)
    (B' := deriv (fun y ↦ pfStress E₁ E₂ l u phi y))
    (v := zeta) (v' := deriv zeta)
    (fun x ↦ by simp only [zero_mul, zero_add, add_zero, pfStress_def]) continuous_const
    hB hσ_c1.continuous_deriv_one (fun x ↦ (hzeta_d x).hasDerivAt) hzeta'_c ha hb
  refine hres.congr_deriv ?_
  simp

/-! ### Standard Phase-Field Model (SPFM) -/

/-- Double-well phase-field potential `w(φ) = Θ φ² (1 - φ)² + φ ΔΨ`. -/
@[expose] def spfmWellEnergy (Theta dPsi φ : ℝ) : ℝ :=
  Theta * φ ^ 2 * (1 - φ) ^ 2 + φ * dPsi

/-- Definitional formula for `Papers.arxiv_2111_11648.spfmWellEnergy`. -/
theorem spfmWellEnergy_def (Theta dPsi φ : ℝ) :
    spfmWellEnergy Theta dPsi φ = Theta * φ ^ 2 * (1 - φ) ^ 2 + φ * dPsi := rfl

/-- At `φ = 0`, the SPFM double-well potential evaluates to `0`. -/
theorem spfmWellEnergy_zero (Theta dPsi : ℝ) : spfmWellEnergy Theta dPsi 0 = 0 := by
  rw [spfmWellEnergy_def]
  ring

/-- At `φ = 1`, the SPFM double-well potential evaluates to `dPsi`. -/
theorem spfmWellEnergy_one (Theta dPsi : ℝ) : spfmWellEnergy Theta dPsi 1 = dPsi := by
  rw [spfmWellEnergy_def]
  ring

/-- For `dPsi = 0` and `0 ≤ Theta`, `spfmWellEnergy Theta 0` is nonnegative everywhere and attains
`0` at `φ = 0` and `φ = 1`. -/
theorem spfmWellEnergy_symmetric_min {Theta : ℝ} (hTheta : 0 ≤ Theta) (φ : ℝ) :
    0 ≤ spfmWellEnergy Theta 0 φ ∧
      spfmWellEnergy Theta 0 0 = 0 ∧ spfmWellEnergy Theta 0 1 = 0 := by
  refine ⟨?_, spfmWellEnergy_zero Theta 0, spfmWellEnergy_one Theta 0⟩
  rw [spfmWellEnergy_def]
  have hsq : 0 ≤ Theta * φ ^ 2 * (1 - φ) ^ 2 :=
    mul_nonneg (mul_nonneg hTheta (sq_nonneg φ)) (sq_nonneg (1 - φ))
  linarith

/-- For `0 < Theta` and `dPsi = 0`, the global minima of `spfmWellEnergy Theta 0` are precisely
`φ = 0` and `φ = 1`. -/
theorem spfmWellEnergy_symmetric_eq_zero_iff {Theta : ℝ} (hTheta : 0 < Theta) (φ : ℝ) :
    spfmWellEnergy Theta 0 φ = 0 ↔ φ = 0 ∨ φ = 1 := by
  rw [spfmWellEnergy_def, mul_zero, add_zero, mul_assoc]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hT | hprod
    · exact absurd hT hTheta.ne'
    · rcases mul_eq_zero.mp hprod with h0 | h1
      · exact Or.inl (sq_eq_zero_iff.mp h0)
      · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp h1)).symm
  · rintro (rfl | rfl) <;> ring

/-- At `dPsi = 0` and `0 < Theta`, `spfmWellEnergy Theta 0` has a strictly positive energy barrier
`Theta / 16` at the midpoint `φ = 1 / 2`. -/
theorem spfmWellEnergy_symmetric_half_pos {Theta : ℝ} (hTheta : 0 < Theta) :
    spfmWellEnergy Theta 0 (1 / 2) = Theta / 16 ∧ 0 < spfmWellEnergy Theta 0 (1 / 2) := by
  have heq : spfmWellEnergy Theta 0 (1 / 2) = Theta / 16 := by
    rw [spfmWellEnergy_def]
    ring
  exact ⟨heq, heq ▸ div_pos hTheta (by norm_num)⟩

/-- Smoothness of `spfmWellEnergy Theta dPsi`. -/
@[fun_prop]
theorem contDiff_spfmWellEnergy (Theta dPsi : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (spfmWellEnergy Theta dPsi) := by
  rw [show spfmWellEnergy Theta dPsi = fun φ ↦ Theta * φ ^ 2 * (1 - φ) ^ 2 + φ * dPsi from
    funext (spfmWellEnergy_def Theta dPsi)]
  exact ((contDiff_const.mul (contDiff_id.pow 2)).mul
    ((contDiff_const.sub contDiff_id).pow 2)).add (contDiff_id.mul contDiff_const)

/-- Derivative of `spfmWellEnergy Theta dPsi` at `φ`:
`Theta * (2 * φ * (1 - φ) * (1 - 2 * φ)) + dPsi`. -/
theorem hasDerivAt_spfmWellEnergy (Theta dPsi φ : ℝ) :
    HasDerivAt (spfmWellEnergy Theta dPsi)
      (Theta * (2 * φ * (1 - φ) * (1 - 2 * φ)) + dPsi) φ := by
  rw [show spfmWellEnergy Theta dPsi = fun ψ ↦ Theta * ψ ^ 2 * (1 - ψ) ^ 2 + ψ * dPsi from
    funext (spfmWellEnergy_def Theta dPsi)]
  have h1 : HasDerivAt (fun ψ : ℝ ↦ Theta * ψ ^ 2) (Theta * (2 * φ)) φ :=
    (hasDerivAt_sq φ).const_mul Theta
  have h2 : HasDerivAt (fun ψ : ℝ ↦ (1 - ψ) ^ 2) (2 * (1 - φ) * (-1)) φ := by
    have hsub : HasDerivAt (fun ψ : ℝ ↦ 1 - ψ) (-1) φ := by
      simpa using (hasDerivAt_id' φ).const_sub (1 : ℝ)
    exact (hasDerivAt_sq (1 - φ)).comp φ hsub
  have h3 : HasDerivAt (fun ψ : ℝ ↦ ψ * dPsi) (1 * dPsi) φ :=
    (hasDerivAt_id' φ).mul_const dPsi
  convert (h1.mul h2).add h3 using 1
  ring

/-- `deriv (spfmWellEnergy Theta dPsi) φ = Theta * (2 * φ * (1 - φ) * (1 - 2 * φ)) + dPsi`. -/
theorem deriv_spfmWellEnergy (Theta dPsi φ : ℝ) :
    deriv (spfmWellEnergy Theta dPsi) φ =
      Theta * (2 * φ * (1 - φ) * (1 - 2 * φ)) + dPsi :=
  (hasDerivAt_spfmWellEnergy Theta dPsi φ).deriv

/-- When `dPsi = 0`, the derivative of `spfmWellEnergy Theta 0` vanishes at `0`, `1 / 2`,
and `1`. -/
theorem deriv_spfmWellEnergy_symmetric_critical (Theta : ℝ) :
    deriv (spfmWellEnergy Theta 0) 0 = 0 ∧
      deriv (spfmWellEnergy Theta 0) (1 / 2) = 0 ∧
      deriv (spfmWellEnergy Theta 0) 1 = 0 := by
  simp only [deriv_spfmWellEnergy]
  refine ⟨by ring, by ring, by ring⟩

/-- Local SPFM free-energy density `w(φ) + (1 / 2) * E(φ) * ε²`. -/
@[expose] def spfmLocalDensity (Theta dPsi E₁ E₂ l ε φ : ℝ) : ℝ :=
  spfmWellEnergy Theta dPsi φ + (1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ * ε ^ 2

/-- Definitional formula for `Papers.arxiv_2111_11648.spfmLocalDensity`. -/
theorem spfmLocalDensity_def (Theta dPsi E₁ E₂ l ε φ : ℝ) :
    spfmLocalDensity Theta dPsi E₁ E₂ l ε φ =
      spfmWellEnergy Theta dPsi φ + (1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ * ε ^ 2 := rfl

private lemma hasDerivAt_spfmLocalDensity_phi (Theta dPsi E₁ E₂ l ε φ : ℝ) :
    HasDerivAt (spfmLocalDensity Theta dPsi E₁ E₂ l ε)
      (Theta * (2 * φ * (1 - φ) * (1 - 2 * φ)) + dPsi +
        (1 / 2 : ℝ) * (E₂ - E₁) * deriv (regHeaviside l) (φ - 1 / 2) * ε ^ 2) φ := by
  rw [show spfmLocalDensity Theta dPsi E₁ E₂ l ε =
      fun ψ ↦ spfmWellEnergy Theta dPsi ψ + (1 / 2 : ℝ) * modulatedModulus E₁ E₂ l ψ * ε ^ 2 from
    funext (spfmLocalDensity_def Theta dPsi E₁ E₂ l ε)]
  have h1 := hasDerivAt_spfmWellEnergy Theta dPsi φ
  have h2 := ((hasDerivAt_modulatedModulus E₁ E₂ l φ).const_mul (1 / 2 : ℝ)).mul_const (ε ^ 2)
  convert h1.add h2 using 1
  ring

private lemma hasDerivAt_spfmLocalDensity_eps (Theta dPsi E₁ E₂ l ε φ : ℝ) :
    HasDerivAt (fun e ↦ spfmLocalDensity Theta dPsi E₁ E₂ l e φ)
      (modulatedModulus E₁ E₂ l φ * ε) ε := by
  rw [show (fun e ↦ spfmLocalDensity Theta dPsi E₁ E₂ l e φ) =
      fun e ↦ spfmWellEnergy Theta dPsi φ + (1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ * e ^ 2 from
    funext fun e ↦ spfmLocalDensity_def Theta dPsi E₁ E₂ l e φ]
  convert ((hasDerivAt_sq ε).const_mul ((1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ)).const_add
    (spfmWellEnergy Theta dPsi φ) using 1
  ring

private lemma continuous_spfmLocalDensity (Theta dPsi E₁ E₂ l : ℝ) :
    Continuous (Function.uncurry (spfmLocalDensity Theta dPsi E₁ E₂ l)) := by
  have heq : Function.uncurry (spfmLocalDensity Theta dPsi E₁ E₂ l) = fun q : ℝ × ℝ ↦
      spfmWellEnergy Theta dPsi q.2 + (1 / 2 : ℝ) * modulatedModulus E₁ E₂ l q.2 * q.1 ^ 2 := by
    ext ⟨ε, φ⟩
    exact spfmLocalDensity_def Theta dPsi E₁ E₂ l ε φ
  rw [heq]
  exact ((contDiff_spfmWellEnergy Theta dPsi (n := 0)).continuous.comp continuous_snd).add
    ((continuous_const.mul
      ((contDiff_modulatedModulus E₁ E₂ l (n := 0)).continuous.comp continuous_snd)).mul
      (continuous_fst.pow 2))

/-- Total SPFM energy functional `∫_a^b ((1 / 2) α (φ_x)² + W_SPFM(u_x, φ)) dx`. -/
@[expose] def spfmEnergy (alpha Theta dPsi E₁ E₂ l : ℝ) (u phi : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b,
    (1 / 2 : ℝ) * alpha * (deriv phi x) ^ 2 +
      spfmLocalDensity Theta dPsi E₁ E₂ l (deriv u x) (phi x)

/-- Definitional formula for `Papers.arxiv_2111_11648.spfmEnergy`. -/
theorem spfmEnergy_def (alpha Theta dPsi E₁ E₂ l : ℝ) (u phi : ℝ → ℝ) (a b : ℝ) :
    spfmEnergy alpha Theta dPsi E₁ E₂ l u phi a b =
      ∫ x in a..b,
        (1 / 2 : ℝ) * alpha * (deriv phi x) ^ 2 +
          spfmLocalDensity Theta dPsi E₁ E₂ l (deriv u x) (phi x) := rfl

/-- SPFM Lagrangian density formatted for `TauCeti.lagrangianAction` on `ℝ × ℝ`. -/
@[expose] def spfmLagrangian (alpha Theta dPsi E₁ E₂ l : ℝ) :
    ℝ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
  fun _ p ↦ (1 / 2 : ℝ) * alpha * p.2.2 ^ 2 +
    spfmLocalDensity Theta dPsi E₁ E₂ l p.2.1 p.1.2

/-- Definitional formula for `Papers.arxiv_2111_11648.spfmLagrangian`. -/
theorem spfmLagrangian_def (alpha Theta dPsi E₁ E₂ l : ℝ) (x : ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    spfmLagrangian alpha Theta dPsi E₁ E₂ l x p =
      (1 / 2 : ℝ) * alpha * p.2.2 ^ 2 +
        spfmLocalDensity Theta dPsi E₁ E₂ l p.2.1 p.1.2 := rfl

/-- Identification of the SPFM energy functional with `TauCeti.lagrangianAction`. -/
theorem spfmEnergy_eq_lagrangianAction (alpha Theta dPsi E₁ E₂ l : ℝ)
    {u phi : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x ∈ uIcc a b, DifferentiableAt ℝ u x)
    (hphi : ∀ x ∈ uIcc a b, DifferentiableAt ℝ phi x) :
    spfmEnergy alpha Theta dPsi E₁ E₂ l u phi a b =
      TauCeti.lagrangianAction (spfmLagrangian alpha Theta dPsi E₁ E₂ l)
        (fun x ↦ (u x, phi x)) a b := by
  rw [spfmEnergy_def, TauCeti.lagrangianAction_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [spfmLagrangian_def, deriv_prod_pair (hu x hx) (hphi x hx)]

/-- SPFM configurational driving force
`f = -(∂_φ (w(φ) + (1 / 2) E(φ) (∂_x u)²) - α ∂_{xx} φ)`. -/
@[expose] def spfmDrivingForce (alpha Theta dPsi E₁ E₂ l : ℝ) (u phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv (fun p ↦ spfmLocalDensity Theta dPsi E₁ E₂ l (deriv u x) p) (phi x) -
    alpha * deriv^[2] phi x)

/-- Definitional formula for `Papers.arxiv_2111_11648.spfmDrivingForce`. -/
theorem spfmDrivingForce_def (alpha Theta dPsi E₁ E₂ l : ℝ) (u phi : ℝ → ℝ) (x : ℝ) :
    spfmDrivingForce alpha Theta dPsi E₁ E₂ l u phi x =
      -(deriv (fun p ↦ spfmLocalDensity Theta dPsi E₁ E₂ l (deriv u x) p) (phi x) -
        alpha * deriv^[2] phi x) := rfl

/-- Closed-form expression for the SPFM driving force `spfmDrivingForce`. -/
theorem spfmDrivingForce_eq (alpha Theta dPsi E₁ E₂ l : ℝ) (u phi : ℝ → ℝ) (x : ℝ) :
    spfmDrivingForce alpha Theta dPsi E₁ E₂ l u phi x =
      alpha * deriv^[2] phi x -
        (Theta * (2 * phi x * (1 - phi x) * (1 - 2 * phi x)) + dPsi +
          (1 / 2 : ℝ) * (E₂ - E₁) * deriv (regHeaviside l) (phi x - 1 / 2) *
            (deriv u x) ^ 2) := by
  rw [spfmDrivingForce_def,
    (hasDerivAt_spfmLocalDensity_phi Theta dPsi E₁ E₂ l (deriv u x) (phi x)).deriv]
  ring

/-- First variation of `spfmEnergy` with respect to `phi` under fixed-endpoint `C¹`
perturbations `eta` (`eta a = eta b = 0`):
`d/ds spfmEnergy ... u (phi + s * eta) a b |_0 = - ∫_a^b spfmDrivingForce ... u phi * eta`. -/
theorem hasDerivAt_spfmEnergy_phi (alpha Theta dPsi E₁ E₂ l : ℝ)
    {u phi eta : ℝ → ℝ} {a b : ℝ}
    (hu : ContDiff ℝ 1 u) (hphi : ContDiff ℝ 2 phi) (heta : ContDiff ℝ 1 eta)
    (ha : eta a = 0) (hb : eta b = 0) :
    HasDerivAt (fun s ↦ spfmEnergy alpha Theta dPsi E₁ E₂ l u (fun x ↦ phi x + s * eta x) a b)
      (-(∫ x in a..b, spfmDrivingForce alpha Theta dPsi E₁ E₂ l u phi x * eta x)) 0 := by
  let Wp : ℝ → ℝ → ℝ := fun ε φ ↦
    Theta * (2 * φ * (1 - φ) * (1 - 2 * φ)) + dPsi +
      (1 / 2 : ℝ) * (E₂ - E₁) * deriv (regHeaviside l) (φ - 1 / 2) * ε ^ 2
  have hreg'_c : Continuous (deriv (regHeaviside l)) :=
    (contDiff_regHeaviside l (n := 1)).continuous_deriv_one
  have hWp_c : Continuous (Function.uncurry Wp) := by
    change Continuous fun q : ℝ × ℝ ↦
      Theta * (2 * q.2 * (1 - q.2) * (1 - 2 * q.2)) + dPsi +
        (1 / 2 : ℝ) * (E₂ - E₁) * deriv (regHeaviside l) (q.2 - 1 / 2) * q.1 ^ 2
    refine ((continuous_const.mul
      (((continuous_const (y := (2 : ℝ))).mul continuous_snd |>.mul
        (continuous_const (y := (1 : ℝ)) |>.sub continuous_snd)).mul
        (continuous_const (y := (1 : ℝ)) |>.sub
          ((continuous_const (y := (2 : ℝ))).mul continuous_snd)))).add
      (continuous_const (y := dPsi))).add ?_
    exact (continuous_const.mul
      (hreg'_c.comp (continuous_snd.sub (continuous_const (y := (1 / 2 : ℝ)))))).mul
      (continuous_fst.pow 2)
  have hres := energy_hasDerivAt_phi alpha
    (W := spfmLocalDensity Theta dPsi E₁ E₂ l) (W_phi := Wp)
    (continuous_spfmLocalDensity Theta dPsi E₁ E₂ l) hWp_c
    (hasDerivAt_spfmLocalDensity_phi Theta dPsi E₁ E₂ l) hu hphi heta ha hb
  simpa only [spfmEnergy_def, spfmDrivingForce_def] using hres

/-- First variation of `spfmEnergy` with respect to `u` under fixed-endpoint `C¹`
perturbations `zeta` (`zeta a = zeta b = 0`):
`d/ds spfmEnergy ... (u + s * zeta) phi a b |_0 = - ∫_a^b ∂_x (pfStress E₁ E₂ l u phi) * zeta`. -/
theorem hasDerivAt_spfmEnergy_u (alpha Theta dPsi E₁ E₂ l : ℝ)
    {u phi zeta : ℝ → ℝ} {a b : ℝ}
    (hu : ContDiff ℝ 2 u) (hphi : ContDiff ℝ 1 phi) (hzeta : ContDiff ℝ 1 zeta)
    (ha : zeta a = 0) (hb : zeta b = 0) :
    HasDerivAt (fun s ↦ spfmEnergy alpha Theta dPsi E₁ E₂ l (fun x ↦ u x + s * zeta x) phi a b)
      (-(∫ x in a..b, deriv (fun y ↦ pfStress E₁ E₂ l u phi y) x * zeta x)) 0 := by
  have hres := energy_hasDerivAt_u alpha E₁ E₂ l
    (W := spfmLocalDensity Theta dPsi E₁ E₂ l)
    (continuous_spfmLocalDensity Theta dPsi E₁ E₂ l)
    (hasDerivAt_spfmLocalDensity_eps Theta dPsi E₁ E₂ l) hu hphi hzeta ha hb
  simpa only [spfmEnergy_def] using hres

/-- Coupled evolution PDEs for the standard phase-field model (SPFM) at `(x, t)`:
momentum balance `ρ ∂_{tt} u = ∂_x σ` and steepest-descent phase evolution `μ ∂_t φ = f`. -/
@[expose] def IsSPFMSolution (rho mu alpha Theta dPsi E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  rho * deriv^[2] (fun τ ↦ u x τ) t =
      deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) y) x ∧
    mu * deriv (fun τ ↦ phi x τ) t =
      spfmDrivingForce alpha Theta dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x

/-- Definitional formula for `Papers.arxiv_2111_11648.IsSPFMSolution`. -/
theorem isSPFMSolution_def (rho mu alpha Theta dPsi E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsSPFMSolution rho mu alpha Theta dPsi E₁ E₂ l u phi x t =
      (rho * deriv^[2] (fun τ ↦ u x τ) t =
          deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) y) x ∧
        mu * deriv (fun τ ↦ phi x τ) t =
          spfmDrivingForce alpha Theta dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x) := rfl

/-! ### Dynamic Phase-Field Model (DPFM) -/

/-- Second-order Taylor expansion of the classical strain energy `W` about a base strain `ε₀`,
used to construct the phase branches `ψ₁` and `ψ₂` in the dynamic phase-field model. -/
@[expose] def dpfmTaylorBranch (E₁ E₂ ε₁m ε₂m ε₀ ε : ℝ) : ℝ :=
  strainEnergy E₁ E₂ ε₁m ε₂m ε₀ +
    deriv (strainEnergy E₁ E₂ ε₁m ε₂m) ε₀ * (ε - ε₀) +
    (1 / 2 : ℝ) * deriv (deriv (strainEnergy E₁ E₂ ε₁m ε₂m)) ε₀ * (ε - ε₀) ^ 2

/-- Definitional formula for `Papers.arxiv_2111_11648.dpfmTaylorBranch`. -/
theorem dpfmTaylorBranch_def (E₁ E₂ ε₁m ε₂m ε₀ ε : ℝ) :
    dpfmTaylorBranch E₁ E₂ ε₁m ε₂m ε₀ ε =
      strainEnergy E₁ E₂ ε₁m ε₂m ε₀ +
        deriv (strainEnergy E₁ E₂ ε₁m ε₂m) ε₀ * (ε - ε₀) +
        (1 / 2 : ℝ) * deriv (deriv (strainEnergy E₁ E₂ ε₁m ε₂m)) ε₀ * (ε - ε₀) ^ 2 := rfl

/-- When the expansion point `ε₀` lies in the phase-1 interior (`ε₀ < ε₁m < ε₂m`),
`dpfmTaylorBranch` reduces to `(1 / 2) E₁ ε²`, independently of `ε₀`. -/
theorem dpfmTaylorBranch_phase1 {E₁ E₂ ε₁m ε₂m ε₀ : ℝ}
    (h₀ : ε₀ < ε₁m) (hε : ε₁m < ε₂m) (ε : ℝ) :
    dpfmTaylorBranch E₁ E₂ ε₁m ε₂m ε₀ ε = (1 / 2 : ℝ) * E₁ * ε ^ 2 := by
  rw [dpfmTaylorBranch_def, strainEnergy_of_le h₀.le,
    deriv_strainEnergy hε ε₀, stressResponse_of_le h₀.le,
    deriv_deriv_strainEnergy_of_lt hε h₀]
  ring

/-- When the expansion point `ε₀` lies in the phase-2 interior (`ε₁m < ε₂m < ε₀`),
`dpfmTaylorBranch` reduces to `(1 / 2) E₂ ε² + deltaPsi E₁ E₂ ε₁m ε₂m`, independently of `ε₀`. -/
theorem dpfmTaylorBranch_phase2 {E₁ E₂ ε₁m ε₂m ε₀ : ℝ}
    (hε : ε₁m < ε₂m) (h₀ : ε₂m < ε₀) (ε : ℝ) :
    dpfmTaylorBranch E₁ E₂ ε₁m ε₂m ε₀ ε =
      (1 / 2 : ℝ) * E₂ * ε ^ 2 + deltaPsi E₁ E₂ ε₁m ε₂m := by
  rw [dpfmTaylorBranch_def, strainEnergy_of_gt hε h₀,
    deriv_strainEnergy hε ε₀, stressResponse_of_gt hε h₀,
    deriv_deriv_strainEnergy_of_gt hε h₀]
  ring

/-- Local DPFM free-energy density `(1 / 2) E(φ) ε² + H_l(φ - 1 / 2) ΔΨ`. -/
@[expose] def dpfmLocalDensity (dPsi E₁ E₂ l ε φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ * ε ^ 2 + regHeaviside l (φ - 1 / 2) * dPsi

/-- Definitional formula for `Papers.arxiv_2111_11648.dpfmLocalDensity`. -/
theorem dpfmLocalDensity_def (dPsi E₁ E₂ l ε φ : ℝ) :
    dpfmLocalDensity dPsi E₁ E₂ l ε φ =
      (1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ * ε ^ 2 +
        regHeaviside l (φ - 1 / 2) * dPsi := rfl

/-- Exact equivalence between the Taylor-branch interpolation `(1 - H_l) ψ₁ + H_l ψ₂` and
`dpfmLocalDensity` for any base strains `ε₀₁ < ε₁m < ε₂m < ε₀₂`. -/
theorem dpfmLocalDensity_eq_taylor {E₁ E₂ ε₁m ε₂m ε₀₁ ε₀₂ l ε φ : ℝ}
    (h₁ : ε₀₁ < ε₁m) (hε : ε₁m < ε₂m) (h₂ : ε₂m < ε₀₂) :
    (1 - regHeaviside l (φ - 1 / 2)) * dpfmTaylorBranch E₁ E₂ ε₁m ε₂m ε₀₁ ε +
        regHeaviside l (φ - 1 / 2) * dpfmTaylorBranch E₁ E₂ ε₁m ε₂m ε₀₂ ε =
      dpfmLocalDensity (deltaPsi E₁ E₂ ε₁m ε₂m) E₁ E₂ l ε φ := by
  rw [dpfmTaylorBranch_phase1 h₁ hε, dpfmTaylorBranch_phase2 hε h₂,
    dpfmLocalDensity_def, modulatedModulus_def]
  ring

private lemma dpfmLocalDensity_eq_add_mul_regHeaviside (dPsi E₁ E₂ l ε φ : ℝ) :
    dpfmLocalDensity dPsi E₁ E₂ l ε φ =
      (1 / 2 : ℝ) * E₁ * ε ^ 2 +
        ((1 / 2 : ℝ) * (E₂ - E₁) * ε ^ 2 + dPsi) * regHeaviside l (φ - 1 / 2) := by
  rw [dpfmLocalDensity_def, modulatedModulus_def]
  ring

/-- Derivative of `dpfmLocalDensity dPsi E₁ E₂ l ε` with respect to `φ`:
`((1 / 2) * (E₂ - E₁) * ε² + dPsi) * deriv (regHeaviside l) (φ - 1 / 2)`. -/
theorem hasDerivAt_dpfmLocalDensity_phi (dPsi E₁ E₂ l ε φ : ℝ) :
    HasDerivAt (dpfmLocalDensity dPsi E₁ E₂ l ε)
      (((1 / 2 : ℝ) * (E₂ - E₁) * ε ^ 2 + dPsi) * deriv (regHeaviside l) (φ - 1 / 2)) φ := by
  rw [show dpfmLocalDensity dPsi E₁ E₂ l ε =
      fun ψ ↦ (1 / 2 : ℝ) * E₁ * ε ^ 2 +
        ((1 / 2 : ℝ) * (E₂ - E₁) * ε ^ 2 + dPsi) * regHeaviside l (ψ - 1 / 2) from
    funext (dpfmLocalDensity_eq_add_mul_regHeaviside dPsi E₁ E₂ l ε)]
  have hH0 : HasDerivAt (regHeaviside l) (deriv (regHeaviside l) (φ - 1 / 2)) (φ - 1 / 2) :=
    (hasDerivAt_regHeaviside l (φ - 1 / 2)).differentiableAt.hasDerivAt
  have hH : HasDerivAt (fun ψ ↦ regHeaviside l (ψ - 1 / 2))
      (deriv (regHeaviside l) (φ - 1 / 2) * 1) φ := by
    simpa [Function.comp_def] using hH0.comp φ ((hasDerivAt_id' φ).sub_const (1 / 2))
  convert (hH.const_mul ((1 / 2 : ℝ) * (E₂ - E₁) * ε ^ 2 + dPsi)).const_add
    ((1 / 2 : ℝ) * E₁ * ε ^ 2) using 1
  ring

/-- Explicit formula for `deriv (dpfmLocalDensity dPsi E₁ E₂ l ε) φ`. -/
theorem deriv_dpfmLocalDensity_phi (dPsi E₁ E₂ l ε φ : ℝ) :
    deriv (dpfmLocalDensity dPsi E₁ E₂ l ε) φ =
      ((1 / 2 : ℝ) * (E₂ - E₁) * ε ^ 2 + dPsi) * deriv (regHeaviside l) (φ - 1 / 2) :=
  (hasDerivAt_dpfmLocalDensity_phi dPsi E₁ E₂ l ε φ).deriv

private lemma hasDerivAt_dpfmLocalDensity_eps (dPsi E₁ E₂ l ε φ : ℝ) :
    HasDerivAt (fun e ↦ dpfmLocalDensity dPsi E₁ E₂ l e φ)
      (modulatedModulus E₁ E₂ l φ * ε) ε := by
  rw [show (fun e ↦ dpfmLocalDensity dPsi E₁ E₂ l e φ) =
      fun e ↦ (1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ * e ^ 2 +
        regHeaviside l (φ - 1 / 2) * dPsi from
    funext fun e ↦ dpfmLocalDensity_def dPsi E₁ E₂ l e φ]
  convert ((hasDerivAt_sq ε).const_mul ((1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ)).add_const
    (regHeaviside l (φ - 1 / 2) * dPsi) using 1
  ring

private lemma continuous_dpfmLocalDensity (dPsi E₁ E₂ l : ℝ) :
    Continuous (Function.uncurry (dpfmLocalDensity dPsi E₁ E₂ l)) := by
  have heq : Function.uncurry (dpfmLocalDensity dPsi E₁ E₂ l) = fun q : ℝ × ℝ ↦
      (1 / 2 : ℝ) * modulatedModulus E₁ E₂ l q.2 * q.1 ^ 2 +
        regHeaviside l (q.2 - 1 / 2) * dPsi := by
    ext ⟨ε, φ⟩
    exact dpfmLocalDensity_def dPsi E₁ E₂ l ε φ
  rw [heq]
  exact ((continuous_const.mul
    ((contDiff_modulatedModulus E₁ E₂ l (n := 0)).continuous.comp continuous_snd)).mul
    (continuous_fst.pow 2)).add
    (((contDiff_regHeaviside l (n := 0)).continuous.comp
      (continuous_snd.sub continuous_const)).mul continuous_const)

/-- Total DPFM energy functional `∫_a^b ((1 / 2) α (φ_x)² + W_DPFM(u_x, φ)) dx`. -/
@[expose] def dpfmEnergy (alpha dPsi E₁ E₂ l : ℝ) (u phi : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b,
    (1 / 2 : ℝ) * alpha * (deriv phi x) ^ 2 +
      dpfmLocalDensity dPsi E₁ E₂ l (deriv u x) (phi x)

/-- Definitional formula for `Papers.arxiv_2111_11648.dpfmEnergy`. -/
theorem dpfmEnergy_def (alpha dPsi E₁ E₂ l : ℝ) (u phi : ℝ → ℝ) (a b : ℝ) :
    dpfmEnergy alpha dPsi E₁ E₂ l u phi a b =
      ∫ x in a..b,
        (1 / 2 : ℝ) * alpha * (deriv phi x) ^ 2 +
          dpfmLocalDensity dPsi E₁ E₂ l (deriv u x) (phi x) := rfl

/-- DPFM Lagrangian density formatted for `TauCeti.lagrangianAction` on `ℝ × ℝ`. -/
@[expose] def dpfmLagrangian (alpha dPsi E₁ E₂ l : ℝ) :
    ℝ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
  fun _ p ↦ (1 / 2 : ℝ) * alpha * p.2.2 ^ 2 +
    dpfmLocalDensity dPsi E₁ E₂ l p.2.1 p.1.2

/-- Definitional formula for `Papers.arxiv_2111_11648.dpfmLagrangian`. -/
theorem dpfmLagrangian_def (alpha dPsi E₁ E₂ l : ℝ) (x : ℝ)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    dpfmLagrangian alpha dPsi E₁ E₂ l x p =
      (1 / 2 : ℝ) * alpha * p.2.2 ^ 2 +
        dpfmLocalDensity dPsi E₁ E₂ l p.2.1 p.1.2 := rfl

/-- Identification of the DPFM energy functional with `TauCeti.lagrangianAction`. -/
theorem dpfmEnergy_eq_lagrangianAction (alpha dPsi E₁ E₂ l : ℝ)
    {u phi : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x ∈ uIcc a b, DifferentiableAt ℝ u x)
    (hphi : ∀ x ∈ uIcc a b, DifferentiableAt ℝ phi x) :
    dpfmEnergy alpha dPsi E₁ E₂ l u phi a b =
      TauCeti.lagrangianAction (dpfmLagrangian alpha dPsi E₁ E₂ l)
        (fun x ↦ (u x, phi x)) a b := by
  rw [dpfmEnergy_def, TauCeti.lagrangianAction_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [dpfmLagrangian_def, deriv_prod_pair (hu x hx) (hphi x hx)]

/-- DPFM configurational driving force
`f = -(∂_φ (H_l(φ - 1 / 2) ΔΨ + (1 / 2) E(φ) (∂_x u)²) - α ∂_{xx} φ)`. -/
@[expose] def dpfmDrivingForce (alpha dPsi E₁ E₂ l : ℝ) (u phi : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv (fun p ↦ dpfmLocalDensity dPsi E₁ E₂ l (deriv u x) p) (phi x) -
    alpha * deriv^[2] phi x)

/-- Definitional formula for `Papers.arxiv_2111_11648.dpfmDrivingForce`. -/
theorem dpfmDrivingForce_def (alpha dPsi E₁ E₂ l : ℝ) (u phi : ℝ → ℝ) (x : ℝ) :
    dpfmDrivingForce alpha dPsi E₁ E₂ l u phi x =
      -(deriv (fun p ↦ dpfmLocalDensity dPsi E₁ E₂ l (deriv u x) p) (phi x) -
        alpha * deriv^[2] phi x) := rfl

/-- Closed-form expression for the DPFM driving force `dpfmDrivingForce`. -/
theorem dpfmDrivingForce_eq (alpha dPsi E₁ E₂ l : ℝ) (u phi : ℝ → ℝ) (x : ℝ) :
    dpfmDrivingForce alpha dPsi E₁ E₂ l u phi x =
      alpha * deriv^[2] phi x -
        ((1 / 2 : ℝ) * (E₂ - E₁) * (deriv u x) ^ 2 + dPsi) *
          deriv (regHeaviside l) (phi x - 1 / 2) := by
  rw [dpfmDrivingForce_def, deriv_dpfmLocalDensity_phi]
  ring

/-- First variation of `dpfmEnergy` with respect to `phi` under fixed-endpoint `C¹`
perturbations `eta` (`eta a = eta b = 0`):
`d/ds dpfmEnergy ... u (phi + s * eta) a b |_0 = - ∫_a^b dpfmDrivingForce ... u phi * eta`. -/
theorem hasDerivAt_dpfmEnergy_phi (alpha dPsi E₁ E₂ l : ℝ)
    {u phi eta : ℝ → ℝ} {a b : ℝ}
    (hu : ContDiff ℝ 1 u) (hphi : ContDiff ℝ 2 phi) (heta : ContDiff ℝ 1 eta)
    (ha : eta a = 0) (hb : eta b = 0) :
    HasDerivAt (fun s ↦ dpfmEnergy alpha dPsi E₁ E₂ l u (fun x ↦ phi x + s * eta x) a b)
      (-(∫ x in a..b, dpfmDrivingForce alpha dPsi E₁ E₂ l u phi x * eta x)) 0 := by
  let Wp : ℝ → ℝ → ℝ := fun ε φ ↦
    ((1 / 2 : ℝ) * (E₂ - E₁) * ε ^ 2 + dPsi) * deriv (regHeaviside l) (φ - 1 / 2)
  have hreg'_c : Continuous (deriv (regHeaviside l)) :=
    (contDiff_regHeaviside l (n := 1)).continuous_deriv_one
  have hWp_c : Continuous (Function.uncurry Wp) := by
    change Continuous fun q : ℝ × ℝ ↦
      ((1 / 2 : ℝ) * (E₂ - E₁) * q.1 ^ 2 + dPsi) * deriv (regHeaviside l) (q.2 - 1 / 2)
    exact ((continuous_const.mul (continuous_fst.pow 2)).add (continuous_const (y := dPsi))).mul
      (hreg'_c.comp (continuous_snd.sub (continuous_const (y := (1 / 2 : ℝ)))))
  have hres := energy_hasDerivAt_phi alpha
    (W := dpfmLocalDensity dPsi E₁ E₂ l) (W_phi := Wp)
    (continuous_dpfmLocalDensity dPsi E₁ E₂ l) hWp_c
    (hasDerivAt_dpfmLocalDensity_phi dPsi E₁ E₂ l) hu hphi heta ha hb
  simpa only [dpfmEnergy_def, dpfmDrivingForce_def] using hres

/-- First variation of `dpfmEnergy` with respect to `u` under fixed-endpoint `C¹`
perturbations `zeta` (`zeta a = zeta b = 0`):
`d/ds dpfmEnergy ... (u + s * zeta) phi a b |_0 = - ∫_a^b ∂_x (pfStress E₁ E₂ l u phi) * zeta`. -/
theorem hasDerivAt_dpfmEnergy_u (alpha dPsi E₁ E₂ l : ℝ)
    {u phi zeta : ℝ → ℝ} {a b : ℝ}
    (hu : ContDiff ℝ 2 u) (hphi : ContDiff ℝ 1 phi) (hzeta : ContDiff ℝ 1 zeta)
    (ha : zeta a = 0) (hb : zeta b = 0) :
    HasDerivAt (fun s ↦ dpfmEnergy alpha dPsi E₁ E₂ l (fun x ↦ u x + s * zeta x) phi a b)
      (-(∫ x in a..b, deriv (fun y ↦ pfStress E₁ E₂ l u phi y) x * zeta x)) 0 := by
  have hres := energy_hasDerivAt_u alpha E₁ E₂ l
    (W := dpfmLocalDensity dPsi E₁ E₂ l)
    (continuous_dpfmLocalDensity dPsi E₁ E₂ l)
    (hasDerivAt_dpfmLocalDensity_eps dPsi E₁ E₂ l) hu hphi hzeta ha hb
  simpa only [dpfmEnergy_def] using hres

/-- Coupled evolution PDEs for the dynamic phase-field model (DPFM) at `(x, t)` with interface
velocity law `vHat f σ ε` and nucleation source `G ε φ`:
`ρ ∂_{tt} u = ∂_x σ` and `∂_t φ = |∂_x φ| vHat(f, σ, ∂_x u) + G(∂_x u, φ)`. -/
@[expose] def IsDPFMSolution (rho : ℝ) (vHat : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (alpha dPsi E₁ E₂ l : ℝ) (u phi : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  rho * deriv^[2] (fun τ ↦ u x τ) t =
      deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) y) x ∧
    deriv (fun τ ↦ phi x τ) t =
      |deriv (fun z ↦ phi z t) x| *
        vHat (dpfmDrivingForce alpha dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x)
          (pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x)
          (deriv (fun z ↦ u z t) x) +
        G (deriv (fun z ↦ u z t) x) (phi x t)

/-- Definitional formula for `Papers.arxiv_2111_11648.IsDPFMSolution`. -/
theorem isDPFMSolution_def (rho : ℝ) (vHat : ℝ → ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (alpha dPsi E₁ E₂ l : ℝ) (u phi : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsDPFMSolution rho vHat G alpha dPsi E₁ E₂ l u phi x t =
      (rho * deriv^[2] (fun τ ↦ u x τ) t =
          deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) y) x ∧
        deriv (fun τ ↦ phi x τ) t =
          |deriv (fun z ↦ phi z t) x| *
            vHat (dpfmDrivingForce alpha dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x)
              (pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x)
              (deriv (fun z ↦ u z t) x) +
            G (deriv (fun z ↦ u z t) x) (phi x t)) := rfl

/-- Specialization of `IsDPFMSolution` to linear kinetics `vHat(f, σ, ε) = κ f` and zero
nucleation `G ≡ 0`. -/
@[expose] def IsDPFMLinearSolution (rho kappa alpha dPsi E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  IsDPFMSolution rho (fun f _ _ ↦ kappa * f) (fun _ _ ↦ 0) alpha dPsi E₁ E₂ l u phi x t

/-- Definitional formula for `Papers.arxiv_2111_11648.IsDPFMLinearSolution`. -/
theorem isDPFMLinearSolution_def (rho kappa alpha dPsi E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsDPFMLinearSolution rho kappa alpha dPsi E₁ E₂ l u phi x t =
      IsDPFMSolution rho (fun f _ _ ↦ kappa * f) (fun _ _ ↦ 0)
        alpha dPsi E₁ E₂ l u phi x t := rfl

/-- Characterization of `IsDPFMLinearSolution` in expanded PDE form. -/
theorem isDPFMLinearSolution_iff (rho kappa alpha dPsi E₁ E₂ l : ℝ)
    (u phi : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsDPFMLinearSolution rho kappa alpha dPsi E₁ E₂ l u phi x t ↔
      rho * deriv^[2] (fun τ ↦ u x τ) t =
          deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) y) x ∧
        deriv (fun τ ↦ phi x τ) t =
          |deriv (fun z ↦ phi z t) x| *
            (kappa *
              dpfmDrivingForce alpha dPsi E₁ E₂ l (fun z ↦ u z t) (fun z ↦ phi z t) x) := by
  rw [isDPFMLinearSolution_def, isDPFMSolution_def, add_zero]

/-! ### DPFM no-barrier and non-nucleation theorems -/

/-- When `0 < l` and `(1 / 2) (E₂ - E₁) ε² + dPsi ≠ 0`, `dpfmLocalDensity` has no critical
points anywhere on `ℝ`. -/
theorem deriv_dpfmLocalDensity_phi_ne_zero {dPsi E₁ E₂ l ε : ℝ}
    (hl : 0 < l) (hc : (1 / 2 : ℝ) * (E₂ - E₁) * ε ^ 2 + dPsi ≠ 0) (φ : ℝ) :
    deriv (dpfmLocalDensity dPsi E₁ E₂ l ε) φ ≠ 0 := by
  rw [deriv_dpfmLocalDensity_phi]
  exact mul_ne_zero hc (deriv_regHeaviside_pos hl (φ - 1 / 2)).ne'

/-- When `0 < l` and `0 < (1 / 2) (E₂ - E₁) ε² + dPsi`, `dpfmLocalDensity` is strictly increasing
in `φ` on all of `ℝ`. -/
theorem strictMono_dpfmLocalDensity_of_pos {dPsi E₁ E₂ l ε : ℝ}
    (hl : 0 < l) (hc : 0 < (1 / 2 : ℝ) * (E₂ - E₁) * ε ^ 2 + dPsi) :
    StrictMono (dpfmLocalDensity dPsi E₁ E₂ l ε) := by
  intro φ₁ φ₂ hφ
  rw [dpfmLocalDensity_eq_add_mul_regHeaviside, dpfmLocalDensity_eq_add_mul_regHeaviside]
  have hH : regHeaviside l (φ₁ - 1 / 2) < regHeaviside l (φ₂ - 1 / 2) :=
    regHeaviside_strictMono hl (sub_lt_sub_right hφ (1 / 2))
  nlinarith

/-- When `0 < l` and `(1 / 2) (E₂ - E₁) ε² + dPsi < 0`, `dpfmLocalDensity` is strictly decreasing
in `φ` on all of `ℝ`. -/
theorem strictAnti_dpfmLocalDensity_of_neg {dPsi E₁ E₂ l ε : ℝ}
    (hl : 0 < l) (hc : (1 / 2 : ℝ) * (E₂ - E₁) * ε ^ 2 + dPsi < 0) :
    StrictAnti (dpfmLocalDensity dPsi E₁ E₂ l ε) := by
  intro φ₁ φ₂ hφ
  rw [dpfmLocalDensity_eq_add_mul_regHeaviside, dpfmLocalDensity_eq_add_mul_regHeaviside]
  have hH : regHeaviside l (φ₁ - 1 / 2) < regHeaviside l (φ₂ - 1 / 2) :=
    regHeaviside_strictMono hl (sub_lt_sub_right hφ (1 / 2))
  nlinarith

/-- No-barrier / non-nucleation property of DPFM: for `0 < l` and any off-coexistence strain
`(1 / 2) (E₂ - E₁) ε² + dPsi ≠ 0`, `dpfmLocalDensity` is globally strictly monotone (`StrictMono`
or `StrictAnti`) in `φ` on `ℝ`, admitting no interior barrier or local minimum. -/
theorem strictMono_or_strictAnti_dpfmLocalDensity {dPsi E₁ E₂ l ε : ℝ}
    (hl : 0 < l) (hc : (1 / 2 : ℝ) * (E₂ - E₁) * ε ^ 2 + dPsi ≠ 0) :
    StrictMono (dpfmLocalDensity dPsi E₁ E₂ l ε) ∨
      StrictAnti (dpfmLocalDensity dPsi E₁ E₂ l ε) := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · exact Or.inr (strictAnti_dpfmLocalDensity_of_neg hl hneg)
  · exact Or.inl (strictMono_dpfmLocalDensity_of_pos hl hpos)

/-- At the critical strain `(1 / 2) (E₂ - E₁) ε² + dPsi = 0`, `dpfmLocalDensity` is completely
flat in `φ` (`dpfmLocalDensity dPsi E₁ E₂ l ε φ = (1 / 2) E₁ ε²`). -/
theorem dpfmLocalDensity_const_of_eq_zero {dPsi E₁ E₂ l ε : ℝ}
    (hc : (1 / 2 : ℝ) * (E₂ - E₁) * ε ^ 2 + dPsi = 0) (φ : ℝ) :
    dpfmLocalDensity dPsi E₁ E₂ l ε φ = (1 / 2 : ℝ) * E₁ * ε ^ 2 := by
  rw [dpfmLocalDensity_eq_add_mul_regHeaviside, hc, zero_mul, add_zero]

/-! ### Benchmark parameter verification and non-vacuity witnesses -/

/-- Benchmark SPFM barrier at `(E₁, E₂, ε₁m, ε₂m, dPsi) = (5, 1, 1, 2, 4)` with `Θ = 1000` and
zero strain `ε = 0`: `w(0) = 0`, `w(1) = 4`, and the midpoint value `w(1 / 2) = 129 / 2` lies
strictly above both phase-well minima. -/
theorem spfm_benchmark_barrier_pos (l : ℝ) :
    spfmLocalDensity 1000 (deltaPsi 5 1 1 2) 5 1 l 0 0 = 0 ∧
      spfmLocalDensity 1000 (deltaPsi 5 1 1 2) 5 1 l 0 1 = 4 ∧
      spfmLocalDensity 1000 (deltaPsi 5 1 1 2) 5 1 l 0 (1 / 2) = 129 / 2 := by
  rw [deltaPsi_eq (by norm_num : (1 : ℝ) ≠ 2)]
  simp only [spfmLocalDensity_def, spfmWellEnergy_def]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Benchmark DPFM no-barrier theorem at `(E₁, E₂, ε₁m, ε₂m, dPsi) = (5, 1, 1, 2, 4)`: for any
`0 < l` and `ε ^ 2 ≠ 2`, `dpfmLocalDensity` has no critical point and is globally strictly
monotone in `φ`. -/
theorem dpfm_benchmark_no_barrier {l ε : ℝ} (hl : 0 < l) (hε : ε ^ 2 ≠ 2) :
    (∀ φ, deriv (dpfmLocalDensity (deltaPsi 5 1 1 2) 5 1 l ε) φ ≠ 0) ∧
      (StrictMono (dpfmLocalDensity (deltaPsi 5 1 1 2) 5 1 l ε) ∨
        StrictAnti (dpfmLocalDensity (deltaPsi 5 1 1 2) 5 1 l ε)) := by
  have hdelta : deltaPsi 5 1 1 2 = 4 := by
    rw [deltaPsi_eq (by norm_num)]
    norm_num
  have hc : (1 / 2 : ℝ) * (1 - 5) * ε ^ 2 + deltaPsi 5 1 1 2 ≠ 0 := by
    rw [hdelta]
    intro heq
    apply hε
    linarith
  exact ⟨deriv_dpfmLocalDensity_phi_ne_zero hl hc,
    strictMono_or_strictAnti_dpfmLocalDensity hl hc⟩

/-- Non-vacuity steady-state witness for `IsSPFMSolution` at `(E₁, E₂, ε₁m, ε₂m, dPsi) =
(5, 1, 1, 2, 4)` and `0 < l`: the homogeneous strained phase-1 field
`u(x, t) = √(2 / H_l'(-1 / 2)) * x`, `φ(x, t) = 0` solves the SPFM PDEs with zero driving force
everywhere. -/
theorem isSPFMSolution_benchmark (rho mu alpha Theta : ℝ) {l : ℝ} (hl : 0 < l) (x t : ℝ) :
    let eps : ℝ := Real.sqrt (2 / deriv (regHeaviside l) (-1 / 2))
    IsSPFMSolution rho mu alpha Theta (deltaPsi 5 1 1 2) 5 1 l
        (fun y _ ↦ eps * y) (fun _ _ ↦ 0) x t ∧
      spfmDrivingForce alpha Theta (deltaPsi 5 1 1 2) 5 1 l
        (fun y ↦ eps * y) (fun _ ↦ 0) x = 0 := by
  intro eps
  have hpos : 0 < deriv (regHeaviside l) (-1 / 2) := deriv_regHeaviside_pos hl (-1 / 2)
  have heps_sq : eps ^ 2 = 2 / deriv (regHeaviside l) (-1 / 2) :=
    Real.sq_sqrt (div_nonneg zero_le_two hpos.le)
  have hdelta : deltaPsi 5 1 1 2 = 4 := by
    rw [deltaPsi_eq (by norm_num)]
    norm_num
  have hf : spfmDrivingForce alpha Theta (deltaPsi 5 1 1 2) 5 1 l
      (fun y ↦ eps * y) (fun _ ↦ 0) x = 0 := by
    rw [spfmDrivingForce_eq, hdelta]
    have hdu : deriv (fun y : ℝ ↦ eps * y) x = eps := deriv_const_mul_id eps
    have hd2 : deriv^[2] (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
      simp [Function.iterate_succ]
    rw [hdu, hd2, zero_sub, heps_sq]
    have hcancel : deriv (regHeaviside l) (-1 / 2) * (2 / deriv (regHeaviside l) (-1 / 2)) = 2 :=
      mul_div_cancel₀ 2 hpos.ne'
    linarith
  refine ⟨?_, hf⟩
  rw [isSPFMSolution_def]
  have hσ : deriv (fun y ↦ pfStress 5 1 l (fun z ↦ eps * z) (fun _ ↦ 0) y) x = 0 := by
    have hconst : (fun y ↦ pfStress 5 1 l (fun z ↦ eps * z) (fun _ ↦ 0) y) =
        fun _ ↦ modulatedModulus 5 1 l 0 * eps := by
      ext y
      rw [pfStress_def, deriv_const_mul_id]
    rw [hconst, deriv_const]
  have hutt : deriv^[2] (fun _ : ℝ ↦ eps * x) t = 0 := by
    simp [Function.iterate_succ]
  have hphit : deriv (fun _ : ℝ ↦ (0 : ℝ)) t = 0 := deriv_const t 0
  rw [hutt, hσ, mul_zero, hphit, mul_zero, hf]
  exact ⟨rfl, rfl⟩

/-- Non-vacuity steady-state witness for `IsDPFMLinearSolution` at
`(E₁, E₂, ε₁m, ε₂m, dPsi) = (5, 1, 1, 2, 4)`: the homogeneous strained phase-1 state
`u(x, t) = √2 * x`, `φ(x, t) = 0` solves the DPFM PDEs with zero driving force everywhere. -/
theorem isDPFMLinearSolution_benchmark (rho kappa alpha l x t : ℝ) :
    IsDPFMLinearSolution rho kappa alpha (deltaPsi 5 1 1 2) 5 1 l
        (fun y _ ↦ Real.sqrt 2 * y) (fun _ _ ↦ 0) x t ∧
      dpfmDrivingForce alpha (deltaPsi 5 1 1 2) 5 1 l
        (fun y ↦ Real.sqrt 2 * y) (fun _ ↦ 0) x = 0 := by
  have hdelta : deltaPsi 5 1 1 2 = 4 := by
    rw [deltaPsi_eq (by norm_num)]
    norm_num
  have hf : dpfmDrivingForce alpha (deltaPsi 5 1 1 2) 5 1 l
      (fun y ↦ Real.sqrt 2 * y) (fun _ ↦ 0) x = 0 := by
    rw [dpfmDrivingForce_eq, hdelta]
    have hdu : deriv (fun y : ℝ ↦ Real.sqrt 2 * y) x = Real.sqrt 2 :=
      deriv_const_mul_id (Real.sqrt 2)
    have hd2 : deriv^[2] (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
      simp [Function.iterate_succ]
    rw [hdu, hd2, Real.sq_sqrt (by norm_num)]
    ring
  refine ⟨?_, hf⟩
  rw [isDPFMLinearSolution_iff]
  have hσ : deriv (fun y ↦ pfStress 5 1 l (fun z ↦ Real.sqrt 2 * z) (fun _ ↦ 0) y) x = 0 := by
    have hconst : (fun y ↦ pfStress 5 1 l (fun z ↦ Real.sqrt 2 * z) (fun _ ↦ 0) y) =
        fun _ ↦ modulatedModulus 5 1 l 0 * Real.sqrt 2 := by
      ext y
      rw [pfStress_def, deriv_const_mul_id]
    rw [hconst, deriv_const]
  have hutt : deriv^[2] (fun _ : ℝ ↦ Real.sqrt 2 * x) t = 0 := by
    simp [Function.iterate_succ]
  have hphit : deriv (fun _ : ℝ ↦ (0 : ℝ)) t = 0 := deriv_const t 0
  have hphix : deriv (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := deriv_const x 0
  rw [hutt, hσ, mul_zero, hphit, hphix, abs_zero, zero_mul]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_2111_11648
