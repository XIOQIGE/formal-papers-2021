module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, "Existence of steady
   states of the massless Einstein-Vlasov system surrounding a Schwarzschild black hole",
   arXiv:2102.08170 (v1), https://arxiv.org/abs/2102.08170, DOI:
   https://doi.org/10.1007/s00023-021-01104-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2102_08170.SchwarzschildGauge

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schwarzschild Exterior Gluing and Inductive Multi-Shell Extension

Formalizes the inductive shell-addition operator on `(2 M₀, ∞)` (`M₀ ≥ 0`) gluing a
`(k = 0, l = 1 / 2)` Vlasov shell `[R₀, R₁]` with `C²` metric `(μ, λ)` and `C¹` matter
`(ρ, p, p_T)` to a Schwarzschild exterior of mass `M_out = shellMassSol M_in L₀ R₁`, preserving the
full distributional, characteristic, and classical static massless Vlasov equation.

## Main declarations

- **Shell-addition operator**: `shellAsymptoticShift`, `addShellMu`, `addShellLam`, `addShellDist`.
- **Glued regularity & equations**: `contDiffOn_addShellMu`, `contDiffOn_addShellLam`,
  `contDiffOn_energyDensity_addShellDist`, `contDiffOn_radialPressure_addShellDist`,
  `contDiffOn_tangentialPressure_addShellDist`, `einsteinEq12_addShell`, `einsteinEq22_addShell`,
  `einsteinEq4_addShell`, `isStaticVlasovSolutionOn_addShellDist`, `isAsymptoticallyFlat_addShell`,
  `addShell_exterior_eq_schwarzschild`, `addShell_outerRadius_lt_photonSphere`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Sections 1–3,
Remarks 3.6 & 3.9).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2102_08170

/-! ### 1. Open-Cover Representation, Smoothness, Field Equations, and Exterior Gluing -/

section AddShellTheory

private theorem pos_of_gt_crit {M_in L₀ : ℝ} (hL₀ : criticalAngularMomentum M_in 1 < L₀) :
    0 < L₀ := by
  rw [criticalAngularMomentum_def] at hL₀
  nlinarith [sq_nonneg M_in]

private theorem two_mul_shellMass_lt_R₁ {M_in L₀ R₁ : ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀) (hR₁_gt : innerShellRadius M_in L₀ < R₁) :
    2 * shellMassSol M_in L₀ R₁ < R₁ :=
  (div_lt_one (lt_trans (innerShellRadius_pos hM_in hL₀) hR₁_gt)).mp
    (by linarith [shellMassSol_compactness_lt hM_in hL₀ R₁ hR₁_gt.le])

private theorem exp_gammaExponent_le_one_iff {μ : ℝ → ℝ} {L₀ r : ℝ} (hL₀ : 0 < L₀) (hr : 0 < r) :
    gammaExponent μ L₀ r ≤ 0 ↔ r * 1 * Real.exp (-μ r) ≤ Real.sqrt L₀ := by
  rw [← Real.exp_le_one_iff, exp_gammaExponent hL₀ hr, div_le_one (Real.sqrt_pos.mpr hL₀), mul_one]

private theorem one_lt_exp_gammaExponent_iff {μ : ℝ → ℝ} {L₀ r : ℝ} (hL₀ : 0 < L₀) (hr : 0 < r) :
    0 < gammaExponent μ L₀ r ↔ Real.sqrt L₀ < r * 1 * Real.exp (-μ r) := by
  rw [← Real.one_lt_exp_iff, exp_gammaExponent hL₀ hr, one_lt_div (Real.sqrt_pos.mpr hL₀), mul_one]

/-- Vanishing of the `(E₀ = 1, k = 0)` polytropic ansatz whenever `gammaExponent μ L₀ r ≤ 0` and
`l ≠ 0`. -/
theorem polytropicAnsatz_eq_zero_of_gammaExponent_nonpos {L₀ l : ℝ} (hl : l ≠ 0) (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hγ : gammaExponent μ L₀ r ≤ 0) (w L : ℝ) :
    polytropicAnsatz 1 L₀ 0 l (conservedEnergy μ r w L) L = 0 := by
  by_cases hL : L ≤ L₀
  · exact polytropicAnsatz_eq_zero_of_le hl hL
  · have hmul_le : r * Real.exp (-μ r) ≤ Real.sqrt L₀ := by
      simpa [mul_one] using (exp_gammaExponent_le_one_iff hL₀ hr).mp hγ
    have hdiv : Real.exp (-μ r) ≤ Real.sqrt L₀ / r :=
      (le_div_iff₀ hr).mpr (by
        rw [mul_comm]
        exact hmul_le)
    have h1_le : 1 ≤ Real.exp (μ r) * (Real.sqrt L₀ / r) := by
      have hmul := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (μ r)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have hε : Real.sqrt L₀ / r < particleEnergy r w L := by
      rw [particleEnergy_def]
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [div_pow, Real.sq_sqrt hL₀.le]
      linarith [sq_nonneg w, div_lt_div_of_pos_right (not_le.mp hL) (sq_pos_of_pos hr)]
    exact polytropicAnsatz_eq_zero_of_lt (by
      rw [conservedEnergy_def]
      linarith [mul_lt_mul_of_pos_left hε (Real.exp_pos (μ r))])

/-- Vanishing of `polytropicRhoZeroHalf 1 L₀ μ r` whenever `gammaExponent μ L₀ r ≤ 0`. -/
theorem polytropicRhoZeroHalf_eq_zero_of_gammaExponent_nonpos {L₀ : ℝ} (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hγ : gammaExponent μ L₀ r ≤ 0) :
    polytropicRhoZeroHalf 1 L₀ μ r = 0 :=
  polytropicRhoZeroHalf_eq_zero_of_le ((exp_gammaExponent_le_one_iff hL₀ hr).mp hγ)

/-- Vanishing of `polytropicPressZeroHalf 1 L₀ μ r` whenever `gammaExponent μ L₀ r ≤ 0`. -/
theorem polytropicPressZeroHalf_eq_zero_of_gammaExponent_nonpos {L₀ : ℝ} (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hγ : gammaExponent μ L₀ r ≤ 0) :
    polytropicPressZeroHalf 1 L₀ μ r = 0 :=
  polytropicPressZeroHalf_eq_zero_of_le ((exp_gammaExponent_le_one_iff hL₀ hr).mp hγ)

/-- Vanishing of `polytropicTangPressZeroHalf 1 L₀ μ r` whenever `gammaExponent μ L₀ r ≤ 0`. -/
theorem polytropicTangPressZeroHalf_eq_zero_of_gammaExponent_nonpos {L₀ : ℝ} (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hγ : gammaExponent μ L₀ r ≤ 0) :
    polytropicTangPressZeroHalf 1 L₀ μ r = 0 :=
  polytropicTangPressZeroHalf_eq_zero_of_le ((exp_gammaExponent_le_one_iff hL₀ hr).mp hγ)

private theorem zeroHalf_rho_press_eq_zero {L₀ : ℝ} (hL₀ : 0 < L₀) {μ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hγ : gammaExponent μ L₀ r ≤ 0) :
    polytropicRhoZeroHalf 1 L₀ μ r = 0 ∧ polytropicPressZeroHalf 1 L₀ μ r = 0 :=
  ⟨polytropicRhoZeroHalf_eq_zero_of_gammaExponent_nonpos hL₀ hr hγ,
    polytropicPressZeroHalf_eq_zero_of_gammaExponent_nonpos hL₀ hr hγ⟩

private theorem gammaExponent_pos_sub_one {L₀ : ℝ} (hL₀ : 0 < L₀) {μ : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hγ : 0 < gammaExponent μ L₀ r) :
    Real.sqrt L₀ < r * 1 * Real.exp (-μ r) ∧ 0 < r * 1 * Real.exp (-μ r) / Real.sqrt L₀ - 1 :=
  let h := (one_lt_exp_gammaExponent_iff hL₀ hr).mp hγ
  ⟨h, sub_pos.mpr ((one_lt_div (Real.sqrt_pos.mpr hL₀)).mpr h)⟩

/-- Strict positivity of `polytropicRhoZeroHalf 1 L₀ μ r` whenever `gammaExponent μ L₀ r > 0`. -/
theorem polytropicRhoZeroHalf_pos_of_gammaExponent_pos {L₀ : ℝ} (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hγ : 0 < gammaExponent μ L₀ r) :
    0 < polytropicRhoZeroHalf 1 L₀ μ r := by
  obtain ⟨hgt, hsub⟩ := gammaExponent_pos_sub_one hL₀ hr hγ
  rw [polytropicRhoZeroHalf_def, ite_eq_right (not_le.mpr hgt)]
  positivity

/-- Strict positivity of `polytropicPressZeroHalf 1 L₀ μ r` whenever
`gammaExponent μ L₀ r > 0`. -/
theorem polytropicPressZeroHalf_pos_of_gammaExponent_pos {L₀ : ℝ} (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hγ : 0 < gammaExponent μ L₀ r) :
    0 < polytropicPressZeroHalf 1 L₀ μ r := by
  obtain ⟨hgt, hsub⟩ := gammaExponent_pos_sub_one hL₀ hr hγ
  rw [polytropicPressZeroHalf_def, ite_eq_right (not_le.mpr hgt)]
  positivity

/-- Strict positivity of `polytropicTangPressZeroHalf 1 L₀ μ r` whenever
`gammaExponent μ L₀ r > 0`. -/
theorem polytropicTangPressZeroHalf_pos_of_gammaExponent_pos {L₀ : ℝ} (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hγ : 0 < gammaExponent μ L₀ r) :
    0 < polytropicTangPressZeroHalf 1 L₀ μ r := by
  obtain ⟨hgt, hsub⟩ := gammaExponent_pos_sub_one hL₀ hr hγ
  rw [polytropicTangPressZeroHalf_def, ite_eq_right (not_le.mpr hgt)]
  positivity

private noncomputable def shellGluedUnshiftedMu (M_in L₀ R₁ r : ℝ) : ℝ :=
  if r ≤ innerShellRadius M_in L₀ then schwarzschildMu M_in r
  else if r ≤ R₁ then shellMuSol M_in L₀ r
  else schwarzschildMu (shellMassSol M_in L₀ R₁) r + shellAsymptoticShift M_in L₀ R₁

private noncomputable def shellGluedMass (M_in L₀ R₁ r : ℝ) : ℝ :=
  if r ≤ innerShellRadius M_in L₀ then M_in
  else if r ≤ R₁ then shellMassSol M_in L₀ r else shellMassSol M_in L₀ R₁

private noncomputable def shellGluedLam (M_in L₀ R₁ r : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 - 2 * shellGluedMass M_in L₀ R₁ r / r)

private theorem outerRadius_lt_photonSphere_of_comp {M_in L₀ R₁ : ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀) (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁) :
    R₁ < 3 * shellMassSol M_in L₀ R₁ := by
  rw [lt_div_iff₀ (lt_trans (innerShellRadius_pos hM_in hL₀) hR₁_gt)] at hcomp_R₁
  linarith

/-- Outer shell radius `R₁` lies strictly inside the exterior photon sphere `3 M_out`. -/
theorem addShell_outerRadius_lt_photonSphere {M_in L₀ R₁ : ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀) (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁) :
    R₁ < photonSphereRadius (shellMassSol M_in L₀ R₁) := by
  rw [photonSphereRadius_def]
  exact outerRadius_lt_photonSphere_of_comp hM_in hL₀ hR₁_gt hcomp_R₁

private theorem shellGluedUnshiftedMu_eq_left {M_in L₀ R₁ r : ℝ}
    (hr : r ≤ innerShellRadius M_in L₀) :
    shellGluedUnshiftedMu M_in L₀ R₁ r = schwarzschildMu M_in r := by
  rw [shellGluedUnshiftedMu, ite_eq_left hr]

private theorem shellGluedUnshiftedMu_eq_shell {M_in L₀ R₁ r : ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀) (h1 : innerShellRadius M_in L₀ ≤ r)
    (h2 : r ≤ R₁) : shellGluedUnshiftedMu M_in L₀ R₁ r = shellMuSol M_in L₀ r := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [shellGluedUnshiftedMu_eq_left le_rfl, shellMuSol_init hM_in hL₀, schwarzschildMu_def]
  · rw [shellGluedUnshiftedMu, ite_eq_right (not_le.mpr hlt), ite_eq_left h2]

private theorem shellGluedUnshiftedMu_eq_right {M_in L₀ R₁ r : ℝ}
    (h1 : innerShellRadius M_in L₀ < R₁) (hr : R₁ ≤ r) :
    shellGluedUnshiftedMu M_in L₀ R₁ r =
      schwarzschildMu (shellMassSol M_in L₀ R₁) r + shellAsymptoticShift M_in L₀ R₁ := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · rw [shellGluedUnshiftedMu, ite_eq_right (not_le.mpr h1), ite_eq_left le_rfl,
      shellAsymptoticShift_def]
    ring
  · rw [shellGluedUnshiftedMu, ite_eq_right (not_le.mpr (lt_trans h1 hgt)),
      ite_eq_right (not_le.mpr hgt)]

private theorem shellGluedMass_eq_left {M_in L₀ R₁ r : ℝ} (hr : r ≤ innerShellRadius M_in L₀) :
    shellGluedMass M_in L₀ R₁ r = M_in := by rw [shellGluedMass, ite_eq_left hr]

private theorem shellGluedMass_eq_shell {M_in L₀ R₁ r : ℝ} (h1 : innerShellRadius M_in L₀ ≤ r)
    (h2 : r ≤ R₁) : shellGluedMass M_in L₀ R₁ r = shellMassSol M_in L₀ r := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · rw [shellGluedMass_eq_left le_rfl, shellMassSol_init]
  · rw [shellGluedMass, ite_eq_right (not_le.mpr hlt), ite_eq_left h2]

private theorem shellGluedMass_eq_right {M_in L₀ R₁ r : ℝ}
    (h1 : innerShellRadius M_in L₀ < R₁) (hr : R₁ ≤ r) :
    shellGluedMass M_in L₀ R₁ r = shellMassSol M_in L₀ R₁ := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · rw [shellGluedMass, ite_eq_right (not_le.mpr h1), ite_eq_left le_rfl]
  · rw [shellGluedMass, ite_eq_right (not_le.mpr (lt_trans h1 hgt)),
      ite_eq_right (not_le.mpr hgt)]

private theorem addShellMu_eq_unshifted_sub {M_in L₀ R₁ : ℝ} {μ_in : ℝ → ℝ} {R_prev r : ℝ}
    (hr : R_prev < r) (hμ_in : ∀ s > R_prev, μ_in s = schwarzschildMu M_in s) :
    addShellMu M_in L₀ R₁ μ_in r =
      shellGluedUnshiftedMu M_in L₀ R₁ r - shellAsymptoticShift M_in L₀ R₁ := by
  rw [addShellMu_def, shellGluedUnshiftedMu]
  split_ifs
  · rw [hμ_in r hr]
  · rfl
  · ring

private theorem addShellLam_eq_glued {M_in L₀ R₁ : ℝ} {lam_in : ℝ → ℝ} {R_prev r : ℝ}
    (hr : R_prev < r) (hlam_in : ∀ s > R_prev, lam_in s = schwarzschildLam M_in s) :
    addShellLam M_in L₀ R₁ lam_in r = shellGluedLam M_in L₀ R₁ r := by
  rw [addShellLam_def, shellGluedLam, shellGluedMass]
  split_ifs
  · rw [hlam_in r hr, schwarzschildLam_def]
  · rw [shellLamSol_def]
  · rw [schwarzschildLam_def]

private theorem gammaExponent_neg_left {M_in L₀ r : ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hr1 : 3 * M_in < r) (hr2 : r < innerShellRadius M_in L₀) :
    gammaExponent (schwarzschildMu M_in) L₀ r < 0 := by
  set R₀ := innerShellRadius M_in L₀
  have hr_pos : 0 < r := by linarith
  have hR₀_pos := innerShellRadius_pos hM_in hL₀
  have hw_pos : 0 < 1 - 2 * M_in / r := one_sub_two_mul_div_pos (by linarith) hM_in
  have hspec := innerShellRadius_spec hM_in hL₀
  rw [vacuumPhotonEq_iff_cubic hR₀_pos.ne', one_pow, one_mul] at hspec
  have hsub_pos : 0 < R₀ - 2 * M_in := sub_pos.mpr (two_mul_lt_innerShellRadius hM_in hL₀)
  have hL₀_eq : L₀ = R₀ ^ 3 / (R₀ - 2 * M_in) := by
    rw [eq_div_iff hsub_pos.ne']
    linarith
  have hR₀_gt3 : 3 * M_in < R₀ := by
    simpa only [photonSphereRadius_def] using innerShellRadius_gt_photonSphere hM_in hL₀
  have hquad_pos : 0 < r ^ 2 + R₀ * r + R₀ ^ 2 - L₀ := by
    rw [hL₀_eq, show r ^ 2 + R₀ * r + R₀ ^ 2 - R₀ ^ 3 / (R₀ - 2 * M_in) =
        (r - 3 * M_in) * (r + 3 * M_in + R₀) +
          M_in * (R₀ - 3 * M_in) * (R₀ + 6 * M_in) / (R₀ - 2 * M_in) by
      field_simp [hsub_pos.ne']
      ring]
    have h1 : 0 < r - 3 * M_in := sub_pos.mpr hr1
    have h2 : 0 < R₀ - 3 * M_in := sub_pos.mpr hR₀_gt3
    positivity
  have hvac : 1 < (1 - 2 * M_in / r) * (L₀ / r ^ 2) := by
    rw [← sub_pos, show (1 - 2 * M_in / r) * (L₀ / r ^ 2) - 1 =
        -((r - R₀) * (r ^ 2 + R₀ * r + R₀ ^ 2 - L₀)) / r ^ 3 by
      rw [show (r - R₀) * (r ^ 2 + R₀ * r + R₀ ^ 2 - L₀) = r ^ 3 - L₀ * r + 2 * M_in * L₀ by
        linear_combination -hspec]
      field_simp [hr_pos.ne']
      ring]
    exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr hr2) hquad_pos))
      (pow_pos hr_pos 3)
  have hlog := Real.log_pos hvac
  rw [Real.log_mul hw_pos.ne' (div_pos (pos_of_gt_crit hL₀) (sq_pos_of_pos hr_pos)).ne'] at hlog
  rw [gammaExponent_def, schwarzschildMu_def]
  linarith only [hlog]

private theorem gammaExponent_neg_right {M_in L₀ R₁ r : ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀) (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hr1 : R₁ < r) (hr2 : r < 3 * shellMassSol M_in L₀ R₁) :
    gammaExponent (fun s ↦ schwarzschildMu (shellMassSol M_in L₀ R₁) s +
      shellAsymptoticShift M_in L₀ R₁) L₀ r < 0 := by
  set M_out := shellMassSol M_in L₀ R₁
  have hL₀_pos := pos_of_gt_crit hL₀
  have hR₁_pos := lt_trans (innerShellRadius_pos hM_in hL₀) hR₁_gt
  have hr_pos := lt_trans hR₁_pos hr1
  have hM_out_pos : 0 < M_out := by
    rw [lt_div_iff₀ hR₁_pos] at hcomp_R₁
    linarith only [hcomp_R₁, hR₁_pos]
  have hR₁_gt2 := two_mul_shellMass_lt_R₁ hM_in hL₀ hR₁_gt
  have hw_R₁ := one_sub_two_mul_div_pos hR₁_gt2 hM_out_pos.le
  have hw_r := one_sub_two_mul_div_pos (lt_trans hR₁_gt2 hr1) hM_out_pos.le
  have hdiv_gt : (1 - 2 * M_out / R₁) / R₁ ^ 2 < (1 - 2 * M_out / r) / r ^ 2 := by
    rw [← sub_pos, show (1 - 2 * M_out / r) / r ^ 2 - (1 - 2 * M_out / R₁) / R₁ ^ 2 =
        ((r - R₁) * (2 * (3 * M_out - r) * (r ^ 2 + R₁ * r + R₁ ^ 2) +
          r * (r - R₁) * (2 * r + R₁))) / (3 * R₁ ^ 3 * r ^ 3) by
        field_simp [hR₁_pos.ne', hr_pos.ne']
        ring]
    have h1 : 0 < r - R₁ := sub_pos.mpr hr1
    have h2 : 0 < 3 * M_out - r := sub_pos.mpr hr2
    positivity
  have h0 := hγ_R₁
  rw [gammaExponent_def, Real.log_div hL₀_pos.ne' (sq_pos_of_pos hR₁_pos).ne'] at h0
  rw [show gammaExponent (fun s ↦ schwarzschildMu M_out s + shellAsymptoticShift M_in L₀ R₁)
        L₀ r = -(1 / 2) * Real.log (((1 - 2 * M_out / r) / r ^ 2) /
          ((1 - 2 * M_out / R₁) / R₁ ^ 2)) by
    rw [gammaExponent_def, shellAsymptoticShift_def, schwarzschildMu_def, schwarzschildMu_def,
      Real.log_div (div_pos hw_r (sq_pos_of_pos hr_pos)).ne'
        (div_pos hw_R₁ (sq_pos_of_pos hR₁_pos)).ne',
      Real.log_div hw_r.ne' (sq_pos_of_pos hr_pos).ne',
      Real.log_div hw_R₁.ne' (sq_pos_of_pos hR₁_pos).ne',
      Real.log_div hL₀_pos.ne' (sq_pos_of_pos hr_pos).ne']
    linarith only [h0]]
  have hlog := Real.log_pos ((one_lt_div (div_pos hw_R₁ (sq_pos_of_pos hR₁_pos))).mpr hdiv_gt)
  linarith only [hlog]

private theorem shellGlued_compactness_on_U {M_in L₀ R_prev R₁ r : ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀) (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hr : r ∈ Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁)) :
    0 < r ∧ 2 * shellGluedMass M_in L₀ R₁ r / r < 8 / 9 ∧
      0 < 1 - 2 * shellGluedMass M_in L₀ R₁ r / r := by
  have hr_pos : 0 < r := by linarith [le_max_right R_prev (3 * M_in), hr.1]
  have hcomp : 2 * shellGluedMass M_in L₀ R₁ r / r < 8 / 9 := by
    by_cases hleR₀ : r ≤ innerShellRadius M_in L₀
    · rw [shellGluedMass_eq_left hleR₀, div_lt_iff₀ hr_pos]
      linarith [le_max_right R_prev (3 * M_in), hr.1]
    · replace hR₀_lt : innerShellRadius M_in L₀ < r := not_le.mp hleR₀
      by_cases hleR₁ : r ≤ R₁
      · rw [shellGluedMass_eq_shell hR₀_lt.le hleR₁]
        exact shellMassSol_compactness_lt hM_in hL₀ r hR₀_lt.le
      · replace hR₁_lt : R₁ < r := not_le.mp hleR₁
        rw [shellGluedMass_eq_right hR₁_gt hR₁_lt.le]
        have hM_out_nn : 0 ≤ shellMassSol M_in L₀ R₁ :=
          le_trans hM_in (shellMassSol_ge_M₀ hM_in hL₀ hR₁_gt.le)
        exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
          (lt_trans (innerShellRadius_pos hM_in hL₀) hR₁_gt) hR₁_lt.le)
          (shellMassSol_compactness_lt hM_in hL₀ R₁ hR₁_gt.le)
  exact ⟨hr_pos, hcomp, by linarith⟩

private theorem shellGlued_gamma_nonpos_outside {M_in L₀ R_prev R₁ r : ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀) (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hr : r ∈ Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁)) :
    (r ≤ innerShellRadius M_in L₀ → gammaExponent (shellGluedUnshiftedMu M_in L₀ R₁) L₀ r ≤ 0) ∧
      (R₁ ≤ r → gammaExponent (shellGluedUnshiftedMu M_in L₀ R₁) L₀ r ≤ 0) := by
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · rw [show gammaExponent (shellGluedUnshiftedMu M_in L₀ R₁) L₀ r =
        gammaExponent (schwarzschildMu M_in) L₀ r by
      simp only [gammaExponent_def, shellGluedUnshiftedMu_eq_left hle]]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [gammaExponent_def, schwarzschildMu_def, ← shellMuSol_init hM_in hL₀,
        ← gammaExponent_def, gammaExponent_shellMuSol_init]
    · exact (gammaExponent_neg_left hM_in hL₀ (lt_of_le_of_lt (le_max_right _ _) hr.1) hlt).le
  · rw [show gammaExponent (shellGluedUnshiftedMu M_in L₀ R₁) L₀ r =
        gammaExponent (fun s ↦ schwarzschildMu (shellMassSol M_in L₀ R₁) s +
          shellAsymptoticShift M_in L₀ R₁) L₀ r by
      simp only [gammaExponent_def, shellGluedUnshiftedMu_eq_right hR₁_gt hge]]
    rcases eq_or_lt_of_le hge with rfl | hgt
    · rw [gammaExponent_def, shellAsymptoticShift_def]
      have h := hγ_R₁
      rw [gammaExponent_def] at h
      linarith only [h]
    · exact (gammaExponent_neg_right hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hgt hr.2).le

private theorem hasDerivAt_glue_of_Icc {f gL gR : ℝ → ℝ} {f' a b c : ℝ}
    (h1 : a < b) (h2 : b < c) (hL : HasDerivWithinAt gL f' (Icc a b) b)
    (hR : HasDerivWithinAt gR f' (Icc b c) b) (heqL : EqOn f gL (Icc a b))
    (heqR : EqOn f gR (Icc b c)) : HasDerivAt f f' b := by
  have hiL : HasDerivWithinAt f f' (Iic b) b :=
    (hL.congr (fun _ hs ↦ heqL hs) (heqL ⟨h1.le, le_rfl⟩)).mono_of_mem_nhdsWithin (by
      rw [show Icc a b = Iic b ∩ Ici a by
        ext s
        simp [and_comm]]
      exact inter_mem_nhdsWithin _ (Ici_mem_nhds h1))
  have hiR : HasDerivWithinAt f f' (Ici b) b :=
    (hR.congr (fun _ hs ↦ heqR hs) (heqR ⟨le_rfl, h2.le⟩)).mono_of_mem_nhdsWithin (by
      rw [show Icc b c = Ici b ∩ Iic c by
        ext s
        simp]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds h2))
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := b)]
  exact hiL.union hiR

private theorem hasDerivAt_shellGlued_vac {M_in L₀ R₁ M c r : ℝ} (hM : 0 ≤ M) (hL₀ : 0 < L₀)
    (hr : 2 * M < r) (hγ : gammaExponent (shellGluedUnshiftedMu M_in L₀ R₁) L₀ r ≤ 0)
    (hm : shellGluedMass M_in L₀ R₁ =ᶠ[𝓝 r] fun _ ↦ M)
    (hg : shellGluedUnshiftedMu M_in L₀ R₁ =ᶠ[𝓝 r] fun s ↦ schwarzschildMu M s + c) :
    HasDerivAt (shellGluedMass M_in L₀ R₁)
      (4 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁) r) r ∧
    HasDerivAt (shellGluedUnshiftedMu M_in L₀ R₁)
      ((shellGluedMass M_in L₀ R₁ r / r ^ 2 + 4 * Real.pi * r *
          polytropicPressZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁) r) /
        (1 - 2 * shellGluedMass M_in L₀ R₁ r / r)) r := by
  have hr_pos : 0 < r := by linarith
  obtain ⟨hρ0, hp0⟩ := zeroHalf_rho_press_eq_zero hL₀ hr_pos hγ
  rw [hρ0, hp0, mul_zero, mul_zero, add_zero, hm.eq_of_nhds]
  exact ⟨(hasDerivAt_const r M).congr_of_eventuallyEq hm,
    (((hasDerivAt_schwarzschildMu hM hr).add_const c).congr_deriv
      (by field_simp [hr_pos.ne', (sub_pos.mpr hr).ne'])).congr_of_eventuallyEq hg⟩

private theorem hasDerivAt_shellGlued_on_U {M_in L₀ R_prev R₁ r : ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀) (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hr : r ∈ Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁)) :
    HasDerivAt (shellGluedMass M_in L₀ R₁)
      (4 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁) r) r ∧
    HasDerivAt (shellGluedUnshiftedMu M_in L₀ R₁)
      ((shellGluedMass M_in L₀ R₁ r / r ^ 2 + 4 * Real.pi * r *
          polytropicPressZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁) r) /
        (1 - 2 * shellGluedMass M_in L₀ R₁ r / r)) r := by
  set R₀ := innerShellRadius M_in L₀
  set M_out := shellMassSol M_in L₀ R₁
  have hL₀_pos := pos_of_gt_crit hL₀
  obtain ⟨hr_pos, _, _⟩ := shellGlued_compactness_on_U hM_in hL₀ hR₁_gt hr
  have hM_out_nn : 0 ≤ M_out := le_trans hM_in (shellMassSol_ge_M₀ hM_in hL₀ hR₁_gt.le)
  have hR₁_gt2 := two_mul_shellMass_lt_R₁ hM_in hL₀ hR₁_gt
  have hγ_out := shellGlued_gamma_nonpos_outside hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hr
  have h2M_in : 2 * M_in < r := by linarith [le_max_right R_prev (3 * M_in), hr.1]
  have hschw_in : HasDerivAt (schwarzschildMu M_in) (M_in / r ^ 2 / (1 - 2 * M_in / r)) r :=
    (hasDerivAt_schwarzschildMu hM_in h2M_in).congr_deriv
      (by field_simp [hr_pos.ne', (sub_pos.mpr h2M_in).ne'])
  rcases lt_trichotomy r R₀ with hltR₀ | rfl | hgtR₀
  · exact hasDerivAt_shellGlued_vac (c := 0) hM_in hL₀_pos h2M_in (hγ_out.1 hltR₀.le)
      (by filter_upwards [Iio_mem_nhds hltR₀] with s hs using shellGluedMass_eq_left hs.le)
      (by
        filter_upwards [Iio_mem_nhds hltR₀] with s hs
        rw [shellGluedUnshiftedMu_eq_left hs.le, add_zero])
  · obtain ⟨hρ0, hp0⟩ := zeroHalf_rho_press_eq_zero hL₀_pos hr_pos
      (gammaExponent_shellMuSol_init M_in L₀).le
    obtain ⟨hρg, hpg⟩ := zeroHalf_rho_press_eq_zero hL₀_pos hr_pos (hγ_out.1 le_rfl)
    rw [hρg, hpg, mul_zero, mul_zero, add_zero, shellGluedMass_eq_left le_rfl]
    have hm_R := (hasDerivWithinAt_shellMassSol hM_in hL₀ le_rfl).mono
      (Icc_subset_Ici_self : Icc R₀ R₁ ⊆ Ici R₀)
    have hg_R := (hasDerivWithinAt_shellMuSol hM_in hL₀ le_rfl).mono
      (Icc_subset_Ici_self : Icc R₀ R₁ ⊆ Ici R₀)
    rw [hρ0, mul_zero] at hm_R
    rw [shellMassSol_init, hp0, mul_zero, add_zero] at hg_R
    exact ⟨hasDerivAt_glue_of_Icc (by linarith) hR₁_gt (hasDerivWithinAt_const R₀ _ M_in) hm_R
        (fun _ hs ↦ shellGluedMass_eq_left hs.2) (fun _ hs ↦ shellGluedMass_eq_shell hs.1 hs.2),
      hasDerivAt_glue_of_Icc (by linarith) hR₁_gt hschw_in.hasDerivWithinAt hg_R
        (fun _ hs ↦ shellGluedUnshiftedMu_eq_left hs.2)
        (fun _ hs ↦ shellGluedUnshiftedMu_eq_shell hM_in hL₀ hs.1 hs.2)⟩
  · rcases lt_trichotomy r R₁ with hltR₁ | rfl | hgtR₁
    · have hmem : Ioo R₀ R₁ ∈ 𝓝 r := Ioo_mem_nhds hgtR₀ hltR₁
      have hmu := shellGluedUnshiftedMu_eq_shell hM_in hL₀ hgtR₀.le hltR₁.le
      rw [shellGluedMass_eq_shell hgtR₀.le hltR₁.le, polytropicRhoZeroHalf_def, hmu,
        ← polytropicRhoZeroHalf_def, polytropicPressZeroHalf_def, hmu,
        ← polytropicPressZeroHalf_def]
      exact ⟨(hasDerivAt_shellMassSol hM_in hL₀ hgtR₀).congr_of_eventuallyEq (by
          filter_upwards [hmem] with s hs using shellGluedMass_eq_shell hs.1.le hs.2.le),
        (hasDerivAt_shellMuSol hM_in hL₀ hgtR₀).congr_of_eventuallyEq (by
          filter_upwards [hmem] with s hs using
            shellGluedUnshiftedMu_eq_shell hM_in hL₀ hs.1.le hs.2.le)⟩
    · obtain ⟨hρ1, hp1⟩ := zeroHalf_rho_press_eq_zero hL₀_pos hr_pos hγ_R₁.le
      obtain ⟨hρg, hpg⟩ := zeroHalf_rho_press_eq_zero hL₀_pos hr_pos (hγ_out.2 le_rfl)
      rw [hρg, hpg, mul_zero, mul_zero, add_zero, shellGluedMass_eq_right hR₁_gt le_rfl]
      have hm_L := (hasDerivAt_shellMassSol hM_in hL₀ hR₁_gt).hasDerivWithinAt.mono
        (Icc_subset_Iic_self : Icc R₀ r ⊆ Iic r)
      have hg_L := (hasDerivAt_shellMuSol hM_in hL₀ hR₁_gt).hasDerivWithinAt.mono
        (Icc_subset_Iic_self : Icc R₀ r ⊆ Iic r)
      rw [hρ1, mul_zero] at hm_L
      rw [hp1, mul_zero, add_zero] at hg_L
      have hschw_R : HasDerivAt (fun s ↦ schwarzschildMu M_out s + shellAsymptoticShift M_in L₀ r)
          (M_out / r ^ 2 / (1 - 2 * M_out / r)) r :=
        ((hasDerivAt_schwarzschildMu hM_out_nn hR₁_gt2).add_const _).congr_deriv
          (by field_simp [hr_pos.ne', (sub_pos.mpr hR₁_gt2).ne'])
      have hlt3 := outerRadius_lt_photonSphere_of_comp hM_in hL₀ hR₁_gt hcomp_R₁
      exact ⟨hasDerivAt_glue_of_Icc hR₁_gt hlt3 hm_L (hasDerivWithinAt_const r _ M_out)
          (fun _ hs ↦ shellGluedMass_eq_shell hs.1 hs.2)
          (fun _ hs ↦ shellGluedMass_eq_right hR₁_gt hs.1),
        hasDerivAt_glue_of_Icc hR₁_gt hlt3 hg_L hschw_R.hasDerivWithinAt
          (fun _ hs ↦ shellGluedUnshiftedMu_eq_shell hM_in hL₀ hs.1 hs.2)
          (fun _ hs ↦ shellGluedUnshiftedMu_eq_right hR₁_gt hs.1)⟩
    · exact hasDerivAt_shellGlued_vac hM_out_nn hL₀_pos (lt_trans hR₁_gt2 hgtR₁)
        (hγ_out.2 hgtR₁.le)
        (by filter_upwards [Ioi_mem_nhds hgtR₁] with s hs using
          shellGluedMass_eq_right hR₁_gt hs.le)
        (by filter_upwards [Ioi_mem_nhds hgtR₁] with s hs using
          shellGluedUnshiftedMu_eq_right hR₁_gt hs.le)

private theorem shellGlued_contDiffOn_U {M_in L₀ R_prev R₁ : ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀) (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁) :
    let U := Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁)
    ContDiffOn ℝ 2 (shellGluedUnshiftedMu M_in L₀ R₁) U ∧
      ContDiffOn ℝ 2 (shellGluedLam M_in L₀ R₁) U ∧
      ContDiffOn ℝ 1 (polytropicRhoZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁)) U ∧
      ContDiffOn ℝ 1 (polytropicPressZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁)) U ∧
      ContDiffOn ℝ 1 (polytropicTangPressZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁)) U := by
  intro U
  set g := shellGluedUnshiftedMu M_in L₀ R₁
  set m_ext := shellGluedMass M_in L₀ R₁
  have hL₀_pos := pos_of_gt_crit hL₀
  have hU_pos : U ⊆ Set.Ioi 0 := fun r hr ↦ (shellGlued_compactness_on_U hM_in hL₀ hR₁_gt hr).1
  have hd_pair := fun r hr ↦
    hasDerivAt_shellGlued_on_U (R_prev := R_prev) hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ (r := r) hr
  have hm_diff : DifferentiableOn ℝ m_ext U :=
    fun r hr ↦ (hd_pair r hr).1.differentiableAt.differentiableWithinAt
  have hg_diff : DifferentiableOn ℝ g U :=
    fun r hr ↦ (hd_pair r hr).2.differentiableAt.differentiableWithinAt
  have hρ_diff : DifferentiableOn ℝ (polytropicRhoZeroHalf 1 L₀ g) U := fun r hr ↦
    (differentiableAt_polytropicRhoZeroHalf zero_lt_one hL₀_pos (hU_pos hr)
      (hd_pair r hr).2.differentiableAt).differentiableWithinAt
  have hp_diff : DifferentiableOn ℝ (polytropicPressZeroHalf 1 L₀ g) U := fun r hr ↦
    (differentiableAt_polytropicPressZeroHalf zero_lt_one hL₀_pos (hU_pos hr)
      (hd_pair r hr).2.differentiableAt).differentiableWithinAt
  have hpT_diff : DifferentiableOn ℝ (polytropicTangPressZeroHalf 1 L₀ g) U := fun r hr ↦
    (differentiableAt_polytropicTangPressZeroHalf zero_lt_one hL₀_pos (hU_pos hr)
      (hd_pair r hr).2.differentiableAt).differentiableWithinAt
  have hr_ne : ∀ r ∈ U, r ≠ 0 := fun r hr ↦ (hU_pos hr).ne'
  have hr2_ne : ∀ r ∈ U, r ^ 2 ≠ 0 := fun r hr ↦ pow_ne_zero 2 (hr_ne r hr)
  have hw_ne : ∀ r ∈ U, 1 - 2 * m_ext r / r ≠ 0 :=
    fun r hr ↦ (shellGlued_compactness_on_U hM_in hL₀ hR₁_gt hr).2.2.ne'
  have mkC1 : ∀ {h : ℝ → ℝ}, DifferentiableOn ℝ h U → ContinuousOn (deriv h) U →
      ContDiffOn ℝ 1 h U := fun hd hc ↦
    (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
      ⟨hd, fun h ↦ by simp at h, contDiffOn_zero.mpr hc⟩
  have mkC2 : ∀ {h : ℝ → ℝ}, DifferentiableOn ℝ h U → ContDiffOn ℝ 1 (deriv h) U →
      ContDiffOn ℝ 2 h U := fun hd hc ↦
    (contDiffOn_succ_iff_deriv_of_isOpen (n := (1 : WithTop ℕ∞)) isOpen_Ioo).mpr
      ⟨hd, fun h ↦ by simp at h, hc⟩
  have hm_c1 := mkC1 hm_diff (((continuousOn_const.mul (continuousOn_pow 2)).mul
    hρ_diff.continuousOn).congr fun r hr ↦ (hd_pair r hr).1.deriv)
  have hg'_cont : ContinuousOn (deriv g) U :=
    (((hm_diff.continuousOn.div (continuousOn_pow 2) hr2_ne).add
        ((continuousOn_const.mul continuousOn_id).mul hp_diff.continuousOn)).div
      (continuousOn_const.sub ((continuousOn_const.mul hm_diff.continuousOn).div
        continuousOn_id hr_ne)) hw_ne).congr fun r hr ↦ (hd_pair r hr).2.deriv
  obtain ⟨hρ'_cont, hp'_cont, hpT'_cont⟩ := continuousOn_deriv_polytropicZeroHalf zero_lt_one
    hL₀_pos hU_pos (fun r hr ↦ (hd_pair r hr).2.differentiableAt) hg'_cont
  have hρ_c1 := mkC1 hρ_diff hρ'_cont
  have hp_c1 := mkC1 hp_diff hp'_cont
  have hm_c2 := mkC2 hm_diff (((contDiffOn_const.mul (contDiffOn_id.pow 2)).mul hρ_c1).congr
    fun r hr ↦ (hd_pair r hr).1.deriv)
  exact ⟨mkC2 hg_diff ((((hm_c1.div (contDiffOn_id.pow 2) hr2_ne).add
        ((contDiffOn_const.mul contDiffOn_id).mul hp_c1)).div
      (contDiffOn_const.sub ((contDiffOn_const.mul hm_c1).div contDiffOn_id hr_ne)) hw_ne).congr
      fun r hr ↦ (hd_pair r hr).2.deriv),
    (contDiffOn_const.mul ((contDiffOn_const.sub
      ((contDiffOn_const.mul hm_c2).div contDiffOn_id hr_ne)).log hw_ne)).congr fun _ _ ↦ rfl,
    hρ_c1, hp_c1, mkC1 hpT_diff hpT'_cont⟩

private theorem open_cover_Ioi {M₀ M_in L₀ R_prev R₁ : ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁) :
    Set.Ioi (2 * M₀) ⊆ Set.Ioo (2 * M₀) (innerShellRadius M_in L₀) ∪
      Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁) ∪ Set.Ioi R₁ := by
  intro r hr
  have hlt3 := outerRadius_lt_photonSphere_of_comp hM_in hL₀ hR₁_gt hcomp_R₁
  rcases lt_or_ge r (innerShellRadius M_in L₀) with hr0 | hr0
  · exact Or.inl (Or.inl ⟨hr.out, hr0⟩)
  · rcases lt_or_ge r (3 * shellMassSol M_in L₀ R₁) with hr3 | hr3
    · exact Or.inl (Or.inr ⟨lt_of_lt_of_le hgap hr0, hr3⟩)
    · exact Or.inr (lt_of_lt_of_le hlt3 hr3)

private theorem contDiffOn_addShell_cover {n : WithTop ℕ∞} {M₀ M_in L₀ R_prev R₁ : ℝ}
    {f g₁ g₂ g₃ : ℝ → ℝ} (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (h₁ : ContDiffOn ℝ n g₁ (Set.Ioo (2 * M₀) (innerShellRadius M_in L₀)))
    (heq₁ : ∀ r ∈ Set.Ioo (2 * M₀) (innerShellRadius M_in L₀), f r = g₁ r)
    (h₂ : ContDiffOn ℝ n g₂ (Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁)))
    (heq₂ : ∀ r ∈ Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁), f r = g₂ r)
    (h₃ : ContDiffOn ℝ n g₃ (Set.Ioi R₁)) (heq₃ : ∀ r ∈ Set.Ioi R₁, f r = g₃ r) :
    ContDiffOn ℝ n f (Set.Ioi (2 * M₀)) :=
  (((h₁.congr heq₁).union_of_isOpen (h₂.congr heq₂) isOpen_Ioo isOpen_Ioo).union_of_isOpen
    (h₃.congr heq₃) (isOpen_Ioo.union isOpen_Ioo) isOpen_Ioi).mono
    (open_cover_Ioi hM_in hL₀ hgap hR₁_gt hcomp_R₁)

private theorem addShellDist_eq_polytropic_on_U {M_in L₀ R₁ R_prev : ℝ}
    {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀) (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁))
    (w L : ℝ) : addShellDist M_in L₀ R₁ μ_in f_in r w L = polytropicAnsatz 1 L₀ 0 (1 / 2 : ℝ)
      (conservedEnergy (shellGluedUnshiftedMu M_in L₀ R₁) r w L) L := by
  have hr_prev : R_prev < r := lt_of_le_of_lt (le_max_left _ _) hr.1
  have hr_pos := (shellGlued_compactness_on_U hM_in hL₀ hR₁_gt hr).1
  have hγ_out := shellGlued_gamma_nonpos_outside hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hr
  rw [addShellDist_def, hf_in_ext r hr_prev w L, zero_add]
  split_ifs with hmem
  · rw [show conservedEnergy (addShellMu M_in L₀ R₁ μ_in) r w L = conservedEnergy (fun s ↦
        shellGluedUnshiftedMu M_in L₀ R₁ s - shellAsymptoticShift M_in L₀ R₁) r w L by
      simp only [conservedEnergy_def, addShellMu_eq_unshifted_sub hr_prev hμ_in_ext]]
    simpa only [mul_one] using polytropicAnsatz_rescale_const 1 L₀ (1 / 2 : ℝ)
      (shellAsymptoticShift M_in L₀ R₁) (shellGluedUnshiftedMu M_in L₀ R₁) r w L
  · symm
    rcases (by
        by_contra! h
        exact hmem ⟨h.1, h.2⟩ : r < innerShellRadius M_in L₀ ∨ R₁ < r) with
      hlt | hgt
    · exact polytropicAnsatz_eq_zero_of_gammaExponent_nonpos (by norm_num) (pos_of_gt_crit hL₀)
        hr_pos (hγ_out.1 hlt.le) w L
    · exact polytropicAnsatz_eq_zero_of_gammaExponent_nonpos (by norm_num) (pos_of_gt_crit hL₀)
        hr_pos (hγ_out.2 hgt.le) w L

/-- Exact phase-space evaluation of `addShellDist` on the shell support `Set.Icc R₀ R₁` when
`f_in` vanishes there and `μ_in` matches Schwarzschild `M_in` at `R₀`. -/
theorem addShellDist_eq_shell {M_in L₀ R₁ R_prev : ℝ} {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : R_prev < innerShellRadius M_in L₀)
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0)
    {r : ℝ} (h1 : innerShellRadius M_in L₀ ≤ r) (h2 : r ≤ R₁) (w L : ℝ) :
    addShellDist M_in L₀ R₁ μ_in f_in r w L =
      polytropicAnsatz 1 L₀ 0 (1 / 2 : ℝ) (conservedEnergy (shellMuSol M_in L₀) r w L) L := by
  have hr_prev := lt_of_lt_of_le hgap h1
  have hmu : addShellMu M_in L₀ R₁ μ_in r =
      shellMuSol M_in L₀ r - shellAsymptoticShift M_in L₀ R₁ := by
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · rw [addShellMu_eq_left le_rfl, hμ_in_ext _ hr_prev, schwarzschildMu_def,
        ← shellMuSol_init hM_in hL₀]
    · exact addShellMu_eq_shell hgt h2
  rw [addShellDist_def, hf_in_ext r hr_prev w L, zero_add, ite_eq_left ⟨h1, h2⟩,
    show conservedEnergy (addShellMu M_in L₀ R₁ μ_in) r w L =
        conservedEnergy (fun s ↦ shellMuSol M_in L₀ s - shellAsymptoticShift M_in L₀ R₁) r w L by
      simp only [conservedEnergy_def, hmu]]
  simpa only [mul_one] using polytropicAnsatz_rescale_const 1 L₀ (1 / 2 : ℝ)
    (shellAsymptoticShift M_in L₀ R₁) (shellMuSol M_in L₀) r w L

/-- Exact exterior vanishing of `addShellDist` for `r ≥ R₁` when `f_in` vanishes for `r > R_prev`
and `gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0`. -/
theorem addShellDist_eq_zero_exterior {M_in L₀ R_prev R₁ : ℝ}
    {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : R_prev < innerShellRadius M_in L₀) (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0) {r : ℝ} (hr : R₁ ≤ r) (w L : ℝ) :
    addShellDist M_in L₀ R₁ μ_in f_in r w L = 0 := by
  have hr_pos : 0 < r := lt_of_lt_of_le (lt_trans (innerShellRadius_pos hM_in hL₀) hR₁_gt) hr
  rw [addShellDist_def, hf_in_ext r (by linarith) w L, zero_add]
  split_ifs with hmem
  · obtain rfl : r = R₁ := le_antisymm hmem.2 hr
    have hresc := polytropicAnsatz_rescale_const 1 L₀ (1 / 2 : ℝ)
      (shellAsymptoticShift M_in L₀ r) (shellMuSol M_in L₀) r w L
    rw [mul_one] at hresc
    rw [show conservedEnergy (addShellMu M_in L₀ r μ_in) r w L =
        conservedEnergy (fun s ↦ shellMuSol M_in L₀ s - shellAsymptoticShift M_in L₀ r) r w L by
      simp only [conservedEnergy_def, addShellMu_eq_shell hR₁_gt le_rfl], hresc]
    exact polytropicAnsatz_eq_zero_of_gammaExponent_nonpos (by norm_num)
      (pos_of_gt_crit hL₀) hr_pos hγ_R₁.le w L
  · rfl

private theorem matter_eq_zero_of_zero {f : ℝ → ℝ → ℝ → ℝ} {r : ℝ} (hf : ∀ w L, f r w L = 0) :
    energyDensity f r = 0 ∧ radialPressure f r = 0 ∧ tangentialPressure f r = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [energyDensity_def, hf]
  · simp [radialPressure_def, hf]
  · simp [tangentialPressure_def, hf]

private theorem matter_eq_polytropic_at {f : ℝ → ℝ → ℝ → ℝ} {L₀ : ℝ} (hL₀ : 0 < L₀)
    {μ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ w L, f r w L = polytropicAnsatz 1 L₀ 0 (1 / 2 : ℝ) (conservedEnergy μ r w L) L) :
    energyDensity f r = polytropicRhoZeroHalf 1 L₀ μ r ∧
      radialPressure f r = polytropicPressZeroHalf 1 L₀ μ r ∧
      tangentialPressure f r = polytropicTangPressZeroHalf 1 L₀ μ r := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← energyDensity_polytropic_zero_half hL₀ μ hr]
    simp only [energyDensity_def, hf]
  · rw [← radialPressure_polytropic_zero_half hL₀ μ hr]
    simp only [radialPressure_def, hf]
  · rw [← tangentialPressure_polytropic_zero_half hL₀ μ hr]
    simp only [tangentialPressure_def, hf]

/-- Closed-form matter formulas for `addShellDist` on the shell interval `Set.Icc R₀ R₁`. -/
theorem addShell_matter_eq_shell {M_in L₀ R_prev R₁ : ℝ}
    {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀) (hgap : R_prev < innerShellRadius M_in L₀)
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0)
    {r : ℝ} (h1 : innerShellRadius M_in L₀ ≤ r) (h2 : r ≤ R₁) :
    energyDensity (addShellDist M_in L₀ R₁ μ_in f_in) r =
        polytropicRhoZeroHalf 1 L₀ (shellMuSol M_in L₀) r ∧
      radialPressure (addShellDist M_in L₀ R₁ μ_in f_in) r =
        polytropicPressZeroHalf 1 L₀ (shellMuSol M_in L₀) r ∧
      tangentialPressure (addShellDist M_in L₀ R₁ μ_in f_in) r =
        polytropicTangPressZeroHalf 1 L₀ (shellMuSol M_in L₀) r :=
  matter_eq_polytropic_at (pos_of_gt_crit hL₀) (lt_of_lt_of_le (innerShellRadius_pos hM_in hL₀) h1)
    fun w L ↦ addShellDist_eq_shell hM_in hL₀ hgap hμ_in_ext hf_in_ext h1 h2 w L

private theorem addShell_matter_eq_on_U {M_in L₀ R₁ R_prev : ℝ}
    {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀) (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁)) :
    energyDensity (addShellDist M_in L₀ R₁ μ_in f_in) r =
        polytropicRhoZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁) r ∧
      radialPressure (addShellDist M_in L₀ R₁ μ_in f_in) r =
        polytropicPressZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁) r ∧
      tangentialPressure (addShellDist M_in L₀ R₁ μ_in f_in) r =
        polytropicTangPressZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁) r :=
  matter_eq_polytropic_at (pos_of_gt_crit hL₀) (shellGlued_compactness_on_U hM_in hL₀ hR₁_gt hr).1
    fun w L ↦ addShellDist_eq_polytropic_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext
      hr w L

private theorem addShell_matter_eq_left {M_in L₀ R₁ : ℝ} {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    {r : ℝ} (hr : r < innerShellRadius M_in L₀) :
    energyDensity (addShellDist M_in L₀ R₁ μ_in f_in) r = energyDensity f_in r ∧
      radialPressure (addShellDist M_in L₀ R₁ μ_in f_in) r = radialPressure f_in r ∧
      tangentialPressure (addShellDist M_in L₀ R₁ μ_in f_in) r = tangentialPressure f_in r := by
  have hc := fun w L ↦ addShellDist_eq_left (M_in := M_in) (L₀ := L₀) (R₁ := R₁)
    (μ_in := μ_in) (f_in := f_in) hr w L
  refine ⟨?_, ?_, ?_⟩
  · simp only [energyDensity_def, hc]
  · simp only [radialPressure_def, hc]
  · simp only [tangentialPressure_def, hc]

/-- Global `C²` smoothness of `addShellMu M_in L₀ R₁ μ_in` on `(2 M₀, ∞)`. -/
theorem contDiffOn_addShellMu {M₀ M_in L₀ R_prev R₁ : ℝ} {μ_in : ℝ → ℝ}
    (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hμ_in_c2 : ContDiffOn ℝ 2 μ_in (Set.Ioi (2 * M₀)))
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r) :
    ContDiffOn ℝ 2 (addShellMu M_in L₀ R₁ μ_in) (Set.Ioi (2 * M₀)) := by
  have hM_out_nn := le_trans hM_in (shellMassSol_ge_M₀ hM_in hL₀ hR₁_gt.le)
  have hR₁_gt2 := two_mul_shellMass_lt_R₁ hM_in hL₀ hR₁_gt
  obtain ⟨hg_c2, _⟩ := shellGlued_contDiffOn_U (R_prev := R_prev) hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁
  exact contDiffOn_addShell_cover hM_in hL₀ hgap hR₁_gt hcomp_R₁
    ((hμ_in_c2.mono Ioo_subset_Ioi_self).sub contDiffOn_const)
    (fun _ hr ↦ addShellMu_eq_left hr.2.le) (hg_c2.sub contDiffOn_const)
    (fun _ hr ↦ addShellMu_eq_unshifted_sub (lt_of_le_of_lt (le_max_left _ _) hr.1) hμ_in_ext)
    ((contDiffOn_schwarzschildMu hM_out_nn).mono fun _ hr ↦ lt_trans hR₁_gt2 hr)
    (fun _ hr ↦ addShellMu_eq_right hR₁_gt hr.out.le)

/-- Global `C²` smoothness of `addShellLam M_in L₀ R₁ lam_in` on `(2 M₀, ∞)`. -/
theorem contDiffOn_addShellLam {M₀ M_in L₀ R_prev R₁ : ℝ} {lam_in : ℝ → ℝ}
    (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hlam_in_c2 : ContDiffOn ℝ 2 lam_in (Set.Ioi (2 * M₀)))
    (hlam_in_ext : ∀ r > R_prev, lam_in r = schwarzschildLam M_in r) :
    ContDiffOn ℝ 2 (addShellLam M_in L₀ R₁ lam_in) (Set.Ioi (2 * M₀)) := by
  have hM_out_nn := le_trans hM_in (shellMassSol_ge_M₀ hM_in hL₀ hR₁_gt.le)
  have hR₁_gt2 := two_mul_shellMass_lt_R₁ hM_in hL₀ hR₁_gt
  obtain ⟨_, hlam_c2, _⟩ := shellGlued_contDiffOn_U (R_prev := R_prev) hM_in hL₀ hR₁_gt hγ_R₁
    hcomp_R₁
  exact contDiffOn_addShell_cover hM_in hL₀ hgap hR₁_gt hcomp_R₁
    (hlam_in_c2.mono Ioo_subset_Ioi_self) (fun _ hr ↦ addShellLam_eq_left hr.2.le)
    hlam_c2 (fun _ hr ↦ addShellLam_eq_glued (lt_of_le_of_lt (le_max_left _ _) hr.1) hlam_in_ext)
    ((contDiffOn_schwarzschildLam hM_out_nn).mono fun _ hr ↦ lt_trans hR₁_gt2 hr)
    (fun _ hr ↦ addShellLam_eq_right hR₁_gt hr.out.le)

private theorem contDiffOn_addShell_matter_cover {M₀ M_in L₀ R_prev R₁ : ℝ}
    {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ} (hM_in : 0 ≤ M_in)
    (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0)
    {M_comp : (ℝ → ℝ → ℝ → ℝ) → ℝ → ℝ} {g_poly : ℝ → ℝ}
    (hM_in_c1 : ContDiffOn ℝ 1 (M_comp f_in) (Set.Ioi (2 * M₀)))
    (hg_c1 : ContDiffOn ℝ 1 g_poly (Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁)))
    (heqL : ∀ r < innerShellRadius M_in L₀, M_comp (addShellDist M_in L₀ R₁ μ_in f_in) r =
      M_comp f_in r)
    (heqU : ∀ r ∈ Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁),
      M_comp (addShellDist M_in L₀ R₁ μ_in f_in) r = g_poly r)
    (heqR : ∀ r ≥ R₁, (∀ w L, addShellDist M_in L₀ R₁ μ_in f_in r w L = 0) →
      M_comp (addShellDist M_in L₀ R₁ μ_in f_in) r = 0) :
    ContDiffOn ℝ 1 (M_comp (addShellDist M_in L₀ R₁ μ_in f_in)) (Set.Ioi (2 * M₀)) :=
  contDiffOn_addShell_cover hM_in hL₀ hgap hR₁_gt hcomp_R₁
    (hM_in_c1.mono Ioo_subset_Ioi_self) (fun _ hr ↦ heqL _ hr.2) hg_c1 heqU contDiffOn_const
    (fun _ hr ↦ heqR _ hr.out.le (addShellDist_eq_zero_exterior hM_in hL₀
      (lt_of_le_of_lt (le_max_left _ _) hgap) hR₁_gt hγ_R₁ hf_in_ext hr.out.le))

/-- Global `C¹` smoothness of `energyDensity (addShellDist M_in L₀ R₁ μ_in f_in)` on
`(2 M₀, ∞)`. -/
theorem contDiffOn_energyDensity_addShellDist {M₀ M_in L₀ R_prev R₁ : ℝ}
    {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hρ_in_c1 : ContDiffOn ℝ 1 (energyDensity f_in) (Set.Ioi (2 * M₀)))
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0) :
    ContDiffOn ℝ 1 (energyDensity (addShellDist M_in L₀ R₁ μ_in f_in)) (Set.Ioi (2 * M₀)) := by
  obtain ⟨_, _, hρ_c1, _, _⟩ := shellGlued_contDiffOn_U (R_prev := R_prev) hM_in hL₀ hR₁_gt hγ_R₁
    hcomp_R₁
  exact contDiffOn_addShell_matter_cover hM_in hL₀ hgap hR₁_gt hγ_R₁ hcomp_R₁ hf_in_ext
    hρ_in_c1 hρ_c1 (fun _ hr ↦ (addShell_matter_eq_left hr).1) (fun _ hr ↦
      (addShell_matter_eq_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext hr).1)
    (fun _ _ h ↦ (matter_eq_zero_of_zero h).1)

/-- Global `C¹` smoothness of `radialPressure (addShellDist M_in L₀ R₁ μ_in f_in)` on
`(2 M₀, ∞)`. -/
theorem contDiffOn_radialPressure_addShellDist {M₀ M_in L₀ R_prev R₁ : ℝ}
    {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hp_in_c1 : ContDiffOn ℝ 1 (radialPressure f_in) (Set.Ioi (2 * M₀)))
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0) :
    ContDiffOn ℝ 1 (radialPressure (addShellDist M_in L₀ R₁ μ_in f_in)) (Set.Ioi (2 * M₀)) := by
  obtain ⟨_, _, _, hp_c1, _⟩ := shellGlued_contDiffOn_U (R_prev := R_prev) hM_in hL₀ hR₁_gt hγ_R₁
    hcomp_R₁
  exact contDiffOn_addShell_matter_cover hM_in hL₀ hgap hR₁_gt hγ_R₁ hcomp_R₁ hf_in_ext
    hp_in_c1 hp_c1 (fun _ hr ↦ (addShell_matter_eq_left hr).2.1) (fun _ hr ↦
      (addShell_matter_eq_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext hr).2.1)
    (fun _ _ h ↦ (matter_eq_zero_of_zero h).2.1)

/-- Global `C¹` smoothness of `tangentialPressure (addShellDist M_in L₀ R₁ μ_in f_in)` on
`(2 M₀, ∞)`. -/
theorem contDiffOn_tangentialPressure_addShellDist {M₀ M_in L₀ R_prev R₁ : ℝ}
    {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hpT_in_c1 : ContDiffOn ℝ 1 (tangentialPressure f_in) (Set.Ioi (2 * M₀)))
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0) :
    ContDiffOn ℝ 1 (tangentialPressure (addShellDist M_in L₀ R₁ μ_in f_in))
      (Set.Ioi (2 * M₀)) := by
  obtain ⟨_, _, _, _, hpT_c1⟩ := shellGlued_contDiffOn_U (R_prev := R_prev) hM_in hL₀ hR₁_gt hγ_R₁
    hcomp_R₁
  exact contDiffOn_addShell_matter_cover hM_in hL₀ hgap hR₁_gt hγ_R₁ hcomp_R₁ hf_in_ext
    hpT_in_c1 hpT_c1 (fun _ hr ↦ (addShell_matter_eq_left hr).2.2) (fun _ hr ↦
      (addShell_matter_eq_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext hr).2.2)
    (fun _ _ h ↦ (matter_eq_zero_of_zero h).2.2)

private theorem exp_neg_two_mul_shellGluedLam {M_in L₀ R₁ r : ℝ}
    (hw : 0 < 1 - 2 * shellGluedMass M_in L₀ R₁ r / r) :
    Real.exp (-2 * shellGluedLam M_in L₀ R₁ r) = 1 - 2 * shellGluedMass M_in L₀ R₁ r / r := by
  rw [shellGluedLam, show -2 * (-(1 / 2) * Real.log (1 - 2 * shellGluedMass M_in L₀ R₁ r / r)) =
    Real.log (1 - 2 * shellGluedMass M_in L₀ R₁ r / r) by ring, Real.exp_log hw]

private theorem addShell_eq_left_nhds {M_in L₀ R₁ : ℝ} {μ_in lam_in : ℝ → ℝ}
    {f_in : ℝ → ℝ → ℝ → ℝ} {r : ℝ} (hr : r < innerShellRadius M_in L₀) :
    (addShellMu M_in L₀ R₁ μ_in =ᶠ[𝓝 r] fun s ↦ μ_in s - shellAsymptoticShift M_in L₀ R₁) ∧
      (addShellLam M_in L₀ R₁ lam_in =ᶠ[𝓝 r] lam_in) ∧
      (∀ w L, (fun s ↦ addShellDist M_in L₀ R₁ μ_in f_in s w L) =ᶠ[𝓝 r] fun s ↦ f_in s w L) ∧
      (∀ w L, (fun u ↦ addShellDist M_in L₀ R₁ μ_in f_in r u L) =ᶠ[𝓝 w] fun u ↦ f_in r u L) :=
  ⟨by filter_upwards [Iio_mem_nhds hr] with s hs using addShellMu_eq_left hs.le,
   by filter_upwards [Iio_mem_nhds hr] with s hs using addShellLam_eq_left hs.le,
   fun w L ↦ by filter_upwards [Iio_mem_nhds hr] with s hs using addShellDist_eq_left hs w L,
   fun _ L ↦ Eventually.of_forall fun u ↦ addShellDist_eq_left hr u L⟩

private theorem addShell_eq_right_nhds {M_in L₀ R_prev R₁ : ℝ} {μ_in lam_in : ℝ → ℝ}
    {f_in : ℝ → ℝ → ℝ → ℝ} (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hprev : R_prev < innerShellRadius M_in L₀) (hR₁_gt : innerShellRadius M_in L₀ < R₁)
    (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0) {r : ℝ} (hr : R₁ < r) :
    (addShellMu M_in L₀ R₁ μ_in =ᶠ[𝓝 r] schwarzschildMu (shellMassSol M_in L₀ R₁)) ∧
      (addShellLam M_in L₀ R₁ lam_in =ᶠ[𝓝 r] schwarzschildLam (shellMassSol M_in L₀ R₁)) ∧
      (∀ w L, addShellDist M_in L₀ R₁ μ_in f_in r w L = 0) ∧
      (∀ w L, (fun s ↦ addShellDist M_in L₀ R₁ μ_in f_in s w L) =ᶠ[𝓝 r] fun _ ↦ 0) ∧
      (∀ w L, (fun u ↦ addShellDist M_in L₀ R₁ μ_in f_in r u L) =ᶠ[𝓝 w] fun _ ↦ 0) :=
  ⟨by filter_upwards [Ioi_mem_nhds hr] with s hs using addShellMu_eq_right hR₁_gt hs.le,
   by filter_upwards [Ioi_mem_nhds hr] with s hs using addShellLam_eq_right hR₁_gt hs.le,
   addShellDist_eq_zero_exterior hM_in hL₀ hprev hR₁_gt hγ_R₁ hf_in_ext hr.le,
   fun w L ↦ by filter_upwards [Ioi_mem_nhds hr] with s hs using
     addShellDist_eq_zero_exterior hM_in hL₀ hprev hR₁_gt hγ_R₁ hf_in_ext hs.le w L,
   fun _ L ↦ Eventually.of_forall fun u ↦
     addShellDist_eq_zero_exterior hM_in hL₀ hprev hR₁_gt hγ_R₁ hf_in_ext hr.le u L⟩

private theorem addShell_eq_U_nhds {M_in L₀ R_prev R₁ : ℝ} {μ_in : ℝ → ℝ}
    {f_in : ℝ → ℝ → ℝ → ℝ} (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁)) :
    (0 < r ∧ 0 < 1 - 2 * shellGluedMass M_in L₀ R₁ r / r) ∧
      (addShellMu M_in L₀ R₁ μ_in =ᶠ[𝓝 r]
        fun s ↦ shellGluedUnshiftedMu M_in L₀ R₁ s - shellAsymptoticShift M_in L₀ R₁) ∧
      (energyDensity (addShellDist M_in L₀ R₁ μ_in f_in) =ᶠ[𝓝 r]
        polytropicRhoZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁)) ∧
      (radialPressure (addShellDist M_in L₀ R₁ μ_in f_in) =ᶠ[𝓝 r]
        polytropicPressZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁)) ∧
      (∀ w L, (fun s ↦ addShellDist M_in L₀ R₁ μ_in f_in s w L) =ᶠ[𝓝 r] fun s ↦
        polytropicAnsatz 1 L₀ 0 (1 / 2 : ℝ)
          (conservedEnergy (shellGluedUnshiftedMu M_in L₀ R₁) s w L) L) ∧
      (∀ w L, (fun u ↦ addShellDist M_in L₀ R₁ μ_in f_in r u L) =ᶠ[𝓝 w] fun u ↦
        polytropicAnsatz 1 L₀ 0 (1 / 2 : ℝ)
          (conservedEnergy (shellGluedUnshiftedMu M_in L₀ R₁) r u L) L) := by
  obtain ⟨hr_pos, _, hw_pos⟩ := shellGlued_compactness_on_U hM_in hL₀ hR₁_gt hr
  have hU_mem : Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁) ∈ 𝓝 r :=
    isOpen_Ioo.mem_nhds hr
  refine ⟨⟨hr_pos, hw_pos⟩, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hU_mem] with s hs using
      addShellMu_eq_unshifted_sub (lt_of_le_of_lt (le_max_left _ _) hs.1) hμ_in_ext
  · filter_upwards [hU_mem] with s hs using
      (addShell_matter_eq_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext hs).1
  · filter_upwards [hU_mem] with s hs using
      (addShell_matter_eq_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext hs).2.1
  · exact fun w L ↦ by filter_upwards [hU_mem] with s hs using
      addShellDist_eq_polytropic_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext hs w L
  · exact fun _ L ↦ Eventually.of_forall fun u ↦
      addShellDist_eq_polytropic_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext hr u L

private theorem addShell_lam_U_nhds {M_in L₀ R_prev R₁ : ℝ} {lam_in : ℝ → ℝ}
    (hlam_in_ext : ∀ r > R_prev, lam_in r = schwarzschildLam M_in r)
    {r : ℝ} (hr : r ∈ Set.Ioo (max R_prev (3 * M_in)) (3 * shellMassSol M_in L₀ R₁)) :
    addShellLam M_in L₀ R₁ lam_in =ᶠ[𝓝 r] shellGluedLam M_in L₀ R₁ := by
  filter_upwards [Ioi_mem_nhds (lt_of_le_of_lt (le_max_left _ _) hr.1)] with s hs using
    addShellLam_eq_glued hs hlam_in_ext

private theorem sub_two_mul_mass_div_ne {r m : ℝ} (hr : r ≠ 0) (hw : 1 - 2 * m / r ≠ 0) :
    r - 2 * m ≠ 0 :=
  fun h0 ↦ hw (by
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hr]
    linarith)

/-- First radial Einstein equation `einsteinEq12` for `(addShellLam, addShellDist)` on
`(2 M₀, ∞)`. -/
theorem einsteinEq12_addShell {M₀ M_in L₀ R_prev R₁ : ℝ}
    {μ_in lam_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hee12_in : ∀ r ∈ Set.Ioi (2 * M₀), einsteinEq12 lam_in (energyDensity f_in) r)
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r)
    (hlam_in_ext : ∀ r > R_prev, lam_in r = schwarzschildLam M_in r)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0) {r : ℝ} (hr : r ∈ Set.Ioi (2 * M₀)) :
    einsteinEq12 (addShellLam M_in L₀ R₁ lam_in)
      (energyDensity (addShellDist M_in L₀ R₁ μ_in f_in)) r := by
  have hprev := lt_of_le_of_lt (le_max_left _ _) hgap
  rcases open_cover_Ioi (M₀ := M₀) hM_in hL₀ hgap hR₁_gt hcomp_R₁ hr with (hrL | hrU) | hrR
  · obtain ⟨_, hlam_ev, _, _⟩ := addShell_eq_left_nhds (μ_in := μ_in) (lam_in := lam_in)
      (f_in := f_in) (L₀ := L₀) (R₁ := R₁) hrL.2
    simpa only [einsteinEq12_iff, addShellLam_eq_left hrL.2.le, hlam_ev.deriv_eq,
      (addShell_matter_eq_left hrL.2).1] using hee12_in r hrL.1
  · obtain ⟨⟨hr_pos, hw_pos⟩, _, hρ_ev, _, _, _⟩ :=
      addShell_eq_U_nhds hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext hrU
    have hlam_ev := addShell_lam_U_nhds hlam_in_ext hrU
    have hinner : HasDerivAt (fun t ↦ 1 - 2 * shellGluedMass M_in L₀ R₁ t / t)
        (0 - (((2 * (4 * Real.pi * r ^ 2 * polytropicRhoZeroHalf 1 L₀
          (shellGluedUnshiftedMu M_in L₀ R₁) r)) * r -
            (2 * shellGluedMass M_in L₀ R₁ r) * 1) / r ^ 2)) r :=
      (hasDerivAt_const r (1 : ℝ)).sub
        (((hasDerivAt_shellGlued_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hrU).1.const_mul 2).div
          (hasDerivAt_id r) hr_pos.ne')
    have hlam_deriv : HasDerivAt (shellGluedLam M_in L₀ R₁)
        ((4 * Real.pi * r * polytropicRhoZeroHalf 1 L₀ (shellGluedUnshiftedMu M_in L₀ R₁) r -
          shellGluedMass M_in L₀ R₁ r / r ^ 2) / (1 - 2 * shellGluedMass M_in L₀ R₁ r / r)) r :=
      ((hinner.log hw_pos.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv
        (by
          field_simp [hr_pos.ne', hw_pos.ne']
          ring)
    have hsub := sub_two_mul_mass_div_ne hr_pos.ne' hw_pos.ne'
    rw [einsteinEq12_iff, hlam_ev.deriv_eq, hlam_ev.eq_of_nhds, hlam_deriv.deriv,
      exp_neg_two_mul_shellGluedLam hw_pos, hρ_ev.eq_of_nhds,
      show (1 - 2 * shellGluedMass M_in L₀ R₁ r / r) =
        (r - 2 * shellGluedMass M_in L₀ R₁ r) / r by field_simp [hr_pos.ne']]
    field_simp [hr_pos.ne', hsub]
    ring
  · obtain ⟨_, hlam_ev, hf0, _, _⟩ := addShell_eq_right_nhds (μ_in := μ_in) (lam_in := lam_in)
      hM_in hL₀ hprev hR₁_gt hγ_R₁ hf_in_ext hrR.out
    simpa only [einsteinEq12_iff, addShellLam_eq_right hR₁_gt hrR.out.le, hlam_ev.deriv_eq,
      (matter_eq_zero_of_zero hf0).1] using einsteinEq12_schwarzschild
        (le_trans hM_in (shellMassSol_ge_M₀ hM_in hL₀ hR₁_gt.le))
        (lt_trans (two_mul_shellMass_lt_R₁ hM_in hL₀ hR₁_gt) hrR.out)

/-- Second radial Einstein equation `einsteinEq22` for `(addShellMu, addShellLam, addShellDist)`
on `(2 M₀, ∞)`. -/
theorem einsteinEq22_addShell {M₀ M_in L₀ R_prev R₁ : ℝ}
    {μ_in lam_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hee22_in : ∀ r ∈ Set.Ioi (2 * M₀), einsteinEq22 μ_in lam_in (radialPressure f_in) r)
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r)
    (hlam_in_ext : ∀ r > R_prev, lam_in r = schwarzschildLam M_in r)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0) {r : ℝ} (hr : r ∈ Set.Ioi (2 * M₀)) :
    einsteinEq22 (addShellMu M_in L₀ R₁ μ_in) (addShellLam M_in L₀ R₁ lam_in)
      (radialPressure (addShellDist M_in L₀ R₁ μ_in f_in)) r := by
  have hprev := lt_of_le_of_lt (le_max_left _ _) hgap
  rcases open_cover_Ioi (M₀ := M₀) hM_in hL₀ hgap hR₁_gt hcomp_R₁ hr with (hrL | hrU) | hrR
  · obtain ⟨hmu_ev, _, _, _⟩ := addShell_eq_left_nhds (μ_in := μ_in) (lam_in := lam_in)
      (f_in := f_in) (L₀ := L₀) (R₁ := R₁) hrL.2
    simpa only [einsteinEq22_iff, hmu_ev.deriv_eq, deriv_sub_const, addShellLam_eq_left hrL.2.le,
      (addShell_matter_eq_left hrL.2).2.1] using hee22_in r hrL.1
  · obtain ⟨⟨hr_pos, hw_pos⟩, hmu_ev, _, hp_ev, _, _⟩ :=
      addShell_eq_U_nhds hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext hrU
    have hsub := sub_two_mul_mass_div_ne hr_pos.ne' hw_pos.ne'
    rw [einsteinEq22_iff, hmu_ev.deriv_eq, deriv_sub_const,
      (hasDerivAt_shellGlued_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hrU).2.deriv,
      (addShell_lam_U_nhds hlam_in_ext hrU).eq_of_nhds, exp_neg_two_mul_shellGluedLam hw_pos,
      hp_ev.eq_of_nhds, show (1 - 2 * shellGluedMass M_in L₀ R₁ r / r) =
        (r - 2 * shellGluedMass M_in L₀ R₁ r) / r by field_simp [hr_pos.ne']]
    field_simp [hr_pos.ne', hsub]
    ring
  · obtain ⟨hmu_ev, _, hf0, _, _⟩ := addShell_eq_right_nhds (μ_in := μ_in) (lam_in := lam_in)
      hM_in hL₀ hprev hR₁_gt hγ_R₁ hf_in_ext hrR.out
    simpa only [einsteinEq22_iff, hmu_ev.deriv_eq, addShellLam_eq_right hR₁_gt hrR.out.le,
      sub_zero, (matter_eq_zero_of_zero hf0).2.1] using einsteinEq22_schwarzschild (c := 0)
        (le_trans hM_in (shellMassSol_ge_M₀ hM_in hL₀ hR₁_gt.le))
        (lt_trans (two_mul_shellMass_lt_R₁ hM_in hL₀ hR₁_gt) hrR.out)

/-- Angular Einstein equation `einsteinEq4` for `(addShellMu, addShellLam, addShellDist)` on
`(2 M₀, ∞)`, deduced globally via `einsteinEq4_of_reduced_and_tov`. -/
theorem einsteinEq4_addShell {M₀ M_in L₀ R_prev R₁ : ℝ}
    {μ_in lam_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hμ_in_c2 : ContDiffOn ℝ 2 μ_in (Set.Ioi (2 * M₀)))
    (hlam_in_c2 : ContDiffOn ℝ 2 lam_in (Set.Ioi (2 * M₀)))
    (hp_in_c1 : ContDiffOn ℝ 1 (radialPressure f_in) (Set.Ioi (2 * M₀)))
    (hee12_in : ∀ r ∈ Set.Ioi (2 * M₀), einsteinEq12 lam_in (energyDensity f_in) r)
    (hee22_in : ∀ r ∈ Set.Ioi (2 * M₀), einsteinEq22 μ_in lam_in (radialPressure f_in) r)
    (hee4_in : ∀ r ∈ Set.Ioi (2 * M₀), einsteinEq4 μ_in lam_in (tangentialPressure f_in) r)
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r)
    (hlam_in_ext : ∀ r > R_prev, lam_in r = schwarzschildLam M_in r)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0) {r : ℝ} (hr : r ∈ Set.Ioi (2 * M₀)) :
    einsteinEq4 (addShellMu M_in L₀ R₁ μ_in) (addShellLam M_in L₀ R₁ lam_in)
      (tangentialPressure (addShellDist M_in L₀ R₁ μ_in f_in)) r := by
  have hprev := lt_of_le_of_lt (le_max_left _ _) hgap
  rcases open_cover_Ioi (M₀ := M₀) hM_in hL₀ hgap hR₁_gt hcomp_R₁ hr with (hrL | hrU) | hrR
  · obtain ⟨hmu_ev, hlam_ev, _, _⟩ := addShell_eq_left_nhds (μ_in := μ_in) (lam_in := lam_in)
      (f_in := f_in) (L₀ := L₀) (R₁ := R₁) hrL.2
    have hdmu_ev := hmu_ev.deriv.trans (Eventually.of_forall fun _ ↦ deriv_sub_const _)
    simpa only [einsteinEq4_iff, hdmu_ev.deriv_eq, hmu_ev.deriv_eq, deriv_sub_const,
      hlam_ev.deriv_eq, addShellLam_eq_left hrL.2.le, (addShell_matter_eq_left hrL.2).2.2] using
      hee4_in r hrL.1
  · obtain ⟨⟨hr_pos, _⟩, hmu_ev, hρ_ev, hp_ev, _, _⟩ :=
      addShell_eq_U_nhds hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext hrU
    have hμ_c2 := contDiffOn_addShellMu hM_in hL₀ hgap hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_c2 hμ_in_ext
    have hlam_c2 := contDiffOn_addShellLam hM_in hL₀ hgap hR₁_gt hγ_R₁ hcomp_R₁ hlam_in_c2
      hlam_in_ext
    have hp_c1 := contDiffOn_radialPressure_addShellDist hM_in hL₀ hgap hR₁_gt hγ_R₁ hcomp_R₁
      hp_in_c1 hμ_in_ext hf_in_ext
    have hgd := (hasDerivAt_shellGlued_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hrU).2
    have htov_g :=
      tov_polytropicZeroHalf zero_lt_one (pos_of_gt_crit hL₀) hr_pos hgd.differentiableAt
    rw [tovConservation_iff] at htov_g
    have htov_glued : tovConservation (addShellMu M_in L₀ R₁ μ_in)
        (energyDensity (addShellDist M_in L₀ R₁ μ_in f_in))
        (radialPressure (addShellDist M_in L₀ R₁ μ_in f_in))
        (tangentialPressure (addShellDist M_in L₀ R₁ μ_in f_in)) r := by
      rw [tovConservation_iff, hp_ev.deriv_eq, hp_ev.eq_of_nhds,
        (addShell_matter_eq_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext hrU).2.2,
        hρ_ev.eq_of_nhds, hmu_ev.deriv_eq, deriv_sub_const]
      exact htov_g
    exact einsteinEq4_of_reduced_and_tov hr_pos.ne'
      (((hμ_c2.deriv_of_isOpen isOpen_Ioi le_rfl).differentiableOn one_ne_zero).differentiableAt
        (Ioi_mem_nhds hr.out))
      ((hlam_c2.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hr.out))
      ((hp_c1.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hr.out))
      (einsteinEq12_addShell hM_in hL₀ hgap hR₁_gt hγ_R₁ hcomp_R₁ hee12_in hμ_in_ext
        hlam_in_ext hf_in_ext hr)
      (by
        filter_upwards [Ioi_mem_nhds hr.out] with s hs
        exact einsteinEq22_addShell hM_in hL₀ hgap hR₁_gt hγ_R₁ hcomp_R₁ hee22_in hμ_in_ext
          hlam_in_ext hf_in_ext hs)
      htov_glued
  · obtain ⟨hmu_ev, hlam_ev, hf0, _, _⟩ := addShell_eq_right_nhds (μ_in := μ_in)
      (lam_in := lam_in) hM_in hL₀ hprev hR₁_gt hγ_R₁ hf_in_ext hrR.out
    have hschw4 := einsteinEq4_schwarzschild (c := 0)
      (le_trans hM_in (shellMassSol_ge_M₀ hM_in hL₀ hR₁_gt.le))
      (lt_trans (two_mul_shellMass_lt_R₁ hM_in hL₀ hR₁_gt) hrR.out)
    rw [einsteinEq4_sub_const, einsteinEq4_iff] at hschw4
    rwa [einsteinEq4_iff, hmu_ev.deriv.deriv_eq, hmu_ev.deriv_eq, hlam_ev.deriv_eq,
      addShellLam_eq_right hR₁_gt hrR.out.le, (matter_eq_zero_of_zero hf0).2.2]

private theorem notMem_of_mem_tsupport_fst_mul {g : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {V : Set ℝ}
    (hV : IsOpen V) (hg : ∀ r ∈ V, g r = 0) {p : ℝ × ℝ}
    (hp : p ∈ tsupport (fun q : ℝ × ℝ ↦ g q.1 * φ q)) : p.1 ∉ V := by
  intro hpV
  obtain ⟨q, hqV, hq_supp⟩ := mem_closure_iff.mp hp (V ×ˢ Set.univ)
    (hV.prod isOpen_univ) ⟨hpV, trivial⟩
  exact hq_supp (by simp [hg q.1 hqV.1])

/-- Static massless Vlasov equation `IsStaticVlasovSolutionOn` for
`(addShellDist, addShellMu)` on `(2 M₀, ∞)`. -/
theorem isStaticVlasovSolutionOn_addShellDist {M₀ M_in L₀ R_prev R₁ : ℝ}
    {μ_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    (hM₀ : 0 ≤ M₀) (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hcomp_R₁ : 2 / 3 < 2 * shellMassSol M_in L₀ R₁ / R₁)
    (hμ_in_c2 : ContDiffOn ℝ 2 μ_in (Set.Ioi (2 * M₀)))
    (hvlasov_in : IsStaticVlasovSolutionOn f_in μ_in (Set.Ioi (2 * M₀)))
    (hμ_in_ext : ∀ r > R_prev, μ_in r = schwarzschildMu M_in r)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0) :
    IsStaticVlasovSolutionOn (addShellDist M_in L₀ R₁ μ_in f_in)
      (addShellMu M_in L₀ R₁ μ_in) (Set.Ioi (2 * M₀)) := by
  set R₀ := innerShellRadius M_in L₀
  set a := max R_prev (3 * M_in)
  set b := 3 * shellMassSol M_in L₀ R₁
  set c := shellAsymptoticShift M_in L₀ R₁
  set f := addShellDist M_in L₀ R₁ μ_in f_in
  set μ := addShellMu M_in L₀ R₁ μ_in
  set U := Set.Ioi (2 * M₀)
  set U_L := Set.Ioo (2 * M₀) R₀
  set U_M := Set.Ioo a b
  set U_R := Set.Ioi R₁
  have hprev : R_prev < R₀ := lt_of_le_of_lt (le_max_left _ _) hgap
  have hlt3 : R₁ < b := outerRadius_lt_photonSphere_of_comp hM_in hL₀ hR₁_gt hcomp_R₁
  have hU_ne : ∀ r ∈ U, r ≠ 0 := fun r hr ↦ (lt_of_le_of_lt (by positivity) hr.out).ne'
  have hv_in_sub : IsStaticVlasovSolutionOn f_in (fun s ↦ μ_in s - c) U_L :=
    (isStaticVlasovSolutionOn_sub_const c hvlasov_in).mono Ioo_subset_Ioi_self
  have hv_L : IsStaticVlasovSolutionOn f μ U_L :=
    hv_in_sub.congr_of_isOpen isOpen_Ioo
      (fun r hr w L _ ↦ (addShellDist_eq_left hr.2 w L).symm)
      (fun r hr ↦ (addShellMu_eq_left hr.2.le).symm)
  obtain ⟨hg_c2, _⟩ := shellGlued_contDiffOn_U (R_prev := R_prev) hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁
  have hv_poly : IsStaticVlasovSolutionOn
      (fun r w L ↦ polytropicAnsatz 1 L₀ 0 (1 / 2 : ℝ)
        (conservedEnergy (shellGluedUnshiftedMu M_in L₀ R₁) r w L) L)
      (shellGluedUnshiftedMu M_in L₀ R₁) U_M :=
    isStaticVlasovSolution_polytropicAnsatz (E₀ := 1) (L₀ := L₀) (k := 0) (l := 1 / 2) le_rfl
      (shellGluedUnshiftedMu M_in L₀ R₁) isOpen_Ioo
      (fun r hr ↦ (shellGlued_compactness_on_U hM_in hL₀ hR₁_gt hr).1.ne')
      (hg_c2.of_le (by norm_num))
  have hv_M : IsStaticVlasovSolutionOn f μ U_M :=
    (isStaticVlasovSolutionOn_sub_const c hv_poly).congr_of_isOpen isOpen_Ioo
      (fun r hr w L _ ↦
        (addShellDist_eq_polytropic_on_U hM_in hL₀ hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_ext hf_in_ext
          hr w L).symm)
      (fun r hr ↦ (addShellMu_eq_unshifted_sub (lt_of_le_of_lt (le_max_left _ _) hr.1)
        hμ_in_ext).symm)
  have hv_R : IsStaticVlasovSolutionOn f μ U_R :=
    (isStaticVlasovSolutionOn_zero μ U_R).congr_of_isOpen isOpen_Ioi
      (fun r hr w L _ ↦
        (addShellDist_eq_zero_exterior hM_in hL₀ hprev hR₁_gt hγ_R₁ hf_in_ext hr.out.le w L).symm)
      (fun _ _ ↦ rfl)
  rw [isStaticVlasovSolutionOn_iff] at hv_in_sub hv_L hv_M hv_R ⊢
  have hint_cpt : ∀ L : ℝ, 0 < L → ∀ K : Set (ℝ × ℝ), IsCompact K →
      K ⊆ U ×ˢ Set.univ → IntegrableOn (fun p ↦ f p.1 p.2 L) K volume := by
    intro L hL K hK hK_sub
    set r_a := (a + R₀) / 2 with hr_a
    set r_b := (R₁ + b) / 2 with hr_b
    let K₁ := K ∩ (Iic r_a ×ˢ Set.univ)
    let K₂ := K ∩ (Icc r_a r_b ×ˢ Set.univ)
    let K₃ := K ∩ (Ici r_b ×ˢ Set.univ)
    have hK₁ : IsCompact K₁ := hK.inter_right (isClosed_Iic.prod isClosed_univ)
    have hK₂ : IsCompact K₂ := hK.inter_right (isClosed_Icc.prod isClosed_univ)
    have hK₃ : IsCompact K₃ := hK.inter_right (isClosed_Ici.prod isClosed_univ)
    have h1 : IntegrableOn (fun p ↦ f p.1 p.2 L) K₁ volume :=
      hv_L.1 L hL K₁ hK₁ fun p hp ↦
        ⟨⟨(hK_sub hp.1).1, by linarith [mem_Iic.mp hp.2.1, hr_a, hgap]⟩, trivial⟩
    have h2 : IntegrableOn (fun p ↦ f p.1 p.2 L) K₂ volume :=
      hv_M.1 L hL K₂ hK₂ fun p hp ↦
        ⟨⟨by linarith [(mem_Icc.mp hp.2.1).1, hr_a, hgap],
          by linarith [(mem_Icc.mp hp.2.1).2, hr_b, hlt3]⟩, trivial⟩
    have h3 : IntegrableOn (fun p ↦ f p.1 p.2 L) K₃ volume :=
      hv_R.1 L hL K₃ hK₃ fun p hp ↦
        ⟨mem_Ioi.mpr (by linarith [mem_Ici.mp hp.2.1, hr_b, hlt3]), trivial⟩
    refine ((h1.union h2).union h3).mono_set fun p hp ↦ ?_
    rcases le_total p.1 r_a with hle1 | hge1
    · exact Or.inl (Or.inl ⟨hp, hle1, trivial⟩)
    · rcases le_total p.1 r_b with hle2 | hge2
      · exact Or.inl (Or.inr ⟨hp, ⟨hge1, hle2⟩, trivial⟩)
      · exact Or.inr ⟨hp, hge2, trivial⟩
  refine ⟨hint_cpt, ?_, ?_, ?_, ?_⟩
  · intro L hL φ hφ hφ_comp hφ_supp
    set r₁ := (2 * a + R₀) / 3 with hr₁
    set r₂ := (a + 2 * R₀) / 3 with hr₂
    set r₃ := (2 * R₁ + b) / 3 with hr₃
    set r₄ := (R₁ + 2 * b) / 3 with hr₄
    let χ := hermiteStep r₁ r₂
    let ψ := hermiteStep r₃ r₄
    let g₁ : ℝ → ℝ := χ
    let g₂ : ℝ → ℝ := fun r ↦ (1 - χ r) * ψ r
    let g₃ : ℝ → ℝ := fun r ↦ (1 - χ r) * (1 - ψ r)
    let φ₁ : ℝ × ℝ → ℝ := fun p ↦ g₁ p.1 * φ p
    let φ₂ : ℝ × ℝ → ℝ := fun p ↦ g₂ p.1 * φ p
    let φ₃ : ℝ × ℝ → ℝ := fun p ↦ g₃ p.1 * φ p
    have hr12 : r₁ < r₂ := by linarith [hr₁, hr₂, hgap]
    have hr34 : r₃ < r₄ := by linarith [hr₃, hr₄, hlt3]
    have hχ_c1 : ContDiff ℝ 1 χ := contDiff_hermiteStep r₁ r₂
    have hψ_c1 : ContDiff ℝ 1 ψ := contDiff_hermiteStep r₃ r₄
    have hφ₁_c1 : ContDiff ℝ 1 φ₁ := (hχ_c1.comp contDiff_fst).mul hφ
    have hφ₂_c1 : ContDiff ℝ 1 φ₂ :=
      (((contDiff_const.sub hχ_c1).mul hψ_c1).comp contDiff_fst).mul hφ
    have hφ₃_c1 : ContDiff ℝ 1 φ₃ :=
      (((contDiff_const.sub hχ_c1).mul (contDiff_const.sub hψ_c1)).comp contDiff_fst).mul hφ
    have hcomp_mul : ∀ g : ℝ → ℝ, HasCompactSupport (fun p : ℝ × ℝ ↦ g p.1 * φ p) := fun g ↦
      HasCompactSupport.of_support_subset_isCompact hφ_comp
        ((Function.support_mul_subset_right (fun p : ℝ × ℝ ↦ g p.1) φ).trans (subset_tsupport φ))
    have htsupp_sub : ∀ g : ℝ → ℝ, tsupport (fun p : ℝ × ℝ ↦ g p.1 * φ p) ⊆ tsupport φ :=
      fun g ↦ closure_mono (Function.support_mul_subset_right (fun p : ℝ × ℝ ↦ g p.1) φ)
    have hsupp₁ : tsupport φ₁ ⊆ U_L ×ˢ Set.univ := by
      intro p hp
      have hpU : 2 * M₀ < p.1 := (hφ_supp (htsupp_sub g₁ hp)).1
      have hnot : p.1 ∉ Ioi r₂ := notMem_of_mem_tsupport_fst_mul isOpen_Ioi
        (fun r hr ↦ hermiteStep_of_ge hr12 hr.out.le) hp
      exact ⟨⟨hpU, by linarith [not_lt.mp hnot, hr₂, hgap]⟩, trivial⟩
    have hsupp₂ : tsupport φ₂ ⊆ U_M ×ˢ Set.univ := by
      intro p hp
      have hnot : p.1 ∉ Iio r₁ ∪ Ioi r₄ :=
        notMem_of_mem_tsupport_fst_mul (isOpen_Iio.union isOpen_Ioi)
          (fun r hr ↦ by
            rcases hr with hrL | hrR
            · simp [g₂, χ, hermiteStep_of_le hr12 hrL.out.le]
            · simp [g₂, ψ, hermiteStep_of_ge hr34 hrR.out.le]) hp
      have hge1 : r₁ ≤ p.1 := not_lt.mp fun h ↦ hnot (Or.inl h)
      have hle4 : p.1 ≤ r₄ := not_lt.mp fun h ↦ hnot (Or.inr h)
      exact ⟨⟨by linarith [hr₁, hgap], by linarith [hr₄, hlt3]⟩, trivial⟩
    have hsupp₃ : tsupport φ₃ ⊆ U_R ×ˢ Set.univ := by
      intro p hp
      have hnot : p.1 ∉ Iio r₃ := notMem_of_mem_tsupport_fst_mul isOpen_Iio
        (fun r hr ↦ by simp [g₃, ψ, hermiteStep_of_le hr34 hr.out.le]) hp
      exact ⟨mem_Ioi.mpr (by linarith [not_lt.mp hnot, hr₃, hlt3]), trivial⟩
    have hsum_φ : φ = fun p ↦ φ₁ p + (φ₂ p + φ₃ p) := by
      ext p
      dsimp only [φ₁, φ₂, φ₃, g₁, g₂, g₃]
      ring
    have hadj_sum : ∀ p : ℝ × ℝ,
        vlasovAdjointOp μ φ p.1 p.2 L =
          vlasovAdjointOp μ φ₁ p.1 p.2 L +
            (vlasovAdjointOp μ φ₂ p.1 p.2 L + vlasovAdjointOp μ φ₃ p.1 p.2 L) := by
      intro p
      by_cases hp : p ∈ tsupport φ
      · have hr_ne : p.1 ≠ 0 := hU_ne p.1 (hφ_supp hp).1
        conv_lhs => rw [hsum_φ]
        rw [vlasovAdjointOp_add μ hφ₁_c1 (hφ₂_c1.add hφ₃_c1) hr_ne p.2 hL,
          vlasovAdjointOp_add μ hφ₂_c1 hφ₃_c1 hr_ne p.2 hL]
      · rw [vlasovAdjointOp_eq_zero_of_notMem_tsupport μ L hp,
          vlasovAdjointOp_eq_zero_of_notMem_tsupport μ L (fun h ↦ hp (htsupp_sub g₁ h)),
          vlasovAdjointOp_eq_zero_of_notMem_tsupport μ L (fun h ↦ hp (htsupp_sub g₂ h)),
          vlasovAdjointOp_eq_zero_of_notMem_tsupport μ L (fun h ↦ hp (htsupp_sub g₃ h))]
        ring
    have hμ_c1 : ContDiffOn ℝ 1 μ U :=
      (contDiffOn_addShellMu hM_in hL₀ hgap hR₁_gt hγ_R₁ hcomp_R₁ hμ_in_c2 hμ_in_ext).of_le
        (by norm_num)
    have hf_int_K : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2 L) (tsupport φ) volume :=
      hint_cpt L hL (tsupport φ) hφ_comp hφ_supp
    have mk_int : ∀ (g : ℝ → ℝ), ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ g p.1 * φ p) →
        Integrable (fun p : ℝ × ℝ ↦
          f p.1 p.2 L * vlasovAdjointOp μ (fun q ↦ g q.1 * φ q) p.1 p.2 L) volume := by
      intro g hg_c1
      refine integrable_mul_of_integrableOn_compact_support hφ_comp hf_int_K
        (continuous_vlasovAdjointOp isOpen_Ioi hU_ne hμ_c1 hg_c1
          ((htsupp_sub g).trans hφ_supp) hL) fun p hp ↦ ?_
      exact vlasovAdjointOp_eq_zero_of_notMem_tsupport μ L fun hm ↦ hp (htsupp_sub g hm)
    have hInt₁ : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 L * vlasovAdjointOp μ φ₁ p.1 p.2 L)
        volume := mk_int g₁ hφ₁_c1
    have hInt₂ : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 L * vlasovAdjointOp μ φ₂ p.1 p.2 L)
        volume := mk_int g₂ hφ₂_c1
    have hInt₃ : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 L * vlasovAdjointOp μ φ₃ p.1 p.2 L)
        volume := mk_int g₃ hφ₃_c1
    have hsplit₁ : (∫ p : ℝ × ℝ, f p.1 p.2 L * vlasovAdjointOp μ φ p.1 p.2 L) =
        ∫ p : ℝ × ℝ, f p.1 p.2 L * vlasovAdjointOp μ φ₁ p.1 p.2 L +
          (f p.1 p.2 L * vlasovAdjointOp μ φ₂ p.1 p.2 L +
            f p.1 p.2 L * vlasovAdjointOp μ φ₃ p.1 p.2 L) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
        dsimp only
        rw [hadj_sum p]
        ring)
    have hInt₂₃ : Integrable (fun p : ℝ × ℝ ↦
        f p.1 p.2 L * vlasovAdjointOp μ φ₂ p.1 p.2 L +
          f p.1 p.2 L * vlasovAdjointOp μ φ₃ p.1 p.2 L) volume := hInt₂.add hInt₃
    rw [hsplit₁, MeasureTheory.integral_add hInt₁ hInt₂₃,
      MeasureTheory.integral_add hInt₂ hInt₃,
      hv_L.2.1 L hL φ₁ hφ₁_c1 (hcomp_mul g₁) hsupp₁,
      hv_M.2.1 L hL φ₂ hφ₂_c1 (hcomp_mul g₂) hsupp₂,
      hv_R.2.1 L hL φ₃ hφ₃_c1 (hcomp_mul g₃) hsupp₃, add_zero, add_zero]
  · intro L hL γ_r γ_w I hchar s₁ hs₁ s₂ hs₂
    let f_shell : ℝ → ℝ → ℝ := fun r w ↦
      if r ∈ Set.Icc R₀ R₁ then
        polytropicAnsatz (Real.exp (-c)) L₀ 0 (1 / 2 : ℝ) (conservedEnergy μ r w L) L
      else 0
    have heq₁ : f_in (γ_r s₁) (γ_w s₁) L = f_in (γ_r s₂) (γ_w s₂) L := by
      refine eq_along_characteristic_of_support_in_open (V := U_L)
        (U₀ := Iio ((a + R₀) / 2)) (F := Iic ((a + 3 * R₀) / 4))
        isOpen_Iio isClosed_Iic
        (fun r hr ↦ mem_Iic.mpr (by linarith [mem_Iio.mp hr, hgap]))
        (fun r hr ↦ ⟨hr.1.out, by linarith [mem_Iic.mp hr.2, hgap]⟩)
        (fun η_r η_w J hJ t₁ ht₁ t₂ ht₂ ↦ ?_)
        (fun r hr w ↦ hf_in_ext r (lt_of_le_of_lt (le_max_left _ _)
          (by linarith [not_lt.mp hr, hgap])) w L)
        hchar hs₁ hs₂
      rw [isVlasovCharacteristicOn_iff] at hJ
      have hJ' : IsVlasovCharacteristicOn (fun s ↦ μ_in s - c) U_L L η_r η_w J := by
        rw [isVlasovCharacteristicOn_iff]
        exact ⟨hJ.1, hJ.2.1, hJ.2.2.1, fun t ht ↦ by
          have hev : (fun s ↦ μ_in s - c) =ᶠ[𝓝 (η_r t)] μ := by
            filter_upwards [isOpen_Ioo.mem_nhds (hJ.2.1 t ht)] with s hs using
              (addShellMu_eq_left hs.2.le).symm
          rw [hev.deriv_eq]
          exact hJ.2.2.2 t ht⟩
      exact hv_in_sub.2.2.1 L hL η_r η_w J hJ' t₁ ht₁ t₂ ht₂
    have heq₂ : f_shell (γ_r s₁) (γ_w s₁) = f_shell (γ_r s₂) (γ_w s₂) := by
      refine eq_along_characteristic_of_support_in_open (V := U_M)
        (U₀ := Ioo ((a + R₀) / 2) ((R₁ + b) / 2))
        (F := Icc ((3 * a + R₀) / 4) ((R₁ + 3 * b) / 4))
        isOpen_Ioo isClosed_Icc
        (fun r hr ↦ ⟨by linarith [hr.1, hgap], by linarith [hr.2, hlt3]⟩)
        (fun r hr ↦ ⟨by linarith [hr.2.1, hgap], by linarith [hr.2.2, hlt3]⟩)
        (fun η_r η_w J hJ t₁ ht₁ t₂ ht₂ ↦ ?_)
        (fun r hr w ↦ ?_)
        hchar hs₁ hs₂
      · have hshell_eq : ∀ t ∈ J, f_shell (η_r t) (η_w t) = f (η_r t) (η_w t) L := by
          intro t ht
          have hJ_mem := ((isVlasovCharacteristicOn_iff _ _ _ _ _ _).mp hJ).2.1 t ht
          have hprev_t' : R_prev < η_r t := lt_of_le_of_lt (le_max_left _ _) hJ_mem.1
          dsimp only [f, f_shell]
          rw [addShellDist_def, hf_in_ext (η_r t) hprev_t' (η_w t) L, zero_add]
        rw [hshell_eq t₁ ht₁, hshell_eq t₂ ht₂]
        exact hv_M.2.2.1 L hL η_r η_w J hJ t₁ ht₁ t₂ ht₂
      · have hnot_mem : r ∉ Set.Icc R₀ R₁ := fun hm ↦
          hr ⟨by linarith [hm.1, hgap], by linarith [hm.2, hlt3]⟩
        exact ite_eq_right hnot_mem
    dsimp only [f]
    rw [addShellDist_def, addShellDist_def, heq₁]
    exact congrArg (f_in (γ_r s₂) (γ_w s₂) L + ·) heq₂
  · intro r hr L hL
    rcases open_cover_Ioi (M₀ := M₀) hM_in hL₀ hgap hR₁_gt hcomp_R₁ hr with (hrL | hrU) | hrR
    · exact hv_L.2.2.2.1 r hrL L hL
    · exact hv_M.2.2.2.1 r hrU L hL
    · exact hv_R.2.2.2.1 r hrR L hL
  · intro r hr w L hL hdr hdw
    rcases open_cover_Ioi (M₀ := M₀) hM_in hL₀ hgap hR₁_gt hcomp_R₁ hr with (hrL | hrU) | hrR
    · exact hv_L.2.2.2.2 r hrL w L hL hdr hdw
    · exact hv_M.2.2.2.2 r hrU w L hL hdr hdw
    · exact hv_R.2.2.2.2 r hrR w L hL hdr hdw

/-- Asymptotic flatness of `(addShellMu, addShellLam)` whenever `R₀ < R₁`. -/
theorem isAsymptoticallyFlat_addShell {M_in L₀ R₁ : ℝ} {μ_in lam_in : ℝ → ℝ}
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) :
    IsAsymptoticallyFlat (addShellMu M_in L₀ R₁ μ_in) (addShellLam M_in L₀ R₁ lam_in) := by
  obtain ⟨hlam_schw, hmu_schw⟩ := (isAsymptoticallyFlat_iff _ _).mp
    (isAsymptoticallyFlat_schwarzschild (shellMassSol M_in L₀ R₁))
  rw [isAsymptoticallyFlat_iff]
  exact ⟨hlam_schw.congr' (by filter_upwards [eventually_ge_atTop R₁] with r hr using
      (addShellLam_eq_right hR₁_gt hr).symm),
    hmu_schw.congr' (by filter_upwards [eventually_ge_atTop R₁] with r hr using
      (addShellMu_eq_right hR₁_gt hr).symm)⟩

/-- Exterior Schwarzschild matching, exterior vanishing, and vacuum-gap preservation of
`(addShellMu, addShellLam, addShellDist)`. -/
theorem addShell_exterior_eq_schwarzschild {M_in L₀ R_prev R₁ : ℝ}
    {μ_in lam_in : ℝ → ℝ} {f_in : ℝ → ℝ → ℝ → ℝ}
    (hM_in : 0 ≤ M_in) (hL₀ : criticalAngularMomentum M_in 1 < L₀)
    (hgap : max R_prev (3 * M_in) < innerShellRadius M_in L₀)
    (hR₁_gt : innerShellRadius M_in L₀ < R₁) (hγ_R₁ : gammaExponent (shellMuSol M_in L₀) L₀ R₁ = 0)
    (hf_in_ext : ∀ r > R_prev, ∀ w L, f_in r w L = 0) :
    (∀ r ≥ R₁, addShellMu M_in L₀ R₁ μ_in r = schwarzschildMu (shellMassSol M_in L₀ R₁) r) ∧
      (∀ r ≥ R₁, addShellLam M_in L₀ R₁ lam_in r = schwarzschildLam (shellMassSol M_in L₀ R₁) r) ∧
      (∀ r ≥ R₁, ∀ w L, addShellDist M_in L₀ R₁ μ_in f_in r w L = 0) ∧
      (∀ r ∈ Set.Ioo R_prev (innerShellRadius M_in L₀), ∀ w L,
        addShellDist M_in L₀ R₁ μ_in f_in r w L = 0) :=
  ⟨fun _ hr ↦ addShellMu_eq_right hR₁_gt hr, fun _ hr ↦ addShellLam_eq_right hR₁_gt hr,
    fun _ hr w L ↦ addShellDist_eq_zero_exterior hM_in hL₀ (lt_of_le_of_lt (le_max_left _ _) hgap)
      hR₁_gt hγ_R₁ hf_in_ext hr w L,
    fun r hr w L ↦ by rw [addShellDist_eq_left hr.2 w L, hf_in_ext r hr.1 w L]⟩

end AddShellTheory

end Papers.arxiv_2102_08170
