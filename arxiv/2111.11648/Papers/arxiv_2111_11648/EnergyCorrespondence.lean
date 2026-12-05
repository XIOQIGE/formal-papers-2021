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

public import Papers.arxiv_2111_11648.ClassicalInterfaces
public import Papers.arxiv_2111_11648.PhaseFieldModels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Energetic Correspondence Between Classical Elasticity and Phase-Field Models

Formalization of Appendix A (``, "Correspondence between Strain Energy
Densities of Classical Elasticity and Phase-Field Models") and Section 1's model double-well
energy landscape (``) of `arXiv:2111.11648`
(`manuscript.tex`), covering:

1. **Classical elasticity Maxwell stress (`maxwellStress`)**: positivity of `deltaPsi` and
   `1 / E₂ - 1 / E₁`, closed-form squared Maxwell stress `σ_M² = E₁ * E₂ * ε₁m * ε₂m`,
   equivalence of `σ = maxwellStress` with vanishing quasistatic potential energy jump and
   vanishing classical interface driving force, coexistence admissibility, and benchmark
   evaluation for `(E₁, E₂, ε₁m, ε₂m) = (5, 1, 1, 2)`.
2. **Standard phase-field model (SPFM) energetic correspondence**: additive decomposition of
   `spfmWellEnergy` into symmetric double-well plus linear tilt `φ * dPsi`, zero-strain phase
   energy offset `dPsi`, sharp-interface potential-energy equivalence with the classical Maxwell
   stress, and nonzero finite-`Theta` derivative at `φ = 0` and `φ = 1` confirming that exact
   well alignment at `φ = 0, 1` holds only in the large-`Theta` limit.
3. **Dynamic phase-field model (DPFM) energetic correspondence**: zero-strain phase energy
   difference `dPsi` between `φ → +∞` and `φ → -∞` for every `0 < l`, sharp-interface (`l → 0⁺`)
   potential-energy limit and Maxwell stress equivalence, and stress-independent flatness in `φ`
   at the Maxwell geometric-mean strain `ε_g = √((σ_M / E₁) * (σ_M / E₂))`.
4. **Section 1 model double-well energy landscape (`modelPFDensity`)**: nonnegativity, reflection
   symmetry `(ε, φ) ↦ (1 - ε, 1 - φ)`, coercivity as `|φ| → ∞`, existence and stationarity of
   global minimizers `φ_min(ε)` for every strain `ε`, unique global minima `0` at `(0, 0)` and
   `(1, 1)`, and the midpoint barrier height `1 / 16` at `ε = 1 / 2`.

## Main declarations

* `Papers.arxiv_2111_11648.deltaPsi_pos`, `Papers.arxiv_2111_11648.maxwellStress`,
  `Papers.arxiv_2111_11648.maxwellStress_def`,
  `Papers.arxiv_2111_11648.one_div_sub_one_div_eq`,
  `Papers.arxiv_2111_11648.one_div_sub_one_div_pos`,
  `Papers.arxiv_2111_11648.maxwellStress_pos`, `Papers.arxiv_2111_11648.maxwellStress_sq`,
  `Papers.arxiv_2111_11648.maxwellStress_sq_eq_mul`,
  `Papers.arxiv_2111_11648.maxwellPotentialDiff_eq_zero_iff`,
  `Papers.arxiv_2111_11648.classicalDrivingForce_eq_zero_iff_maxwellStress`,
  `Papers.arxiv_2111_11648.maxwellStress_two_phase_admissible`,
  `Papers.arxiv_2111_11648.maxwellStress_benchmark`.
* `Papers.arxiv_2111_11648.spfmWellEnergy_eq_symmetric_add`,
  `Papers.arxiv_2111_11648.spfmLocalDensity_zero_strain_sub`,
  `Papers.arxiv_2111_11648.spfm_sharp_maxwellStress_iff`,
  `Papers.arxiv_2111_11648.deriv_spfmLocalDensity_phi_zero`,
  `Papers.arxiv_2111_11648.deriv_spfmLocalDensity_phi_zero_of_ne_zero`,
  `Papers.arxiv_2111_11648.deriv_spfmLocalDensity_phi_one_of_ne_zero`.
* `Papers.arxiv_2111_11648.tendsto_dpfmLocalDensity_zero_atTop`,
  `Papers.arxiv_2111_11648.tendsto_dpfmLocalDensity_zero_atBot`,
  `Papers.arxiv_2111_11648.tendsto_dpfmLocalDensity_zero_sub`,
  `Papers.arxiv_2111_11648.tendsto_dpfm_potential_diff`,
  `Papers.arxiv_2111_11648.dpfm_sharp_maxwellStress_iff`,
  `Papers.arxiv_2111_11648.dpfm_maxwell_geometric_strain_flat`,
  `Papers.arxiv_2111_11648.dpfmLocalDensity_maxwell_geometric_strain_const`.
* `Papers.arxiv_2111_11648.modelPFDensity`, `Papers.arxiv_2111_11648.modelPFDensity_def`,
  `Papers.arxiv_2111_11648.modelPFDensity_nonneg`,
  `Papers.arxiv_2111_11648.modelPFDensity_one_sub`,
  `Papers.arxiv_2111_11648.tendsto_modelPFDensity_cocompact`,
  `Papers.arxiv_2111_11648.exists_minimizer_modelPFDensity`,
  `Papers.arxiv_2111_11648.isMin_modelPFDensity_deriv_eq_zero`,
  `Papers.arxiv_2111_11648.exists_minimizer_modelPFDensity_stationary`,
  `Papers.arxiv_2111_11648.modelPFDensity_eq_zero_iff`,
  `Papers.arxiv_2111_11648.modelPFDensity_half_ge`.

## Source correspondence

In `manuscript.tex`:
- Section 1 (``): `modelPFDensity`, `modelPFDensity_nonneg`,
  `modelPFDensity_one_sub`, `tendsto_modelPFDensity_cocompact`,
  `exists_minimizer_modelPFDensity`, `isMin_modelPFDensity_deriv_eq_zero`,
  `modelPFDensity_eq_zero_iff`, `modelPFDensity_half_ge`.
- Appendix A (``):
  - Classical elasticity Maxwell stress (``): `deltaPsi_pos`,
    `maxwellStress`, `maxwellStress_sq`, `maxwellStress_sq_eq_mul`,
    `maxwellPotentialDiff_eq_zero_iff`, `classicalDrivingForce_eq_zero_iff_maxwellStress`,
    `maxwellStress_benchmark`.
  - Standard phase-field model correspondence: `spfmWellEnergy_eq_symmetric_add`,
    `spfmLocalDensity_zero_strain_sub`, `spfm_sharp_maxwellStress_iff`,
    `deriv_spfmLocalDensity_phi_zero_of_ne_zero`.
  - Dynamic phase-field model correspondence: `tendsto_dpfmLocalDensity_zero_sub`,
    `tendsto_dpfm_potential_diff`, `dpfm_sharp_maxwellStress_iff`,
    `dpfm_maxwell_geometric_strain_flat`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2111_11648

/-! ### Classical elasticity Maxwell stress -/

/-- Positivity of the phase-2 strain energy offset `deltaPsi E₁ E₂ ε₁m ε₂m` when `E₂ < E₁` and
`0 < ε₁m < ε₂m`. -/
theorem deltaPsi_pos {E₁ E₂ ε₁m ε₂m : ℝ}
    (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m) :
    0 < deltaPsi E₁ E₂ ε₁m ε₂m := by
  rw [deltaPsi_eq hε.ne]
  have hε₂ : 0 < ε₂m := hε₁.trans hε
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hE) hε₁) hε₂) two_pos

/-- Maxwell coexistence stress `σ_M = √(2 ΔΨ / (1 / E₂ - 1 / E₁))` at which the quasistatic
interface driving force vanishes. -/
@[expose] def maxwellStress (E₁ E₂ ε₁m ε₂m : ℝ) : ℝ :=
  Real.sqrt (2 * deltaPsi E₁ E₂ ε₁m ε₂m / (1 / E₂ - 1 / E₁))

/-- Definitional formula for `Papers.arxiv_2111_11648.maxwellStress`. -/
theorem maxwellStress_def (E₁ E₂ ε₁m ε₂m : ℝ) :
    maxwellStress E₁ E₂ ε₁m ε₂m =
      Real.sqrt (2 * deltaPsi E₁ E₂ ε₁m ε₂m / (1 / E₂ - 1 / E₁)) := rfl

/-- Compliance difference `1 / E₂ - 1 / E₁ = (E₁ - E₂) / (E₁ * E₂)` for nonzero moduli. -/
theorem one_div_sub_one_div_eq {E₁ E₂ : ℝ} (hE₁ : E₁ ≠ 0) (hE₂ : E₂ ≠ 0) :
    1 / E₂ - 1 / E₁ = (E₁ - E₂) / (E₁ * E₂) := by
  field_simp [hE₁, hE₂]

/-- Positivity of the compliance difference `0 < 1 / E₂ - 1 / E₁` when `0 < E₂ < E₁`. -/
theorem one_div_sub_one_div_pos {E₁ E₂ : ℝ} (hE₂ : 0 < E₂) (hE : E₂ < E₁) :
    0 < 1 / E₂ - 1 / E₁ := by
  have hE₁ : 0 < E₁ := hE₂.trans hE
  rw [one_div_sub_one_div_eq hE₁.ne' hE₂.ne']
  exact div_pos (sub_pos.mpr hE) (mul_pos hE₁ hE₂)

/-- Positivity of `maxwellStress E₁ E₂ ε₁m ε₂m` when `0 < E₂ < E₁` and `0 < ε₁m < ε₂m`. -/
theorem maxwellStress_pos {E₁ E₂ ε₁m ε₂m : ℝ}
    (hE₂ : 0 < E₂) (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m) :
    0 < maxwellStress E₁ E₂ ε₁m ε₂m := by
  rw [maxwellStress_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (deltaPsi_pos hE hε₁ hε))
    (one_div_sub_one_div_pos hE₂ hE))

/-- Squared Maxwell stress `(maxwellStress E₁ E₂ ε₁m ε₂m) ^ 2` in compliance form. -/
theorem maxwellStress_sq {E₁ E₂ ε₁m ε₂m : ℝ}
    (hE₂ : 0 < E₂) (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m) :
    maxwellStress E₁ E₂ ε₁m ε₂m ^ 2 =
      2 * deltaPsi E₁ E₂ ε₁m ε₂m / (1 / E₂ - 1 / E₁) := by
  rw [maxwellStress_def]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two (deltaPsi_pos hE hε₁ hε).le)
    (one_div_sub_one_div_pos hE₂ hE).le)

/-- Product formula `maxwellStress E₁ E₂ ε₁m ε₂m ^ 2 = E₁ * E₂ * ε₁m * ε₂m`. -/
theorem maxwellStress_sq_eq_mul {E₁ E₂ ε₁m ε₂m : ℝ}
    (hE₂ : 0 < E₂) (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m) :
    maxwellStress E₁ E₂ ε₁m ε₂m ^ 2 = E₁ * E₂ * ε₁m * ε₂m := by
  have hE₁ : 0 < E₁ := hE₂.trans hE
  have hsubE : E₁ - E₂ ≠ 0 := (sub_pos.mpr hE).ne'
  rw [maxwellStress_sq hE₂ hE hε₁ hε, deltaPsi_eq hε.ne,
    one_div_sub_one_div_eq hE₁.ne' hE₂.ne']
  field_simp [hE₁.ne', hE₂.ne', hsubE]

private lemma potential_diff_eq_deltaPsi_sub {E₁ E₂ ε₁m ε₂m σ : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) :
    ((1 / 2 : ℝ) * E₂ * (σ / E₂) ^ 2 + deltaPsi E₁ E₂ ε₁m ε₂m - σ * (σ / E₂)) -
        ((1 / 2 : ℝ) * E₁ * (σ / E₁) ^ 2 - σ * (σ / E₁)) =
      deltaPsi E₁ E₂ ε₁m ε₂m - (1 / 2 : ℝ) * σ ^ 2 * (1 / E₂ - 1 / E₁) := by
  field_simp [hE₁.ne', hE₂.ne']
  ring

private lemma deltaPsi_sub_eq_zero_iff_maxwellStress {E₁ E₂ ε₁m ε₂m σ : ℝ}
    (hE₂ : 0 < E₂) (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m) (hσ : 0 ≤ σ) :
    deltaPsi E₁ E₂ ε₁m ε₂m - (1 / 2 : ℝ) * σ ^ 2 * (1 / E₂ - 1 / E₁) = 0 ↔
      σ = maxwellStress E₁ E₂ ε₁m ε₂m := by
  have hc : 0 < 1 / E₂ - 1 / E₁ := one_div_sub_one_div_pos hE₂ hE
  have hM : 0 ≤ maxwellStress E₁ E₂ ε₁m ε₂m := (maxwellStress_pos hE₂ hE hε₁ hε).le
  have hsq : σ ^ 2 = maxwellStress E₁ E₂ ε₁m ε₂m ^ 2 ↔ σ = maxwellStress E₁ E₂ ε₁m ε₂m := by
    rw [sq_eq_sq₀ hσ hM]
  rw [← hsq, maxwellStress_sq hE₂ hE hε₁ hε]
  constructor
  · intro h
    rw [eq_div_iff hc.ne']
    linarith
  · intro h
    rw [eq_div_iff hc.ne'] at h
    linarith

/-- Quasistatic potential energy jump `⟦W(ε) - σ ε⟧ = 0` across a two-phase interface
(`εm = σ / E₁ ≤ ε₁m` and `εp = σ / E₂ > ε₂m` with `0 ≤ σ`) holds if and only if
`σ = maxwellStress E₁ E₂ ε₁m ε₂m`. -/
theorem maxwellPotentialDiff_eq_zero_iff {E₁ E₂ ε₁m ε₂m σ : ℝ}
    (hE₂ : 0 < E₂) (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m)
    (hσ : 0 ≤ σ) (hm : σ / E₁ ≤ ε₁m) (hp : ε₂m < σ / E₂) :
    (strainEnergy E₁ E₂ ε₁m ε₂m (σ / E₂) - σ * (σ / E₂)) -
        (strainEnergy E₁ E₂ ε₁m ε₂m (σ / E₁) - σ * (σ / E₁)) = 0 ↔
      σ = maxwellStress E₁ E₂ ε₁m ε₂m := by
  have hE₁ : 0 < E₁ := hE₂.trans hE
  rw [strainEnergy_of_gt hε hp, strainEnergy_of_le hm,
    potential_diff_eq_deltaPsi_sub hE₁ hE₂,
    deltaPsi_sub_eq_zero_iff_maxwellStress hE₂ hE hε₁ hε hσ]

/-- Equivalence with vanishing classical driving force: for two-phase quasistatic states
`εm = σ / E₁ ≤ ε₁m` and `εp = σ / E₂ > ε₂m` with `0 ≤ σ`,
`classicalDrivingForce E₁ E₂ ε₁m ε₂m (σ / E₁) (σ / E₂) = 0 ↔ σ = maxwellStress E₁ E₂ ε₁m ε₂m`. -/
theorem classicalDrivingForce_eq_zero_iff_maxwellStress {E₁ E₂ ε₁m ε₂m σ : ℝ}
    (hE₂ : 0 < E₂) (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m)
    (hσ : 0 ≤ σ) (hm : σ / E₁ ≤ ε₁m) (hp : ε₂m < σ / E₂) :
    classicalDrivingForce E₁ E₂ ε₁m ε₂m (σ / E₁) (σ / E₂) = 0 ↔
      σ = maxwellStress E₁ E₂ ε₁m ε₂m := by
  have hE₁ : 0 < E₁ := hE₂.trans hE
  have hs1 : stressResponse E₁ E₂ ε₁m ε₂m (σ / E₁) = σ := by
    rw [stressResponse_of_le hm]
    field_simp [hE₁.ne']
  have hs2 : stressResponse E₁ E₂ ε₁m ε₂m (σ / E₂) = σ := by
    rw [stressResponse_of_gt hε hp]
    field_simp [hE₂.ne']
  have hid : classicalDrivingForce E₁ E₂ ε₁m ε₂m (σ / E₁) (σ / E₂) =
      (strainEnergy E₁ E₂ ε₁m ε₂m (σ / E₂) - σ * (σ / E₂)) -
        (strainEnergy E₁ E₂ ε₁m ε₂m (σ / E₁) - σ * (σ / E₁)) := by
    rw [classicalDrivingForce_def, hs1, hs2]
    ring
  rw [hid]
  exact maxwellPotentialDiff_eq_zero_iff hE₂ hE hε₁ hε hσ hm hp

/-- Coexistence admissibility of the Maxwell stress: when `0 < E₂ < E₁`, `0 < ε₁m < ε₂m`, and
`E₂ * ε₂m < E₁ * ε₁m`, the Maxwell coexistence strains lie strictly in their respective phase
branches (`maxwellStress / E₁ < ε₁m` and `ε₂m < maxwellStress / E₂`). -/
theorem maxwellStress_two_phase_admissible {E₁ E₂ ε₁m ε₂m : ℝ}
    (hE₂ : 0 < E₂) (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m)
    (hspin : E₂ * ε₂m < E₁ * ε₁m) :
    maxwellStress E₁ E₂ ε₁m ε₂m / E₁ < ε₁m ∧
      ε₂m < maxwellStress E₁ E₂ ε₁m ε₂m / E₂ := by
  have hE₁ : 0 < E₁ := hE₂.trans hE
  have hε₂ : 0 < ε₂m := hε₁.trans hε
  have hM_nonneg : 0 ≤ maxwellStress E₁ E₂ ε₁m ε₂m := (maxwellStress_pos hE₂ hE hε₁ hε).le
  have hM_sq := maxwellStress_sq_eq_mul hE₂ hE hε₁ hε
  refine ⟨?_, ?_⟩
  · rw [← sq_lt_sq₀ (div_nonneg hM_nonneg hE₁.le) hε₁.le, div_pow, hM_sq,
      div_lt_iff₀ (sq_pos_of_pos hE₁)]
    have hmul : E₁ * E₂ * ε₁m * ε₂m < E₁ * E₁ * ε₁m * ε₁m := by
      have h1 : E₂ * ε₂m * (E₁ * ε₁m) < E₁ * ε₁m * (E₁ * ε₁m) :=
        mul_lt_mul_of_pos_right hspin (mul_pos hE₁ hε₁)
      linarith
    linarith
  · rw [← sq_lt_sq₀ hε₂.le (div_nonneg hM_nonneg hE₂.le), div_pow, hM_sq,
      lt_div_iff₀ (sq_pos_of_pos hE₂)]
    have hmul : E₂ * E₂ * ε₂m * ε₂m < E₁ * E₂ * ε₁m * ε₂m := by
      have h1 : E₂ * ε₂m * (E₂ * ε₂m) < E₁ * ε₁m * (E₂ * ε₂m) :=
        mul_lt_mul_of_pos_right hspin (mul_pos hE₂ hε₂)
      linarith
    linarith

/-- Benchmark Maxwell stress and coexistence strains for `(E₁, E₂, ε₁m, ε₂m) = (5, 1, 1, 2)`:
`maxwellStress 5 1 1 2 = √10`, `maxwellStress 5 1 1 2 / 5 = √10 / 5`, and
`maxwellStress 5 1 1 2 / 1 = √10`. -/
theorem maxwellStress_benchmark :
    maxwellStress 5 1 1 2 = Real.sqrt 10 ∧
      maxwellStress 5 1 1 2 / 5 = Real.sqrt 10 / 5 ∧
      maxwellStress 5 1 1 2 / 1 = Real.sqrt 10 := by
  have hM : maxwellStress 5 1 1 2 = Real.sqrt 10 := by
    rw [maxwellStress_def, deltaPsi_eq (by norm_num)]
    norm_num
  exact ⟨hM, by rw [hM], by rw [hM, div_one]⟩

/-! ### Standard Phase-Field Model (SPFM) Maxwell stress correspondence -/

/-- Additive decomposition `w(φ) = w̃(φ) + φ ΔΨ` of the SPFM double-well potential into the
symmetric equal-minima double well `spfmWellEnergy Theta 0` plus linear tilt `φ * dPsi`. -/
theorem spfmWellEnergy_eq_symmetric_add (Theta dPsi φ : ℝ) :
    spfmWellEnergy Theta dPsi φ = spfmWellEnergy Theta 0 φ + φ * dPsi := by
  rw [spfmWellEnergy_def, spfmWellEnergy_def]
  ring

/-- At zero strain (`ε = 0`), the SPFM local free-energy difference between `φ = 1` and `φ = 0`
equals `dPsi`. -/
theorem spfmLocalDensity_zero_strain_sub (Theta dPsi E₁ E₂ l : ℝ) :
    spfmLocalDensity Theta dPsi E₁ E₂ l 0 1 -
      spfmLocalDensity Theta dPsi E₁ E₂ l 0 0 = dPsi := by
  rw [spfmLocalDensity_def, spfmLocalDensity_def, spfmWellEnergy_one, spfmWellEnergy_zero]
  ring

/-- Sharp-interface (`φ = 0, 1` with `E(0) = E₁, E(1) = E₂`) SPFM potential-energy equivalence:
under `E₁ * εm = σ` and `E₂ * εp = σ` (`0 < E₂ < E₁`, `0 < ε₁m < ε₂m`, `0 ≤ σ`), the potential
energy difference between the two phases vanishes iff `σ = maxwellStress E₁ E₂ ε₁m ε₂m`. -/
theorem spfm_sharp_maxwellStress_iff {E₁ E₂ ε₁m ε₂m σ εm εp : ℝ}
    (hE₂ : 0 < E₂) (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m)
    (hσ : 0 ≤ σ) (hσm : E₁ * εm = σ) (hσp : E₂ * εp = σ) :
    ((1 / 2 : ℝ) * E₂ * εp ^ 2 + deltaPsi E₁ E₂ ε₁m ε₂m - σ * εp) -
        ((1 / 2 : ℝ) * E₁ * εm ^ 2 - σ * εm) = 0 ↔
      σ = maxwellStress E₁ E₂ ε₁m ε₂m := by
  have hE₁ : 0 < E₁ := hE₂.trans hE
  have hεm : εm = σ / E₁ := eq_div_of_mul_eq hE₁.ne' (by linarith)
  have hεp : εp = σ / E₂ := eq_div_of_mul_eq hE₂.ne' (by linarith)
  subst εm
  subst εp
  rw [potential_diff_eq_deltaPsi_sub hE₁ hE₂,
    deltaPsi_sub_eq_zero_iff_maxwellStress hE₂ hE hε₁ hε hσ]

private lemma hasDerivAt_spfmLocalDensity_phi_aux (Theta dPsi E₁ E₂ l ε φ : ℝ) :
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

/-- Derivative of the SPFM local energy density with respect to `φ` at `φ = 0`:
`dPsi + (1 / 2) * (E₂ - E₁) * deriv (regHeaviside l) (-1 / 2) * ε ^ 2`. -/
theorem deriv_spfmLocalDensity_phi_zero (Theta dPsi E₁ E₂ l ε : ℝ) :
    deriv (spfmLocalDensity Theta dPsi E₁ E₂ l ε) 0 =
      dPsi + (1 / 2 : ℝ) * (E₂ - E₁) * deriv (regHeaviside l) (-1 / 2) * ε ^ 2 := by
  rw [(hasDerivAt_spfmLocalDensity_phi_aux Theta dPsi E₁ E₂ l ε 0).deriv]
  ring

/-- Finite-`Theta` stress/tilt shift at `φ = 0`: whenever `dPsi ≠ 0`, `φ = 0` is not a critical
point of `spfmLocalDensity Theta dPsi E₁ E₂ l 0` for any finite `Theta`, confirming that the
exact Maxwell stress correspondence holds only in the large-`Theta` sharp-well limit. -/
theorem deriv_spfmLocalDensity_phi_zero_of_ne_zero (Theta E₁ E₂ l : ℝ)
    {dPsi : ℝ} (hdPsi : dPsi ≠ 0) :
    deriv (spfmLocalDensity Theta dPsi E₁ E₂ l 0) 0 ≠ 0 := by
  rw [deriv_spfmLocalDensity_phi_zero]
  simpa using hdPsi

/-- Finite-`Theta` stress/tilt shift at `φ = 1`: whenever `dPsi ≠ 0`, `φ = 1` is not a critical
point of `spfmLocalDensity Theta dPsi E₁ E₂ l 0` for any finite `Theta`. -/
theorem deriv_spfmLocalDensity_phi_one_of_ne_zero (Theta E₁ E₂ l : ℝ)
    {dPsi : ℝ} (hdPsi : dPsi ≠ 0) :
    deriv (spfmLocalDensity Theta dPsi E₁ E₂ l 0) 1 ≠ 0 := by
  rw [(hasDerivAt_spfmLocalDensity_phi_aux Theta dPsi E₁ E₂ l 0 1).deriv]
  simpa using hdPsi

/-! ### Dynamic Phase-Field Model (DPFM) Maxwell stress correspondence -/

/-- Zero-strain DPFM local density converges to `dPsi` as `φ → +∞` when `0 < l`. -/
theorem tendsto_dpfmLocalDensity_zero_atTop {dPsi E₁ E₂ l : ℝ} (hl : 0 < l) :
    Tendsto (fun φ ↦ dpfmLocalDensity dPsi E₁ E₂ l 0 φ) atTop (𝓝 dPsi) := by
  have heq : (fun φ ↦ dpfmLocalDensity dPsi E₁ E₂ l 0 φ) =
      fun φ ↦ regHeaviside l (φ - 1 / 2) * dPsi := by
    ext φ
    rw [dpfmLocalDensity_def]
    ring
  rw [heq]
  have hsub : Tendsto (fun φ : ℝ ↦ φ - 1 / 2) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_id.atTop_add (tendsto_const_nhds (x := -(1 / 2 : ℝ)))
  have hlim : Tendsto (fun φ ↦ regHeaviside l (φ - 1 / 2) * dPsi) atTop (𝓝 (1 * dPsi)) :=
    ((tendsto_regHeaviside_atTop hl).comp hsub).mul_const dPsi
  simpa using hlim

/-- Zero-strain DPFM local density converges to `0` as `φ → -∞` when `0 < l`. -/
theorem tendsto_dpfmLocalDensity_zero_atBot {dPsi E₁ E₂ l : ℝ} (hl : 0 < l) :
    Tendsto (fun φ ↦ dpfmLocalDensity dPsi E₁ E₂ l 0 φ) atBot (𝓝 0) := by
  have heq : (fun φ ↦ dpfmLocalDensity dPsi E₁ E₂ l 0 φ) =
      fun φ ↦ regHeaviside l (φ - 1 / 2) * dPsi := by
    ext φ
    rw [dpfmLocalDensity_def]
    ring
  rw [heq]
  have hsub : Tendsto (fun φ : ℝ ↦ φ - 1 / 2) atBot atBot := by
    simpa [sub_eq_add_neg] using
      tendsto_id.atBot_add (tendsto_const_nhds (x := -(1 / 2 : ℝ)))
  have hlim : Tendsto (fun φ ↦ regHeaviside l (φ - 1 / 2) * dPsi) atBot (𝓝 (0 * dPsi)) :=
    ((tendsto_regHeaviside_atBot hl).comp hsub).mul_const dPsi
  simpa using hlim

/-- For every `0 < l`, the zero-strain DPFM energy difference between `φ₂ → +∞` and `φ₁ → -∞`
equals `dPsi`. -/
theorem tendsto_dpfmLocalDensity_zero_sub {dPsi E₁ E₂ l : ℝ} (hl : 0 < l) :
    Tendsto (fun p : ℝ × ℝ ↦
        dpfmLocalDensity dPsi E₁ E₂ l 0 p.1 - dpfmLocalDensity dPsi E₁ E₂ l 0 p.2)
      (atTop ×ˢ atBot) (𝓝 dPsi) := by
  have h1 : Tendsto (fun p : ℝ × ℝ ↦ dpfmLocalDensity dPsi E₁ E₂ l 0 p.1)
      (atTop ×ˢ atBot) (𝓝 dPsi) :=
    (tendsto_dpfmLocalDensity_zero_atTop hl).comp tendsto_fst
  have h2 : Tendsto (fun p : ℝ × ℝ ↦ dpfmLocalDensity dPsi E₁ E₂ l 0 p.2)
      (atTop ×ˢ atBot) (𝓝 0) :=
    (tendsto_dpfmLocalDensity_zero_atBot hl).comp tendsto_snd
  simpa using h1.sub h2

/-- Sharp-interface limit (`l → 0⁺`) of the DPFM potential energy difference between phase 2
(`1 / 2 < φ₂`) and phase 1 (`φ₁ < 1 / 2`). -/
theorem tendsto_dpfm_potential_diff {dPsi E₁ E₂ σ εm εp φ₁ φ₂ : ℝ}
    (hφ₁ : φ₁ < 1 / 2) (hφ₂ : 1 / 2 < φ₂) :
    Tendsto (fun l ↦
        (dpfmLocalDensity dPsi E₁ E₂ l εp φ₂ - σ * εp) -
          (dpfmLocalDensity dPsi E₁ E₂ l εm φ₁ - σ * εm))
      (𝓝[>] 0)
      (𝓝 (((1 / 2 : ℝ) * E₂ * εp ^ 2 + dPsi - σ * εp) -
        ((1 / 2 : ℝ) * E₁ * εm ^ 2 - σ * εm))) := by
  have heq : (fun l ↦
      (dpfmLocalDensity dPsi E₁ E₂ l εp φ₂ - σ * εp) -
        (dpfmLocalDensity dPsi E₁ E₂ l εm φ₁ - σ * εm)) =
      fun l ↦
        ((1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ₂ * εp ^ 2 +
          regHeaviside l (φ₂ - 1 / 2) * dPsi - σ * εp) -
        ((1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ₁ * εm ^ 2 +
          regHeaviside l (φ₁ - 1 / 2) * dPsi - σ * εm) := by
    ext l
    rw [dpfmLocalDensity_def, dpfmLocalDensity_def]
  rw [heq]
  have hE₂ : Tendsto (fun l ↦ modulatedModulus E₁ E₂ l φ₂) (𝓝[>] 0) (𝓝 E₂) :=
    tendsto_modulatedModulus_of_gt_half hφ₂
  have hE₁ : Tendsto (fun l ↦ modulatedModulus E₁ E₂ l φ₁) (𝓝[>] 0) (𝓝 E₁) :=
    tendsto_modulatedModulus_of_lt_half hφ₁
  have hH₂ : Tendsto (fun l ↦ regHeaviside l (φ₂ - 1 / 2)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_regHeaviside_nhdsWithin_zero_of_pos (sub_pos.mpr hφ₂)
  have hH₁ : Tendsto (fun l ↦ regHeaviside l (φ₁ - 1 / 2)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_regHeaviside_nhdsWithin_zero_of_neg (sub_neg.mpr hφ₁)
  have hterm₂ : Tendsto
      (fun l ↦ (1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ₂ * εp ^ 2 +
        regHeaviside l (φ₂ - 1 / 2) * dPsi - σ * εp)
      (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * E₂ * εp ^ 2 + 1 * dPsi - σ * εp)) :=
    ((((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hE₂).mul_const (εp ^ 2)).add
      (hH₂.mul_const dPsi)).sub_const (σ * εp)
  have hterm₁ : Tendsto
      (fun l ↦ (1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ₁ * εm ^ 2 +
        regHeaviside l (φ₁ - 1 / 2) * dPsi - σ * εm)
      (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * E₁ * εm ^ 2 + 0 * dPsi - σ * εm)) :=
    ((((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hE₁).mul_const (εm ^ 2)).add
      (hH₁.mul_const dPsi)).sub_const (σ * εm)
  simpa using hterm₂.sub hterm₁

/-- Exact DPFM Maxwell stress equivalence: under `E₁ * εm = σ` and `E₂ * εp = σ`
(`0 < E₂ < E₁`, `0 < ε₁m < ε₂m`, `0 ≤ σ`), the sharp-interface potential energy difference
between phase 2 and phase 1 vanishes if and only if `σ = maxwellStress E₁ E₂ ε₁m ε₂m`. -/
theorem dpfm_sharp_maxwellStress_iff {E₁ E₂ ε₁m ε₂m σ εm εp : ℝ}
    (hE₂ : 0 < E₂) (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m)
    (hσ : 0 ≤ σ) (hσm : E₁ * εm = σ) (hσp : E₂ * εp = σ) :
    ((1 / 2 : ℝ) * E₂ * εp ^ 2 + deltaPsi E₁ E₂ ε₁m ε₂m - σ * εp) -
        ((1 / 2 : ℝ) * E₁ * εm ^ 2 - σ * εm) = 0 ↔
      σ = maxwellStress E₁ E₂ ε₁m ε₂m :=
  spfm_sharp_maxwellStress_iff hE₂ hE hε₁ hε hσ hσm hσp

private lemma maxwell_geometric_strain_sq {E₁ E₂ ε₁m ε₂m : ℝ}
    (hE₂ : 0 < E₂) (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m) :
    Real.sqrt (maxwellStress E₁ E₂ ε₁m ε₂m / E₁ * (maxwellStress E₁ E₂ ε₁m ε₂m / E₂)) ^ 2 =
      ε₁m * ε₂m := by
  have hE₁ : 0 < E₁ := hE₂.trans hE
  have hM_nonneg : 0 ≤ maxwellStress E₁ E₂ ε₁m ε₂m := (maxwellStress_pos hE₂ hE hε₁ hε).le
  have hprod_nonneg : 0 ≤ maxwellStress E₁ E₂ ε₁m ε₂m / E₁ *
      (maxwellStress E₁ E₂ ε₁m ε₂m / E₂) :=
    mul_nonneg (div_nonneg hM_nonneg hE₁.le) (div_nonneg hM_nonneg hE₂.le)
  rw [Real.sq_sqrt hprod_nonneg]
  calc
    maxwellStress E₁ E₂ ε₁m ε₂m / E₁ * (maxwellStress E₁ E₂ ε₁m ε₂m / E₂)
        = maxwellStress E₁ E₂ ε₁m ε₂m ^ 2 / (E₁ * E₂) := by ring
    _ = (E₁ * E₂ * ε₁m * ε₂m) / (E₁ * E₂) := by rw [maxwellStress_sq_eq_mul hE₂ hE hε₁ hε]
    _ = ε₁m * ε₂m := by field_simp [hE₁.ne', hE₂.ne']

/-- Stress-independent flatness of DPFM at the Maxwell geometric-mean strain
`ε_g = √((σ_M / E₁) * (σ_M / E₂))`: `deriv (dpfmLocalDensity ...) φ = 0` identically for ALL
`φ : ℝ` and ALL `l : ℝ`. -/
theorem dpfm_maxwell_geometric_strain_flat {E₁ E₂ ε₁m ε₂m : ℝ}
    (hE₂ : 0 < E₂) (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m) (l φ : ℝ) :
    deriv (dpfmLocalDensity (deltaPsi E₁ E₂ ε₁m ε₂m) E₁ E₂ l
      (Real.sqrt (maxwellStress E₁ E₂ ε₁m ε₂m / E₁ * (maxwellStress E₁ E₂ ε₁m ε₂m / E₂)))) φ =
      0 := by
  rw [deriv_dpfmLocalDensity_phi, maxwell_geometric_strain_sq hE₂ hE hε₁ hε, deltaPsi_eq hε.ne]
  ring

/-- At the Maxwell geometric-mean strain `ε_g = √((σ_M / E₁) * (σ_M / E₂))`, the DPFM local
energy density is completely independent of `φ` and `l`. -/
theorem dpfmLocalDensity_maxwell_geometric_strain_const {E₁ E₂ ε₁m ε₂m : ℝ}
    (hE₂ : 0 < E₂) (hE : E₂ < E₁) (hε₁ : 0 < ε₁m) (hε : ε₁m < ε₂m) (l φ : ℝ) :
    dpfmLocalDensity (deltaPsi E₁ E₂ ε₁m ε₂m) E₁ E₂ l
        (Real.sqrt (maxwellStress E₁ E₂ ε₁m ε₂m / E₁ * (maxwellStress E₁ E₂ ε₁m ε₂m / E₂))) φ =
      (1 / 2 : ℝ) * E₁ * (ε₁m * ε₂m) := by
  have hc : (1 / 2 : ℝ) * (E₂ - E₁) *
      Real.sqrt (maxwellStress E₁ E₂ ε₁m ε₂m / E₁ * (maxwellStress E₁ E₂ ε₁m ε₂m / E₂)) ^ 2 +
      deltaPsi E₁ E₂ ε₁m ε₂m = 0 := by
    rw [maxwell_geometric_strain_sq hE₂ hE hε₁ hε, deltaPsi_eq hε.ne]
    ring
  rw [dpfmLocalDensity_const_of_eq_zero hc φ, maxwell_geometric_strain_sq hE₂ hE hε₁ hε]

/-! ### Section 1 model double-well phase-field energy landscape -/

/-- Section 1 model phase-field energy density `W̃(ε, φ) = φ² (1 - φ)² + (1 / 2) (ε - φ)²`
illustrated in Figure ``. -/
@[expose] def modelPFDensity (ε φ : ℝ) : ℝ :=
  φ ^ 2 * (1 - φ) ^ 2 + (1 / 2 : ℝ) * (ε - φ) ^ 2

/-- Definitional formula for `Papers.arxiv_2111_11648.modelPFDensity`. -/
theorem modelPFDensity_def (ε φ : ℝ) :
    modelPFDensity ε φ = φ ^ 2 * (1 - φ) ^ 2 + (1 / 2 : ℝ) * (ε - φ) ^ 2 := rfl

/-- Nonnegativity of `modelPFDensity ε φ` for all `(ε, φ) ∈ ℝ × ℝ`. -/
theorem modelPFDensity_nonneg (ε φ : ℝ) : 0 ≤ modelPFDensity ε φ := by
  rw [modelPFDensity_def]
  positivity

/-- Reflection symmetry `W̃(1 - ε, 1 - φ) = W̃(ε, φ)` of the model energy landscape. -/
theorem modelPFDensity_one_sub (ε φ : ℝ) :
    modelPFDensity (1 - ε) (1 - φ) = modelPFDensity ε φ := by
  rw [modelPFDensity_def, modelPFDensity_def]
  ring

private lemma continuous_modelPFDensity (ε : ℝ) : Continuous (modelPFDensity ε) := by
  rw [show modelPFDensity ε = fun φ ↦ φ ^ 2 * (1 - φ) ^ 2 + (1 / 2 : ℝ) * (ε - φ) ^ 2 from
    funext (modelPFDensity_def ε)]
  fun_prop

private lemma half_sub_sq_le_modelPFDensity (ε φ : ℝ) :
    (1 / 2 : ℝ) * (ε - φ) ^ 2 ≤ modelPFDensity ε φ := by
  rw [modelPFDensity_def]
  have h1 : 0 ≤ φ ^ 2 * (1 - φ) ^ 2 := by positivity
  linarith

private lemma modelPFDensity_gt_of_not_mem_Icc {ε M φ : ℝ} (hM : 0 ≤ M)
    (hmem : φ ∉ Icc (-(|ε| + Real.sqrt (2 * M) + 1)) (|ε| + Real.sqrt (2 * M) + 1)) :
    M < modelPFDensity ε φ := by
  have habs : |ε| + Real.sqrt (2 * M) + 1 < |φ| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hmem
    rcases hmem with hlt | hgt
    · exact lt_abs.mpr (Or.inr (by linarith))
    · exact lt_abs.mpr (Or.inl hgt)
  have hdiff : Real.sqrt (2 * M) < |ε - φ| := by
    have htri : |φ| - |ε| ≤ |ε - φ| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub φ ε
    linarith
  have hsq : 2 * M < (ε - φ) ^ 2 := by
    have h1 : Real.sqrt (2 * M) ^ 2 < |ε - φ| ^ 2 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mpr hdiff
    rwa [Real.sq_sqrt (by linarith), sq_abs] at h1
  have hbound := half_sub_sq_le_modelPFDensity ε φ
  linarith

/-- Coercivity of `modelPFDensity ε`: `modelPFDensity ε φ → +∞` as `|φ| → ∞`. -/
theorem tendsto_modelPFDensity_cocompact (ε : ℝ) :
    Tendsto (modelPFDensity ε) (cocompact ℝ) atTop := by
  rw [tendsto_atTop]
  intro b
  let M : ℝ := max b 0
  let R : ℝ := |ε| + Real.sqrt (2 * M) + 1
  filter_upwards [(isCompact_Icc (a := -R) (b := R)).compl_mem_cocompact] with φ hφ
  exact (le_max_left b 0).trans
    (modelPFDensity_gt_of_not_mem_Icc (le_max_right b 0) hφ).le

/-- Existence of a global minimizer `φ_min` of `modelPFDensity ε` for every strain `ε : ℝ`. -/
theorem exists_minimizer_modelPFDensity (ε : ℝ) :
    ∃ φ_min : ℝ, ∀ φ : ℝ, modelPFDensity ε φ_min ≤ modelPFDensity ε φ := by
  let M : ℝ := modelPFDensity ε 0
  let R : ℝ := |ε| + Real.sqrt (2 * M) + 1
  have hM : 0 ≤ M := modelPFDensity_nonneg ε 0
  have hR_pos : 0 < R := by
    have h1 : 0 ≤ |ε| := abs_nonneg ε
    have h2 : 0 ≤ Real.sqrt (2 * M) := Real.sqrt_nonneg _
    linarith
  have hne : (Icc (-R) R).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨φ_min, _, hφ_min⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuous_modelPFDensity ε).continuousOn
  have h0_mem : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have hmin_le_M : modelPFDensity ε φ_min ≤ M := hφ_min h0_mem
  refine ⟨φ_min, fun φ ↦ ?_⟩
  by_cases hmem : φ ∈ Icc (-R) R
  · exact hφ_min hmem
  · exact hmin_le_M.trans (modelPFDensity_gt_of_not_mem_Icc hM hmem).le

/-- Derivative of `modelPFDensity ε` with respect to `φ`. -/
theorem hasDerivAt_modelPFDensity (ε φ : ℝ) :
    HasDerivAt (modelPFDensity ε) (2 * φ * (1 - φ) * (1 - 2 * φ) - (ε - φ)) φ := by
  rw [show modelPFDensity ε = fun ψ ↦ ψ ^ 2 * (1 - ψ) ^ 2 + (1 / 2 : ℝ) * (ε - ψ) ^ 2 from
    funext (modelPFDensity_def ε)]
  have h1 : HasDerivAt (fun ψ : ℝ ↦ ψ ^ 2) (2 * φ) φ := by
    simpa using hasDerivAt_pow 2 φ
  have h2 : HasDerivAt (fun ψ : ℝ ↦ (1 - ψ) ^ 2) (2 * (1 - φ) * (-1)) φ := by
    have hsub : HasDerivAt (fun ψ : ℝ ↦ 1 - ψ) (-1) φ := by
      simpa using (hasDerivAt_id' φ).const_sub (1 : ℝ)
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * (1 - φ)) (1 - φ) := by
      simpa using hasDerivAt_pow 2 (1 - φ)
    exact hsq.comp φ hsub
  have h3 : HasDerivAt (fun ψ : ℝ ↦ (1 / 2 : ℝ) * (ε - ψ) ^ 2)
      ((1 / 2 : ℝ) * (2 * (ε - φ) * (-1))) φ := by
    have hsub : HasDerivAt (fun ψ : ℝ ↦ ε - ψ) (-1) φ := by
      simpa using (hasDerivAt_id' φ).const_sub ε
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * (ε - φ)) (ε - φ) := by
      simpa using hasDerivAt_pow 2 (ε - φ)
    exact (hsq.comp φ hsub).const_mul (1 / 2 : ℝ)
  convert (h1.mul h2).add h3 using 1
  ring

/-- Stationarity condition `2 φ_min (1 - φ_min) (1 - 2 φ_min) - (ε - φ_min) = 0` at every global
minimizer `φ_min` of `modelPFDensity ε`. -/
theorem isMin_modelPFDensity_deriv_eq_zero {ε φ_min : ℝ}
    (hmin : ∀ φ : ℝ, modelPFDensity ε φ_min ≤ modelPFDensity ε φ) :
    2 * φ_min * (1 - φ_min) * (1 - 2 * φ_min) - (ε - φ_min) = 0 := by
  have hloc : IsLocalMin (modelPFDensity ε) φ_min := Filter.Eventually.of_forall hmin
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_modelPFDensity ε φ_min)

/-- Existence of a stationary global minimizer `φ_min` of `modelPFDensity ε` for every `ε : ℝ`. -/
theorem exists_minimizer_modelPFDensity_stationary (ε : ℝ) :
    ∃ φ_min : ℝ,
      (∀ φ : ℝ, modelPFDensity ε φ_min ≤ modelPFDensity ε φ) ∧
      2 * φ_min * (1 - φ_min) * (1 - 2 * φ_min) - (ε - φ_min) = 0 := by
  obtain ⟨φ_min, hmin⟩ := exists_minimizer_modelPFDensity ε
  exact ⟨φ_min, hmin, isMin_modelPFDensity_deriv_eq_zero hmin⟩

/-- Exact global minima of `modelPFDensity`: `modelPFDensity ε φ = 0` if and only if
`(ε, φ) = (0, 0)` or `(ε, φ) = (1, 1)`. -/
theorem modelPFDensity_eq_zero_iff (ε φ : ℝ) :
    modelPFDensity ε φ = 0 ↔ (ε = 0 ∧ φ = 0) ∨ (ε = 1 ∧ φ = 1) := by
  rw [modelPFDensity_def]
  have h1 : 0 ≤ φ ^ 2 * (1 - φ) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * (ε - φ) ^ 2 := by positivity
  constructor
  · intro hsum
    have hz1 : φ ^ 2 * (1 - φ) ^ 2 = 0 := by linarith
    have hz2 : (1 / 2 : ℝ) * (ε - φ) ^ 2 = 0 := by linarith
    have hεφ : ε = φ := by
      have hsq : (ε - φ) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rcases mul_eq_zero.mp hz1 with h0 | h1'
    · have hφ0 : φ = 0 := sq_eq_zero_iff.mp h0
      exact Or.inl ⟨hεφ.trans hφ0, hφ0⟩
    · have hφ1 : φ = 1 := (sub_eq_zero.mp (sq_eq_zero_iff.mp h1')).symm
      exact Or.inr ⟨hεφ.trans hφ1, hφ1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- Exact midpoint barrier height `W(1 / 2) = 1 / 16` in
Figure ``: `1 / 16 ≤ modelPFDensity (1 / 2) φ` for all `φ : ℝ`,
with equality at `φ = 1 / 2`. -/
theorem modelPFDensity_half_ge (φ : ℝ) :
    1 / 16 ≤ modelPFDensity (1 / 2) φ ∧
      modelPFDensity (1 / 2) (1 / 2) = 1 / 16 := by
  refine ⟨?_, ?_⟩
  · rw [modelPFDensity_def]
    have hid : φ ^ 2 * (1 - φ) ^ 2 + (1 / 2 : ℝ) * (1 / 2 - φ) ^ 2 =
        1 / 16 + (φ - 1 / 2) ^ 4 := by ring
    rw [hid]
    have h4 : 0 ≤ (φ - 1 / 2) ^ 4 := by positivity
    linarith
  · rw [modelPFDensity_def]
    ring

end Papers.arxiv_2111_11648
