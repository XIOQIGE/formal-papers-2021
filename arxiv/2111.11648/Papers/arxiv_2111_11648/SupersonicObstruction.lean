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

public import Papers.arxiv_2111_11648.PhaseFieldModels

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Large-Strain Energy Inversion and Unregularized Supersonic Obstruction

Formalization of Section `` ("Unphysical Features of Existing
Phase-Field Models") of `arXiv:2111.11648` (`manuscript.tex`),
covering:

1. **Large-strain energy landscape inversion (Subsection 5.1)**: strict antitonicity of the
   modulated modulus `modulatedModulus`, sharp quadratic crossover `phase2_energy_lt_phase1_iff`
   for both positive and large negative strains regardless of the sign or value of `ΔΨ`, finite-`l`
   inversion for the standard phase-field model (`spfmLocalDensity_lt_iff_of_lt`,
   `spfmLocalDensity_one_lt_zero_iff`, `spfmLocalDensity_lt_of_lt`) and the dynamic phase-field
   model (`dpfmLocalDensity_strictAnti_of_large_strain`,
   `exists_abs_strain_dpfmLocalDensity_strictAnti`, and the energy-minimizing phase branches on
   `[0, 1]`).
2. **Pathological constant-phase strain-jump acoustic wave (Subsection 5.1)**: any `C^2` profile
   propagating at the phase-`φ₀` sonic speed with constant phase `φ(x, t) = φ₀` solves the DPFM
   system with `∂_t φ = 0` (`isDPFMSolution_const_phi_wave`, `isDPFMLinearSolution_const_phi_wave`),
   instantiated on the `C^∞` benchmark kink `u(x, t) = 2 log(cosh(x - c_eff t))` transitioning
   between far-field strains `±2` entirely within phase 2 (`dpfm_phase2_strain_jump_wave_witness`).
3. **Unregularized supersonic traveling-wave obstruction (Subsection 5.2)**: the traveling-wave
   momentum equation `IsUnregularizedPFMomentumTW` and its first integral
   `IsUnregularizedPFFirstIntegral`, direct links to `IsSPFMSolution` and `IsDPFMSolution`,
   existence of a sonic crossing `E(Φ(x*)) = ρ sdot²` by intermediate-value and small-scale
   arguments (`exists_sonic_crossing_of_continuous`, `exists_sonic_crossing_of_tendsto`,
   `exists_small_scale_sonic_crossing`), the singularity-versus-triviality dichotomy at a sonic
   crossing (integration constant vanishing, strain blowup `|ε| → ∞` when `C ≠ 0`, and global
   constancy of `U` when `U ∈ C^1` and `Φ` is strictly monotone), nonexistence of nontrivial
   supersonic SPFM/DPFM traveling waves, subsonic nonsingularity contrast, and benchmark checks
   at `(E₁, E₂, ε₁m, ε₂m, ρ) = (5, 1, 1, 2, 1)` for `sdot ∈ {2, √3, 1 / 2}`.

## Main declarations

* `Papers.arxiv_2111_11648.modulatedModulus_strictAnti`,
  `Papers.arxiv_2111_11648.phase2_energy_lt_phase1_iff`,
  `Papers.arxiv_2111_11648.exists_abs_strain_phase2_lt_phase1`.
* `Papers.arxiv_2111_11648.spfmLocalDensity_lt_iff_of_lt`,
  `Papers.arxiv_2111_11648.spfmLocalDensity_one_lt_zero_iff`,
  `Papers.arxiv_2111_11648.spfmLocalDensity_lt_of_lt`.
* `Papers.arxiv_2111_11648.dpfmLocalDensity_strictAnti_of_large_strain`,
  `Papers.arxiv_2111_11648.exists_abs_strain_dpfmLocalDensity_strictAnti`,
  `Papers.arxiv_2111_11648.dpfmLocalDensity_strictMonoOn_Icc_of_small_strain`,
  `Papers.arxiv_2111_11648.dpfmLocalDensity_strictAntiOn_Icc_of_large_strain`,
  `Papers.arxiv_2111_11648.dpfmLocalDensity_min_zero_of_small_strain`,
  `Papers.arxiv_2111_11648.dpfmLocalDensity_min_one_of_large_strain`.
* `Papers.arxiv_2111_11648.isDPFMSolution_const_phi_wave`,
  `Papers.arxiv_2111_11648.isDPFMLinearSolution_const_phi_wave`,
  `Papers.arxiv_2111_11648.dpfm_phase2_strain_jump_wave_witness`.
* `Papers.arxiv_2111_11648.IsUnregularizedPFMomentumTW`,
  `Papers.arxiv_2111_11648.isUnregularizedPFMomentumTW_def`,
  `Papers.arxiv_2111_11648.IsUnregularizedPFFirstIntegral`,
  `Papers.arxiv_2111_11648.isUnregularizedPFFirstIntegral_def`,
  `Papers.arxiv_2111_11648.unregularizedPFMomentum_tw_iff`,
  `Papers.arxiv_2111_11648.isSPFMSolution_imp_momentumTW`,
  `Papers.arxiv_2111_11648.isDPFMSolution_imp_momentumTW`,
  `Papers.arxiv_2111_11648.isUnregularizedPFMomentumTW_iff_exists_firstIntegral`.
* `Papers.arxiv_2111_11648.exists_sonic_crossing_of_continuous`,
  `Papers.arxiv_2111_11648.exists_sonic_crossing_of_tendsto`,
  `Papers.arxiv_2111_11648.exists_small_scale_sonic_crossing`,
  `Papers.arxiv_2111_11648.unregularizedPF_const_eq_zero_of_sonic`,
  `Papers.arxiv_2111_11648.unregularizedPF_no_nonzero_const_supersonic_tw`,
  `Papers.arxiv_2111_11648.tendsto_abs_strain_at_sonic_crossing`,
  `Papers.arxiv_2111_11648.tendsto_abs_deriv_at_sonic_crossing`,
  `Papers.arxiv_2111_11648.deriv_eq_zero_of_firstIntegral_zero`,
  `Papers.arxiv_2111_11648.deriv_eq_zero_ne_sonic_of_strictMono`,
  `Papers.arxiv_2111_11648.unregularizedPF_const_of_C1_strictMono_sonic`,
  `Papers.arxiv_2111_11648.unregularizedPF_no_nontrivial_tw_of_sonic`,
  `Papers.arxiv_2111_11648.unregularizedPF_no_nontrivial_supersonic_tw`,
  `Papers.arxiv_2111_11648.unregularizedPF_no_nontrivial_small_scale_supersonic_tw`,
  `Papers.arxiv_2111_11648.spfm_no_nontrivial_supersonic_tw`,
  `Papers.arxiv_2111_11648.dpfm_no_nontrivial_supersonic_tw`,
  `Papers.arxiv_2111_11648.spfm_no_nontrivial_small_scale_supersonic_tw`,
  `Papers.arxiv_2111_11648.dpfm_no_nontrivial_small_scale_supersonic_tw`.
* `Papers.arxiv_2111_11648.subsonic_lt_modulatedModulus`,
  `Papers.arxiv_2111_11648.subsonic_modulatedModulus_sub_ne_zero`,
  `Papers.arxiv_2111_11648.supersonic_benchmark_two`,
  `Papers.arxiv_2111_11648.supersonic_benchmark_sqrt_three`,
  `Papers.arxiv_2111_11648.subsonic_benchmark_half`.

## Source correspondence

In `manuscript.tex`:
- Section ``:
  - Subsection `Energy Landscape at Large Strains`: `modulatedModulus_strictAnti`,
    `phase2_energy_lt_phase1_iff`, `spfmLocalDensity_lt_iff_of_lt`,
    `dpfmLocalDensity_strictAnti_of_large_strain`, `isDPFMLinearSolution_const_phi_wave`,
    `dpfm_phase2_strain_jump_wave_witness`.
  - Subsection ``:
    `IsUnregularizedPFMomentumTW`, `IsUnregularizedPFFirstIntegral`,
    `isUnregularizedPFMomentumTW_iff_exists_firstIntegral`, `exists_sonic_crossing_of_tendsto`,
    `exists_small_scale_sonic_crossing`, `tendsto_abs_strain_at_sonic_crossing`,
    `unregularizedPF_const_of_C1_strictMono_sonic`, `spfm_no_nontrivial_supersonic_tw`,
    `dpfm_no_nontrivial_supersonic_tw`, `subsonic_modulatedModulus_sub_ne_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2111_11648

/-! ### Large-strain energy landscape inversion -/

private lemma exists_sq_gt (c : ℝ) : ∃ M > 0, ∀ ε : ℝ, M < |ε| → c < ε ^ 2 := by
  refine ⟨Real.sqrt (max c 0) + 1, by positivity, fun ε hε ↦ ?_⟩
  have h1 : c ≤ Real.sqrt (max c 0) ^ 2 := by
    rw [Real.sq_sqrt (le_max_right c 0)]
    exact le_max_left c 0
  have h2 : Real.sqrt (max c 0) ^ 2 < (Real.sqrt (max c 0) + 1) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (max c 0) := Real.sqrt_nonneg _
    nlinarith
  have h3 : (Real.sqrt (max c 0) + 1) ^ 2 < ε ^ 2 := by
    have hM : 0 ≤ Real.sqrt (max c 0) + 1 := by positivity
    rw [← sq_abs ε]
    exact sq_lt_sq' (by linarith) hε
  linarith

private lemma hasDerivAt_dpfmLocalDensity_eps_local (dPsi E₁ E₂ l ε φ : ℝ) :
    HasDerivAt (fun e ↦ dpfmLocalDensity dPsi E₁ E₂ l e φ)
      (modulatedModulus E₁ E₂ l φ * ε) ε := by
  have heq : (fun e ↦ dpfmLocalDensity dPsi E₁ E₂ l e φ) =
      fun e ↦ (1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ * e ^ 2 +
        regHeaviside l (φ - 1 / 2) * dPsi :=
    funext fun e ↦ dpfmLocalDensity_def dPsi E₁ E₂ l e φ
  rw [heq]
  have hpow : HasDerivAt (fun e : ℝ ↦ e ^ 2) (2 * ε) ε := by
    simpa using hasDerivAt_pow 2 ε
  convert (hpow.const_mul ((1 / 2 : ℝ) * modulatedModulus E₁ E₂ l φ)).add_const
    (regHeaviside l (φ - 1 / 2) * dPsi) using 1
  ring

/-- For `0 < l` and `E₂ < E₁`, `modulatedModulus E₁ E₂ l` is strictly decreasing on `ℝ`. -/
theorem modulatedModulus_strictAnti {E₁ E₂ l : ℝ} (hl : 0 < l) (hE : E₂ < E₁) :
    StrictAnti (modulatedModulus E₁ E₂ l) := by
  intro φ₁ φ₂ hφ
  rw [modulatedModulus_def, modulatedModulus_def]
  have hH : regHeaviside l (φ₁ - 1 / 2) < regHeaviside l (φ₂ - 1 / 2) :=
    regHeaviside_strictMono hl (sub_lt_sub_right hφ (1 / 2))
  nlinarith

/-- Sharp quadratic crossover between the pure phase-2 and phase-1 elastic energy densities,
irrespective of the value or sign of `dPsi`:
`(1 / 2) E₂ ε² + dPsi < (1 / 2) E₁ ε² ↔ 2 dPsi / (E₁ - E₂) < ε²` when `E₂ < E₁`. -/
theorem phase2_energy_lt_phase1_iff {dPsi E₁ E₂ ε : ℝ} (hE : E₂ < E₁) :
    (1 / 2 : ℝ) * E₂ * ε ^ 2 + dPsi < (1 / 2 : ℝ) * E₁ * ε ^ 2 ↔
      2 * dPsi / (E₁ - E₂) < ε ^ 2 := by
  have hpos : 0 < E₁ - E₂ := sub_pos.mpr hE
  rw [div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Regardless of the value or sign of `dPsi`, whenever `E₂ < E₁`, phase 2 has strictly lower
elastic energy than phase 1 for all strains `ε` of sufficiently large magnitude (both positive
and negative). -/
theorem exists_abs_strain_phase2_lt_phase1 (dPsi : ℝ) {E₁ E₂ : ℝ} (hE : E₂ < E₁) :
    ∃ M > 0, ∀ ε : ℝ, M < |ε| →
      (1 / 2 : ℝ) * E₂ * ε ^ 2 + dPsi < (1 / 2 : ℝ) * E₁ * ε ^ 2 := by
  obtain ⟨M, hM, hgt⟩ := exists_sq_gt (2 * dPsi / (E₁ - E₂))
  exact ⟨M, hM, fun ε hε ↦ (phase2_energy_lt_phase1_iff hE).mpr (hgt ε hε)⟩

/-- Sharp quadratic crossover for the finite-`l` SPFM local energy density at any two phase
values `φ₁ < φ₂` when `0 < l` and `E₂ < E₁`. -/
theorem spfmLocalDensity_lt_iff_of_lt {Theta dPsi E₁ E₂ l ε φ₁ φ₂ : ℝ}
    (hl : 0 < l) (hE : E₂ < E₁) (hφ : φ₁ < φ₂) :
    spfmLocalDensity Theta dPsi E₁ E₂ l ε φ₂ < spfmLocalDensity Theta dPsi E₁ E₂ l ε φ₁ ↔
      2 * (spfmWellEnergy Theta dPsi φ₂ - spfmWellEnergy Theta dPsi φ₁) /
        (modulatedModulus E₁ E₂ l φ₁ - modulatedModulus E₁ E₂ l φ₂) < ε ^ 2 := by
  have hmod : modulatedModulus E₁ E₂ l φ₂ < modulatedModulus E₁ E₂ l φ₁ :=
    modulatedModulus_strictAnti hl hE hφ
  have hpos : 0 < modulatedModulus E₁ E₂ l φ₁ - modulatedModulus E₁ E₂ l φ₂ := sub_pos.mpr hmod
  rw [spfmLocalDensity_def, spfmLocalDensity_def, div_lt_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- Sharp quadratic crossover between `φ = 1` and `φ = 0` in the finite-`l` SPFM local energy
density when `0 < l` and `E₂ < E₁`. -/
theorem spfmLocalDensity_one_lt_zero_iff {Theta dPsi E₁ E₂ l ε : ℝ}
    (hl : 0 < l) (hE : E₂ < E₁) :
    spfmLocalDensity Theta dPsi E₁ E₂ l ε 1 < spfmLocalDensity Theta dPsi E₁ E₂ l ε 0 ↔
      2 * dPsi / (modulatedModulus E₁ E₂ l 0 - modulatedModulus E₁ E₂ l 1) < ε ^ 2 := by
  have h := spfmLocalDensity_lt_iff_of_lt (Theta := Theta) (dPsi := dPsi) (ε := ε)
    hl hE zero_lt_one
  rwa [spfmWellEnergy_one, spfmWellEnergy_zero, sub_zero] at h

/-- For any `Theta`, `dPsi`, `0 < l`, `E₂ < E₁`, and `φ₁ < φ₂`, all strains `ε` of sufficiently
large magnitude invert the SPFM local energy density in favor of `φ₂`. -/
theorem spfmLocalDensity_lt_of_lt (Theta dPsi : ℝ) {E₁ E₂ l φ₁ φ₂ : ℝ}
    (hl : 0 < l) (hE : E₂ < E₁) (hφ : φ₁ < φ₂) :
    ∃ M > 0, ∀ ε : ℝ, M < |ε| →
      spfmLocalDensity Theta dPsi E₁ E₂ l ε φ₂ < spfmLocalDensity Theta dPsi E₁ E₂ l ε φ₁ := by
  obtain ⟨M, hM, hgt⟩ := exists_sq_gt
    (2 * (spfmWellEnergy Theta dPsi φ₂ - spfmWellEnergy Theta dPsi φ₁) /
      (modulatedModulus E₁ E₂ l φ₁ - modulatedModulus E₁ E₂ l φ₂))
  exact ⟨M, hM, fun ε hε ↦ (spfmLocalDensity_lt_iff_of_lt hl hE hφ).mpr (hgt ε hε)⟩

/-- For `0 < l`, `E₂ < E₁`, and `2 dPsi / (E₁ - E₂) < ε²`, `dpfmLocalDensity` is strictly
decreasing in `φ` on all of `ℝ`. -/
theorem dpfmLocalDensity_strictAnti_of_large_strain {dPsi E₁ E₂ l ε : ℝ}
    (hl : 0 < l) (hE : E₂ < E₁) (hε : 2 * dPsi / (E₁ - E₂) < ε ^ 2) :
    StrictAnti (dpfmLocalDensity dPsi E₁ E₂ l ε) := by
  have hlt := (phase2_energy_lt_phase1_iff hE).mpr hε
  exact strictAnti_dpfmLocalDensity_of_neg hl (by linarith)

/-- For any `dPsi : ℝ`, `0 < l`, and `E₂ < E₁`, all strains `ε` of sufficiently large magnitude
(positive or negative) render `dpfmLocalDensity` globally strictly decreasing in `φ`. -/
theorem exists_abs_strain_dpfmLocalDensity_strictAnti (dPsi : ℝ) {E₁ E₂ l : ℝ}
    (hl : 0 < l) (hE : E₂ < E₁) :
    ∃ M > 0, ∀ ε : ℝ, M < |ε| → StrictAnti (dpfmLocalDensity dPsi E₁ E₂ l ε) := by
  obtain ⟨M, hM, hgt⟩ := exists_sq_gt (2 * dPsi / (E₁ - E₂))
  exact ⟨M, hM, fun ε hε ↦ dpfmLocalDensity_strictAnti_of_large_strain hl hE (hgt ε hε)⟩

/-- Below the crossover (`ε² < 2 dPsi / (E₁ - E₂)`), `dpfmLocalDensity` is strictly increasing
on `[0, 1]` when `0 < l` and `E₂ < E₁`. -/
theorem dpfmLocalDensity_strictMonoOn_Icc_of_small_strain {dPsi E₁ E₂ l ε : ℝ}
    (hl : 0 < l) (hE : E₂ < E₁) (hε : ε ^ 2 < 2 * dPsi / (E₁ - E₂)) :
    StrictMonoOn (dpfmLocalDensity dPsi E₁ E₂ l ε) (Icc 0 1) := by
  have hpos : 0 < E₁ - E₂ := sub_pos.mpr hE
  rw [lt_div_iff₀ hpos] at hε
  exact (strictMono_dpfmLocalDensity_of_pos hl (by linarith)).strictMonoOn (Icc 0 1)

/-- Above the crossover (`2 dPsi / (E₁ - E₂) < ε²`), `dpfmLocalDensity` is strictly decreasing
on `[0, 1]` when `0 < l` and `E₂ < E₁`. -/
theorem dpfmLocalDensity_strictAntiOn_Icc_of_large_strain {dPsi E₁ E₂ l ε : ℝ}
    (hl : 0 < l) (hE : E₂ < E₁) (hε : 2 * dPsi / (E₁ - E₂) < ε ^ 2) :
    StrictAntiOn (dpfmLocalDensity dPsi E₁ E₂ l ε) (Icc 0 1) :=
  (dpfmLocalDensity_strictAnti_of_large_strain hl hE hε).strictAntiOn (Icc 0 1)

/-- Below the crossover (`ε² < 2 dPsi / (E₁ - E₂)`), the energy-minimizing phase on `[0, 1]` is
uniquely `φ = 0`, with stress derivative `modulatedModulus E₁ E₂ l 0 * ε`. -/
theorem dpfmLocalDensity_min_zero_of_small_strain {dPsi E₁ E₂ l ε : ℝ}
    (hl : 0 < l) (hE : E₂ < E₁) (hε : ε ^ 2 < 2 * dPsi / (E₁ - E₂)) :
    (∀ φ ∈ Icc (0 : ℝ) 1,
      dpfmLocalDensity dPsi E₁ E₂ l ε 0 ≤ dpfmLocalDensity dPsi E₁ E₂ l ε φ) ∧
    (∀ φ ∈ Icc (0 : ℝ) 1, φ ≠ 0 →
      dpfmLocalDensity dPsi E₁ E₂ l ε 0 < dpfmLocalDensity dPsi E₁ E₂ l ε φ) ∧
    HasDerivAt (fun e ↦ dpfmLocalDensity dPsi E₁ E₂ l e 0)
      (modulatedModulus E₁ E₂ l 0 * ε) ε := by
  have hmono := dpfmLocalDensity_strictMonoOn_Icc_of_small_strain hl hE hε
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ hne ↦ ?_, hasDerivAt_dpfmLocalDensity_eps_local dPsi E₁ E₂ l ε 0⟩
  · rcases eq_or_lt_of_le hφ.1 with rfl | hpos
    · exact le_rfl
    · exact (hmono h0 hφ hpos).le
  · exact hmono h0 hφ (lt_of_le_of_ne hφ.1 hne.symm)

/-- Above the crossover (`2 dPsi / (E₁ - E₂) < ε²`), the energy-minimizing phase on `[0, 1]` is
uniquely `φ = 1`, with stress derivative `modulatedModulus E₁ E₂ l 1 * ε`. -/
theorem dpfmLocalDensity_min_one_of_large_strain {dPsi E₁ E₂ l ε : ℝ}
    (hl : 0 < l) (hE : E₂ < E₁) (hε : 2 * dPsi / (E₁ - E₂) < ε ^ 2) :
    (∀ φ ∈ Icc (0 : ℝ) 1,
      dpfmLocalDensity dPsi E₁ E₂ l ε 1 ≤ dpfmLocalDensity dPsi E₁ E₂ l ε φ) ∧
    (∀ φ ∈ Icc (0 : ℝ) 1, φ ≠ 1 →
      dpfmLocalDensity dPsi E₁ E₂ l ε 1 < dpfmLocalDensity dPsi E₁ E₂ l ε φ) ∧
    HasDerivAt (fun e ↦ dpfmLocalDensity dPsi E₁ E₂ l e 1)
      (modulatedModulus E₁ E₂ l 1 * ε) ε := by
  have hanti := dpfmLocalDensity_strictAntiOn_Icc_of_large_strain hl hE hε
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ hne ↦ ?_, hasDerivAt_dpfmLocalDensity_eps_local dPsi E₁ E₂ l ε 1⟩
  · rcases eq_or_lt_of_le hφ.2 with rfl | hlt
    · exact le_rfl
    · exact (hanti hφ h1 hlt).le
  · exact hanti hφ h1 (lt_of_le_of_ne hφ.2 hne)

/-! ### Pathological constant-phase acoustic wave in DPFM -/

private lemma deriv_sub_mul_time {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x sdot t : ℝ) :
    deriv (fun τ ↦ f (x - sdot * τ)) t = -sdot * deriv f (x - sdot * t) := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ x - sdot * τ) (-sdot) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul sdot).const_sub x
  have hd := (hf (x - sdot * t)).hasDerivAt.comp t hlin
  simpa [Function.comp_def, mul_comm] using hd.deriv

private lemma deriv2_sub_mul_time {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x sdot t : ℝ) :
    deriv^[2] (fun τ ↦ f (x - sdot * τ)) t = sdot ^ 2 * deriv^[2] f (x - sdot * t) := by
  have hf0 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hf1 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  change deriv (deriv (fun τ ↦ f (x - sdot * τ))) t = sdot ^ 2 * deriv^[2] f (x - sdot * t)
  rw [show deriv (fun τ ↦ f (x - sdot * τ)) = fun τ ↦ -sdot * deriv f (x - sdot * τ) from
    funext (deriv_sub_mul_time hf0 x sdot)]
  have hlin : HasDerivAt (fun τ : ℝ ↦ x - sdot * τ) (-sdot) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul sdot).const_sub x
  have hd := ((hf1 (x - sdot * t)).hasDerivAt.comp t hlin).const_mul (-sdot)
  have hd' : deriv (fun τ ↦ -sdot * deriv f (x - sdot * τ)) t =
      -sdot * (deriv (deriv f) (x - sdot * t) * -sdot) := by
    simpa [Function.comp_def] using hd.deriv
  rw [hd']
  change -sdot * (deriv^[2] f (x - sdot * t) * -sdot) = sdot ^ 2 * deriv^[2] f (x - sdot * t)
  ring

/-- Any `C^2` displacement profile `U` propagating at the phase-`φ₀` sonic speed
`c_eff = sonicSpeed (modulatedModulus E₁ E₂ l φ₀) rho` with constant phase `φ(x, t) = φ₀` solves
the DPFM system whenever `G ε φ₀ = 0`, with `∂_t φ = 0` everywhere. -/
theorem isDPFMSolution_const_phi_wave {rho : ℝ} {vHat : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {alpha dPsi E₁ E₂ l φ₀ : ℝ} {U : ℝ → ℝ}
    (hρ : 0 < rho) (hE : 0 ≤ modulatedModulus E₁ E₂ l φ₀) (hU : ContDiff ℝ 2 U)
    (hG : ∀ ε, G ε φ₀ = 0) (x t : ℝ) :
    let c_eff : ℝ := sonicSpeed (modulatedModulus E₁ E₂ l φ₀) rho
    IsDPFMSolution rho vHat G alpha dPsi E₁ E₂ l
        (fun y τ ↦ U (y - c_eff * τ)) (fun _ _ ↦ φ₀) x t ∧
      deriv (fun τ ↦ (fun _ _ : ℝ ↦ φ₀) x τ) t = 0 := by
  intro c_eff
  have hphit : deriv (fun _ : ℝ ↦ φ₀) t = 0 := deriv_const t φ₀
  refine ⟨?_, hphit⟩
  rw [isDPFMSolution_def]
  have hU1 : Differentiable ℝ (deriv U) := hU.differentiable_deriv_two
  have hdx : ∀ y, deriv (fun z ↦ U (z - c_eff * t)) y = deriv U (y - c_eff * t) :=
    fun y ↦ deriv_comp_sub_const U (c_eff * t) y
  have hstress : (fun y ↦ pfStress E₁ E₂ l (fun z ↦ U (z - c_eff * t)) (fun _ ↦ φ₀) y) =
      fun y ↦ modulatedModulus E₁ E₂ l φ₀ * deriv U (y - c_eff * t) :=
    funext fun y ↦ by rw [pfStress_def, hdx y]
  have hσx : deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ U (z - c_eff * t)) (fun _ ↦ φ₀) y) x =
      modulatedModulus E₁ E₂ l φ₀ * deriv^[2] U (x - c_eff * t) := by
    rw [hstress]
    have hd := ((hU1 (x - c_eff * t)).hasDerivAt.comp x
      ((hasDerivAt_id x).sub_const _)).const_mul (modulatedModulus E₁ E₂ l φ₀)
    simpa [Function.comp_def] using hd.deriv
  have hutt := deriv2_sub_mul_time hU x c_eff t
  have hcsq : c_eff ^ 2 = modulatedModulus E₁ E₂ l φ₀ / rho := sonicSpeed_sq hE hρ
  have hmom : rho * deriv^[2] (fun τ ↦ U (x - c_eff * τ)) t =
      deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ U (z - c_eff * t)) (fun _ ↦ φ₀) y) x := by
    rw [hutt, hσx, hcsq, ← mul_assoc, mul_div_cancel₀ _ hρ.ne']
  refine ⟨hmom, ?_⟩
  rw [hphit, deriv_const x φ₀, abs_zero, zero_mul, zero_add, hdx x, hG]

/-- Specialization of `isDPFMSolution_const_phi_wave` to linear kinetics `vHat(f, σ, ε) = κ f`
and `G ≡ 0`. -/
theorem isDPFMLinearSolution_const_phi_wave {rho kappa alpha dPsi E₁ E₂ l φ₀ : ℝ}
    {U : ℝ → ℝ} (hρ : 0 < rho) (hE : 0 ≤ modulatedModulus E₁ E₂ l φ₀)
    (hU : ContDiff ℝ 2 U) (x t : ℝ) :
    let c_eff : ℝ := sonicSpeed (modulatedModulus E₁ E₂ l φ₀) rho
    IsDPFMLinearSolution rho kappa alpha dPsi E₁ E₂ l
        (fun y τ ↦ U (y - c_eff * τ)) (fun _ _ ↦ φ₀) x t ∧
      deriv (fun τ ↦ (fun _ _ : ℝ ↦ φ₀) x τ) t = 0 := by
  intro c_eff
  have h := isDPFMSolution_const_phi_wave (vHat := fun f _ _ ↦ kappa * f)
    (G := fun _ _ ↦ 0) (alpha := alpha) (dPsi := dPsi) hρ hE hU (fun _ ↦ rfl) x t
  simpa only [isDPFMLinearSolution_def] using h

private lemma contDiff_log_cosh_double :
    ContDiff ℝ ⊤ (fun z : ℝ ↦ 2 * Real.log (Real.cosh z)) :=
  contDiff_const.mul (Real.contDiff_cosh.log fun z ↦ (Real.cosh_pos z).ne')

/-- Non-vacuity `C^∞` witness of the DPFM large-strain pathology at `(E₁, E₂, ε₁m, ε₂m, ρ) =
(5, 1, 1, 2, 1)` and `0 < l`: the acoustic wave `u(x, t) = 2 log(cosh(x - c_eff t))` with constant
phase `φ ≡ 1` solves the linear DPFM PDEs everywhere with `∂_t φ = 0`, bridges far-field strains
`-2` and `+2` across which phase 2 is strictly preferred energetically at both ends. -/
theorem dpfm_phase2_strain_jump_wave_witness {kappa alpha l : ℝ} (hl : 0 < l) :
    let c_eff : ℝ := sonicSpeed (modulatedModulus 5 1 l 1) 1
    let U : ℝ → ℝ := fun z ↦ 2 * Real.log (Real.cosh z)
    let u : ℝ → ℝ → ℝ := fun y τ ↦ U (y - c_eff * τ)
    let phi : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    ContDiff ℝ ⊤ U ∧
      (∀ x t, IsDPFMLinearSolution 1 kappa alpha (deltaPsi 5 1 1 2) 5 1 l u phi x t) ∧
      (∀ x t, deriv (fun τ ↦ phi x τ) t = 0) ∧
      (∀ t, Tendsto (fun x ↦ deriv (fun y ↦ u y t) x) atTop (𝓝 2)) ∧
      (∀ t, Tendsto (fun x ↦ deriv (fun y ↦ u y t) x) atBot (𝓝 (-2))) ∧
      (∀ x t, -2 < deriv (fun y ↦ u y t) x ∧ deriv (fun y ↦ u y t) x < 2) ∧
      ((1 / 2 : ℝ) * 1 * 2 ^ 2 + deltaPsi 5 1 1 2 < (1 / 2 : ℝ) * 5 * 2 ^ 2 ∧
        (1 / 2 : ℝ) * 1 * (-2) ^ 2 + deltaPsi 5 1 1 2 < (1 / 2 : ℝ) * 5 * (-2) ^ 2) ∧
      (StrictAnti (dpfmLocalDensity (deltaPsi 5 1 1 2) 5 1 l 2) ∧
        StrictAnti (dpfmLocalDensity (deltaPsi 5 1 1 2) 5 1 l (-2))) ∧
      (∀ t, (∀ᶠ x in atTop,
          StrictAnti (dpfmLocalDensity (deltaPsi 5 1 1 2) 5 1 l (deriv (fun y ↦ u y t) x))) ∧
        (∀ᶠ x in atBot,
          StrictAnti (dpfmLocalDensity (deltaPsi 5 1 1 2) 5 1 l (deriv (fun y ↦ u y t) x)))) := by
  intro c_eff U u phi
  have hUtop : ContDiff ℝ ⊤ U := contDiff_log_cosh_double
  have hmod_nonneg : 0 ≤ modulatedModulus 5 1 l 1 := by
    linarith [(modulatedModulus_mem_Ioo (E₁ := 5) (E₂ := 1) (by norm_num) l 1).1]
  have hwave := fun x t ↦ isDPFMLinearSolution_const_phi_wave
    (kappa := kappa) (alpha := alpha) (dPsi := deltaPsi 5 1 1 2)
    one_pos hmod_nonneg (hUtop.of_le (by simp)) x t
  have huderiv : ∀ x t, deriv (fun y ↦ u y t) x = 2 * Real.tanh (x - c_eff * t) := fun x t ↦ by
    change deriv (fun y ↦ U (y - c_eff * t)) x = 2 * Real.tanh (x - c_eff * t)
    rw [deriv_comp_sub_const U (c_eff * t) x, ((Real.hasDerivAt_log_cosh _).const_mul 2).deriv]
  have hlim_top : ∀ t, Tendsto (fun x ↦ deriv (fun y ↦ u y t) x) atTop (𝓝 2) := fun t ↦ by
    rw [show (fun x ↦ deriv (fun y ↦ u y t) x) = fun x ↦ 2 * Real.tanh (x - c_eff * t) from
      funext fun x ↦ huderiv x t]
    simpa [sub_eq_add_neg, mul_one] using (Real.tendsto_tanh_atTop.comp
      (tendsto_atTop_add_const_right atTop (-(c_eff * t)) tendsto_id)).const_mul 2
  have hlim_bot : ∀ t, Tendsto (fun x ↦ deriv (fun y ↦ u y t) x) atBot (𝓝 (-2)) := fun t ↦ by
    rw [show (fun x ↦ deriv (fun y ↦ u y t) x) = fun x ↦ 2 * Real.tanh (x - c_eff * t) from
      funext fun x ↦ huderiv x t]
    simpa [sub_eq_add_neg, mul_neg, mul_one] using (Real.tendsto_tanh_atBot.comp
      (tendsto_atBot_add_const_right atBot (-(c_eff * t)) tendsto_id)).const_mul 2
  have hbounds : ∀ x t, -2 < deriv (fun y ↦ u y t) x ∧ deriv (fun y ↦ u y t) x < 2 := fun x t ↦ by
    rw [huderiv x t]
    exact ⟨by linarith [Real.neg_one_lt_tanh (x - c_eff * t)],
      by linarith [Real.tanh_lt_one (x - c_eff * t)]⟩
  have hdelta : deltaPsi 5 1 1 2 = 4 := deltaPsi_benchmark
  have henergy :
      (1 / 2 : ℝ) * 1 * 2 ^ 2 + deltaPsi 5 1 1 2 < (1 / 2 : ℝ) * 5 * 2 ^ 2 ∧
        (1 / 2 : ℝ) * 1 * (-2) ^ 2 + deltaPsi 5 1 1 2 < (1 / 2 : ℝ) * 5 * (-2) ^ 2 := by
    rw [hdelta]; exact ⟨by norm_num, by norm_num⟩
  have hanti_pm :
      StrictAnti (dpfmLocalDensity (deltaPsi 5 1 1 2) 5 1 l 2) ∧
        StrictAnti (dpfmLocalDensity (deltaPsi 5 1 1 2) 5 1 l (-2)) :=
    ⟨dpfmLocalDensity_strictAnti_of_large_strain hl (by norm_num) (by rw [hdelta]; norm_num),
      dpfmLocalDensity_strictAnti_of_large_strain hl (by norm_num) (by rw [hdelta]; norm_num)⟩
  have hfar : ∀ t,
      (∀ᶠ x in atTop,
        StrictAnti (dpfmLocalDensity (deltaPsi 5 1 1 2) 5 1 l (deriv (fun y ↦ u y t) x))) ∧
      (∀ᶠ x in atBot,
        StrictAnti (dpfmLocalDensity (deltaPsi 5 1 1 2) 5 1 l (deriv (fun y ↦ u y t) x))) := by
    intro t
    have hsq_top : Tendsto (fun x ↦ (deriv (fun y ↦ u y t) x) ^ 2) atTop (𝓝 4) := by
      convert (hlim_top t).pow 2; norm_num
    have hsq_bot : Tendsto (fun x ↦ (deriv (fun y ↦ u y t) x) ^ 2) atBot (𝓝 4) := by
      convert (hlim_bot t).pow 2; norm_num
    refine ⟨(hsq_top.eventually (Ioi_mem_nhds (by norm_num : (2 : ℝ) < 4))).mono fun x hx ↦ ?_,
      (hsq_bot.eventually (Ioi_mem_nhds (by norm_num : (2 : ℝ) < 4))).mono fun x hx ↦ ?_⟩
    · exact dpfmLocalDensity_strictAnti_of_large_strain hl (by norm_num) (by rw [hdelta]; linarith)
    · exact dpfmLocalDensity_strictAnti_of_large_strain hl (by norm_num) (by rw [hdelta]; linarith)
  exact ⟨hUtop, fun x t ↦ (hwave x t).1, fun x t ↦ (hwave x t).2,
    hlim_top, hlim_bot, hbounds, henergy, hanti_pm, hfar⟩

/-! ### Unregularized traveling-wave momentum equation and first integral -/

/-- Traveling-wave momentum balance ODE `sdot² ρ U''(x) = (E(Φ(x)) U'(x))'` for unregularized
phase-field models (`SPFM` and `DPFM`) in moving coordinate `x̃ = x - sdot * t`. -/
@[expose] def IsUnregularizedPFMomentumTW (E₁ E₂ l rho sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) : Prop :=
  sdot ^ 2 * rho * deriv^[2] U x = deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) x

/-- Definitional formula for `Papers.arxiv_2111_11648.IsUnregularizedPFMomentumTW`. -/
theorem isUnregularizedPFMomentumTW_def (E₁ E₂ l rho sdot : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) :
    IsUnregularizedPFMomentumTW E₁ E₂ l rho sdot U Phi x =
      (sdot ^ 2 * rho * deriv^[2] U x = deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) x) := rfl

/-- Integrated first-integral form `(ρ sdot² - E(Φ(x))) U'(x) = C` of the unregularized
phase-field traveling-wave momentum equation. -/
@[expose] def IsUnregularizedPFFirstIntegral (E₁ E₂ l rho sdot C : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) : Prop :=
  (rho * sdot ^ 2 - modulatedModulus E₁ E₂ l (Phi x)) * deriv U x = C

/-- Definitional formula for `Papers.arxiv_2111_11648.IsUnregularizedPFFirstIntegral`. -/
theorem isUnregularizedPFFirstIntegral_def (E₁ E₂ l rho sdot C : ℝ)
    (U Phi : ℝ → ℝ) (x : ℝ) :
    IsUnregularizedPFFirstIntegral E₁ E₂ l rho sdot C U Phi x =
      ((rho * sdot ^ 2 - modulatedModulus E₁ E₂ l (Phi x)) * deriv U x = C) := rfl

/-- PDE-to-traveling-wave equivalence for the unregularized phase-field momentum equation: for
`U ∈ C^2(ℝ)` and `u(x, t) = U(x - sdot * t)`, `φ(x, t) = Φ(x - sdot * t)`, the momentum PDE at
`(x, t)` holds if and only if `IsUnregularizedPFMomentumTW` holds at `x - sdot * t`. -/
theorem unregularizedPFMomentum_tw_iff {E₁ E₂ l rho sdot : ℝ} {U Phi : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (x t : ℝ) :
    rho * deriv^[2] (fun τ ↦ U (x - sdot * τ)) t =
        deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ U (z - sdot * t))
          (fun z ↦ Phi (z - sdot * t)) y) x ↔
      IsUnregularizedPFMomentumTW E₁ E₂ l rho sdot U Phi (x - sdot * t) := by
  have hutt : deriv^[2] (fun τ ↦ U (x - sdot * τ)) t =
      sdot ^ 2 * deriv^[2] U (x - sdot * t) :=
    deriv2_sub_mul_time hU x sdot t
  have hstress_eq :
      (fun y ↦ pfStress E₁ E₂ l (fun z ↦ U (z - sdot * t)) (fun z ↦ Phi (z - sdot * t)) y) =
        fun y ↦ pfStress E₁ E₂ l U Phi (y - sdot * t) := by
    ext y
    rw [pfStress_def, pfStress_def, deriv_comp_sub_const U (sdot * t) y]
  have hσx :
      deriv (fun y ↦ pfStress E₁ E₂ l (fun z ↦ U (z - sdot * t))
          (fun z ↦ Phi (z - sdot * t)) y) x =
        deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) (x - sdot * t) := by
    rw [hstress_eq, deriv_comp_sub_const (pfStress E₁ E₂ l U Phi) (sdot * t) x]
  rw [isUnregularizedPFMomentumTW_def, hutt, hσx]
  have hmul : rho * (sdot ^ 2 * deriv^[2] U (x - sdot * t)) =
      sdot ^ 2 * rho * deriv^[2] U (x - sdot * t) := by ring
  rw [hmul]

/-- Any traveling-wave solution of `IsSPFMSolution` with `U ∈ C^2(ℝ)` satisfies the unregularized
traveling-wave momentum ODE `IsUnregularizedPFMomentumTW` at `x - sdot * t`. -/
theorem isSPFMSolution_imp_momentumTW {rho mu alpha Theta dPsi E₁ E₂ l sdot : ℝ}
    {U Phi : ℝ → ℝ} (hU : ContDiff ℝ 2 U) {x t : ℝ}
    (hsol : IsSPFMSolution rho mu alpha Theta dPsi E₁ E₂ l
      (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) :
    IsUnregularizedPFMomentumTW E₁ E₂ l rho sdot U Phi (x - sdot * t) := by
  rw [isSPFMSolution_def] at hsol
  exact (unregularizedPFMomentum_tw_iff hU x t).mp hsol.1

/-- Any traveling-wave solution of `IsDPFMSolution` with `U ∈ C^2(ℝ)` satisfies the unregularized
traveling-wave momentum ODE `IsUnregularizedPFMomentumTW` at `x - sdot * t`. -/
theorem isDPFMSolution_imp_momentumTW {rho : ℝ} {vHat : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {alpha dPsi E₁ E₂ l sdot : ℝ} {U Phi : ℝ → ℝ} (hU : ContDiff ℝ 2 U) {x t : ℝ}
    (hsol : IsDPFMSolution rho vHat G alpha dPsi E₁ E₂ l
      (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) :
    IsUnregularizedPFMomentumTW E₁ E₂ l rho sdot U Phi (x - sdot * t) := by
  rw [isDPFMSolution_def] at hsol
  exact (unregularizedPFMomentum_tw_iff hU x t).mp hsol.1

/-- First-integral equivalence: for `U ∈ C^2(ℝ)` and `Phi ∈ C^1(ℝ)`, the traveling-wave momentum
ODE holds everywhere on `ℝ` if and only if there exists a constant `C` satisfying
`(ρ sdot² - E(Φ(x))) U'(x) = C` everywhere on `ℝ`. -/
theorem isUnregularizedPFMomentumTW_iff_exists_firstIntegral {E₁ E₂ l rho sdot : ℝ}
    {U Phi : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (hPhi : ContDiff ℝ 1 Phi) :
    (∀ x, IsUnregularizedPFMomentumTW E₁ E₂ l rho sdot U Phi x) ↔
      ∃ C : ℝ, ∀ x, IsUnregularizedPFFirstIntegral E₁ E₂ l rho sdot C U Phi x := by
  let F : ℝ → ℝ := fun x ↦ (rho * sdot ^ 2 - modulatedModulus E₁ E₂ l (Phi x)) * deriv U x
  have hFeq : F = fun x ↦ rho * sdot ^ 2 * deriv U x - pfStress E₁ E₂ l U Phi x :=
    funext fun x ↦ by dsimp only [F]; rw [pfStress_def]; ring
  have hU'd : Differentiable ℝ (deriv U) := hU.differentiable_deriv_two
  have hσd : Differentiable ℝ (pfStress E₁ E₂ l U Phi) :=
    (contDiff_pfStress hU hPhi).differentiable one_ne_zero
  have hFd : Differentiable ℝ F := by
    rw [hFeq]; exact (hU'd.const_mul (rho * sdot ^ 2)).sub hσd
  have hFderiv : ∀ x, deriv F x =
      sdot ^ 2 * rho * deriv^[2] U x - deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) x := by
    intro x
    rw [hFeq]
    have hd := (((hU'd x).hasDerivAt.const_mul (rho * sdot ^ 2)).sub (hσd x).hasDerivAt).deriv
    change deriv (fun y ↦ rho * sdot ^ 2 * deriv U y - pfStress E₁ E₂ l U Phi y) x =
        rho * sdot ^ 2 * deriv (deriv U) x - deriv (pfStress E₁ E₂ l U Phi) x at hd
    rw [hd]
    change rho * sdot ^ 2 * deriv^[2] U x - deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) x =
      sdot ^ 2 * rho * deriv^[2] U x - deriv (fun y ↦ pfStress E₁ E₂ l U Phi y) x
    ring
  have hmom_iff : ∀ x, IsUnregularizedPFMomentumTW E₁ E₂ l rho sdot U Phi x ↔ deriv F x = 0 :=
    fun x ↦ by rw [isUnregularizedPFMomentumTW_def, hFderiv x, sub_eq_zero]
  constructor
  · intro hmom
    refine ⟨F 0, fun x ↦ ?_⟩
    rw [isUnregularizedPFFirstIntegral_def]
    exact is_const_of_deriv_eq_zero hFd (fun y ↦ (hmom_iff y).mp (hmom y)) x 0
  · rintro ⟨C, hfi⟩ x
    have hFconst : F = fun _ ↦ C := funext fun y ↦
      (isUnregularizedPFFirstIntegral_def E₁ E₂ l rho sdot C U Phi y).mp (hfi y)
    refine (hmom_iff x).mpr ?_
    rw [hFconst, deriv_const]

/-! ### Sonic-crossing existence and supersonic dichotomy -/

/-- Fixed-`l` sonic-crossing existence by the intermediate value theorem: if `Phi` is continuous
and `E(Φ(a))` and `E(Φ(b))` bracket `ρ sdot²` in either order, there exists `x ∈ uIcc a b` with
`E(Φ(x)) = ρ sdot²`. -/
theorem exists_sonic_crossing_of_continuous {E₁ E₂ l rho sdot a b : ℝ} {Phi : ℝ → ℝ}
    (hPhi : Continuous Phi)
    (hbr : (modulatedModulus E₁ E₂ l (Phi a) ≤ rho * sdot ^ 2 ∧
        rho * sdot ^ 2 ≤ modulatedModulus E₁ E₂ l (Phi b)) ∨
      (modulatedModulus E₁ E₂ l (Phi b) ≤ rho * sdot ^ 2 ∧
        rho * sdot ^ 2 ≤ modulatedModulus E₁ E₂ l (Phi a))) :
    ∃ x ∈ uIcc a b, modulatedModulus E₁ E₂ l (Phi x) = rho * sdot ^ 2 := by
  have hcont : Continuous (fun x ↦ modulatedModulus E₁ E₂ l (Phi x)) :=
    (contDiff_modulatedModulus E₁ E₂ l (n := 0)).continuous.comp hPhi
  have hmem : rho * sdot ^ 2 ∈
      uIcc (modulatedModulus E₁ E₂ l (Phi a)) (modulatedModulus E₁ E₂ l (Phi b)) :=
    Set.mem_uIcc.mpr hbr
  exact intermediate_value_uIcc hcont.continuousOn hmem

/-- Fixed-`l` far-field sonic crossing: if `Phi` is continuous with limits `a₀` at `-∞` and `b₀`
at `+∞` such that `E(a₀)` and `E(b₀)` strictly bracket `ρ sdot²` in either order, then there
exists `x` with `E(Φ(x)) = ρ sdot²`. -/
theorem exists_sonic_crossing_of_tendsto {E₁ E₂ l rho sdot a₀ b₀ : ℝ} {Phi : ℝ → ℝ}
    (hPhi : Continuous Phi) (ha : Tendsto Phi atBot (𝓝 a₀)) (hb : Tendsto Phi atTop (𝓝 b₀))
    (hbr : (modulatedModulus E₁ E₂ l a₀ < rho * sdot ^ 2 ∧
        rho * sdot ^ 2 < modulatedModulus E₁ E₂ l b₀) ∨
      (modulatedModulus E₁ E₂ l b₀ < rho * sdot ^ 2 ∧
        rho * sdot ^ 2 < modulatedModulus E₁ E₂ l a₀)) :
    ∃ x : ℝ, modulatedModulus E₁ E₂ l (Phi x) = rho * sdot ^ 2 := by
  have hmod : Continuous (modulatedModulus E₁ E₂ l) :=
    (contDiff_modulatedModulus E₁ E₂ l (n := 0)).continuous
  have hlimA : Tendsto (fun x ↦ modulatedModulus E₁ E₂ l (Phi x)) atBot
      (𝓝 (modulatedModulus E₁ E₂ l a₀)) := hmod.continuousAt.tendsto.comp ha
  have hlimB : Tendsto (fun x ↦ modulatedModulus E₁ E₂ l (Phi x)) atTop
      (𝓝 (modulatedModulus E₁ E₂ l b₀)) := hmod.continuousAt.tendsto.comp hb
  rcases hbr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨a, ha'⟩ := (hlimA.eventually (Iio_mem_nhds h1)).exists
    obtain ⟨b, hb'⟩ := (hlimB.eventually (Ioi_mem_nhds h2)).exists
    obtain ⟨x, _, hx⟩ := exists_sonic_crossing_of_continuous hPhi (Or.inl ⟨ha'.le, hb'.le⟩)
    exact ⟨x, hx⟩
  · obtain ⟨a, ha'⟩ := (hlimA.eventually (Ioi_mem_nhds h2)).exists
    obtain ⟨b, hb'⟩ := (hlimB.eventually (Iio_mem_nhds h1)).exists
    obtain ⟨x, _, hx⟩ := exists_sonic_crossing_of_continuous hPhi (Or.inr ⟨hb'.le, ha'.le⟩)
    exact ⟨x, hx⟩

/-- Small-scale sonic crossing for any supersonic interface speed `IsSupersonicSpeed E₁ E₂ rho sdot`
(`0 ≤ E₂ < E₁`, `0 < rho`): if `Phi` is continuous and approaches phase 1 (`a₀ < 1 / 2`) at `-∞`
and phase 2 (`1 / 2 < b₀`) at `+∞`, then there exists `l₀ > 0` such that for all `l ∈ (0, l₀)`,
there is a sonic crossing `E(Φ(x*)) = ρ sdot²`. -/
theorem exists_small_scale_sonic_crossing {E₁ E₂ rho sdot a₀ b₀ : ℝ} {Phi : ℝ → ℝ}
    (hE₂ : 0 ≤ E₂) (hE : E₂ < E₁) (hρ : 0 < rho)
    (hsup : IsSupersonicSpeed E₁ E₂ rho sdot) (hPhi : Continuous Phi)
    (ha : Tendsto Phi atBot (𝓝 a₀)) (ha₀ : a₀ < 1 / 2)
    (hb : Tendsto Phi atTop (𝓝 b₀)) (hb₀ : 1 / 2 < b₀) :
    ∃ l₀ > 0, ∀ l ∈ Ioo 0 l₀, ∃ x : ℝ, modulatedModulus E₁ E₂ l (Phi x) = rho * sdot ^ 2 := by
  have hsdot_pos : 0 < sdot := (Real.sqrt_nonneg _).trans_lt hsup.1
  have hsq : E₂ / rho < sdot ^ 2 ∧ sdot ^ 2 < E₁ / rho :=
    (isSupersonicSpeed_iff_sq (hE₂.trans hE.le) hE₂ hρ hsdot_pos.le).mp hsup
  have hlt1 : rho * sdot ^ 2 < E₁ := by
    rw [lt_div_iff₀ hρ] at hsq
    linarith [hsq.2]
  have hgt2 : E₂ < rho * sdot ^ 2 := by
    rw [div_lt_iff₀ hρ] at hsq
    linarith [hsq.1]
  have hlim1 : Tendsto (fun l ↦ modulatedModulus E₁ E₂ l a₀) (𝓝[>] 0) (𝓝 E₁) :=
    tendsto_modulatedModulus_of_lt_half ha₀
  have hlim2 : Tendsto (fun l ↦ modulatedModulus E₁ E₂ l b₀) (𝓝[>] 0) (𝓝 E₂) :=
    tendsto_modulatedModulus_of_gt_half hb₀
  have hev1 : ∀ᶠ l in 𝓝[>] 0, rho * sdot ^ 2 < modulatedModulus E₁ E₂ l a₀ :=
    hlim1.eventually (Ioi_mem_nhds hlt1)
  have hev2 : ∀ᶠ l in 𝓝[>] 0, modulatedModulus E₁ E₂ l b₀ < rho * sdot ^ 2 :=
    hlim2.eventually (Iio_mem_nhds hgt2)
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioo_subset] at hev1 hev2
  obtain ⟨l₁, hl₁, h₁⟩ := hev1
  obtain ⟨l₂, hl₂, h₂⟩ := hev2
  refine ⟨min l₁ l₂, lt_min hl₁ hl₂, fun l hl ↦ ?_⟩
  have hbr1 : modulatedModulus E₁ E₂ l b₀ < rho * sdot ^ 2 :=
    h₂ ⟨hl.1, hl.2.trans_le (min_le_right _ _)⟩
  have hbr2 : rho * sdot ^ 2 < modulatedModulus E₁ E₂ l a₀ :=
    h₁ ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩
  exact exists_sonic_crossing_of_tendsto hPhi ha hb (Or.inr ⟨hbr1, hbr2⟩)

/-- At any sonic crossing `modulatedModulus E₁ E₂ l (Phi xs) = ρ sdot²`, the first-integral
constant `C` must vanish. -/
theorem unregularizedPF_const_eq_zero_of_sonic {E₁ E₂ l rho sdot C xs : ℝ} {U Phi : ℝ → ℝ}
    (hsonic : modulatedModulus E₁ E₂ l (Phi xs) = rho * sdot ^ 2)
    (hfi : IsUnregularizedPFFirstIntegral E₁ E₂ l rho sdot C U Phi xs) : C = 0 := by
  rw [isUnregularizedPFFirstIntegral_def, hsonic, sub_self, zero_mul] at hfi
  exact hfi.symm

/-- When `C ≠ 0`, no profile pair `(U, Phi)` with a sonic crossing can satisfy the first integral
globally on `ℝ`. -/
theorem unregularizedPF_no_nonzero_const_supersonic_tw {E₁ E₂ l rho sdot C : ℝ}
    {U Phi : ℝ → ℝ} (hC : C ≠ 0)
    (hsonic : ∃ xs, modulatedModulus E₁ E₂ l (Phi xs) = rho * sdot ^ 2) :
    ¬ ∀ x, IsUnregularizedPFFirstIntegral E₁ E₂ l rho sdot C U Phi x := by
  intro hfi
  obtain ⟨xs, hxs⟩ := hsonic
  exact hC (unregularizedPF_const_eq_zero_of_sonic hxs (hfi xs))

/-- Strain blowup at a sonic crossing: whenever `Phi` is continuous at `xs` with
`modulatedModulus E₁ E₂ l (Phi xs) = ρ sdot²`, `C ≠ 0`, and `(ρ sdot² - E(Φ(x))) * eps x = C` away
from the sonic set, `|eps x| → +∞` as `x → xs` within the nonsonic set. -/
theorem tendsto_abs_strain_at_sonic_crossing {E₁ E₂ l rho sdot C xs : ℝ} {Phi eps : ℝ → ℝ}
    (hPhi : ContinuousAt Phi xs)
    (hsonic : modulatedModulus E₁ E₂ l (Phi xs) = rho * sdot ^ 2)
    (hC : C ≠ 0)
    (heq : ∀ x, modulatedModulus E₁ E₂ l (Phi x) ≠ rho * sdot ^ 2 →
      (rho * sdot ^ 2 - modulatedModulus E₁ E₂ l (Phi x)) * eps x = C) :
    Tendsto (fun x ↦ |eps x|)
      (𝓝[{x | modulatedModulus E₁ E₂ l (Phi x) ≠ rho * sdot ^ 2}] xs) atTop := by
  let S : Set ℝ := {x | modulatedModulus E₁ E₂ l (Phi x) ≠ rho * sdot ^ 2}
  let g : ℝ → ℝ := fun x ↦ rho * sdot ^ 2 - modulatedModulus E₁ E₂ l (Phi x)
  have hmod : Continuous (modulatedModulus E₁ E₂ l) :=
    (contDiff_modulatedModulus E₁ E₂ l (n := 0)).continuous
  have hg_cont : ContinuousAt g xs := continuousAt_const.sub (hmod.continuousAt.comp hPhi)
  have hgx : g xs = 0 := by dsimp only [g]; rw [hsonic, sub_self]
  have hg_lim : Tendsto (fun x ↦ |g x|) (𝓝[S] xs) (𝓝 0) := by
    have h0 : Tendsto (fun x ↦ |g x|) (𝓝 xs) (𝓝 |g xs|) := hg_cont.abs.tendsto
    rw [hgx, abs_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hg_pos : ∀ᶠ x in 𝓝[S] xs, |g x| ∈ Ioi 0 :=
    eventually_nhdsWithin_of_forall fun x hx ↦ abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hx))
  have hinv : Tendsto (fun x ↦ |C| * (|g x|)⁻¹) (𝓝[S] xs) atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hg_lim, hg_pos⟩)).const_mul_atTop
      (abs_pos.mpr hC)
  have hcongr : (fun x ↦ |C| * (|g x|)⁻¹) =ᶠ[𝓝[S] xs] fun x ↦ |eps x| := by
    refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
    have hne : |g x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hx))
    have habs : |g x| * |eps x| = |C| := by rw [← abs_mul, heq x hx]
    calc
      |C| * (|g x|)⁻¹ = (|g x| * |eps x|) * (|g x|)⁻¹ := by rw [habs]
      _ = |eps x| * (|g x| * (|g x|)⁻¹) := by ring
      _ = |eps x| := by rw [mul_inv_cancel₀ hne, mul_one]
  exact hinv.congr' hcongr

/-- Specialization of `tendsto_abs_strain_at_sonic_crossing` to `eps = deriv U` for a profile
satisfying `IsUnregularizedPFFirstIntegral` with `C ≠ 0` off the sonic set. -/
theorem tendsto_abs_deriv_at_sonic_crossing {E₁ E₂ l rho sdot C xs : ℝ} {U Phi : ℝ → ℝ}
    (hPhi : ContinuousAt Phi xs)
    (hsonic : modulatedModulus E₁ E₂ l (Phi xs) = rho * sdot ^ 2)
    (hC : C ≠ 0)
    (hfi : ∀ x, modulatedModulus E₁ E₂ l (Phi x) ≠ rho * sdot ^ 2 →
      IsUnregularizedPFFirstIntegral E₁ E₂ l rho sdot C U Phi x) :
    Tendsto (fun x ↦ |deriv U x|)
      (𝓝[{x | modulatedModulus E₁ E₂ l (Phi x) ≠ rho * sdot ^ 2}] xs) atTop :=
  tendsto_abs_strain_at_sonic_crossing hPhi hsonic hC fun x hx ↦
    (isUnregularizedPFFirstIntegral_def E₁ E₂ l rho sdot C U Phi x).mp (hfi x hx)

/-- When `C = 0`, the first integral forces `deriv U x = 0` at every nonsonic point. -/
theorem deriv_eq_zero_of_firstIntegral_zero {E₁ E₂ l rho sdot : ℝ} {U Phi : ℝ → ℝ} {x : ℝ}
    (hne : modulatedModulus E₁ E₂ l (Phi x) ≠ rho * sdot ^ 2)
    (hfi : IsUnregularizedPFFirstIntegral E₁ E₂ l rho sdot 0 U Phi x) :
    deriv U x = 0 := by
  rw [isUnregularizedPFFirstIntegral_def] at hfi
  have hsub : rho * sdot ^ 2 - modulatedModulus E₁ E₂ l (Phi x) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hne)
  exact (mul_eq_zero.mp hfi).resolve_left hsub

/-- When `0 < l`, `E₂ < E₁`, `StrictMono Phi`, `C = 0`, and `xs` is a sonic crossing, `deriv U`
vanishes at every point `x ≠ xs`. -/
theorem deriv_eq_zero_ne_sonic_of_strictMono {E₁ E₂ l rho sdot xs x : ℝ} {U Phi : ℝ → ℝ}
    (hl : 0 < l) (hE : E₂ < E₁) (hPhi : StrictMono Phi)
    (hsonic : modulatedModulus E₁ E₂ l (Phi xs) = rho * sdot ^ 2)
    (hfi : IsUnregularizedPFFirstIntegral E₁ E₂ l rho sdot 0 U Phi x)
    (hx : x ≠ xs) :
    deriv U x = 0 := by
  have hanti : StrictAnti (fun y ↦ modulatedModulus E₁ E₂ l (Phi y)) :=
    (modulatedModulus_strictAnti hl hE).comp_strictMono hPhi
  have hne : modulatedModulus E₁ E₂ l (Phi x) ≠ rho * sdot ^ 2 := by
    rw [← hsonic]
    exact hanti.injective.ne hx
  exact deriv_eq_zero_of_firstIntegral_zero hne hfi

/-- Dichotomy resolution for `C^1` displacement profiles with strictly monotone `Phi` crossing the
sonic value at `xs`: any global first-integral solution has `C = 0`, `deriv U ≡ 0`, and `U`
globally constant on `ℝ`. -/
theorem unregularizedPF_const_of_C1_strictMono_sonic {E₁ E₂ l rho sdot C xs : ℝ}
    {U Phi : ℝ → ℝ} (hU : ContDiff ℝ 1 U) (hl : 0 < l) (hE : E₂ < E₁)
    (hPhi : StrictMono Phi)
    (hsonic : modulatedModulus E₁ E₂ l (Phi xs) = rho * sdot ^ 2)
    (hfi : ∀ x, IsUnregularizedPFFirstIntegral E₁ E₂ l rho sdot C U Phi x) :
    C = 0 ∧ (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0) := by
  have hC : C = 0 := unregularizedPF_const_eq_zero_of_sonic hsonic (hfi xs)
  subst hC
  have hne_zero : ∀ x, x ≠ xs → deriv U x = 0 := fun x hx ↦
    deriv_eq_zero_ne_sonic_of_strictMono hl hE hPhi hsonic (hfi x) hx
  have hcont : Continuous (deriv U) := hU.continuous_deriv_one
  have hxs_zero : deriv U xs = 0 := by
    have hlim : Tendsto (deriv U) (𝓝[≠] xs) (𝓝 (deriv U xs)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto (deriv U) (𝓝[≠] xs) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hne_zero x hx).symm)
    exact tendsto_nhds_unique hlim hzero
  have hall_zero : ∀ x, deriv U x = 0 := fun x ↦ by
    by_cases hx : x = xs
    · exact hx ▸ hxs_zero
    · exact hne_zero x hx
  have hconst : ∀ x y, U x = U y :=
    is_const_of_deriv_eq_zero (hU.differentiable one_ne_zero) hall_zero
  exact ⟨rfl, hconst, hall_zero⟩

/-- Obstruction at a given sonic crossing: any `U ∈ C^2(ℝ)` and `Phi ∈ C^1(ℝ)` with `0 < l`,
`E₂ < E₁`, `StrictMono Phi`, and a sonic crossing `E(Φ(xs)) = ρ sdot²` solving
`IsUnregularizedPFMomentumTW` everywhere forces `U` to be globally constant. -/
theorem unregularizedPF_no_nontrivial_tw_of_sonic {E₁ E₂ l rho sdot : ℝ} {U Phi : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hPhi : ContDiff ℝ 1 Phi) (hl : 0 < l) (hE : E₂ < E₁)
    (hS : StrictMono Phi)
    (hsonic : ∃ xs, modulatedModulus E₁ E₂ l (Phi xs) = rho * sdot ^ 2)
    (hmom : ∀ x, IsUnregularizedPFMomentumTW E₁ E₂ l rho sdot U Phi x) :
    (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0) := by
  obtain ⟨C, hfi⟩ := (isUnregularizedPFMomentumTW_iff_exists_firstIntegral hU hPhi).mp hmom
  obtain ⟨xs, hxs⟩ := hsonic
  exact (unregularizedPF_const_of_C1_strictMono_sonic (hU.of_le one_le_two) hl hE hS hxs hfi).2

/-- Fixed-`l` supersonic traveling-wave triviality: if `E(a₀)` and `E(b₀)` strictly bracket
`ρ sdot²` for the far-field limits of `Phi`, any `C^2`/`C^1` solution with `StrictMono Phi`
forces `U` to be globally constant. -/
theorem unregularizedPF_no_nontrivial_supersonic_tw {E₁ E₂ l rho sdot a₀ b₀ : ℝ}
    {U Phi : ℝ → ℝ} (hU : ContDiff ℝ 2 U) (hPhi : ContDiff ℝ 1 Phi)
    (hl : 0 < l) (hE : E₂ < E₁) (hS : StrictMono Phi)
    (ha : Tendsto Phi atBot (𝓝 a₀)) (hb : Tendsto Phi atTop (𝓝 b₀))
    (hbr : (modulatedModulus E₁ E₂ l a₀ < rho * sdot ^ 2 ∧
        rho * sdot ^ 2 < modulatedModulus E₁ E₂ l b₀) ∨
      (modulatedModulus E₁ E₂ l b₀ < rho * sdot ^ 2 ∧
        rho * sdot ^ 2 < modulatedModulus E₁ E₂ l a₀))
    (hmom : ∀ x, IsUnregularizedPFMomentumTW E₁ E₂ l rho sdot U Phi x) :
    (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0) :=
  unregularizedPF_no_nontrivial_tw_of_sonic hU hPhi hl hE hS
    (exists_sonic_crossing_of_tendsto hPhi.continuous ha hb hbr) hmom

/-- Small-scale supersonic traveling-wave triviality: for any supersonic interface speed
`IsSupersonicSpeed E₁ E₂ rho sdot` (`0 ≤ E₂ < E₁`, `0 < rho`) and `C^1` strictly increasing
phase profile `Phi` bridging phase 1 (`a₀ < 1 / 2`) and phase 2 (`1 / 2 < b₀`), there is `l₀ > 0`
such that for every `l ∈ (0, l₀)`, any `C^2` traveling-wave solution `U` is globally constant. -/
theorem unregularizedPF_no_nontrivial_small_scale_supersonic_tw
    {E₁ E₂ rho sdot a₀ b₀ : ℝ} {Phi : ℝ → ℝ}
    (hE₂ : 0 ≤ E₂) (hE : E₂ < E₁) (hρ : 0 < rho)
    (hsup : IsSupersonicSpeed E₁ E₂ rho sdot) (hPhi : ContDiff ℝ 1 Phi)
    (hS : StrictMono Phi) (ha : Tendsto Phi atBot (𝓝 a₀)) (ha₀ : a₀ < 1 / 2)
    (hb : Tendsto Phi atTop (𝓝 b₀)) (hb₀ : 1 / 2 < b₀) :
    ∃ l₀ > 0, ∀ l ∈ Ioo 0 l₀, ∀ U : ℝ → ℝ, ContDiff ℝ 2 U →
      (∀ x, IsUnregularizedPFMomentumTW E₁ E₂ l rho sdot U Phi x) →
      (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0) := by
  obtain ⟨l₀, hl₀, hcross⟩ := exists_small_scale_sonic_crossing hE₂ hE hρ hsup
    hPhi.continuous ha ha₀ hb hb₀
  exact ⟨l₀, hl₀, fun l hl U hU hmom ↦
    unregularizedPF_no_nontrivial_tw_of_sonic hU hPhi hl.1 hE hS (hcross l hl) hmom⟩

/-- Fixed-`l` impossibility of nontrivial supersonic SPFM traveling waves (`IsSPFMSolution`). -/
theorem spfm_no_nontrivial_supersonic_tw
    {rho mu alpha Theta dPsi E₁ E₂ l sdot a₀ b₀ : ℝ} {U Phi : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hPhi : ContDiff ℝ 1 Phi)
    (hl : 0 < l) (hE : E₂ < E₁) (hS : StrictMono Phi)
    (ha : Tendsto Phi atBot (𝓝 a₀)) (hb : Tendsto Phi atTop (𝓝 b₀))
    (hbr : (modulatedModulus E₁ E₂ l a₀ < rho * sdot ^ 2 ∧
        rho * sdot ^ 2 < modulatedModulus E₁ E₂ l b₀) ∨
      (modulatedModulus E₁ E₂ l b₀ < rho * sdot ^ 2 ∧
        rho * sdot ^ 2 < modulatedModulus E₁ E₂ l a₀))
    (hsol : ∀ x t, IsSPFMSolution rho mu alpha Theta dPsi E₁ E₂ l
      (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) :
    (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0) :=
  unregularizedPF_no_nontrivial_supersonic_tw hU hPhi hl hE hS ha hb hbr fun x ↦ by
    simpa only [mul_zero, sub_zero] using isSPFMSolution_imp_momentumTW hU (hsol x 0)

/-- Fixed-`l` impossibility of nontrivial supersonic DPFM traveling waves (`IsDPFMSolution`). -/
theorem dpfm_no_nontrivial_supersonic_tw
    {rho : ℝ} {vHat : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {alpha dPsi E₁ E₂ l sdot a₀ b₀ : ℝ} {U Phi : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) (hPhi : ContDiff ℝ 1 Phi)
    (hl : 0 < l) (hE : E₂ < E₁) (hS : StrictMono Phi)
    (ha : Tendsto Phi atBot (𝓝 a₀)) (hb : Tendsto Phi atTop (𝓝 b₀))
    (hbr : (modulatedModulus E₁ E₂ l a₀ < rho * sdot ^ 2 ∧
        rho * sdot ^ 2 < modulatedModulus E₁ E₂ l b₀) ∨
      (modulatedModulus E₁ E₂ l b₀ < rho * sdot ^ 2 ∧
        rho * sdot ^ 2 < modulatedModulus E₁ E₂ l a₀))
    (hsol : ∀ x t, IsDPFMSolution rho vHat G alpha dPsi E₁ E₂ l
      (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) :
    (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0) :=
  unregularizedPF_no_nontrivial_supersonic_tw hU hPhi hl hE hS ha hb hbr fun x ↦ by
    simpa only [mul_zero, sub_zero] using isDPFMSolution_imp_momentumTW hU (hsol x 0)

/-- Small-scale impossibility of nontrivial supersonic SPFM traveling waves (`IsSPFMSolution`). -/
theorem spfm_no_nontrivial_small_scale_supersonic_tw
    {rho mu alpha Theta dPsi E₁ E₂ sdot a₀ b₀ : ℝ} {Phi : ℝ → ℝ}
    (hE₂ : 0 ≤ E₂) (hE : E₂ < E₁) (hρ : 0 < rho)
    (hsup : IsSupersonicSpeed E₁ E₂ rho sdot) (hPhi : ContDiff ℝ 1 Phi)
    (hS : StrictMono Phi) (ha : Tendsto Phi atBot (𝓝 a₀)) (ha₀ : a₀ < 1 / 2)
    (hb : Tendsto Phi atTop (𝓝 b₀)) (hb₀ : 1 / 2 < b₀) :
    ∃ l₀ > 0, ∀ l ∈ Ioo 0 l₀, ∀ U : ℝ → ℝ, ContDiff ℝ 2 U →
      (∀ x t, IsSPFMSolution rho mu alpha Theta dPsi E₁ E₂ l
        (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) →
      (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0) := by
  obtain ⟨l₀, hl₀, hno⟩ := unregularizedPF_no_nontrivial_small_scale_supersonic_tw
    hE₂ hE hρ hsup hPhi hS ha ha₀ hb hb₀
  exact ⟨l₀, hl₀, fun l hl U hU hsol ↦ hno l hl U hU fun x ↦ by
    simpa only [mul_zero, sub_zero] using isSPFMSolution_imp_momentumTW hU (hsol x 0)⟩

/-- Small-scale impossibility of nontrivial supersonic DPFM traveling waves (`IsDPFMSolution`). -/
theorem dpfm_no_nontrivial_small_scale_supersonic_tw
    {rho : ℝ} {vHat : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {alpha dPsi E₁ E₂ sdot a₀ b₀ : ℝ} {Phi : ℝ → ℝ}
    (hE₂ : 0 ≤ E₂) (hE : E₂ < E₁) (hρ : 0 < rho)
    (hsup : IsSupersonicSpeed E₁ E₂ rho sdot) (hPhi : ContDiff ℝ 1 Phi)
    (hS : StrictMono Phi) (ha : Tendsto Phi atBot (𝓝 a₀)) (ha₀ : a₀ < 1 / 2)
    (hb : Tendsto Phi atTop (𝓝 b₀)) (hb₀ : 1 / 2 < b₀) :
    ∃ l₀ > 0, ∀ l ∈ Ioo 0 l₀, ∀ U : ℝ → ℝ, ContDiff ℝ 2 U →
      (∀ x t, IsDPFMSolution rho vHat G alpha dPsi E₁ E₂ l
        (fun y τ ↦ U (y - sdot * τ)) (fun y τ ↦ Phi (y - sdot * τ)) x t) →
      (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0) := by
  obtain ⟨l₀, hl₀, hno⟩ := unregularizedPF_no_nontrivial_small_scale_supersonic_tw
    hE₂ hE hρ hsup hPhi hS ha ha₀ hb hb₀
  exact ⟨l₀, hl₀, fun l hl U hU hsol ↦ hno l hl U hU fun x ↦ by
    simpa only [mul_zero, sub_zero] using isDPFMSolution_imp_momentumTW hU (hsol x 0)⟩

/-! ### Subsonic nonsingularity contrast and benchmark evaluations -/

/-- Subsonic strict lower bound: when `0 ≤ E₂`, `E₂ < E₁`, `0 < rho`, and
`IsSubsonicSpeed E₂ rho sdot`, `ρ sdot² < E₂ < E(φ)` for every `l, φ : ℝ`. -/
theorem subsonic_lt_modulatedModulus {E₁ E₂ l rho sdot : ℝ}
    (hE₂ : 0 ≤ E₂) (hE : E₂ < E₁) (hρ : 0 < rho)
    (hsub : IsSubsonicSpeed E₂ rho sdot) (φ : ℝ) :
    rho * sdot ^ 2 < E₂ ∧ E₂ < modulatedModulus E₁ E₂ l φ := by
  have hsq : sdot ^ 2 < E₂ / rho := (isSubsonicSpeed_iff_sq hE₂ hρ).mp hsub
  rw [lt_div_iff₀ hρ] at hsq
  exact ⟨by linarith, (modulatedModulus_mem_Ioo hE l φ).1⟩

/-- Subsonic nonsingularity: when `0 ≤ E₂`, `E₂ < E₁`, `0 < rho`, and
`IsSubsonicSpeed E₂ rho sdot`, the traveling-wave coefficient `ρ sdot² - E(φ)` never vanishes for
any `l, φ : ℝ`. -/
theorem subsonic_modulatedModulus_sub_ne_zero {E₁ E₂ l rho sdot : ℝ}
    (hE₂ : 0 ≤ E₂) (hE : E₂ < E₁) (hρ : 0 < rho)
    (hsub : IsSubsonicSpeed E₂ rho sdot) (φ : ℝ) :
    rho * sdot ^ 2 - modulatedModulus E₁ E₂ l φ ≠ 0 := by
  obtain ⟨h1, h2⟩ := subsonic_lt_modulatedModulus (l := l) hE₂ hE hρ hsub φ
  linarith

/-- Benchmark evaluation at `(E₁, E₂, ε₁m, ε₂m, ρ) = (5, 1, 1, 2, 1)` for `sdot = 2`: `sdot = 2` is
supersonic, `modulatedModulus 5 1 (1 / 2)` strictly brackets `1 * 2² = 4` between `φ = 1` and
`φ = 0`, and any `C^2` traveling wave with `Phi = regHeaviside 1` at `l = 1 / 2` in SPFM or DPFM
is globally constant. -/
theorem supersonic_benchmark_two {mu alpha Theta dPsi kappa : ℝ} {U : ℝ → ℝ}
    (hU : ContDiff ℝ 2 U) :
    IsSupersonicSpeed 5 1 1 2 ∧
      (modulatedModulus 5 1 (1 / 2) 1 < 1 * (2 : ℝ) ^ 2 ∧
        1 * (2 : ℝ) ^ 2 < modulatedModulus 5 1 (1 / 2) 0) ∧
      ((∀ x t, IsSPFMSolution 1 mu alpha Theta dPsi 5 1 (1 / 2)
          (fun y τ ↦ U (y - 2 * τ)) (fun y τ ↦ regHeaviside 1 (y - 2 * τ)) x t) →
        (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0)) ∧
      ((∀ x t, IsDPFMLinearSolution 1 kappa alpha dPsi 5 1 (1 / 2)
          (fun y τ ↦ U (y - 2 * τ)) (fun y τ ↦ regHeaviside 1 (y - 2 * τ)) x t) →
        (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0)) := by
  have hsup : IsSupersonicSpeed 5 1 1 2 :=
    (isSupersonicSpeed_iff_sq (by norm_num) (by norm_num) one_pos (by norm_num)).mpr
      ⟨by norm_num, by norm_num⟩
  have hH_neg1 : regHeaviside (1 / 2) (-1 / 2) < 1 / 4 := by
    rw [regHeaviside_def, show (-1 / 2 : ℝ) / (1 / 2) = -1 by norm_num, Real.tanh_neg]
    have hsub : 1 - Real.tanh 1 = Real.exp (-1) / Real.cosh 1 := Real.one_sub_tanh 1
    have hcosh : Real.cosh 1 = (Real.exp 1 + Real.exp (-1)) / 2 := Real.cosh_eq 1
    have hexp : (3 : ℝ) < Real.exp 2 := by
      linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have he1 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have hlt : Real.exp (-1) / Real.cosh 1 < 1 / 2 := by
      rw [div_lt_div_iff₀ (Real.cosh_pos 1) (by norm_num), hcosh, Real.exp_neg]
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have h' : 3 * (Real.exp 1)⁻¹ < Real.exp 1 := by
        nlinarith [mul_inv_cancel₀ he_pos.ne']
      linarith
    linarith
  have hH_pos1 : 3 / 4 < regHeaviside (1 / 2) (1 / 2) := by
    have hneg : regHeaviside (1 / 2) (-1 / 2) = 1 - regHeaviside (1 / 2) (1 / 2) := by
      simpa [neg_div] using regHeaviside_neg (1 / 2) (1 / 2)
    linarith
  have hmod0 : 1 * (2 : ℝ) ^ 2 < modulatedModulus 5 1 (1 / 2) 0 := by
    rw [modulatedModulus_def, show (0 : ℝ) - 1 / 2 = -1 / 2 by norm_num]; linarith
  have hmod1 : modulatedModulus 5 1 (1 / 2) 1 < 1 * (2 : ℝ) ^ 2 := by
    rw [modulatedModulus_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; linarith
  have hbr : (modulatedModulus 5 1 (1 / 2) 0 < 1 * (2 : ℝ) ^ 2 ∧
        1 * (2 : ℝ) ^ 2 < modulatedModulus 5 1 (1 / 2) 1) ∨
      (modulatedModulus 5 1 (1 / 2) 1 < 1 * (2 : ℝ) ^ 2 ∧
        1 * (2 : ℝ) ^ 2 < modulatedModulus 5 1 (1 / 2) 0) :=
    Or.inr ⟨hmod1, hmod0⟩
  have hPhi_c : ContDiff ℝ 1 (regHeaviside 1) := contDiff_regHeaviside 1
  have hPhi_m : StrictMono (regHeaviside 1) := regHeaviside_strictMono one_pos
  have ha : Tendsto (regHeaviside 1) atBot (𝓝 0) := tendsto_regHeaviside_atBot one_pos
  have hb : Tendsto (regHeaviside 1) atTop (𝓝 1) := tendsto_regHeaviside_atTop one_pos
  refine ⟨hsup, ⟨hmod1, hmod0⟩, ?_, ?_⟩
  · intro hsol
    exact spfm_no_nontrivial_supersonic_tw hU hPhi_c (by norm_num) (by norm_num) hPhi_m ha hb
      hbr hsol
  · intro hsol
    exact dpfm_no_nontrivial_supersonic_tw hU hPhi_c (by norm_num) (by norm_num) hPhi_m ha hb
      hbr fun x t ↦ (isDPFMLinearSolution_def 1 kappa alpha dPsi 5 1 (1 / 2) _ _ x t).mp
        (hsol x t)

/-- Benchmark evaluation at `(E₁, E₂, ε₁m, ε₂m, ρ) = (5, 1, 1, 2, 1)` for `sdot = √3`: `sdot = √3`
is supersonic and hits the exact midpoint sonic crossing `modulatedModulus 5 1 l (1 / 2) = 3 =
1 * (√3)²` for every `l : ℝ`, forcing any `C^2` traveling wave with `Phi = regHeaviside l₀`
(`l₀ > 0`) in SPFM or DPFM to be globally constant for every `l > 0`. -/
theorem supersonic_benchmark_sqrt_three {mu alpha Theta dPsi kappa : ℝ} {l₀ : ℝ} (hl₀ : 0 < l₀)
    {U : ℝ → ℝ} (hU : ContDiff ℝ 2 U) :
    IsSupersonicSpeed 5 1 1 (Real.sqrt 3) ∧
      (∀ l : ℝ, modulatedModulus 5 1 l (1 / 2) = 1 * (Real.sqrt 3) ^ 2) ∧
      (∀ l > 0, (∀ x t, IsSPFMSolution 1 mu alpha Theta dPsi 5 1 l
          (fun y τ ↦ U (y - Real.sqrt 3 * τ)) (fun y τ ↦ regHeaviside l₀ (y - Real.sqrt 3 * τ))
          x t) →
        (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0)) ∧
      (∀ l > 0, (∀ x t, IsDPFMLinearSolution 1 kappa alpha dPsi 5 1 l
          (fun y τ ↦ U (y - Real.sqrt 3 * τ)) (fun y τ ↦ regHeaviside l₀ (y - Real.sqrt 3 * τ))
          x t) →
        (∀ x y, U x = U y) ∧ (∀ x, deriv U x = 0)) := by
  have hsup : IsSupersonicSpeed 5 1 1 (Real.sqrt 3) := by
    rw [isSupersonicSpeed_iff_sq (by norm_num) (by norm_num) one_pos (Real.sqrt_nonneg 3),
      Real.sq_sqrt (by norm_num)]
    exact ⟨by norm_num, by norm_num⟩
  have hmid : ∀ l : ℝ, modulatedModulus 5 1 l (1 / 2) = 1 * (Real.sqrt 3) ^ 2 := by
    intro l
    rw [modulatedModulus_half, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsonic : ∀ l : ℝ, modulatedModulus 5 1 l (regHeaviside l₀ 0) = 1 * (Real.sqrt 3) ^ 2 := by
    intro l
    rw [regHeaviside_zero]
    exact hmid l
  have hPhi_c : ContDiff ℝ 1 (regHeaviside l₀) := contDiff_regHeaviside l₀
  have hPhi_m : StrictMono (regHeaviside l₀) := regHeaviside_strictMono hl₀
  refine ⟨hsup, hmid, ?_, ?_⟩
  · intro l hl hsol
    exact unregularizedPF_no_nontrivial_tw_of_sonic hU hPhi_c hl (by norm_num) hPhi_m
      ⟨0, hsonic l⟩ fun x ↦ by
        simpa only [mul_zero, sub_zero] using isSPFMSolution_imp_momentumTW hU (hsol x 0)
  · intro l hl hsol
    exact unregularizedPF_no_nontrivial_tw_of_sonic hU hPhi_c hl (by norm_num) hPhi_m
      ⟨0, hsonic l⟩ fun x ↦ by
        simpa only [mul_zero, sub_zero] using isDPFMSolution_imp_momentumTW hU
          ((isDPFMLinearSolution_def 1 kappa alpha dPsi 5 1 l _ _ x 0).mp (hsol x 0))

/-- Benchmark evaluation at `(E₁, E₂, ε₁m, ε₂m, ρ) = (5, 1, 1, 2, 1)` for `sdot = 1 / 2`: `sdot =
1 / 2` is subsonic (`IsSubsonicSpeed 1 1 (1 / 2)`), so `1 * (1 / 2)² < 1 < modulatedModulus 5 1 l φ`
and `1 * (1 / 2)² - modulatedModulus 5 1 l φ ≠ 0` everywhere for all `l, φ : ℝ`. -/
theorem subsonic_benchmark_half (l φ : ℝ) :
    IsSubsonicSpeed 1 1 (1 / 2) ∧
      (1 * (1 / 2 : ℝ) ^ 2 < 1 ∧ 1 < modulatedModulus 5 1 l φ) ∧
      1 * (1 / 2 : ℝ) ^ 2 - modulatedModulus 5 1 l φ ≠ 0 := by
  have hsub : IsSubsonicSpeed 1 1 (1 / 2) := by
    rw [isSubsonicSpeed_iff_sq (by norm_num) one_pos]
    norm_num
  exact ⟨hsub, subsonic_lt_modulatedModulus (by norm_num) (by norm_num) one_pos hsub φ,
    subsonic_modulatedModulus_sub_ne_zero (by norm_num) (by norm_num) one_pos hsub φ⟩

end Papers.arxiv_2111_11648
