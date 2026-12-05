module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyan Ding, Qin Li, "Constrained Ensemble
   Langevin Monte Carlo", arXiv:2102.04279 (v4), https://arxiv.org/abs/2102.04279, DOI:
   https://doi.org/10.3934/fods.2021034. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2102_04279.CEnLMCDiscError
public import Papers.arxiv_2102_04279.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Papers.arxiv_2102_04279.CEnLMCVariance

/-!
# CEnLMC Gradient Error Bounds and Convergence Toward Classical LMC

Completes the gradient-error analysis of Constrained Ensemble Langevin Monte Carlo (CEnLMC) and
proves its `L^1` trajectory coupling bounds against classical LMC (Theorem 3.2,
`thm:convergenceofCEnLMC_z`) and Corollary 1 (`cor:disxznonconvex`, eq. (39)) with the exponent
repair.

## Main declarations

* `cEnLMC_fluctuation_integrable_and_le`, `cEnLMC_fluctuation_integral_le`: neighbor-dependent
  `L^1` bound on the zero-mean gradient fluctuation `cEnLMCFluctAt`.
* `cEnLMC_error_integrable_and_le`, `cEnLMC_error_integral_le`: Lemma 5.1 (`lem:E^m_i`) `L^1`
  gradient approximation error bound.
* `cEnLMC_dist_lmc_nonconvex`, `cEnLMC_dist_lmc_stronglyConvex`: Theorem 3.2
  (`thm:convergenceofCEnLMC_z`, eqs. (37)–(38)) `L^1` coupling bounds (non-convex and `μ`-strongly
  convex).
* `cEnLMC_dist_lmc_cor_repaired`, `cEnLMC_dist_lmc_cor_literal`,
  `cor_onecondition_literal_not_uniform`: repaired `(√2 + 1)ε` Corollary 1, literal eq. (39)
  (`eqn:onecondition`) bound, and exponent discrepancy witness as `R2` grows.
* `cEnLMC_stronglyConvex_nonvacuous`: `d = 2, N = 2` joint satisfiability witness.

## Source correspondence (`arXiv:2102.04279v4`, `submit_revision.tex`)

* `lem:E^m_i` (Lemma 5.1), `eqn:prop:bound` -> `cEnLMC_fluctuation_integral_le`,
  `cEnLMC_error_integral_le`.
* `thm:convergenceofCEnLMC_z` (Theorem 3.2), `eqn:thm:disxznonconvex` (eq. (37)),
  `eqn:thm:disxz` (eq. (38)) -> `cEnLMC_dist_lmc_nonconvex`, `cEnLMC_dist_lmc_stronglyConvex`.
* `cor:disxznonconvex` (Corollary 1), `eqn:onecondition` (eq. (39)), `eqn:thm:disxzcor` ->
  `cEnLMC_dist_lmc_cor_repaired`, `cEnLMC_dist_lmc_cor_literal`,
  `cor_onecondition_literal_not_uniform`.

## Formalization Notes

In Corollary 1 (`cor:disxznonconvex`, eq. (39), `eqn:onecondition`, `submit_revision.tex:566-575`),
the exponential factor in `N^*` has denominator `2(1 - ρ)h`, leaving an uncancelled factor
`exp(R_2(R_2 + R_1)/(4h))` (`cEnLMC_dist_lmc_cor_literal`, `cor_onecondition_literal_not_uniform`).
Removing the factor of `2` gives the uniform `(√2 + 1)ε` bound (`cEnLMC_dist_lmc_cor_repaired`).
-/

public section

namespace Papers.arxiv_2102_04279

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open PaperLib.Optimization.FirstOrder (hasGradientAt_iff_hasFDerivAt_innerSL)
open scoped ENNReal RealInnerProductSpace

/-! ### Private Algebraic, Conditioning, and Smoothness Helpers -/

private lemma integral_le_sqrt_mul_exp_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hU : Integrable U P)
    (hU2 : Integrable (fun ω ↦ (U ω) ^ 2) P) {A B C : ℝ} (hA : 0 ≤ A)
    (hle : ∫ ω, (U ω) ^ 2 ∂P ≤ A * Real.exp B * C) :
    ∫ ω, U ω ∂P ≤ √A * Real.exp (B / 2) * √C := by
  have hsq := (sq_integral_le_integral_sq_of_prob hU hU2).trans hle
  have hexp : √(Real.exp B) = Real.exp (B / 2) := by
    rw [show Real.exp B = (Real.exp (B / 2)) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
      Real.sqrt_sq (Real.exp_pos _).le]
  refine (Real.le_sqrt_of_sq_le hsq).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg hA (Real.exp_pos _).le), Real.sqrt_mul hA, hexp]

private lemma integral_inv_neighbors_ite_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf Nstar L : ℝ}
    (hNstar : 0 < Nstar) {hL : 0 ≤ L} (hf_diff : Differentiable ℝ f)
    (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f))
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    ∫ ω, (if Nstar ≤ (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)
      then (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)⁻¹ else 0) ∂P ≤ Nstar⁻¹ := by
  classical
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  let N_fn : Ω → ℝ := fun ω ↦ (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
    (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)
  have hN_meas : Measurable N_fn := by
    cases m with
    | zero => simp [N_fn, cEnLMCNeighborsAt_zero]
    | succ k =>
      simp only [N_fn, cEnLMCNeighborsAt_succ]
      exact measurable_from_top.comp ((measurable_cEnLMCNeighbors R2 i).comp
        (measurable_cEnLMCDrift hf_diff.continuous.measurable hf_lip.continuous.measurable
          h η R1 R2 Mf Nstar hNoise.measurable_x0 hNoise.measurable_xi (k + 1)))
  let φ : Ω → ℝ := fun ω ↦ if Nstar ≤ N_fn ω then (N_fn ω)⁻¹ else 0
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurableSet_le measurable_const hN_meas) hN_meas.inv measurable_const
  have hpt_le : ∀ ω, φ ω ≤ Nstar⁻¹ := fun ω ↦ by
    dsimp only [φ]; split_ifs with hle
    · exact inv_anti₀ hNstar hle
    · exact inv_nonneg.2 hNstar.le
  have hφ_int : Integrable φ P := Integrable.of_bound hφ_meas.aestronglyMeasurable Nstar⁻¹
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (by dsimp only [φ]; split_ifs <;> positivity)]; exact hpt_le ω)
  exact (integral_mono hφ_int (integrable_const Nstar⁻¹) hpt_le).trans_eq (by simp)

private lemma hasLipschitzGrad_of_diff_lip {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL⟩ (gradient f)) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt,
    fun x y ↦ by have h := hf_lip.dist_le_mul x y; rwa [dist_eq_norm, dist_eq_norm] at h⟩

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : 0 < d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h ↦ by
    have := congr_fun (congrArg WithLp.ofLp h) ⟨0, hd⟩
    simp [EuclideanSpace.single] at this⟩⟩

/-! ### Lemma 5.1: Combined Fluctuation and Headline Error Bounds -/

/-- Integrability and neighbor-dependent `L^1` bound for the centered fluctuation
`cEnLMCFluctAt` of the CEnLMC gradient error. -/
theorem cEnLMC_fluctuation_integrable_and_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2)
    (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_min : ∀ x, fStar ≤ f x) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ ‖cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ m i ω‖) P ∧
      ∫ ω, ‖cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ m i ω‖ ∂P ≤
        (√(2 * R1 ^ d * (d : ℝ) ^ 2 * L * (Mf - fStar) / η ^ d) +
          √(R1 ^ d * (d : ℝ) ^ 2 * L ^ 2 * η ^ 2 / η ^ d)) *
          Real.exp (R2 * (R2 + R1) / (2 * h)) *
          √(∫ ω, (if Nstar ≤ (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
              (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)
            then (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
              (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)⁻¹ else 0) ∂P) := by
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  cases m with
  | zero =>
    simp only [cEnLMCFluctAt_zero, norm_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  | succ k =>
    have hf_m := hf_diff.continuous.measurable
    have hgf_m := hf_lip.continuous.measurable
    let E_ens : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i -
        gradient f (cEnLMCPos f h η R1 R2 Mf Nstar
          (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i)
    let E_disc : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      (cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i -
        cEnLMCForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i) -
        cEnLMCDiscBias f h η R1 R2 Mf Nstar x0 ξ (k + 1) i ω
    have hens := cEnLMC_ensembleError_integrable_and_sq_le hd hh hη hR1 hηR2 hMf hNstar hL
      hf_diff hf_lip hf_min hNoise (by omega : 1 ≤ k + 1) i
    have hdisc := cEnLMC_discFluct_integrable_and_sq_le (Mf := Mf) hd hh hη hR1 hηR2 hNstar
      hf_diff hf_lip hNoise (by omega : 1 ≤ k + 1) i
    have hpt : ∀ ω, ‖cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ (k + 1) i ω‖ ≤
        ‖E_ens ω‖ + ‖E_disc ω‖ := fun ω ↦ by
      rw [show cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ (k + 1) i ω = E_disc ω - E_ens ω by
        rw [cEnLMCFluctAt_def, cEnLMCErrorAt_def]; dsimp only [E_disc, E_ens]; abel, add_comm]
      exact norm_sub_le _ _
    have hfluct_int : Integrable
        (fun ω ↦ ‖cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ (k + 1) i ω‖) P :=
      (hens.1.add hdisc.1).mono' (measurable_cEnLMCFluctAt hf_m hgf_m h η R1 R2 Mf Nstar
        hNoise.measurable_x0 hNoise.measurable_xi (k + 1) i).norm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)
    have h1 := integral_le_sqrt_mul_exp_mul_sqrt hens.1 hens.2.1 (by positivity) hens.2.2
    have h2 := integral_le_sqrt_mul_exp_mul_sqrt hdisc.1 hdisc.2.1 (by positivity) hdisc.2.2
    have hsum : ∫ ω, ‖cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ (k + 1) i ω‖ ∂P ≤
        ∫ ω, (‖E_ens ω‖ + ‖E_disc ω‖) ∂P := integral_mono hfluct_int (hens.1.add hdisc.1) hpt
    rw [integral_add hens.1 hdisc.1] at hsum
    refine ⟨hfluct_int, hsum.trans ((add_le_add h1 h2).trans_eq ?_)⟩
    rw [div_div, mul_comm h 2]; ring

/-- Neighbor-dependent `L^1` bound on the centered fluctuation `cEnLMCFluctAt`. -/
theorem cEnLMC_fluctuation_integral_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2)
    (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_min : ∀ x, fStar ≤ f x) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    ∫ ω, ‖cEnLMCFluctAt f h η R1 R2 Mf Nstar x0 ξ m i ω‖ ∂P ≤
      (√(2 * R1 ^ d * (d : ℝ) ^ 2 * L * (Mf - fStar) / η ^ d) +
        √(R1 ^ d * (d : ℝ) ^ 2 * L ^ 2 * η ^ 2 / η ^ d)) *
        Real.exp (R2 * (R2 + R1) / (2 * h)) *
        √(∫ ω, (if Nstar ≤ (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
            (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)
          then (cEnLMCNeighborsAt f h η R1 R2 Mf Nstar
            (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i : ℝ)⁻¹ else 0) ∂P) :=
  (cEnLMC_fluctuation_integrable_and_le hd hh hη hR1 hηR2 hMf hNstar hL
    hf_diff hf_lip hf_min hNoise m i).2

/-- Integrability and `L^1` bound (`lem:E^m_i`) for the CEnLMC force approximation error
`cEnLMCErrorAt`. -/
theorem cEnLMC_error_integrable_and_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2)
    (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_min : ∀ x, fStar ≤ f x) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ ‖cEnLMCErrorAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖) P ∧
      ∫ ω, ‖cEnLMCErrorAt f h η R1 R2 Mf Nstar
          (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P ≤
        √(2 * R1 ^ d * L * (Mf - fStar) * (d : ℝ) ^ 2 / (η ^ d * Nstar)) *
          Real.exp (R2 * (R2 + R1) / (2 * h)) + L * η * (d : ℝ) := by
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  cases m with
  | zero =>
    simp only [cEnLMCErrorAt_zero, norm_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  | succ k =>
    have hf_m := hf_diff.continuous.measurable
    have hgf_m := hf_lip.continuous.measurable
    let E_ens : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i -
        gradient f (cEnLMCPos f h η R1 R2 Mf Nstar
          (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i)
    let E_fd : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      cEnLMCExactForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i -
        cEnLMCForceAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i
    have hens := cEnLMC_ensembleError_integrable_and_sq_le hd hh hη hR1 hηR2 hMf hNstar hL
      hf_diff hf_lip hf_min hNoise (by omega : 1 ≤ k + 1) i
    have hfd := cEnLMC_discError_integrable_and_le (f := f) (R1 := R1) (R2 := R2)
      (Mf := Mf) (Nstar := Nstar) hh hη hf_diff hf_lip hNoise (k + 1) i
    have hpt : ∀ ω, ‖cEnLMCErrorAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i‖ ≤ ‖E_ens ω‖ + ‖E_fd ω‖ := fun ω ↦ by
      rw [show cEnLMCErrorAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i =
        E_fd ω - E_ens ω by rw [cEnLMCErrorAt_def]; dsimp only [E_fd, E_ens]; abel, add_comm]
      exact norm_sub_le _ _
    have herr_int : Integrable (fun ω ↦ ‖cEnLMCErrorAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) (k + 1) i‖) P :=
      (hens.1.add hfd.1).mono' (measurable_cEnLMCErrorAt hf_m hgf_m h η R1 R2 Mf Nstar
        hNoise.measurable_x0 hNoise.measurable_xi (k + 1) i).norm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)
    have hIN_le := integral_inv_neighbors_ite_le (f := f) (h := h) (η := η) (R1 := R1)
      (R2 := R2) (Mf := Mf) hNstar hf_diff hf_lip hNoise (k + 1) i
    have h1 : ∫ ω, ‖E_ens ω‖ ∂P ≤
        √(2 * R1 ^ d * L * (Mf - fStar) * (d : ℝ) ^ 2 / (η ^ d * Nstar)) *
          Real.exp (R2 * (R2 + R1) / (2 * h)) := by
      refine ((integral_le_sqrt_mul_exp_mul_sqrt hens.1 hens.2.1 (by positivity)
        hens.2.2).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hIN_le)
          (by positivity))).trans_eq ?_
      rw [mul_assoc, mul_comm (Real.exp _), ← mul_assoc, ← Real.sqrt_mul (by positivity),
        div_div, mul_comm h 2]
      congr 2; ring
    have hsum : ∫ ω, ‖cEnLMCErrorAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun r j ↦ ξ r j ω) (k + 1) i‖ ∂P ≤
        ∫ ω, (‖E_ens ω‖ + ‖E_fd ω‖) ∂P := integral_mono herr_int (hens.1.add hfd.1) hpt
    rw [integral_add hens.1 hfd.1] at hsum
    exact ⟨herr_int, hsum.trans (add_le_add h1 (hfd.2.trans (half_le_self (by positivity))))⟩

/-- Lemma 5.1 (`lem:E^m_i`): `L^1` error bound for `cEnLMCErrorAt`. -/
theorem cEnLMC_error_integral_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2)
    (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_min : ∀ x, fStar ≤ f x) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    ∫ ω, ‖cEnLMCErrorAt f h η R1 R2 Mf Nstar
        (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P ≤
      √(2 * R1 ^ d * L * (Mf - fStar) * (d : ℝ) ^ 2 / (η ^ d * Nstar)) *
        Real.exp (R2 * (R2 + R1) / (2 * h)) + L * η * (d : ℝ) :=
  (cEnLMC_error_integrable_and_le hd hh hη hR1 hηR2 hMf hNstar hL
    hf_diff hf_lip hf_min hNoise m i).2

/-! ### Theorem 3.2: CEnLMC vs. Classical LMC Trajectory Distance Bounds -/

private lemma dist_lmc_induction_le {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar L α : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2)
    (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar) (hL : 0 < L) (hα : 0 ≤ α)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_min : ∀ x, fStar ≤ f x) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (i : Fin N)
    (hstep : ∀ x z : EuclideanSpace ℝ (Fin d),
      ‖(x - z) - h • (gradient f x - gradient f z)‖ ≤ α * ‖x - z‖)
    (u : ℕ → ℝ) (hu0 : 0 ≤ u 0)
    (hu_rec : ∀ n, α * u n + h *
      (√(2 * R1 ^ d * L * (Mf - fStar) * (d : ℝ) ^ 2 / (η ^ d * Nstar)) *
        Real.exp (R2 * (R2 + R1) / (2 * h)) + L * η * (d : ℝ)) ≤ u (n + 1))
    (m : ℕ) :
    Integrable (fun ω ↦ ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖) P ∧
      ∫ ω, ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
          lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P ≤ u m := by
  have : IsProbabilityMeasure P := hNoise.isProbabilityMeasure
  have hf_m := hf_diff.continuous.measurable
  have hgf_m := hf_lip.continuous.measurable
  let diff : ℕ → Ω → ℝ := fun r ω ↦
    ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) r i -
      lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) r i‖
  change Integrable (diff m) P ∧ ∫ ω, diff m ω ∂P ≤ u m
  induction m with
  | zero =>
    simp only [diff, cEnLMCPos_zero, lmcPos_zero, sub_self, norm_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, hu0⟩
  | succ n ih =>
    have herr := cEnLMC_error_integrable_and_le hd hh hη hR1 hηR2 hMf hNstar hL
      hf_diff hf_lip hf_min hNoise n i
    have hmeas : Measurable (diff (n + 1)) :=
      (((measurable_pi_apply i).comp (measurable_cEnLMCPos hf_m hgf_m h η R1 R2 Mf Nstar
        hNoise.measurable_x0 hNoise.measurable_xi (n + 1))).sub
        ((measurable_pi_apply i).comp (measurable_lmcPos hgf_m h
          hNoise.measurable_x0 hNoise.measurable_xi (n + 1)))).norm
    have hpt : ∀ ω, diff (n + 1) ω ≤ α * diff n ω + h *
        ‖cEnLMCErrorAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) n i‖ :=
      fun ω ↦ by
        dsimp only [diff]; rw [cEnLMCPos_sub_lmcPos_succ]
        calc ‖(_ - _) - h • (_ - _) + h • _‖
            ≤ ‖(_ - _) - h • (_ - _)‖ + ‖h • _‖ := norm_add_le _ _
          _ ≤ α * ‖_ - _‖ + h * ‖_‖ := by
              rw [norm_smul, Real.norm_of_nonneg hh.le]; exact add_le_add (hstep _ _) le_rfl
    have hint_dom := (ih.1.const_mul α).add (herr.1.const_mul h)
    have hint_n1 : Integrable (diff (n + 1)) P := hint_dom.mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)
    have hsum : ∫ ω, diff (n + 1) ω ∂P ≤ ∫ ω, (α * diff n ω + h *
        ‖cEnLMCErrorAt f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) n i‖) ∂P :=
      integral_mono hint_n1 hint_dom hpt
    refine ⟨hint_n1, hsum.trans ?_⟩
    rw [integral_add (ih.1.const_mul α) (herr.1.const_mul h), integral_const_mul,
      integral_const_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left ih.2 hα)
      (mul_le_mul_of_nonneg_left herr.2 hh.le)).trans (hu_rec n)

/-- Theorem 3.2, Part 1 (`thm:convergenceofCEnLMC_z`, eq. (37), `eqn:thm:disxznonconvex`): `L^1`
coupling
bound between CEnLMC and classical LMC for non-convex `L`-smooth potentials. -/
theorem cEnLMC_dist_lmc_nonconvex {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2)
    (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_min : ∀ x, fStar ≤ f x) {q0 : Measure (EuclideanSpace ℝ (Fin d))}
    {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖) P ∧
      ∫ ω, ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
          lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P ≤
        Real.exp (L * (m : ℝ) * h) *
          (√(2 * R1 ^ d * (Mf - fStar) * (d : ℝ) ^ 2 / (L * η ^ d * Nstar)) *
            Real.exp (R2 * (R2 + R1) / (2 * h)) + η * (d : ℝ)) := by
  let C_E : ℝ := √(2 * R1 ^ d * L * (Mf - fStar) * (d : ℝ) ^ 2 / (η ^ d * Nstar)) *
    Real.exp (R2 * (R2 + R1) / (2 * h)) + L * η * (d : ℝ)
  have hCE_nn : 0 ≤ C_E := by positivity
  let r : ℝ := 1 + L * h
  have hr_nn : 0 ≤ r := by positivity
  have hstep : ∀ x z : EuclideanSpace ℝ (Fin d),
      ‖(x - z) - h • (gradient f x - gradient f z)‖ ≤ r * ‖x - z‖ := fun x z ↦ by
    have hlip : ‖gradient f x - gradient f z‖ ≤ L * ‖x - z‖ := by
      have h1 := hf_lip.dist_le_mul x z; rwa [dist_eq_norm, dist_eq_norm] at h1
    calc ‖(x - z) - h • (gradient f x - gradient f z)‖
        ≤ ‖x - z‖ + ‖h • (gradient f x - gradient f z)‖ := norm_sub_le _ _
      _ ≤ ‖x - z‖ + h * (L * ‖x - z‖) := by
          rw [norm_smul, Real.norm_of_nonneg hh.le]; gcongr
      _ = r * ‖x - z‖ := by dsimp only [r]; ring
  have hres := dist_lmc_induction_le hd hh hη hR1 hηR2 hMf hNstar hL hr_nn hf_diff hf_lip hf_min
    hNoise i hstep (fun n ↦ (r ^ n - 1) * (C_E / L)) (by simp)
    (fun n ↦ le_of_eq (by dsimp only [r, C_E]; rw [pow_succ]; field_simp [hL.ne']; ring)) m
  refine ⟨hres.1, hres.2.trans ?_⟩
  have hexp_le : r ^ m ≤ Real.exp (L * (m : ℝ) * h) := by
    have h1 : r ≤ Real.exp (L * h) := by simpa [r, add_comm] using Real.add_one_le_exp (L * h)
    calc r ^ m ≤ (Real.exp (L * h)) ^ m := pow_le_pow_left₀ hr_nn h1 m
      _ = Real.exp (L * (m : ℝ) * h) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hdiv_eq : C_E / L =
      √(2 * R1 ^ d * (Mf - fStar) * (d : ℝ) ^ 2 / (L * η ^ d * Nstar)) *
        Real.exp (R2 * (R2 + R1) / (2 * h)) + η * (d : ℝ) := by
    dsimp only [C_E]
    rw [add_div, mul_div_right_comm, show L * η * (d : ℝ) / L = η * (d : ℝ) by field_simp [hL.ne'],
      div_eq_mul_inv, show L⁻¹ = √((L ^ 2)⁻¹) by rw [Real.sqrt_inv, Real.sqrt_sq hL.le],
      ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp [hL.ne']
  calc (r ^ m - 1) * (C_E / L) ≤ r ^ m * (C_E / L) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hCE_nn hL.le)
    _ ≤ Real.exp (L * (m : ℝ) * h) * (C_E / L) :=
        mul_le_mul_of_nonneg_right hexp_le (div_nonneg hCE_nn hL.le)
    _ = _ := by rw [hdiv_eq]

/-- Theorem 3.2, Part 2 (`thm:convergenceofCEnLMC_z`, eq. (38), `eqn:thm:disxz`):
parameter-uniform `L^1`
coupling bound between CEnLMC and classical LMC for `μ`-strongly convex, `L`-smooth potentials.
Holds for all `0 < h ≤ 1 / L` (in particular `h ≤ min(1/L, 1/d)`). -/
theorem cEnLMC_dist_lmc_stronglyConvex {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 Mf fStar Nstar μ L : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / L) (hη : 0 < η) (hR1 : 0 ≤ R1) (hηR2 : η ≤ R2)
    (hMf : fStar ≤ Mf) (hNstar : 0 < Nstar) (hμ : 0 < μ) (hL : 0 < L)
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_min : ∀ x, fStar ≤ f x)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖) P ∧
      ∫ ω, ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
          lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P ≤
        √(2 * R1 ^ d * (L / μ) * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar)) *
          Real.exp (R2 * (R2 + R1) / (2 * h)) + (L / μ) * η * (d : ℝ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  have hsmooth := hasLipschitzGrad_of_diff_lip hL.le hf_diff hf_lip
  have hμL : μ ≤ L := hf_sc.le_of_hasLipschitzGrad hsmooth
  have hh_step : h ≤ 2 / (μ + L) := hhL.trans <| by
    rw [one_div, le_div_iff₀ (add_pos hμ hL), inv_mul_le_iff₀ hL]; linarith
  have hcontr_nn : 0 ≤ 1 - μ * h := sub_nonneg.mpr <| by
    have : μ * h ≤ L * h := mul_le_mul_of_nonneg_right hμL hh.le
    have : L * h ≤ 1 := (le_div_iff₀' hL).mp hhL
    linarith
  let C_E : ℝ := √(2 * R1 ^ d * L * (Mf - fStar) * (d : ℝ) ^ 2 / (η ^ d * Nstar)) *
    Real.exp (R2 * (R2 + R1) / (2 * h)) + L * η * (d : ℝ)
  have hstep : ∀ x z : EuclideanSpace ℝ (Fin d),
      ‖(x - z) - h • (gradient f x - gradient f z)‖ ≤ (1 - μ * h) * ‖x - z‖ := fun x z ↦ by
    rw [show (x - z) - h • (gradient f x - gradient f z) =
      (x - h • gradient f x) - (z - h • gradient f z) by rw [smul_sub]; abel]
    exact TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
      hμ hL hf_sc hsmooth hh.le hh_step x z
  have hres := dist_lmc_induction_le hd hh hη hR1 hηR2 hMf hNstar hL hcontr_nn hf_diff hf_lip
    hf_min hNoise i hstep (fun _ ↦ C_E / μ) (div_nonneg (by positivity) hμ.le)
    (fun _ ↦ le_of_eq (by dsimp only [C_E]; field_simp [hμ.ne']; ring)) m
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  dsimp only [C_E]
  rw [add_div, mul_div_right_comm, show L * η * (d : ℝ) / μ = (L / μ) * η * (d : ℝ) by ring,
    div_eq_mul_inv, show μ⁻¹ = √((μ ^ 2)⁻¹) by rw [Real.sqrt_inv, Real.sqrt_sq hμ.le],
    ← Real.sqrt_mul (by positivity)]
  congr 2; field_simp [hμ.ne']

/-! ### Corollary 1: Repaired Uniform Bound, Literal Bound, and Exponent Witness -/

private lemma cor_sqrt_term_simplify {d : ℕ} {η R1 fStar μ L ε ρ t : ℝ}
    (hd : 0 < d) (hη : 0 < η) (hR1 : 0 < R1) (hμ : 0 < μ) (hL : 0 < L)
    (hε : 0 < ε) (hρ : ρ < 1) :
    let κ := L / μ
    let Nstar := (R1 ^ d * κ * (d : ℝ) ^ 2 / (μ * η ^ d * ε ^ 2)) ^ (1 / (1 - ρ)) * Real.exp t
    let Mf := Nstar ^ ρ + fStar
    0 < Nstar ∧ fStar < Mf ∧
      √(2 * R1 ^ d * κ * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar)) =
        √2 * ε * Real.exp (-t * (1 - ρ) / 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  let κ : ℝ := L / μ; have hκ : 0 < κ := div_pos hL hμ
  let A : ℝ := R1 ^ d * κ * (d : ℝ) ^ 2 / (μ * η ^ d * ε ^ 2); have hA : 0 < A := by positivity
  let Nstar : ℝ := A ^ (1 / (1 - ρ)) * Real.exp t
  have hNstar_pos : 0 < Nstar := mul_pos (Real.rpow_pos_of_pos hA _) (Real.exp_pos t)
  let Mf : ℝ := Nstar ^ ρ + fStar
  have hMf_gt : fStar < Mf := by dsimp only [Mf]; linarith [Real.rpow_pos_of_pos hNstar_pos ρ]
  have hNpow : Nstar ^ (1 - ρ) = A * Real.exp (t * (1 - ρ)) := by
    dsimp only [Nstar]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos hA _).le (Real.exp_pos t).le, ← Real.rpow_mul hA.le,
      one_div_mul_cancel h1ρ.ne', Real.rpow_one, Real.rpow_def_of_pos (Real.exp_pos t),
      Real.log_exp]
  have hNratio : (Mf - fStar) / Nstar = (Nstar ^ (1 - ρ))⁻¹ := by
    dsimp only [Mf]; rw [add_sub_cancel_right, Real.rpow_sub hNstar_pos 1 ρ, Real.rpow_one, inv_div]
  have hinner : 2 * R1 ^ d * κ * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar) =
      2 * ε ^ 2 * Real.exp (-(t * (1 - ρ))) := by
    rw [show 2 * R1 ^ d * κ * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar) =
      (2 * R1 ^ d * κ * (d : ℝ) ^ 2 / (μ * η ^ d)) * ((Mf - fStar) / Nstar) by ring,
      hNratio, hNpow, mul_inv, Real.exp_neg]
    dsimp only [A]; field_simp [hR1.ne', hκ.ne', hd_pos.ne', hμ.ne', hη.ne', hε.ne']
  refine ⟨hNstar_pos, hMf_gt, ?_⟩
  rw [hinner, show Real.exp (-(t * (1 - ρ))) = (Real.exp (-t * (1 - ρ) / 2)) ^ 2 by
    rw [sq, ← Real.exp_add]; congr 1; ring, Real.sqrt_mul (by positivity),
    Real.sqrt_mul zero_le_two, Real.sqrt_sq hε.le, Real.sqrt_sq (Real.exp_pos _).le]

private lemma cor_dist_lmc_of_exp {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 fStar μ L ε ρ t : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / L) (hη : 0 < η) (hR1 : 0 < R1) (hηR2 : η ≤ R2)
    (hμ : 0 < μ) (hL : 0 < L) (hε : 0 < ε) (hρ : ρ < 1)
    (hη_lt : η < ε / ((L / μ) * (d : ℝ)))
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_min : ∀ x, fStar ≤ f x)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    let κ := L / μ
    let Nstar := (R1 ^ d * κ * (d : ℝ) ^ 2 / (μ * η ^ d * ε ^ 2)) ^ (1 / (1 - ρ)) * Real.exp t
    let Mf := Nstar ^ ρ + fStar
    ∫ ω, ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P ≤
      (√2 * (Real.exp (-t * (1 - ρ) / 2) * Real.exp (R2 * (R2 + R1) / (2 * h))) + 1) * ε := by
  intro κ Nstar Mf
  have hsim := cor_sqrt_term_simplify hd hη hR1 hμ hL hε hρ (fStar := fStar) (t := t)
  have hsc := (cEnLMC_dist_lmc_stronglyConvex hd hh hhL hη hR1.le hηR2 hsim.2.1.le hsim.1
    hμ hL hf_diff hf_lip hf_sc hf_min hNoise m i).2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2_le : (L / μ) * η * (d : ℝ) ≤ ε := by
    rw [mul_right_comm]
    exact ((lt_div_iff₀' (mul_pos (div_pos hL hμ) hd_pos)).mp hη_lt).le
  refine hsc.trans ?_
  rw [hsim.2.2, mul_assoc (√2 * ε), mul_right_comm √2 ε]; linarith

/-- Repaired Corollary 1 (`cor:disxznonconvex`): setting the exponential factor in `Nstar` with
denominator `(1 - ρ) * h` (without the spurious factor of `2`) cancels the exponential
amplification and gives the uniform bound `(√2 + 1) * ε` independent of all parameters. -/
theorem cEnLMC_dist_lmc_cor_repaired {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 fStar μ L ε ρ : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / L) (hη : 0 < η) (hR1 : 0 < R1) (hηR2 : η ≤ R2)
    (hμ : 0 < μ) (hL : 0 < L) (hε : 0 < ε) (hρ : ρ < 1)
    (hη_lt : η < ε / ((L / μ) * (d : ℝ)))
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_min : ∀ x, fStar ≤ f x)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    let κ := L / μ
    let Nstar := (R1 ^ d * κ * (d : ℝ) ^ 2 / (μ * η ^ d * ε ^ 2)) ^ (1 / (1 - ρ)) *
      Real.exp (R2 * (R2 + R1) / ((1 - ρ) * h))
    let Mf := Nstar ^ ρ + fStar
    ∫ ω, ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P ≤ (√2 + 1) * ε := by
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ).ne'
  refine (cor_dist_lmc_of_exp hd hh hhL hη hR1 hηR2 hμ hL hε hρ hη_lt hf_diff hf_lip
    hf_sc hf_min hNoise m i (fStar := fStar)
    (t := R2 * (R2 + R1) / ((1 - ρ) * h))).trans_eq ?_
  rw [← Real.exp_add, show -(R2 * (R2 + R1) / ((1 - ρ) * h)) * (1 - ρ) / 2 +
    R2 * (R2 + R1) / (2 * h) = 0 by field_simp [h1ρ, hh.ne']; ring, Real.exp_zero, mul_one]

/-- Literal `eqn:onecondition` bound: substituting the paper's literal `Nstar` with exponent
denominator `2 * (1 - ρ) * h` into `eqn:thm:disxz` yields the parameter-dependent bound
`(√2 * exp(R2 * (R2 + R1) / (4 * h)) + 1) * ε`. -/
theorem cEnLMC_dist_lmc_cor_literal {d N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {h η R1 R2 fStar μ L ε ρ : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hhL : h ≤ 1 / L) (hη : 0 < η) (hR1 : 0 < R1) (hηR2 : η ≤ R2)
    (hμ : 0 < μ) (hL : 0 < L) (hε : 0 < ε) (hρ : ρ < 1)
    (hη_lt : η < ε / ((L / μ) * (d : ℝ)))
    (hf_diff : Differentiable ℝ f) (hf_lip : LipschitzWith ⟨L, hL.le⟩ (gradient f))
    (hf_sc : StrongConvexOn Set.univ μ f) (hf_min : ∀ x, fStar ≤ f x)
    {q0 : Measure (EuclideanSpace ℝ (Fin d))} {x0 : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin d)} {P : Measure Ω}
    (hNoise : IsParticleNoise q0 x0 ξ P) (m : ℕ) (i : Fin N) :
    let κ := L / μ
    let Nstar := (R1 ^ d * κ * (d : ℝ) ^ 2 / (μ * η ^ d * ε ^ 2)) ^ (1 / (1 - ρ)) *
      Real.exp (R2 * (R2 + R1) / (2 * (1 - ρ) * h))
    let Mf := Nstar ^ ρ + fStar
    ∫ ω, ‖cEnLMCPos f h η R1 R2 Mf Nstar (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i -
        lmcPos f h (fun j ↦ x0 j ω) (fun k j ↦ ξ k j ω) m i‖ ∂P ≤
      (√2 * Real.exp (R2 * (R2 + R1) / (4 * h)) + 1) * ε := by
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ).ne'
  refine (cor_dist_lmc_of_exp hd hh hhL hη hR1 hηR2 hμ hL hε hρ hη_lt hf_diff hf_lip
    hf_sc hf_min hNoise m i (fStar := fStar)
    (t := R2 * (R2 + R1) / (2 * (1 - ρ) * h))).trans_eq ?_
  rw [← Real.exp_add, show -(R2 * (R2 + R1) / (2 * (1 - ρ) * h)) * (1 - ρ) / 2 +
    R2 * (R2 + R1) / (2 * h) = R2 * (R2 + R1) / (4 * h) by field_simp [h1ρ, hh.ne']; ring]

/-- Exponent discrepancy witness (`cor:disxznonconvex`, `eqn:onecondition`): for any real
constant `C`, there exists `R2 ≥ max η 1` (hence `R2 ≥ 1`) such that the literal substitution
of `eqn:onecondition` into the first term of `eqn:thm:disxz` yields a residual factor
`ε * Real.exp (R2 * (R2 + R1) / (4 * h)) > C * ε`. -/
theorem cor_onecondition_literal_not_uniform {d : ℕ} (hd : 0 < d)
    {h η R1 fStar μ L ε ρ C : ℝ} (hh : 0 < h) (hη : 0 < η) (hR1 : 0 < R1)
    (hμ : 0 < μ) (hL : 0 < L) (hε : 0 < ε) (hρ : ρ < 1) :
    ∃ R2 : ℝ, max η 1 ≤ R2 ∧
      let κ := L / μ
      let Nstar := (R1 ^ d * κ * (d : ℝ) ^ 2 / (μ * η ^ d * ε ^ 2)) ^ (1 / (1 - ρ)) *
        Real.exp (R2 * (R2 + R1) / (2 * (1 - ρ) * h))
      let Mf := Nstar ^ ρ + fStar
      0 < Nstar ∧ fStar < Mf ∧
      √(2 * R1 ^ d * κ * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar)) *
          Real.exp (R2 * (R2 + R1) / (2 * h)) =
        √2 * ε * Real.exp (R2 * (R2 + R1) / (4 * h)) ∧
      C * ε < ε * Real.exp (R2 * (R2 + R1) / (4 * h)) ∧
      C * ε < √(2 * R1 ^ d * κ * (Mf - fStar) * (d : ℝ) ^ 2 / (μ * η ^ d * Nstar)) *
        Real.exp (R2 * (R2 + R1) / (2 * h)) := by
  let R2 : ℝ := max (max η 1) (4 * h * C + 1)
  have hR2_max : max η 1 ≤ R2 := le_max_left _ _
  have hR2_1 : 1 ≤ R2 := (le_max_right η 1).trans hR2_max
  have hsim := cor_sqrt_term_simplify hd hη hR1 hμ hL hε hρ
    (fStar := fStar) (t := R2 * (R2 + R1) / (2 * (1 - ρ) * h))
  have h1ρ : 1 - ρ ≠ 0 := (sub_pos.mpr hρ).ne'
  have hexp_rem :
      Real.exp (-(R2 * (R2 + R1) / (2 * (1 - ρ) * h)) * (1 - ρ) / 2) *
        Real.exp (R2 * (R2 + R1) / (2 * h)) = Real.exp (R2 * (R2 + R1) / (4 * h)) := by
    rw [← Real.exp_add]; congr 1; field_simp [h1ρ, hh.ne']; ring
  have hquad_gt : 4 * h * C < R2 * (R2 + R1) := calc
    4 * h * C < 4 * h * C + 1 := by linarith
    _ ≤ R2 := le_max_right _ _
    _ = R2 * 1 := (mul_one R2).symm
    _ ≤ R2 * (R2 + R1) := mul_le_mul_of_nonneg_left (by linarith) (zero_lt_one.trans_le hR2_1).le
  have hexp_gt : C < Real.exp (R2 * (R2 + R1) / (4 * h)) :=
    ((lt_div_iff₀' (by positivity : 0 < 4 * h)).mpr hquad_gt).trans_le
      (by linarith [Real.add_one_le_exp (R2 * (R2 + R1) / (4 * h))])
  have hCε_lt : C * ε < ε * Real.exp (R2 * (R2 + R1) / (4 * h)) := by
    rw [mul_comm C ε]; exact mul_lt_mul_of_pos_left hexp_gt hε
  have hle_sqrt2 : ε * Real.exp (R2 * (R2 + R1) / (4 * h)) ≤
      √2 * ε * Real.exp (R2 * (R2 + R1) / (4 * h)) := by
    rw [mul_assoc √2]
    exact le_mul_of_one_le_left (mul_pos hε (Real.exp_pos _)).le
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  refine ⟨R2, hR2_max, hsim.1, hsim.2.1, ?_, hCε_lt, ?_⟩
  · rw [hsim.2.2, mul_assoc (√2 * ε), hexp_rem]
  · rw [hsim.2.2, mul_assoc (√2 * ε), hexp_rem]; exact hCε_lt.trans_le hle_sqrt2

/-- Non-degenerate (`d = 2, N = 2`) joint satisfiability witness for the Theorem 3.2 and
Corollary 1 hypotheses using `f(x) = ‖x‖ ^ 2 / 2` (`μ = L = 1`) and standard Gaussian
initialization. -/
theorem cEnLMC_stronglyConvex_nonvacuous :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (x0 : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2))
      (ξ : ℕ → Fin 2 → Ω → EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsParticleNoise (stdGaussian (EuclideanSpace ℝ (Fin 2))) x0 ξ P ∧
      Differentiable ℝ f ∧ LipschitzWith ⟨1, zero_le_one⟩ (gradient f) ∧
      StrongConvexOn Set.univ 1 f ∧ (∀ x, 0 ≤ f x) ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ min (1 / 1) (1 / (2 : ℝ)) ∧
      (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 ∧ max (1 / 4 : ℝ) 1 ≤ 1 ∧ (0 : ℝ) < 1 := by
  obtain ⟨Ω, mΩ, P, x0, ξ, hNoise⟩ :=
    exists_isParticleNoise 2 2 (stdGaussian (EuclideanSpace ℝ (Fin 2)))
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  have hsmooth : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_grad : ∀ x, HasGradientAt f x x := fun x ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hsmooth.hasFDerivAt x)
  have hf_diff : Differentiable ℝ f := fun x ↦ (hf_grad x).differentiableAt
  have hgrad_id : gradient f = id := funext fun x ↦ (hf_grad x).gradient
  have hf_sc : StrongConvexOn Set.univ 1 f := by
    simpa [f, div_eq_inv_mul] using
      TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) 1
  exact ⟨Ω, mΩ, P, x0, ξ, f, hNoise, hf_diff, hgrad_id ▸ LipschitzWith.id, hf_sc,
    fun x ↦ by dsimp only [f]; positivity, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

end

end Papers.arxiv_2102_04279
