module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_12590.SecondOrderEnergy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Erratum Item 4 Counterexample for Corollary 5.1 (`arXiv:2102.12590v1`, `main.tex:870`)

This module separates the concrete Sobolev-space counterexample
`Papers.«arxiv-2102.12590».errata_corollary51_rho_counterexample` for Corollary 5.1
(`main.tex:870`), showing that the printed factor `2 / ρ₁` fails when `ρ₁ = 2` and `ρ₂ = 1`,
whereas `2 / ρ₂` holds.
-/

public section

namespace Papers.arxiv_2102_12590

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

/-- **Errata Item 4 Counterexample** (`main.tex:870`, `arXiv:2102.12590v1`):
In `main.tex:870`, `∫_0^L (ψ_{tt}^2 + ψ_{0xx}^2) dx ≤ (2 / ρ₁) E_*(t) + ∫_0^L ψ_{0xx}^2 dx`
is printed with `2 / ρ₁` instead of `2 / ρ₂`. When `ρ₁ = 2` and `ρ₂ = 1`,
`‖ψ_{tt}‖² = 2 E_*(t) > (2 / ρ₁) E_*(t)`. -/
theorem errata_corollary51_rho_counterexample :
    ∃ (P : BresseParams) (g : ℝ → ℝ) (ψ : ℝ → SpaceH2 P.L),
      P.UnequalWaveSpeeds ∧
      ‖dttL2 ψ 0‖ ^ 2 ≤ (2 / P.ρ₂) * energyStar P g (fun _ ↦ 0) ψ (fun _ ↦ 0) 0 ∧
      (2 / P.ρ₁) * energyStar P g (fun _ ↦ 0) ψ (fun _ ↦ 0) 0 < ‖dttL2 ψ 0‖ ^ 2 := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := Real.isFiniteMeasure_restrict_Ioo 0 1
  let P : BresseParams :=
    { L := 1, l := 1, k₁ := 1, k₂ := 2, k₃ := 1, ρ₁ := 2, ρ₂ := 1,
      hL := zero_lt_one, hl := zero_lt_one, hk₁ := zero_lt_one, hk₂ := zero_lt_two,
      hk₃ := zero_lt_one, hρ₁ := zero_lt_two, hρ₂ := zero_lt_one }
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t)
  have hmem1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_const (1 : ℝ)
  let oneL2 : SpaceL2 1 := hmem1.toLp (fun _ ↦ (1 : ℝ))
  have hone_norm : ‖oneL2‖ = 1 := by
    have he : eLpNorm (oneL2 : ℝ → ℝ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) = 1 := by
      rw [eLpNorm_congr_ae hmem1.coeFn_toLp,
        eLpNorm_const (c := (1 : ℝ)) (p := 2) (μ := volume.restrict (Ioo (0 : ℝ) 1))
          (by norm_num) (by norm_num)]
      simp [Real.volume_Ioo]
    simp [Lp.norm_def, he]
  have hweak0 : TauCeti.HasWeakFDerivOn volume (intervalOpens 1) oneL2
      (fun x ↦ innerSL ℝ ((0 : SpaceL2 1) x)) := by
    have hf : ∀ x : ℝ, fderiv ℝ (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := fun x ↦
      (hasFDerivAt_const (1 : ℝ) x).fderiv
    have hbase : TauCeti.HasWeakFDerivOn volume (intervalOpens 1)
        (fun _ : ℝ ↦ (1 : ℝ)) (fderiv ℝ (fun _ : ℝ ↦ (1 : ℝ))) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        (by rw [show fderiv ℝ (fun _ : ℝ ↦ (1 : ℝ)) = 0 from funext hf]
            exact locallyIntegrableOn_zero)
        fun _ _ ↦ differentiableAt_const _
    refine (hbase.congr_ae hmem1.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx
    rw [hf x, hx]; exact ContinuousLinearMap.ext fun y ↦ by simp
  let oneH1 : SpaceH1 1 := TauCeti.W1p.mk oneL2 0 hweak0
  let oneWkp1 : TauCeti.Wkp volume (intervalOpens 1) 2 1 := oneH1
  have honeH1_val : h1ValL 1 oneH1 = oneL2 := by
    rw [h1ValL_apply]; exact TauCeti.W1p.value_mk _ _ _
  have honeH1_grad : h1DerivL 1 oneH1 = 0 := by
    rw [h1DerivL_apply]; exact TauCeti.W1p.gradient_mk _ _ _
  have hweak_ig : TauCeti.HasWeakFDerivOn volume (intervalOpens 1)
      (TauCeti.Wkp.iteratedGradient 0 oneWkp1)
      (0 : Lp (TauCeti.IteratedGradient ℝ 1) 2 (volume.restrict (intervalOpens 1 : Set ℝ))) := by
    rw [TauCeti.Wkp.iteratedGradient_zero]
    have hf : ∀ x : ℝ, fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := fun x ↦
      (hasFDerivAt_const (0 : ℝ) x).fderiv
    have hbase : TauCeti.HasWeakFDerivOn volume (intervalOpens 1)
        (fun _ : ℝ ↦ (0 : ℝ)) (fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ))) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        (by rw [show fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) = 0 from funext hf]
            exact locallyIntegrableOn_zero)
        fun _ _ ↦ differentiableAt_const _
    have hgrad0 : (TauCeti.W1p.gradient oneH1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun _ : ℝ ↦ (0 : ℝ) := by
      rw [← h1DerivL_apply, honeH1_grad]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))
    refine (hbase.congr_ae hgrad0.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_zero (TauCeti.IteratedGradient ℝ 1) 2
      (volume.restrict (Ioo (0 : ℝ) 1))] with x hx
    rw [hf x, hx]; exact ContinuousLinearMap.ext fun y ↦ by simp
  let uH2 : SpaceH2 1 := TauCeti.Wkp.mk 0 oneWkp1 0 hweak_ig
  have huH2_toH1 : h2ToH1L 1 uH2 = oneH1 := by
    rw [h2ToH1L_apply, TauCeti.Wkp.firstOrder_succ, TauCeti.Wkp.lowerOrder_mk,
      TauCeti.Wkp.firstOrder_zero]
  let ψ_traj : ℝ → SpaceH2 1 := fun t ↦ (t ^ 2 / 2) • uH2
  have hdt : ∀ t ≥ 0, dtH1 ψ_traj t = t • oneH1 := fun t ht ↦ by
    rw [dtH1_def]
    have hd0 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 2) t t := by
      have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (t + t) t := by
        have hmul := ((hasDerivAt_id t).mul (hasDerivAt_id t)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun τ ↦ sq τ)
        simpa [one_mul, mul_one] using hmul
      simpa [two_mul] using hsq.div_const 2
    have hd1 : HasDerivAt (fun τ ↦ h2ToH1L 1 (ψ_traj τ)) (t • oneH1) t :=
      ((hd0.smul_const (h2ToH1L 1 uH2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ by dsimp only [ψ_traj]; rw [map_smul])).congr_deriv
        (by rw [huH2_toH1])
    exact (hd1.hasDerivWithinAt (s := Ici 0)).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hdtt0 : dtL2 (dtH1 ψ_traj) 0 = oneL2 := by
    rw [dtL2_def]
    have hd0 : HasDerivWithinAt (fun τ : ℝ ↦ τ • oneL2) ((1 : ℝ) • oneL2) (Ici 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const oneL2).hasDerivWithinAt
    have hd1 : HasDerivWithinAt (fun τ ↦ h1ValL 1 (dtH1 ψ_traj τ)) oneL2 (Ici 0) 0 :=
      (hd0.congr (fun τ hτ ↦ by rw [hdt τ hτ, map_smul, honeH1_val])
        (by rw [hdt 0 le_rfl, map_smul, honeH1_val])).congr_deriv (one_smul ℝ oneL2)
    exact hd1.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have hdt_zero_0 : dtL2 (dtH1 (fun _ : ℝ ↦ (0 : SpaceH2 1))) 0 = 0 := by
    rw [dtL2_def, show (fun τ : ℝ ↦ h1ValL 1 (dtH1 (fun _ : ℝ ↦ (0 : SpaceH2 1)) τ)) = fun _ ↦ 0
      from funext fun τ ↦ by simp [dtH1_def]]
    exact (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : SpaceL2 1)).derivWithin
      (uniqueDiffOn_Ici 0 0 le_rfl)
  have hEStar0 : energyStar P g (fun _ ↦ 0) ψ_traj (fun _ ↦ 0) 0 = 1 / 2 := by
    rw [energyStar_def, energy_def]
    rw [hdt_zero_0, hdtt0, show dtH1 ψ_traj 0 = 0 by rw [hdt 0 le_rfl, zero_smul],
      show dtH1 (fun _ : ℝ ↦ (0 : SpaceH2 1)) 0 = 0 by simp [dtH1_def]]
    simp [P, hone_norm]
  have hdtt0_eq : dttL2 ψ_traj 0 = oneL2 := by rw [dttL2_def]; exact hdtt0
  refine ⟨P, g, ψ_traj, ?_, ?_, ?_⟩
  · rw [BresseParams.unequalWaveSpeeds_iff]; exact ⟨by norm_num [P], by norm_num [P]⟩
  · rw [hdtt0_eq, hone_norm, hEStar0]; norm_num [P]
  · rw [hdtt0_eq, hone_norm, hEStar0]; norm_num [P]

end Papers.arxiv_2102_12590
end
