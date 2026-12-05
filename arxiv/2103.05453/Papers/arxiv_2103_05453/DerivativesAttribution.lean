module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick S. Hagan, Andrew Lesniewski,
   Georgios E. Skoufis, Diana E. Woodward, "Portfolio risk allocation through Shapley value",
   arXiv:2103.05453 (v1), https://arxiv.org/abs/2103.05453, DOI:
   https://doi.org/10.13140/RG.2.2.34681.80484. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05453.ShapleyFoundations
public import Papers.arxiv_2103_05453.SABRGreeksAndIto
public import Papers.arxiv_2103_05453.SABRStochasticCalculus

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SABR Derivatives Greeks, Martingale Invariance, and Two-Player Shapley Game

Formalizes Section 4.1 (within Section 4) of Hagan, Lesniewski,
Skoufis, and Woodward (2021), *Portfolio risk allocation through Shapley value*
(`arXiv:2103.05453v1`), under standard Lean axioms, building on `SABRGreeksAndIto` and
`SABRStochasticCalculus`:

1. Naive, second-order, and Bartlett SABR Greeks connected to `compositeOptionValue` and
   `normalCallPrice`, with a compiling `quadSmileVol` counterexample to the omitted implied
   volatility chain-rule terms (`main.tex:531–540`).
2. Orthogonalized factor moves, dual martingale P&L decompositions, and stochastic-integral
   invariance on `MultiWienerSpace (Fin 2)` (`main.tex:558–560`).
3. Two-player SABR martingale cooperative games (`sabrMartingaleGame`,
   `sabrMartingaleLocalItoGame`) and exact Shapley values.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory GameTheory.Coalition TauCeti TauCeti.Probability
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2103_05453

/-! ### 1. SABR option sensitivities, composite Greeks, and Bartlett Greeks -/

/-- Traditional (naive) SABR delta `Δ = ∂B/∂F + (∂B/∂σ)(∂σ^imp/∂F)`. -/
def sabrNaiveDelta (dB_dF dB_dσ dσImp_dF : ℝ) : ℝ := dB_dF + dB_dσ * dσImp_dF
theorem sabrNaiveDelta_def (dB_dF dB_dσ dσImp_dF : ℝ) :
    sabrNaiveDelta dB_dF dB_dσ dσImp_dF = dB_dF + dB_dσ * dσImp_dF := by
  simp only [sabrNaiveDelta]

/-- Traditional (naive) SABR vega `Λ = (∂B/∂σ)(∂σ^imp/∂σ)`. -/
def sabrNaiveVega (dB_dσ dσImp_dσ : ℝ) : ℝ := dB_dσ * dσImp_dσ
theorem sabrNaiveVega_def (dB_dσ dσImp_dσ : ℝ) :
    sabrNaiveVega dB_dσ dσImp_dσ = dB_dσ * dσImp_dσ := by simp only [sabrNaiveVega]

/-- SABR time decay `Θ = ∂B/∂τ + (∂B/∂σ)(∂σ^imp/∂τ)`. -/
def sabrTheta (dB_dτ dB_dσ dσImp_dτ : ℝ) : ℝ := dB_dτ + dB_dσ * dσImp_dτ
theorem sabrTheta_def (dB_dτ dB_dσ dσImp_dτ : ℝ) :
    sabrTheta dB_dτ dB_dσ dσImp_dτ = dB_dτ + dB_dσ * dσImp_dτ := by simp only [sabrTheta]

/-- SABR gamma `Γ = ∂²B/∂F² + (∂B/∂σ)(∂²σ^imp/∂F²)` (valid when `∂σ^imp/∂F = 0`). -/
def sabrGamma (d2B_dF2 dB_dσ d2σImp_dF2 : ℝ) : ℝ := d2B_dF2 + dB_dσ * d2σImp_dF2
theorem sabrGamma_def (d2B_dF2 dB_dσ d2σImp_dF2 : ℝ) :
    sabrGamma d2B_dF2 dB_dσ d2σImp_dF2 = d2B_dF2 + dB_dσ * d2σImp_dF2 := by simp only [sabrGamma]

/-- SABR vanna `VA = ∂²B/(∂F ∂σ) + (∂B/∂σ)(∂²σ^imp/(∂F ∂σ))`
(valid when `∂σ^imp/∂F = 0`, `∂σ^imp/∂σ = 1`). -/
def sabrVanna (d2B_dFdσ dB_dσ d2σImp_dFdσ : ℝ) : ℝ := d2B_dFdσ + dB_dσ * d2σImp_dFdσ
theorem sabrVanna_def (d2B_dFdσ dB_dσ d2σImp_dFdσ : ℝ) :
    sabrVanna d2B_dFdσ dB_dσ d2σImp_dFdσ = d2B_dFdσ + dB_dσ * d2σImp_dFdσ := by
  simp only [sabrVanna]

/-- SABR volga `VO = ∂²B/∂σ² + (∂B/∂σ)(∂²σ^imp/∂σ²)` (valid when `∂σ^imp/∂σ = 1`). -/
def sabrVolga (d2B_dσ2 dB_dσ d2σImp_dσ2 : ℝ) : ℝ := d2B_dσ2 + dB_dσ * d2σImp_dσ2
theorem sabrVolga_def (d2B_dσ2 dB_dσ d2σImp_dσ2 : ℝ) :
    sabrVolga d2B_dσ2 dB_dσ d2σImp_dσ2 = d2B_dσ2 + dB_dσ * d2σImp_dσ2 := by simp only [sabrVolga]

/-- Second-order `compositeOptionValue` derivatives equal `sabrGamma`, `sabrVanna`, and `sabrVolga`
under `∂σ^imp/∂F = 0` and `∂σ^imp/∂σ = 1` (`main.tex:531–540`). -/
theorem hasDerivAt_compositeOptionValue_sabrSecondOrderGreeks_eq
    {B σImp dB_dτ dB_dF dB_dσ dσImp_dτ dσImp_dF dσImp_dσ : ℝ × ℝ × ℝ → ℝ}
    {T t F σ d2B_dF2 d2B_dFdσ d2B_dσ2 d2σImp_dF2 d2σImp_dFdσ d2σImp_dσ2 dB_dF_τ dB_dσ_τ : ℝ}
    (hB_F : ∀ᶠ F' in 𝓝 F, HasFDerivAt B (triLinearMap (dB_dτ (T - t, F', σImp (T - t, F', σ)))
      (dB_dF (T - t, F', σImp (T - t, F', σ))) (dB_dσ (T - t, F', σImp (T - t, F', σ))))
      (T - t, F', σImp (T - t, F', σ)))
    (hσ_F : ∀ᶠ F' in 𝓝 F, HasFDerivAt σImp (triLinearMap (dσImp_dτ (T - t, F', σ))
      (dσImp_dF (T - t, F', σ)) (dσImp_dσ (T - t, F', σ))) (T - t, F', σ))
    (hB_σ : ∀ᶠ σ' in 𝓝 σ, HasFDerivAt B (triLinearMap (dB_dτ (T - t, F, σImp (T - t, F, σ')))
      (dB_dF (T - t, F, σImp (T - t, F, σ'))) (dB_dσ (T - t, F, σImp (T - t, F, σ'))))
      (T - t, F, σImp (T - t, F, σ')))
    (hσ_σ : ∀ᶠ σ' in 𝓝 σ, HasFDerivAt σImp (triLinearMap (dσImp_dτ (T - t, F, σ'))
      (dσImp_dF (T - t, F, σ')) (dσImp_dσ (T - t, F, σ'))) (T - t, F, σ'))
    (hdB_F : HasFDerivAt dB_dF (triLinearMap dB_dF_τ d2B_dF2 d2B_dFdσ)
      (T - t, F, σImp (T - t, F, σ)))
    (hdB_σ : HasFDerivAt dB_dσ (triLinearMap dB_dσ_τ d2B_dFdσ d2B_dσ2)
      (T - t, F, σImp (T - t, F, σ)))
    (hdσImp_F : HasDerivAt (fun F' ↦ dσImp_dF (T - t, F', σ)) d2σImp_dF2 F)
    (hdσImp_Fσ : HasDerivAt (fun σ' ↦ dσImp_dF (T - t, F, σ')) d2σImp_dFdσ σ)
    (hdσImp_σ : HasDerivAt (fun σ' ↦ dσImp_dσ (T - t, F, σ')) d2σImp_dσ2 σ)
    (hF0 : dσImp_dF (T - t, F, σ) = 0) (hσ1 : dσImp_dσ (T - t, F, σ) = 1) :
    HasDerivAt (fun F' ↦ deriv (fun u ↦ compositeOptionValue B σImp T t u σ) F')
        (sabrGamma d2B_dF2 (dB_dσ (T - t, F, σImp (T - t, F, σ))) d2σImp_dF2) F ∧
      HasDerivAt (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp T t u σ') F)
        (sabrVanna d2B_dFdσ (dB_dσ (T - t, F, σImp (T - t, F, σ))) d2σImp_dFdσ) σ ∧
      HasDerivAt (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp T t F u) σ')
        (sabrVolga d2B_dσ2 (dB_dσ (T - t, F, σImp (T - t, F, σ))) d2σImp_dσ2) σ := by
  simpa only [sabrGamma_def, sabrVanna_def, sabrVolga_def] using
    secondOrderGreeks_eq_of_dσImp_F_zero_dσImp_σ_one hB_F hσ_F hB_σ hσ_σ hdB_F hdB_σ
      hdσImp_F hdσImp_Fσ hdσImp_σ hF0 hσ1

/-- Counterexample showing `sabrGamma` and `sabrVanna` (`main.tex:531–540`) disagree with the true
second derivatives of `V(t, F, σ) = normalCallPrice(T - t, F, K, quadSmileVol K c (T - t, F, σ))`
away from the strike (`K = 1, c = 1, T = 1, t = 0, F = 2, σ = 1`), where `∂σ^imp/∂F = 2 ≠ 0`. -/
theorem quadSmile_normalCall_secondOrder_greeks_counterexample :
    let B : ℝ × ℝ × ℝ → ℝ := fun p ↦ normalCallPrice p.1 p.2.1 1 p.2.2
    let σImp := quadSmileVol 1 1
    let n' := gaussianPDFReal 0 1 (1 / 2)
    let paperGamma := sabrGamma (n' / 2) n' 2
    let paperVanna := sabrVanna (-(1 / 4) * n') n' 0
    deriv (fun F' ↦ deriv (fun u ↦ compositeOptionValue B σImp 1 0 u 1) F') 2 = 2 * n' ∧
      paperGamma = (5 / 2) * n' ∧
      deriv (fun F' ↦ deriv (fun u ↦ compositeOptionValue B σImp 1 0 u 1) F') 2 ≠ paperGamma ∧
      deriv (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp 1 0 u σ') 2) 1 = 0 ∧
      paperVanna = -(1 / 4) * n' ∧
      deriv (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp 1 0 u σ') 2) 1 ≠ paperVanna := by
  intro B σImp n' paperGamma paperVanna
  have hfwd := quadSmile_normalCall_forward_greeks (K := 1) (c := 1) (T := 1) (t := 0) (F := 2)
    (σ := 1) zero_lt_one zero_lt_one zero_le_one
  have hnorm : normalDPlus (1 - 0) 2 1 (1 + 1 * (2 - 1) ^ 2) = 1 / 2 := by
    rw [normalDPlus_def]; norm_num
  have hΓ : deriv (fun F' ↦ deriv (fun u ↦ compositeOptionValue B σImp 1 0 u 1) F') 2 = 2 * n' := by
    have hd := hfwd.2.deriv
    dsimp only [B, σImp] at *
    rw [hnorm] at hd; exact hd.trans (by dsimp only [n']; norm_num; ring)
  have hσeff_all : ∀ σ' ∈ Set.Ioi (0 : ℝ), 0 < σ' + 1 * (2 - 1) ^ 2 :=
    fun σ' (hσ' : 0 < σ') ↦ by linarith
  have hd_val :
      HasDerivAt (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp 1 0 u σ') 2) 0 1 := by
    have hraw := hasDerivAt_compositeOptionValue_delta_vol
      (B := B) (σImp := σImp) (T := 1) (t := 0) (F := 2) (σ := 1)
      (dB_dτ := fun p ↦ (p.2.2 / (2 * Real.sqrt p.1)) *
        gaussianPDFReal 0 1 (normalDPlus p.1 p.2.1 1 p.2.2))
      (dB_dF := fun p ↦ cdf (gaussianReal 0 1) (normalDPlus p.1 p.2.1 1 p.2.2))
      (dB_dσ := fun p ↦ Real.sqrt p.1 * gaussianPDFReal 0 1 (normalDPlus p.1 p.2.1 1 p.2.2))
      (dσImp_dτ := fun _ ↦ 0) (dσImp_dF := fun p ↦ 2 * 1 * (p.2.1 - 1)) (dσImp_dσ := fun _ ↦ 1)
      (by filter_upwards [Ioi_mem_nhds zero_lt_one] with σ' hσ'
          simpa only [σImp, B, quadSmileVol_def] using
            hasFDerivAt_normalCallPrice (τ := 1 - 0) (F := 2) (K := 1) (by norm_num)
              (hσeff_all σ' hσ'))
      (Filter.Eventually.of_forall fun σ' ↦ hasFDerivAt_quadSmileVol 1 1 (1 - 0) 2 σ')
      (by simpa only [σImp, quadSmileVol_def] using
          hasFDerivAt_normalCallDelta (τ := 1 - 0) (F := 2) (K := 1) (by norm_num) (by norm_num))
      (by simpa only [σImp, quadSmileVol_def] using
          hasFDerivAt_normalCallVega (τ := 1 - 0) (F := 2) (K := 1) (by norm_num) (by norm_num))
      (hasDerivAt_const (1 : ℝ) (2 * 1 * ((2 : ℝ) - 1)))
    refine hraw.congr_deriv ?_
    simp only [σImp, quadSmileVol_def, sub_zero, Real.sqrt_one, mul_one]
    rw [show normalDPlus 1 2 1 (1 + 1 * (2 - 1) ^ 2) = 1 / 2 by rw [normalDPlus_def]; norm_num]
    norm_num; ring
  have hn_pos : 0 < n' := gaussianPDFReal_pos 0 1 (1 / 2) one_ne_zero
  have hVA : deriv (fun σ' ↦ deriv (fun u ↦ compositeOptionValue B σImp 1 0 u σ') 2) 1 = 0 :=
    hd_val.deriv
  have hpΓ : paperGamma = (5 / 2) * n' := by dsimp [paperGamma]; rw [sabrGamma_def]; ring
  have hpVA : paperVanna = -(1 / 4) * n' := by dsimp [paperVanna]; rw [sabrVanna_def]; ring
  exact ⟨hΓ, hpΓ, by rw [hΓ, hpΓ]; linarith, hVA, hpVA, by rw [hVA, hpVA]; linarith⟩

/-- Bartlett correlation-modified delta `Δ^B = Δ + ρ (α / C(F)) (∂B/∂σ)(∂σ^imp/∂σ)`. -/
def bartlettDelta (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F : ℝ) : ℝ :=
  sabrNaiveDelta dB_dF dB_dσ dσImp_dF + ρ * (α / C_F) * (dB_dσ * dσImp_dσ)
theorem bartlettDelta_def (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F : ℝ) :
    bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F = sabrNaiveDelta dB_dF dB_dσ dσImp_dF +
      ρ * (α / C_F) * (dB_dσ * dσImp_dσ) := by simp only [bartlettDelta]

/-- Relation `Δ^B = Δ + ρ (α / C(F)) Λ` between Bartlett delta and naive Greeks. -/
theorem bartlettDelta_eq_add_sabrNaiveVega (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F : ℝ) :
    bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F = sabrNaiveDelta dB_dF dB_dσ dσImp_dF +
      ρ * (α / C_F) * sabrNaiveVega dB_dσ dσImp_dσ := by simp only [bartlettDelta, sabrNaiveVega]

/-- Bartlett correlation-modified vega `Λ^B = Λ + ρ (C(F) / α) ((∂B/∂σ)(∂σ^imp/∂F) + ∂B/∂F)`. -/
def bartlettVega (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F : ℝ) : ℝ :=
  sabrNaiveVega dB_dσ dσImp_dσ + ρ * (C_F / α) * (dB_dσ * dσImp_dF + dB_dF)
theorem bartlettVega_def (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F : ℝ) :
    bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F = sabrNaiveVega dB_dσ dσImp_dσ +
      ρ * (C_F / α) * (dB_dσ * dσImp_dF + dB_dF) := by simp only [bartlettVega]

/-- Relation `Λ^B = Λ + ρ (C(F) / α) Δ` between Bartlett vega and naive Greeks. -/
theorem bartlettVega_eq_add_sabrNaiveDelta (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F : ℝ) :
    bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F =
      sabrNaiveVega dB_dσ dσImp_dσ + ρ * (C_F / α) * sabrNaiveDelta dB_dF dB_dσ dσImp_dF := by
  rw [bartlettVega_def, sabrNaiveDelta_def]; ring

/-- Total Fréchet derivative of `compositeOptionValue B σImp T` in terms of `(-Θ, Δ, Λ)`. -/
theorem hasFDerivAt_compositeOptionValue_eq_sabrGreeks {B σImp : ℝ × ℝ × ℝ → ℝ}
    {T t F σ dB_dτ dB_dF dB_dσ dσImp_dτ dσImp_dF dσImp_dσ : ℝ}
    (hB : HasFDerivAt B (triLinearMap dB_dτ dB_dF dB_dσ) (T - t, F, σImp (T - t, F, σ)))
    (hσ : HasFDerivAt σImp (triLinearMap dσImp_dτ dσImp_dF dσImp_dσ) (T - t, F, σ)) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ compositeOptionValue B σImp T p.1 p.2.1 p.2.2)
      (triLinearMap (-(sabrTheta dB_dτ dB_dσ dσImp_dτ)) (sabrNaiveDelta dB_dF dB_dσ dσImp_dF)
        (sabrNaiveVega dB_dσ dσImp_dσ)) (t, F, σ) := by
  rw [sabrTheta_def, sabrNaiveDelta_def, sabrNaiveVega_def]
  exact hasFDerivAt_compositeOptionValue hB hσ

/-- Directional Bartlett delta derivative of `compositeOptionValue` along
`F' ↦ (t, F', σ + (ρ α / C_F) (F' - F))` for `C_F ≠ 0`. -/
theorem hasDerivAt_compositeOptionValue_bartlettDelta {B σImp : ℝ × ℝ × ℝ → ℝ}
    {T t F σ dB_dτ dB_dF dB_dσ dσImp_dτ dσImp_dF dσImp_dσ ρ α C_F : ℝ} (hC : C_F ≠ 0)
    (hB : HasFDerivAt B (triLinearMap dB_dτ dB_dF dB_dσ) (T - t, F, σImp (T - t, F, σ)))
    (hσ : HasFDerivAt σImp (triLinearMap dσImp_dτ dσImp_dF dσImp_dσ) (T - t, F, σ)) :
    HasDerivAt (fun F' ↦ compositeOptionValue B σImp T t F' (σ + (ρ * α / C_F) * (F' - F)))
      (bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F) F := by
  have hpath : HasDerivAt (fun F' : ℝ ↦ (t, F', σ + (ρ * α / C_F) * (F' - F)))
      (0, 1, ρ * α / C_F) F := by
    simpa using (hasDerivAt_const F t).prodMk ((hasDerivAt_id F).prodMk
      ((hasDerivAt_const F σ).add (((hasDerivAt_id F).sub_const F).const_mul (ρ * α / C_F))))
  have hder := hasFDerivAt_compositeOptionValue_eq_sabrGreeks hB hσ
  rw [← show (t, F, σ + (ρ * α / C_F) * (F - F)) = (t, F, σ) by simp] at hder
  refine (hder.comp_hasDerivAt F hpath).congr_deriv ?_
  simp only [triLinearMap_apply, zero_add, mul_one, mul_zero, bartlettDelta_eq_add_sabrNaiveVega]
  field_simp [hC]

/-- Directional Bartlett vega derivative of `compositeOptionValue` along
`σ' ↦ (t, F + (ρ C_F / α) (σ' - σ), σ')` for `α ≠ 0`. -/
theorem hasDerivAt_compositeOptionValue_bartlettVega {B σImp : ℝ × ℝ × ℝ → ℝ}
    {T t F σ dB_dτ dB_dF dB_dσ dσImp_dτ dσImp_dF dσImp_dσ ρ α C_F : ℝ} (hα : α ≠ 0)
    (hB : HasFDerivAt B (triLinearMap dB_dτ dB_dF dB_dσ) (T - t, F, σImp (T - t, F, σ)))
    (hσ : HasFDerivAt σImp (triLinearMap dσImp_dτ dσImp_dF dσImp_dσ) (T - t, F, σ)) :
    HasDerivAt (fun σ' ↦ compositeOptionValue B σImp T t (F + (ρ * C_F / α) * (σ' - σ)) σ')
      (bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F) σ := by
  have hpath : HasDerivAt (fun σ' : ℝ ↦ (t, F + (ρ * C_F / α) * (σ' - σ), σ'))
      (0, ρ * C_F / α, 1) σ := by
    simpa using (hasDerivAt_const σ t).prodMk (((hasDerivAt_const σ F).add
      (((hasDerivAt_id σ).sub_const σ).const_mul (ρ * C_F / α))).prodMk (hasDerivAt_id σ))
  have hder := hasFDerivAt_compositeOptionValue_eq_sabrGreeks hB hσ
  rw [← show (t, F + (ρ * C_F / α) * (σ - σ), σ) = (t, F, σ) by simp] at hder
  refine (hder.comp_hasDerivAt σ hpath).congr_deriv ?_
  simp only [triLinearMap_apply, zero_add, mul_one, mul_zero, bartlettVega_eq_add_sabrNaiveDelta]
  field_simp [hα]; ring

/-- Concrete Bartlett delta and vega equalities for a normal Black–Scholes call under a
quadratic smile `σ^imp(τ, F, σ) = σ + c (F - K)^2` (`t < T`, `0 < σ`, `0 ≤ c`, `C_F ≠ 0`,
`α ≠ 0`), expressing both Greeks via directional scenario derivatives and partial `deriv`s. -/
theorem quadSmile_normalCall_bartlett_greeks {K c T t F σ ρ α C_F : ℝ}
    (htT : t < T) (hσ : 0 < σ) (hc : 0 ≤ c) (hC : C_F ≠ 0) (hα : α ≠ 0) :
    let B : ℝ × ℝ × ℝ → ℝ := fun p ↦ normalCallPrice p.1 p.2.1 K p.2.2
    let σImp := quadSmileVol K c
    let τ := T - t; let σeff := σ + c * (F - K) ^ 2; let d := normalDPlus τ F K σeff
    bartlettDelta (cdf (gaussianReal 0 1) d) (Real.sqrt τ * gaussianPDFReal 0 1 d)
        (2 * c * (F - K)) 1 ρ α C_F =
      (C_F * deriv (fun F' ↦ compositeOptionValue B σImp T t F' σ) F +
        ρ * α * deriv (fun σ' ↦ compositeOptionValue B σImp T t F σ') σ) / C_F ∧
    bartlettVega (cdf (gaussianReal 0 1) d) (Real.sqrt τ * gaussianPDFReal 0 1 d)
        (2 * c * (F - K)) 1 ρ α C_F =
      (α * deriv (fun σ' ↦ compositeOptionValue B σImp T t F σ') σ +
        ρ * C_F * deriv (fun F' ↦ compositeOptionValue B σImp T t F' σ) F) / α ∧
    bartlettDelta (cdf (gaussianReal 0 1) d) (Real.sqrt τ * gaussianPDFReal 0 1 d)
        (2 * c * (F - K)) 1 ρ α C_F =
      deriv (fun F' ↦ compositeOptionValue B σImp T t F' (σ + (ρ * α / C_F) * (F' - F))) F ∧
    bartlettVega (cdf (gaussianReal 0 1) d) (Real.sqrt τ * gaussianPDFReal 0 1 d)
        (2 * c * (F - K)) 1 ρ α C_F =
      deriv (fun σ' ↦ compositeOptionValue B σImp T t (F + (ρ * C_F / α) * (σ' - σ)) σ') σ := by
  intro B σImp τ σeff d
  have hB : HasFDerivAt B (triLinearMap ((σeff / (2 * Real.sqrt τ)) * gaussianPDFReal 0 1 d)
      (cdf (gaussianReal 0 1) d) (Real.sqrt τ * gaussianPDFReal 0 1 d))
      (T - t, F, σImp (T - t, F, σ)) := by
    simpa only [σImp, quadSmileVol_def, τ, σeff, d] using hasFDerivAt_normalCallPrice (K := K)
      (sub_pos.mpr htT) (add_pos_of_pos_of_nonneg hσ (mul_nonneg hc (sq_nonneg _)))
  have hσImp := hasFDerivAt_quadSmileVol K c (T - t) F σ
  have hF := (hasDerivAt_compositeOptionValue_forward hB hσImp).deriv
  have hV := (hasDerivAt_compositeOptionValue_vol hB hσImp).deriv
  refine ⟨?_, ?_, (hasDerivAt_compositeOptionValue_bartlettDelta hC hB hσImp).deriv.symm,
    (hasDerivAt_compositeOptionValue_bartlettVega hα hB hσImp).deriv.symm⟩
  · rw [hF, hV, bartlettDelta_def, sabrNaiveDelta_def]; field_simp [hC]
  · rw [hF, hV, bartlettVega_def, sabrNaiveVega_def]; field_simp [hα]; ring

/-! ### 2. Orthogonalized factor moves & martingale P&L invariance -/

/-- Orthogonalized volatility move `dσ^⊥ = dσ - (ρ α / C(F)) dF` uncorrelated with `dF`. -/
def sabrOrthVegaMove (ρ α C_F dF dσ : ℝ) : ℝ := dσ - (ρ * α / C_F) * dF
theorem sabrOrthVegaMove_def (ρ α C_F dF dσ : ℝ) :
    sabrOrthVegaMove ρ α C_F dF dσ = dσ - (ρ * α / C_F) * dF := by simp only [sabrOrthVegaMove]

/-- Orthogonalized forward move `dF^⊥ = dF - (ρ C(F) / α) dσ` uncorrelated with `dσ`. -/
def sabrOrthDeltaMove (ρ α C_F dF dσ : ℝ) : ℝ := dF - (ρ * C_F / α) * dσ
theorem sabrOrthDeltaMove_def (ρ α C_F dF dσ : ℝ) :
    sabrOrthDeltaMove ρ α C_F dF dσ = dF - (ρ * C_F / α) * dσ := by simp only [sabrOrthDeltaMove]

/-- First martingale P&L decomposition: `Δ^B dF + Λ dσ^⊥ = Δ dF + Λ dσ` for `C(F) ≠ 0`. -/
theorem sabr_martingale_bartlett_delta_eq
    (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ) (hC : C_F ≠ 0) :
    bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dF +
        sabrNaiveVega dB_dσ dσImp_dσ * sabrOrthVegaMove ρ α C_F dF dσ =
      sabrNaiveDelta dB_dF dB_dσ dσImp_dF * dF + sabrNaiveVega dB_dσ dσImp_dσ * dσ := by
  rw [bartlettDelta_eq_add_sabrNaiveVega, sabrOrthVegaMove_def]; field_simp [hC]; ring

/-- Second martingale P&L decomposition: `Δ dF^⊥ + Λ^B dσ = Δ dF + Λ dσ` for `α ≠ 0`. -/
theorem sabr_martingale_bartlett_vega_eq
    (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ) (hα : α ≠ 0) :
    sabrNaiveDelta dB_dF dB_dσ dσImp_dF * sabrOrthDeltaMove ρ α C_F dF dσ +
        bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dσ =
      sabrNaiveDelta dB_dF dB_dσ dσImp_dF * dF + sabrNaiveVega dB_dσ dσImp_dσ * dσ := by
  rw [bartlettVega_eq_add_sabrNaiveDelta, sabrOrthDeltaMove_def]; field_simp [hα]; ring

/-- Dual overlap identity relating `Δ^B dF + Λ dσ^⊥`, `Δ dF^⊥ + Λ^B dσ`, and the overlapping
sensitivity component `(Δ^B - Δ) dF + (Λ^B - Λ) dσ`. -/
theorem sabr_martingale_overlap_eq
    (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ) (hC : C_F ≠ 0) (hα : α ≠ 0) :
    bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dF +
        sabrNaiveVega dB_dσ dσImp_dσ * sabrOrthVegaMove ρ α C_F dF dσ =
      bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dF +
        bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dσ -
        ((bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F -
            sabrNaiveDelta dB_dF dB_dσ dσImp_dF) * dF + (bartlettVega dB_dF dB_dσ dσImp_dF
            dσImp_dσ ρ α C_F - sabrNaiveVega dB_dσ dσImp_dσ) * dσ) ∧
      bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dF +
        bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dσ -
        ((bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F -
            sabrNaiveDelta dB_dF dB_dσ dσImp_dF) * dF + (bartlettVega dB_dF dB_dσ dσImp_dF
            dσImp_dσ ρ α C_F - sabrNaiveVega dB_dσ dσImp_dσ) * dσ) =
      sabrNaiveDelta dB_dF dB_dσ dσImp_dF * sabrOrthDeltaMove ρ α C_F dF dσ +
        bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dσ := by
  have h1 := sabr_martingale_bartlett_delta_eq dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ hC
  have h2 := sabr_martingale_bartlett_vega_eq dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ hα
  exact ⟨by linarith, by linarith⟩

/-- Stochastic-integral invariance of the SABR martingale P&L (`main.tex:558–560`) on
`MultiWienerSpace (Fin 2)`: `∫ Δ^B_s dF_s + ∫ Λ_s dσ^⊥_s`, `∫ Δ_s dF_s + ∫ Λ_s dσ_s`, and
`∫ Δ_s dF^⊥_s + ∫ Λ^B_s dσ_s` are equal pathwise as `multiWienerLocalItoIntegral` processes. -/
theorem sabr_martingale_localItoIntegral_invariance
    (C : ℝ → ℝ) (F σProc Δ Λ : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) (ρ α : ℝ)
    (hC : ∀ s ω, C (F s ω) ≠ 0) (hα : α ≠ 0) :
    let bF := sabrForwardDiff C F σProc
    let bσ := sabrVolDiff ρ α σProc
    let bσPerp := fun k s ω ↦ bσ k s ω - (ρ * α / C (F s ω)) * bF k s ω
    let bFPerp := fun k s ω ↦ bF k s ω - (ρ * C (F s ω) / α) * bσ k s ω
    let ΔB := fun s ω ↦ Δ s ω + ρ * (α / C (F s ω)) * Λ s ω
    let ΛB := fun s ω ↦ Λ s ω + ρ * (C (F s ω) / α) * Δ s ω
    multiWienerLocalItoIntegral (fun k s ω ↦ ΔB s ω * bF k s ω + Λ s ω * bσPerp k s ω) =
        multiWienerLocalItoIntegral (fun k s ω ↦ Δ s ω * bF k s ω + Λ s ω * bσ k s ω) ∧
      multiWienerLocalItoIntegral (fun k s ω ↦ Δ s ω * bFPerp k s ω + ΛB s ω * bσ k s ω) =
        multiWienerLocalItoIntegral (fun k s ω ↦ Δ s ω * bF k s ω + Λ s ω * bσ k s ω) := by
  intro bF bσ bσPerp bFPerp ΔB ΛB
  have h1 : (fun k s ω ↦ ΔB s ω * bF k s ω + Λ s ω * bσPerp k s ω) =
      fun k s ω ↦ Δ s ω * bF k s ω + Λ s ω * bσ k s ω := by
    ext k s ω; dsimp only [ΔB, bσPerp]; have hCs := hC s ω; field_simp [hCs]; ring
  have h2 : (fun k s ω ↦ Δ s ω * bFPerp k s ω + ΛB s ω * bσ k s ω) =
      fun k s ω ↦ Δ s ω * bF k s ω + Λ s ω * bσ k s ω := by
    ext k s ω; dsimp only [ΛB, bFPerp]; field_simp [hα]; ring
  exact ⟨by rw [h1], by rw [h2]⟩

/-! ### 3. Two-player SABR martingale cooperative game -/

/-- Two-player cooperative game `v : Finset (Fin 2) → ℝ` for the martingale part `dM` of SABR
option P&L, assigning `0` to `∅`, `Δ^B dF` to `{0}`, `Λ^B dσ` to `{1}`, and
`Δ dF + Λ dσ` to `{0, 1}`. -/
def sabrMartingaleGame (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ)
    (S : Finset (Fin 2)) : ℝ :=
  if (0 : Fin 2) ∈ S then
    if (1 : Fin 2) ∈ S then
      sabrNaiveDelta dB_dF dB_dσ dσImp_dF * dF + sabrNaiveVega dB_dσ dσImp_dσ * dσ
    else bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dF
  else if (1 : Fin 2) ∈ S then bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dσ else 0
theorem sabrMartingaleGame_def (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ)
    (S : Finset (Fin 2)) : sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ S =
      if (0 : Fin 2) ∈ S then
        if (1 : Fin 2) ∈ S then sabrNaiveDelta dB_dF dB_dσ dσImp_dF * dF +
          sabrNaiveVega dB_dσ dσImp_dσ * dσ else bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α
          C_F * dF
      else if (1 : Fin 2) ∈ S then bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dσ
      else 0 := by simp only [sabrMartingaleGame]

@[simp] theorem sabrMartingaleGame_empty (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ) :
    sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ ∅ = 0 := by
  simp [sabrMartingaleGame_def]
@[simp] theorem sabrMartingaleGame_singleton_zero
    (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ) :
    sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ {0} =
      bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dF := by simp [sabrMartingaleGame_def]
@[simp] theorem sabrMartingaleGame_singleton_one
    (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ) :
    sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ {1} =
      bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dσ := by simp [sabrMartingaleGame_def]
@[simp] theorem sabrMartingaleGame_pair (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ) :
    sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ {0, 1} =
      sabrNaiveDelta dB_dF dB_dσ dσImp_dF * dF + sabrNaiveVega dB_dσ dσImp_dσ * dσ := by
  simp [sabrMartingaleGame_def]

/-- `sabrMartingaleGame` is a valid coalitional game (`v ∅ = 0`). -/
theorem isCoalitionalGame_sabrMartingaleGame (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ) :
    IsCoalitionalGame (sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ) := by
  rw [isCoalitionalGame_iff, sabrMartingaleGame_empty]

/-- Closed-form Shapley value of player `0` in a two-player cooperative game with `v ∅ = 0`. -/
theorem shapleyValue_fin2_zero (v : Finset (Fin 2) → ℝ) (hv0 : v ∅ = 0) :
    shapleyValue v 0 = (1 / 2) * (v {0, 1} + v {0} - v {1}) := by
  rw [shapleyValue_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
    show ({1} : Finset (Fin 2)).powerset = {∅, {1}} by decide, Finset.sum_pair (by decide),
    shapleyWeight_def, shapleyWeight_def]
  simp only [Fintype.card_fin, Finset.card_empty, Finset.card_singleton]
  rw [show insert (0 : Fin 2) ∅ = ({0} : Finset (Fin 2)) from rfl,
    show insert (0 : Fin 2) ({1} : Finset (Fin 2)) = ({0, 1} : Finset (Fin 2)) from rfl, hv0]
  norm_num [Nat.factorial]; ring

/-- Closed-form Shapley value of player `1` in a two-player cooperative game with `v ∅ = 0`. -/
theorem shapleyValue_fin2_one (v : Finset (Fin 2) → ℝ) (hv0 : v ∅ = 0) :
    shapleyValue v 1 = (1 / 2) * (v {0, 1} + v {1} - v {0}) := by
  rw [shapleyValue_def, show Finset.univ.erase (1 : Fin 2) = {0} by decide,
    show ({0} : Finset (Fin 2)).powerset = {∅, {0}} by decide, Finset.sum_pair (by decide),
    shapleyWeight_def, shapleyWeight_def]
  simp only [Fintype.card_fin, Finset.card_empty, Finset.card_singleton]
  rw [show insert (1 : Fin 2) ∅ = ({1} : Finset (Fin 2)) from rfl,
    show insert (1 : Fin 2) ({0} : Finset (Fin 2)) = ({0, 1} : Finset (Fin 2)) by decide, hv0]
  norm_num [Nat.factorial]; ring

/-- Two-player Shapley value formulas for any coalitional game `v` on `Fin 2` with `v ∅ = 0`. -/
theorem shapleyValue_fin2 (v : Finset (Fin 2) → ℝ) (hv0 : v ∅ = 0) :
    shapleyValue v 0 = (1 / 2) * (v {0, 1} + v {0} - v {1}) ∧
      shapleyValue v 1 = (1 / 2) * (v {0, 1} + v {1} - v {0}) :=
  ⟨shapleyValue_fin2_zero v hv0, shapleyValue_fin2_one v hv0⟩

/-- Shapley delta P&L attribution `Sh_Δ(dM) = (1/2) (Δ^B dF + Δ dF^⊥)` (`C(F) ≠ 0`, `α ≠ 0`). -/
theorem shapleyValue_sabrMartingaleGame_zero
    (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ) (hC : C_F ≠ 0) (hα : α ≠ 0) :
    shapleyValue (sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ) 0 =
      (1 / 2) * (bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dF +
        sabrNaiveDelta dB_dF dB_dσ dσImp_dF * sabrOrthDeltaMove ρ α C_F dF dσ) := by
  rw [shapleyValue_fin2_zero _ (sabrMartingaleGame_empty ..), sabrMartingaleGame_pair,
    sabrMartingaleGame_singleton_zero, sabrMartingaleGame_singleton_one]
  have h2 := sabr_martingale_bartlett_vega_eq dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ hα
  rw [bartlettDelta_eq_add_sabrNaiveVega]
  rw [bartlettVega_eq_add_sabrNaiveDelta, sabrOrthDeltaMove_def] at h2 ⊢
  field_simp [hC, hα] at h2 ⊢; linarith

/-- Shapley vega P&L attribution `Sh_Λ(dM) = (1/2) (Λ^B dσ + Λ dσ^⊥)` (`C(F) ≠ 0`, `α ≠ 0`). -/
theorem shapleyValue_sabrMartingaleGame_one
    (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ) (hC : C_F ≠ 0) (hα : α ≠ 0) :
    shapleyValue (sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ) 1 =
      (1 / 2) * (bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dσ +
        sabrNaiveVega dB_dσ dσImp_dσ * sabrOrthVegaMove ρ α C_F dF dσ) := by
  rw [shapleyValue_fin2_one _ (sabrMartingaleGame_empty ..), sabrMartingaleGame_pair,
    sabrMartingaleGame_singleton_zero, sabrMartingaleGame_singleton_one]
  have h1 := sabr_martingale_bartlett_delta_eq dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ hC
  rw [bartlettVega_eq_add_sabrNaiveDelta]
  rw [bartlettDelta_eq_add_sabrNaiveVega, sabrOrthVegaMove_def] at h1 ⊢
  field_simp [hC, hα] at h1 ⊢; linarith

/-- Overlap decomposition allocating half of `(Δ^B - Δ) dF + (Λ^B - Λ) dσ` to each factor
(`C(F) ≠ 0`, `α ≠ 0`). -/
theorem shapleyValue_sabrMartingaleGame_overlap
    (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ) (hC : C_F ≠ 0) (hα : α ≠ 0) :
    shapleyValue (sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ) 0 =
        bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dF -
          (1 / 2) * ((bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F -
            sabrNaiveDelta dB_dF dB_dσ dσImp_dF) * dF + (bartlettVega dB_dF dB_dσ dσImp_dF
            dσImp_dσ ρ α C_F - sabrNaiveVega dB_dσ dσImp_dσ) * dσ) ∧
      shapleyValue (sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ) 1 =
        bartlettVega dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F * dσ -
          (1 / 2) * ((bartlettDelta dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F -
            sabrNaiveDelta dB_dF dB_dσ dσImp_dF) * dF + (bartlettVega dB_dF dB_dσ dσImp_dF
            dσImp_dσ ρ α C_F - sabrNaiveVega dB_dσ dσImp_dσ) * dσ) := by
  rw [shapleyValue_fin2_zero _ (sabrMartingaleGame_empty ..),
    shapleyValue_fin2_one _ (sabrMartingaleGame_empty ..), sabrMartingaleGame_pair,
    sabrMartingaleGame_singleton_zero, sabrMartingaleGame_singleton_one,
    bartlettDelta_eq_add_sabrNaiveVega, bartlettVega_eq_add_sabrNaiveDelta]
  constructor <;> · field_simp [hC, hα]; ring

/-- Efficiency of the two-player SABR martingale Shapley allocation (`C(F) ≠ 0`, `α ≠ 0`):
`Sh_Δ(dM) + Sh_Λ(dM) = Δ dF + Λ dσ`. -/
theorem shapleyValue_sabrMartingaleGame_efficiency
    (dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ : ℝ) (hC : C_F ≠ 0) (hα : α ≠ 0) :
    shapleyValue (sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ) 0 +
        shapleyValue (sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ ρ α C_F dF dσ) 1 =
      sabrNaiveDelta dB_dF dB_dσ dσImp_dF * dF + sabrNaiveVega dB_dσ dσImp_dσ * dσ := by
  rw [shapleyValue_fin2_zero _ (sabrMartingaleGame_empty ..),
    shapleyValue_fin2_one _ (sabrMartingaleGame_empty ..), sabrMartingaleGame_pair,
    sabrMartingaleGame_singleton_zero, sabrMartingaleGame_singleton_one,
    bartlettDelta_eq_add_sabrNaiveVega, bartlettVega_eq_add_sabrNaiveDelta]
  field_simp [hC, hα]; ring

/-- Reduction at zero correlation (`ρ = 0`, `C(F) ≠ 0`, `α ≠ 0`):
`Sh_Δ(dM) = Δ dF` and `Sh_Λ(dM) = Λ dσ`. -/
theorem shapleyValue_sabrMartingaleGame_of_rho_zero
    (dB_dF dB_dσ dσImp_dF dσImp_dσ α C_F dF dσ : ℝ) (hC : C_F ≠ 0) (hα : α ≠ 0) :
    shapleyValue (sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ 0 α C_F dF dσ) 0 =
        sabrNaiveDelta dB_dF dB_dσ dσImp_dF * dF ∧
      shapleyValue (sabrMartingaleGame dB_dF dB_dσ dσImp_dF dσImp_dσ 0 α C_F dF dσ) 1 =
        sabrNaiveVega dB_dσ dσImp_dσ * dσ := by
  rw [shapleyValue_fin2_zero _ (sabrMartingaleGame_empty ..),
    shapleyValue_fin2_one _ (sabrMartingaleGame_empty ..), sabrMartingaleGame_pair,
    sabrMartingaleGame_singleton_zero, sabrMartingaleGame_singleton_one, bartlettDelta_def,
    bartlettVega_def]
  constructor <;> · field_simp [hC, hα]; ring

section SabrLocalItoGame
variable (C : ℝ → ℝ) (F σProc Δ Λ : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ) (ρ α : ℝ)

section Pointwise
variable (t : ℝ≥0) (ω : MultiWienerSpace (Fin 2))

/-- Two-player stochastic-integral cooperative game `v : Finset (Fin 2) → ℝ` on
`MultiWienerSpace (Fin 2)` for the martingale part `dM` of SABR option P&L (`main.tex:566–593`),
assigning `0` to `∅`, `∫ Δ^B_s dF_s` to `{0}`, `∫ Λ^B_s dσ_s` to `{1}`, and
`∫ (Δ_s dF_s + Λ_s dσ_s)` to `{0, 1}`. -/
def sabrMartingaleLocalItoGame (S : Finset (Fin 2)) : ℝ :=
  if (0 : Fin 2) ∈ S then
    if (1 : Fin 2) ∈ S then multiWienerLocalItoIntegral (fun k s ω' ↦
      Δ s ω' * sabrForwardDiff C F σProc k s ω' + Λ s ω' * sabrVolDiff ρ α σProc k s ω') t ω
    else multiWienerLocalItoIntegral (fun k s ω' ↦
      (Δ s ω' + ρ * (α / C (F s ω')) * Λ s ω') * sabrForwardDiff C F σProc k s ω') t ω
  else if (1 : Fin 2) ∈ S then multiWienerLocalItoIntegral (fun k s ω' ↦
    (Λ s ω' + ρ * (C (F s ω') / α) * Δ s ω') * sabrVolDiff ρ α σProc k s ω') t ω
  else 0
theorem sabrMartingaleLocalItoGame_def (S : Finset (Fin 2)) :
    sabrMartingaleLocalItoGame C F σProc Δ Λ ρ α t ω S =
      if (0 : Fin 2) ∈ S then
        if (1 : Fin 2) ∈ S then multiWienerLocalItoIntegral (fun k s ω' ↦
          Δ s ω' * sabrForwardDiff C F σProc k s ω' + Λ s ω' * sabrVolDiff ρ α σProc k s ω') t ω
        else multiWienerLocalItoIntegral (fun k s ω' ↦
          (Δ s ω' + ρ * (α / C (F s ω')) * Λ s ω') * sabrForwardDiff C F σProc k s ω') t ω
      else if (1 : Fin 2) ∈ S then multiWienerLocalItoIntegral (fun k s ω' ↦
        (Λ s ω' + ρ * (C (F s ω') / α) * Δ s ω') * sabrVolDiff ρ α σProc k s ω') t ω
      else 0 := by simp only [sabrMartingaleLocalItoGame]

@[simp] theorem sabrMartingaleLocalItoGame_empty :
    sabrMartingaleLocalItoGame C F σProc Δ Λ ρ α t ω ∅ = 0 := by
  rw [sabrMartingaleLocalItoGame_def]; simp only [Finset.notMem_empty, ↓reduceIte]
@[simp] theorem sabrMartingaleLocalItoGame_singleton_zero :
    sabrMartingaleLocalItoGame C F σProc Δ Λ ρ α t ω {0} = multiWienerLocalItoIntegral (fun k s ω' ↦
      (Δ s ω' + ρ * (α / C (F s ω')) * Λ s ω') * sabrForwardDiff C F σProc k s ω') t ω := by
  rw [sabrMartingaleLocalItoGame_def]; simp only [Finset.mem_singleton, Fin.isValue, one_ne_zero,
    ↓reduceIte]
@[simp] theorem sabrMartingaleLocalItoGame_singleton_one :
    sabrMartingaleLocalItoGame C F σProc Δ Λ ρ α t ω {1} = multiWienerLocalItoIntegral (fun k s ω' ↦
      (Λ s ω' + ρ * (C (F s ω') / α) * Δ s ω') * sabrVolDiff ρ α σProc k s ω') t ω := by
  rw [sabrMartingaleLocalItoGame_def]; simp only [Finset.mem_singleton, Fin.isValue, zero_ne_one,
    ↓reduceIte]
@[simp] theorem sabrMartingaleLocalItoGame_pair :
    sabrMartingaleLocalItoGame C F σProc Δ Λ ρ α t ω {0, 1} = multiWienerLocalItoIntegral
      (fun k s ω' ↦ Δ s ω' * sabrForwardDiff C F σProc k s ω' +
        Λ s ω' * sabrVolDiff ρ α σProc k s ω') t ω := by
  rw [sabrMartingaleLocalItoGame_def]; simp only [Finset.mem_insert, Finset.mem_singleton,
    Fin.isValue, zero_ne_one, or_false, or_true, ↓reduceIte]

/-- `sabrMartingaleLocalItoGame` is a valid coalitional game (`v ∅ = 0`). -/
theorem isCoalitionalGame_sabrMartingaleLocalItoGame :
    IsCoalitionalGame (sabrMartingaleLocalItoGame C F σProc Δ Λ ρ α t ω) := by
  rw [isCoalitionalGame_iff, sabrMartingaleLocalItoGame_empty]

/-- Efficiency of `sabrMartingaleLocalItoGame`: `Sh_0 + Sh_1 = ∫ (Δ_s dF_s + Λ_s dσ_s)`. -/
theorem shapleyValue_sabrMartingaleLocalItoGame_efficiency :
    shapleyValue (sabrMartingaleLocalItoGame C F σProc Δ Λ ρ α t ω) 0 +
        shapleyValue (sabrMartingaleLocalItoGame C F σProc Δ Λ ρ α t ω) 1 =
      multiWienerLocalItoIntegral (fun k s ω' ↦ Δ s ω' * sabrForwardDiff C F σProc k s ω' +
        Λ s ω' * sabrVolDiff ρ α σProc k s ω') t ω := by
  rw [shapleyValue_fin2_zero _ (sabrMartingaleLocalItoGame_empty ..),
    shapleyValue_fin2_one _ (sabrMartingaleLocalItoGame_empty ..), sabrMartingaleLocalItoGame_pair]
  ring
end Pointwise

/-- Exact `MultiWienerSpace (Fin 2)` Shapley attribution of `sabrMartingaleLocalItoGame`
(`main.tex:566–593`): `Sh_Δ(dM) = (1/2) (∫ Δ^B_s dF_s + ∫ Δ_s dF^⊥_s)` and
`Sh_Λ(dM) = (1/2) (∫ Λ^B_s dσ_s + ∫ Λ_s dσ^⊥_s)` almost surely for all `t`. -/
theorem shapleyValue_sabrMartingaleLocalItoGame
    (hC : ∀ s ω, C (F s ω) ≠ 0) (hα : α ≠ 0)
    (hΔF : ∀ k : Fin 2, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2)) (fun s ω' ↦ Δ s ω' * sabrForwardDiff C F σProc k s ω'))
    (hΛσ : ∀ k : Fin 2, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2)) (fun s ω' ↦ Λ s ω' * sabrVolDiff ρ α σProc k s ω'))
    (hΛF : ∀ k : Fin 2, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2))
      (fun s ω' ↦ (ρ * α / C (F s ω')) * Λ s ω' * sabrForwardDiff C F σProc k s ω'))
    (hΔσ : ∀ k : Fin 2, LocallyBrownianIntegrable (multiWienerFiltration (Fin 2))
      (multiWienerMeasure (Fin 2))
      (fun s ω' ↦ (ρ * C (F s ω') / α) * Δ s ω' * sabrVolDiff ρ α σProc k s ω')) :
    let bF := sabrForwardDiff C F σProc; let bσ := sabrVolDiff ρ α σProc
    let bσPerp := fun k s ω' ↦ bσ k s ω' - (ρ * α / C (F s ω')) * bF k s ω'
    let bFPerp := fun k s ω' ↦ bF k s ω' - (ρ * C (F s ω') / α) * bσ k s ω'
    let ΔB := fun s ω' ↦ Δ s ω' + ρ * (α / C (F s ω')) * Λ s ω'
    let ΛB := fun s ω' ↦ Λ s ω' + ρ * (C (F s ω') / α) * Δ s ω'
    ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
      shapleyValue (sabrMartingaleLocalItoGame C F σProc Δ Λ ρ α t ω) 0 = (1 / 2) *
          (multiWienerLocalItoIntegral (fun k s ω' ↦ ΔB s ω' * bF k s ω') t ω +
            multiWienerLocalItoIntegral (fun k s ω' ↦ Δ s ω' * bFPerp k s ω') t ω) ∧
        shapleyValue (sabrMartingaleLocalItoGame C F σProc Δ Λ ρ α t ω) 1 = (1 / 2) *
          (multiWienerLocalItoIntegral (fun k s ω' ↦ ΛB s ω' * bσ k s ω') t ω +
            multiWienerLocalItoIntegral (fun k s ω' ↦ Λ s ω' * bσPerp k s ω') t ω) := by
  intro bF bσ bσPerp bFPerp ΔB ΛB
  let ℱ := multiWienerFiltration (Fin 2); let P := multiWienerMeasure (Fin 2)
  have hinv := sabr_martingale_localItoIntegral_invariance C F σProc Δ Λ ρ α hC hα
  dsimp only at hinv
  have hΔB k : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ ΔB s ω' * bF k s ω') := by
    convert (hΔF k).add (hΛF k) using 1; ext s ω'; dsimp only [ΔB, bF]; ring
  have hΔp k : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ Δ s ω' * bFPerp k s ω') := by
    convert (hΔF k).sub (hΔσ k) using 1; ext s ω'; dsimp only [bFPerp, Pi.sub_apply]; ring
  have hΛB k : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ ΛB s ω' * bσ k s ω') := by
    convert (hΛσ k).add (hΔσ k) using 1; ext s ω'; dsimp only [ΛB, bσ]; ring
  have hΛp k : LocallyBrownianIntegrable ℱ P (fun s ω' ↦ Λ s ω' * bσPerp k s ω') := by
    convert (hΛσ k).sub (hΛF k) using 1; ext s ω'; dsimp only [bσPerp, Pi.sub_apply]; ring
  have hsub0 := multiWienerLocalItoIntegral_sub_indist (fun k ↦ (hΔp k).add (hΛB k)) hΛB
  rw [show (fun k s ω' ↦ (Δ s ω' * bFPerp k s ω' + ΛB s ω' * bσ k s ω') -
      ΛB s ω' * bσ k s ω') = fun k s ω' ↦ Δ s ω' * bFPerp k s ω' by
    ext k s ω'; ring] at hsub0
  filter_upwards [hsub0, multiWienerLocalItoIntegral_add_indist hΔB hΛp] with ω hω0 hω1 t
  have h0t := hω0 t; have h1t := hω1 t; simp only [Pi.sub_apply, Pi.add_apply] at h0t h1t
  refine ⟨?_, ?_⟩
  · rw [shapleyValue_fin2_zero _ (sabrMartingaleLocalItoGame_empty ..),
      sabrMartingaleLocalItoGame_pair, sabrMartingaleLocalItoGame_singleton_zero,
      sabrMartingaleLocalItoGame_singleton_one, ← congrFun (congrFun hinv.2 t) ω]
    linarith [h0t]
  · rw [shapleyValue_fin2_one _ (sabrMartingaleLocalItoGame_empty ..),
      sabrMartingaleLocalItoGame_pair, sabrMartingaleLocalItoGame_singleton_zero,
      sabrMartingaleLocalItoGame_singleton_one, ← congrFun (congrFun hinv.1 t) ω, h1t]; ring

end SabrLocalItoGame

/-- Non-degenerate normal-SABR witness for `sabrMartingaleLocalItoGame`. -/
theorem sabrMartingaleLocalItoGame_normalSABR_witness :
    let C : ℝ → ℝ := fun _ ↦ 1; let F := sabrNormalForward 2 1 (1 / 2) 1
    let σProc := sabrExpVol 1 (1 / 2) 1
    let Δ : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun _ _ ↦ 2
    let Λ : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun _ _ ↦ 3
    (∀ t ω, IsCoalitionalGame (sabrMartingaleLocalItoGame C F σProc Δ Λ (1 / 2) 1 t ω)) ∧
      ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), ∀ t : ℝ≥0,
        shapleyValue (sabrMartingaleLocalItoGame C F σProc Δ Λ (1 / 2) 1 t ω) 0 = (1 / 2) *
          (multiWienerLocalItoIntegral (fun k s ω' ↦
            (2 + (1 / 2) * (1 / 1) * 3) * sabrForwardDiff C F σProc k s ω') t ω +
            multiWienerLocalItoIntegral (fun k s ω' ↦ 2 * (sabrForwardDiff C F σProc k s ω' -
              ((1 / 2) * 1 / 1) * sabrVolDiff (1 / 2) 1 σProc k s ω')) t ω) := by
  have hρ : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbF := (isMultiLocalItoProcess_sabrNormalForward 2 1 hρ 1).locallyBrownianIntegrable_diff
  have hbσ := (isMultiLocalItoProcess_sabrExpVol 1 hρ 1).locallyBrownianIntegrable_diff
  refine ⟨fun t ω ↦ isCoalitionalGame_sabrMartingaleLocalItoGame _ _ _ _ _ _ _ t ω, ?_⟩
  have hsh := shapleyValue_sabrMartingaleLocalItoGame (fun _ ↦ 1) (sabrNormalForward 2 1 (1 / 2) 1)
    (sabrExpVol 1 (1 / 2) 1) (fun _ _ ↦ 2) (fun _ _ ↦ 3) (1 / 2) 1 (fun _ _ ↦ one_ne_zero)
    one_ne_zero (fun k ↦ (hbF k).const_mul 2) (fun k ↦ (hbσ k).const_mul 3)
    (fun k ↦ (hbF k).const_mul ((1 / 2 : ℝ) * 1 / 1 * 3))
    (fun k ↦ (hbσ k).const_mul ((1 / 2 : ℝ) * 1 / 1 * 2))
  filter_upwards [hsh] with ω hω t; exact (hω t).1

end Papers.arxiv_2103_05453
