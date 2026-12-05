module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Hamzeh Beyranvand, Mohammad
   Javad Emadi, "UAV-Assisted Underwater Sensor Networks using RF and Optical Wireless Links",
   arXiv:2104.13236 (v1), https://arxiv.org/abs/2104.13236, DOI:
   https://doi.org/10.1109/JLT.2021.3114163. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13236.Performance

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Cdf

/-!
# Printed Closed-Form BER Counterexamples and Joint Non-Vacuity Witness

This module formalizes under standard Lean axioms exact counterexamples to the printed closed-form
and integral BER approximations in Section 3-C (`\label{Sec:Sec3}`, Eqs. (38)–(41)) of
`Manuscript.tex`, together with a joint intended-domain non-vacuity
witness on `table3TripleHopLink .clear 1`, `table3TddFrame`, and `offCenterQpdField`.

## Main declarations

* `Papers.arxiv_2104_13236.UwocLink.uwocBerPaper`,
  `Papers.arxiv_2104_13236.UwocLink.uwocBerPaper_eq`,
  `Papers.arxiv_2104_13236.UwocLink.exists_table3UwocLink_uwocBerPaper_gt_one`: algebraic
  normalization and high-power counterexample (`> 1`) for the printed UWOC average BER Eq. (38).
* `Papers.arxiv_2104_13236.FsoLink.table3FsoLink_pointingRatio_sq_bounds`,
  `Papers.arxiv_2104_13236.FsoLink.dtsBerPaper`,
  `Papers.arxiv_2104_13236.FsoLink.exists_table3FsoLink_dtsBerPaper_lt_zero`,
  `Papers.arxiv_2104_13236.FsoLink.exists_table3FsoLink_dtsBerPaper_gt_one`: two-sided pointing
  ratio bracket `28 / 3 < ζ^2 < 32 / 3` and both high-power (`< 0`) and low-power (`> 1`)
  counterexamples for the printed DTS average BER Eq. (39).
* `Papers.arxiv_2104_13236.FsoLink.gaussianCdf_ne_half_erfc_pos`,
  `Papers.arxiv_2104_13236.FsoLink.rrsBerPaperIntegral`,
  `Papers.arxiv_2104_13236.FsoLink.rrsBerPaperIntegral_eq_half_sub`,
  `Papers.arxiv_2104_13236.FsoLink.exists_table3FsoLink_rrsBerPaperIntegral_gt_exact`,
  `Papers.arxiv_2104_13236.FsoLink.rrsBerPaperClosed`,
  `Papers.arxiv_2104_13236.FsoLink.exists_table3FsoLink_rrsBerPaperClosed_lt_zero`: Gaussian tail
  sign inversion (`1 / 2 - P_{e_2}`) and high-power counterexample (`< 0`) for the printed RRS
  average BER Eq. (40).
* `Papers.arxiv_2104_13236.RfLink.rfBerPaper`,
  `Papers.arxiv_2104_13236.RfLink.table3RfLink_rfBerPaper_one_lt_zero`,
  `Papers.arxiv_2104_13236.RfLink.table3RfLink_rfBerPaper_ten_gt_one`: concrete `P = 1` (`< 0`)
  and `P = 10` (`> 1`) counterexamples for the printed RF average BER Eq. (41).
* `Papers.arxiv_2104_13236.table3TripleHopLink_joint_nonvacuity`: joint non-vacuity witness
  verifying strict `(0, 1)` outage probability, DBF BER, TDD efficiency, and QPD alignment on
  concrete benchmark data.

## Source correspondence

* `Manuscript.tex` (`arXiv:2104.13236v1`):
  - Section 3-C, Eq. (38): `UwocLink.uwocBerPaper`,
    `UwocLink.uwocBerPaper_eq`, `UwocLink.exists_table3UwocLink_uwocBerPaper_gt_one`.
  - Section 3-C, Eq. (39): `FsoLink.table3FsoLink_pointingRatio_sq_bounds`,
    `FsoLink.dtsBerPaper`, `FsoLink.exists_table3FsoLink_dtsBerPaper_lt_zero`,
    `FsoLink.exists_table3FsoLink_dtsBerPaper_gt_one`.
  - Section 3-C, Eq. (40): `FsoLink.gaussianCdf_ne_half_erfc_pos`,
    `FsoLink.rrsBerPaperIntegral`, `FsoLink.rrsBerPaperIntegral_eq_half_sub`,
    `FsoLink.exists_table3FsoLink_rrsBerPaperIntegral_gt_exact`, `FsoLink.rrsBerPaperClosed`,
    `FsoLink.exists_table3FsoLink_rrsBerPaperClosed_lt_zero`.
  - Section 3-C, Eq. (41): `RfLink.rfBerPaper`,
    `RfLink.table3RfLink_rfBerPaper_one_lt_zero`, `RfLink.table3RfLink_rfBerPaper_ten_gt_one`.

## Formalization Notes

* **Printed UWOC average BER (Section 3-C, Eq. (38))**: inherits the missing
  `exp(φ_k') / \bar{\gamma}_k` factor from Eq. (10) and omits `exp(-q * γ)` in the closed-form
  integral, yielding unbounded growth `> 1` at high power
  (`exists_table3UwocLink_uwocBerPaper_gt_one`).
* **Printed DTS average BER (Section 3-C, Eq. (39))**: inherits Eq. (19), omits `exp(-q * γ)`,
  and substitutes `\xi^2` for `\zeta^2`. With `\xi^2 = \zeta^2` on `table3FsoLink`, all eight
  Gamma arguments are strictly negative (`28 / 3 < \zeta^2 < 32 / 3`), taking negative values at
  high power (`exists_table3FsoLink_dtsBerPaper_lt_zero`) and exceeding `1` at low power
  (`exists_table3FsoLink_dtsBerPaper_gt_one`).
* **Printed RRS average BER (Section 3-C, Eq. (40))**: writes `erfc(+z / √2) / 2` for `Φ(z)`
  (`gaussianCdf_ne_half_erfc_pos`), causing the integral form to evaluate to `1 / 2 - P_{e_2,j,k}`
  (`rrsBerPaperIntegral_eq_half_sub`), and omits `exp(-q * γ)` in the closed form, yielding
  negative values (`exists_table3FsoLink_rrsBerPaperClosed_lt_zero`).
* **Printed RF average BER (Section 3-C, Eq. (41))**: drops `G_l` inside `γ(m, ...)` and omits
  `exp(-q * γ)` in the closed form, yielding negative values at `P = 1`
  (`table3RfLink_rfBerPaper_one_lt_zero`) and values `> 1` at `P = 10`
  (`table3RfLink_rfBerPaper_ten_gt_one`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability TauCeti.Real
open PaperLib
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2104_13236

/-! ### 1. Printed BER Closed-Form Counterexamples (Eqs. (38)–(41)) -/

section PrintedBerCounterexamples

namespace UwocLink

/-- Printed closed-form UWOC average BER formula from Eq. (38). -/
def uwocBerPaper (u : UwocLink) (p q : ℝ) : ℝ :=
  let ξ2 := u.pointingJitterRatio ^ 2
  let σ2 := u.logAmpVariance
  let c₁ := Real.log (u.pointingGain * u.pathLoss * √u.avgSnr) - u.phi
  let c₂ := c₁ + 4 * σ2 * ξ2
  (q ^ p * u.avgSnr * u.phiPrime / (2 * Real.Gamma p)) * Real.exp (-u.phi * ξ2) *
    (2 * Real.exp (-(c₁ * (8 * σ2 * ξ2 + c₁) / (8 * σ2))) *
      (Real.exp ((8 * σ2 * (ξ2 + 2 * p) + 2 * c₁) ^ 2 / (32 * σ2)) / (ξ2 + 2 * p) -
        Real.exp ((8 * σ2 * (ξ2 + 2 * p + 2) + 2 * c₁) ^ 2 / (32 * σ2)) / (ξ2 + 2 * p + 2)) +
      Real.exp (2 * σ2 * ξ2 ^ 2) *
        (Real.exp ((p + 1) * (8 * σ2 * (p + 1) + 2 * c₂)) / (p + 1) -
          Real.exp (p * (8 * σ2 * p + 2 * c₂)) / p))

theorem uwocBerPaper_def (u : UwocLink) (p q : ℝ) :
    u.uwocBerPaper p q =
      let ξ2 := u.pointingJitterRatio ^ 2
      let σ2 := u.logAmpVariance
      let c₁ := Real.log (u.pointingGain * u.pathLoss * √u.avgSnr) - u.phi
      let c₂ := c₁ + 4 * σ2 * ξ2
      (q ^ p * u.avgSnr * u.phiPrime / (2 * Real.Gamma p)) * Real.exp (-u.phi * ξ2) *
        (2 * Real.exp (-(c₁ * (8 * σ2 * ξ2 + c₁) / (8 * σ2))) *
          (Real.exp ((8 * σ2 * (ξ2 + 2 * p) + 2 * c₁) ^ 2 / (32 * σ2)) / (ξ2 + 2 * p) -
            Real.exp ((8 * σ2 * (ξ2 + 2 * p + 2) + 2 * c₁) ^ 2 / (32 * σ2)) / (ξ2 + 2 * p + 2)) +
          Real.exp (2 * σ2 * ξ2 ^ 2) *
            (Real.exp ((p + 1) * (8 * σ2 * (p + 1) + 2 * c₂)) / (p + 1) -
              Real.exp (p * (8 * σ2 * p + 2 * c₂)) / p)) := by rfl

/-- Exact algebraic simplification of `u.uwocBerPaper p q` isolating the `exp(e₂)` term whose
coefficient `ξ^2 / ((p + 1) * (ξ^2 + 2p + 2))` is strictly positive for every `UwocLink` and
`p > 0`. -/
theorem uwocBerPaper_eq (u : UwocLink) {p : ℝ} (hp : 0 < p) (q : ℝ) :
    u.uwocBerPaper p q =
      (q ^ p * u.avgSnr * u.phiPrime / (2 * Real.Gamma p)) *
        ((u.pointingJitterRatio ^ 2 /
            ((p + 1) * (u.pointingJitterRatio ^ 2 + 2 * p + 2))) *
          Real.exp (-u.phi * u.pointingJitterRatio ^ 2 +
            2 * u.logAmpVariance * (u.pointingJitterRatio ^ 2 + 2 * p + 2) ^ 2 +
            2 * (p + 1) * (Real.log (u.pointingGain * u.pathLoss * √u.avgSnr) - u.phi)) -
        (u.pointingJitterRatio ^ 2 / (p * (u.pointingJitterRatio ^ 2 + 2 * p))) *
          Real.exp (-u.phi * u.pointingJitterRatio ^ 2 +
            2 * u.logAmpVariance * (u.pointingJitterRatio ^ 2 + 2 * p) ^ 2 +
            2 * p * (Real.log (u.pointingGain * u.pathLoss * √u.avgSnr) - u.phi))) := by
  set ξ2 := u.pointingJitterRatio ^ 2
  set σ2 := u.logAmpVariance
  set c₁ := Real.log (u.pointingGain * u.pathLoss * √u.avgSnr) - u.phi
  set c₂ := c₁ + 4 * σ2 * ξ2
  have hσ : σ2 ≠ 0 := u.logAmpVariance_pos.ne'
  have hξ : 0 < ξ2 := sq_pos_of_pos u.pointingJitterRatio_pos
  have hc₂ : c₂ = c₁ + 4 * σ2 * ξ2 := rfl
  have hexp1 : -u.phi * ξ2 + (-(c₁ * (8 * σ2 * ξ2 + c₁) / (8 * σ2)) +
      (8 * σ2 * (ξ2 + 2 * p) + 2 * c₁) ^ 2 / (32 * σ2)) =
      -u.phi * ξ2 + 2 * σ2 * (ξ2 + 2 * p) ^ 2 + 2 * p * c₁ := by
    field_simp [hσ]; ring
  have hexp4 : -u.phi * ξ2 + (2 * σ2 * ξ2 ^ 2 + p * (8 * σ2 * p + 2 * c₂)) =
      -u.phi * ξ2 + 2 * σ2 * (ξ2 + 2 * p) ^ 2 + 2 * p * c₁ := by
    rw [hc₂]; ring
  have hexp2 : -u.phi * ξ2 + (-(c₁ * (8 * σ2 * ξ2 + c₁) / (8 * σ2)) +
      (8 * σ2 * (ξ2 + 2 * p + 2) + 2 * c₁) ^ 2 / (32 * σ2)) =
      -u.phi * ξ2 + 2 * σ2 * (ξ2 + 2 * p + 2) ^ 2 + 2 * (p + 1) * c₁ := by
    field_simp [hσ]; ring
  have hexp3 : -u.phi * ξ2 + (2 * σ2 * ξ2 ^ 2 + (p + 1) * (8 * σ2 * (p + 1) + 2 * c₂)) =
      -u.phi * ξ2 + 2 * σ2 * (ξ2 + 2 * p + 2) ^ 2 + 2 * (p + 1) * c₁ := by
    rw [hc₂]; ring
  have e_eq1 : Real.exp (-u.phi * ξ2) * Real.exp (-(c₁ * (8 * σ2 * ξ2 + c₁) / (8 * σ2))) *
      Real.exp ((8 * σ2 * (ξ2 + 2 * p) + 2 * c₁) ^ 2 / (32 * σ2)) =
      Real.exp (-u.phi * ξ2 + 2 * σ2 * (ξ2 + 2 * p) ^ 2 + 2 * p * c₁) := by
    rw [← Real.exp_add, ← Real.exp_add, add_assoc, hexp1]
  have e_eq4 : Real.exp (-u.phi * ξ2) * Real.exp (2 * σ2 * ξ2 ^ 2) *
      Real.exp (p * (8 * σ2 * p + 2 * c₂)) =
      Real.exp (-u.phi * ξ2 + 2 * σ2 * (ξ2 + 2 * p) ^ 2 + 2 * p * c₁) := by
    rw [← Real.exp_add, ← Real.exp_add, add_assoc, hexp4]
  have e_eq2 : Real.exp (-u.phi * ξ2) * Real.exp (-(c₁ * (8 * σ2 * ξ2 + c₁) / (8 * σ2))) *
      Real.exp ((8 * σ2 * (ξ2 + 2 * p + 2) + 2 * c₁) ^ 2 / (32 * σ2)) =
      Real.exp (-u.phi * ξ2 + 2 * σ2 * (ξ2 + 2 * p + 2) ^ 2 + 2 * (p + 1) * c₁) := by
    rw [← Real.exp_add, ← Real.exp_add, add_assoc, hexp2]
  have e_eq3 : Real.exp (-u.phi * ξ2) * Real.exp (2 * σ2 * ξ2 ^ 2) *
      Real.exp ((p + 1) * (8 * σ2 * (p + 1) + 2 * c₂)) =
      Real.exp (-u.phi * ξ2 + 2 * σ2 * (ξ2 + 2 * p + 2) ^ 2 + 2 * (p + 1) * c₁) := by
    rw [← Real.exp_add, ← Real.exp_add, add_assoc, hexp3]
  have hcoef1 : 1 / p - 2 / (ξ2 + 2 * p) = ξ2 / (p * (ξ2 + 2 * p)) := by
    field_simp [hp.ne', (by positivity : ξ2 + 2 * p ≠ 0)]; ring
  have hcoef2 : 1 / (p + 1) - 2 / (ξ2 + 2 * p + 2) = ξ2 / ((p + 1) * (ξ2 + 2 * p + 2)) := by
    field_simp [(by positivity : p + 1 ≠ 0), (by positivity : ξ2 + 2 * p + 2 ≠ 0)]; ring
  rw [uwocBerPaper_def]
  dsimp only
  change (q ^ p * u.avgSnr * u.phiPrime / (2 * Real.Gamma p)) * Real.exp (-u.phi * ξ2) *
      (2 * Real.exp (-(c₁ * (8 * σ2 * ξ2 + c₁) / (8 * σ2))) *
        (Real.exp ((8 * σ2 * (ξ2 + 2 * p) + 2 * c₁) ^ 2 / (32 * σ2)) / (ξ2 + 2 * p) -
          Real.exp ((8 * σ2 * (ξ2 + 2 * p + 2) + 2 * c₁) ^ 2 / (32 * σ2)) / (ξ2 + 2 * p + 2)) +
        Real.exp (2 * σ2 * ξ2 ^ 2) *
          (Real.exp ((p + 1) * (8 * σ2 * (p + 1) + 2 * c₂)) / (p + 1) -
            Real.exp (p * (8 * σ2 * p + 2 * c₂)) / p)) = _
  set A := Real.exp (-u.phi * ξ2 + 2 * σ2 * (ξ2 + 2 * p) ^ 2 + 2 * p * c₁)
  set B := Real.exp (-u.phi * ξ2 + 2 * σ2 * (ξ2 + 2 * p + 2) ^ 2 + 2 * (p + 1) * c₁)
  have hinner : Real.exp (-u.phi * ξ2) *
      (2 * Real.exp (-(c₁ * (8 * σ2 * ξ2 + c₁) / (8 * σ2))) *
        (Real.exp ((8 * σ2 * (ξ2 + 2 * p) + 2 * c₁) ^ 2 / (32 * σ2)) / (ξ2 + 2 * p) -
          Real.exp ((8 * σ2 * (ξ2 + 2 * p + 2) + 2 * c₁) ^ 2 / (32 * σ2)) / (ξ2 + 2 * p + 2)) +
        Real.exp (2 * σ2 * ξ2 ^ 2) *
          (Real.exp ((p + 1) * (8 * σ2 * (p + 1) + 2 * c₂)) / (p + 1) -
            Real.exp (p * (8 * σ2 * p + 2 * c₂)) / p)) =
      (1 / (p + 1) - 2 / (ξ2 + 2 * p + 2)) * B - (1 / p - 2 / (ξ2 + 2 * p)) * A := by
    calc Real.exp (-u.phi * ξ2) * _ =
          2 / (ξ2 + 2 * p) * (Real.exp (-u.phi * ξ2) *
            Real.exp (-(c₁ * (8 * σ2 * ξ2 + c₁) / (8 * σ2))) *
            Real.exp ((8 * σ2 * (ξ2 + 2 * p) + 2 * c₁) ^ 2 / (32 * σ2))) -
          2 / (ξ2 + 2 * p + 2) * (Real.exp (-u.phi * ξ2) *
            Real.exp (-(c₁ * (8 * σ2 * ξ2 + c₁) / (8 * σ2))) *
            Real.exp ((8 * σ2 * (ξ2 + 2 * p + 2) + 2 * c₁) ^ 2 / (32 * σ2))) +
          1 / (p + 1) * (Real.exp (-u.phi * ξ2) * Real.exp (2 * σ2 * ξ2 ^ 2) *
            Real.exp ((p + 1) * (8 * σ2 * (p + 1) + 2 * c₂))) -
          1 / p * (Real.exp (-u.phi * ξ2) * Real.exp (2 * σ2 * ξ2 ^ 2) *
            Real.exp (p * (8 * σ2 * p + 2 * c₂))) := by ring
      _ = 2 / (ξ2 + 2 * p) * A - 2 / (ξ2 + 2 * p + 2) * B + 1 / (p + 1) * B - 1 / p * A := by
          rw [e_eq1, e_eq2, e_eq3, e_eq4]
      _ = (1 / (p + 1) - 2 / (ξ2 + 2 * p + 2)) * B - (1 / p - 2 / (ξ2 + 2 * p)) * A := by ring
  rw [mul_assoc, hinner, hcoef1, hcoef2]

/-- High-power counterexample for printed Eq. (38): on `table3UwocLink` at `(p, q) = (1/2, 1/4)`,
there exists `P > 0` with `uwocBerPaper > 1`. -/
theorem exists_table3UwocLink_uwocBerPaper_gt_one :
    ∃ (P : ℝ) (hP : 0 < P), 1 < (table3UwocLink P hP).uwocBerPaper ookBerP ookBerQ := by
  set u₁ := table3UwocLink 1 one_pos
  set ξ2 := u₁.pointingJitterRatio ^ 2
  set σ2 := u₁.logAmpVariance
  set φ := u₁.phi
  set φ' := u₁.phiPrime
  set h := u₁.pointingGain * u₁.pathLoss
  have hh : 0 < h := mul_pos u₁.pointingGain_pos u₁.pathLoss_pos
  have hσ : 0 < σ2 := u₁.logAmpVariance_pos
  have hξ : 0 < ξ2 := sq_pos_of_pos u₁.pointingJitterRatio_pos
  set k₁ := ξ2 / ((ookBerP + 1) * (ξ2 + 2 * ookBerP + 2)) *
    Real.exp (-φ * ξ2 + 2 * σ2 * (ξ2 + 2 * ookBerP + 2) ^ 2 +
      2 * (ookBerP + 1) * (Real.log h - φ))
  set k₂ := ξ2 / (ookBerP * (ξ2 + 2 * ookBerP)) *
    Real.exp (-φ * ξ2 + 2 * σ2 * (ξ2 + 2 * ookBerP) ^ 2 +
      2 * ookBerP * (Real.log h - φ))
  have hk₁ : 0 < k₁ := by
    dsimp [k₁]; have := ookBerP_pos; positivity
  have hk₂ : 0 < k₂ := by
    dsimp [k₂]; have := ookBerP_pos; positivity
  set Cpre := ookBerQ ^ ookBerP * φ' / (2 * Real.Gamma ookBerP)
  have hCpre : 0 < Cpre := by
    dsimp [Cpre]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos ookBerQ_pos _) u₁.phiPrime_pos)
      (mul_pos two_pos (Real.Gamma_pos_of_pos ookBerP_pos))
  set P₀ := max 1 (max ((k₂ + 2) / k₁) (1 / Cpre))
  have hP : 0 < P₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hP1 : 1 ≤ P₀ := le_max_left _ _
  have hP2 : (k₂ + 2) / k₁ ≤ P₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hP3 : 1 / Cpre ≤ P₀ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨P₀, hP, ?_⟩
  set u := table3UwocLink P₀ hP
  rw [u.uwocBerPaper_eq ookBerP_pos ookBerQ]
  have hu_ξ : u.pointingJitterRatio ^ 2 = ξ2 := by
    simp [u, u₁, ξ2, table3UwocLink_def]
  have hu_σ : u.logAmpVariance = σ2 := by
    simp [u, u₁, σ2, UwocLink.logAmpVariance_def, UwocLink.waveNumber_def, table3UwocLink_def]
  have hu_φ : u.phi = φ := by
    simp [u, u₁, φ, UwocLink.phi_def, UwocLink.logAmpVariance_def, UwocLink.waveNumber_def,
      table3UwocLink_def]
  have hu_φ' : u.phiPrime = φ' := by
    simp [u, u₁, φ', UwocLink.phiPrime_def, UwocLink.logAmpVariance_def, UwocLink.waveNumber_def,
      table3UwocLink_def]
  have hu_h : u.pointingGain * u.pathLoss = h := by
    simp [u, u₁, h, UwocLink.pathLoss_def, table3UwocLink_def]
  have hu_avg : u.avgSnr = P₀ := by simp [u, UwocLink.avgSnr_def, table3UwocLink_def]
  have hlog : Real.log (h * √P₀) = Real.log h + Real.log P₀ / 2 := by
    rw [Real.log_mul hh.ne' (Real.sqrt_pos.mpr hP).ne', Real.sqrt_eq_rpow, Real.log_rpow hP]
    ring
  have hE2 : Real.exp (-φ * ξ2 + 2 * σ2 * (ξ2 + 2 * ookBerP + 2) ^ 2 +
      2 * (ookBerP + 1) * (Real.log (h * √P₀) - φ)) =
      P₀ ^ ((3 : ℝ) / 2) * Real.exp (-φ * ξ2 + 2 * σ2 * (ξ2 + 2 * ookBerP + 2) ^ 2 +
        2 * (ookBerP + 1) * (Real.log h - φ)) := by
    rw [hlog, ookBerP_def]
    have hadd : -φ * ξ2 + 2 * σ2 * (ξ2 + 2 * (1 / 2 : ℝ) + 2) ^ 2 +
        2 * (1 / 2 + 1) * (Real.log h + Real.log P₀ / 2 - φ) =
        Real.log P₀ * ((3 : ℝ) / 2) + (-φ * ξ2 + 2 * σ2 * (ξ2 + 2 * (1 / 2) + 2) ^ 2 +
          2 * (1 / 2 + 1) * (Real.log h - φ)) := by ring
    rw [hadd, Real.exp_add, ← Real.rpow_def_of_pos hP]
  have hE1 : Real.exp (-φ * ξ2 + 2 * σ2 * (ξ2 + 2 * ookBerP) ^ 2 +
      2 * ookBerP * (Real.log (h * √P₀) - φ)) =
      P₀ ^ ((1 : ℝ) / 2) * Real.exp (-φ * ξ2 + 2 * σ2 * (ξ2 + 2 * ookBerP) ^ 2 +
        2 * ookBerP * (Real.log h - φ)) := by
    rw [hlog, ookBerP_def]
    have hadd : -φ * ξ2 + 2 * σ2 * (ξ2 + 2 * (1 / 2 : ℝ)) ^ 2 +
        2 * (1 / 2) * (Real.log h + Real.log P₀ / 2 - φ) =
        Real.log P₀ * ((1 : ℝ) / 2) + (-φ * ξ2 + 2 * σ2 * (ξ2 + 2 * (1 / 2)) ^ 2 +
          2 * (1 / 2) * (Real.log h - φ)) := by ring
    rw [hadd, Real.exp_add, ← Real.rpow_def_of_pos hP]
  rw [hu_ξ, hu_σ, hu_φ, hu_φ', hu_h, hu_avg, hE2, hE1]
  have hrew : ookBerQ ^ ookBerP * P₀ * φ' / (2 * Real.Gamma ookBerP) *
      (ξ2 / ((ookBerP + 1) * (ξ2 + 2 * ookBerP + 2)) *
        (P₀ ^ ((3 : ℝ) / 2) * Real.exp (-φ * ξ2 + 2 * σ2 * (ξ2 + 2 * ookBerP + 2) ^ 2 +
          2 * (ookBerP + 1) * (Real.log h - φ))) -
      ξ2 / (ookBerP * (ξ2 + 2 * ookBerP)) *
        (P₀ ^ ((1 : ℝ) / 2) * Real.exp (-φ * ξ2 + 2 * σ2 * (ξ2 + 2 * ookBerP) ^ 2 +
          2 * ookBerP * (Real.log h - φ)))) =
      (Cpre * P₀) * (P₀ ^ ((1 : ℝ) / 2) * (P₀ * k₁ - k₂)) := by
    have hpow : P₀ ^ ((3 : ℝ) / 2) = P₀ * P₀ ^ ((1 : ℝ) / 2) := by
      conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hP, Real.rpow_one]
    rw [hpow]
    dsimp [Cpre, k₁, k₂]
    ring
  rw [hrew]
  have hCpreP : 1 ≤ Cpre * P₀ := (div_le_iff₀' hCpre).mp hP3
  have hk_ge : 2 ≤ P₀ * k₁ - k₂ := by
    have h1 := (div_le_iff₀ hk₁).mp hP2
    linarith
  have hp1 : 1 ≤ P₀ ^ ((1 : ℝ) / 2) := Real.one_le_rpow hP1 (by norm_num)
  have hprod1 : 1 < P₀ ^ ((1 : ℝ) / 2) * (P₀ * k₁ - k₂) := by
    calc (1 : ℝ) < 1 * 2 := by norm_num
      _ ≤ P₀ ^ ((1 : ℝ) / 2) * (P₀ * k₁ - k₂) :=
        mul_le_mul hp1 hk_ge (by norm_num) (by positivity)
  exact lt_of_lt_of_le hprod1 (le_mul_of_one_le_left (by positivity) hCpreP)

end UwocLink

namespace FsoLink

/-- Printed closed-form DTS average BER formula from Eq. (39), parameterized by an arbitrary
pointing-jitter constant `ξ2` (`\xi^2` in Eq. (39), intended to match `ζ^2`). -/
def dtsBerPaper (f : FsoLink) (dir : LinkDirection) (ξ2 p q : ℝ) : ℝ :=
  let ζ2 := f.pointingRatio ^ 2
  let c₃ := (ζ2 - 2) / 8 + p
  let A := f.dtsGamma0 dir ^ 2 * f.dtsAvgSnr dir
  (q ^ p * Real.exp (1 / f.alpha ^ 2) / (√π * Real.Gamma p)) *
    (ζ2 * f.dtsAvgSnr dir * A ^ (-ζ2 / 2 + p + 1) / (ζ2 + 6)) *
    (A ^ q *
      (-Real.Gamma (-ξ2 + 2 * c₃ + 9 / 2) / (c₃ + 2) -
        Real.Gamma (-ξ2 + 2 * c₃ + 7 / 2) / (2 * f.alpha ^ 2 * (c₃ + 2)) +
        Real.Gamma (-3 / 4 * ξ2 + 2 * p + 4) / (p + 1) -
        Real.Gamma (-3 / 4 * ξ2 + 2 * p + 3) / (2 * f.alpha ^ 2 * (p + 1))) +
      (Real.Gamma (-ξ2 + 2 * c₃ + 5 / 2) / (c₃ + 1) +
        Real.Gamma (-ξ2 + 2 * c₃ + 3 / 2) / (2 * f.alpha ^ 2 * (c₃ + 1)) -
        Real.Gamma (-3 / 4 * ξ2 + 2 * p + 2) / p +
        Real.Gamma (-3 / 4 * ξ2 + 2 * p + 1) / (2 * f.alpha ^ 2 * p)))

theorem dtsBerPaper_def (f : FsoLink) (dir : LinkDirection) (ξ2 p q : ℝ) :
    f.dtsBerPaper dir ξ2 p q =
      let ζ2 := f.pointingRatio ^ 2
      let c₃ := (ζ2 - 2) / 8 + p
      let A := f.dtsGamma0 dir ^ 2 * f.dtsAvgSnr dir
      (q ^ p * Real.exp (1 / f.alpha ^ 2) / (√π * Real.Gamma p)) *
        (ζ2 * f.dtsAvgSnr dir * A ^ (-ζ2 / 2 + p + 1) / (ζ2 + 6)) *
        (A ^ q *
          (-Real.Gamma (-ξ2 + 2 * c₃ + 9 / 2) / (c₃ + 2) -
            Real.Gamma (-ξ2 + 2 * c₃ + 7 / 2) / (2 * f.alpha ^ 2 * (c₃ + 2)) +
            Real.Gamma (-3 / 4 * ξ2 + 2 * p + 4) / (p + 1) -
            Real.Gamma (-3 / 4 * ξ2 + 2 * p + 3) / (2 * f.alpha ^ 2 * (p + 1))) +
          (Real.Gamma (-ξ2 + 2 * c₃ + 5 / 2) / (c₃ + 1) +
            Real.Gamma (-ξ2 + 2 * c₃ + 3 / 2) / (2 * f.alpha ^ 2 * (c₃ + 1)) -
            Real.Gamma (-3 / 4 * ξ2 + 2 * p + 2) / p +
            Real.Gamma (-3 / 4 * ξ2 + 2 * p + 1) / (2 * f.alpha ^ 2 * p))) := by rfl

private lemma eqBeamWaistSq_div_beamWaist_sq (f : FsoLink) :
    f.eqBeamWaistSq / f.beamWaist ^ 2 =
      ∫ u in (0 : ℝ)..1, Real.exp (f.detectorParam ^ 2 * (1 - u ^ 2)) := by
  set ν := f.detectorParam
  have hν : 0 < ν := f.detectorParam_pos
  have hpi_ne : (√π : ℝ) ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt : √(π / 4) = √π / 2 := by
    rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have herf : √(π / 4) * TauCeti.Real.erf ν / ν =
      (∫ t in (0 : ℝ)..ν, Real.exp (-t ^ 2)) / ν := by
    rw [hsqrt, TauCeti.Real.erf_def]
    congr 1; field_simp [hpi_ne]
  have hsub : (∫ t in (0 : ℝ)..ν, Real.exp (-t ^ 2)) =
      ν * ∫ u in (0 : ℝ)..1, Real.exp (-((ν * u) ^ 2)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun t ↦ Real.exp (-t ^ 2)) hν.ne'
      (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hcomp
    field_simp [hν.ne'] at hcomp ⊢
    exact hcomp.symm
  rw [eqBeamWaistSq_def]
  have hrew : f.beamWaist ^ 2 * √(π / 4) * TauCeti.Real.erf ν / ν * Real.exp (ν ^ 2) /
      f.beamWaist ^ 2 =
      ((√(π / 4) * TauCeti.Real.erf ν / ν) * Real.exp (ν ^ 2)) := by
    field_simp [f.beamWaist_pos.ne', hν.ne']
  rw [hrew, herf, hsub, mul_div_cancel_left₀ _ hν.ne',
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← Real.exp_add]
  congr 1; ring

private lemma intervalIntegral_antitone_four {g : ℝ → ℝ} (hg_anti : AntitoneOn g (Set.Icc 0 1))
    (hg_int : IntervalIntegrable g volume 0 1) :
    ∫ u in (0 : ℝ)..1, g u ≤
      (1 / 4 : ℝ) * (g 0 + g (1 / 4) + g (1 / 2) + g (3 / 4)) := by
  have hint1 : IntervalIntegrable g volume 0 (1 / 4) :=
    hg_int.mono_set (Set.uIcc_subset_uIcc (by simp) (by norm_num))
  have hint2 : IntervalIntegrable g volume (1 / 4) (1 / 2) :=
    hg_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hint3 : IntervalIntegrable g volume (1 / 2) (3 / 4) :=
    hg_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hint4 : IntervalIntegrable g volume (3 / 4) 1 :=
    hg_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by simp))
  have hsplit : ∫ u in (0 : ℝ)..1, g u =
      (∫ u in (0 : ℝ)..(1 / 4), g u) + (∫ u in (1 / 4 : ℝ)..(1 / 2), g u) +
        (∫ u in (1 / 2 : ℝ)..(3 / 4), g u) + (∫ u in (3 / 4 : ℝ)..1, g u) := by
    have ha := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hb := intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3
    have hc :=
      intervalIntegral.integral_add_adjacent_intervals ((hint1.trans hint2).trans hint3) hint4
    linarith
  have h1 : ∫ u in (0 : ℝ)..(1 / 4), g u ≤ (1 / 4 : ℝ) * g 0 := by
    calc ∫ u in (0 : ℝ)..(1 / 4), g u ≤ ∫ _ in (0 : ℝ)..(1 / 4), g 0 :=
          intervalIntegral.integral_mono_on (by norm_num) hint1 intervalIntegrable_const
            fun u hu ↦ hg_anti ⟨le_rfl, zero_le_one⟩ ⟨hu.1, hu.2.trans (by norm_num)⟩ hu.1
      _ = (1 / 4 : ℝ) * g 0 := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  have h2 : ∫ u in (1 / 4 : ℝ)..(1 / 2), g u ≤ (1 / 4 : ℝ) * g (1 / 4) :=
    (intervalIntegral.integral_mono_on (by norm_num) hint2 intervalIntegrable_const fun u hu ↦
      hg_anti ⟨by norm_num, by norm_num⟩ ⟨by linarith [hu.1], hu.2.trans (by norm_num)⟩
        hu.1).trans_eq (by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have h3 : ∫ u in (1 / 2 : ℝ)..(3 / 4), g u ≤ (1 / 4 : ℝ) * g (1 / 2) :=
    (intervalIntegral.integral_mono_on (by norm_num) hint3 intervalIntegrable_const fun u hu ↦
      hg_anti ⟨by norm_num, by norm_num⟩ ⟨by linarith [hu.1], hu.2.trans (by norm_num)⟩
        hu.1).trans_eq (by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have h4 : ∫ u in (3 / 4 : ℝ)..1, g u ≤ (1 / 4 : ℝ) * g (3 / 4) :=
    (intervalIntegral.integral_mono_on (by norm_num) hint4 intervalIntegrable_const fun u hu ↦
      hg_anti ⟨by norm_num, by norm_num⟩ ⟨by linarith [hu.1], hu.2⟩ hu.1).trans_eq
      (by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring)
  linarith

private lemma exp_ub_tiny {z : ℝ} (hz0 : 0 ≤ z) (hz2 : z ≤ 3 / 2) :
    Real.exp z ≤ if z ≤ 1 then 1 + z + z ^ 2 / 2 + 2 / 9 * z ^ 3
      else 2.7182818286 * (1 + (z - 1) + 3 / 4 * (z - 1) ^ 2) := by
  split_ifs with hz1
  · have hb := Real.exp_bound' hz0 hz1 (n := 3) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_zero, pow_one, div_one] at hb
    linarith
  · have hw0 : 0 ≤ z - 1 := by linarith
    have hw1 : z - 1 ≤ 1 := by linarith
    have hb := Real.exp_bound' hw0 hw1 (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_zero, pow_one, div_one] at hb
    have hsplit : Real.exp z = Real.exp 1 * Real.exp (z - 1) := by
      rw [← Real.exp_add]; congr 1; ring
    have he1 := Real.exp_one_lt_d9
    have he2 : Real.exp (z - 1) ≤ 1 + (z - 1) + 3 / 4 * (z - 1) ^ 2 := by linarith
    rw [hsplit]
    exact mul_le_mul he1.le he2 (Real.exp_nonneg _) (by positivity)

/-- Two-sided rational bracket `28 / 3 < ζ^2 < 32 / 3` for the pointing ratio `ζ^2` on
`table3FsoLink`. -/
theorem table3FsoLink_pointingRatio_sq_bounds (w : WeatherRegime) (P : ℝ) (hP : 0 < P) :
    (28 : ℝ) / 3 < (table3FsoLink w P hP).pointingRatio ^ 2 ∧
      (table3FsoLink w P hP).pointingRatio ^ 2 < 32 / 3 := by
  set f := table3FsoLink w P hP
  have hν_sq : f.detectorParam ^ 2 = π / 2 * (441 / 625 : ℝ) := by
    rw [FsoLink.detectorParam_def]
    have h1 : f.radialDistance = 21 / 20 := by simp [f, table3FsoLink_def]
    have h2 : f.beamWaist = 5 / 4 := by simp [f, table3FsoLink_def]
    rw [h1, h2, div_pow, mul_pow, Real.sq_sqrt (half_pos Real.pi_pos).le]
    ring
  have hpi_lb := Real.pi_gt_d4
  have hpi_ub := Real.pi_lt_d4
  have hx_lb : (11083 / 10000 : ℝ) < f.detectorParam ^ 2 := by rw [hν_sq]; linarith
  have hx_ub : f.detectorParam ^ 2 < 11084 / 10000 := by rw [hν_sq]; linarith
  have hζ_eq : f.pointingRatio ^ 2 = (625 / 144 : ℝ) *
      ∫ u in (0 : ℝ)..1, Real.exp (f.detectorParam ^ 2 * (1 - u ^ 2)) := by
    rw [FsoLink.pointingRatio_sq]
    have hbw : f.beamWaist = 5 / 4 := by simp [f, table3FsoLink_def]
    have hσ : f.pointingJitterStd = 3 / 10 := by simp [f, table3FsoLink_def]
    rw [← eqBeamWaistSq_div_beamWaist_sq f, hbw, hσ]
    have hconst : (625 / 144 : ℝ) = ((5 / 4 : ℝ) ^ 2) / (4 * ((3 / 10 : ℝ) ^ 2)) := by norm_num
    rw [hconst]
    ring
  constructor
  · have hlb_fn : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        1 + (11083 / 10000 : ℝ) * (1 - u ^ 2) +
          (11083 / 10000 : ℝ) ^ 2 * (1 - u ^ 2) ^ 2 / 2 +
          (11083 / 10000 : ℝ) ^ 3 * (1 - u ^ 2) ^ 3 / 6 ≤
          Real.exp (f.detectorParam ^ 2 * (1 - u ^ 2)) := by
      intro u hu
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hz_ge : (11083 / 10000 : ℝ) * (1 - u ^ 2) ≤ f.detectorParam ^ 2 * (1 - u ^ 2) :=
        mul_le_mul_of_nonneg_right hx_lb.le h1u
      have hsum := Real.sum_le_exp_of_nonneg (x := (11083 / 10000 : ℝ) * (1 - u ^ 2))
        (by positivity) 4
      have hpoly : ∑ k ∈ Finset.range 4,
            ((11083 / 10000 : ℝ) * (1 - u ^ 2)) ^ k / (k.factorial : ℝ) =
          1 + (11083 / 10000 : ℝ) * (1 - u ^ 2) +
            (11083 / 10000 : ℝ) ^ 2 * (1 - u ^ 2) ^ 2 / 2 +
            (11083 / 10000 : ℝ) ^ 3 * (1 - u ^ 2) ^ 3 / 6 := by
        simp [Finset.sum_range_succ, Nat.factorial]; ring
      rw [hpoly] at hsum
      exact hsum.trans (Real.exp_le_exp.mpr hz_ge)
    have hpoly_int : ∫ u in (0 : ℝ)..1,
        (1 + (11083 / 10000 : ℝ) * (1 - u ^ 2) +
          (11083 / 10000 : ℝ) ^ 2 * (1 - u ^ 2) ^ 2 / 2 +
          (11083 / 10000 : ℝ) ^ 3 * (1 - u ^ 2) ^ 3 / 6) ≤
        ∫ u in (0 : ℝ)..1, Real.exp (f.detectorParam ^ 2 * (1 - u ^ 2)) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun u : ℝ ↦ _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ ↦ _).intervalIntegrable _ _) hlb_fn
    have heval : ∫ u in (0 : ℝ)..1,
        (1 + (11083 / 10000 : ℝ) * (1 - u ^ 2) +
          (11083 / 10000 : ℝ) ^ 2 * (1 - u ^ 2) ^ 2 / 2 +
          (11083 / 10000 : ℝ) ^ 3 * (1 - u ^ 2) ^ 3 / 6) =
        1 + (11083 / 10000 : ℝ) * (2 / 3) +
          (11083 / 10000 : ℝ) ^ 2 * (8 / 15) / 2 +
          (11083 / 10000 : ℝ) ^ 3 * (16 / 35) / 6 := by
      have hexp : (fun u : ℝ ↦ 1 + (11083 / 10000 : ℝ) * (1 - u ^ 2) +
          (11083 / 10000 : ℝ) ^ 2 * (1 - u ^ 2) ^ 2 / 2 +
          (11083 / 10000 : ℝ) ^ 3 * (1 - u ^ 2) ^ 3 / 6) =
          fun u : ℝ ↦ (1 + 11083 / 10000 + (11083 / 10000) ^ 2 / 2 +
            (11083 / 10000) ^ 3 / 6) +
            (-(11083 / 10000) - (11083 / 10000) ^ 2 - (11083 / 10000) ^ 3 / 2) * u ^ 2 +
            ((11083 / 10000) ^ 2 / 2 + (11083 / 10000) ^ 3 / 2) * u ^ 4 +
            (-(11083 / 10000) ^ 3 / 6) * u ^ 6 := by
        ext u; ring
      rw [hexp]
      have h0 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ) + 11083 / 10000 +
          (11083 / 10000) ^ 2 / 2 + (11083 / 10000) ^ 3 / 6) volume 0 1 :=
        intervalIntegrable_const
      have h2 : IntervalIntegrable (fun u : ℝ ↦ (-(11083 / 10000 : ℝ) - (11083 / 10000) ^ 2 -
          (11083 / 10000) ^ 3 / 2) * u ^ 2) volume 0 1 :=
        (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
      have h4 : IntervalIntegrable (fun u : ℝ ↦ ((11083 / 10000 : ℝ) ^ 2 / 2 +
          (11083 / 10000) ^ 3 / 2) * u ^ 4) volume 0 1 :=
        (continuous_const.mul (continuous_pow 4)).intervalIntegrable 0 1
      have h6 : IntervalIntegrable
          (fun u : ℝ ↦ (-(11083 / 10000 : ℝ) ^ 3 / 6) * u ^ 6) volume 0 1 :=
        (continuous_const.mul (continuous_pow 6)).intervalIntegrable 0 1
      rw [intervalIntegral.integral_add ((h0.add h2).add h4) h6,
        intervalIntegral.integral_add (h0.add h2) h4,
        intervalIntegral.integral_add h0 h2,
        intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        integral_pow, integral_pow, integral_pow]
      norm_num
    rw [hζ_eq]
    rw [heval] at hpoly_int
    linarith
  · have hub_fn : ∫ u in (0 : ℝ)..1, Real.exp (f.detectorParam ^ 2 * (1 - u ^ 2)) ≤
        ∫ u in (0 : ℝ)..1, Real.exp ((11084 / 10000 : ℝ) * (1 - u ^ 2)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun u : ℝ ↦ _).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ ↦ _).intervalIntegrable _ _) fun u hu ↦ ?_
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx_ub.le h1u)
    have hanti : AntitoneOn (fun u : ℝ ↦ Real.exp ((11084 / 10000 : ℝ) * (1 - u ^ 2)))
        (Set.Icc 0 1) := by
      intro a ha b hb hab
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      nlinarith [ha.1, hb.1]
    have h4 := intervalIntegral_antitone_four hanti
      ((by fun_prop : Continuous fun u : ℝ ↦ _).intervalIntegrable _ _)
    have hb0 := exp_ub_tiny (z := (11084 / 10000 : ℝ) * (1 - 0 ^ 2)) (by norm_num) (by norm_num)
    have hb1 :=
      exp_ub_tiny (z := (11084 / 10000 : ℝ) * (1 - (1 / 4) ^ 2)) (by norm_num) (by norm_num)
    have hb2 :=
      exp_ub_tiny (z := (11084 / 10000 : ℝ) * (1 - (1 / 2) ^ 2)) (by norm_num) (by norm_num)
    have hb3 :=
      exp_ub_tiny (z := (11084 / 10000 : ℝ) * (1 - (3 / 4) ^ 2)) (by norm_num) (by norm_num)
    norm_num at hb0 hb1 hb2 hb3
    rw [hζ_eq]
    linarith

private lemma Gamma_neg_sign_3 : ∀ {s : ℝ}, -3 < s → s < -2 → Real.Gamma s < 0 := by
  intro s hs1 hs2
  have h1 := Real.Gamma_add_one (by linarith : s ≠ 0)
  have h2 := Real.Gamma_add_one (by linarith : s + 1 ≠ 0)
  have h3 := Real.Gamma_add_one (by linarith : s + 2 ≠ 0)
  have hpos : 0 < Real.Gamma (s + 3) := Real.Gamma_pos_of_pos (by linarith)
  have hmul : s * (s + 1) * (s + 2) * Real.Gamma s = Real.Gamma (s + 3) := by
    rw [show s + 3 = s + 2 + 1 by ring, h3, show s + 2 = s + 1 + 1 by ring, h2, h1]; ring
  have hneg : s * (s + 1) * (s + 2) < 0 := mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
  nlinarith

private lemma Gamma_neg_sign_4 : ∀ {s : ℝ}, -4 < s → s < -3 → 0 < Real.Gamma s := by
  intro s hs1 hs2
  have h1 := Real.Gamma_add_one (by linarith : s ≠ 0)
  have h2 := Gamma_neg_sign_3 (by linarith : -3 < s + 1) (by linarith : s + 1 < -2)
  nlinarith

private lemma Gamma_neg_sign_5 : ∀ {s : ℝ}, -5 < s → s < -4 → Real.Gamma s < 0 := by
  intro s hs1 hs2
  have h1 := Real.Gamma_add_one (by linarith : s ≠ 0)
  have h2 := Gamma_neg_sign_4 (by linarith : -4 < s + 1) (by linarith : s + 1 < -3)
  nlinarith

private lemma Gamma_neg_sign_6 : ∀ {s : ℝ}, -6 < s → s < -5 → 0 < Real.Gamma s := by
  intro s hs1 hs2
  have h1 := Real.Gamma_add_one (by linarith : s ≠ 0)
  have h2 := Gamma_neg_sign_5 (by linarith : -5 < s + 1) (by linarith : s + 1 < -4)
  nlinarith

private lemma table3FsoLink_dtsBerPaper_signs (w : WeatherRegime) (P : ℝ) (hP : 0 < P) :
    let f := table3FsoLink w P hP
    let ζ2 := f.pointingRatio ^ 2
    let c₃ := (ζ2 - 2) / 8 + ookBerP
    (-Real.Gamma (-ζ2 + 2 * c₃ + 9 / 2) / (c₃ + 2) -
      Real.Gamma (-ζ2 + 2 * c₃ + 7 / 2) / (2 * f.alpha ^ 2 * (c₃ + 2)) +
      Real.Gamma (-3 / 4 * ζ2 + 2 * ookBerP + 4) / (ookBerP + 1) -
      Real.Gamma (-3 / 4 * ζ2 + 2 * ookBerP + 3) / (2 * f.alpha ^ 2 * (ookBerP + 1)) < 0) ∧
    (0 < Real.Gamma (-ζ2 + 2 * c₃ + 5 / 2) / (c₃ + 1) +
      Real.Gamma (-ζ2 + 2 * c₃ + 3 / 2) / (2 * f.alpha ^ 2 * (c₃ + 1)) -
      Real.Gamma (-3 / 4 * ζ2 + 2 * ookBerP + 2) / ookBerP +
      Real.Gamma (-3 / 4 * ζ2 + 2 * ookBerP + 1) / (2 * f.alpha ^ 2 * ookBerP)) := by
  set f := table3FsoLink w P hP
  set ζ2 := f.pointingRatio ^ 2
  set c₃ := (ζ2 - 2) / 8 + ookBerP
  obtain ⟨hζ_lb, hζ_ub⟩ := table3FsoLink_pointingRatio_sq_bounds w P hP
  have ha1 : -ζ2 + 2 * c₃ + 9 / 2 = -3 / 4 * ζ2 + 5 := by dsimp [c₃]; rw [ookBerP_def]; ring
  have ha2 : -ζ2 + 2 * c₃ + 7 / 2 = -3 / 4 * ζ2 + 4 := by dsimp [c₃]; rw [ookBerP_def]; ring
  have ha3 : -3 / 4 * ζ2 + 2 * ookBerP + 4 = -3 / 4 * ζ2 + 5 := by rw [ookBerP_def]; ring
  have ha4 : -3 / 4 * ζ2 + 2 * ookBerP + 3 = -3 / 4 * ζ2 + 4 := by rw [ookBerP_def]; ring
  have hb1 : -ζ2 + 2 * c₃ + 5 / 2 = -3 / 4 * ζ2 + 3 := by dsimp [c₃]; rw [ookBerP_def]; ring
  have hb2 : -ζ2 + 2 * c₃ + 3 / 2 = -3 / 4 * ζ2 + 2 := by dsimp [c₃]; rw [ookBerP_def]; ring
  have hb3 : -3 / 4 * ζ2 + 2 * ookBerP + 2 = -3 / 4 * ζ2 + 3 := by rw [ookBerP_def]; ring
  have hb4 : -3 / 4 * ζ2 + 2 * ookBerP + 1 = -3 / 4 * ζ2 + 2 := by rw [ookBerP_def]; ring
  have hgA : Real.Gamma (-3 / 4 * ζ2 + 5) < 0 := Gamma_neg_sign_3 (by linarith) (by linarith)
  have hgB : 0 < Real.Gamma (-3 / 4 * ζ2 + 4) := Gamma_neg_sign_4 (by linarith) (by linarith)
  have hgC : Real.Gamma (-3 / 4 * ζ2 + 3) < 0 := Gamma_neg_sign_5 (by linarith) (by linarith)
  have hgD : 0 < Real.Gamma (-3 / 4 * ζ2 + 2) := Gamma_neg_sign_6 (by linarith) (by linarith)
  have hc3_1 : ookBerP < c₃ + 1 := by dsimp [c₃]; rw [ookBerP_def]; linarith
  have hc3_2 : ookBerP + 1 < c₃ + 2 := by dsimp [c₃]; rw [ookBerP_def]; linarith
  have hp : 0 < ookBerP := ookBerP_pos
  have hp1 : 0 < ookBerP + 1 := by linarith
  have hc1p : 0 < c₃ + 1 := by linarith
  have hc2p : 0 < c₃ + 2 := by linarith
  have hα : 0 < 2 * f.alpha ^ 2 := mul_pos two_pos (sq_pos_of_pos f.alpha_pos)
  constructor
  · rw [ha1, ha2, ha3, ha4]
    have hdiffA : (1 / (ookBerP + 1) - 1 / (c₃ + 2)) * Real.Gamma (-3 / 4 * ζ2 + 5) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr (one_div_lt_one_div_of_lt hp1 hc3_2)) hgA
    have hnegB1 : -Real.Gamma (-3 / 4 * ζ2 + 4) / (2 * f.alpha ^ 2 * (c₃ + 2)) < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos hgB) (mul_pos hα hc2p)
    have hnegB2 : -Real.Gamma (-3 / 4 * ζ2 + 4) / (2 * f.alpha ^ 2 * (ookBerP + 1)) < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos hgB) (mul_pos hα hp1)
    have hsplitA : -Real.Gamma (-3 / 4 * ζ2 + 5) / (c₃ + 2) -
        Real.Gamma (-3 / 4 * ζ2 + 4) / (2 * f.alpha ^ 2 * (c₃ + 2)) +
        Real.Gamma (-3 / 4 * ζ2 + 5) / (ookBerP + 1) -
        Real.Gamma (-3 / 4 * ζ2 + 4) / (2 * f.alpha ^ 2 * (ookBerP + 1)) =
        (1 / (ookBerP + 1) - 1 / (c₃ + 2)) * Real.Gamma (-3 / 4 * ζ2 + 5) +
          (-Real.Gamma (-3 / 4 * ζ2 + 4) / (2 * f.alpha ^ 2 * (c₃ + 2))) +
          (-Real.Gamma (-3 / 4 * ζ2 + 4) / (2 * f.alpha ^ 2 * (ookBerP + 1))) := by ring
    change _ < 0
    rw [hsplitA]
    exact add_neg (add_neg hdiffA hnegB1) hnegB2
  · rw [hb1, hb2, hb3, hb4]
    have hdiffC : 0 < (1 / ookBerP - 1 / (c₃ + 1)) * (-Real.Gamma (-3 / 4 * ζ2 + 3)) :=
      mul_pos (sub_pos.mpr (one_div_lt_one_div_of_lt hp hc3_1)) (neg_pos.mpr hgC)
    have hposD1 : 0 < Real.Gamma (-3 / 4 * ζ2 + 2) / (2 * f.alpha ^ 2 * (c₃ + 1)) :=
      div_pos hgD (mul_pos hα hc1p)
    have hposD2 : 0 < Real.Gamma (-3 / 4 * ζ2 + 2) / (2 * f.alpha ^ 2 * ookBerP) :=
      div_pos hgD (mul_pos hα hp)
    have hsplitC : Real.Gamma (-3 / 4 * ζ2 + 3) / (c₃ + 1) +
        Real.Gamma (-3 / 4 * ζ2 + 2) / (2 * f.alpha ^ 2 * (c₃ + 1)) -
        Real.Gamma (-3 / 4 * ζ2 + 3) / ookBerP +
        Real.Gamma (-3 / 4 * ζ2 + 2) / (2 * f.alpha ^ 2 * ookBerP) =
        (1 / ookBerP - 1 / (c₃ + 1)) * (-Real.Gamma (-3 / 4 * ζ2 + 3)) +
          Real.Gamma (-3 / 4 * ζ2 + 2) / (2 * f.alpha ^ 2 * (c₃ + 1)) +
          Real.Gamma (-3 / 4 * ζ2 + 2) / (2 * f.alpha ^ 2 * ookBerP) := by ring
    change 0 < _
    rw [hsplitC]
    exact add_pos (add_pos hdiffC hposD1) hposD2

/-- High-power counterexample for printed Eq. (39): on `table3FsoLink` with `ξ^2 = ζ^2` and
OOK parameters, there exists `P > 0` where `dtsBerPaper < 0`. -/
theorem exists_table3FsoLink_dtsBerPaper_lt_zero (w : WeatherRegime) (dir : LinkDirection) :
    ∃ (P : ℝ) (hP : 0 < P),
      let f := table3FsoLink w P hP
      f.dtsBerPaper dir (f.pointingRatio ^ 2) ookBerP ookBerQ < 0 := by
  set f₁ := table3FsoLink w 1 one_pos
  have hsigns := table3FsoLink_dtsBerPaper_signs w 1 one_pos
  set ζ₁ := f₁.pointingRatio ^ 2
  set c₁ := (ζ₁ - 2) / 8 + ookBerP
  set t₁ := -Real.Gamma (-ζ₁ + 2 * c₁ + 9 / 2) / (c₁ + 2) -
    Real.Gamma (-ζ₁ + 2 * c₁ + 7 / 2) / (2 * f₁.alpha ^ 2 * (c₁ + 2)) +
    Real.Gamma (-3 / 4 * ζ₁ + 2 * ookBerP + 4) / (ookBerP + 1) -
    Real.Gamma (-3 / 4 * ζ₁ + 2 * ookBerP + 3) / (2 * f₁.alpha ^ 2 * (ookBerP + 1))
  set t₂ := Real.Gamma (-ζ₁ + 2 * c₁ + 5 / 2) / (c₁ + 1) +
    Real.Gamma (-ζ₁ + 2 * c₁ + 3 / 2) / (2 * f₁.alpha ^ 2 * (c₁ + 1)) -
    Real.Gamma (-3 / 4 * ζ₁ + 2 * ookBerP + 2) / ookBerP +
    Real.Gamma (-3 / 4 * ζ₁ + 2 * ookBerP + 1) / (2 * f₁.alpha ^ 2 * ookBerP)
  have ht₁ : t₁ < 0 := hsigns.1
  have ht₂ : 0 < t₂ := hsigns.2
  set γ₀ := f₁.dtsGamma0 dir
  have hγ₀ : 0 < γ₀ := f₁.dtsGamma0_pos dir
  set M := ((t₂ + 1) / (-t₁)) ^ 4 / γ₀ ^ 2
  have hM_pos : 0 < (-t₁) := neg_pos.mpr ht₁
  have hM : 0 < M := by positivity
  refine ⟨M, hM, ?_⟩
  set f := table3FsoLink w M hM
  have hζ_eq : f.pointingRatio ^ 2 = ζ₁ := by
    simp [f, f₁, ζ₁, FsoLink.pointingRatio_def, FsoLink.eqBeamWaistSq_def,
      FsoLink.detectorParam_def, table3FsoLink_def]
  have hα_eq : f.alpha = f₁.alpha := by simp [f, f₁, table3FsoLink_def]
  have hγ₀_eq : f.dtsGamma0 dir = γ₀ := by
    simp [f, f₁, γ₀, FsoLink.dtsGamma0_def, FsoLink.pointingFraction_def, FsoLink.detectorParam_def,
      FsoLink.pathLoss_def, FsoLink.attenuation_def, table3FsoLink_def]
  have havg : f.dtsAvgSnr dir = M := by
    cases dir <;> simp [f, FsoLink.dtsAvgSnr_downlink, FsoLink.dtsAvgSnr_uplink, table3FsoLink_def]
  dsimp only
  rw [FsoLink.dtsBerPaper_def]
  dsimp only
  have hpre : 0 < (ookBerQ ^ ookBerP * Real.exp (1 / f.alpha ^ 2) / (√π * Real.Gamma ookBerP)) *
      (f.pointingRatio ^ 2 * f.dtsAvgSnr dir *
        (f.dtsGamma0 dir ^ 2 * f.dtsAvgSnr dir) ^ (-(f.pointingRatio ^ 2) / 2 + ookBerP + 1) /
        (f.pointingRatio ^ 2 + 6)) := by
    have := ookBerP_pos; have := ookBerQ_pos; have := f.alpha_pos; have := f.pointingRatio_pos
    have := f.dtsAvgSnr_pos dir; have := f.dtsGamma0_pos dir; have := Real.pi_pos
    positivity
  refine mul_neg_of_pos_of_neg hpre ?_
  have hA : f.dtsGamma0 dir ^ 2 * f.dtsAvgSnr dir = ((t₂ + 1) / (-t₁)) ^ 4 := by
    rw [hγ₀_eq, havg]; dsimp [M]; field_simp [hγ₀.ne']
  have hAq : (f.dtsGamma0 dir ^ 2 * f.dtsAvgSnr dir) ^ ookBerQ = (t₂ + 1) / (-t₁) := by
    rw [hA, ookBerQ_def, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hAq, hζ_eq, hα_eq]
  change (t₂ + 1) / (-t₁) * t₁ + t₂ < 0
  have heq : (t₂ + 1) / (-t₁) * t₁ + t₂ = -1 := by field_simp [ht₁.ne]; ring
  rw [heq]; norm_num

/-- Low-power counterexample for printed Eq. (39): on `table3FsoLink` with `ξ^2 = ζ^2` and
OOK parameters, there exists `P > 0` where `dtsBerPaper > 1`. -/
theorem exists_table3FsoLink_dtsBerPaper_gt_one (w : WeatherRegime) (dir : LinkDirection) :
    ∃ (P : ℝ) (hP : 0 < P),
      let f := table3FsoLink w P hP
      1 < f.dtsBerPaper dir (f.pointingRatio ^ 2) ookBerP ookBerQ := by
  set f₁ := table3FsoLink w 1 one_pos
  have hsigns := table3FsoLink_dtsBerPaper_signs w 1 one_pos
  obtain ⟨hζ_lb, _⟩ := table3FsoLink_pointingRatio_sq_bounds w 1 one_pos
  set ζ2 := f₁.pointingRatio ^ 2
  set γ₀ := f₁.dtsGamma0 dir
  have hγ₀ : 0 < γ₀ := f₁.dtsGamma0_pos dir
  set c₁ := (ζ2 - 2) / 8 + ookBerP
  set t₁ := -Real.Gamma (-ζ2 + 2 * c₁ + 9 / 2) / (c₁ + 2) -
    Real.Gamma (-ζ2 + 2 * c₁ + 7 / 2) / (2 * f₁.alpha ^ 2 * (c₁ + 2)) +
    Real.Gamma (-3 / 4 * ζ2 + 2 * ookBerP + 4) / (ookBerP + 1) -
    Real.Gamma (-3 / 4 * ζ2 + 2 * ookBerP + 3) / (2 * f₁.alpha ^ 2 * (ookBerP + 1))
  set t₂ := Real.Gamma (-ζ2 + 2 * c₁ + 5 / 2) / (c₁ + 1) +
    Real.Gamma (-ζ2 + 2 * c₁ + 3 / 2) / (2 * f₁.alpha ^ 2 * (c₁ + 1)) -
    Real.Gamma (-3 / 4 * ζ2 + 2 * ookBerP + 2) / ookBerP +
    Real.Gamma (-3 / 4 * ζ2 + 2 * ookBerP + 1) / (2 * f₁.alpha ^ 2 * ookBerP)
  have ht₁ : t₁ < 0 := hsigns.1
  have ht₂ : 0 < t₂ := hsigns.2
  have hnt₁ : 0 < (-t₁) := neg_pos.mpr ht₁
  set C₀ := (ookBerQ ^ ookBerP * Real.exp (1 / f₁.alpha ^ 2) / (√π * Real.Gamma ookBerP)) *
      (ζ2 * γ₀ ^ (-ζ2 + 2 * ookBerP + 2) / (ζ2 + 6)) * (t₂ / 2)
  have hC₀ : 0 < C₀ := by
    have := ookBerP_pos; have := ookBerQ_pos; have := f₁.alpha_pos; have := f₁.pointingRatio_pos
    have := Real.pi_pos; positivity
  set P_max₁ := ((t₂ / 2) / (-t₁)) ^ 4 / γ₀ ^ 2
  set P_max₂ := min 1 (C₀ / 2)
  set P₀ := min P_max₁ P_max₂
  have hP : 0 < P₀ := lt_min (by positivity) (lt_min zero_lt_one (half_pos hC₀))
  refine ⟨P₀, hP, ?_⟩
  set f := table3FsoLink w P₀ hP
  have hζ_eq : f.pointingRatio ^ 2 = ζ2 := by
    simp [f, f₁, ζ2, FsoLink.pointingRatio_def, FsoLink.eqBeamWaistSq_def,
      FsoLink.detectorParam_def, table3FsoLink_def]
  have hα_eq : f.alpha = f₁.alpha := by simp [f, f₁, table3FsoLink_def]
  have hγ₀_eq : f.dtsGamma0 dir = γ₀ := by
    simp [f, f₁, γ₀, FsoLink.dtsGamma0_def, FsoLink.pointingFraction_def, FsoLink.detectorParam_def,
      FsoLink.pathLoss_def, FsoLink.attenuation_def, table3FsoLink_def]
  have havg : f.dtsAvgSnr dir = P₀ := by
    cases dir <;> simp [f, FsoLink.dtsAvgSnr_downlink, FsoLink.dtsAvgSnr_uplink, table3FsoLink_def]
  dsimp only
  rw [FsoLink.dtsBerPaper_def]
  dsimp only
  have hA_le : f.dtsGamma0 dir ^ 2 * f.dtsAvgSnr dir ≤ ((t₂ / 2) / (-t₁)) ^ 4 := by
    rw [hγ₀_eq, havg]
    calc γ₀ ^ 2 * P₀ ≤ γ₀ ^ 2 * P_max₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg γ₀)
      _ = ((t₂ / 2) / (-t₁)) ^ 4 := by dsimp [P_max₁]; field_simp [hγ₀.ne']
  have hAq_le : (f.dtsGamma0 dir ^ 2 * f.dtsAvgSnr dir) ^ ookBerQ ≤ (t₂ / 2) / (-t₁) := by
    have hpow := Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) (f.dtsAvgSnr_pos dir).le)
      hA_le ookBerQ_pos.le
    have hnn : 0 ≤ (t₂ / 2) / (-t₁) := div_nonneg (half_pos ht₂).le hnt₁.le
    have heq4 : (((t₂ / 2) / (-t₁)) ^ 4) ^ ookBerQ = (t₂ / 2) / (-t₁) := by
      rw [ookBerQ_def, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn,
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    exact hpow.trans_eq heq4
  have hinner_ge : t₂ / 2 ≤ (f.dtsGamma0 dir ^ 2 * f.dtsAvgSnr dir) ^ ookBerQ * t₁ + t₂ := by
    have := mul_le_mul_of_nonpos_right hAq_le ht₁.le
    have h1 : (t₂ / 2) / (-t₁) * t₁ = -(t₂ / 2) := by
      have ht₁_ne : t₁ ≠ 0 := ht₁.ne
      field_simp [ht₁_ne]
    linarith
  have hP_le_1 : P₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hexp_neg : -ζ2 / 2 + ookBerP + 2 ≤ -1 := by rw [ookBerP_def]; linarith
  have hPpow_ge : P₀ ^ (-1 : ℝ) ≤ P₀ ^ (-ζ2 / 2 + ookBerP + 2) :=
    Real.rpow_le_rpow_of_exponent_ge hP hP_le_1 hexp_neg
  have hPinv : 2 / C₀ ≤ P₀ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, show (2 / C₀ : ℝ) = (C₀ / 2)⁻¹ by rw [inv_div]]
    have hP_le_C : P₀ ≤ C₀ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact (inv_anti₀ hP hP_le_C : (C₀ / 2)⁻¹ ≤ P₀⁻¹)
  have hpref_rew : (ookBerQ ^ ookBerP * Real.exp (1 / f.alpha ^ 2) / (√π * Real.Gamma ookBerP)) *
      (f.pointingRatio ^ 2 * f.dtsAvgSnr dir *
        (f.dtsGamma0 dir ^ 2 * f.dtsAvgSnr dir) ^ (-(f.pointingRatio ^ 2) / 2 + ookBerP + 1) /
        (f.pointingRatio ^ 2 + 6)) * (t₂ / 2) =
      C₀ * P₀ ^ (-ζ2 / 2 + ookBerP + 2) := by
    rw [hζ_eq, hα_eq, hγ₀_eq, havg]
    set e := -ζ2 / 2 + ookBerP + 1
    have hmul_pow : (γ₀ ^ 2 * P₀) ^ e = (γ₀ ^ 2) ^ e * P₀ ^ e :=
      Real.mul_rpow (sq_nonneg γ₀) hP.le
    have hγpow : (γ₀ ^ 2) ^ e = γ₀ ^ (-ζ2 + 2 * ookBerP + 2) := by
      rw [← Real.rpow_natCast γ₀ 2, ← Real.rpow_mul hγ₀.le]; congr 1; dsimp [e]; ring
    have hPpow : P₀ * P₀ ^ e = P₀ ^ (-ζ2 / 2 + ookBerP + 2) := by
      calc P₀ * P₀ ^ e = P₀ ^ (1 : ℝ) * P₀ ^ e := by rw [Real.rpow_one]
        _ = P₀ ^ (1 + e) := (Real.rpow_add hP _ _).symm
        _ = P₀ ^ (-ζ2 / 2 + ookBerP + 2) := by congr 1; dsimp [e]; ring
    rw [hmul_pow, hγpow]
    dsimp [C₀]
    calc _ = (ookBerQ ^ ookBerP * Real.exp (1 / f₁.alpha ^ 2) / (√π * Real.Gamma ookBerP)) *
          (ζ2 * γ₀ ^ (-ζ2 + 2 * ookBerP + 2) / (ζ2 + 6)) * (t₂ / 2) * (P₀ * P₀ ^ e) := by ring
      _ = C₀ * P₀ ^ (-ζ2 / 2 + ookBerP + 2) := by rw [hPpow]
  have hpre_nn : 0 ≤ (ookBerQ ^ ookBerP * Real.exp (1 / f.alpha ^ 2) /
      (√π * Real.Gamma ookBerP)) *
      (f.pointingRatio ^ 2 * f.dtsAvgSnr dir *
        (f.dtsGamma0 dir ^ 2 * f.dtsAvgSnr dir) ^ (-(f.pointingRatio ^ 2) / 2 + ookBerP + 1) /
        (f.pointingRatio ^ 2 + 6)) := by
    have h1 := ookBerP_pos; have h2 := ookBerQ_pos; have h3 := f.alpha_pos
    have h4 := f.pointingRatio_pos; have h5 := f.dtsAvgSnr_pos dir
    have h6 := f.dtsGamma0_pos dir; have h7 := Real.pi_pos
    positivity
  have hmul := mul_le_mul_of_nonneg_left hinner_ge hpre_nn
  rw [hpref_rew] at hmul
  have h2 : 2 ≤ C₀ * P₀ ^ (-ζ2 / 2 + ookBerP + 2) := by
    calc (2 : ℝ) = C₀ * (2 / C₀) := by field_simp [hC₀.ne']
      _ ≤ C₀ * P₀ ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hPinv hC₀.le
      _ ≤ C₀ * P₀ ^ (-ζ2 / 2 + ookBerP + 2) := mul_le_mul_of_nonneg_left hPpow_ge hC₀.le
  rw [hζ_eq, hα_eq] at hmul ⊢
  rw [show -ζ2 / 2 = -(ζ2 / 2) by ring] at h2 hmul
  refine lt_of_lt_of_le (by norm_num) ((h2.trans hmul).trans_eq ?_)
  have hc1 : (ζ2 - 2) / 8 + ookBerP = c₁ := rfl
  have ht1 : t₁ = -Real.Gamma (-ζ2 + 2 * c₁ + 9 / 2) / (c₁ + 2) -
      Real.Gamma (-ζ2 + 2 * c₁ + 7 / 2) / (2 * f₁.alpha ^ 2 * (c₁ + 2)) +
      Real.Gamma (-3 / 4 * ζ2 + 2 * ookBerP + 4) / (ookBerP + 1) -
      Real.Gamma (-3 / 4 * ζ2 + 2 * ookBerP + 3) / (2 * f₁.alpha ^ 2 * (ookBerP + 1)) := rfl
  have ht2 : t₂ = Real.Gamma (-ζ2 + 2 * c₁ + 5 / 2) / (c₁ + 1) +
      Real.Gamma (-ζ2 + 2 * c₁ + 3 / 2) / (2 * f₁.alpha ^ 2 * (c₁ + 1)) -
      Real.Gamma (-3 / 4 * ζ2 + 2 * ookBerP + 2) / ookBerP +
      Real.Gamma (-3 / 4 * ζ2 + 2 * ookBerP + 1) / (2 * f₁.alpha ^ 2 * ookBerP) := rfl
  rw [hc1, ht1, ht2]
  ring_nf

/-- The standard normal CDF `Φ(z)` disagrees with `(1 / 2) * erfc(z / √2)` at every `z ≠ 0`
(printed Eq. (40) writes `+z` instead of `-z`). -/
theorem gaussianCdf_ne_half_erfc_pos {z : ℝ} (hz : z ≠ 0) :
    cdf (gaussianReal 0 1) z ≠ (1 / 2 : ℝ) * TauCeti.Real.erfc (z / √2) := by
  rw [cdf_gaussianReal_zero_one, TauCeti.Real.erfc_def]
  intro heq
  have herf0 : TauCeti.Real.erf (z / √2) = 0 := by linarith
  have hzero : z / √2 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := TauCeti.Real.strictMono_erf hlt
      rw [TauCeti.Real.erf_zero, herf0] at h
      exact lt_irrefl 0 h
    · have h := TauCeti.Real.strictMono_erf hgt
      rw [TauCeti.Real.erf_zero, herf0] at h
      exact lt_irrefl 0 h
  exact hz (div_eq_zero_iff.mp hzero |>.resolve_right (Real.sqrt_pos.mpr zero_lt_two).ne')

/-- Printed integral RRS average BER from Eq. (40) (line 2), using `erfc(+z / √2) / 2` in place
of `Φ(z)`. -/
def rrsBerPaperIntegral (f : FsoLink) (dir : LinkDirection) (p q : ℝ) : ℝ :=
  let n : ℝ := dir.rrsSnrPower
  let c := f.rrsAvgSnr dir
  (q ^ p / (4 * Real.Gamma p)) *
    ∫ γ in Set.Ioi (0 : ℝ),
      Real.exp (-q * γ) * γ ^ (p - 1) *
        TauCeti.Real.erfc ((1 / (f.alpha * √2)) *
          ((γ ^ (1 / n) / (f.beta * f.pathLoss dir * c ^ (1 / n))) ^ ((1 : ℝ) / 2) -
            (f.beta * f.pathLoss dir * c ^ (1 / n) / γ ^ (1 / n)) ^ ((1 : ℝ) / 2)))

/-- Exact evaluation of `rrsBerPaperIntegral`: because `erfc(z / √2) / 2 = 1 - Φ(z)`, the
printed integral equals `1 / 2 - P_{e_2,j,k}` rather than `P_{e_2,j,k}`. -/
theorem rrsBerPaperIntegral_eq_half_sub (f : FsoLink) (dir : LinkDirection) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    f.rrsBerPaperIntegral dir p q =
      1 / 2 - (1 / 2 : ℝ) * ProbabilityTheory.gammaLaplaceCdfTransform p q
        (cdf (f.rrsSnrMeasure dir)) := by
  set n : ℝ := (dir.rrsSnrPower : ℝ)
  set c := f.rrsAvgSnr dir
  have hn : 0 < n := by dsimp [n]; exact_mod_cast dir.rrsSnrPower_pos
  have hc : 0 < c := f.rrsAvgSnr_pos dir
  have hfl : 0 < f.beta * f.pathLoss dir := mul_pos f.beta_pos (f.pathLoss_pos dir)
  have hsub : ∀ γ > 0, (1 / 2 : ℝ) * TauCeti.Real.erfc ((1 / (f.alpha * √2)) *
      ((γ ^ (1 / n) / (f.beta * f.pathLoss dir * c ^ (1 / n))) ^ ((1 : ℝ) / 2) -
        (f.beta * f.pathLoss dir * c ^ (1 / n) / γ ^ (1 / n)) ^ ((1 : ℝ) / 2))) =
      1 - cdf (f.rrsSnrMeasure dir) γ := by
    intro γ hγ
    rw [f.cdf_rrsSnrMeasure_of_pos dir hγ, cdf_gaussianReal_zero_one, TauCeti.Real.erfc_def]
    have hpow : (γ / c) ^ ((1 : ℝ) / dir.rrsSnrPower) = γ ^ (1 / n) / c ^ (1 / n) := by
      simpa [n] using Real.div_rpow hγ.le hc.le ((1 : ℝ) / n)
    have hr1 : (γ / c) ^ ((1 : ℝ) / dir.rrsSnrPower) / (f.beta * f.pathLoss dir) =
        γ ^ (1 / n) / (f.beta * f.pathLoss dir * c ^ (1 / n)) := by
      rw [hpow]; field_simp [(Real.rpow_pos_of_pos hc _).ne', hfl.ne']
    have hr2 : f.beta * f.pathLoss dir / (γ / c) ^ ((1 : ℝ) / dir.rrsSnrPower) =
        f.beta * f.pathLoss dir * c ^ (1 / n) / γ ^ (1 / n) := by
      rw [hpow]; field_simp [(Real.rpow_pos_of_pos hc _).ne', (Real.rpow_pos_of_pos hγ _).ne']
    rw [hr1, hr2, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have harg : (1 / (f.alpha * (2 : ℝ) ^ ((1 : ℝ) / 2))) *
        ((γ ^ (1 / n) / (f.beta * f.pathLoss dir * c ^ (1 / n))) ^ ((1 : ℝ) / 2) -
          (f.beta * f.pathLoss dir * c ^ (1 / n) / γ ^ (1 / n)) ^ ((1 : ℝ) / 2)) =
        (((γ ^ (1 / n) / (f.beta * f.pathLoss dir * c ^ (1 / n))) ^ ((1 : ℝ) / 2) -
          (f.beta * f.pathLoss dir * c ^ (1 / n) / γ ^ (1 / n)) ^ ((1 : ℝ) / 2)) / f.alpha) /
          (2 : ℝ) ^ ((1 : ℝ) / 2) := by ring
    rw [harg]
    ring
  have h1 : IntegrableOn (fun γ : ℝ ↦ Real.exp (-q * γ) * γ ^ (p - 1)) (Set.Ioi 0) := by
    simpa [mul_comm, neg_mul] using Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hp hq le_rfl
  have h2 : IntegrableOn (fun γ : ℝ ↦ Real.exp (-q * γ) * γ ^ (p - 1) *
      cdf (f.rrsSnrMeasure dir) γ) (Set.Ioi 0) :=
    ProbabilityTheory.integrableOn_exp_neg_mul_rpow_mul_cdf (f.rrsSnrMeasure dir) hp hq
  have hint_eq : ∫ γ in Set.Ioi (0 : ℝ), Real.exp (-q * γ) * γ ^ (p - 1) *
      TauCeti.Real.erfc ((1 / (f.alpha * √2)) *
        ((γ ^ (1 / n) / (f.beta * f.pathLoss dir * c ^ (1 / n))) ^ ((1 : ℝ) / 2) -
          (f.beta * f.pathLoss dir * c ^ (1 / n) / γ ^ (1 / n)) ^ ((1 : ℝ) / 2))) =
      2 * ∫ γ in Set.Ioi (0 : ℝ), (Real.exp (-q * γ) * γ ^ (p - 1) -
        Real.exp (-q * γ) * γ ^ (p - 1) * cdf (f.rrsSnrMeasure dir) γ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ : 0 < γ) ↦ ?_
    have hs := hsub γ hγ
    let x := TauCeti.Real.erfc ((1 / (f.alpha * √2)) *
        ((γ ^ (1 / n) / (f.beta * f.pathLoss dir * c ^ (1 / n))) ^ ((1 : ℝ) / 2) -
          (f.beta * f.pathLoss dir * c ^ (1 / n) / γ ^ (1 / n)) ^ ((1 : ℝ) / 2)))
    change Real.exp (-q * γ) * γ ^ (p - 1) * x = _
    change (1 / 2 : ℝ) * x = 1 - cdf (f.rrsSnrMeasure dir) γ at hs
    calc Real.exp (-q * γ) * γ ^ (p - 1) * x
        = 2 * (Real.exp (-q * γ) * γ ^ (p - 1) * ((1 / 2 : ℝ) * x)) := by ring
      _ = 2 * (Real.exp (-q * γ) * γ ^ (p - 1) * (1 - cdf (f.rrsSnrMeasure dir) γ)) := by rw [hs]
      _ = 2 * (Real.exp (-q * γ) * γ ^ (p - 1) -
            Real.exp (-q * γ) * γ ^ (p - 1) * cdf (f.rrsSnrMeasure dir) γ) := by ring
  have hconst_int : (q ^ p / Real.Gamma p) *
      ∫ γ in Set.Ioi (0 : ℝ), Real.exp (-q * γ) * γ ^ (p - 1) = 1 := by
    simpa [ProbabilityTheory.gammaLaplaceCdfTransform_def] using
      ProbabilityTheory.gammaLaplaceCdfTransform_const_one hp hq
  rw [rrsBerPaperIntegral, hint_eq, integral_sub h1 h2,
    ProbabilityTheory.gammaLaplaceCdfTransform_def]
  linear_combination (1 / 2) * hconst_int

/-- High-power discrepancy for `rrsBerPaperIntegral`: for `table3FsoLink` there exists `P > 0`
where the exact RRS BER is `< 1 / 4` while `rrsBerPaperIntegral > 1 / 4`. -/
theorem exists_table3FsoLink_rrsBerPaperIntegral_gt_exact (w : WeatherRegime)
    (dir : LinkDirection) :
    ∃ (P : ℝ) (hP : 0 < P),
      (1 / 2 : ℝ) * ProbabilityTheory.gammaLaplaceCdfTransform ookBerP ookBerQ
        (cdf ((table3FsoLink w P hP).snrMeasure .rrs dir)) < 1 / 4 ∧
      (1 / 4 : ℝ) < (table3FsoLink w P hP).rrsBerPaperIntegral dir ookBerP ookBerQ := by
  set f₁ := table3FsoLink w 1 one_pos
  have htail_tend : Tendsto (cdf (gaussianReal 0 1)) atBot (𝓝 0) := by
    have hdiv : Tendsto (fun z : ℝ ↦ z / √2) atBot atBot :=
      tendsto_id.atBot_div_const (Real.sqrt_pos.mpr zero_lt_two)
    have hlim : Tendsto (fun z : ℝ ↦ (1 + TauCeti.Real.erf (z / √2)) / 2) atBot
        (𝓝 ((1 + (-1 : ℝ)) / 2)) :=
      (tendsto_const_nhds.add (TauCeti.Real.tendsto_erf_atBot.comp hdiv)).div_const 2
    rw [show (1 + (-1 : ℝ)) / 2 = 0 by norm_num] at hlim
    exact hlim.congr (fun z ↦ (cdf_gaussianReal_zero_one z).symm)
  obtain ⟨Z, hZ_bound⟩ := eventually_atBot.mp
    (htail_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))
  have hZ : (cdf (gaussianReal 0 1) Z : ℝ) < 1 / 10 := hZ_bound Z le_rfl
  set n : ℝ := (dir.rrsSnrPower : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast dir.rrsSnrPower_pos
  have hβl : 0 < f₁.beta * f₁.pathLoss dir := mul_pos f₁.beta_pos (f₁.pathLoss_pos dir)
  set c_scale : ℝ := if dir = .downlink then 1 else f₁.ccrReflection ^ 2
  have hc_scale : 0 < c_scale := by
    dsimp [c_scale]; split_ifs with hd
    · exact one_pos
    · exact sq_pos_of_pos f₁.ccrReflection_pos
  set X₀ := min (f₁.beta * f₁.pathLoss dir / 4)
      ((1 / (2 * (1 + |Z| * f₁.alpha))) ^ 2 * (f₁.beta * f₁.pathLoss dir))
  have hX₀ : 0 < X₀ := by
    have hα₁ : 0 < f₁.alpha := f₁.alpha_pos
    have hden : 0 < 2 * (1 + |Z| * f₁.alpha) := by
      have : 0 ≤ |Z| * f₁.alpha := mul_nonneg (abs_nonneg Z) hα₁.le
      linarith
    exact lt_min (div_pos hβl (by norm_num))
      (mul_pos (sq_pos_of_pos (one_div_pos.mpr hden)) hβl)
  set P₀ := max 1 (4 / (c_scale * X₀ ^ dir.rrsSnrPower))
  have hP : 0 < P₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨P₀, hP, ?_⟩
  set f := table3FsoLink w P₀ hP
  have hc_eq : f.rrsAvgSnr dir = c_scale * P₀ := by
    cases dir
    · simp [f, c_scale, FsoLink.rrsAvgSnr_downlink, table3FsoLink_def]
    · simp [f, f₁, c_scale, FsoLink.rrsAvgSnr_uplink, table3FsoLink_def]
  have hβl_eq : f.beta * f.pathLoss dir = f₁.beta * f.pathLoss dir := by
    cases dir <;> simp [f, f₁, FsoLink.pathLoss_def, FsoLink.attenuation_def, table3FsoLink_def]
  have hα_eq : f.alpha = f₁.alpha := by simp [f, f₁, table3FsoLink_def]
  have h4_le : 4 / (c_scale * P₀) ≤ X₀ ^ dir.rrsSnrPower := by
    have h1 := le_max_right (1 : ℝ) (4 / (c_scale * X₀ ^ dir.rrsSnrPower))
    change 4 / (c_scale * X₀ ^ dir.rrsSnrPower) ≤ P₀ at h1
    rw [div_le_iff₀ (mul_pos hc_scale (pow_pos hX₀ _))] at h1
    rw [div_le_iff₀ (mul_pos hc_scale hP)]
    linarith
  set x₄ := (4 / f.rrsAvgSnr dir) ^ ((1 : ℝ) / dir.rrsSnrPower)
  have hx₄_pos : 0 < x₄ := Real.rpow_pos_of_pos (div_pos (by norm_num) (f.rrsAvgSnr_pos dir)) _
  have hx₄_le : x₄ ≤ X₀ := by
    have hpow : x₄ ^ dir.rrsSnrPower = 4 / f.rrsAvgSnr dir := by
      have hdiv_nn : 0 ≤ 4 / f.rrsAvgSnr dir := div_nonneg (by norm_num) (f.rrsAvgSnr_pos dir).le
      dsimp [x₄]; rw [← Real.rpow_natCast, ← Real.rpow_mul hdiv_nn,
        one_div_mul_cancel (by exact_mod_cast dir.rrsSnrPower_pos.ne'), Real.rpow_one]
    rw [hc_eq] at hpow
    exact (pow_le_pow_iff_left₀ hx₄_pos.le hX₀.le dir.rrsSnrPower_pos.ne').mp (hpow ▸ h4_le)
  have hx₄_bound1 : x₄ ≤ (f₁.beta * f₁.pathLoss dir) / 4 := hx₄_le.trans (min_le_left _ _)
  have hx₄_bound2 : x₄ ≤ (1 / (2 * (1 + |Z| * f₁.alpha))) ^ 2 * (f₁.beta * f₁.pathLoss dir) :=
    hx₄_le.trans (min_le_right _ _)
  have hz_arg_le : (√(x₄ / (f₁.beta * f₁.pathLoss dir)) -
      √(f₁.beta * f₁.pathLoss dir / x₄)) / f₁.alpha ≤ Z := by
    have hsq1 : √(x₄ / (f₁.beta * f₁.pathLoss dir)) ≤ 1 / 2 := by
      calc √(x₄ / (f₁.beta * f₁.pathLoss dir))
          ≤ √(1 / 4) := Real.sqrt_le_sqrt (by rw [div_le_iff₀ hβl]; linarith)
        _ = 1 / 2 := by rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hα₁ : 0 < f₁.alpha := f₁.alpha_pos
    have h2pos : 0 < 2 * (1 + |Z| * f₁.alpha) := by
      have : 0 ≤ |Z| * f₁.alpha := mul_nonneg (abs_nonneg Z) hα₁.le
      linarith
    have hsq2 : 2 * (1 + |Z| * f₁.alpha) ≤ √(f₁.beta * f₁.pathLoss dir / x₄) := by
      have hinv : (2 * (1 + |Z| * f₁.alpha)) ^ 2 ≤ f₁.beta * f₁.pathLoss dir / x₄ := by
        rw [le_div_iff₀ hx₄_pos]
        have hmul := mul_le_mul_of_nonneg_left hx₄_bound2 (sq_nonneg (2 * (1 + |Z| * f₁.alpha)))
        have hc : (2 * (1 + |Z| * f₁.alpha)) ^ 2 *
            ((1 / (2 * (1 + |Z| * f₁.alpha))) ^ 2 * (f₁.beta * f₁.pathLoss dir)) =
            f₁.beta * f₁.pathLoss dir := by
          have hne : 2 * (1 + |Z| * f₁.alpha) ≠ 0 := h2pos.ne'
          field_simp [hne]
        linarith
      calc 2 * (1 + |Z| * f₁.alpha) = √((2 * (1 + |Z| * f₁.alpha)) ^ 2) :=
            (Real.sqrt_sq h2pos.le).symm
        _ ≤ √(f₁.beta * f₁.pathLoss dir / x₄) := Real.sqrt_le_sqrt hinv
    have hdiff : √(x₄ / (f₁.beta * f₁.pathLoss dir)) - √(f₁.beta * f₁.pathLoss dir / x₄) ≤
        -|Z| * f₁.alpha := by
      have hnn_za : 0 ≤ |Z| * f₁.alpha := mul_nonneg (abs_nonneg Z) hα₁.le
      linarith
    exact ((div_le_div_of_nonneg_right hdiff hα₁.le).trans_eq (by field_simp [hα₁.ne'])).trans
      (neg_abs_le Z)
  have hcdf4 : cdf (f.snrMeasure .rrs dir) 4 ≤ 1 / 10 := by
    rw [FsoLink.snrMeasure_rrs, f.cdf_rrsSnrMeasure_of_pos dir (by norm_num)]
    have hx4 : (4 / f.rrsAvgSnr dir) ^ ((1 : ℝ) / dir.rrsSnrPower) = x₄ := rfl
    have harg : (√(x₄ / (f.beta * f.pathLoss dir)) - √(f.beta * f.pathLoss dir / x₄)) /
        f.alpha = (√(x₄ / (f₁.beta * f₁.pathLoss dir)) -
          √(f₁.beta * f₁.pathLoss dir / x₄)) / f₁.alpha := by
      have hb : f.beta = f₁.beta := by simp [f, f₁, table3FsoLink_def]
      have hp : f.pathLoss dir = f₁.pathLoss dir := by
        cases dir <;> simp [f, f₁, FsoLink.pathLoss_def, FsoLink.attenuation_def, table3FsoLink_def]
      rw [hb, hp, hα_eq]
    rw [hx4, harg]
    exact ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      hz_arg_le).trans hZ.le
  have hQ_bound : ∀ y ≥ 4, Real.regularizedUpperGamma ookBerP (ookBerQ * max y 0) ≤
      Real.exp (-1) := by
    intro y hy
    have hq_ge : 1 ≤ ookBerQ * max y 0 := by
      rw [ookBerQ_def, max_eq_left (by linarith : 0 ≤ y)]; linarith
    have hmono := Real.antitone_regularizedUpperGamma ookBerP hq_ge
    refine hmono.trans ?_
    rw [Real.regularizedUpperGamma_of_pos_left ookBerP_pos, ookBerP_def,
      Real.upperIncompleteGamma_eq_integral zero_le_one]
    have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) (Set.Ioi 1) :=
      Real.integrableOn_rpow_mul_exp_neg_Ioi zero_lt_one
    have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 1) := by
      simpa using Real.integrableOn_rpow_mul_exp_neg_Ioi (s := 1) zero_lt_one
    have hub : ∫ t in Set.Ioi (1 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t) ≤
        ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) := by
      refine setIntegral_mono_on hint_t hint_exp measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
      have hpow1 : t ^ ((1 / 2 : ℝ) - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num)
      exact mul_le_of_le_one_left (Real.exp_nonneg _) hpow1
    have hexp_val : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) = Real.exp (-1) := by
      have h1 := Real.upperIncompleteGamma_eq_integral (s := (1 : ℝ)) zero_le_one
      have h2 := Real.upperIncompleteGamma_one_left (x := (1 : ℝ)) zero_le_one
      have hfun : (fun t : ℝ ↦ Real.exp (-t)) =
          (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.exp (-t)) := by
        ext t; simp
      rw [hfun, ← h1, h2]
    have hgamma_ge : 1 ≤ Real.Gamma (1 / 2 : ℝ) := by
      rw [Real.Gamma_one_half_eq]
      exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    calc (∫ t in Set.Ioi (1 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) / Real.Gamma (1 / 2)
        ≤ Real.exp (-1) / Real.Gamma (1 / 2) :=
          div_le_div_of_nonneg_right (hub.trans_eq hexp_val)
            (Real.Gamma_pos_of_pos (by norm_num)).le
      _ ≤ Real.exp (-1) := div_le_self (Real.exp_nonneg _) hgamma_ge
  have hgl_lt : ProbabilityTheory.gammaLaplaceCdfTransform ookBerP ookBerQ
      (cdf (f.snrMeasure .rrs dir)) < 1 / 2 := by
    have _ : IsProbabilityMeasure (f.snrMeasure .rrs dir) := inferInstance
    rw [ProbabilityTheory.gammaLaplaceCdfTransform_cdf_eq ookBerP_pos ookBerQ_pos]
    let μ := f.snrMeasure .rrs dir
    let g : ℝ → ℝ := fun y ↦ Real.regularizedUpperGamma ookBerP (ookBerQ * max y 0)
    have hg_int : Integrable g μ := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun y ↦ ?_)
      · exact ((Real.continuous_regularizedUpperGamma ookBerP).comp
          (continuous_const.mul (continuous_id.max continuous_const))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.regularizedUpperGamma_nonneg _ _)]
        exact Real.regularizedUpperGamma_le_one _ _
    have hsplit := integral_add_compl measurableSet_Iic hg_int (s := Set.Iic (4 : ℝ))
    have hpart1 : ∫ y in Set.Iic (4 : ℝ), g y ∂μ ≤ cdf μ 4 := by
      calc ∫ y in Set.Iic (4 : ℝ), g y ∂μ ≤ ∫ _ in Set.Iic (4 : ℝ), (1 : ℝ) ∂μ :=
            setIntegral_mono_on hg_int.integrableOn (integrable_const 1).integrableOn
              measurableSet_Iic fun y _ ↦ Real.regularizedUpperGamma_le_one _ _
        _ = μ.real (Set.Iic 4) := by simp
        _ = cdf μ 4 := by rw [cdf_eq_real]
    have hpart2 : ∫ y in (Set.Iic (4 : ℝ))ᶜ, g y ∂μ ≤ Real.exp (-1) := by
      have h_le : ∫ y in (Set.Iic (4 : ℝ))ᶜ, g y ∂μ ≤
          ∫ _ in (Set.Iic (4 : ℝ))ᶜ, Real.exp (-1) ∂μ := by
        apply setIntegral_mono_on hg_int.integrableOn (integrable_const _).integrableOn
          measurableSet_Iic.compl
        intro y hy
        rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hy
        exact hQ_bound y hy.le
      calc ∫ y in (Set.Iic (4 : ℝ))ᶜ, g y ∂μ
          ≤ ∫ _ in (Set.Iic (4 : ℝ))ᶜ, Real.exp (-1) ∂μ := h_le
        _ ≤ ∫ _ : ℝ, Real.exp (-1) ∂μ := by
          refine setIntegral_le_integral (integrable_const _)
            (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        _ = Real.exp (-1) := by simp
    have hsum : ∫ y, g y ∂μ ≤ cdf μ 4 + Real.exp (-1) := by linarith
    have he1 : Real.exp (-1) < 368 / 1000 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
    linarith
  have h1 : (1 / 2 : ℝ) * ProbabilityTheory.gammaLaplaceCdfTransform ookBerP ookBerQ
      (cdf (f.snrMeasure .rrs dir)) < 1 / 4 := by linarith
  have h2 := f.rrsBerPaperIntegral_eq_half_sub dir ookBerP_pos ookBerQ_pos
  exact ⟨h1, by rw [h2, FsoLink.snrMeasure_rrs] at *; linarith⟩

/-- Printed closed-form RRS average BER from Eq. (40) (lines 4–7), omitting `exp(-q * γ)` in
the integral evaluation. -/
def rrsBerPaperClosed (f : FsoLink) (dir : LinkDirection) (p q : ℝ) : ℝ :=
  let j := dir.index
  let gtilde := f.rrsAvgSnr dir
  let c1 := f.alpha * √(2 * f.beta * f.pathLoss dir * gtilde ^ ((1 : ℝ) / (2 * j)))
  let c2 := (1 / f.alpha) * √(gtilde ^ ((1 : ℝ) / (2 * j)) / (2 * f.beta * f.pathLoss dir))
  (q ^ p / (4 * Real.Gamma p)) *
    (-(c1 ^ (4 * j * (p + 1))) * Real.Gamma (2 * j * (p + 1) + 1 / 2) / (√π * (p + 1)) +
      (c1 ^ (4 * j * p)) * Real.Gamma (2 * j * p + 1 / 2) / (√π * p) +
      (c2 ^ (4 * j * (p + 1))) * Real.Gamma (-2 * j * (p + 1) + 1 / 2) / (√π * (p + 1)) -
      (c2 ^ (4 * j * p)) * Real.Gamma (-2 * j * p + 1 / 2) / (√π * p))

theorem rrsBerPaperClosed_def (f : FsoLink) (dir : LinkDirection) (p q : ℝ) :
    f.rrsBerPaperClosed dir p q =
      let j := dir.index
      let gtilde := f.rrsAvgSnr dir
      let c1 := f.alpha * √(2 * f.beta * f.pathLoss dir * gtilde ^ ((1 : ℝ) / (2 * j)))
      let c2 := (1 / f.alpha) * √(gtilde ^ ((1 : ℝ) / (2 * j)) / (2 * f.beta * f.pathLoss dir))
      (q ^ p / (4 * Real.Gamma p)) *
        (-(c1 ^ (4 * j * (p + 1))) * Real.Gamma (2 * j * (p + 1) + 1 / 2) / (√π * (p + 1)) +
          (c1 ^ (4 * j * p)) * Real.Gamma (2 * j * p + 1 / 2) / (√π * p) +
          (c2 ^ (4 * j * (p + 1))) * Real.Gamma (-2 * j * (p + 1) + 1 / 2) / (√π * (p + 1)) -
          (c2 ^ (4 * j * p)) * Real.Gamma (-2 * j * p + 1 / 2) / (√π * p)) := by rfl

private lemma rrsBerPaperClosed_factor (f : FsoLink) (dir : LinkDirection) :
    let j : ℕ := dir.index
    let A := 2 * f.alpha ^ 2 * f.beta * f.pathLoss dir
    let B1 := (-(A ^ (3 * j : ℕ)) * Real.Gamma (3 * (j : ℝ) + 1 / 2) +
        (A ^ (-(3 * (j : ℤ)))) * Real.Gamma (-3 * (j : ℝ) + 1 / 2)) / (√π * (3 / 2 : ℝ))
    let B2 := ((A ^ j) * Real.Gamma ((j : ℝ) + 1 / 2) -
        (A ^ (-(j : ℤ))) * Real.Gamma (-(j : ℝ) + 1 / 2)) / (√π * (1 / 2 : ℝ))
    f.rrsBerPaperClosed dir ookBerP ookBerQ =
      (ookBerQ ^ ookBerP / (4 * Real.Gamma ookBerP)) *
        (f.rrsAvgSnr dir ^ ((3 : ℝ) / 2) * B1 + f.rrsAvgSnr dir ^ ((1 : ℝ) / 2) * B2) := by
  set j : ℕ := dir.index
  set g := f.rrsAvgSnr dir
  set A := 2 * f.alpha ^ 2 * f.beta * f.pathLoss dir
  have hg : 0 < g := f.rrsAvgSnr_pos dir
  have hα := f.alpha_pos
  have hβ := f.beta_pos
  have hpl := f.pathLoss_pos dir
  have hA : 0 < A := by dsimp [A]; positivity
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast dir.index_pos
  have hgr_pos : 0 < g ^ ((1 : ℝ) / (2 * j)) := Real.rpow_pos_of_pos hg _
  have hc1_sq : (f.alpha * √(2 * f.beta * f.pathLoss dir * g ^ ((1 : ℝ) / (2 * j)))) ^ 2 =
      A * g ^ ((1 : ℝ) / (2 * j)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; dsimp [A]; ring
  have hc2_sq : ((1 / f.alpha) * √(g ^ ((1 : ℝ) / (2 * j)) / (2 * f.beta * f.pathLoss dir))) ^ 2 =
      A⁻¹ * g ^ ((1 : ℝ) / (2 * j)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; dsimp [A]
    field_simp [hα.ne', hβ.ne', hpl.ne']
  have hpow1 : ∀ (k : ℕ), (f.alpha * √(2 * f.beta * f.pathLoss dir * g ^ ((1 : ℝ) / (2 * j)))) ^
      (2 * (j : ℝ) * (k : ℝ)) = (A ^ (j * k)) * g ^ ((k : ℝ) / 2) := fun k ↦ by
    have hb : 0 ≤ f.alpha * √(2 * f.beta * f.pathLoss dir * g ^ ((1 : ℝ) / (2 * j))) := by
      positivity
    have hmul_pow : (A * g ^ ((1 : ℝ) / (2 * j))) ^ ((j : ℝ) * (k : ℝ)) =
        A ^ ((j : ℝ) * (k : ℝ)) * (g ^ ((1 : ℝ) / (2 * j))) ^ ((j : ℝ) * (k : ℝ)) :=
      Real.mul_rpow hA.le hgr_pos.le
    have hjk : A ^ ((j : ℝ) * (k : ℝ)) = A ^ (j * k) := by
      rw [← Nat.cast_mul, Real.rpow_natCast]
    have hgk : (g ^ ((1 : ℝ) / (2 * j))) ^ ((j : ℝ) * (k : ℝ)) = g ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_mul hg.le]
      congr 1; field_simp [hj_pos.ne']
    rw [show (2 : ℝ) * (j : ℝ) * (k : ℝ) = 2 * ((j : ℝ) * (k : ℝ)) by ring,
      Real.rpow_mul hb, Real.rpow_two, hc1_sq, hmul_pow, hjk, hgk]
  have hpow2 : ∀ (k : ℕ), ((1 / f.alpha) * √(g ^ ((1 : ℝ) / (2 * j)) /
      (2 * f.beta * f.pathLoss dir))) ^ (2 * (j : ℝ) * (k : ℝ)) =
      (A ^ (-((j * k : ℕ) : ℤ))) * g ^ ((k : ℝ) / 2) := fun k ↦ by
    have hb : 0 ≤ (1 / f.alpha) * √(g ^ ((1 : ℝ) / (2 * j)) /
        (2 * f.beta * f.pathLoss dir)) := by positivity
    have hmul_pow : (A⁻¹ * g ^ ((1 : ℝ) / (2 * j))) ^ ((j : ℝ) * (k : ℝ)) =
        (A⁻¹) ^ ((j : ℝ) * (k : ℝ)) * (g ^ ((1 : ℝ) / (2 * j))) ^ ((j : ℝ) * (k : ℝ)) :=
      Real.mul_rpow (inv_pos.mpr hA).le hgr_pos.le
    have hjk : (A⁻¹) ^ ((j : ℝ) * (k : ℝ)) = A ^ (-((j * k : ℕ) : ℤ)) := by
      rw [Real.inv_rpow hA.le, ← Nat.cast_mul, Real.rpow_natCast, zpow_neg, zpow_natCast]
    have hgk : (g ^ ((1 : ℝ) / (2 * j))) ^ ((j : ℝ) * (k : ℝ)) = g ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_mul hg.le]
      congr 1; field_simp [hj_pos.ne']
    rw [show (2 : ℝ) * (j : ℝ) * (k : ℝ) = 2 * ((j : ℝ) * (k : ℝ)) by ring,
      Real.rpow_mul hb, Real.rpow_two, hc2_sq, hmul_pow, hjk, hgk]
  have hp1 : 4 * (j : ℝ) * (ookBerP + 1) = 2 * (j : ℝ) * ((3 : ℕ) : ℝ) := by
    rw [ookBerP_def]; norm_num; ring
  have hp2 : 4 * (j : ℝ) * ookBerP = 2 * (j : ℝ) * ((1 : ℕ) : ℝ) := by
    rw [ookBerP_def]; norm_num; ring
  have h1 : (f.alpha * √(2 * f.beta * f.pathLoss dir * g ^ ((1 : ℝ) / (2 * j)))) ^
      (4 * (j : ℝ) * (ookBerP + 1)) = A ^ (j * 3) * g ^ (((3 : ℕ) : ℝ) / 2) := by
    rw [hp1]; exact hpow1 3
  have h2 : (f.alpha * √(2 * f.beta * f.pathLoss dir * g ^ ((1 : ℝ) / (2 * j)))) ^
      (4 * (j : ℝ) * ookBerP) = A ^ (j * 1) * g ^ (((1 : ℕ) : ℝ) / 2) := by
    rw [hp2]; exact hpow1 1
  have h3 : ((1 / f.alpha) * √(g ^ ((1 : ℝ) / (2 * j)) / (2 * f.beta * f.pathLoss dir))) ^
      (4 * (j : ℝ) * (ookBerP + 1)) = A ^ (-((j * 3 : ℕ) : ℤ)) * g ^ (((3 : ℕ) : ℝ) / 2) := by
    rw [hp1]; exact hpow2 3
  have h4 : ((1 / f.alpha) * √(g ^ ((1 : ℝ) / (2 * j)) / (2 * f.beta * f.pathLoss dir))) ^
      (4 * (j : ℝ) * ookBerP) = A ^ (-((j * 1 : ℕ) : ℤ)) * g ^ (((1 : ℕ) : ℝ) / 2) := by
    rw [hp2]; exact hpow2 1
  have hg1 : 2 * (j : ℝ) * (ookBerP + 1) + 1 / 2 = 3 * (j : ℝ) + 1 / 2 := by
    rw [ookBerP_def]; ring
  have hg2 : 2 * (j : ℝ) * ookBerP + 1 / 2 = (j : ℝ) + 1 / 2 := by rw [ookBerP_def]; ring
  have hg3 : -2 * (j : ℝ) * (ookBerP + 1) + 1 / 2 = -3 * (j : ℝ) + 1 / 2 := by
    rw [ookBerP_def]; ring
  have hg4 : -2 * (j : ℝ) * ookBerP + 1 / 2 = -(j : ℝ) + 1 / 2 := by rw [ookBerP_def]; ring
  rw [rrsBerPaperClosed_def]
  dsimp only
  change (ookBerQ ^ ookBerP / (4 * Real.Gamma ookBerP)) *
      (-((f.alpha * √(2 * f.beta * f.pathLoss dir * g ^ ((1 : ℝ) / (2 * j)))) ^
          (4 * (j : ℝ) * (ookBerP + 1))) *
          Real.Gamma (2 * (j : ℝ) * (ookBerP + 1) + 1 / 2) / (√π * (ookBerP + 1)) +
        ((f.alpha * √(2 * f.beta * f.pathLoss dir * g ^ ((1 : ℝ) / (2 * j)))) ^
          (4 * (j : ℝ) * ookBerP)) *
          Real.Gamma (2 * (j : ℝ) * ookBerP + 1 / 2) / (√π * ookBerP) +
        ((1 / f.alpha) * √(g ^ ((1 : ℝ) / (2 * j)) / (2 * f.beta * f.pathLoss dir))) ^
          (4 * (j : ℝ) * (ookBerP + 1)) *
          Real.Gamma (-2 * (j : ℝ) * (ookBerP + 1) + 1 / 2) / (√π * (ookBerP + 1)) -
        ((1 / f.alpha) * √(g ^ ((1 : ℝ) / (2 * j)) / (2 * f.beta * f.pathLoss dir))) ^
          (4 * (j : ℝ) * ookBerP) *
          Real.Gamma (-2 * (j : ℝ) * ookBerP + 1 / 2) / (√π * ookBerP)) = _
  rw [h1, h2, h3, h4, hg1, hg2, hg3, hg4]
  have hop1 : ookBerP + 1 = 3 / 2 := by rw [ookBerP_def]; norm_num
  have hop2 : ookBerP = 1 / 2 := ookBerP_def
  rw [hop1, hop2]
  simp only [Nat.cast_ofNat, Nat.cast_one, mul_one, mul_comm j 3]
  have hint3 : (-((3 * j : ℕ) : ℤ)) = -(3 * (j : ℤ)) := by omega
  have hint1 : (-((j : ℕ) : ℤ)) = -(j : ℤ) := rfl
  rw [hint3, hint1]
  ring

private lemma table3_clear_pathLoss_lb (dir : LinkDirection) :
    (84 / 100 : ℝ) < (table3FsoLink .clear 1 one_pos).pathLoss dir := by
  have h44 : (table3FsoLink .clear 1 one_pos).pathLoss dir =
      Real.exp (-(44 / 100 : ℝ) * Real.log 10 / 10 * (3 / 2)) := by
    cases dir <;> simp [FsoLink.pathLoss_def, FsoLink.attenuation_def, table3FsoLink_def,
      dbPerKmToNpPerKm_def]
    all_goals ring
  have hlog10 : Real.log 10 < 231 / 100 := by
    rw [Real.log_ten_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hexp_ge : -(16 / 100 : ℝ) < -(44 / 100 : ℝ) * Real.log 10 / 10 * (3 / 2) := by linarith
  have hlin := Real.add_one_le_exp (-(16 / 100 : ℝ))
  have hgt : (84 / 100 : ℝ) ≤ Real.exp (-(16 / 100 : ℝ)) := by linarith
  rw [h44]
  exact hgt.trans_lt (Real.exp_lt_exp.mpr hexp_ge)

/-- High-power counterexample for the closed-form Eq. (40) expression: on `table3FsoLink .clear`
in both link directions, there exists `P > 0` where `rrsBerPaperClosed < 0`. -/
theorem exists_table3FsoLink_rrsBerPaperClosed_lt_zero (dir : LinkDirection) :
    ∃ (P : ℝ) (hP : 0 < P),
      (table3FsoLink .clear P hP).rrsBerPaperClosed dir ookBerP ookBerQ < 0 := by
  set f₁ := table3FsoLink .clear 1 one_pos
  set j : ℕ := dir.index
  set A := 2 * f₁.alpha ^ 2 * f₁.beta * f₁.pathLoss dir
  have hA : 0 < A := by
    dsimp [A]; have := f₁.alpha_pos; have := f₁.beta_pos; have := f₁.pathLoss_pos dir; positivity
  set B1 := (-(A ^ (3 * j : ℕ)) * Real.Gamma (3 * (j : ℝ) + 1 / 2) +
      (A ^ (-(3 * (j : ℤ)))) * Real.Gamma (-3 * (j : ℝ) + 1 / 2)) / (√π * (3 / 2 : ℝ))
  set B2 := ((A ^ j) * Real.Gamma ((j : ℝ) + 1 / 2) -
      (A ^ (-(j : ℤ))) * Real.Gamma (-(j : ℝ) + 1 / 2)) / (√π * (1 / 2 : ℝ))
  have hB1 : B1 < 0 := by
    dsimp [B1]
    refine div_neg_of_neg_of_pos ?_ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (by norm_num))
    cases dir
    · have hj1 : j = 1 := LinkDirection.index_downlink
      rw [hj1]
      norm_num
      have hG7 : 0 < Real.Gamma (7 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
      have hGneg : Real.Gamma (-(5 / 2 : ℝ)) < 0 := by
        rw [show -(5 / 2 : ℝ) = -5 / 2 by ring]
        exact Gamma_neg_sign_3 (by norm_num) (by norm_num)
      have ht1 : 0 < A ^ 3 * Real.Gamma (7 / 2 : ℝ) := mul_pos (pow_pos hA 3) hG7
      have ht2 : (A ^ 3)⁻¹ * Real.Gamma (-(5 / 2 : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg (inv_pos.mpr (pow_pos hA 3)) hGneg
      exact ht2.trans ht1
    · have hj2 : j = 2 := LinkDirection.index_uplink
      rw [hj2]
      norm_num
      have hpi_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
      have hG13 : Real.Gamma (13 / 2 : ℝ) = 10395 / 64 * √π := by
        have h1 := Real.Gamma_add_one (by norm_num : (11 / 2 : ℝ) ≠ 0)
        have h2 := Real.Gamma_add_one (by norm_num : (9 / 2 : ℝ) ≠ 0)
        have h3 := Real.Gamma_add_one (by norm_num : (7 / 2 : ℝ) ≠ 0)
        have h4 := Real.Gamma_add_one (by norm_num : (5 / 2 : ℝ) ≠ 0)
        have h5 := Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)
        have h6 := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
        norm_num at h1 h2 h3 h4 h5 h6
        rw [Real.Gamma_one_half_eq] at h6
        linarith
      have hGneg11 : Real.Gamma (-(11 / 2 : ℝ)) = (64 / 10395 : ℝ) * √π := by
        have h1 := Real.Gamma_add_one (by norm_num : (-11 / 2 : ℝ) ≠ 0)
        have h2 := Real.Gamma_add_one (by norm_num : (-9 / 2 : ℝ) ≠ 0)
        have h3 := Real.Gamma_add_one (by norm_num : (-7 / 2 : ℝ) ≠ 0)
        have h4 := Real.Gamma_add_one (by norm_num : (-5 / 2 : ℝ) ≠ 0)
        have h5 := Real.Gamma_add_one (by norm_num : (-3 / 2 : ℝ) ≠ 0)
        have h6 := Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
        norm_num at h1 h2 h3 h4 h5 h6
        rw [Real.Gamma_one_half_eq] at h6
        rw [show -(11 / 2 : ℝ) = -11 / 2 by ring]
        linarith
      have hAlb : (6 / 10 : ℝ) < A := by
        have hpl := table3_clear_pathLoss_lb .uplink
        have hα : f₁.alpha = 6866 / 10000 := by simp [f₁, table3FsoLink_def]
        have hβ : f₁.beta = 8093 / 10000 := by simp [f₁, table3FsoLink_def]
        dsimp [A]; rw [hα, hβ] at *; nlinarith
      have hratio : (A ^ 6)⁻¹ * ((64 / 10395 : ℝ) * √π) < A ^ 6 * ((10395 / 64 : ℝ) * √π) := by
        have hA6 : 0 < A ^ 6 := pow_pos hA 6
        have hA12_val : (1 : ℝ) / 1000 < (A ^ 6) ^ 2 := by
          rw [← pow_mul]
          have hpow12 : ((6 / 10 : ℝ) ^ 12) < A ^ 12 :=
            pow_lt_pow_left₀ hAlb (by norm_num) (by decide)
          linarith [show (1 : ℝ) / 1000 < (6 / 10 : ℝ) ^ 12 by norm_num]
        have h64 : (A ^ 6)⁻¹ * (64 / 10395 : ℝ) < A ^ 6 * (10395 / 64 : ℝ) := by
          rw [inv_mul_lt_iff₀ hA6]
          have h6sq : (A ^ 6) * (A ^ 6) = (A ^ 6) ^ 2 := (sq (A ^ 6)).symm
          nlinarith [show (64 / 10395 : ℝ) < (1 / 1000 : ℝ) * (10395 / 64) by norm_num]
        calc (A ^ 6)⁻¹ * ((64 / 10395 : ℝ) * √π)
            = ((A ^ 6)⁻¹ * (64 / 10395 : ℝ)) * √π := by ring
          _ < (A ^ 6 * (10395 / 64 : ℝ)) * √π := mul_lt_mul_of_pos_right h64 hpi_pos
          _ = A ^ 6 * ((10395 / 64 : ℝ) * √π) := by ring
      rw [hGneg11, hG13]
      linarith
  set c_scale : ℝ := if dir = .downlink then 1 else f₁.ccrReflection ^ 2
  have hc_scale : 0 < c_scale := by
    dsimp [c_scale]; split_ifs with hd
    · exact one_pos
    · exact sq_pos_of_pos f₁.ccrReflection_pos
  set P₀ := max 1 (((|B2| + 1) / (-B1)) / c_scale)
  have hP : 0 < P₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨P₀, hP, ?_⟩
  set f := table3FsoLink .clear P₀ hP
  have hfac := rrsBerPaperClosed_factor f dir
  have hA_eq : 2 * f.alpha ^ 2 * f.beta * f.pathLoss dir = A := by
    cases dir <;> simp [A, f, f₁, FsoLink.pathLoss_def, FsoLink.attenuation_def, table3FsoLink_def]
  have havg_eq : f.rrsAvgSnr dir = c_scale * P₀ := by
    cases dir
    · simp [f, c_scale, FsoLink.rrsAvgSnr_downlink, table3FsoLink_def]
    · simp [f, f₁, c_scale, FsoLink.rrsAvgSnr_uplink, table3FsoLink_def]
  rw [hfac, hA_eq, havg_eq]
  change (ookBerQ ^ ookBerP / (4 * Real.Gamma ookBerP)) *
      ((c_scale * P₀) ^ ((3 : ℝ) / 2) * B1 + (c_scale * P₀) ^ ((1 : ℝ) / 2) * B2) < 0
  have hpre : 0 < ookBerQ ^ ookBerP / (4 * Real.Gamma ookBerP) :=
    div_pos (Real.rpow_pos_of_pos ookBerQ_pos _)
      (mul_pos (by norm_num) (Real.Gamma_pos_of_pos ookBerP_pos))
  refine mul_neg_of_pos_of_neg hpre ?_
  have hcp : 0 < c_scale * P₀ := mul_pos hc_scale hP
  have hpow3 : (c_scale * P₀) ^ ((3 : ℝ) / 2) =
      (c_scale * P₀) * (c_scale * P₀) ^ ((1 : ℝ) / 2) := by
    conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hcp, Real.rpow_one]
  rw [hpow3]
  have hcomb : (c_scale * P₀) * (c_scale * P₀) ^ ((1 : ℝ) / 2) * B1 +
      (c_scale * P₀) ^ ((1 : ℝ) / 2) * B2 =
      (c_scale * P₀) ^ ((1 : ℝ) / 2) * ((c_scale * P₀) * B1 + B2) := by ring
  rw [hcomb]
  refine mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hcp _) ?_
  have hP_ge : (|B2| + 1) / (-B1) ≤ c_scale * P₀ := by
    have h1 := le_max_right (1 : ℝ) (((|B2| + 1) / (-B1)) / c_scale)
    change ((|B2| + 1) / (-B1)) / c_scale ≤ P₀ at h1
    rwa [div_le_iff₀ hc_scale, mul_comm] at h1
  have hB_le : (c_scale * P₀) * B1 ≤ -(|B2| + 1) := by
    have h := (div_le_iff₀ (neg_pos.mpr hB1)).mp hP_ge
    linarith
  have hB2_le : B2 ≤ |B2| := le_abs_self B2
  linarith

end FsoLink

namespace RfLink

/-- Printed closed-form RF average BER formula from Eq. (41) (lines 3–4), dropping `G_l` and
omitting `exp(-q * γ)` in the integral evaluation. -/
def rfBerPaper (r : RfLink) (p q : ℝ) : ℝ :=
  (q ^ p / (2 * Real.Gamma p * Real.Gamma r.fadingM)) *
    ((r.avgSnr / r.fadingM) ^ (p + 1) * Real.Gamma (r.fadingM + p + 1) / (p + 1) -
      (r.avgSnr / r.fadingM) ^ p * Real.Gamma (r.fadingM + p) / p)

theorem rfBerPaper_def (r : RfLink) (p q : ℝ) :
    r.rfBerPaper p q =
      (q ^ p / (2 * Real.Gamma p * Real.Gamma r.fadingM)) *
        ((r.avgSnr / r.fadingM) ^ (p + 1) * Real.Gamma (r.fadingM + p + 1) / (p + 1) -
          (r.avgSnr / r.fadingM) ^ p * Real.Gamma (r.fadingM + p) / p) := by rfl

/-- Counterexample at unit power (`P = 1`): `(table3RfLink 1 one_pos).rfBerPaper (1/2) (1/4)`
is strictly negative. -/
theorem table3RfLink_rfBerPaper_one_lt_zero :
    (table3RfLink 1 one_pos).rfBerPaper ookBerP ookBerQ < 0 := by
  rw [rfBerPaper_def, ookBerP_def, ookBerQ_def]
  have hm : (table3RfLink 1 one_pos).fadingM = 1 / 2 := by simp [table3RfLink_def]
  have hpre : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) /
      (2 * Real.Gamma (1 / 2) * Real.Gamma (table3RfLink 1 one_pos).fadingM) = 1 / (4 * π) := by
    rw [hm, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show 2 * √π * √π = 2 * (√π * √π) by ring, Real.mul_self_sqrt Real.pi_pos.le]; ring
  have havg : (table3RfLink 1 one_pos).avgSnr / (table3RfLink 1 one_pos).fadingM = 2 := by
    have ha : (table3RfLink 1 one_pos).avgSnr = 1 := by simp [RfLink.avgSnr_def, table3RfLink_def]
    rw [ha, hm]; norm_num
  have hm1 : (table3RfLink 1 one_pos).fadingM + (1 / 2 : ℝ) + 1 = 2 := by rw [hm]; norm_num
  have hm2 : (table3RfLink 1 one_pos).fadingM + (1 / 2 : ℝ) = 1 := by rw [hm]; norm_num
  rw [hpre, havg, hm1, hm2, Real.Gamma_two, Real.Gamma_one,
    show (2 : ℝ) ^ ((1 / 2 : ℝ) + 1) = 2 * √2 by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one, ← Real.sqrt_eq_rpow]; ring,
    show (2 : ℝ) ^ (1 / 2 : ℝ) = √2 from (Real.sqrt_eq_rpow 2).symm,
    show 2 * √2 * 1 / (1 / 2 + 1) - √2 * 1 / (1 / 2) = -(2 / 3) * √2 by ring]
  have hpi := Real.pi_pos; have hsq2 := Real.sqrt_pos.mpr zero_lt_two
  exact mul_neg_of_pos_of_neg (by positivity) (by nlinarith)

/-- Counterexample at `P = 10`: `1 < (table3RfLink 10 ...).rfBerPaper (1/2) (1/4)`. -/
theorem table3RfLink_rfBerPaper_ten_gt_one :
    1 < (table3RfLink 10 (by norm_num)).rfBerPaper ookBerP ookBerQ := by
  rw [rfBerPaper_def, ookBerP_def, ookBerQ_def]
  have hm : (table3RfLink 10 (by norm_num)).fadingM = 1 / 2 := by simp [table3RfLink_def]
  have hpre : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) /
      (2 * Real.Gamma (1 / 2) * Real.Gamma (table3RfLink 10 (by norm_num)).fadingM) =
      1 / (4 * π) := by
    rw [hm, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show 2 * √π * √π = 2 * (√π * √π) by ring, Real.mul_self_sqrt Real.pi_pos.le]; ring
  have havg : (table3RfLink 10 (by norm_num)).avgSnr /
      (table3RfLink 10 (by norm_num)).fadingM = 20 := by
    have ha : (table3RfLink 10 (by norm_num)).avgSnr = 10 := by
      simp [RfLink.avgSnr_def, table3RfLink_def]
    rw [ha, hm]; norm_num
  have hm1 : (table3RfLink 10 (by norm_num)).fadingM + (1 / 2 : ℝ) + 1 = 2 := by rw [hm]; norm_num
  have hm2 : (table3RfLink 10 (by norm_num)).fadingM + (1 / 2 : ℝ) = 1 := by rw [hm]; norm_num
  rw [hpre, havg, hm1, hm2, Real.Gamma_two, Real.Gamma_one,
    show (20 : ℝ) ^ ((1 / 2 : ℝ) + 1) = 20 * √20 by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]; ring,
    show (20 : ℝ) ^ (1 / 2 : ℝ) = √20 from (Real.sqrt_eq_rpow 20).symm]
  have hsq20 : (4 : ℝ) < √20 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi_ub := Real.pi_lt_d2
  rw [show 1 / (4 * π) * (20 * √20 * 1 / (1 / 2 + 1) - √20 * 1 / (1 / 2)) =
      (17 * √20) / (6 * π) by ring, lt_div_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
  linarith

end RfLink

end PrintedBerCounterexamples

/-! ### 2. Joint Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness combining the benchmark clear-weather triple-hop link
`table3TripleHopLink .clear 1`, `table3TddFrame`, the off-center QPD alignment witness
`offCenterQpdField_alignment_witness`, strict `(0, 1)` end-to-end outage probability, and strict
`(0, 1)` end-to-end DBF average BER across all FSO schemes and link directions. -/
theorem table3TripleHopLink_joint_nonvacuity (scheme : FsoScheme) (dir : LinkDirection) :
    table3TddFrame.dataEfficiency ∈ Set.Ioo 0 1 ∧
      fineTrackStep qpdGrid40cmStep2cm offCenterQpdField 0 0 =
        some (Combinatorics.Grid.squareSpiralIdx (3, -2)) ∧
      (table3TripleHopLink .clear 1 one_pos).outageProbability scheme dir 1 ∈ Set.Ioo 0 1 ∧
      (table3TripleHopLink .clear 1 one_pos).dbfEndToEndBer scheme dir ookBerP ookBerQ ∈
        Set.Ioo 0 1 :=
  ⟨table3TddFrame.dataEfficiency_mem_Ioo, offCenterQpdField_alignment_witness.2.2.2.2.2.1,
    (table3TripleHopLink .clear 1 one_pos).outageProbability_mem_Ioo_of_pos scheme dir one_pos,
    (table3TripleHopLink .clear 1 one_pos).dbfEndToEndBer_mem_Ioo scheme dir
      ookBerP_pos ookBerQ_pos⟩
end Papers.arxiv_2104_13236
end
