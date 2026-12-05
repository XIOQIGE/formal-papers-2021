module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Malgorzata Anna
   Tyczynska, Santiago Schnell, "Hunting $\varepsilon$: The origin and validity of
   quasi-steady-state reductions in enzyme kinetics", arXiv:2109.03957v2,
   https://arxiv.org/abs/2109.03957, DOI: https://doi.org/10.1137/20M135073X. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03957.PhasePlane

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Global Nullcline-Tracking Error Bounds and Dimensionless Perturbation Qualifiers

This module formalizes the global nonlinear energy estimates, constrained phase-plane extrema on
`Λ*`, Grönwall and asymptotic `limsup` bounds on the quasi-steady-state deviation
`E_Z = c - h^-(w)`, three-factor dimensionless singular perturbation parameters `ε = ε₁ ε₂ ε_‡`,
vanishing limits at Tikhonov--Fenichel parameter values (TFPVs), and unbounded timescale-ratio
qualifiers for the intermolecular autocatalytic zymogen activation (IAZA) reaction mechanism in
Sections 4 and 6 of Eilertsen, Tyczynska, and Schnell (`arXiv:2109.03957v2`), verified under
standard Lean axioms.

## Main declarations

- **Radical and complex bounds**: `gammaParam_pos`, `le_gammaParam`, `lt_gammaParam`,
  `gammaParam_le_muParam`, `gammaParam_lt_muParam`, `muParam_pos`, `gammaParam_le_phiParam`,
  `phiParam_le_muParam`, `phiParam_pos`, `le_phiParam`, `lt_phiParam`, `maxComplex_nonneg`,
  `maxComplex_pos`.
- **Constrained extrema on `Λ*`**: `isLeast_nullclinePlus_Icc`,
  `sub_nullclinePlus_le_neg_phiParam`, `isGreatest_sub_nullclinePlus_lambdaStar`,
  `eqPoint1_mem_invariantRegionLambdaStar`, `abs_deriv_nullclineMinus_le_lambdaStar`,
  `isGreatest_abs_deriv_nullclineMinus_lambdaStar`, `isGreatest_abs_iazaWCField_fst_lambdaStar`.
- **Energy identity and differential inequality**: `hasDerivWithinAt_tqssaError`,
  `hasDerivWithinAt_half_tqssaError_sq_raw`, `hasDerivWithinAt_half_tqssaError_sq`,
  `mul_abs_le_sq_add_div`, `half_tqssaError_sq_deriv_le`, `tqssaError_sq_deriv_le`.
- **Global Grönwall, Proposition 1, scaled error, and `limsup` bounds**:
  `gronwall_tqssaError_sq_le`, `prop1_tqssaError_sq_le`, `scaled_tqssaError_sq_le`,
  `isBoundedUnder_tqssaError_sq`, `isCoboundedUnder_tqssaError_sq`, `limsup_tqssaError_sq_le`.
- **Dimensionless factors, TFPV limits, and timescale-ratio qualifiers**:
  `eps1_nonneg_and_lt_one`, `eps1_pos`, `eps2_nonneg_and_le_one`, `eps2_lt_one`,
  `epsDagger_pos_and_le_one`, `epsDagger_lt_one`, `epsTotal_bounds`, `tendsto_eps1_nhdsGT_zero`,
  `tendsto_eps2_nhdsGT_zero`, `tendsto_eps1_totalEnzyme_nhdsGT_zero`, `table1QualifierSQSSA`,
  `table1QualifierRQSSA`, `table1QualifierTQSSA`, `eps1_eq_table1QualifierSQSSA_div`,
  `eps1_le_table1QualifierSQSSA`, `eps2_eq_table1QualifierTQSSA_div`,
  `eps2_le_table1QualifierTQSSA`, `epsDagger_le_table1QualifierRQSSA_div_sqrt_two`,
  `prop1_nonvacuous_fig4`, `prop1_nonvacuous_fig5`.

## Source correspondence

Formalized from `sm_12-preprint.tex` (`arXiv:2109.03957v2`):
- Section `\label{DTFPV}` (`\label{eq:tQSSA}`, `\label{eq:ENERGY}`, `\label{eq:INEQ}`,
  `\label{eq:maxs}`, `\label{eq:maxs2A}`, `\label{37}`, `\label{eq:bounds1}`, `\label{maxs}`,
  Proposition `\label{prop1}`, `\label{epsL}`, `\label{epss}`, Figures `\label{fig44}` and
  `\label{fig5}`): positivity and ordering of `μ`, `γ`, `φ`, and `λ_Z`; exact constrained maxima
  on `Λ*`; energy derivative identity and Young's inequality; global Grönwall, scaled-error, and
  `limsup` bounds; unit-interval bounds and TFPV limits of `ε₁, ε₂, ε_‡`.
- Section `\label{Diss}` (Table `\label{table:1}`): unbounded timescale-ratio qualifiers for
  sQSSA, rQSSA, and tQSSA and exact rational/radical comparisons with `ε₁, ε₂, ε_‡`.

## Formalization notes

None in Section 4 or Section 6 Table 1.
-/

public section

namespace Papers.arxiv_2109_03957

open Filter Real Set Topology

/-! ## 1. Positivity and Ordering of `μ`, `γ`, `φ`, and `λ_Z` -/

/-- Strict positivity of `γ = √(K_M (K_M + 2 E_T))` for `0 < K_M`, `0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem gammaParam_pos {K_M z₀ e₀ : ℝ} (hKM : 0 < K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    0 < gammaParam K_M z₀ e₀ := by
  rw [gammaParam_def]
  exact Real.sqrt_pos.mpr (mul_pos hKM (by linarith [totalEnzyme_nonneg hz₀ he₀]))

/-- Lower bound `K_M ≤ γ` whenever `0 ≤ K_M`, `0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem le_gammaParam {K_M z₀ e₀ : ℝ} (hKM : 0 ≤ K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    K_M ≤ gammaParam K_M z₀ e₀ := by
  rw [gammaParam_def]
  exact (Real.sqrt_sq hKM).symm.trans_le
    (Real.sqrt_le_sqrt (by nlinarith [totalEnzyme_nonneg hz₀ he₀]))

/-- Strict lower bound `K_M < γ` whenever `0 < K_M` and `0 < E_T`. -/
theorem lt_gammaParam {K_M z₀ e₀ : ℝ} (hKM : 0 < K_M) (hET : 0 < totalEnzyme z₀ e₀) :
    K_M < gammaParam K_M z₀ e₀ := by
  rw [gammaParam_def]
  exact (Real.sqrt_sq hKM.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg K_M) (by nlinarith))

/-- Pointwise comparison `γ ≤ μ` across all real parameters. -/
theorem gammaParam_le_muParam (K_M z₀ e₀ : ℝ) :
    gammaParam K_M z₀ e₀ ≤ muParam K_M z₀ e₀ := by
  rw [gammaParam_def, muParam_def, totalEnzyme_def]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (z₀ - e₀)])

/-- Strict inequality `γ < μ` whenever `0 ≤ K_M`, `0 ≤ E_T`, and `z₀ ≠ e₀`. -/
theorem gammaParam_lt_muParam {K_M z₀ e₀ : ℝ}
    (hKM : 0 ≤ K_M) (hET : 0 ≤ totalEnzyme z₀ e₀) (hne : z₀ ≠ e₀) :
    gammaParam K_M z₀ e₀ < muParam K_M z₀ e₀ := by
  rw [gammaParam_def, muParam_def]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [totalEnzyme_def] at hET ⊢; linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

/-- Strict positivity of `μ` for `0 < K_M`, `0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem muParam_pos {K_M z₀ e₀ : ℝ} (hKM : 0 < K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    0 < muParam K_M z₀ e₀ :=
  (gammaParam_pos hKM hz₀ he₀).trans_le (gammaParam_le_muParam K_M z₀ e₀)

/-- Unconditional lower bound `γ ≤ φ`. -/
theorem gammaParam_le_phiParam (K_M z₀ e₀ : ℝ) : gammaParam K_M z₀ e₀ ≤ phiParam K_M z₀ e₀ := by
  rw [phiParam_def]; split_ifs <;> [exact le_rfl; exact gammaParam_le_muParam K_M z₀ e₀]

/-- Unconditional upper bound `φ ≤ μ`. -/
theorem phiParam_le_muParam (K_M z₀ e₀ : ℝ) : phiParam K_M z₀ e₀ ≤ muParam K_M z₀ e₀ := by
  rw [phiParam_def]; split_ifs <;> [exact gammaParam_le_muParam K_M z₀ e₀; exact le_rfl]

/-- Strict positivity of the spectral-gap parameter `φ` for `0 < K_M`, `0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem phiParam_pos {K_M z₀ e₀ : ℝ} (hKM : 0 < K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    0 < phiParam K_M z₀ e₀ :=
  (gammaParam_pos hKM hz₀ he₀).trans_le (gammaParam_le_phiParam K_M z₀ e₀)

/-- Lower bound `K_M ≤ φ` whenever `0 ≤ K_M`, `0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem le_phiParam {K_M z₀ e₀ : ℝ} (hKM : 0 ≤ K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    K_M ≤ phiParam K_M z₀ e₀ :=
  (le_gammaParam hKM hz₀ he₀).trans (gammaParam_le_phiParam K_M z₀ e₀)

/-- Strict lower bound `K_M < φ` whenever `0 < K_M` and `0 < E_T`. -/
theorem lt_phiParam {K_M z₀ e₀ : ℝ} (hKM : 0 < K_M) (hET : 0 < totalEnzyme z₀ e₀) :
    K_M < phiParam K_M z₀ e₀ :=
  (lt_gammaParam hKM hET).trans_le (gammaParam_le_phiParam K_M z₀ e₀)

/-- Nonnegativity of `λ_Z = maxComplex K_M z₀ e₀` for `0 ≤ K_M`, `0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem maxComplex_nonneg {K_M z₀ e₀ : ℝ} (hKM : 0 ≤ K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    0 ≤ maxComplex K_M z₀ e₀ := by
  rcases le_or_gt e₀ z₀ with hle | hlt
  · rw [maxComplex_of_le hle]
    exact nullclineMinus_nonneg_on_Icc hKM hz₀ he₀
      ((nullclineMinus_le_maxComplex_of_le (K_M := K_M) hle).2.2 he₀)
  · rw [maxComplex_of_lt hlt]
    exact nullclineMinus_nonneg_on_Icc hKM hz₀ he₀ ⟨le_rfl, hz₀⟩

/-- Strict positivity of `λ_Z = maxComplex K_M z₀ e₀` for `0 ≤ K_M`, `0 < z₀`, and `0 < e₀`. -/
theorem maxComplex_pos {K_M z₀ e₀ : ℝ} (hKM : 0 ≤ K_M) (hz₀ : 0 < z₀) (he₀ : 0 < e₀) :
    0 < maxComplex K_M z₀ e₀ := by
  have hET : 0 < totalEnzyme z₀ e₀ := totalEnzyme_pos_of_pos_left hz₀ he₀.le
  rw [maxComplex_eq_sub_phiParam]
  rcases le_or_gt e₀ z₀ with hle | hlt
  · rw [phiParam_of_le hle, gammaParam_def]
    linarith [(Real.sqrt_lt_sqrt (by positivity)
      (by nlinarith [sq_pos_of_pos hET] : K_M * (K_M + 2 * totalEnzyme z₀ e₀) <
        (K_M + totalEnzyme z₀ e₀) ^ 2)).trans_eq (Real.sqrt_sq (by linarith))]
  · rw [phiParam_of_lt hlt, muParam_def]
    have hnn : 0 ≤ (K_M + totalEnzyme z₀ e₀) ^ 2 - 4 * e₀ * z₀ := by
      have hd := nullclineDisc_nonneg hKM hET.le 0; rw [nullclineDisc_apply] at hd; linarith
    linarith [(Real.sqrt_lt_sqrt hnn
      (by nlinarith : (K_M + totalEnzyme z₀ e₀) ^ 2 - 4 * e₀ * z₀ <
        (K_M + totalEnzyme z₀ e₀) ^ 2)).trans_eq (Real.sqrt_sq (by linarith))]

/-! ## 2. Exact Constrained Extrema on `Λ*` (`\label{eq:maxs2A}`, `\label{37}`, `\label{maxs}`) -/

/-- Global lower bound `h^+(w_T) ≤ h^+(w)` across all `w : ℝ`. -/
theorem nullclinePlus_apexW_le (K_M z₀ e₀ w : ℝ) :
    nullclinePlus K_M z₀ e₀ (apexW z₀ e₀) ≤ nullclinePlus K_M z₀ e₀ w := by
  rw [nullclinePlus_apply, nullclinePlus_apply]
  have hle : nullclineDisc K_M z₀ e₀ (apexW z₀ e₀) ≤ nullclineDisc K_M z₀ e₀ w := by
    rw [nullclineDisc_eq_sum_sq, nullclineDisc_eq_sum_sq, apexW_def]
    linarith [sq_nonneg (z₀ - e₀ - 2 * w),
      show (z₀ - e₀ - 2 * ((z₀ - e₀) / 2)) ^ 2 = 0 by ring]
  linarith [Real.sqrt_le_sqrt hle]

/-- Strict monotonicity of `h^+(w)` on `[0, z₀]` when `0 ≤ K_M`, `0 ≤ E_T`, and `z₀ < e₀`. -/
theorem strictMonoOn_nullclinePlus_Icc {K_M z₀ e₀ : ℝ}
    (hKM : 0 ≤ K_M) (hET : 0 ≤ totalEnzyme z₀ e₀) (hlt : z₀ < e₀) :
    StrictMonoOn (nullclinePlus K_M z₀ e₀) (Icc 0 z₀) := by
  intro w₁ hw₁ w₂ _ hw12
  rw [nullclinePlus_apply, nullclinePlus_apply]
  have hdisc_lt : nullclineDisc K_M z₀ e₀ w₁ < nullclineDisc K_M z₀ e₀ w₂ := by
    rw [nullclineDisc_eq_sum_sq, nullclineDisc_eq_sum_sq]; nlinarith [hw₁.1]
  linarith [Real.sqrt_lt_sqrt (nullclineDisc_nonneg hKM hET w₁) hdisc_lt]

/-- Unified lower bound `(K_M + E_T + φ) / 2 ≤ h^+(w)` on `[0, z₀]`. -/
theorem le_nullclinePlus_on_Icc {K_M z₀ e₀ w : ℝ} (hw : w ∈ Icc 0 z₀) :
    (K_M + totalEnzyme z₀ e₀ + phiParam K_M z₀ e₀) / 2 ≤ nullclinePlus K_M z₀ e₀ w := by
  rcases le_or_gt e₀ z₀ with hle | hlt
  · rw [phiParam_of_le hle, ← nullclinePlus_apexW]; exact nullclinePlus_apexW_le K_M z₀ e₀ w
  · rw [phiParam_of_lt hlt, ← nullclinePlus_zero, nullclinePlus_apply, nullclinePlus_apply]
    have hle_disc : nullclineDisc K_M z₀ e₀ 0 ≤ nullclineDisc K_M z₀ e₀ w := by
      rw [nullclineDisc_eq_sum_sq, nullclineDisc_eq_sum_sq]; nlinarith [hw.1]
    linarith [Real.sqrt_le_sqrt hle_disc]

/-- Exact minimum `(K_M + E_T + φ) / 2` of `h^+(w)` over `w ∈ [0, z₀]` for `0 ≤ z₀`, `0 ≤ e₀`. -/
theorem isLeast_nullclinePlus_Icc {K_M z₀ e₀ : ℝ} (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    IsLeast (nullclinePlus K_M z₀ e₀ '' Icc 0 z₀)
      ((K_M + totalEnzyme z₀ e₀ + phiParam K_M z₀ e₀) / 2) := by
  refine ⟨?_, fun _ ⟨_, hw, h⟩ ↦ h ▸ le_nullclinePlus_on_Icc hw⟩
  rcases le_or_gt e₀ z₀ with hle | hlt
  · exact ⟨apexW z₀ e₀, by rw [apexW_def]; exact ⟨by linarith, by linarith⟩,
      by rw [phiParam_of_le hle, nullclinePlus_apexW]⟩
  · exact ⟨0, ⟨le_rfl, hz₀⟩, by rw [phiParam_of_lt hlt, nullclinePlus_zero]⟩

/-- Uniform upper bound `c - h^+(w) ≤ -φ` across all `p = (w, c) ∈ Λ*`. -/
theorem sub_nullclinePlus_le_neg_phiParam {K_M z₀ e₀ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ invariantRegionLambdaStar K_M z₀ e₀) :
    p.2 - nullclinePlus K_M z₀ e₀ p.1 ≤ -phiParam K_M z₀ e₀ := by
  rw [mem_invariantRegionLambdaStar_iff, mem_invariantRegionLambda_iff] at hp
  have hplus := le_nullclinePlus_on_Icc (K_M := K_M) (z₀ := z₀) (e₀ := e₀)
    ⟨hp.1.1, by linarith [hp.1.2.1, hp.1.2.2.2.2]⟩
  have hmax := hp.2; rw [maxComplex_eq_sub_phiParam] at hmax; linarith

/-- Attainment of `c - h^+(w) = -φ` in `Λ*` for `0 ≤ K_M`, `0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem exists_sub_nullclinePlus_eq_neg_phiParam {K_M z₀ e₀ : ℝ}
    (hKM : 0 ≤ K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    ∃ p ∈ invariantRegionLambdaStar K_M z₀ e₀,
      p.2 - nullclinePlus K_M z₀ e₀ p.1 = -phiParam K_M z₀ e₀ := by
  rcases le_or_gt e₀ z₀ with hle | hlt
  · refine ⟨(apexW z₀ e₀, maxComplex K_M z₀ e₀),
      apex_mem_invariantRegionLambdaStar hKM he₀ hle, ?_⟩
    dsimp only; rw [maxComplex_eq_sub_phiParam, phiParam_of_le hle, nullclinePlus_apexW]; ring
  · refine ⟨(0, maxComplex K_M z₀ e₀),
      zero_maxComplex_mem_invariantRegionLambdaStar hKM hz₀ hlt, ?_⟩
    dsimp only; rw [maxComplex_eq_sub_phiParam, phiParam_of_lt hlt, nullclinePlus_zero]; ring

/-- Exact constrained maximum `max_{p ∈ Λ*} (c - h^+(w)) = -φ` for `0 ≤ K_M`, `0 ≤ z₀`,
`0 ≤ e₀`. -/
theorem isGreatest_sub_nullclinePlus_lambdaStar {K_M z₀ e₀ : ℝ}
    (hKM : 0 ≤ K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    IsGreatest ((fun p : ℝ × ℝ ↦ p.2 - nullclinePlus K_M z₀ e₀ p.1) ''
      invariantRegionLambdaStar K_M z₀ e₀) (-phiParam K_M z₀ e₀) := by
  obtain ⟨p, hp, heq⟩ := exists_sub_nullclinePlus_eq_neg_phiParam hKM hz₀ he₀
  exact ⟨⟨p, hp, heq⟩, fun _ ⟨q, hq, h⟩ ↦ h ▸ sub_nullclinePlus_le_neg_phiParam hq⟩

/-- Physical equilibrium `x^{(1)} = (z₀, 0)` belongs to `Λ*` for `0 ≤ K_M`, `0 ≤ z₀`, `0 ≤ e₀`. -/
theorem eqPoint1_mem_invariantRegionLambdaStar {K_M z₀ e₀ : ℝ}
    (hKM : 0 ≤ K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    eqPoint1 z₀ ∈ invariantRegionLambdaStar K_M z₀ e₀ := by
  rw [mem_invariantRegionLambdaStar_iff, mem_invariantRegionLambda_iff_nonneg4D]
  simp only [eqPoint1_fst, eqPoint1_snd]
  exact ⟨⟨hz₀, le_rfl, by linarith, by linarith⟩, maxComplex_nonneg hKM hz₀ he₀⟩

/-- Uniform slope bound `|D_w h^-(w)| ≤ E_T / (K_M + E_T)` on `w ∈ [0, z₀]` for `0 < K_M`,
`0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem abs_deriv_nullclineMinus_le_on_Icc {K_M z₀ e₀ w : ℝ}
    (hKM : 0 < K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) (hw : w ∈ Icc 0 z₀) :
    |deriv (nullclineMinus K_M z₀ e₀) w| ≤ totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀) := by
  set E_T := totalEnzyme z₀ e₀ with hET_def
  have hET : 0 ≤ E_T := totalEnzyme_nonneg hz₀ he₀
  have hsum_pos : 0 < K_M + E_T := by linarith
  have hdisc_pos : 0 < nullclineDisc K_M z₀ e₀ w := nullclineDisc_pos hKM hET w
  have hsqrt_pos : 0 < Real.sqrt (nullclineDisc K_M z₀ e₀ w) := Real.sqrt_pos.mpr hdisc_pos
  rw [(hasDerivAt_nullclineMinus hKM hET w).deriv, abs_div, abs_of_pos hsqrt_pos,
    div_le_div_iff₀ hsqrt_pos hsum_pos]
  set u := |z₀ - e₀ - 2 * w|
  have hu_le : u ≤ E_T := by
    rw [abs_le, hET_def, totalEnzyme_def]
    exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hsq_disc : Real.sqrt (nullclineDisc K_M z₀ e₀ w) ^ 2 = K_M * (K_M + 2 * E_T) + u ^ 2 := by
    rw [Real.sq_sqrt hdisc_pos.le, nullclineDisc_eq_sum_sq, ← hET_def]
    linarith [sq_abs (z₀ - e₀ - 2 * w)]
  have hsq_le : (u * (K_M + E_T)) ^ 2 ≤ (E_T * Real.sqrt (nullclineDisc K_M z₀ e₀ w)) ^ 2 := by
    have hnn : 0 ≤ (E_T - u) * (E_T + u) * K_M * (K_M + 2 * E_T) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith)
        (by linarith [abs_nonneg (z₀ - e₀ - 2 * w)])) hKM.le) (by linarith)
    have h1 : E_T ^ 2 * Real.sqrt (nullclineDisc K_M z₀ e₀ w) ^ 2 =
        (u * (K_M + E_T)) ^ 2 + (E_T - u) * (E_T + u) * K_M * (K_M + 2 * E_T) := by
      rw [hsq_disc]; ring
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2

/-- Uniform slope bound `|D_w h^-(w)| ≤ E_T / (K_M + E_T)` across all `p = (w, c) ∈ Λ*`. -/
theorem abs_deriv_nullclineMinus_le_lambdaStar {K_M z₀ e₀ : ℝ}
    (hKM : 0 < K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) {p : ℝ × ℝ}
    (hp : p ∈ invariantRegionLambdaStar K_M z₀ e₀) :
    |deriv (nullclineMinus K_M z₀ e₀) p.1| ≤ totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀) := by
  rw [mem_invariantRegionLambdaStar_iff, mem_invariantRegionLambda_iff] at hp
  exact abs_deriv_nullclineMinus_le_on_Icc hKM hz₀ he₀
    ⟨hp.1.1, by linarith [hp.1.2.1, hp.1.2.2.2.2]⟩

/-- Exact slope magnitude `|D_w h^-(z₀)| = E_T / (K_M + E_T)` at `x^{(1)} = (z₀, 0)`. -/
theorem abs_deriv_nullclineMinus_eqPoint1 {K_M z₀ e₀ : ℝ}
    (hKM : 0 < K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    |deriv (nullclineMinus K_M z₀ e₀) (eqPoint1 z₀).1| =
      totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀) := by
  have hET : 0 ≤ totalEnzyme z₀ e₀ := totalEnzyme_nonneg hz₀ he₀
  have hsum_pos : 0 < K_M + totalEnzyme z₀ e₀ := by linarith
  rw [eqPoint1_fst, (hasDerivAt_nullclineMinus hKM hET z₀).deriv]
  have hdisc : nullclineDisc K_M z₀ e₀ z₀ = (K_M + totalEnzyme z₀ e₀) ^ 2 := by
    rw [nullclineDisc_apply]; ring
  have hnum : z₀ - e₀ - 2 * z₀ = -totalEnzyme z₀ e₀ := by rw [totalEnzyme_def]; ring
  rw [hdisc, Real.sqrt_sq hsum_pos.le, hnum, abs_div, abs_neg, abs_of_nonneg hET,
    abs_of_pos hsum_pos]

/-- Exact constrained maximum `max_{p ∈ Λ*} |D_w h^-(w)| = E_T / (K_M + E_T)` for `0 < K_M`,
`0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem isGreatest_abs_deriv_nullclineMinus_lambdaStar {K_M z₀ e₀ : ℝ}
    (hKM : 0 < K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |deriv (nullclineMinus K_M z₀ e₀) p.1|) ''
      invariantRegionLambdaStar K_M z₀ e₀)
      (totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀)) :=
  ⟨⟨eqPoint1 z₀, eqPoint1_mem_invariantRegionLambdaStar hKM.le hz₀ he₀,
    abs_deriv_nullclineMinus_eqPoint1 hKM hz₀ he₀⟩,
    fun _ ⟨_, hp, h⟩ ↦ h ▸ abs_deriv_nullclineMinus_le_lambdaStar hKM hz₀ he₀ hp⟩

/-- Pointwise bound `|w'| ≤ k₂ λ_Z` across `p ∈ Λ*` whenever `0 ≤ k₂`. -/
theorem abs_iazaWCField_fst_le_lambdaStar {k₁ km₁ k₂ K_M z₀ e₀ : ℝ} (hk₂ : 0 ≤ k₂)
    {p : ℝ × ℝ} (hp : p ∈ invariantRegionLambdaStar K_M z₀ e₀) :
    |(iazaWCField k₁ km₁ k₂ z₀ e₀ p).1| ≤ k₂ * maxComplex K_M z₀ e₀ := by
  rw [mem_invariantRegionLambdaStar_iff, mem_invariantRegionLambda_iff] at hp
  rw [iazaWCField_fst, abs_of_nonneg (mul_nonneg hk₂ hp.1.2.1)]
  exact mul_le_mul_of_nonneg_left hp.2 hk₂

/-- Exact constrained maximum `max_{p ∈ Λ*} |w'| = k₂ λ_Z` for `0 ≤ K_M`, `0 ≤ z₀`, `0 ≤ e₀`,
and `0 ≤ k₂`. -/
theorem isGreatest_abs_iazaWCField_fst_lambdaStar {k₁ km₁ k₂ K_M z₀ e₀ : ℝ}
    (hKM : 0 ≤ K_M) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) (hk₂ : 0 ≤ k₂) :
    IsGreatest ((fun p : ℝ × ℝ ↦ |(iazaWCField k₁ km₁ k₂ z₀ e₀ p).1|) ''
      invariantRegionLambdaStar K_M z₀ e₀) (k₂ * maxComplex K_M z₀ e₀) := by
  have hmax_nn : 0 ≤ maxComplex K_M z₀ e₀ := maxComplex_nonneg hKM hz₀ he₀
  refine ⟨?_, fun _ ⟨_, hp, h⟩ ↦ h ▸ abs_iazaWCField_fst_le_lambdaStar hk₂ hp⟩
  rcases le_or_gt e₀ z₀ with hle | hlt
  · refine ⟨(apexW z₀ e₀, maxComplex K_M z₀ e₀),
      apex_mem_invariantRegionLambdaStar hKM he₀ hle, ?_⟩
    dsimp only; rw [iazaWCField_fst, abs_of_nonneg (mul_nonneg hk₂ hmax_nn)]
  · refine ⟨(0, maxComplex K_M z₀ e₀),
      zero_maxComplex_mem_invariantRegionLambdaStar hKM hz₀ hlt, ?_⟩
    dsimp only; rw [iazaWCField_fst, abs_of_nonneg (mul_nonneg hk₂ hmax_nn)]

/-! ## 3. Energy Identity, Differential Inequality, and Young's Inequality
(`\label{eq:ENERGY}`, `\label{eq:INEQ}`) -/

/-- Right-hand time derivative `c' - D_w h^-(w) w'` of the signed nullcline deviation
`E_Z(t) = c(t) - h^-(w(t))` along any global forward `(w, c)` trajectory. -/
theorem hasDerivWithinAt_tqssaError {k₁ km₁ k₂ K_M z₀ e₀ : ℝ}
    (hKM : 0 < K_M) (hET : 0 ≤ totalEnzyme z₀ e₀) {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ p₀ γ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ tqssaError K_M z₀ e₀ (γ s))
      ((iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).2 -
        deriv (nullclineMinus K_M z₀ e₀) (γ t).1 *
          (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1) (Ici 0) t := by
  have hfun : (fun s ↦ tqssaError K_M z₀ e₀ (γ s)) =
      fun s ↦ (γ s).2 - nullclineMinus K_M z₀ e₀ (γ s).1 :=
    funext fun _ ↦ tqssaError_apply _ _ _ _
  rw [hfun]
  have hw : HasDerivWithinAt (fun s ↦ (γ s).1)
      (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1 (Ici 0) t := (hsol.hasDerivWithinAt ht).fst
  have hc : HasDerivWithinAt (fun s ↦ (γ s).2)
      (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).2 (Ici 0) t := (hsol.hasDerivWithinAt ht).snd
  have hh : HasDerivAt (nullclineMinus K_M z₀ e₀)
      (deriv (nullclineMinus K_M z₀ e₀) (γ t).1) (γ t).1 :=
    (hasDerivAt_nullclineMinus hKM hET (γ t).1).differentiableAt.hasDerivAt
  exact hc.sub (hh.comp_hasDerivWithinAt t hw)

/-- Unfactored energy derivative identity
`d/dt ((1/2) E_Z^2) = (c' - D_w h^-(w) w') E_Z` on `[0, ∞)`. -/
theorem hasDerivWithinAt_half_tqssaError_sq_raw {k₁ km₁ k₂ K_M z₀ e₀ : ℝ}
    (hKM : 0 < K_M) (hET : 0 ≤ totalEnzyme z₀ e₀) {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ p₀ γ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * (tqssaError K_M z₀ e₀ (γ s)) ^ 2)
      (((iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).2 -
          deriv (nullclineMinus K_M z₀ e₀) (γ t).1 *
            (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1) *
        tqssaError K_M z₀ e₀ (γ t)) (Ici 0) t :=
  (((hasDerivWithinAt_tqssaError hKM hET hsol ht).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
    (by norm_num; ring)

/-- Factored energy derivative identity
`d/dt ((1/2) E_Z^2) = (k₁ (c - h^+(w)) E_Z - D_w h^-(w) w') E_Z` along any global forward
`(w, c)` trajectory. -/
theorem hasDerivWithinAt_half_tqssaError_sq {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hsum : 0 < km₁ + k₂)
    (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) {p₀ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ p₀ γ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let K_M := michaelisConst k₁ km₁ k₂
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * (tqssaError K_M z₀ e₀ (γ s)) ^ 2)
      ((k₁ * ((γ t).2 - nullclinePlus K_M z₀ e₀ (γ t).1) * tqssaError K_M z₀ e₀ (γ t) -
          deriv (nullclineMinus K_M z₀ e₀) (γ t).1 *
            (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1) *
        tqssaError K_M z₀ e₀ (γ t)) (Ici 0) t := by
  intro K_M
  refine (hasDerivWithinAt_half_tqssaError_sq_raw (michaelisConst_pos hk₁ hsum)
    (totalEnzyme_nonneg hz₀ he₀) hsol ht).congr_deriv ?_
  rw [iazaWCField_snd_eq_mul_nullclines hk₁ hkm₁ hk₂ (by linarith) (γ t)]
  change ((k₁ * ((γ t).2 - nullclineMinus K_M z₀ e₀ (γ t).1) *
        ((γ t).2 - nullclinePlus K_M z₀ e₀ (γ t).1) -
      deriv (nullclineMinus K_M z₀ e₀) (γ t).1 *
        (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1) *
    tqssaError K_M z₀ e₀ (γ t)) = _
  rw [tqssaError_apply]; ring

/-- Scalar Young's inequality `M |E| ≤ δ E^2 + M^2 / (4 δ)` for any `0 < δ`. -/
theorem mul_abs_le_sq_add_div {δ : ℝ} (hδ : 0 < δ) (M E : ℝ) :
    M * |E| ≤ δ * E ^ 2 + M ^ 2 / (4 * δ) := by
  have h4δ : 0 < 4 * δ := by positivity
  have hident : δ * E ^ 2 + M ^ 2 / (4 * δ) - M * |E| = (2 * δ * |E| - M) ^ 2 / (4 * δ) := by
    field_simp [h4δ.ne']
    linear_combination 4 * δ ^ 2 * (sq_abs E).symm
  linarith [div_nonneg (sq_nonneg (2 * δ * |E| - M)) h4δ.le]

/-- Phase-plane energy dissipation inequality
`d/dt ((1/2) E_Z^2) ≤ -k₁ φ E_Z^2 + (E_T / (K_M + E_T)) (k₂ λ_Z) |E_Z|` along any trajectory
starting in `Λ*`, deriving forward confinement in `Λ*` internally from positive invariance. -/
theorem half_tqssaError_sq_deriv_le {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hsum : 0 < km₁ + k₂)
    (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) {γ : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (γ 0) γ)
    (hinit : γ 0 ∈ invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let K_M := michaelisConst k₁ km₁ k₂
    (k₁ * ((γ t).2 - nullclinePlus K_M z₀ e₀ (γ t).1) * tqssaError K_M z₀ e₀ (γ t) -
        deriv (nullclineMinus K_M z₀ e₀) (γ t).1 *
          (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1) *
      tqssaError K_M z₀ e₀ (γ t) ≤
    -k₁ * phiParam K_M z₀ e₀ * (tqssaError K_M z₀ e₀ (γ t)) ^ 2 +
      (totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀)) *
        (k₂ * maxComplex K_M z₀ e₀) * |tqssaError K_M z₀ e₀ (γ t)| := by
  intro K_M
  have hKM : 0 < K_M := michaelisConst_pos hk₁ hsum
  have hmem : γ t ∈ invariantRegionLambdaStar K_M z₀ e₀ :=
    ODE.isPositivelyInvariant_iff.mp
      (isPositivelyInvariant_lambdaStar hk₁ hkm₁ hk₂ hz₀ he₀) γ hsol hinit t ht
  set E := tqssaError K_M z₀ e₀ (γ t)
  have hsub := sub_nullclinePlus_le_neg_phiParam hmem
  have hquad : k₁ * ((γ t).2 - nullclinePlus K_M z₀ e₀ (γ t).1) * E ^ 2 ≤
      -k₁ * phiParam K_M z₀ e₀ * E ^ 2 := by
    nlinarith [mul_nonneg hk₁.le (sq_nonneg E)]
  have h12 : |deriv (nullclineMinus K_M z₀ e₀) (γ t).1| *
      |(iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1| ≤
      (totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀)) * (k₂ * maxComplex K_M z₀ e₀) :=
    mul_le_mul (abs_deriv_nullclineMinus_le_lambdaStar hKM hz₀ he₀ hmem)
      (abs_iazaWCField_fst_le_lambdaStar hk₂ hmem) (abs_nonneg _)
      (div_nonneg (totalEnzyme_nonneg hz₀ he₀) (by linarith [totalEnzyme_nonneg hz₀ he₀]))
  have hprod_le : -(deriv (nullclineMinus K_M z₀ e₀) (γ t).1 *
        (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1 * E) ≤
      (totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀)) * (k₂ * maxComplex K_M z₀ e₀) * |E| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right h12 (abs_nonneg E)
  linarith [show (k₁ * ((γ t).2 - nullclinePlus K_M z₀ e₀ (γ t).1) * E -
      deriv (nullclineMinus K_M z₀ e₀) (γ t).1 *
        (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1) * E =
    k₁ * ((γ t).2 - nullclinePlus K_M z₀ e₀ (γ t).1) * E ^ 2 -
      deriv (nullclineMinus K_M z₀ e₀) (γ t).1 *
        (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1 * E by ring]

/-- Affine differential inequality on `E_Z(t)^2` obtained by specializing Young's inequality at
`δ = k₁ φ / 2` along any trajectory starting in `Λ*`. -/
theorem tqssaError_sq_deriv_le {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hsum : 0 < km₁ + k₂)
    (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) {γ : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (γ 0) γ)
    (hinit : γ 0 ∈ invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    let K_M := michaelisConst k₁ km₁ k₂
    let d := 2 * ((k₁ * ((γ t).2 - nullclinePlus K_M z₀ e₀ (γ t).1) *
          tqssaError K_M z₀ e₀ (γ t) -
        deriv (nullclineMinus K_M z₀ e₀) (γ t).1 *
          (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ t)).1) *
      tqssaError K_M z₀ e₀ (γ t))
    HasDerivWithinAt (fun s ↦ (tqssaError K_M z₀ e₀ (γ s)) ^ 2) d (Ici 0) t ∧
      d ≤ -k₁ * phiParam K_M z₀ e₀ * (tqssaError K_M z₀ e₀ (γ t)) ^ 2 +
        ((totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀)) *
          (k₂ * maxComplex K_M z₀ e₀)) ^ 2 / (k₁ * phiParam K_M z₀ e₀) := by
  intro K_M d
  have hφ : 0 < phiParam K_M z₀ e₀ := phiParam_pos (michaelisConst_pos hk₁ hsum) hz₀ he₀
  have hd_half := hasDerivWithinAt_half_tqssaError_sq hk₁ hkm₁ hk₂ hsum hz₀ he₀ hsol ht
  refine ⟨(hd_half.const_mul 2).congr (fun _ _ ↦ by ring) (by ring), ?_⟩
  have hstep1 := half_tqssaError_sq_deriv_le hk₁ hkm₁ hk₂ hsum hz₀ he₀ hsol hinit ht
  set M := (totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀)) * (k₂ * maxComplex K_M z₀ e₀)
  have hyoung := mul_abs_le_sq_add_div (show 0 < k₁ * phiParam K_M z₀ e₀ / 2 by positivity)
    M (tqssaError K_M z₀ e₀ (γ t))
  have htwo_div : 2 * (M ^ 2 / (4 * (k₁ * phiParam K_M z₀ e₀ / 2))) =
      M ^ 2 / (k₁ * phiParam K_M z₀ e₀) := by
    have hne : k₁ * phiParam K_M z₀ e₀ ≠ 0 := (mul_pos hk₁ hφ).ne'
    field_simp [hne]; ring
  dsimp only [d]; linarith

/-! ## 4. Global Grönwall Bound, Proposition 1, Scaled Error, and `limsup` Bound
(`\label{eq:bounds1}`, `\label{prop1}`, `\label{epsL}`) -/

private lemma ratio_eq_epsTotal_mul_maxComplex {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hsum : 0 < km₁ + k₂) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    let K_M := michaelisConst k₁ km₁ k₂
    ((totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀)) * (k₂ * maxComplex K_M z₀ e₀)) ^ 2 /
        (k₁ * phiParam K_M z₀ e₀) / (k₁ * phiParam K_M z₀ e₀) =
      (epsTotal k₁ km₁ k₂ z₀ e₀ * maxComplex K_M z₀ e₀) ^ 2 := by
  intro K_M
  have hKM : 0 < K_M := michaelisConst_pos hk₁ hsum
  have hsum_ne : K_M + totalEnzyme z₀ e₀ ≠ 0 :=
    (by linarith [totalEnzyme_nonneg hz₀ he₀] : 0 < K_M + totalEnzyme z₀ e₀).ne'
  have hφ_ne : phiParam K_M z₀ e₀ ≠ 0 := (phiParam_pos hKM hz₀ he₀).ne'
  have hbase : (totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀)) * (k₂ * maxComplex K_M z₀ e₀) /
      (k₁ * phiParam K_M z₀ e₀) = epsTotal k₁ km₁ k₂ z₀ e₀ * maxComplex K_M z₀ e₀ := by
    rw [epsTotal_def, vanSlykeConst_def]
    change (totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀)) * (k₂ * maxComplex K_M z₀ e₀) /
        (k₁ * phiParam K_M z₀ e₀) =
      (totalEnzyme z₀ e₀ / (K_M + totalEnzyme z₀ e₀)) * (k₂ / k₁ / K_M) *
        (K_M / phiParam K_M z₀ e₀) * maxComplex K_M z₀ e₀
    field_simp [hk₁.ne', hKM.ne', hsum_ne, hφ_ne]
  rw [← hbase]
  have hden_ne : k₁ * phiParam K_M z₀ e₀ ≠ 0 := mul_ne_zero hk₁.ne' hφ_ne
  field_simp [hden_ne]

/-- Sharp Grönwall nullcline-tracking estimate
`E_Z(t)^2 ≤ E_Z(0)^2 e^{-k₁ φ t} + (ε λ_Z)^2 (1 - e^{-k₁ φ t})` on `[0, ∞)` for every global
forward trajectory starting in `Λ*`. -/
theorem gronwall_tqssaError_sq_le {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hsum : 0 < km₁ + k₂)
    (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) {γ : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (γ 0) γ)
    (hinit : γ 0 ∈ invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀)
    {t : ℝ} (ht : 0 ≤ t) :
    (tqssaError (michaelisConst k₁ km₁ k₂) z₀ e₀ (γ t)) ^ 2 ≤
      (tqssaError (michaelisConst k₁ km₁ k₂) z₀ e₀ (γ 0)) ^ 2 *
        Real.exp (-k₁ * phiParam (michaelisConst k₁ km₁ k₂) z₀ e₀ * t) +
      (epsTotal k₁ km₁ k₂ z₀ e₀ * maxComplex (michaelisConst k₁ km₁ k₂) z₀ e₀) ^ 2 *
        (1 - Real.exp (-k₁ * phiParam (michaelisConst k₁ km₁ k₂) z₀ e₀ * t)) := by
  set K_M := michaelisConst k₁ km₁ k₂
  have hμ : 0 < k₁ * phiParam K_M z₀ e₀ :=
    mul_pos hk₁ (phiParam_pos (michaelisConst_pos hk₁ hsum) hz₀ he₀)
  let V : ℝ → ℝ := fun s ↦ (tqssaError K_M z₀ e₀ (γ s)) ^ 2
  let V' : ℝ → ℝ := fun s ↦
    2 * ((k₁ * ((γ s).2 - nullclinePlus K_M z₀ e₀ (γ s).1) * tqssaError K_M z₀ e₀ (γ s) -
        deriv (nullclineMinus K_M z₀ e₀) (γ s).1 *
          (iazaWCField k₁ km₁ k₂ z₀ e₀ (γ s)).1) *
      tqssaError K_M z₀ e₀ (γ s))
  have hstep := fun s (hs : s ∈ Ici (0 : ℝ)) ↦
    tqssaError_sq_deriv_le hk₁ hkm₁ hk₂ hsum hz₀ he₀ hsol hinit hs
  have hgron := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ
    (fun s hs ↦ (hstep s hs).1.continuousWithinAt)
    (fun s hs ↦ (hstep s hs).1.mono (Ici_subset_Ici.mpr hs))
    (fun s hs ↦ by simpa only [V, V', neg_mul] using (hstep s hs).2) ht
  rw [ratio_eq_epsTotal_mul_maxComplex hk₁ hsum hz₀ he₀] at hgron
  have hexp : -(k₁ * phiParam K_M z₀ e₀) * t = -k₁ * phiParam K_M z₀ e₀ * t := by ring
  simpa only [V, hexp] using hgron

/-- Global nullcline-tracking error bound
`E_Z(t)^2 ≤ E_Z(0)^2 e^{-k₁ φ t} + ε^2 λ_Z^2` for every solution starting in `Λ*`. -/
theorem prop1_tqssaError_sq_le {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hsum : 0 < km₁ + k₂)
    (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) {γ : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (γ 0) γ)
    (hinit : γ 0 ∈ invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀)
    {t : ℝ} (ht : 0 ≤ t) :
    (tqssaError (michaelisConst k₁ km₁ k₂) z₀ e₀ (γ t)) ^ 2 ≤
      (tqssaError (michaelisConst k₁ km₁ k₂) z₀ e₀ (γ 0)) ^ 2 *
        Real.exp (-k₁ * phiParam (michaelisConst k₁ km₁ k₂) z₀ e₀ * t) +
      (epsTotal k₁ km₁ k₂ z₀ e₀) ^ 2 *
        (maxComplex (michaelisConst k₁ km₁ k₂) z₀ e₀) ^ 2 := by
  have hgron := gronwall_tqssaError_sq_le hk₁ hkm₁ hk₂ hsum hz₀ he₀ hsol hinit ht
  set A := epsTotal k₁ km₁ k₂ z₀ e₀ * maxComplex (michaelisConst k₁ km₁ k₂) z₀ e₀
  have hA : A ^ 2 = (epsTotal k₁ km₁ k₂ z₀ e₀) ^ 2 *
      (maxComplex (michaelisConst k₁ km₁ k₂) z₀ e₀) ^ 2 := by ring
  nlinarith [sq_nonneg A, Real.exp_pos (-k₁ * phiParam (michaelisConst k₁ km₁ k₂) z₀ e₀ * t)]

/-- Dimensionless `λ_Z`-scaled nullcline-tracking error bound
`(c(t)/λ_Z - h^-(w(t))/λ_Z)^2 ≤ (c(0)/λ_Z - h^-(w(0))/λ_Z)^2 e^{-k₁ φ t} + ε^2` when
`0 < z₀` and `0 < e₀`. -/
theorem scaled_tqssaError_sq_le {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hsum : 0 < km₁ + k₂)
    (hz₀ : 0 < z₀) (he₀ : 0 < e₀) {γ : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (γ 0) γ)
    (hinit : γ 0 ∈ invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀)
    {t : ℝ} (ht : 0 ≤ t) :
    let K_M := michaelisConst k₁ km₁ k₂
    ((γ t).2 / maxComplex K_M z₀ e₀ -
        nullclineMinus K_M z₀ e₀ (γ t).1 / maxComplex K_M z₀ e₀) ^ 2 ≤
      ((γ 0).2 / maxComplex K_M z₀ e₀ -
          nullclineMinus K_M z₀ e₀ (γ 0).1 / maxComplex K_M z₀ e₀) ^ 2 *
        Real.exp (-k₁ * phiParam K_M z₀ e₀ * t) +
      (epsTotal k₁ km₁ k₂ z₀ e₀) ^ 2 := by
  intro K_M
  have hmax_pos : 0 < maxComplex K_M z₀ e₀ :=
    maxComplex_pos (michaelisConst_pos hk₁ hsum).le hz₀ he₀
  have hdiv := div_le_div_of_nonneg_right
    (prop1_tqssaError_sq_le hk₁ hkm₁ hk₂ hsum hz₀.le he₀.le hsol hinit ht)
    (sq_nonneg (maxComplex K_M z₀ e₀))
  have hlhs : ((γ t).2 / maxComplex K_M z₀ e₀ -
      nullclineMinus K_M z₀ e₀ (γ t).1 / maxComplex K_M z₀ e₀) ^ 2 =
      (tqssaError K_M z₀ e₀ (γ t)) ^ 2 / (maxComplex K_M z₀ e₀) ^ 2 := by
    rw [tqssaError_apply]; field_simp [hmax_pos.ne']
  have hrhs : ((tqssaError K_M z₀ e₀ (γ 0)) ^ 2 * Real.exp (-k₁ * phiParam K_M z₀ e₀ * t) +
      (epsTotal k₁ km₁ k₂ z₀ e₀) ^ 2 * (maxComplex K_M z₀ e₀) ^ 2) /
        (maxComplex K_M z₀ e₀) ^ 2 =
      ((γ 0).2 / maxComplex K_M z₀ e₀ -
          nullclineMinus K_M z₀ e₀ (γ 0).1 / maxComplex K_M z₀ e₀) ^ 2 *
        Real.exp (-k₁ * phiParam K_M z₀ e₀ * t) + (epsTotal k₁ km₁ k₂ z₀ e₀) ^ 2 := by
    rw [tqssaError_apply]; field_simp [hmax_pos.ne']
  rwa [hlhs, ← hrhs]

/-- Eventual upper boundedness of `t ↦ E_Z(t)^2` at `+∞` along any trajectory starting in
`Λ*`. -/
theorem isBoundedUnder_tqssaError_sq {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hsum : 0 < km₁ + k₂)
    (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) {γ : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (γ 0) γ)
    (hinit : γ 0 ∈ invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun t : ℝ ↦ (tqssaError (michaelisConst k₁ km₁ k₂) z₀ e₀ (γ t)) ^ 2) := by
  set K_M := michaelisConst k₁ km₁ k₂
  have hφ : 0 < phiParam K_M z₀ e₀ := phiParam_pos (michaelisConst_pos hk₁ hsum) hz₀ he₀
  refine ⟨(tqssaError K_M z₀ e₀ (γ 0)) ^ 2 +
    (epsTotal k₁ km₁ k₂ z₀ e₀) ^ 2 * (maxComplex K_M z₀ e₀) ^ 2, ?_⟩
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hprop := prop1_tqssaError_sq_le hk₁ hkm₁ hk₂ hsum hz₀ he₀ hsol hinit ht
  have hprod_nn : 0 ≤ k₁ * phiParam K_M z₀ e₀ * t := by positivity
  have hexp_le : Real.exp (-k₁ * phiParam K_M z₀ e₀ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [sq_nonneg (tqssaError K_M z₀ e₀ (γ 0))]

/-- Coboundedness of `t ↦ E_Z(t)^2` under `(· ≤ ·)` at `+∞` (guarded via nonnegativity
`0 ≤ E_Z(t)^2`). -/
theorem isCoboundedUnder_tqssaError_sq (K_M z₀ e₀ : ℝ) (γ : ℝ → ℝ × ℝ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ ↦ (tqssaError K_M z₀ e₀ (γ t)) ^ 2) :=
  IsBoundedUnder.isCoboundedUnder_le
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)⟩

/-- Asymptotic limit-supremum nullcline-tracking bound
`limsup_{t → ∞} E_Z(t)^2 ≤ ε^2 λ_Z^2` along any trajectory starting in `Λ*`. -/
theorem limsup_tqssaError_sq_le {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hsum : 0 < km₁ + k₂)
    (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) {γ : ℝ → ℝ × ℝ}
    (hsol : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (γ 0) γ)
    (hinit : γ 0 ∈ invariantRegionLambdaStar (michaelisConst k₁ km₁ k₂) z₀ e₀) :
    limsup (fun t : ℝ ↦ (tqssaError (michaelisConst k₁ km₁ k₂) z₀ e₀ (γ t)) ^ 2) atTop ≤
      (epsTotal k₁ km₁ k₂ z₀ e₀) ^ 2 *
        (maxComplex (michaelisConst k₁ km₁ k₂) z₀ e₀) ^ 2 := by
  set K_M := michaelisConst k₁ km₁ k₂
  have hμ : 0 < k₁ * phiParam K_M z₀ e₀ :=
    mul_pos hk₁ (phiParam_pos (michaelisConst_pos hk₁ hsum) hz₀ he₀)
  let u : ℝ → ℝ := fun t ↦ (tqssaError K_M z₀ e₀ (γ t)) ^ 2
  let B : ℝ := (epsTotal k₁ km₁ k₂ z₀ e₀) ^ 2 * (maxComplex K_M z₀ e₀) ^ 2
  let v : ℝ → ℝ := fun t ↦ u 0 * Real.exp (-k₁ * phiParam K_M z₀ e₀ * t) + B
  have hev : ∀ᶠ t in atTop, u t ≤ v t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact prop1_tqssaError_sq_le hk₁ hkm₁ hk₂ hsum hz₀ he₀ hsol hinit ht
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-k₁ * phiParam K_M z₀ e₀ * t)) atTop (𝓝 0) := by
    refine ODE.tendsto_zero_of_hasDerivWithinAt_mul_neg (c := -k₁ * phiParam K_M z₀ e₀)
      (by linarith) fun t _ ↦ ?_
    exact (((hasDerivAt_id t).const_mul (-k₁ * phiParam K_M z₀ e₀)).exp.congr_deriv
      (by simp; ring)).hasDerivWithinAt
  have hv_tendsto : Tendsto v atTop (𝓝 B) := by
    simpa [v] using (hexp_zero.const_mul (u 0)).add_const B
  exact (limsup_le_limsup hev (isCoboundedUnder_tqssaError_sq K_M z₀ e₀ γ)
    hv_tendsto.isBoundedUnder_le).trans_eq hv_tendsto.limsup_eq

/-! ## 5. Dimensionless Factors `ε₁, ε₂, ε_‡`, TFPV Limits, and Timescale-Ratio Qualifiers
(`\label{epss}`, `\label{table:1}`, `\label{fig44}`, `\label{fig5}`) -/

/-- Unit-interval bounds `0 ≤ ε₁ < 1` for `0 ≤ k₁`, `0 < km₁ + k₂`, `0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem eps1_nonneg_and_lt_one {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 ≤ k₁) (hsum : 0 < km₁ + k₂) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    0 ≤ eps1 k₁ km₁ k₂ z₀ e₀ ∧ eps1 k₁ km₁ k₂ z₀ e₀ < 1 := by
  rw [eps1_def]
  have hnum : 0 ≤ k₁ * totalEnzyme z₀ e₀ := mul_nonneg hk₁ (totalEnzyme_nonneg hz₀ he₀)
  have hden : 0 < km₁ + k₂ + k₁ * totalEnzyme z₀ e₀ := by linarith
  exact ⟨div_nonneg hnum hden.le, (div_lt_one hden).mpr (by linarith)⟩

/-- Strict positivity `0 < ε₁` when `0 < k₁`, `0 < km₁ + k₂`, and `0 < z₀ + e₀`. -/
theorem eps1_pos {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hsum : 0 < km₁ + k₂) (hET : 0 < z₀ + e₀) :
    0 < eps1 k₁ km₁ k₂ z₀ e₀ := by
  rw [eps1_def, totalEnzyme_def]; exact div_pos (mul_pos hk₁ hET) (by nlinarith)

/-- Unit-interval bounds `0 ≤ ε₂ ≤ 1` for `0 ≤ km₁`, `0 ≤ k₂`, and `0 < km₁ + k₂`. -/
theorem eps2_nonneg_and_le_one {km₁ k₂ : ℝ}
    (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hsum : 0 < km₁ + k₂) :
    0 ≤ eps2 km₁ k₂ ∧ eps2 km₁ k₂ ≤ 1 := by
  rw [eps2_def]; exact ⟨div_nonneg hk₂ hsum.le, (div_le_one hsum).mpr (by linarith)⟩

/-- Strict upper bound `ε₂ < 1` whenever `0 < km₁` and `0 ≤ k₂`. -/
theorem eps2_lt_one {km₁ k₂ : ℝ} (hkm₁ : 0 < km₁) (hk₂ : 0 ≤ k₂) : eps2 km₁ k₂ < 1 := by
  rw [eps2_def]; exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Strict positivity `0 < ε₂` whenever `0 ≤ km₁` and `0 < k₂`. -/
theorem eps2_pos {km₁ k₂ : ℝ} (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) : 0 < eps2 km₁ k₂ := by
  rw [eps2_def]; exact div_pos hk₂ (by linarith)

/-- At the irreversible limit `km₁ = 0` with `0 < k₂`, `ε₂ = 1`. -/
theorem eps2_zero_left {k₂ : ℝ} (hk₂ : 0 < k₂) : eps2 0 k₂ = 1 := by
  rw [eps2_def, zero_add, div_self hk₂.ne']

/-- Quotient representation `ε_‡ = K_M / φ`. -/
theorem epsDagger_eq_michaelisConst_div_phiParam (k₁ km₁ k₂ z₀ e₀ : ℝ) :
    epsDagger k₁ km₁ k₂ z₀ e₀ =
      michaelisConst k₁ km₁ k₂ / phiParam (michaelisConst k₁ km₁ k₂) z₀ e₀ := by
  rw [epsDagger_def, michaelisConst_def, div_div, mul_comm]

/-- Unit-interval bounds `0 < ε_‡ ≤ 1` for `0 < k₁`, `0 < km₁ + k₂`, `0 ≤ z₀`, and `0 ≤ e₀`. -/
theorem epsDagger_pos_and_le_one {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hsum : 0 < km₁ + k₂) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    0 < epsDagger k₁ km₁ k₂ z₀ e₀ ∧ epsDagger k₁ km₁ k₂ z₀ e₀ ≤ 1 := by
  rw [epsDagger_eq_michaelisConst_div_phiParam]
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hsum
  have hφ_pos : 0 < phiParam (michaelisConst k₁ km₁ k₂) z₀ e₀ := phiParam_pos hKM hz₀ he₀
  exact ⟨div_pos hKM hφ_pos, (div_le_one hφ_pos).mpr (le_phiParam hKM.le hz₀ he₀)⟩

/-- Strict upper bound `ε_‡ < 1` whenever `0 < k₁`, `0 < km₁ + k₂`, and `0 < z₀ + e₀`. -/
theorem epsDagger_lt_one {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hsum : 0 < km₁ + k₂) (hET : 0 < z₀ + e₀) :
    epsDagger k₁ km₁ k₂ z₀ e₀ < 1 := by
  rw [epsDagger_eq_michaelisConst_div_phiParam]
  have hKM : 0 < michaelisConst k₁ km₁ k₂ := michaelisConst_pos hk₁ hsum
  have hlt := lt_phiParam hKM (by rwa [totalEnzyme_def] : 0 < totalEnzyme z₀ e₀)
  exact (div_lt_one (hKM.trans hlt)).mpr hlt

/-- Monotone dominance and unit-interval bounds on the composite perturbation parameter
`ε = ε₁ ε₂ ε_‡`: `0 ≤ ε`, `ε ≤ ε₁`, `ε ≤ ε₂`, `ε ≤ ε_‡`, and `ε < 1` (hence `ε ≤ 1`). -/
theorem epsTotal_bounds {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 ≤ k₂) (hsum : 0 < km₁ + k₂)
    (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀) :
    0 ≤ epsTotal k₁ km₁ k₂ z₀ e₀ ∧
      epsTotal k₁ km₁ k₂ z₀ e₀ ≤ eps1 k₁ km₁ k₂ z₀ e₀ ∧
      epsTotal k₁ km₁ k₂ z₀ e₀ ≤ eps2 km₁ k₂ ∧
      epsTotal k₁ km₁ k₂ z₀ e₀ ≤ epsDagger k₁ km₁ k₂ z₀ e₀ ∧
      epsTotal k₁ km₁ k₂ z₀ e₀ < 1 ∧
      epsTotal k₁ km₁ k₂ z₀ e₀ ≤ 1 := by
  obtain ⟨h1_nn, h1_lt⟩ := eps1_nonneg_and_lt_one hk₁.le hsum hz₀ he₀
  obtain ⟨h2_nn, h2_le⟩ := eps2_nonneg_and_le_one hkm₁ hk₂ hsum
  obtain ⟨h3_pos, h3_le⟩ := epsDagger_pos_and_le_one hk₁ hsum hz₀ he₀
  rw [epsTotal_eq_mul hk₁.ne']
  have h23_le : eps2 km₁ k₂ * epsDagger k₁ km₁ k₂ z₀ e₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_left h3_le h2_nn).trans (by linarith)
  have h13_le : eps1 k₁ km₁ k₂ z₀ e₀ * epsDagger k₁ km₁ k₂ z₀ e₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_left h3_le h1_nn).trans (by linarith)
  have h12_le : eps1 k₁ km₁ k₂ z₀ e₀ * eps2 km₁ k₂ ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2_le h1_nn).trans (by linarith)
  have hle1 : eps1 k₁ km₁ k₂ z₀ e₀ * eps2 km₁ k₂ * epsDagger k₁ km₁ k₂ z₀ e₀ ≤
      eps1 k₁ km₁ k₂ z₀ e₀ := by nlinarith
  have hle2 : eps1 k₁ km₁ k₂ z₀ e₀ * eps2 km₁ k₂ * epsDagger k₁ km₁ k₂ z₀ e₀ ≤
      eps2 km₁ k₂ := by nlinarith
  have hle3 : eps1 k₁ km₁ k₂ z₀ e₀ * eps2 km₁ k₂ * epsDagger k₁ km₁ k₂ z₀ e₀ ≤
      epsDagger k₁ km₁ k₂ z₀ e₀ := by nlinarith
  exact ⟨by positivity, hle1, hle2, hle3, hle1.trans_lt h1_lt, (hle1.trans_lt h1_lt).le⟩

/-- Strict positivity `0 < ε` when `0 < k₁`, `0 ≤ km₁`, `0 < k₂`, `0 ≤ z₀`, `0 ≤ e₀`, and
`0 < z₀ + e₀`. -/
theorem epsTotal_pos {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hkm₁ : 0 ≤ km₁) (hk₂ : 0 < k₂) (hz₀ : 0 ≤ z₀) (he₀ : 0 ≤ e₀)
    (hET : 0 < z₀ + e₀) :
    0 < epsTotal k₁ km₁ k₂ z₀ e₀ := by
  have hsum : 0 < km₁ + k₂ := add_pos_of_nonneg_of_pos hkm₁ hk₂
  rw [epsTotal_eq_mul hk₁.ne']
  exact mul_pos (mul_pos (eps1_pos hk₁ hsum hET) (eps2_pos hkm₁ hk₂))
    (epsDagger_pos_and_le_one hk₁ hsum hz₀ he₀).1

/-- Exact vanishing of `ε₁` at the small-`k₁` Tikhonov--Fenichel parameter value `k₁ = 0`. -/
@[simp, grind =] theorem eps1_zero_left (km₁ k₂ z₀ e₀ : ℝ) :
    eps1 0 km₁ k₂ z₀ e₀ = 0 := by rw [eps1_def, zero_mul, zero_div]

/-- Exact vanishing of `ε₂` at the small-`k₂` Tikhonov--Fenichel parameter value `k₂ = 0`. -/
@[simp, grind =] theorem eps2_zero_right (km₁ : ℝ) :
    eps2 km₁ 0 = 0 := by rw [eps2_def, zero_div]

/-- Right-hand limit `lim_{k₁ → 0⁺} ε₁ = 0` whenever `0 < km₁ + k₂`. -/
theorem tendsto_eps1_nhdsGT_zero {km₁ k₂ : ℝ} (hsum : 0 < km₁ + k₂) (z₀ e₀ : ℝ) :
    Tendsto (fun k₁ ↦ eps1 k₁ km₁ k₂ z₀ e₀) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun k₁ : ℝ ↦
      k₁ * totalEnzyme z₀ e₀ / (km₁ + k₂ + k₁ * totalEnzyme z₀ e₀)) 0 :=
    (continuousAt_id.mul continuousAt_const).div
      (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by simp [hsum.ne'])
  rw [show (fun k₁ ↦ eps1 k₁ km₁ k₂ z₀ e₀) =
      fun k₁ ↦ k₁ * totalEnzyme z₀ e₀ / (km₁ + k₂ + k₁ * totalEnzyme z₀ e₀) from
      funext fun k₁ ↦ eps1_def k₁ km₁ k₂ z₀ e₀]
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand limit `lim_{k₂ → 0⁺} ε₂ = 0` whenever `0 < km₁`. -/
theorem tendsto_eps2_nhdsGT_zero {km₁ : ℝ} (hkm₁ : 0 < km₁) :
    Tendsto (fun k₂ ↦ eps2 km₁ k₂) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun k₂ : ℝ ↦ k₂ / (km₁ + k₂)) 0 :=
    continuousAt_id.div (continuousAt_const.add continuousAt_id) (by simp [hkm₁.ne'])
  rw [show (fun k₂ ↦ eps2 km₁ k₂) = fun k₂ ↦ k₂ / (km₁ + k₂) from funext (eps2_def km₁)]
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Right-hand center-manifold limit `lim_{E_T → 0⁺} k₁ E_T / (km₁ + k₂ + k₁ E_T) = 0`
whenever `0 < km₁ + k₂`. -/
theorem tendsto_eps1_totalEnzyme_nhdsGT_zero (k₁ : ℝ) {km₁ k₂ : ℝ} (hsum : 0 < km₁ + k₂) :
    Tendsto (fun E_T : ℝ ↦ k₁ * E_T / (km₁ + k₂ + k₁ * E_T)) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun E_T : ℝ ↦ k₁ * E_T / (km₁ + k₂ + k₁ * E_T)) 0 :=
    (continuousAt_const.mul continuousAt_id).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by simp [hsum.ne'])
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Unbounded timescale-ratio qualifier `k₁ E_T / (km₁ + k₂)` for the standard QSS reduction. -/
noncomputable def table1QualifierSQSSA (k₁ km₁ k₂ z₀ e₀ : ℝ) : ℝ :=
  k₁ * totalEnzyme z₀ e₀ / (km₁ + k₂)

@[grind =] theorem table1QualifierSQSSA_def (k₁ km₁ k₂ z₀ e₀ : ℝ) :
    table1QualifierSQSSA k₁ km₁ k₂ z₀ e₀ = k₁ * totalEnzyme z₀ e₀ / (km₁ + k₂) := Eq.refl _

/-- Unbounded timescale-ratio qualifier `ε̃ = √((km₁ + k₂) / (k₁ E_T))` for the reverse QSS
reduction. -/
noncomputable def table1QualifierRQSSA (k₁ km₁ k₂ z₀ e₀ : ℝ) : ℝ :=
  Real.sqrt ((km₁ + k₂) / (k₁ * totalEnzyme z₀ e₀))

@[grind =] theorem table1QualifierRQSSA_def (k₁ km₁ k₂ z₀ e₀ : ℝ) :
    table1QualifierRQSSA k₁ km₁ k₂ z₀ e₀ =
      Real.sqrt ((km₁ + k₂) / (k₁ * totalEnzyme z₀ e₀)) := Eq.refl _

/-- Unbounded timescale-ratio qualifier `k₂ / km₁` for the total QSS reduction. -/
noncomputable def table1QualifierTQSSA (km₁ k₂ : ℝ) : ℝ := k₂ / km₁

@[grind =] theorem table1QualifierTQSSA_def (km₁ k₂ : ℝ) :
    table1QualifierTQSSA km₁ k₂ = k₂ / km₁ := Eq.refl _

/-- Exact rational bridge `ε₁ = r₁ / (1 + r₁)` for `r₁ = table1QualifierSQSSA` (`0 < km₁ + k₂`,
`0 ≤ k₁ E_T`). -/
theorem eps1_eq_table1QualifierSQSSA_div {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hsum : 0 < km₁ + k₂) (hprod : 0 ≤ k₁ * totalEnzyme z₀ e₀) :
    eps1 k₁ km₁ k₂ z₀ e₀ =
      table1QualifierSQSSA k₁ km₁ k₂ z₀ e₀ / (1 + table1QualifierSQSSA k₁ km₁ k₂ z₀ e₀) := by
  rw [eps1_def, table1QualifierSQSSA_def]
  have hden : km₁ + k₂ + k₁ * totalEnzyme z₀ e₀ ≠ 0 :=
    (by linarith : 0 < km₁ + k₂ + k₁ * totalEnzyme z₀ e₀).ne'
  have h1 : 1 + k₁ * totalEnzyme z₀ e₀ / (km₁ + k₂) ≠ 0 :=
    (by linarith [div_nonneg hprod hsum.le] : 0 < 1 + k₁ * totalEnzyme z₀ e₀ / (km₁ + k₂)).ne'
  field_simp [hsum.ne', hden, h1]

/-- Dominance `ε₁ ≤ table1QualifierSQSSA` whenever `0 < km₁ + k₂` and `0 ≤ k₁ E_T`. -/
theorem eps1_le_table1QualifierSQSSA {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hsum : 0 < km₁ + k₂) (hprod : 0 ≤ k₁ * totalEnzyme z₀ e₀) :
    eps1 k₁ km₁ k₂ z₀ e₀ ≤ table1QualifierSQSSA k₁ km₁ k₂ z₀ e₀ := by
  rw [eps1_eq_table1QualifierSQSSA_div hsum hprod]
  have hr : 0 ≤ table1QualifierSQSSA k₁ km₁ k₂ z₀ e₀ := by
    rw [table1QualifierSQSSA_def]; exact div_nonneg hprod hsum.le
  exact div_le_self hr (by linarith)

/-- Exact rational bridge `ε₂ = r₂ / (1 + r₂)` for `r₂ = table1QualifierTQSSA` (`0 < km₁`,
`0 ≤ k₂`). -/
theorem eps2_eq_table1QualifierTQSSA_div {km₁ k₂ : ℝ} (hkm₁ : 0 < km₁) (hk₂ : 0 ≤ k₂) :
    eps2 km₁ k₂ = table1QualifierTQSSA km₁ k₂ / (1 + table1QualifierTQSSA km₁ k₂) := by
  rw [eps2_def, table1QualifierTQSSA_def]
  have hsum : km₁ + k₂ ≠ 0 := (by linarith : 0 < km₁ + k₂).ne'
  have h1 : 1 + k₂ / km₁ ≠ 0 := (by linarith [div_nonneg hk₂ hkm₁.le] : 0 < 1 + k₂ / km₁).ne'
  field_simp [hkm₁.ne', hsum, h1]

/-- Dominance `ε₂ ≤ table1QualifierTQSSA` whenever `0 < km₁` and `0 ≤ k₂`. -/
theorem eps2_le_table1QualifierTQSSA {km₁ k₂ : ℝ} (hkm₁ : 0 < km₁) (hk₂ : 0 ≤ k₂) :
    eps2 km₁ k₂ ≤ table1QualifierTQSSA km₁ k₂ := by
  rw [eps2_eq_table1QualifierTQSSA_div hkm₁ hk₂]
  have hr : 0 ≤ table1QualifierTQSSA km₁ k₂ := by
    rw [table1QualifierTQSSA_def]; exact div_nonneg hk₂ hkm₁.le
  exact div_le_self hr (by linarith)

/-- Radical dominance `ε_‡ ≤ ε̃ / √2` comparing `epsDagger` with `table1QualifierRQSSA` whenever
`0 < k₁`, `0 ≤ km₁ + k₂`, and `0 < z₀ + e₀` (`φ ≥ γ ≥ √(2 E_T K_M)`). -/
theorem epsDagger_le_table1QualifierRQSSA_div_sqrt_two {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hsum : 0 ≤ km₁ + k₂) (hET : 0 < z₀ + e₀) :
    epsDagger k₁ km₁ k₂ z₀ e₀ ≤ table1QualifierRQSSA k₁ km₁ k₂ z₀ e₀ / Real.sqrt 2 := by
  have hET' : 0 < totalEnzyme z₀ e₀ := by rwa [totalEnzyme_def]
  rcases hsum.eq_or_lt with hsum0 | hsum_pos
  · rw [epsDagger_def, table1QualifierRQSSA_def, ← hsum0, zero_div, zero_div, Real.sqrt_zero,
      zero_div]
  · rw [epsDagger_eq_michaelisConst_div_phiParam, table1QualifierRQSSA_def]
    set K_M := michaelisConst k₁ km₁ k₂ with hKM_def
    have hKM : 0 < K_M := michaelisConst_pos hk₁ hsum_pos
    have hrad_pos : 0 < 2 * totalEnzyme z₀ e₀ * K_M := by positivity
    have hsqrt_le_φ : Real.sqrt (2 * totalEnzyme z₀ e₀ * K_M) ≤ phiParam K_M z₀ e₀ :=
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg K_M])).trans
        ((gammaParam_def K_M z₀ e₀).symm.trans_le (gammaParam_le_phiParam K_M z₀ e₀))
    have hstep1 := div_le_div_of_nonneg_left hKM.le (Real.sqrt_pos.mpr hrad_pos) hsqrt_le_φ
    have hsq_eq : (K_M / Real.sqrt (2 * totalEnzyme z₀ e₀ * K_M)) ^ 2 =
        (Real.sqrt ((km₁ + k₂) / (k₁ * totalEnzyme z₀ e₀)) / Real.sqrt 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hrad_pos.le,
        Real.sq_sqrt (div_nonneg hsum_pos.le (by positivity)),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hKM_def, michaelisConst_def]
      field_simp [hk₁.ne', hET'.ne', hsum_pos.ne']
    have hlhs_nn : 0 ≤ K_M / Real.sqrt (2 * totalEnzyme z₀ e₀ * K_M) := by positivity
    have hrhs_nn : 0 ≤ Real.sqrt ((km₁ + k₂) / (k₁ * totalEnzyme z₀ e₀)) / Real.sqrt 2 := by
      positivity
    refine hstep1.trans_eq ?_
    nlinarith [sq_nonneg (K_M / Real.sqrt (2 * totalEnzyme z₀ e₀ * K_M) -
      Real.sqrt ((km₁ + k₂) / (k₁ * totalEnzyme z₀ e₀)) / Real.sqrt 2)]

/-- Direct comparison `ε_‡ ≤ ε̃` between `epsDagger` and `table1QualifierRQSSA`. -/
theorem epsDagger_le_table1QualifierRQSSA {k₁ km₁ k₂ z₀ e₀ : ℝ}
    (hk₁ : 0 < k₁) (hsum : 0 ≤ km₁ + k₂) (hET : 0 < z₀ + e₀) :
    epsDagger k₁ km₁ k₂ z₀ e₀ ≤ table1QualifierRQSSA k₁ km₁ k₂ z₀ e₀ := by
  refine (epsDagger_le_table1QualifierRQSSA_div_sqrt_two hk₁ hsum hET).trans ?_
  have hr_nn : 0 ≤ table1QualifierRQSSA k₁ km₁ k₂ z₀ e₀ := by
    rw [table1QualifierRQSSA_def]; exact Real.sqrt_nonneg _
  exact div_le_self hr_nn ((Real.sqrt_one).symm.trans_le (Real.sqrt_le_sqrt (by norm_num)))

/-! ## 6. Intended-Domain Joint Non-Vacuity Verification -/

/-- Joint intended-domain non-vacuity verification in the `z₀ < e₀` small-`ε₁` regime
(`e₀ = 9`, `z₀ = 1`, `k₁ = 2`, `km₁ = 500`, `k₂ = 500`, initial state `(0, 0) ∈ Λ*`). -/
theorem prop1_nonvacuous_fig4 :
    let k₁ : ℝ := 2; let km₁ : ℝ := 500; let k₂ : ℝ := 500; let z₀ : ℝ := 1; let e₀ : ℝ := 9
    let K_M := michaelisConst k₁ km₁ k₂
    0 < maxComplex K_M z₀ e₀ ∧ 0 < epsTotal k₁ km₁ k₂ z₀ e₀ ∧
      epsTotal k₁ km₁ k₂ z₀ e₀ < 1 / 100 ∧ epsTotal k₁ km₁ k₂ z₀ e₀ < 1 / 10 ∧
      ∃ γ : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (0, 0) γ ∧
        γ 0 ∈ invariantRegionLambdaStar K_M z₀ e₀ ∧ iazaWCField k₁ km₁ k₂ z₀ e₀ (γ 0) ≠ 0 ∧
        (∀ t ≥ 0, (tqssaError K_M z₀ e₀ (γ t)) ^ 2 ≤
          (tqssaError K_M z₀ e₀ (γ 0)) ^ 2 * Real.exp (-k₁ * phiParam K_M z₀ e₀ * t) +
            (epsTotal k₁ km₁ k₂ z₀ e₀) ^ 2 * (maxComplex K_M z₀ e₀) ^ 2) ∧
        limsup (fun t : ℝ ↦ (tqssaError K_M z₀ e₀ (γ t)) ^ 2) atTop ≤
          (epsTotal k₁ km₁ k₂ z₀ e₀) ^ 2 * (maxComplex K_M z₀ e₀) ^ 2 := by
  intro k₁ km₁ k₂ z₀ e₀ K_M
  have hk₁ : 0 < k₁ := by norm_num [k₁]
  have hkm₁ : 0 ≤ km₁ := by norm_num [km₁]
  have hk₂ : 0 < k₂ := by norm_num [k₂]
  have hsum : 0 < km₁ + k₂ := by norm_num [km₁, k₂]
  have hz₀ : 0 < z₀ := by norm_num [z₀]
  have he₀ : 0 < e₀ := by norm_num [e₀]
  have hKM : 0 < K_M := michaelisConst_pos hk₁ hsum
  have heps : epsTotal k₁ km₁ k₂ z₀ e₀ < 1 / 100 := by
    have hdagg := (epsDagger_pos_and_le_one hk₁ hsum hz₀.le he₀.le).2
    have h12 : eps1 k₁ km₁ k₂ z₀ e₀ * eps2 km₁ k₂ = 1 / 102 := by
      rw [eps1_def, eps2_def, totalEnzyme_def]; norm_num [k₁, km₁, k₂, z₀, e₀]
    rw [epsTotal_eq_mul hk₁.ne', h12]
    linarith [mul_le_mul_of_nonneg_left hdagg (by norm_num : (0 : ℝ) ≤ 1 / 102)]
  obtain ⟨γ, hsol, -, -⟩ := existsUnique_globalForwardODESol_lambdaStar hk₁ hkm₁ hk₂.le hz₀.le
    he₀.le (zero_mem_invariantRegionLambdaStar hKM.le hz₀.le he₀.le)
  have hsol' : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (γ 0) γ := by
    rwa [hsol.apply_zero]
  have hinit : γ 0 ∈ invariantRegionLambdaStar K_M z₀ e₀ := by
    rw [hsol.apply_zero]; exact zero_mem_invariantRegionLambdaStar hKM.le hz₀.le he₀.le
  have hne0 : iazaWCField k₁ km₁ k₂ z₀ e₀ (γ 0) ≠ 0 := by
    rw [hsol.apply_zero, iazaWCField_apply]
    intro h0; have hsnd := congrArg Prod.snd h0; norm_num [k₁, km₁, k₂, z₀, e₀] at hsnd
  exact ⟨maxComplex_pos hKM.le hz₀ he₀,
    epsTotal_pos hk₁ hkm₁ hk₂ hz₀.le he₀.le (by norm_num [z₀, e₀]), heps, by linarith,
    γ, hsol, hinit, hne0,
    fun _ ht ↦ prop1_tqssaError_sq_le hk₁ hkm₁ hk₂.le hsum hz₀.le he₀.le hsol' hinit ht,
    limsup_tqssaError_sq_le hk₁ hkm₁ hk₂.le hsum hz₀.le he₀.le hsol' hinit⟩

/-- Joint intended-domain non-vacuity verification in the `e₀ ≤ z₀` small-`ε₂` regime
(`e₀ = 1`, `z₀ = 9`, `k₁ = 1`, `km₁ = 5`, `k₂ = 1 / 100`, initial state `(0, 0) ∈ Λ*`). -/
theorem prop1_nonvacuous_fig5 :
    let k₁ : ℝ := 1; let km₁ : ℝ := 5; let k₂ : ℝ := 1 / 100; let z₀ : ℝ := 9; let e₀ : ℝ := 1
    let K_M := michaelisConst k₁ km₁ k₂
    e₀ ≤ z₀ ∧ 0 < maxComplex K_M z₀ e₀ ∧ 0 < epsTotal k₁ km₁ k₂ z₀ e₀ ∧
      epsTotal k₁ km₁ k₂ z₀ e₀ < 1 / 100 ∧ epsTotal k₁ km₁ k₂ z₀ e₀ < 1 / 10 ∧
      ∃ γ : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (0, 0) γ ∧
        γ 0 ∈ invariantRegionLambdaStar K_M z₀ e₀ ∧ iazaWCField k₁ km₁ k₂ z₀ e₀ (γ 0) ≠ 0 ∧
        ∀ t ≥ 0, (tqssaError K_M z₀ e₀ (γ t)) ^ 2 ≤
          (tqssaError K_M z₀ e₀ (γ 0)) ^ 2 * Real.exp (-k₁ * phiParam K_M z₀ e₀ * t) +
            (epsTotal k₁ km₁ k₂ z₀ e₀) ^ 2 * (maxComplex K_M z₀ e₀) ^ 2 := by
  intro k₁ km₁ k₂ z₀ e₀ K_M
  have hk₁ : 0 < k₁ := by norm_num [k₁]
  have hkm₁ : 0 ≤ km₁ := by norm_num [km₁]
  have hk₂ : 0 < k₂ := by norm_num [k₂]
  have hsum : 0 < km₁ + k₂ := by norm_num [km₁, k₂]
  have hz₀ : 0 < z₀ := by norm_num [z₀]
  have he₀ : 0 < e₀ := by norm_num [e₀]
  have hKM : 0 < K_M := michaelisConst_pos hk₁ hsum
  have heps : epsTotal k₁ km₁ k₂ z₀ e₀ < 1 / 100 := by
    have hbds := epsTotal_bounds hk₁ hkm₁ hk₂.le hsum hz₀.le he₀.le
    have he2 : eps2 km₁ k₂ = 1 / 501 := by rw [eps2_def]; norm_num [km₁, k₂]
    linarith [hbds.2.2.1]
  obtain ⟨γ, hsol, -, -⟩ := existsUnique_globalForwardODESol_lambdaStar hk₁ hkm₁ hk₂.le hz₀.le
    he₀.le (zero_mem_invariantRegionLambdaStar hKM.le hz₀.le he₀.le)
  have hsol' : ODE.IsGlobalForwardODESol (iazaWCField k₁ km₁ k₂ z₀ e₀) univ (γ 0) γ := by
    rwa [hsol.apply_zero]
  have hinit : γ 0 ∈ invariantRegionLambdaStar K_M z₀ e₀ := by
    rw [hsol.apply_zero]; exact zero_mem_invariantRegionLambdaStar hKM.le hz₀.le he₀.le
  have hne0 : iazaWCField k₁ km₁ k₂ z₀ e₀ (γ 0) ≠ 0 := by
    rw [hsol.apply_zero, iazaWCField_apply]
    intro h0; have hsnd := congrArg Prod.snd h0; norm_num [k₁, km₁, k₂, z₀, e₀] at hsnd
  exact ⟨by norm_num [z₀, e₀], maxComplex_pos hKM.le hz₀ he₀,
    epsTotal_pos hk₁ hkm₁ hk₂ hz₀.le he₀.le (by norm_num [z₀, e₀]), heps, by linarith,
    γ, hsol, hinit, hne0,
    fun _ ht ↦ prop1_tqssaError_sq_le hk₁ hkm₁ hk₂.le hsum hz₀.le he₀.le hsol' hinit ht⟩

end Papers.arxiv_2109_03957
