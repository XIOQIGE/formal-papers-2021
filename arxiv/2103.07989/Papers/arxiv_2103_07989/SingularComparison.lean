module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07989.Heteroclinic
public import Papers.arxiv_2103_07989.NodeRegime

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Singular Phase-Plane Comparison at `E_* = (0, 1)` on `[ε, i₀]`

Formalization of the singular phase-plane comparison estimate on `[ε, i₀]` from Appendix 6.4
(lines 1259–1300) of Dmitrii Rachinskii and Samiha Rouf (`arXiv:2103.07989v1`), under standard
Lean axioms:

- `sirPhaseSlope`, `singularCompCoeffA`, `singularCompTermB`, `sirPhaseSlope_sub_eq`,
  `singularCompCoeffA_neg`, `abs_singularCompTermB_le`: exact difference equation
  `dS_C/dI - dS_Γ/dI = a(I) ΔS + b(I)` with negative contraction `a(I) < 0` on `(0, i₀]` and
  corrected inhomogeneous bound `|b(I)| ≤ |R_C - R_Γ| / (I * (R_{int} s₀ - 1)^2)`.
- `exists_counterexample_printed_singular_b`: explicit Preisach-envelope witness disproving the
  printed displayed formula for `b(I)` (line 1277, missing `(R_C S_C - 1)(R_Γ S_Γ - 1)`) and the
  displayed bound `|b(I)| ≤ |R_C - R_Γ| / I` in `d|ΔS|/dI` (line 1281).
- `upperEnvelopeState_L1_diff_le_of_monotoneOn`,
  `abs_preisachOp_sub_upperEnvelopeR0_le_of_monotoneOn`: along any monotone rising prefix on
  `[0, t']`, `∫_Π |r(t, α) - r̂⁰(I(t), α)| dα ≤ I(0)` and `|R₀(t) - R̂⁰(I(t))| ≤ L_q I(0)`.
- `heteroclinicAnchorPoint`, `preisach_singular_comparison_at_i0`,
  `preisach_singular_comparison_uniform`: uniform convergence of coupled SIR–Preisach trajectories
  from `initialNearInfectionFreeSet ε` to `(i₀, s_*, r̂⁰(i₀))` in `ℝ² × L¹(Π)` at `I = i₀`.

## Formalization notes

- Appendix 6.4, lines 1277 & 1281: the unlabelled displayed equation for `b(I)` (line 1277) omits
  the denominator `(R^C_0 S_C - 1)(R^Γ_0 S^0_Γ - 1)`, and the displayed bound
  `|b(I)| ≤ |R^C_0 - R^Γ_0| / I` in the unlabelled `d|ΔS|/dI` inequality (line 1281) fails in
  general (`exists_counterexample_printed_singular_b`). Proved with the corrected
  `(R_{int} s₀ - 1)^2` and `(R_{nat} - R_{int}) sup_Π q` factors in
  `preisach_singular_comparison_at_i0`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2103_07989

/-! ### 1. Exact Singular Comparison Algebra and Line 1277/1281 Erratum Witness -/

/-- General SIR phase-plane slope `(-R S I + (1 - S) ρ) / (I (R S - 1))`. -/
noncomputable def sirPhaseSlope (ρ R I S : ℝ) : ℝ :=
  (-R * S * I + (1 - S) * ρ) / (I * (R * S - 1))

theorem sirPhaseSlope_def (ρ R I S : ℝ) :
    sirPhaseSlope ρ R I S = (-R * S * I + (1 - S) * ρ) / (I * (R * S - 1)) := by rfl

theorem sirPhaseSlope_upperEnvelopeR0 (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (I S : ℝ) :
    sirPhaseSlope ρ (upperEnvelopeR0 Rnat Rint q I) I S =
      envelopePhaseSlope Rnat Rint ρ q I S := by
  rw [sirPhaseSlope_def, envelopePhaseSlope_def]

/-- Exact contraction coefficient `a(I)` in `d(S₁ - S₂)/dI = a(I)(S₁ - S₂) + b(I)`
(Appendix 6.4, line 1273). -/
noncomputable def singularCompCoeffA (ρ R₁ R₂ I S₁ S₂ : ℝ) : ℝ :=
  -ρ / (I * (R₁ * S₁ - 1) * (R₂ * S₂ - 1)) *
    (R₂ * S₂ - 1 + R₁ * (1 - S₂) - R₁ * I / ρ)

theorem singularCompCoeffA_def (ρ R₁ R₂ I S₁ S₂ : ℝ) :
    singularCompCoeffA ρ R₁ R₂ I S₁ S₂ =
      -ρ / (I * (R₁ * S₁ - 1) * (R₂ * S₂ - 1)) *
        (R₂ * S₂ - 1 + R₁ * (1 - S₂) - R₁ * I / ρ) := by rfl

/-- Exact inhomogeneous forcing term `b(I)` in `d(S₁ - S₂)/dI = a(I)(S₁ - S₂) + b(I)`
(correcting line 1277 by restoring `(R₁ S₁ - 1)(R₂ S₂ - 1)`). -/
noncomputable def singularCompTermB (ρ R₁ R₂ I S₁ S₂ : ℝ) : ℝ :=
  S₂ * (R₁ - R₂) * (1 - (1 - S₂) * ρ / I) / ((R₁ * S₁ - 1) * (R₂ * S₂ - 1))

theorem singularCompTermB_def (ρ R₁ R₂ I S₁ S₂ : ℝ) :
    singularCompTermB ρ R₁ R₂ I S₁ S₂ =
      S₂ * (R₁ - R₂) * (1 - (1 - S₂) * ρ / I) / ((R₁ * S₁ - 1) * (R₂ * S₂ - 1)) := by rfl

/-- Exact algebraic slope-difference identity `dS₁/dI - dS₂/dI = a(I)(S₁ - S₂) + b(I)`. -/
theorem sirPhaseSlope_sub_eq (ρ R₁ R₂ I S₁ S₂ : ℝ) (hI : I ≠ 0) (hρ : ρ ≠ 0)
    (hS₁ : R₁ * S₁ - 1 ≠ 0) (hS₂ : R₂ * S₂ - 1 ≠ 0) :
    sirPhaseSlope ρ R₁ I S₁ - sirPhaseSlope ρ R₂ I S₂ =
      singularCompCoeffA ρ R₁ R₂ I S₁ S₂ * (S₁ - S₂) +
        singularCompTermB ρ R₁ R₂ I S₁ S₂ := by
  rw [sirPhaseSlope_def, sirPhaseSlope_def, singularCompCoeffA_def, singularCompTermB_def]
  field_simp [hI, hρ, hS₁, hS₂]
  ring

/-- Sign property `singularCompCoeffA < 0` on `(0, i₀]` when `s₀ ≤ S₁, S₂ ≤ 1` and
`Rint ≤ R₁ ≤ Rnat`, `Rint ≤ R₂` (`\label{bb3}`). -/
theorem singularCompCoeffA_neg {Rnat Rint ρ R₁ R₂ I S₁ S₂ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hR₁_lo : Rint ≤ R₁) (hR₁_hi : R₁ ≤ Rnat) (hR₂_lo : Rint ≤ R₂)
    (hI : I ∈ Ioc 0 (heteroclinicI0 Rnat Rint ρ))
    (hS₁ : heteroclinicS0 Rint ≤ S₁) (hS₂_lo : heteroclinicS0 Rint ≤ S₂) (hS₂_hi : S₂ ≤ 1) :
    singularCompCoeffA ρ R₁ R₂ I S₁ S₂ < 0 := by
  obtain ⟨hs0l, _, hRs_gt, _, _, _, _, _, hi0⟩ := heteroclinicParams_bounds hRint hR hρ
  set s₀ := heteroclinicS0 Rint
  have hs0_pos : 0 < s₀ := (div_pos zero_lt_one (by linarith)).trans hs0l
  have hden₁ : Rint * s₀ - 1 ≤ R₁ * S₁ - 1 := by
    nlinarith [mul_le_mul hR₁_lo hS₁ hs0_pos.le (by linarith)]
  have hden₂ : Rint * s₀ - 1 ≤ R₂ * S₂ - 1 := by
    nlinarith [mul_le_mul hR₂_lo hS₂_lo hs0_pos.le (by linarith)]
  have hRI : R₁ * I < (Rint * s₀ - 1) * ρ := by
    have h1 := mul_le_mul hR₁_hi hI.2 hI.1.le (by linarith)
    have h2 : Rnat * heteroclinicI0 Rnat Rint ρ < (Rint * s₀ - 1) * ρ := by
      rwa [← lt_div_iff₀' (by linarith : 0 < Rnat)]
    exact h1.trans_lt h2
  have hRI_div : R₁ * I / ρ < Rint * s₀ - 1 := (div_lt_iff₀ hρ).mpr hRI
  have hR₁_nn : 0 ≤ R₁ := (zero_lt_one.trans hRint).le.trans hR₁_lo
  have hfac_pos : 0 < R₂ * S₂ - 1 + R₁ * (1 - S₂) - R₁ * I / ρ := by
    linarith [mul_nonneg hR₁_nn (sub_nonneg.mpr hS₂_hi)]
  have hpref_neg : -ρ / (I * (R₁ * S₁ - 1) * (R₂ * S₂ - 1)) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos hρ)
      (mul_pos (mul_pos hI.1 (by linarith)) (by linarith))
  rw [singularCompCoeffA_def]
  exact mul_neg_of_neg_of_pos hpref_neg hfac_pos

/-- Corrected bound on `b(I)`:
`|singularCompTermB ρ R₁ R₂ I S₁ S₂| ≤ |R₁ - R₂| / (I * (Rint s₀ - 1)^2)` for `I ∈ (0, 1]`,
`ρ ∈ [0, 1]`, `S₂ ∈ [0, 1]`, and `Rint s₀ ≤ R₁ S₁, R₂ S₂`. -/
theorem abs_singularCompTermB_le {Rint ρ R₁ R₂ I S₁ S₂ : ℝ}
    (hRint : 1 < Rint) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hI : I ∈ Ioc 0 1)
    (hS₁ : Rint * heteroclinicS0 Rint ≤ R₁ * S₁)
    (hS₂ : Rint * heteroclinicS0 Rint ≤ R₂ * S₂) (hS₂_01 : S₂ ∈ Icc 0 1) :
    |singularCompTermB ρ R₁ R₂ I S₁ S₂| ≤
      |R₁ - R₂| / (I * (Rint * heteroclinicS0 Rint - 1) ^ 2) := by
  set s₀ := heteroclinicS0 Rint
  have hs₀ : 1 < Rint * s₀ := by
    have : Rint * s₀ = (Rint + 1) / 2 := by
      dsimp [s₀]; rw [heteroclinicS0_def]; field_simp
    linarith
  have hc_pos : 0 < Rint * s₀ - 1 := sub_pos.mpr hs₀
  have hden₁ : Rint * s₀ - 1 ≤ R₁ * S₁ - 1 := by linarith
  have hden₂ : Rint * s₀ - 1 ≤ R₂ * S₂ - 1 := by linarith
  have hden_ge : (Rint * s₀ - 1) ^ 2 ≤ (R₁ * S₁ - 1) * (R₂ * S₂ - 1) := by
    nlinarith [sq_nonneg (Rint * s₀ - 1)]
  have hden_pos : 0 < (R₁ * S₁ - 1) * (R₂ * S₂ - 1) :=
    lt_of_lt_of_le (sq_pos_of_pos hc_pos) hden_ge
  have hmid_le : |1 - (1 - S₂) * ρ / I| ≤ 1 / I := by
    have hid : 1 - (1 - S₂) * ρ / I = (I - (1 - S₂) * ρ) / I := by field_simp [hI.1.ne']
    have hρS : 0 ≤ (1 - S₂) * ρ := mul_nonneg (sub_nonneg.mpr hS₂_01.2) hρ₀
    have hρS1 : (1 - S₂) * ρ ≤ 1 := by nlinarith [hS₂_01.1]
    have hab : |I - (1 - S₂) * ρ| ≤ 1 := abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩
    rw [hid, abs_div, abs_of_pos hI.1]
    exact div_le_div_of_nonneg_right hab hI.1.le
  rw [singularCompTermB_def, abs_div, abs_of_pos hden_pos, abs_mul, abs_mul,
    abs_of_nonneg hS₂_01.1]
  have hnum : S₂ * |R₁ - R₂| * |1 - (1 - S₂) * ρ / I| ≤ |R₁ - R₂| / I := by
    calc S₂ * |R₁ - R₂| * |1 - (1 - S₂) * ρ / I|
        ≤ 1 * |R₁ - R₂| * (1 / I) :=
          mul_le_mul (mul_le_mul hS₂_01.2 le_rfl (abs_nonneg _) zero_le_one)
            hmid_le (abs_nonneg _) (by positivity)
      _ = |R₁ - R₂| / I := by ring
  calc S₂ * |R₁ - R₂| * |1 - (1 - S₂) * ρ / I| / ((R₁ * S₁ - 1) * (R₂ * S₂ - 1))
      ≤ (|R₁ - R₂| / I) / ((Rint * s₀ - 1) ^ 2) :=
        div_le_div₀ (div_nonneg (abs_nonneg _) hI.1.le) hnum (sq_pos_of_pos hc_pos) hden_ge
    _ = |R₁ - R₂| / (I * (Rint * s₀ - 1) ^ 2) := div_div _ _ _

private lemma lowerEnvelopeR0_uniform_eq (Rnat Rint : ℝ) {I : ℝ} (hI : I ∈ Icc (0 : ℝ) 1) :
    lowerEnvelopeR0 Rnat Rint uniformPreisachDensity I = Rint + (Rnat - Rint) * (1 - I) ^ 2 := by
  have hinner : (∫ y in I..1, ∫ x in I..y, uniformPreisachDensity (x, y)) =
      ∫ y in I..1, (2 : ℝ) * (y - I) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      simp only [uniformPreisachDensity_apply, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hftc : (∫ y in I..1, (2 : ℝ) * (y - I)) = (1 - I) ^ 2 := by
    have hd : ∀ y : ℝ, HasDerivAt (fun u ↦ (u - I) ^ 2) (2 * (y - I)) y := fun y ↦ by
      have h1 : HasDerivAt (fun u ↦ (u - I) * (u - I)) (2 * (y - I)) y :=
        (((hasDerivAt_id' y).sub_const I).mul ((hasDerivAt_id' y).sub_const I)).congr_deriv
          (by ring)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ sq (u - I))
    have hcont : Continuous fun y : ℝ ↦ (2 : ℝ) * (y - I) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
      (hcont.intervalIntegrable I 1)]
    ring
  rw [lowerEnvelopeR0_eq_iteratedIntegral Rnat Rint isPreisachDensity_uniform hI, hinner, hftc]

private lemma upperEnvelopeR0_uniform_eq' (Rnat Rint : ℝ) {I : ℝ} (hI : I ∈ Icc (0 : ℝ) 1) :
    upperEnvelopeR0 Rnat Rint uniformPreisachDensity I = Rnat - (Rnat - Rint) * I ^ 2 := by
  have hinner : (∫ y in (0 : ℝ)..I, ∫ x in (0 : ℝ)..y, uniformPreisachDensity (x, y)) =
      ∫ y in (0 : ℝ)..I, (2 : ℝ) * y :=
    intervalIntegral.integral_congr fun y _ ↦ by
      simp only [uniformPreisachDensity_apply, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]; ring
  have hftc : (∫ y in (0 : ℝ)..I, (2 : ℝ) * y) = I ^ 2 := by
    have hd : ∀ y : ℝ, HasDerivAt (fun u ↦ u ^ 2) (2 * y) y := fun y ↦
      (hasDerivAt_pow 2 y).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
      ((by fun_prop : Continuous fun y : ℝ ↦ (2 : ℝ) * y).intervalIntegrable 0 I)]
    ring
  rw [upperEnvelopeR0_eq_iteratedIntegral Rnat Rint isPreisachDensity_uniform hI, hinner, hftc]

/-- **Explicit counterexample to the printed `b(I)` formula and `d|ΔS|/dI` bound**
(unlabelled displayed equations in Appendix 6.4, `Paper_copy.tex` lines 1277 & 1281): for
`Rnat = 2`, `Rint = 3 / 2`, `ρ = 9 / 10`, `q = uniformPreisachDensity`, `s₀ = 69 / 100`,
`ε₀ = 1 / 10`, `I = 1 / 10000`, `S₁ = S₂ = 7 / 10`,
`R₁ = lowerEnvelopeR0 2 (3 / 2) uniform (1 / 10000)`,
`R₂ = upperEnvelopeR0 2 (3 / 2) uniform (1 / 10000)`, all standing constraints
`\label{bb1}`–`\label{bb3}` hold, yet `b_true ≠ b_printed` and `|b_true| > |R₁ - R₂| / I`. -/
theorem exists_counterexample_printed_singular_b :
    ∃ (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (s₀ ε₀ I S₁ S₂ R₁ R₂ : ℝ),
      1 < Rint ∧ Rint < Rnat ∧ 0 < ρ ∧ ρ < 1 ∧ IsPreisachDensity q ∧
      1 / Rint < s₀ ∧ 0 < ε₀ ∧ 0 < I ∧
      I < (1 - 1 / (Rint * s₀)) * (1 - s₀ - ε₀) ∧ I < (Rint * s₀ - 1) * ρ / Rnat ∧
      s₀ < S₁ ∧ S₁ ≤ 1 ∧ s₀ < S₂ ∧ S₂ ≤ 1 ∧
      R₁ = lowerEnvelopeR0 Rnat Rint q I ∧ R₂ = upperEnvelopeR0 Rnat Rint q I ∧
      Rint ≤ R₁ ∧ R₁ ≤ Rnat ∧ Rint ≤ R₂ ∧ R₂ ≤ Rnat ∧
      sirPhaseSlope ρ R₁ I S₁ - sirPhaseSlope ρ R₂ I S₂ =
        singularCompCoeffA ρ R₁ R₂ I S₁ S₂ * (S₁ - S₂) +
          singularCompTermB ρ R₁ R₂ I S₁ S₂ ∧
      singularCompTermB ρ R₁ R₂ I S₁ S₂ ≠ S₂ * (R₁ - R₂) * (1 - (1 - S₂) * ρ / I) ∧
      |R₁ - R₂| / I < |singularCompTermB ρ R₁ R₂ I S₁ S₂| := by
  let Rnat : ℝ := 2
  let Rint : ℝ := 3 / 2
  let ρ : ℝ := 9 / 10
  let q := uniformPreisachDensity
  let s₀ : ℝ := 69 / 100
  let ε₀ : ℝ := 1 / 10
  let I : ℝ := 1 / 10000
  let S₁ : ℝ := 7 / 10
  let S₂ : ℝ := 7 / 10
  let R₁ := lowerEnvelopeR0 Rnat Rint q I
  let R₂ := upperEnvelopeR0 Rnat Rint q I
  have hR₁_val : R₁ = 399980001 / 200000000 := by
    dsimp [R₁, q]; rw [lowerEnvelopeR0_uniform_eq Rnat Rint ⟨by norm_num [I], by norm_num [I]⟩]
    norm_num [Rnat, Rint, I]
  have hR₂_val : R₂ = 399999999 / 200000000 := by
    dsimp [R₂, q]; rw [upperEnvelopeR0_uniform_eq' Rnat Rint ⟨by norm_num [I], by norm_num [I]⟩]
    norm_num [Rnat, Rint, I]
  have hden₁ : R₁ * S₁ - 1 ≠ 0 := by rw [hR₁_val]; norm_num [S₁]
  have hden₂ : R₂ * S₂ - 1 ≠ 0 := by rw [hR₂_val]; norm_num [S₂]
  refine ⟨Rnat, Rint, ρ, q, s₀, ε₀, I, S₁, S₂, R₁, R₂, by norm_num, by norm_num, by norm_num,
    by norm_num, isPreisachDensity_uniform, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl, rfl,
    by rw [hR₁_val]; norm_num [Rint], by rw [hR₁_val]; norm_num [Rnat],
    by rw [hR₂_val]; norm_num [Rint], by rw [hR₂_val]; norm_num [Rnat],
    sirPhaseSlope_sub_eq ρ R₁ R₂ I S₁ S₂ (by norm_num [I]) (by norm_num [ρ]) hden₁ hden₂, ?_, ?_⟩
  · rw [singularCompTermB_def, hR₁_val, hR₂_val]; norm_num [S₁, S₂, ρ, I]
  · rw [singularCompTermB_def, hR₁_val, hR₂_val]; norm_num [S₁, S₂, ρ, I]

/-! ### 2. `L¹(Π)` Envelope Gap and Phase-Plane Graph Differentiation on Monotone Prefixes -/

/-- **Monotone rising `L¹(Π)` envelope bound**: if `I` is continuous and monotone nondecreasing on
`[0, t]` with compatible initial state `r₀` and `0 ≤ I 0`, then
`∫_Π |r(t, α) - upperEnvelopeState (I t) α| dα ≤ I 0`. -/
theorem upperEnvelopeState_L1_diff_le_of_monotoneOn {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hIc : ContinuousOn I (Icc 0 t)) (hm : MonotoneOn I (Icc 0 t))
    (hr₀ : IsCompatibleInit (I 0) r₀) (hI0_nn : 0 ≤ I 0) :
    ∫ α in preisachTriangle, |preisachState r₀ I t α - upperEnvelopeState (I t) α| ≤ I 0 := by
  classical
  let B : Set (ℝ × ℝ) := Icc 0 (I 0) ×ˢ Icc 0 1
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have h_pw : ∀ α ∈ preisachTriangle,
      |preisachState r₀ I t α - upperEnvelopeState (I t) α| ≤ B.indicator (fun _ ↦ (1 : ℝ)) α := by
    intro α hα
    by_cases h2 : α.2 ≤ I t
    · rw [preisachState_eq_one_of_ge ht hα.2.1 h2, upperEnvelopeState_def]
      simp only [h2, ↓reduceIte, sub_self, abs_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · have hlt2 : I t < α.2 := not_le.mp h2
      by_cases h1 : I 0 ≤ α.1
      · have h0 : preisachState r₀ I t α = 0 := by
          rw [preisachState_eq_relayOp]
          exact relayOp_eq_zero_of_exists ⟨0, ⟨le_rfl, ht⟩, h1,
            fun τ hτ ↦ (hm ⟨hτ.1.le, hτ.2⟩ ⟨ht, le_rfl⟩ hτ.2).trans_lt hlt2⟩
        rw [h0, upperEnvelopeState_def]
        simp only [h2, ↓reduceIte, sub_zero, abs_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      · have hmemB : α ∈ B :=
          ⟨⟨hα.1, (not_le.mp h1).le⟩, ⟨hα.1.trans hα.2.1.le, hα.2.2⟩⟩
        rw [Set.indicator_of_mem hmemB, upperEnvelopeState_def]
        simp only [h2, ↓reduceIte, sub_zero]
        rw [abs_of_nonneg (preisachState_nonneg hα hr₀)]
        exact preisachState_le_one hα hr₀
  have h_int_diff : IntegrableOn
      (fun α ↦ |preisachState r₀ I t α - upperEnvelopeState (I t) α|) preisachTriangle volume :=
    ((integrableOn_preisachState ht hIc hr₀).sub
      (integrableOn_of_isCompatibleInit (isCompatibleInit_upperEnvelopeState (I t)))).norm
  have := isFiniteMeasure_restrict_preisachTriangle
  have h_int_ind : IntegrableOn (B.indicator (fun _ : ℝ × ℝ ↦ (1 : ℝ)))
      preisachTriangle volume :=
    (integrableOn_const volume_preisachTriangle_lt_top.ne).indicator hB_meas
  refine (MeasureTheory.setIntegral_mono_on h_int_diff h_int_ind
    measurableSet_preisachTriangle h_pw).trans ?_
  rw [MeasureTheory.setIntegral_indicator hB_meas, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one, Measure.real_def]
  have hB_vol : volume B = ENNReal.ofReal (I 0) := by
    dsimp [B]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      sub_zero, sub_zero, ENNReal.ofReal_one, mul_one]
  have h_le : (volume (preisachTriangle ∩ B)).toReal ≤ (volume B).toReal := by
    rw [Set.inter_comm]
    exact ENNReal.toReal_mono (hB_vol ▸ ENNReal.ofReal_lt_top.ne) (measure_mono inter_subset_left)
  rwa [hB_vol, ENNReal.toReal_ofReal hI0_nn] at h_le

/-- **Monotone rising Preisach–envelope output gap**: under the hypotheses of
`upperEnvelopeState_L1_diff_le_of_monotoneOn`,
`|preisachOp Rnat Rint q r₀ I t - upperEnvelopeR0 Rnat Rint q (I t)|` is at most
`(Rnat - Rint) * preisachSup q * I 0`. -/
theorem abs_preisachOp_sub_upperEnvelopeR0_le_of_monotoneOn {Rnat Rint : ℝ} (hR : Rint ≤ Rnat)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {r₀ : (ℝ × ℝ) → ℝ} {I : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hIc : ContinuousOn I (Icc 0 t)) (hm : MonotoneOn I (Icc 0 t))
    (hr₀ : IsCompatibleInit (I 0) r₀) (hI0_nn : 0 ≤ I 0) :
    |preisachOp Rnat Rint q r₀ I t - upperEnvelopeR0 Rnat Rint q (I t)| ≤
      (Rnat - Rint) * preisachSup q * I 0 := by
  classical
  have hu_eq : ∫ α in preisachUpperSubtriangle (I t), q α =
      ∫ α in preisachTriangle, q α * upperEnvelopeState (I t) α := by
    rw [← MeasureTheory.integral_indicator (measurableSet_preisachUpperSubtriangle (I t)),
      ← MeasureTheory.integral_indicator measurableSet_preisachTriangle]
    congr 1; ext α
    by_cases hα : α ∈ preisachTriangle
    · by_cases h2 : α.2 ≤ I t
      · simp [hα, h2, upperEnvelopeState_def]
      · simp [hα, h2, upperEnvelopeState_def]
    · simp [hα]
  have h1 : IntegrableOn (fun α ↦ q α * preisachState r₀ I t α) preisachTriangle volume :=
    integrableOn_mul_preisachState hq ht hIc hr₀
  have hcu := isCompatibleInit_upperEnvelopeState (I t)
  have h2 : IntegrableOn (fun α ↦ q α * upperEnvelopeState (I t) α) preisachTriangle volume := by
    have := isFiniteMeasure_restrict_preisachTriangle
    obtain ⟨K, hK0, hK⟩ := hq.2.2.1
    refine MeasureTheory.Integrable.of_bound (hq.1.mul hcu.1).aestronglyMeasurable K ?_
    filter_upwards [ae_restrict_mem measurableSet_preisachTriangle] with α hα
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hq.2.1 α hα)]
    rcases (hcu.2 α hα).1 with hz | ho
    · simp [hz, hK0]
    · simp [ho, hK α hα]
  have h_sub : preisachOp Rnat Rint q r₀ I t - upperEnvelopeR0 Rnat Rint q (I t) =
      -(Rnat - Rint) *
        ∫ α in preisachTriangle,
          q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α) := by
    rw [preisachOp_def, upperEnvelopeR0_def, hu_eq]
    have hsub_int :
        (∫ α in preisachTriangle, q α * preisachState r₀ I t α) -
          (∫ α in preisachTriangle, q α * upperEnvelopeState (I t) α) =
        ∫ α in preisachTriangle,
          q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α) := by
      rw [← MeasureTheory.integral_sub h1 h2]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle
        fun α _ ↦ (mul_sub _ _ _).symm
    linear_combination -(Rnat - Rint) * hsub_int
  have h_int_abs : IntegrableOn
      (fun α ↦ |preisachState r₀ I t α - upperEnvelopeState (I t) α|) preisachTriangle volume :=
    ((integrableOn_preisachState ht hIc hr₀).sub (integrableOn_of_isCompatibleInit hcu)).norm
  have h_int_qdiff : IntegrableOn
      (fun α ↦ q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α))
      preisachTriangle volume :=
    (h1.sub h2).congr_fun (fun α _ ↦ (mul_sub _ _ _).symm) measurableSet_preisachTriangle
  have h_norm :
      |∫ α in preisachTriangle, q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α)| ≤
        preisachSup q *
          ∫ α in preisachTriangle, |preisachState r₀ I t α - upperEnvelopeState (I t) α| := by
    have h_tri :
        |∫ α in preisachTriangle, q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α)| ≤
          ∫ α in preisachTriangle,
            |q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α)| := by
      simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
        (fun α ↦ q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α))
        (μ := volume.restrict preisachTriangle)
    have h_mono :
        ∫ α in preisachTriangle, |q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α)| ≤
          ∫ α in preisachTriangle,
            preisachSup q * |preisachState r₀ I t α - upperEnvelopeState (I t) α| := by
      refine MeasureTheory.setIntegral_mono_on h_int_qdiff.norm
        (h_int_abs.const_mul (preisachSup q)) measurableSet_preisachTriangle fun α hα ↦ ?_
      rw [abs_mul, abs_of_pos (hq.2.1 α hα)]
      exact mul_le_mul_of_nonneg_right (hq.le_preisachSup hα) (abs_nonneg _)
    calc |∫ α in preisachTriangle, q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α)|
        ≤ ∫ α in preisachTriangle,
            preisachSup q * |preisachState r₀ I t α - upperEnvelopeState (I t) α| :=
          h_tri.trans h_mono
      _ = preisachSup q *
            ∫ α in preisachTriangle, |preisachState r₀ I t α - upperEnvelopeState (I t) α| :=
          MeasureTheory.integral_const_mul _ _
  rw [h_sub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hR)]
  calc (Rnat - Rint) *
        |∫ α in preisachTriangle, q α * (preisachState r₀ I t α - upperEnvelopeState (I t) α)|
      ≤ (Rnat - Rint) * (preisachSup q *
          ∫ α in preisachTriangle, |preisachState r₀ I t α - upperEnvelopeState (I t) α|) :=
        mul_le_mul_of_nonneg_left h_norm (sub_nonneg.mpr hR)
    _ ≤ (Rnat - Rint) * (preisachSup q * I 0) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (upperEnvelopeState_L1_diff_le_of_monotoneOn ht hIc hm hr₀ hI0_nn)
            hq.preisachSup_nonneg)
          (sub_nonneg.mpr hR)
    _ = (Rnat - Rint) * preisachSup q * I 0 := by ring

private lemma preisachPhaseGraph_hasDerivWithinAt {ρ a b : ℝ} (hab : a ≤ b)
    {I S R : ℝ → ℝ} (hIc : ContinuousOn I (Icc a b)) (hSc : ContinuousOn S (Icc a b))
    (hm : StrictMonoOn I (Icc a b))
    (hd : ∀ t ∈ Icc a b,
      HasDerivWithinAt I (R t * S t * I t - I t) (Icc a b) t ∧
      HasDerivWithinAt S (-R t * S t * I t - ρ * S t + ρ) (Icc a b) t)
    (hIpos : ∀ t ∈ Icc a b, 0 < I t) (hRS : ∀ t ∈ Icc a b, 1 < R t * S t) :
    let τ := Function.invFunOn I (Icc a b)
    let S_C := fun u ↦ S (τ u)
    (∀ t ∈ Icc a b, S t = S_C (I t)) ∧ ContinuousOn S_C (Icc (I a) (I b)) ∧
      (∀ u ∈ Icc (I a) (I b), τ u ∈ Icc a b ∧ I (τ u) = u) ∧
      ∀ u ∈ Icc (I a) (I b),
        HasDerivWithinAt S_C (sirPhaseSlope ρ (R (τ u)) u (S_C u)) (Icc (I a) (I b)) u := by
  intro τ S_C
  have hs : SurjOn I (Icc a b) (Icc (I a) (I b)) := intermediate_value_Icc hab hIc
  have hτc : ContinuousOn τ (Icc (I a) (I b)) := continuousOn_iff_isClosed.mpr fun C hC ↦
    ⟨I '' (Icc a b ∩ C), ((isCompact_Icc.inter_right hC).image_of_continuousOn
      (hIc.mono inter_subset_left)).isClosed, by
      ext u; refine ⟨fun ⟨hCτ, hu⟩ ↦ ⟨⟨_, ⟨hs.mapsTo_invFunOn hu, hCτ⟩,
        hs.rightInvOn_invFunOn hu⟩, hu⟩, fun ⟨⟨t, ⟨ht, htC⟩, htu⟩, hu⟩ ↦ ⟨?_, hu⟩⟩
      rw [← htu]; dsimp only [τ]; rwa [mem_preimage, hm.injOn.leftInvOn_invFunOn ht]⟩
  refine ⟨fun t ht ↦ by dsimp [S_C, τ]; rw [hm.injOn.leftInvOn_invFunOn ht],
    hSc.comp hτc hs.mapsTo_invFunOn,
    fun u hu ↦ ⟨hs.mapsTo_invFunOn hu, hs.rightInvOn_invFunOn hu⟩, fun u hu ↦ ?_⟩
  have htI := hs.mapsTo_invFunOn hu
  have hr : I (τ u) = u := hs.rightInvOn_invFunOn hu
  have hIp := hIpos (τ u) htI
  have hRSp := sub_pos.mpr (hRS (τ u) htI)
  have hf' : 0 < R (τ u) * S (τ u) * I (τ u) - I (τ u) := by nlinarith
  have hτd : HasDerivWithinAt τ (R (τ u) * S (τ u) * I (τ u) - I (τ u))⁻¹
      (Icc (I a) (I b)) u := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    exact (((hasDerivWithinAt_iff_tendsto_slope.mp (hd (τ u) htI).1).comp
      (tendsto_nhdsWithin_iff.mpr ⟨((hτc u hu).mono sdiff_subset).tendsto,
        eventually_nhdsWithin_of_forall fun v hv ↦ ⟨hs.mapsTo_invFunOn hv.1,
          fun (heq : τ v = τ u) ↦ hv.2 (mem_singleton_iff.mpr (by
            rw [← hs.rightInvOn_invFunOn hv.1, ← hr]; exact congrArg I heq))⟩⟩)).inv₀
      hf'.ne').congr' (eventually_nhdsWithin_of_forall fun v hv ↦ by
        simp only [Function.comp_apply, slope_def_field, inv_div]
        change _ = (τ v - τ u) / (v - u)
        rw [show I (τ v) = v from hs.rightInvOn_invFunOn hv.1, hr])
  refine ((hd (τ u) htI).2.scomp u hτd hs.mapsTo_invFunOn).congr_deriv ?_
  have hIu_pos : 0 < u := hr ▸ hIp
  simp only [smul_eq_mul, sirPhaseSlope_def, hr]
  dsimp only [S_C, τ]
  field_simp [hIu_pos.ne', hRSp.ne']
  ring

/-! ### 3. Singular Comparison at `I = i₀` and Uniform `U`-Convergence -/

/-- Canonical cross-section phase point `(i₀, s_*, upperEnvelopeState i₀) ∈ U` where the
heteroclinic orbit `Γ₀` enters `[0, t^0_M]` (`I = heteroclinicI0`). -/
noncomputable def heteroclinicAnchorPoint {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) : PreisachPhasePoint :=
  let i₀ := heteroclinicI0 Rnat Rint ρ
  let s_star := heteroclinicAnchorS hRint hR hρ hρ₁ hq
  have hb := heteroclinicParams_bounds hRint hR hρ
  have hanc := heteroclinicAnchorS_spec hRint hR hρ hρ₁ hq
  have hs₀_pos : 0 < heteroclinicS0 Rint :=
    (div_pos zero_lt_one (by linarith)).trans hb.1
  ⟨i₀, s_star, upperEnvelopeState i₀, hb.2.2.2.2.2.1.le,
    (hs₀_pos.trans hanc.1).le, by linarith [hanc.2.2.1],
    isCompatibleInit_upperEnvelopeState i₀⟩

@[simp, grind =]
theorem heteroclinicAnchorPoint_I₀ {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    (heteroclinicAnchorPoint hRint hR hρ hρ₁ hq).I₀ = heteroclinicI0 Rnat Rint ρ := by rfl

@[simp, grind =]
theorem heteroclinicAnchorPoint_S₀ {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    (heteroclinicAnchorPoint hRint hR hρ hρ₁ hq).S₀ =
      heteroclinicAnchorS hRint hR hρ hρ₁ hq := by rfl

@[simp, grind =]
theorem heteroclinicAnchorPoint_r₀ {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    (heteroclinicAnchorPoint hRint hR hρ hρ₁ hq).r₀ =
      upperEnvelopeState (heteroclinicI0 Rnat Rint ρ) := by rfl

/-- **Explicit singular phase-plane comparison estimate at `I = i₀`** (Appendix 6.4, lines
1259–1300, with corrected denominators and Lipschitz constant): for every
`ε ∈ (0, min ε₀ i₀)`, every global SIR–Preisach solution starting in
`initialNearInfectionFreeSet ε` reaches `I(t') = i₀` at a unique `t' > 0` with `I` strictly
increasing on `[0, t']`, `S > s₀` on `[0, t']`, and
`|S(t') - s_*| ≤ (κ + 1 / (Rint s₀ - 1)) ε + B ε log(i₀ / ε)`,
`∫_Π |r(t', α) - r̂⁰(i₀, α)| dα ≤ ε`, where `B = (Rnat - Rint) sup_Π q / (Rint s₀ - 1)^2`. -/
theorem preisach_singular_comparison_at_i0 {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (min (heteroclinicEps0 Rint) (heteroclinicI0 Rnat Rint ρ)))
    (u : PreisachPhasePoint) (hu : (u.I₀, u.S₀) ∈ initialNearInfectionFreeSet ε)
    {I S : ℝ → ℝ} (hI0 : I 0 = u.I₀) (hS0 : S 0 = u.S₀)
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S) :
    let s₀ := heteroclinicS0 Rint
    let i₀ := heteroclinicI0 Rnat Rint ρ
    let s_star := heteroclinicAnchorS hRint hR hρ hρ₁ hq
    let κ := 1 + 1 / (Rint * s₀ - 1)
    let B := (Rnat - Rint) * preisachSup q / (Rint * s₀ - 1) ^ 2
    ∃! t' : ℝ, 0 < t' ∧ I t' = i₀ ∧ StrictMonoOn I (Icc 0 t') ∧
      (∀ t ∈ Icc 0 t', s₀ < S t) ∧
      |S t' - s_star| ≤ (κ + 1 / (Rint * s₀ - 1)) * ε + B * ε * Real.log (i₀ / ε) ∧
      |S t' - s_star| ≤ (κ + 1 / (Rint * s₀ - 1)) * ε + 2 * B * Real.sqrt (i₀ * ε) ∧
      ∫ α in preisachTriangle, |preisachState u.r₀ I t' α - upperEnvelopeState i₀ α| ≤ ε := by
  intro s₀ i₀ s_star κ B
  have hb := heteroclinicParams_bounds hRint hR hρ
  have hanc := heteroclinicAnchorS_spec hRint hR hρ hρ₁ hq
  have hs₀_pos : 0 < s₀ := (div_pos zero_lt_one (by linarith)).trans hb.1
  have hRs_pos : 0 < Rint * s₀ - 1 := by linarith [hb.2.2.1]
  have hi₀_pos : 0 < i₀ := hb.2.2.2.2.2.1
  have hi₀_lt_one : i₀ < 1 := by
    have h1 : 1 - 1 / (Rint * s₀) < 1 :=
      sub_lt_self 1 (div_pos zero_lt_one (zero_lt_one.trans hb.2.2.1))
    have h2 : 0 < 1 - s₀ - heteroclinicEps0 Rint := by linarith [hb.2.2.2.2.1]
    have h3 : 1 - s₀ - heteroclinicEps0 Rint < 1 := by linarith [hs₀_pos, hb.2.2.2.1]
    exact hb.2.2.2.2.2.2.1.trans (by nlinarith)
  have hu' := mem_initialNearInfectionFreeSet.mp hu
  have hI0_lt_ε : u.I₀ < ε := hu'.2.1.trans_lt hu'.2.2
  have hε_lt_ε0 : ε < heteroclinicEps0 Rint := hε.2.trans_le (min_le_left _ _)
  have hε_lt_i0 : ε < i₀ := hε.2.trans_le (min_le_right _ _)
  obtain ⟨t', ht'_spec, ht'_uniq⟩ := preisach_reaches_level_before_susceptible_drop
    hRint hR.le hρ hρ₁ hq hs₀_pos hi₀_pos hb.2.2.2.1 hb.1 hb.2.2.2.2.2.2.1 u hu'.1
    (hI0_lt_ε.trans hε_lt_i0) (hu'.2.2.trans hε_lt_ε0) hI0 hS0 hsol
  obtain ⟨ht'_pos, hIt'_eq, hI_mono, hS_gt, hS_lb⟩ := ht'_spec
  have hr₀ : IsCompatibleInit (I 0) u.r₀ := hI0.symm ▸ u.compat
  have hinv := sirSimplex_invariant hρ.le hρ₁ hq hsol hr₀
    (by rw [mem_sirSimplex_iff, hI0, hS0]; exact ⟨u.nonneg_I, u.nonneg_S, u.sum_le_one⟩)
  have hsolD := hsol; rw [isPreisachSIRSolution_def] at hsolD
  have hε_in : ε ∈ I '' Icc 0 t' := intermediate_value_Icc ht'_pos.le
    (hsolD.1.mono Icc_subset_Ici_self)
    ⟨by rw [hI0]; exact hI0_lt_ε.le, by rw [hIt'_eq]; exact hε_lt_i0.le⟩
  obtain ⟨t_ε, ht_ε_mem, hIt_ε⟩ := hε_in
  have ht_ε_pos : 0 < t_ε := lt_of_le_of_ne ht_ε_mem.1 fun h ↦ by
    have : I 0 = ε := by rw [h, hIt_ε]
    linarith [hI0, hI0_lt_ε]
  have ht_ε_lt : t_ε < t' := lt_of_le_of_ne ht_ε_mem.2 fun h ↦ by
    have : I t' = ε := by rw [← h, hIt_ε]
    linarith [hIt'_eq, hε_lt_i0]
  have hS_tε_hi : S t_ε ≤ 1 - ε := by
    have hs := mem_sirSimplex_iff.mp (hinv t_ε ht_ε_mem.1).1
    dsimp only at hs
    linarith [hIt_ε]
  have hS_tε_lo : 1 - ε - κ * ε < S t_ε := by
    have hlb := (hS_lb t_ε ht_ε_mem).1
    have hκ_pos : 0 < κ := add_pos zero_lt_one (div_pos zero_lt_one hRs_pos)
    have h_diff_lt : ε - I 0 < ε := by
      have h2 : 0 < I 0 := hI0 ▸ hu'.1
      linarith
    have h_mul_lt : κ * (ε - I 0) < κ * ε := mul_lt_mul_of_pos_left h_diff_lt hκ_pos
    have h_S0_gt : 1 - ε < S 0 := by rw [hS0]; linarith [hu'.2.2]
    change S 0 - κ * (I t_ε - I 0) ≤ S t_ε at hlb
    rw [hIt_ε] at hlb
    linarith
  have h_init_diff : |S t_ε - (1 - ε)| ≤ κ * ε :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hsub : Icc t_ε t' ⊆ Ici 0 := fun _ ht ↦ ht_ε_mem.1.trans ht.1
  let R_t : ℝ → ℝ := fun t ↦ preisachOp Rnat Rint q u.r₀ I t
  obtain ⟨hS_C_eq, hS_C_cont, hτ_spec, hS_C_deriv⟩ := preisachPhaseGraph_hasDerivWithinAt
    (R := R_t) ht_ε_lt.le (hsolD.1.mono hsub) (hsolD.2.1.mono hsub) (hI_mono.mono fun _ ht ↦
      ⟨ht_ε_mem.1.trans ht.1, ht.2⟩)
    (fun t ht ↦ ⟨((hsolD.2.2 t (hsub ht)).1.mono hsub), ((hsolD.2.2 t (hsub ht)).2.mono hsub)⟩)
    (fun t ht ↦ by
      have hm := hI_mono.monotoneOn ht_ε_mem ⟨ht_ε_mem.1.trans ht.1, ht.2⟩ ht.1
      rw [hIt_ε] at hm; exact hε.1.trans_le hm)
    (fun t ht ↦ by
      have htm : t ∈ Icc 0 t' := ⟨ht_ε_mem.1.trans ht.1, ht.2⟩
      have hRb := preisachOp_bounds hR.le hq htm.1 (hsolD.1.mono Icc_subset_Ici_self) hr₀
      have hS := hS_gt t htm
      have := mul_lt_mul' hRb.1 hS hs₀_pos.le (by linarith)
      exact lt_trans hb.2.2.1 this)
  rw [hIt_ε, hIt'_eq] at hS_C_cont hτ_spec hS_C_deriv
  set τ := Function.invFunOn I (Icc t_ε t')
  set S_C := fun u ↦ S (τ u)
  obtain ⟨_, _, _, hγε, _, _, hγ_cont, hγ_bd, hγ_deriv⟩ :=
    perturbedInitGraph_spec hRint hR hρ hρ₁ hq hε
  set γ_ε := perturbedInitGraph Rnat Rint ρ hq ε
  have hR_gap : ∀ J ∈ Icc ε i₀, |R_t (τ J) - upperEnvelopeR0 Rnat Rint q J| ≤
      (Rnat - Rint) * preisachSup q * ε := fun J hJ ↦ by
    obtain ⟨hτ_icc, hI_τ⟩ := hτ_spec J hJ
    have hτ0 : τ J ∈ Icc 0 t' := ⟨ht_ε_mem.1.trans hτ_icc.1, hτ_icc.2⟩
    have hbd := abs_preisachOp_sub_upperEnvelopeR0_le_of_monotoneOn hR.le hq hτ0.1
      (hsolD.1.mono Icc_subset_Ici_self)
      (hI_mono.monotoneOn.mono fun _ hx ↦ ⟨hx.1, hx.2.trans hτ0.2⟩)
      hr₀ (hI0.symm ▸ hu'.1.le)
    rw [hI_τ] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left (hI0.symm ▸ hI0_lt_ε.le)
      (mul_nonneg (sub_nonneg.mpr hR.le) hq.preisachSup_nonneg))
  have hB_nn : 0 ≤ B := div_nonneg (mul_nonneg (sub_nonneg.mpr hR.le) hq.preisachSup_nonneg)
    (sq_nonneg _)
  have hS_C_ε : S_C ε = S t_ε := by rw [← hIt_ε]; exact (hS_C_eq t_ε ⟨le_rfl, ht_ε_lt.le⟩).symm
  have hS_C_i0 : S_C i₀ = S t' := by rw [← hIt'_eq]; exact (hS_C_eq t' ⟨ht_ε_lt.le, le_rfl⟩).symm
  have h_antitone_sqrt : ∀ η > 0,
      Real.sqrt ((S t' - γ_ε i₀) ^ 2 + η ^ 2) - B * ε * Real.log (i₀ / ε) ≤
        Real.sqrt ((S t_ε - (1 - ε)) ^ 2 + η ^ 2) := fun η hη ↦ by
    let Δ : ℝ → ℝ := fun J ↦ S_C J - γ_ε J
    let W : ℝ → ℝ := fun J ↦ Real.sqrt (Δ J ^ 2 + η ^ 2) - B * ε * Real.log (J / ε)
    have hW_cont : ContinuousOn W (Icc ε i₀) := fun J hJ ↦ by
      have h1 : ContinuousWithinAt Δ (Icc ε i₀) J := (hS_C_cont J hJ).sub (hγ_cont J hJ)
      have h2 : ContinuousWithinAt (fun v ↦ Real.sqrt (Δ v ^ 2 + η ^ 2)) (Icc ε i₀) J :=
        ((h1.pow 2).add continuousWithinAt_const).sqrt
      have hdiv : ContinuousWithinAt (fun v : ℝ ↦ v / ε) (Icc ε i₀) J :=
        continuousWithinAt_id.div_const ε
      have h3 : ContinuousWithinAt (fun v ↦ B * ε * Real.log (v / ε)) (Icc ε i₀) J :=
        continuousWithinAt_const.mul
          (hdiv.log (div_pos (hε.1.trans_le hJ.1) hε.1).ne')
      exact h2.sub h3
    have hW_anti : AntitoneOn W (Icc ε i₀) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ε i₀) hW_cont
        (f' := fun J ↦ (Δ J / Real.sqrt (Δ J ^ 2 + η ^ 2)) *
          (sirPhaseSlope ρ (R_t (τ J)) J (S_C J) - envelopePhaseSlope Rnat Rint ρ q J (γ_ε J)) -
          B * ε / J)
        (fun J hJ ↦ by
          rw [interior_Icc] at hJ ⊢
          have hJ_icc : J ∈ Icc ε i₀ := Ioo_subset_Icc_self hJ
          have hJ_pos : 0 < J := hε.1.trans hJ.1
          have hrad_pos : 0 < Δ J ^ 2 + η ^ 2 :=
            add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη)
          have hΔ_d : HasDerivWithinAt Δ
              (sirPhaseSlope ρ (R_t (τ J)) J (S_C J) -
                envelopePhaseSlope Rnat Rint ρ q J (γ_ε J)) (Ioo ε i₀) J :=
            ((hS_C_deriv J hJ_icc).sub (hγ_deriv J hJ_icc)).mono Ioo_subset_Icc_self
          have hΔsq_d' : HasDerivWithinAt (fun v ↦ Δ v * Δ v + η ^ 2)
              (2 * Δ J * (sirPhaseSlope ρ (R_t (τ J)) J (S_C J) -
                envelopePhaseSlope Rnat Rint ρ q J (γ_ε J))) (Ioo ε i₀) J :=
            ((hΔ_d.mul hΔ_d).add_const (η ^ 2)).congr_deriv (by ring)
          have hΔsq_d : HasDerivWithinAt (fun v ↦ Δ v ^ 2 + η ^ 2)
              (2 * Δ J * (sirPhaseSlope ρ (R_t (τ J)) J (S_C J) -
                envelopePhaseSlope Rnat Rint ρ q J (γ_ε J))) (Ioo ε i₀) J :=
            hΔsq_d'.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by simp [sq]) (by simp [sq])
          have hsq_d := hΔsq_d.sqrt hrad_pos.ne'
          have hsq_d' : HasDerivWithinAt (fun v ↦ Real.sqrt (Δ v ^ 2 + η ^ 2))
              ((Δ J / Real.sqrt (Δ J ^ 2 + η ^ 2)) *
                (sirPhaseSlope ρ (R_t (τ J)) J (S_C J) -
                  envelopePhaseSlope Rnat Rint ρ q J (γ_ε J))) (Ioo ε i₀) J := by
            refine hsq_d.congr_deriv ?_
            have hsr := (Real.sqrt_pos.mpr hrad_pos).ne'
            field_simp [hsr]
          have hlog_d : HasDerivWithinAt (fun v ↦ B * ε * Real.log (v / ε)) (B * ε / J)
              (Ioo ε i₀) J := by
            have hdiv : HasDerivWithinAt (fun v : ℝ ↦ v / ε) (1 / ε) (Ioo ε i₀) J := by
              simpa using ((hasDerivAt_id' J).div_const ε).hasDerivWithinAt.congr_deriv (by ring)
            refine ((hdiv.log (div_pos hJ_pos hε.1).ne').const_mul (B * ε)).congr_deriv ?_
            field_simp [hε.1.ne', hJ_pos.ne']
          exact (hsq_d'.sub hlog_d).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) rfl)
        (fun J hJ ↦ by
          rw [interior_Icc] at hJ
          have hJ_icc : J ∈ Icc ε i₀ := Ioo_subset_Icc_self hJ
          have hJ_pos : 0 < J := hε.1.trans hJ.1
          obtain ⟨hτ_icc, hI_τ⟩ := hτ_spec J hJ_icc
          have hτ0 : τ J ∈ Icc 0 t' := ⟨ht_ε_mem.1.trans hτ_icc.1, hτ_icc.2⟩
          have hR_b := preisachOp_bounds hR.le hq hτ0.1 (hsolD.1.mono Icc_subset_Ici_self) hr₀
          have hRenv_b := envelopeR0_bounds hR.le hq J
          have hS₁_lo : s₀ < S_C J := hS_gt (τ J) hτ0
          have hS₂_bd := hγ_bd J hJ_icc
          have hS₂_hi : γ_ε J ≤ 1 := hS₂_bd.2.2.trans (by linarith)
          have hden₁ : Rint * s₀ ≤ R_t (τ J) * S_C J :=
            mul_le_mul hR_b.1 hS₁_lo.le hs₀_pos.le (by linarith)
          have hden₂ : Rint * s₀ ≤ upperEnvelopeR0 Rnat Rint q J * γ_ε J :=
            mul_le_mul (hRenv_b.1.trans hRenv_b.2.1) hS₂_bd.1.le hs₀_pos.le (by linarith)
          have hdiff_slope :
              sirPhaseSlope ρ (R_t (τ J)) J (S_C J) - envelopePhaseSlope Rnat Rint ρ q J (γ_ε J) =
                singularCompCoeffA ρ (R_t (τ J)) (upperEnvelopeR0 Rnat Rint q J)
                    J (S_C J) (γ_ε J) * Δ J +
                  singularCompTermB ρ (R_t (τ J)) (upperEnvelopeR0 Rnat Rint q J)
                    J (S_C J) (γ_ε J) := by
            rw [← sirPhaseSlope_upperEnvelopeR0]
            exact sirPhaseSlope_sub_eq ρ _ _ J (S_C J) (γ_ε J) hJ_pos.ne' hρ.ne'
              (by linarith [hb.2.2.1]) (by linarith [hb.2.2.1])
          set r := Real.sqrt (Δ J ^ 2 + η ^ 2)
          have hr_pos : 0 < r :=
            Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη))
          have ha_neg : singularCompCoeffA ρ (R_t (τ J)) (upperEnvelopeR0 Rnat Rint q J)
              J (S_C J) (γ_ε J) < 0 :=
            singularCompCoeffA_neg hRint hR hρ hR_b.1 hR_b.2 (hRenv_b.1.trans hRenv_b.2.1)
              ⟨hJ_pos, hJ.2.le⟩ hS₁_lo.le hS₂_bd.1.le hS₂_hi
          have h_first : (Δ J / r) *
              (singularCompCoeffA ρ (R_t (τ J)) (upperEnvelopeR0 Rnat Rint q J)
                J (S_C J) (γ_ε J) * Δ J) ≤ 0 := by
            have hid : (Δ J / r) *
                (singularCompCoeffA ρ (R_t (τ J)) (upperEnvelopeR0 Rnat Rint q J)
                  J (S_C J) (γ_ε J) * Δ J) =
                singularCompCoeffA ρ (R_t (τ J)) (upperEnvelopeR0 Rnat Rint q J)
                  J (S_C J) (γ_ε J) * (Δ J ^ 2 / r) := by ring
            rw [hid]
            exact mul_nonpos_of_nonpos_of_nonneg ha_neg.le (div_nonneg (sq_nonneg _) hr_pos.le)
          have h_ratio_le : |Δ J| / r ≤ 1 := by
            rw [div_le_one hr_pos, ← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
          have hb_le : |singularCompTermB ρ (R_t (τ J)) (upperEnvelopeR0 Rnat Rint q J)
              J (S_C J) (γ_ε J)| ≤ B * ε / J := by
            have hb1 := abs_singularCompTermB_le hRint hρ.le hρ₁
              ⟨hJ_pos, hJ.2.le.trans hi₀_lt_one.le⟩ hden₁ hden₂
              ⟨(hs₀_pos.trans hS₂_bd.1).le, hS₂_hi⟩
            have hb2 := hR_gap J hJ_icc
            have hsub_le :=
              div_le_div_of_nonneg_right hb2 (mul_pos hJ_pos (sq_pos_of_pos hRs_pos)).le
            refine hb1.trans (hsub_le.trans_eq ?_)
            dsimp [B]; field_simp [hJ_pos.ne', hRs_pos.ne']
          have h_second : (Δ J / r) *
              singularCompTermB ρ (R_t (τ J)) (upperEnvelopeR0 Rnat Rint q J) J (S_C J) (γ_ε J) ≤
              B * ε / J := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_div, abs_of_pos hr_pos]
            calc (|Δ J| / r) *
                  |singularCompTermB ρ (R_t (τ J)) (upperEnvelopeR0 Rnat Rint q J)
                    J (S_C J) (γ_ε J)|
                ≤ 1 * (B * ε / J) :=
                  mul_le_mul h_ratio_le hb_le (abs_nonneg _) zero_le_one
              _ = B * ε / J := one_mul _
          rw [hdiff_slope, mul_add]
          linarith)
    have hW_le := hW_anti ⟨le_rfl, hε_lt_i0.le⟩ ⟨hε_lt_i0.le, le_rfl⟩ hε_lt_i0.le
    dsimp [W, Δ] at hW_le
    rw [div_self hε.1.ne', Real.log_one, mul_zero, sub_zero, hS_C_i0, hS_C_ε, hγε] at hW_le
    exact hW_le
  have h_lim_l : Tendsto
      (fun η : ℝ ↦ Real.sqrt ((S t' - γ_ε i₀) ^ 2 + η ^ 2) - B * ε * Real.log (i₀ / ε))
      (𝓝[>] 0) (𝓝 (|S t' - γ_ε i₀| - B * ε * Real.log (i₀ / ε))) := by
    have hc : Continuous (fun η : ℝ ↦
        Real.sqrt ((S t' - γ_ε i₀) ^ 2 + η ^ 2) - B * ε * Real.log (i₀ / ε)) := by fun_prop
    simpa [Real.sqrt_sq_eq_abs] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have h_lim_r : Tendsto (fun η : ℝ ↦ Real.sqrt ((S t_ε - (1 - ε)) ^ 2 + η ^ 2))
      (𝓝[>] 0) (𝓝 |S t_ε - (1 - ε)|) := by
    have hc : Continuous (fun η : ℝ ↦ Real.sqrt ((S t_ε - (1 - ε)) ^ 2 + η ^ 2)) := by fun_prop
    simpa [Real.sqrt_sq_eq_abs] using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have h_cmp_i0 : |S t' - γ_ε i₀| ≤ |S t_ε - (1 - ε)| + B * ε * Real.log (i₀ / ε) := by
    have hle := le_of_tendsto_of_tendsto h_lim_l h_lim_r
      (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ h_antitone_sqrt η hη)
    linarith
  have h_anc_bd : |γ_ε i₀ - s_star| ≤ ε / (Rint * s₀ - 1) :=
    hanc.2.2.2.1 ε hε
  have h_S_log : |S t' - s_star| ≤ (κ + 1 / (Rint * s₀ - 1)) * ε + B * ε * Real.log (i₀ / ε) := by
    have htri := abs_sub_le (S t') (γ_ε i₀) s_star
    have hdiv : ε / (Rint * s₀ - 1) = (1 / (Rint * s₀ - 1)) * ε := by ring
    linarith [h_init_diff, h_cmp_i0, h_anc_bd]
  have h_log_sqrt : B * ε * Real.log (i₀ / ε) ≤ 2 * B * Real.sqrt (i₀ * ε) := by
    let y : ℝ := Real.sqrt (i₀ / ε)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hi₀_pos hε.1)
    have hy_sq : i₀ / ε = y ^ 2 := (Real.sq_sqrt (div_pos hi₀_pos hε.1).le).symm
    have hlog_eq : Real.log (i₀ / ε) = 2 * Real.log y := by
      rw [hy_sq, Real.log_pow]; norm_num
    have hlog_le : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
    have hεy : ε * y = Real.sqrt (i₀ * ε) := by
      have hid : ε ^ 2 * (i₀ / ε) = i₀ * ε := by field_simp [hε.1.ne']
      calc ε * y = Real.sqrt (ε ^ 2) * Real.sqrt (i₀ / ε) := by rw [Real.sqrt_sq hε.1.le]
        _ = Real.sqrt (ε ^ 2 * (i₀ / ε)) := (Real.sqrt_mul (sq_nonneg ε) _).symm
        _ = Real.sqrt (i₀ * ε) := by rw [hid]
    have hε_nn : 0 ≤ ε := hε.1.le
    calc B * ε * Real.log (i₀ / ε) = 2 * (B * (ε * Real.log y)) := by rw [hlog_eq]; ring
      _ ≤ 2 * (B * (ε * y)) := by gcongr
      _ = 2 * B * Real.sqrt (i₀ * ε) := by rw [hεy]; ring
  have h_S_sqrt : |S t' - s_star| ≤
      (κ + 1 / (Rint * s₀ - 1)) * ε + 2 * B * Real.sqrt (i₀ * ε) := by linarith
  have h_r_gap : ∫ α in preisachTriangle, |preisachState u.r₀ I t' α - upperEnvelopeState i₀ α| ≤
      ε := by
    have hbd := upperEnvelopeState_L1_diff_le_of_monotoneOn ht'_pos.le
      (hsolD.1.mono Icc_subset_Ici_self) hI_mono.monotoneOn hr₀ (hI0.symm ▸ hu'.1.le)
    rw [hIt'_eq, hI0] at hbd
    exact hbd.trans hI0_lt_ε.le
  refine ⟨t', ⟨ht'_pos, hIt'_eq, hI_mono, hS_gt, h_S_log, h_S_sqrt, h_r_gap⟩, fun t₂ ht₂ ↦ ?_⟩
  rcases lt_trichotomy t₂ t' with hlt | rfl | hgt
  · have hltI := hI_mono ⟨ht₂.1.le, hlt.le⟩ ⟨ht'_pos.le, le_rfl⟩ hlt
    linarith [ht₂.2.1, hIt'_eq]
  · rfl
  · have hltI := ht₂.2.2.1 ⟨ht'_pos.le, hgt.le⟩ ⟨ht₂.1.le, le_rfl⟩ hgt
    linarith [ht₂.2.1, hIt'_eq]

/-- **Uniform singular phase-space convergence at `I = i₀` in `ℝ² × L¹(Π)`**: for every `η > 0`,
there exists `ε ∈ (0, min ε₀ i₀)` such that every SIR–Preisach solution starting in
`initialNearInfectionFreeSet ε` reaches `I(t') = i₀` in finite time `t' > 0` with `I` strictly
increasing on `[0, t']` and `dist (Φ(t', u), (i₀, s_*, r̂⁰(i₀))) < η` uniformly in `u.r₀`. -/
theorem preisach_singular_comparison_uniform {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {η : ℝ} (hη : 0 < η) :
    ∃ ε ∈ Ioo 0 (min (heteroclinicEps0 Rint) (heteroclinicI0 Rnat Rint ρ)),
      ∀ u : PreisachPhasePoint, (u.I₀, u.S₀) ∈ initialNearInfectionFreeSet ε →
        ∃ t' > 0,
          preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁ hq u t' =
            heteroclinicI0 Rnat Rint ρ ∧
          StrictMonoOn (preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁ hq u) (Icc 0 t') ∧
          dist (preisachSemiflow (by linarith) hR.le hρ.le hρ₁ hq t' u)
            (heteroclinicAnchorPoint hRint hR hρ hρ₁ hq) < η := by
  have hb := heteroclinicParams_bounds hRint hR hρ
  set s₀ := heteroclinicS0 Rint
  set i₀ := heteroclinicI0 Rnat Rint ρ
  have hs₀_pos : 0 < s₀ := (div_pos zero_lt_one (by linarith)).trans hb.1
  have hRs_pos : 0 < Rint * s₀ - 1 := by linarith [hb.2.2.1]
  have hi₀_pos : 0 < i₀ := hb.2.2.2.2.2.1
  have hδ_pos : 0 < min (heteroclinicEps0 Rint) i₀ := lt_min hb.2.2.2.1 hi₀_pos
  let κ : ℝ := 1 + 1 / (Rint * s₀ - 1)
  let B : ℝ := (Rnat - Rint) * preisachSup q / (Rint * s₀ - 1) ^ 2
  let A : ℝ := κ + 1 / (Rint * s₀ - 1) + 1
  let C : ℝ := 2 * B + 1
  have hB_nn : 0 ≤ B := div_nonneg (mul_nonneg (sub_nonneg.mpr hR.le) hq.preisachSup_nonneg)
    (sq_nonneg _)
  have hA_pos : 0 < A := by dsimp [A, κ]; positivity
  have hC_pos : 0 < C := by dsimp [C]; linarith
  let ε : ℝ := min (min (heteroclinicEps0 Rint) i₀ / 2)
    (min (η / (2 * A)) (η ^ 2 / (16 * C ^ 2 * i₀ + 1)))
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos)
    (lt_min (div_pos hη (by positivity)) (div_pos (sq_pos_of_pos hη) (by positivity)))
  have hε_lt : ε < min (heteroclinicEps0 Rint) i₀ :=
    (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, fun u hu ↦ ?_⟩
  have hspec := preisachTrajectory_spec (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁ hq u
  obtain ⟨t', ⟨ht'_pos, hIt', hI_mono, _, _, hS_sqrt, hr_gap⟩, _⟩ :=
    preisach_singular_comparison_at_i0 hRint hR hρ hρ₁ hq ⟨hε_pos, hε_lt⟩ u hu
      hspec.1 hspec.2.1 hspec.2.2.1
  refine ⟨t', ht'_pos, hIt', hI_mono, ?_⟩
  rw [phaseDist_eq, preisachSemiflow_I₀ _ _ _ _ _ ht'_pos.le,
    preisachSemiflow_S₀ _ _ _ _ _ ht'_pos.le]
  have h_r_int :
      ∫ α in preisachTriangle,
        |(preisachSemiflow (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁ hq t' u).r₀ α -
          (heteroclinicAnchorPoint hRint hR hρ hρ₁ hq).r₀ α| =
      ∫ α in preisachTriangle,
        |preisachState u.r₀ (preisachTrajectoryI (by linarith) hR.le hρ.le hρ₁ hq u) t' α -
          upperEnvelopeState i₀ α| := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α _ ↦ ?_
    rw [preisachSemiflow_r₀ _ _ _ _ _ ht'_pos.le, heteroclinicAnchorPoint_r₀]
  rw [h_r_int, heteroclinicAnchorPoint_I₀, heteroclinicAnchorPoint_S₀, hIt', sub_self, abs_zero]
  have hAε : A * ε ≤ η / 2 := by
    have h1 : ε ≤ η / (2 * A) := (min_le_right _ _).trans (min_le_left _ _)
    calc A * ε ≤ A * (η / (2 * A)) := mul_le_mul_of_nonneg_left h1 hA_pos.le
      _ = η / 2 := by field_simp [hA_pos.ne']
  have hS_lin : (κ + 1 / (Rint * s₀ - 1)) * ε < η / 2 := by
    have : (κ + 1 / (Rint * s₀ - 1)) * ε < A * ε := by dsimp [A]; nlinarith
    exact this.trans_le hAε
  have hε_hi : ε ≤ η ^ 2 / (16 * C ^ 2 * i₀ + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hC_sq : (4 * C * Real.sqrt (i₀ * ε)) ^ 2 < η ^ 2 := by
    have hmul : 16 * C ^ 2 * i₀ * ε ≤ η ^ 2 * ((16 * C ^ 2 * i₀) / (16 * C ^ 2 * i₀ + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hε_hi (by positivity : 0 ≤ 16 * C ^ 2 * i₀)
      refine h1.trans_eq ?_; ring
    have hfrac : (16 * C ^ 2 * i₀) / (16 * C ^ 2 * i₀ + 1) < 1 :=
      (div_lt_one (by positivity : 0 < 16 * C ^ 2 * i₀ + 1)).mpr (by linarith)
    have hlt : 16 * C ^ 2 * i₀ * ε < η ^ 2 :=
      hmul.trans_lt (by simpa using mul_lt_mul_of_pos_left hfrac (sq_pos_of_pos hη))
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hi₀_pos hε_pos).le]
    linarith
  have hC_sqrt : 2 * C * Real.sqrt (i₀ * ε) < η / 2 := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hC_sq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq hη.le] at h1
    linarith
  have hB_sqrt : 2 * B * Real.sqrt (i₀ * ε) < η / 2 := by
    have h1 : 2 * B * Real.sqrt (i₀ * ε) ≤ 2 * C * Real.sqrt (i₀ * ε) := by
      dsimp [C]; nlinarith [Real.sqrt_nonneg (i₀ * ε)]
    exact h1.trans_lt hC_sqrt
  have hε_half : ε < η / 2 := by
    have : ε < A * ε := by dsimp [A, κ]; nlinarith [div_pos zero_lt_one hRs_pos]
    exact this.trans_le hAε
  exact max_lt (max_lt hη (by linarith)) (hr_gap.trans_lt (by linarith [hε_half]))

end Papers.arxiv_2103_07989


