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

public import Papers.arxiv_2102_08170.GlobalExistence
public import Papers.arxiv_2102_08170.ShellBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shell Compactness at Return, Makino's Exit, Thin-Shell Limit, and Buchdahl Saturation

Formalizes the second half of Section 4 of Håkan Andréasson's proof of Theorem 3.10
(`arXiv:2102.08170v1`) for the `(k = 0, l = 1 / 2, E₀ = 1)` massless Einstein–Vlasov shell system
under standard Lean axioms:

- **Global-to-ODE bridge**: `isShellOdeSolOn_shellSol` and `shellLamSol_eq_shellLambda`.
- **Universal Buchdahl–TOV deficit inequality**: `sqrt_one_sub_two_div_deficit`,
  `shell_mass_pressure_deficit_ge`, `buchdahl_tov_deficit_ineq`, and
  `shellMuSol_sub_init_le_on_shell`.
- **Lemma 4.4**: `deriv_gammaExponent_le_zero_at_return`,
  `one_fourth_le_mass_div_at_return`, and `lemma5_compactness_at_return` (`m(r₂) / r₂ ≥ 2 / 5`).
- **Makino's exit and outer shell radius**: `makinoVar`, `makino_riccati_ineq`,
  `outerShellRadius`, support bounds `(R₀, R₁)` with `R₁ ≤ R₀ + 50 δ`, and compactness
  `3 / 4 ≤ 2 m(R₁) / R₁`.
- **Thin-shell limit and Buchdahl saturation (Theorem 3.10)**:
  `tendsto_outerShellRadius_div_innerShellRadius`, `tendsto_gluedShell_compactnessRatio`
  (`Γ → 8 / 9`), and `theorem_two_shell_support_and_compactness`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Theorem 3.10,
and Section 4 lines 476–663): Eqs. (27)–(37) and Lemma 4.4.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2102_08170

/-! ### 1. Bridge from Global Existence to `IsShellOdeSolOn` -/

section ShellBridge

private theorem pos_of_gt_crit {M₀ L₀ : ℝ}
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) : 0 < L₀ := by
  rw [criticalAngularMomentum_def] at hL₀
  nlinarith [sq_nonneg M₀]

private theorem thresh_setup {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀) :
    criticalAngularMomentum M₀ 1 < L₀ ∧ 0 < L₀ ∧ 0 < innerShellRadius M₀ L₀ ∧
      10 ^ 10 * (M₀ + 1) ≤ innerShellRadius M₀ L₀ ∧ 1000 ≤ innerShellRadius M₀ L₀ := by
  have hcrit := lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀
  obtain ⟨h1, h2⟩ := innerShellRadius_ge_of_L_thresh hM₀ hL₀
  exact ⟨hcrit, pos_of_gt_crit hcrit, by linarith, h1, h2⟩

private theorem matter_eq_zero_of_gamma_nonpos {L₀ r : ℝ} (hL₀ : 0 < L₀) (hr : 0 < r)
    {μ : ℝ → ℝ} (hγ : gammaExponent μ L₀ r ≤ 0) :
    polytropicRhoZeroHalf 1 L₀ μ r = 0 ∧ polytropicPressZeroHalf 1 L₀ μ r = 0 ∧
      polytropicTangPressZeroHalf 1 L₀ μ r = 0 := by
  have hexp := exp_gammaExponent hL₀ hr (μ := μ)
  have hle : r * 1 * Real.exp (-μ r) ≤ Real.sqrt L₀ := by
    have h1 : Real.exp (gammaExponent μ L₀ r) ≤ 1 := Real.exp_le_one_iff.mpr hγ
    rw [hexp] at h1
    linarith [(div_le_one (Real.sqrt_pos.mpr hL₀)).mp h1]
  exact ⟨polytropicRhoZeroHalf_eq_zero_of_le hle,
    polytropicPressZeroHalf_eq_zero_of_le hle,
    polytropicTangPressZeroHalf_eq_zero_of_le hle⟩

private theorem pi_cubed_shellScale_cubed : Real.pi ^ 3 * shellScale ^ 3 = 1 / 20 := by
  rw [shellScale_pow_three]
  field_simp [Real.pi_ne_zero]

private theorem continuousOn_polytropicRhoZeroHalf_of_Icc {L₀ a b : ℝ} (hL₀ : 0 < L₀)
    (ha : 0 < a) {μ : ℝ → ℝ} (hμ : ContinuousOn μ (Icc a b)) :
    ContinuousOn (polytropicRhoZeroHalf 1 L₀ μ) (Icc a b) := by
  let τ : ℝ → ℝ := fun s ↦ s * 1 * Real.exp (-μ s) / Real.sqrt L₀
  have hτ : ContinuousOn τ (Icc a b) :=
    ((continuousOn_id.mul continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn hμ.neg)).div_const _
  have hden : ∀ s ∈ Icc a b, 60 * τ s ^ 5 ≠ 0 := fun s hs ↦ by
    have hτp : 0 < τ s := div_pos
      (mul_pos (mul_pos (lt_of_lt_of_le ha hs.1) zero_lt_one) (Real.exp_pos _))
      (Real.sqrt_pos.mpr hL₀)
    positivity
  have h1 : ContinuousOn (fun s ↦ Real.pi ^ 2 * 1 ^ 5 * s * Real.exp (-5 * μ s)) (Icc a b) :=
    (continuousOn_const.mul continuousOn_id).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hμ))
  have h2 : ContinuousOn (fun s ↦ (max (τ s - 1) 0) ^ 2) (Icc a b) :=
    ((hτ.sub continuousOn_const).sup continuousOn_const).pow 2
  have h3 : ContinuousOn
      (fun s ↦ 4 * (3 * τ s ^ 3 + 6 * τ s ^ 2 + 4 * τ s + 2) / (60 * τ s ^ 5)) (Icc a b) :=
    ((by fun_prop : Continuous fun y : ℝ ↦
      4 * (3 * y ^ 3 + 6 * y ^ 2 + 4 * y + 2)).comp_continuousOn hτ).div
      (continuousOn_const.mul (hτ.pow 5)) hden
  refine (h1.mul (h2.mul h3)).congr fun s hs ↦ ?_
  have hs_pos := lt_of_lt_of_le ha hs.1
  dsimp only [Pi.mul_apply, τ]
  rw [polytropicRhoZeroHalf_eq_separable zero_lt_one hL₀ μ hs_pos]
  ring

/-- For every `Rmax : ℝ`, `(shellMuSol M₀ L₀, shellMassSol M₀ L₀)` satisfies `IsShellOdeSolOn`
on `[R₀, Rmax]` whenever `0 ≤ M₀` and `criticalAngularMomentum M₀ 1 < L₀`. -/
theorem isShellOdeSolOn_shellSol {M₀ L₀ Rmax : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    IsShellOdeSolOn M₀ L₀ (innerShellRadius M₀ L₀) Rmax
      (shellMuSol M₀ L₀) (shellMassSol M₀ L₀) := by
  rw [isShellOdeSolOn_iff]
  exact ⟨(continuousOn_shellMuSol hM₀ hL₀).mono fun _ h ↦ h.1,
    (continuousOn_shellMassSol hM₀ hL₀).mono fun _ h ↦ h.1,
    shellMassSol_init M₀ L₀, exp_two_mul_shellMuSol_init hM₀ hL₀,
    fun r hr ↦ shellMassSol_compactness_lt hM₀ hL₀ r hr.1,
    fun r hr ↦ hasDerivAt_shellMassSol hM₀ hL₀ hr.1,
    fun r hr ↦ hasDerivAt_shellMuSol hM₀ hL₀ hr.1⟩

/-- Global metric potential `shellLamSol M₀ L₀` agrees identically with
`shellLambda (shellMassSol M₀ L₀)`. -/
theorem shellLamSol_eq_shellLambda (M₀ L₀ : ℝ) :
    shellLamSol M₀ L₀ = shellLambda (shellMassSol M₀ L₀) := by
  ext r
  rw [shellLamSol_def, shellLambda_def]

end ShellBridge

/-! ### 2. Universal Buchdahl–TOV Deficit Inequality and Uniform `μ` Bound -/

section BuchdahlDeficitAndMuBound

/-- Deficit inequality (28) integrated from `e^{-λ}`:
`√(1 - 2 M₀ / R₀) - √(1 - 2 m(r) / r) ≤ ∫_{R₀}^r 4π η ρ(η) e^{λ(η)} dη`. -/
theorem sqrt_one_sub_two_div_deficit {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    let R₀ := innerShellRadius M₀ L₀
    Real.sqrt (1 - 2 * M₀ / R₀) - Real.sqrt (1 - 2 * shellMassSol M₀ L₀ r / r) ≤
      ∫ η in R₀..r,
        4 * Real.pi * η * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) η *
          Real.exp (shellLamSol M₀ L₀ η) := by
  intro R₀
  have hL₀_pos : 0 < L₀ := pos_of_gt_crit hL₀
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hL₀
  have hμ_cont := (continuousOn_shellMuSol hM₀ hL₀).mono (fun _ h ↦ h.1 : Icc R₀ r ⊆ Ici R₀)
  have hm_cont := (continuousOn_shellMassSol hM₀ hL₀).mono (fun _ h ↦ h.1 : Icc R₀ r ⊆ Ici R₀)
  have hlam_cont := (continuousOn_shellLamSol hM₀ hL₀).mono (fun _ h ↦ h.1 : Icc R₀ r ⊆ Ici R₀)
  have hρ_cont := continuousOn_polytropicRhoZeroHalf_of_Icc hL₀_pos hR₀_pos hμ_cont
  have hexp_neg : ∀ s ∈ Icc R₀ r,
      Real.exp (-shellLamSol M₀ L₀ s) = Real.sqrt (1 - 2 * shellMassSol M₀ L₀ s / s) :=
    fun s hs ↦ by
      rw [shellLamSol_eq_shellLambda, exp_neg_shellLambda]
      linarith [shellMassSol_compactness_lt hM₀ hL₀ s hs.1]
  have hderiv : ∀ s ∈ Ioo R₀ r,
      HasDerivAt (fun t ↦ -Real.exp (-shellLamSol M₀ L₀ t))
        ((4 * Real.pi * s * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) s -
          shellMassSol M₀ L₀ s / s ^ 2) * Real.exp (shellLamSol M₀ L₀ s)) s := fun s hs ↦ by
    refine (hasDerivAt_shellLamSol hM₀ hL₀ hs.1).neg.exp.neg.congr_deriv ?_
    have hexp2 := exp_neg_two_mul_shellLamSol hM₀ hL₀ hs.1.le
    rw [show -2 * shellLamSol M₀ L₀ s = -(shellLamSol M₀ L₀ s + shellLamSol M₀ L₀ s) by ring,
      Real.exp_neg, Real.exp_add] at hexp2
    have hne : Real.exp (shellLamSol M₀ L₀ s) ≠ 0 := Real.exp_ne_zero _
    have hexp_sq :
        1 - 2 * shellMassSol M₀ L₀ s / s = (Real.exp (shellLamSol M₀ L₀ s))⁻¹ ^ 2 := by
      rw [← hexp2]
      ring
    change -(Real.exp (-shellLamSol M₀ L₀ s) *
        -((4 * Real.pi * s * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) s -
          shellMassSol M₀ L₀ s / s ^ 2) / (1 - 2 * shellMassSol M₀ L₀ s / s))) = _
    rw [hexp_sq, Real.exp_neg]
    field_simp [hne]
  have hs2_ne : ∀ s ∈ Icc R₀ r, s ^ 2 ≠ 0 := fun s hs ↦
    pow_ne_zero 2 (lt_of_lt_of_le hR₀_pos hs.1).ne'
  have hg1_cont : ContinuousOn
      (fun s ↦ (4 * Real.pi * s * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) s -
        shellMassSol M₀ L₀ s / s ^ 2) * Real.exp (shellLamSol M₀ L₀ s)) (Icc R₀ r) :=
    (((continuousOn_const.mul continuousOn_id).mul hρ_cont).sub
      (hm_cont.div (continuousOn_pow 2) hs2_ne)).mul
      (Real.continuous_exp.comp_continuousOn hlam_cont)
  have hg2_cont : ContinuousOn
      (fun s ↦ 4 * Real.pi * s * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) s *
        Real.exp (shellLamSol M₀ L₀ s)) (Icc R₀ r) :=
    ((continuousOn_const.mul continuousOn_id).mul hρ_cont).mul
      (Real.continuous_exp.comp_continuousOn hlam_cont)
  have hftc : ∫ s in R₀..r,
      (4 * Real.pi * s * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) s -
        shellMassSol M₀ L₀ s / s ^ 2) * Real.exp (shellLamSol M₀ L₀ s) =
      Real.sqrt (1 - 2 * M₀ / R₀) - Real.sqrt (1 - 2 * shellMassSol M₀ L₀ r / r) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr
      (Real.continuous_exp.comp_continuousOn hlam_cont.neg).neg hderiv
      (hg1_cont.intervalIntegrable_of_Icc hr)
    change _ = (-Real.exp (-shellLamSol M₀ L₀ r)) - (-Real.exp (-shellLamSol M₀ L₀ R₀)) at h1
    rw [h1, hexp_neg R₀ (left_mem_Icc.mpr hr),
      hexp_neg r (right_mem_Icc.mpr hr), shellMassSol_init]
    ring
  rw [← hftc]
  refine intervalIntegral.integral_mono_on hr (hg1_cont.intervalIntegrable_of_Icc hr)
    (hg2_cont.intervalIntegrable_of_Icc hr) fun s hs ↦ ?_
  have hs_pos := lt_of_lt_of_le hR₀_pos hs.1
  have hm_nn := le_trans hM₀ (shellMassSol_ge_M₀ hM₀ hL₀ hs.1)
  rw [sub_mul]
  exact sub_le_self _ (by positivity)

/-- Lower bound (29) combining the generalized TOV integral identity with
`sqrt_one_sub_two_div_deficit`: `Y + P ≥ 2 α u (u₀ - u)`. -/
theorem shell_mass_pressure_deficit_ge {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    let R₀ := innerShellRadius M₀ L₀
    let Y := shellMassSol M₀ L₀ r / r
    let P := 4 * Real.pi * r ^ 2 * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r
    let u := Real.sqrt (1 - 2 * Y)
    let u₀ := Real.sqrt (1 - 2 * M₀ / R₀)
    let α := (R₀ / r) * Real.exp (shellMuSol M₀ L₀ R₀ - shellMuSol M₀ L₀ r)
    2 * α * u * (u₀ - u) ≤ Y + P := by
  intro R₀ Y P u u₀ α
  have hL₀_pos := pos_of_gt_crit hL₀
  have hR₀_pos := innerShellRadius_pos hM₀ hL₀
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
  have htov := shell_tov_integral_eq hM₀ hL₀ (isShellOdeSolOn_shellSol hM₀ hL₀)
    (right_mem_Icc.mpr hr)
  dsimp only at htov
  rw [← shellLamSol_eq_shellLambda] at htov
  have hμ_cont := (continuousOn_shellMuSol hM₀ hL₀).mono (fun _ h ↦ h.1 : Icc R₀ r ⊆ Ici R₀)
  have hlam_cont := (continuousOn_shellLamSol hM₀ hL₀).mono (fun _ h ↦ h.1 : Icc R₀ r ⊆ Ici R₀)
  have hρ_cont := continuousOn_polytropicRhoZeroHalf_of_Icc hL₀_pos hR₀_pos hμ_cont
  have hint1 : IntervalIntegrable
      (fun η ↦ 4 * Real.pi * η * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) η *
        Real.exp (shellLamSol M₀ L₀ η)) volume R₀ r :=
    (((continuousOn_const.mul continuousOn_id).mul hρ_cont).mul
      (Real.continuous_exp.comp_continuousOn hlam_cont)).intervalIntegrable_of_Icc hr
  have hint2 : IntervalIntegrable
      (fun η ↦ 8 * Real.pi * η ^ 2 * Real.exp (shellMuSol M₀ L₀ η + shellLamSol M₀ L₀ η) *
        polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) η) volume R₀ r :=
    (((continuousOn_const.mul (continuousOn_pow 2)).mul
      (Real.continuous_exp.comp_continuousOn (hμ_cont.add hlam_cont))).mul
      hρ_cont).intervalIntegrable_of_Icc hr
  have hmono_int :
      2 * Real.exp (shellMuSol M₀ L₀ R₀) * R₀ *
          ∫ η in R₀..r, 4 * Real.pi * η * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) η *
            Real.exp (shellLamSol M₀ L₀ η) ≤
        ∫ η in R₀..r, 8 * Real.pi * η ^ 2 * Real.exp (shellMuSol M₀ L₀ η + shellLamSol M₀ L₀ η) *
          polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) η := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr (hint1.const_mul _) hint2 fun η hη ↦ ?_
    have hη_pos : 0 < η := lt_of_lt_of_le hR₀_pos hη.1
    have hρ_nn := polytropicRhoZeroHalf_nonneg 1 hL₀_pos.le (shellMuSol M₀ L₀) hη_pos.le
    have hexp_le : Real.exp (shellMuSol M₀ L₀ R₀) ≤ Real.exp (shellMuSol M₀ L₀ η) :=
      Real.exp_le_exp.mpr (monotoneOn_shellMuSol hM₀ hL₀ le_rfl hη.1 hη.1)
    have h1 : R₀ * η ≤ η ^ 2 := by nlinarith [hη.1]
    calc 2 * Real.exp (shellMuSol M₀ L₀ R₀) * R₀ *
          (4 * Real.pi * η * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) η *
            Real.exp (shellLamSol M₀ L₀ η))
        = 8 * Real.pi * (R₀ * η) * (Real.exp (shellMuSol M₀ L₀ R₀) *
            Real.exp (shellLamSol M₀ L₀ η)) *
            polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) η := by ring
      _ ≤ 8 * Real.pi * η ^ 2 * (Real.exp (shellMuSol M₀ L₀ η) *
            Real.exp (shellLamSol M₀ L₀ η)) *
            polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) η := by gcongr
      _ = _ := by rw [Real.exp_add]
  have hdef : u₀ - u ≤ ∫ η in R₀..r,
      4 * Real.pi * η * polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) η *
        Real.exp (shellLamSol M₀ L₀ η) := by
    simpa only [u₀, u, Y, mul_div_assoc] using sqrt_one_sub_two_div_deficit hM₀ hL₀ hr
  have hmul_def := (mul_le_mul_of_nonneg_left hdef (by positivity :
    0 ≤ 2 * Real.exp (shellMuSol M₀ L₀ R₀) * R₀)).trans hmono_int
  have htov_mul :
      (Y + P) * Real.exp (shellMuSol M₀ L₀ r + shellLamSol M₀ L₀ r) - M₀ / r =
        (1 / r) * ∫ η in R₀..r, 8 * Real.pi * η ^ 2 *
          Real.exp (shellMuSol M₀ L₀ η + shellLamSol M₀ L₀ η) *
          polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) η := by
    have hmul := congrArg (r * ·) htov
    dsimp only [Y, P]
    have hl : r * ((shellMassSol M₀ L₀ r / r ^ 2 +
        4 * Real.pi * r * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r) *
        Real.exp (shellMuSol M₀ L₀ r + shellLamSol M₀ L₀ r) - M₀ / r ^ 2) =
        (shellMassSol M₀ L₀ r / r +
          4 * Real.pi * r ^ 2 * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r) *
          Real.exp (shellMuSol M₀ L₀ r + shellLamSol M₀ L₀ r) - M₀ / r := by
      field_simp [hr_pos.ne']
    have hr1 : r * ((1 / r ^ 2) * ∫ η in R₀..r, 8 * Real.pi * η ^ 2 *
        Real.exp (shellMuSol M₀ L₀ η + shellLamSol M₀ L₀ η) *
        polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) η) =
        (1 / r) * ∫ η in R₀..r, 8 * Real.pi * η ^ 2 *
          Real.exp (shellMuSol M₀ L₀ η + shellLamSol M₀ L₀ η) *
          polytropicRhoZeroHalf 1 L₀ (shellMuSol M₀ L₀) η := by field_simp [hr_pos.ne']
    linarith
  have hM₀_nn : 0 ≤ M₀ / r := div_nonneg hM₀ hr_pos.le
  have hstep : (1 / r) * (2 * Real.exp (shellMuSol M₀ L₀ R₀) * R₀ * (u₀ - u)) ≤
      (Y + P) * Real.exp (shellMuSol M₀ L₀ r + shellLamSol M₀ L₀ r) := by
    have h1 := mul_le_mul_of_nonneg_left hmul_def (by positivity : 0 ≤ 1 / r)
    linarith
  have hexp_neg_lam : Real.exp (-shellLamSol M₀ L₀ r) = u := by
    dsimp only [u, Y]
    rw [shellLamSol_eq_shellLambda, exp_neg_shellLambda, mul_div_assoc]
    linarith [shellMassSol_compactness_lt hM₀ hL₀ r hr]
  have hmult := mul_le_mul_of_nonneg_left hstep
    (Real.exp_pos (-(shellMuSol M₀ L₀ r + shellLamSol M₀ L₀ r))).le
  have hleft_id :
      Real.exp (-(shellMuSol M₀ L₀ r + shellLamSol M₀ L₀ r)) *
          ((1 / r) * (2 * Real.exp (shellMuSol M₀ L₀ R₀) * R₀ * (u₀ - u))) =
        2 * α * u * (u₀ - u) := by
    have hs : Real.exp (-(shellMuSol M₀ L₀ r + shellLamSol M₀ L₀ r)) *
        Real.exp (shellMuSol M₀ L₀ R₀) =
        Real.exp (shellMuSol M₀ L₀ R₀ - shellMuSol M₀ L₀ r) *
          Real.exp (-shellLamSol M₀ L₀ r) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    dsimp only [α]
    calc Real.exp (-(shellMuSol M₀ L₀ r + shellLamSol M₀ L₀ r)) *
          ((1 / r) * (2 * Real.exp (shellMuSol M₀ L₀ R₀) * R₀ * (u₀ - u)))
        = 2 * (R₀ / r) * (Real.exp (-(shellMuSol M₀ L₀ r + shellLamSol M₀ L₀ r)) *
            Real.exp (shellMuSol M₀ L₀ R₀)) * (u₀ - u) := by ring
      _ = _ := by
          rw [hs, hexp_neg_lam]
          ring
  have hright_id : Real.exp (-(shellMuSol M₀ L₀ r + shellLamSol M₀ L₀ r)) *
      ((Y + P) * Real.exp (shellMuSol M₀ L₀ r + shellLamSol M₀ L₀ r)) = Y + P := by
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  linarith

/-- Universal Buchdahl–TOV deficit inequality (Eq. (34) in `u`-form):
`(1 - u)(3 u - 1) ≤ 2 P + 4 (1 - α) u (1 - u) + 4 α u (1 - u₀)`. -/
theorem buchdahl_tov_deficit_ineq {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ ≤ r) :
    let R₀ := innerShellRadius M₀ L₀
    let Y := shellMassSol M₀ L₀ r / r
    let P := 4 * Real.pi * r ^ 2 * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r
    let u := Real.sqrt (1 - 2 * Y)
    let u₀ := Real.sqrt (1 - 2 * M₀ / R₀)
    let α := (R₀ / r) * Real.exp (shellMuSol M₀ L₀ R₀ - shellMuSol M₀ L₀ r)
    (1 - u) * (3 * u - 1) ≤
      2 * P + 4 * (1 - α) * u * (1 - u) + 4 * α * u * (1 - u₀) := by
  intro R₀ Y P u u₀ α
  have hdef := shell_mass_pressure_deficit_ge hM₀ hL₀ hr
  dsimp only at hdef
  have h12Y_pos : 0 < 1 - 2 * Y := by
    dsimp only [Y]
    linarith [shellMassSol_compactness_lt hM₀ hL₀ r hr,
      show 2 * (shellMassSol M₀ L₀ r / r) = 2 * shellMassSol M₀ L₀ r / r by ring]
  have hu_sq : u ^ 2 = 1 - 2 * Y := Real.sq_sqrt h12Y_pos.le
  linarith [show (1 - u) * (3 * u - 1) = 4 * u * (1 - u) - (1 - u ^ 2) by ring,
    show 4 * u * (1 - u) - 2 * (2 * α * u * (u₀ - u) - P) =
      2 * P + 4 * (1 - α) * u * (1 - u) + 4 * α * u * (1 - u₀) by ring]

/-- Uniform upper bound on `shellMuSol M₀ L₀ r - shellMuSol M₀ L₀ R₀` for `r ∈ [R₀, R₀ + 50 δ]`
when `M₀ ≥ 0` and `L₀ ≥ L_thresh M₀`. -/
theorem shellMuSol_sub_init_le_on_shell {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀)
    (hr : r ∈ Set.Icc (innerShellRadius M₀ L₀) (innerShellRadius M₀ L₀ + 50 * shellScale)) :
    let R₀ := innerShellRadius M₀ L₀
    0 ≤ shellMuSol M₀ L₀ r - shellMuSol M₀ L₀ R₀ ∧
      shellMuSol M₀ L₀ r - shellMuSol M₀ L₀ R₀ ≤ 80000 * (r - R₀) / R₀ := by
  intro R₀
  obtain ⟨hcrit, hL₀_pos, hR₀_pos, hR₀_big, hR₀_1000⟩ := thresh_setup hM₀ hL₀
  have hδ_pos := shellScale_pos
  have hδ_lt := shellScale_lt_one
  have hRmax : R₀ ≤ R₀ + 50 * shellScale := by linarith
  have hsol := isShellOdeSolOn_shellSol (Rmax := R₀ + 50 * shellScale) hM₀ hcrit
  have hderiv_le : ∀ s ∈ Ioo R₀ r, deriv (shellMuSol M₀ L₀) s ≤ 80000 / R₀ := by
    intro s hs
    have hs50 : s ∈ Icc R₀ (R₀ + 50 * shellScale) := ⟨hs.1.le, hs.2.le.trans hr.2⟩
    have hs_pos : 0 < s := lt_trans hR₀_pos hs.1
    rw [(hasDerivAt_shellMuSol hM₀ hcrit hs.1).deriv]
    have hcomp := shellMassSol_compactness_lt hM₀ hcrit s hs.1.le
    have hm_div : shellMassSol M₀ L₀ s / s < 4 / 9 := by
      linarith [show 2 * (shellMassSol M₀ L₀ s / s) = 2 * shellMassSol M₀ L₀ s / s by ring]
    have hp_term : 4 * Real.pi * s ^ 2 * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) s ≤
        8550 := by
      rcases le_or_gt (gammaExponent (shellMuSol M₀ L₀) L₀ s) 0 with hγ_np | hγ_pos
      · rw [(matter_eq_zero_of_gamma_nonpos hL₀_pos hs_pos hγ_np).2.1]
        norm_num
      · obtain ⟨hγ_log, hlog_sub⟩ := gammaExponent_le_log_and_sub_div hM₀ hcrit hRmax hsol hs50
        have hγ_le : gammaExponent (shellMuSol M₀ L₀) L₀ s ≤ 50 * shellScale / R₀ :=
          (hγ_log.trans hlog_sub).trans
            (div_le_div_of_nonneg_right (by linarith [hs50.2]) hR₀_pos.le)
        have hp_le := (polytropicPressZeroHalf_approx_on_shell hM₀ hL₀ hsol hs50 hγ_pos.le).2
        have hp_bound : polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) s ≤
            (101 / 100) * (Real.pi ^ 2 / 3) * s * (50 * shellScale / R₀) ^ 3 :=
          hp_le.trans (by gcongr)
        have hratio : s / R₀ ≤ 2001 / 2000 := by
          rw [div_le_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < 2000)]
          linarith [hs50.2]
        have hcb : (s / R₀) ^ 3 ≤ (2001 / 2000) ^ 3 := pow_le_pow_left₀ (by positivity) hratio 3
        calc 4 * Real.pi * s ^ 2 * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) s
            ≤ 4 * Real.pi * s ^ 2 *
                ((101 / 100) * (Real.pi ^ 2 / 3) * s * (50 * shellScale / R₀) ^ 3) := by gcongr
          _ = (101 * 50 ^ 3 / 75) * (Real.pi ^ 3 * shellScale ^ 3) * (s / R₀) ^ 3 := by
              field_simp [hR₀_pos.ne']
              ring
          _ = (101 * 50 ^ 3 / 1500) * (s / R₀) ^ 3 := by
              rw [pi_cubed_shellScale_cubed]
              ring
          _ ≤ (101 * 50 ^ 3 / 1500) * (2001 / 2000) ^ 3 := by gcongr
          _ ≤ 8550 := by norm_num
    have hnum_le : s * (shellMassSol M₀ L₀ s / s ^ 2 +
        4 * Real.pi * s * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) s) ≤ 4 / 9 + 8550 := by
      have hid : s * (shellMassSol M₀ L₀ s / s ^ 2 +
          4 * Real.pi * s * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) s) =
          shellMassSol M₀ L₀ s / s +
          4 * Real.pi * s ^ 2 * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) s := by
        field_simp [hs_pos.ne']
      linarith
    have hm_nn := le_trans hM₀ (shellMassSol_ge_M₀ hM₀ hcrit hs.1.le)
    have hp_nn := polytropicPressZeroHalf_nonneg 1 hL₀_pos.le (shellMuSol M₀ L₀) hs_pos.le
    have hs_mul : s * ((shellMassSol M₀ L₀ s / s ^ 2 +
        4 * Real.pi * s * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) s) /
        (1 - 2 * shellMassSol M₀ L₀ s / s)) ≤ 80000 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      linarith
    have hdiv_s : (shellMassSol M₀ L₀ s / s ^ 2 +
        4 * Real.pi * s * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) s) /
        (1 - 2 * shellMassSol M₀ L₀ s / s) ≤ 80000 / s := by
      rwa [le_div_iff₀ hs_pos, mul_comm]
    exact hdiv_s.trans (div_le_div_of_nonneg_left (by positivity) hR₀_pos hs.1.le)
  refine ⟨sub_nonneg.mpr (shellMuSol_ge_init hM₀ hcrit hr.1), ?_⟩
  rcases eq_or_lt_of_le hr.1 with h_eq | hgt
  · rw [sub_eq_zero.mpr h_eq.symm, mul_zero, zero_div, ← h_eq, sub_self]
  · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (shellMuSol M₀ L₀)
      (deriv (shellMuSol M₀ L₀)) hgt
      ((continuousOn_shellMuSol hM₀ hcrit).mono fun _ h ↦ h.1)
      fun t ht ↦ (hasDerivAt_shellMuSol hM₀ hcrit ht.1).differentiableAt.hasDerivAt
    have h1 := hderiv_le ξ hξ_mem
    rw [hξ_eq, div_le_iff₀ (sub_pos.mpr hgt)] at h1
    linarith [show (80000 / R₀) * (r - R₀) = 80000 * (r - R₀) / R₀ by ring]

end BuchdahlDeficitAndMuBound

/-! ### 3. Lemma 4.4: `m(r₂) / r₂ ≥ 2 / 5` -/

section LemmaFiveReturnCompactness

/-- At any first return radius `r₂ ∈ (R₀ + δ, R₀ + 11 δ]` where `γ(r₂) = γ_*` and `γ > γ_*` on
`(R₀ + δ, r₂)`, we have `γ'(r₂) ≤ 0` and hence Eq. (30): `1 / r₂ ≤ μ'(r₂)`. -/
theorem deriv_gammaExponent_le_zero_at_return {M₀ L₀ r₂ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : L_thresh M₀ ≤ L₀)
    (hr₂ : r₂ ∈ Set.Ioc (innerShellRadius M₀ L₀ + shellScale)
      (innerShellRadius M₀ L₀ + 11 * shellScale))
    (hγ_eq : gammaExponent (shellMuSol M₀ L₀) L₀ r₂ = gammaStar (innerShellRadius M₀ L₀))
    (hγ_gt : ∀ s ∈ Set.Ioo (innerShellRadius M₀ L₀ + shellScale) r₂,
      gammaStar (innerShellRadius M₀ L₀) < gammaExponent (shellMuSol M₀ L₀) L₀ s) :
    deriv (gammaExponent (shellMuSol M₀ L₀) L₀) r₂ ≤ 0 ∧
      1 / r₂ ≤ deriv (shellMuSol M₀ L₀) r₂ := by
  set R₀ := innerShellRadius M₀ L₀
  obtain ⟨hcrit, hL₀_pos, hR₀_pos, _, _⟩ := thresh_setup hM₀ hL₀
  have hμ_cont : ContinuousOn (shellMuSol M₀ L₀) (Icc R₀ (r₂ + 1)) :=
    (continuousOn_shellMuSol hM₀ hcrit).mono fun _ h ↦ h.1
  obtain ⟨_, hγ_deriv⟩ := continuousOn_and_hasDerivAt_gammaExponent hL₀_pos hR₀_pos hμ_cont
  have hd_μ := hasDerivAt_shellMuSol hM₀ hcrit (lt_trans (by linarith [shellScale_pos]) hr₂.1)
  have hd_γ := hγ_deriv r₂ ⟨by linarith [hr₂.1, shellScale_pos], by linarith⟩ _ hd_μ
  have hγ_le_zero : deriv (gammaExponent (shellMuSol M₀ L₀) L₀) r₂ ≤ 0 := by
    rw [hd_γ.deriv]
    by_contra! hpos
    obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd_γ.tendsto_slope_zero_left
      ((1 / r₂ - (shellMassSol M₀ L₀ r₂ / r₂ ^ 2 +
          4 * Real.pi * r₂ * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r₂) /
        (1 - 2 * shellMassSol M₀ L₀ r₂ / r₂)) / 2) (by linarith)
    set t := -(min (η / 2) ((r₂ - (R₀ + shellScale)) / 2))
    have ht_neg : t < 0 := by
      dsimp only [t]
      linarith [lt_min (half_pos hη_pos) (half_pos (sub_pos.mpr hr₂.1))]
    have ht_dist : dist t 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg]
      linarith [min_le_left (η / 2) ((r₂ - (R₀ + shellScale)) / 2)]
    have hclose := hη ht_neg ht_dist
    rw [Real.dist_eq] at hclose
    have hq_pos : 0 < t⁻¹ * (gammaExponent (shellMuSol M₀ L₀) L₀ (r₂ + t) -
        gammaExponent (shellMuSol M₀ L₀) L₀ r₂) := by
      rw [← smul_eq_mul]
      linarith [(abs_lt.mp hclose).1]
    have hmem : r₂ + t ∈ Ioo (R₀ + shellScale) r₂ :=
      ⟨by
        dsimp only [t]
        linarith [min_le_right (η / 2) ((r₂ - (R₀ + shellScale)) / 2)],
        by linarith⟩
    have hdiff_pos : 0 < gammaExponent (shellMuSol M₀ L₀) L₀ (r₂ + t) -
        gammaExponent (shellMuSol M₀ L₀) L₀ r₂ := by linarith [hγ_gt (r₂ + t) hmem]
    linarith [mul_neg_of_neg_of_pos (inv_lt_zero.mpr ht_neg) hdiff_pos]
  refine ⟨hγ_le_zero, ?_⟩
  rw [hd_γ.deriv] at hγ_le_zero
  rw [hd_μ.deriv]
  linarith

private theorem four_pi_r2_sq_press_le {M₀ L₀ r₂ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀)
    (hr₂ : r₂ ∈ Set.Ioc (innerShellRadius M₀ L₀ + shellScale)
      (innerShellRadius M₀ L₀ + 11 * shellScale))
    (hγ_eq : gammaExponent (shellMuSol M₀ L₀) L₀ r₂ = gammaStar (innerShellRadius M₀ L₀)) :
    4 * Real.pi * r₂ ^ 2 * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r₂ ≤ 1 / 100 := by
  set R₀ := innerShellRadius M₀ L₀
  obtain ⟨hcrit, _, hR₀_pos, _, hR₀_1000⟩ := thresh_setup hM₀ hL₀
  have hδ_pos := shellScale_pos
  have hδ_lt := shellScale_lt_one
  have hr₂_50 : r₂ ∈ Icc R₀ (R₀ + 50 * shellScale) := ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hR₀_pos hr₂_50.1
  have hsol := isShellOdeSolOn_shellSol (Rmax := R₀ + 50 * shellScale) hM₀ hcrit
  have hγ_nn : 0 ≤ gammaExponent (shellMuSol M₀ L₀) L₀ r₂ := by
    rw [hγ_eq]
    exact (gammaStar_pos hR₀_pos.le).le
  have hp_up := (polytropicPressZeroHalf_approx_on_shell hM₀ hL₀ hsol hr₂_50 hγ_nn).2
  rw [hγ_eq, gammaStar_def] at hp_up
  have hratio : r₂ / (R₀ + shellScale) ≤ 2001 / 2000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2000)]
    linarith [hr₂.2]
  have hcb : (r₂ / (R₀ + shellScale)) ^ 3 ≤ (2001 / 2000) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hratio 3
  calc 4 * Real.pi * r₂ ^ 2 * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r₂
      ≤ 4 * Real.pi * r₂ ^ 2 *
          ((101 / 100) * (Real.pi ^ 2 / 3) * r₂ * (shellScale / (2 * (R₀ + shellScale))) ^ 3) :=
        mul_le_mul_of_nonneg_left hp_up (by positivity)
    _ = (101 / 600) * (Real.pi ^ 3 * shellScale ^ 3) * (r₂ / (R₀ + shellScale)) ^ 3 := by
        have hne : R₀ + shellScale ≠ 0 := by positivity
        field_simp [hne]
        ring
    _ = (101 / 12000) * (r₂ / (R₀ + shellScale)) ^ 3 := by
        rw [pi_cubed_shellScale_cubed]
        ring
    _ ≤ (101 / 12000) * (2001 / 2000) ^ 3 := by gcongr
    _ ≤ 1 / 100 := by norm_num

/-- Preliminary lower bound `1 / 4 ≤ m(r₂) / r₂` at the return radius `r₂`
(Eqs. (31)–(32)). -/
theorem one_fourth_le_mass_div_at_return {M₀ L₀ r₂ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀)
    (hr₂ : r₂ ∈ Set.Ioc (innerShellRadius M₀ L₀ + shellScale)
      (innerShellRadius M₀ L₀ + 11 * shellScale))
    (hγ_eq : gammaExponent (shellMuSol M₀ L₀) L₀ r₂ = gammaStar (innerShellRadius M₀ L₀))
    (hγ_gt : ∀ s ∈ Set.Ioo (innerShellRadius M₀ L₀ + shellScale) r₂,
      gammaStar (innerShellRadius M₀ L₀) < gammaExponent (shellMuSol M₀ L₀) L₀ s) :
    1 / 4 ≤ shellMassSol M₀ L₀ r₂ / r₂ := by
  have hcrit := lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀
  have hR₀_pos := innerShellRadius_pos hM₀ hcrit
  have hr₂_pos : 0 < r₂ := by linarith [hr₂.1, shellScale_pos]
  have hp_le := four_pi_r2_sq_press_le hM₀ hL₀ hr₂ hγ_eq
  by_contra! hlt
  have h2_eq : 2 * (shellMassSol M₀ L₀ r₂ / r₂) = 2 * shellMassSol M₀ L₀ r₂ / r₂ := by ring
  have hden_pos : 0 < 1 - 2 * shellMassSol M₀ L₀ r₂ / r₂ := by linarith
  obtain ⟨_, hμ'_ge⟩ := deriv_gammaExponent_le_zero_at_return hM₀ hL₀ hr₂ hγ_eq hγ_gt
  have hgt_r0 : innerShellRadius M₀ L₀ < r₂ := lt_trans (by linarith [shellScale_pos]) hr₂.1
  rw [(hasDerivAt_shellMuSol hM₀ hcrit hgt_r0).deriv] at hμ'_ge
  have hmul : 1 ≤ r₂ * ((shellMassSol M₀ L₀ r₂ / r₂ ^ 2 +
      4 * Real.pi * r₂ * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r₂) /
      (1 - 2 * shellMassSol M₀ L₀ r₂ / r₂)) := by
    calc (1 : ℝ) = r₂ * (1 / r₂) := by field_simp [hr₂_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hμ'_ge hr₂_pos.le
  have hid : r₂ * ((shellMassSol M₀ L₀ r₂ / r₂ ^ 2 +
      4 * Real.pi * r₂ * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r₂) /
      (1 - 2 * shellMassSol M₀ L₀ r₂ / r₂)) =
      (shellMassSol M₀ L₀ r₂ / r₂ +
        4 * Real.pi * r₂ ^ 2 * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r₂) /
      (1 - 2 * shellMassSol M₀ L₀ r₂ / r₂) := by field_simp [hr₂_pos.ne', hden_pos.ne']
  rw [hid, le_div_iff₀ hden_pos] at hmul
  linarith

/-- **Lemma 4.4**: at any first return radius `r₂ ∈ (R₀ + δ, R₀ + 11 δ]`
for `M₀ ≥ 0` and `L₀ ≥ L_thresh M₀`, `m(r₂) / r₂ ≥ 2 / 5`. -/
theorem lemma5_compactness_at_return {M₀ L₀ r₂ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀)
    (hr₂ : r₂ ∈ Set.Ioc (innerShellRadius M₀ L₀ + shellScale)
      (innerShellRadius M₀ L₀ + 11 * shellScale))
    (hγ_eq : gammaExponent (shellMuSol M₀ L₀) L₀ r₂ = gammaStar (innerShellRadius M₀ L₀))
    (hγ_gt : ∀ s ∈ Set.Ioo (innerShellRadius M₀ L₀ + shellScale) r₂,
      gammaStar (innerShellRadius M₀ L₀) < gammaExponent (shellMuSol M₀ L₀) L₀ s) :
    2 / 5 ≤ shellMassSol M₀ L₀ r₂ / r₂ := by
  set R₀ := innerShellRadius M₀ L₀
  obtain ⟨hcrit, _, hR₀_pos, hR₀_big, hR₀_1000⟩ := thresh_setup hM₀ hL₀
  have hδ_pos := shellScale_pos
  have hδ_lt := shellScale_lt_one
  have hr₂_50 : r₂ ∈ Icc R₀ (R₀ + 50 * shellScale) := ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hR₀_pos hr₂_50.1
  set Y := shellMassSol M₀ L₀ r₂ / r₂
  set P := 4 * Real.pi * r₂ ^ 2 * polytropicPressZeroHalf 1 L₀ (shellMuSol M₀ L₀) r₂
  set u := Real.sqrt (1 - 2 * Y)
  set u₀ := Real.sqrt (1 - 2 * M₀ / R₀)
  set α := (R₀ / r₂) * Real.exp (shellMuSol M₀ L₀ R₀ - shellMuSol M₀ L₀ r₂)
  have hY_ge : 1 / 4 ≤ Y := one_fourth_le_mass_div_at_return hM₀ hL₀ hr₂ hγ_eq hγ_gt
  have hdef := buchdahl_tov_deficit_ineq hM₀ hcrit hr₂_50.1
  dsimp only at hdef
  have h12Y_pos : 0 < 1 - 2 * Y := by
    dsimp only [Y]
    linarith [shellMassSol_compactness_lt hM₀ hcrit r₂ hr₂_50.1,
      show 2 * (shellMassSol M₀ L₀ r₂ / r₂) = 2 * shellMassSol M₀ L₀ r₂ / r₂ by ring]
  have hu_pos : 0 < u := Real.sqrt_pos.mpr h12Y_pos
  have hu_sq : u ^ 2 = 1 - 2 * Y := Real.sq_sqrt h12Y_pos.le
  have hu_le : u ≤ 3 / 4 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
    rw [hu_sq]
    linarith
  have hP_le : P ≤ 1 / 100 := four_pi_r2_sq_press_le hM₀ hL₀ hr₂ hγ_eq
  have h1u0_le : 1 - u₀ ≤ 1 / (10 : ℝ) ^ 8 := by
    have hM_le : 2 * M₀ / R₀ ≤ 1 / (10 : ℝ) ^ 9 := by
      rw [div_le_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 9)]
      linarith
    linarith [Real.le_sqrt_of_sq_le (by linarith : (1 - 1 / (10 : ℝ) ^ 8) ^ 2 ≤ 1 - 2 * M₀ / R₀)]
  have h1α_le : 1 - α ≤ 1 / 1000 := by
    obtain ⟨_, hμ_le⟩ := shellMuSol_sub_init_le_on_shell hM₀ hL₀ hr₂_50
    have h1 : 80000 * (r₂ - R₀) / R₀ ≤ 80000 * (11 : ℝ) / R₀ := by
      gcongr
      linarith [hr₂.2]
    have h2 : 80000 * (11 : ℝ) / R₀ ≤ 1 / 10000 := by
      rw [div_le_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < 10000)]
      linarith
    have hexp_ge : 1 - 1 / 10000 ≤ Real.exp (shellMuSol M₀ L₀ R₀ - shellMuSol M₀ L₀ r₂) := by
      have hlin := Real.add_one_le_exp (shellMuSol M₀ L₀ R₀ - shellMuSol M₀ L₀ r₂)
      linarith [hlin, hμ_le.trans (h1.trans h2)]
    have hrat_ge : 1 - 1 / 5000 ≤ R₀ / r₂ := by
      rw [show (1 : ℝ) - 1 / 5000 = 4999 / 5000 by norm_num,
        div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5000) hr₂_pos]
      have hr2 : r₂ ≤ R₀ + 11 := by linarith [hr₂.2]
      nlinarith
    have hprod := mul_le_mul hrat_ge hexp_ge (by norm_num) (by positivity)
    linarith [show (1 - 1 / 5000 : ℝ) * (1 - 1 / 10000) ≥ 1 - 1 / 1000 by norm_num]
  have hα_le1 : α ≤ 1 := by
    have h1 : R₀ / r₂ ≤ 1 := (div_le_one hr₂_pos).mpr hr₂_50.1
    have h2 : Real.exp (shellMuSol M₀ L₀ R₀ - shellMuSol M₀ L₀ r₂) ≤ 1 :=
      Real.exp_le_one_iff.mpr (sub_nonpos.mpr (shellMuSol_ge_init hM₀ hcrit hr₂_50.1))
    calc α ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
      _ = 1 := one_mul 1
  have hα_nn : 0 ≤ α := by positivity
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le1
  have h1u_nn : 0 ≤ 1 - u := by
    have hY_nn : 0 ≤ Y := by
      dsimp only [Y]
      have := le_trans hM₀ (shellMassSol_ge_M₀ hM₀ hcrit hr₂_50.1)
      positivity
    linarith [Real.sqrt_le_one.mpr (by linarith : 1 - 2 * Y ≤ 1)]
  have h1u_le : 1 - u ≤ 1 := by linarith
  have hterm2 : 4 * (1 - α) * u * (1 - u) ≤ 4 * (1 / 1000) * (3 / 4) * 1 := by gcongr
  have h1u0_nn : (0 : ℝ) ≤ 1 - u₀ := by
    have hdiv_nn : 0 ≤ 2 * M₀ / R₀ := div_nonneg (mul_nonneg zero_le_two hM₀) hR₀_pos.le
    linarith [Real.sqrt_le_one.mpr (sub_le_self (1 : ℝ) hdiv_nn)]
  have hterm3 : 4 * α * u * (1 - u₀) ≤ 4 * 1 * (3 / 4) * (1 / (10 : ℝ) ^ 8) := by gcongr
  have hrhs_le : (1 - u) * (3 * u - 1) ≤ 3 / 100 := by linarith
  have h3u : 3 * u - 1 ≤ 3 / 25 := by nlinarith
  have hu_sq_le : u ^ 2 ≤ (11 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hu_pos.le (by linarith) 2
  linarith

end LemmaFiveReturnCompactness

/-! ### 4. Makino's Exit and Outer Shell Radius -/

section MakinoExitAndOuterRadius

/-- Makino exit variable `x(r) = m(r) / (r γ(r))` (Eqs. (35)–(37)). -/
noncomputable def makinoVar (M₀ L₀ r : ℝ) : ℝ :=
  shellMassSol M₀ L₀ r / (r * gammaExponent (shellMuSol M₀ L₀) L₀ r)

theorem makinoVar_def (M₀ L₀ r : ℝ) :
    makinoVar M₀ L₀ r =
      shellMassSol M₀ L₀ r / (r * gammaExponent (shellMuSol M₀ L₀) L₀ r) := by rfl

/-- Riccati differential inequality (Eq. (35)) for `x(r) = m(r) / (r γ(r))` and the
equivalent antitone derivative bound on `γ(r) / m(r) - 4 / (3 r)` whenever `r > R₀`,
`γ(r) > 0`, and `3 / 8 ≤ m(r) / r`. -/
theorem makino_riccati_ineq {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : innerShellRadius M₀ L₀ < r)
    (hγ : 0 < gammaExponent (shellMuSol M₀ L₀) L₀ r)
    (hcomp : 3 / 8 ≤ shellMassSol M₀ L₀ r / r) :
    ∃ x' : ℝ,
      HasDerivAt (makinoVar M₀ L₀) x' r ∧
        (4 / 3) * (makinoVar M₀ L₀ r) ^ 2 - makinoVar M₀ L₀ r ≤ r * x' ∧
        ∃ g' : ℝ,
          HasDerivAt (fun s ↦ gammaExponent (shellMuSol M₀ L₀) L₀ s / shellMassSol M₀ L₀ s -
            4 / (3 * s)) g' r ∧ g' ≤ 0 := by
  set R₀ := innerShellRadius M₀ L₀
  set μ := shellMuSol M₀ L₀
  set m := shellMassSol M₀ L₀
  set γ := gammaExponent μ L₀
  set ρ := polytropicRhoZeroHalf 1 L₀ μ
  set p := polytropicPressZeroHalf 1 L₀ μ
  have hL₀_pos := pos_of_gt_crit hL₀
  have hR₀_pos := innerShellRadius_pos hM₀ hL₀
  have hr_pos : 0 < r := lt_trans hR₀_pos hr
  have hm_pos : 0 < m r := by
    have := (le_div_iff₀ hr_pos).mp hcomp
    linarith
  have hden_pos : 0 < 1 - 2 * m r / r := by linarith [shellMassSol_compactness_lt hM₀ hL₀ r hr.le]
  have hm_deriv := hasDerivAt_shellMassSol hM₀ hL₀ hr
  have hμ_deriv := hasDerivAt_shellMuSol hM₀ hL₀ hr
  obtain ⟨_, hγ_all⟩ := continuousOn_and_hasDerivAt_gammaExponent hL₀_pos hR₀_pos
    ((continuousOn_shellMuSol hM₀ hL₀).mono fun _ h ↦ h.1 : ContinuousOn μ (Icc R₀ (r + 1)))
  have hγ_deriv := hγ_all r ⟨hr, by linarith⟩ _ hμ_deriv
  set μ' := (m r / r ^ 2 + 4 * Real.pi * r * p r) / (1 - 2 * m r / r)
  set γ' := 1 / r - μ'
  set m' := 4 * Real.pi * r ^ 2 * ρ r
  set x := makinoVar M₀ L₀ r
  have hx_eq : x = m r / (r * γ r) := makinoVar_def M₀ L₀ r
  set x' := (m' * (r * γ r) - m r * (1 * γ r + r * γ')) / (r * γ r) ^ 2
  have hd_x_mak : HasDerivAt (makinoVar M₀ L₀) x' r := by
    change HasDerivAt (fun s ↦ m s / (s * γ s)) _ r
    exact hm_deriv.div ((hasDerivAt_id r).mul hγ_deriv) (mul_pos hr_pos hγ).ne'
  have hρ_nn := polytropicRhoZeroHalf_nonneg 1 hL₀_pos.le μ hr_pos.le
  have hp_nn := polytropicPressZeroHalf_nonneg 1 hL₀_pos.le μ hr_pos.le
  have hq_eq : 1 - 2 * γ r * x = 1 - 2 * m r / r := by
    rw [hx_eq]
    field_simp [hr_pos.ne', hγ.ne']
  have hrx'_eq : r * x' =
      4 * Real.pi * r ^ 2 * ρ r / γ r - x + x ^ 2 / (1 - 2 * γ r * x) - x / γ r +
        4 * Real.pi * x * r ^ 2 * p r / (γ r * (1 - 2 * γ r * x)) := by
    dsimp only [x', m', γ', μ']
    rw [hx_eq, ← hx_eq, hq_eq]
    rw [hx_eq]
    field_simp [hr_pos.ne', hγ.ne', hden_pos.ne']
    ring
  have hnonneg_rho : 0 ≤ 4 * Real.pi * r ^ 2 * ρ r / γ r := by positivity
  have hx_nn : 0 ≤ x := by
    rw [hx_eq]
    positivity
  have hnonneg_p : 0 ≤ 4 * Real.pi * x * r ^ 2 * p r / (γ r * (1 - 2 * γ r * x)) := by
    rw [hq_eq]
    positivity
  set q := m r / r
  have h12q_eq : 1 - 2 * γ r * x = 1 - 2 * q := by
    rw [hq_eq]
    dsimp only [q]
    ring
  have h12q_pos : 0 < 1 - 2 * q := by
    dsimp only [q]
    rw [show 2 * (m r / r) = 2 * m r / r by ring]
    exact hden_pos
  have hx_q : x = q / γ r := by
    rw [hx_eq]
    dsimp only [q]
    ring
  have hterm1_nn : 0 ≤ x ^ 2 / (3 * (1 - 2 * γ r * x)) - (4 / 3) * x ^ 2 := by
    rw [h12q_eq]
    have hinv : 4 ≤ 1 / (1 - 2 * q) := by
      rw [le_div_iff₀ h12q_pos]
      dsimp only [q]
      linarith
    rw [show x ^ 2 / (3 * (1 - 2 * q)) - (4 / 3) * x ^ 2 = (x ^ 2 / 3) * (1 / (1 - 2 * q) - 4) by
      field_simp [h12q_pos.ne']]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hinv)
  have hterm2_nn : 0 ≤ 2 * x ^ 2 / (3 * (1 - 2 * γ r * x)) - x / γ r := by
    rw [h12q_eq, hx_q]
    have hq0 : 0 ≤ q := by
      dsimp only [q]
      positivity
    have hq1 : 0 ≤ 8 * q - 3 := by
      dsimp only [q]
      linarith
    rw [show 2 * (q / γ r) ^ 2 / (3 * (1 - 2 * q)) - q / γ r / γ r =
        q * (8 * q - 3) / (3 * (1 - 2 * q) * γ r ^ 2) by
      field_simp [hγ.ne', h12q_pos.ne']
      ring]
    positivity
  have hquad_ge : (4 / 3) * x ^ 2 - x ≤ -x + x ^ 2 / (1 - 2 * γ r * x) - x / γ r := by
    have h12_ne : 1 - 2 * γ r * x ≠ 0 := by
      rw [h12q_eq]
      exact h12q_pos.ne'
    linarith [show -x + x ^ 2 / (1 - 2 * γ r * x) - x / γ r - ((4 / 3) * x ^ 2 - x) =
        (x ^ 2 / (3 * (1 - 2 * γ r * x)) - (4 / 3) * x ^ 2) +
          (2 * x ^ 2 / (3 * (1 - 2 * γ r * x)) - x / γ r) by
      field_simp [h12_ne, hγ.ne']
      ring]
  have hrx'_ineq : (4 / 3) * x ^ 2 - x ≤ r * x' := by linarith
  have hd_3s : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 r := by simpa using (hasDerivAt_id r).const_mul 3
  set g' := (γ' * m r - γ r * m') / m r ^ 2 - (-4 * 3) / (3 * r) ^ 2
  have hd_inv : HasDerivAt (fun s ↦ γ s / m s - 4 / (3 * s)) g' r :=
    ((hγ_deriv.div hm_deriv hm_pos.ne').sub
      ((hasDerivAt_const r (4 : ℝ)).div hd_3s (by positivity))).congr_deriv (by
        dsimp only [g']
        ring)
  have hg'_eq : g' = (4 / 3 - (r * x' + x) / x ^ 2) / r ^ 2 := by
    dsimp only [g', x']
    rw [hx_eq]
    field_simp [hr_pos.ne', hγ.ne', hm_pos.ne']
    ring
  have hx_pos : 0 < x := by
    rw [hx_eq]
    positivity
  have hg'_nonpos : g' ≤ 0 := by
    rw [hg'_eq]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg r)
    have h43 : 4 / 3 ≤ (r * x' + x) / x ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (sq_pos_of_pos hx_pos)]
      linarith
    linarith
  exact ⟨x', hd_x_mak, hrx'_ineq, g', hd_inv, hg'_nonpos⟩

private theorem makino_exit_upper_bound {M₀ L₀ r₂ R' : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : L_thresh M₀ ≤ L₀)
    (hr₂ : r₂ ∈ Set.Ioc (innerShellRadius M₀ L₀ + shellScale)
      (innerShellRadius M₀ L₀ + 11 * shellScale))
    (hγ_eq : gammaExponent (shellMuSol M₀ L₀) L₀ r₂ = gammaStar (innerShellRadius M₀ L₀))
    (hγ_gt : ∀ s ∈ Set.Ioo (innerShellRadius M₀ L₀ + shellScale) r₂,
      gammaStar (innerShellRadius M₀ L₀) < gammaExponent (shellMuSol M₀ L₀) L₀ s)
    (hr₂_R' : r₂ ≤ R') (hR'_50 : R' ≤ innerShellRadius M₀ L₀ + 50 * shellScale)
    (hγ_pos : ∀ s ∈ Set.Icc r₂ R', 0 < gammaExponent (shellMuSol M₀ L₀) L₀ s) :
    R' < r₂ * makinoVar M₀ L₀ r₂ / (makinoVar M₀ L₀ r₂ - 3 / 4) ∧
      r₂ * makinoVar M₀ L₀ r₂ / (makinoVar M₀ L₀ r₂ - 3 / 4) ≤
        innerShellRadius M₀ L₀ + 50 * shellScale := by
  set R₀ := innerShellRadius M₀ L₀
  obtain ⟨hcrit, hL₀_pos, hR₀_pos, _, hR₀_1000⟩ := thresh_setup hM₀ hL₀
  have hδ_pos := shellScale_pos
  have hδ_lt := shellScale_lt_one
  have hr₂_gt_R₀ : R₀ < r₂ := by linarith [hr₂.1]
  have hr₂_pos : 0 < r₂ := lt_trans hR₀_pos hr₂_gt_R₀
  have hR'_pos : 0 < R' := lt_of_lt_of_le hr₂_pos hr₂_R'
  have hsol := isShellOdeSolOn_shellSol (Rmax := R₀ + 50 * shellScale) hM₀ hcrit
  have hm_r₂ := lemma5_compactness_at_return hM₀ hL₀ hr₂ hγ_eq hγ_gt
  have hγ_r₂_pos : 0 < gammaExponent (shellMuSol M₀ L₀) L₀ r₂ := by
    rw [hγ_eq]
    exact gammaStar_pos hR₀_pos.le
  have hγ_r₂_le : gammaExponent (shellMuSol M₀ L₀) L₀ r₂ ≤ (r₂ - R₀) / R₀ := by
    obtain ⟨h1, h2⟩ := gammaExponent_le_log_and_sub_div hM₀ hcrit (by linarith) hsol
      ⟨hr₂_gt_R₀.le, by linarith [hr₂.2]⟩
    exact h1.trans h2
  have hx_r₂_ge : (2 / 5 : ℝ) * (R₀ / (r₂ - R₀)) ≤ makinoVar M₀ L₀ r₂ := by
    rw [makinoVar_def]
    have h2 : R₀ / (r₂ - R₀) ≤ 1 / gammaExponent (shellMuSol M₀ L₀) L₀ r₂ := by
      have h1 := one_div_le_one_div_of_le hγ_r₂_pos hγ_r₂_le
      rwa [one_div_div] at h1
    have hmul := mul_le_mul hm_r₂ h2 (by positivity) (by positivity)
    simpa only [mul_one_div, div_div] using hmul
  have hx_r₂_big : 16 ≤ makinoVar M₀ L₀ r₂ := by
    have hdiff_le : r₂ - R₀ ≤ 11 := by linarith [hr₂.2]
    have hdiv_ge : (40 : ℝ) ≤ R₀ / (r₂ - R₀) := by
      rw [le_div_iff₀ (by linarith [hr₂.1])]
      linarith
    linarith
  have h1615 : R' ≤ (16 / 15) * r₂ := by linarith [hr₂.2]
  have hcomp_on : ∀ s ∈ Icc r₂ R', 3 / 8 ≤ shellMassSol M₀ L₀ s / s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_of_lt_of_le hr₂_pos hs.1
    have hm_le := monotoneOn_shellMassSol hM₀ hcrit hr₂_gt_R₀.le (hr₂_gt_R₀.le.trans hs.1) hs.1
    have hrat : 15 / 16 ≤ r₂ / s := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) hs_pos]
      linarith [hs.2.trans h1615]
    calc (3 / 8 : ℝ) = (15 / 16) * (2 / 5) := by norm_num
      _ ≤ (r₂ / s) * (shellMassSol M₀ L₀ r₂ / r₂) :=
          mul_le_mul hrat hm_r₂ (by norm_num) (by positivity)
      _ = shellMassSol M₀ L₀ r₂ / s := by field_simp [hr₂_pos.ne', hs_pos.ne']
      _ ≤ shellMassSol M₀ L₀ s / s := div_le_div_of_nonneg_right hm_le hs_pos.le
  let g : ℝ → ℝ :=
    fun s ↦ gammaExponent (shellMuSol M₀ L₀) L₀ s / shellMassSol M₀ L₀ s - 4 / (3 * s)
  have hg_anti : g R' ≤ g r₂ := by
    rcases eq_or_lt_of_le hr₂_R' with rfl | hlt
    · exact le_rfl
    · obtain ⟨hγ_cont, _⟩ := continuousOn_and_hasDerivAt_gammaExponent hL₀_pos hR₀_pos
        ((continuousOn_shellMuSol hM₀ hcrit).mono fun _ h ↦ h.1 : ContinuousOn _ (Icc R₀ R'))
      have hm_ne : ∀ s ∈ Icc r₂ R', shellMassSol M₀ L₀ s ≠ 0 := fun s hs ↦ by
        have hs_pos := lt_of_lt_of_le hr₂_pos hs.1
        have := (le_div_iff₀ hs_pos).mp (hcomp_on s hs)
        linarith
      have hg_cont : ContinuousOn g (Icc r₂ R') :=
        ((hγ_cont.mono (Icc_subset_Icc_left hr₂_gt_R₀.le)).div
          ((continuousOn_shellMassSol hM₀ hcrit).mono fun _ hs ↦ hr₂_gt_R₀.le.trans hs.1)
          hm_ne).sub (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
            fun s hs ↦ by
              have := lt_of_lt_of_le hr₂_pos hs.1
              positivity)
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv g) (convex_Icc r₂ R') hg_cont
        (fun s hs ↦ ?_) (fun s hs ↦ ?_) (left_mem_Icc.mpr hr₂_R') (right_mem_Icc.mpr hr₂_R')
        hr₂_R'
      · rw [interior_Icc] at hs
        obtain ⟨_, _, _, g', hg', _⟩ := makino_riccati_ineq hM₀ hcrit (lt_trans hr₂_gt_R₀ hs.1)
          (hγ_pos s (Ioo_subset_Icc_self hs)) (hcomp_on s (Ioo_subset_Icc_self hs))
        rw [hg'.deriv]
        exact hg'.hasDerivWithinAt
      · rw [interior_Icc] at hs
        obtain ⟨_, _, _, g', hg', hg'_np⟩ := makino_riccati_ineq hM₀ hcrit
          (lt_trans hr₂_gt_R₀ hs.1) (hγ_pos s (Ioo_subset_Icc_self hs))
          (hcomp_on s (Ioo_subset_Icc_self hs))
        rwa [hg'.deriv]
  have hm_r₂_pos : 0 < shellMassSol M₀ L₀ r₂ := by
    have := (le_div_iff₀ hr₂_pos).mp hm_r₂
    linarith
  have hm_R'_pos : 0 < shellMassSol M₀ L₀ R' := by
    have := (le_div_iff₀ hR'_pos).mp (hcomp_on R' (right_mem_Icc.mpr hr₂_R'))
    linarith
  have hg_R'_gt : -(4 / (3 * R')) < g R' := by
    have := div_pos (hγ_pos R' (right_mem_Icc.mpr hr₂_R')) hm_R'_pos
    dsimp only [g]
    linarith
  have hg_r₂_eq : g r₂ = 1 / (r₂ * makinoVar M₀ L₀ r₂) - 4 / (3 * r₂) := by
    dsimp only [g]
    rw [makinoVar_def]
    field_simp [hr₂_pos.ne', hγ_r₂_pos.ne', hm_r₂_pos.ne']
  have hden_pos : 0 < makinoVar M₀ L₀ r₂ - 3 / 4 := by linarith
  have hR'_lt : R' < r₂ * makinoVar M₀ L₀ r₂ / (makinoVar M₀ L₀ r₂ - 3 / 4) := by
    have hcomb :
        4 * (makinoVar M₀ L₀ r₂ - 3 / 4) / (3 * r₂ * makinoVar M₀ L₀ r₂) < 4 / (3 * R') := by
      rw [← show 4 / (3 * r₂) - 1 / (r₂ * makinoVar M₀ L₀ r₂) =
        4 * (makinoVar M₀ L₀ r₂ - 3 / 4) / (3 * r₂ * makinoVar M₀ L₀ r₂) by
          field_simp [hr₂_pos.ne', show makinoVar M₀ L₀ r₂ ≠ 0 by linarith]]
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hcomb
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hr₂_bound : r₂ * makinoVar M₀ L₀ r₂ / (makinoVar M₀ L₀ r₂ - 3 / 4) ≤
      R₀ + 50 * shellScale := by
    have hdiff_eq : r₂ * makinoVar M₀ L₀ r₂ / (makinoVar M₀ L₀ r₂ - 3 / 4) - r₂ =
        (3 / 4) * r₂ / (makinoVar M₀ L₀ r₂ - 3 / 4) := by
      rw [eq_div_iff hden_pos.ne', sub_mul, div_mul_cancel₀ _ hden_pos.ne']
      ring
    have hx2 : (2 / 5 : ℝ) * R₀ ≤ (r₂ - R₀) * makinoVar M₀ L₀ r₂ := by
      have h1 : (2 / 5 : ℝ) * R₀ / (r₂ - R₀) ≤ makinoVar M₀ L₀ r₂ := by
        simpa only [mul_div_assoc] using hx_r₂_ge
      rw [div_le_iff₀ (by linarith [hr₂.1])] at h1
      linarith
    have h1 : r₂ - R₀ ≤ 11 := by linarith [hr₂.2]
    have hden_ge : 3 / 4 ≤ (15 / 8 : ℝ) * (r₂ - R₀) * (makinoVar M₀ L₀ r₂ - 3 / 4) := by nlinarith
    have hfrac_le : (3 / 4 : ℝ) * r₂ / (makinoVar M₀ L₀ r₂ - 3 / 4) ≤ 3 * (r₂ - R₀) := by
      rw [div_le_iff₀ hden_pos]
      have hr₂_le : r₂ ≤ 101 / 100 * R₀ := by linarith
      nlinarith
    linarith [hr₂.2]
  exact ⟨hR'_lt, hr₂_bound⟩

/-- Deterministic outer shell radius `R₁` defined as the first zero of `γ` on
`[R₀ + δ, R₀ + 50 δ]`. -/
noncomputable def outerShellRadius (M₀ L₀ : ℝ) : ℝ :=
  sInf {r ∈ Set.Icc (innerShellRadius M₀ L₀ + shellScale)
    (innerShellRadius M₀ L₀ + 50 * shellScale) |
    gammaExponent (shellMuSol M₀ L₀) L₀ r ≤ 0}

theorem outerShellRadius_def (M₀ L₀ : ℝ) :
    outerShellRadius M₀ L₀ =
      sInf {r ∈ Set.Icc (innerShellRadius M₀ L₀ + shellScale)
        (innerShellRadius M₀ L₀ + 50 * shellScale) |
        gammaExponent (shellMuSol M₀ L₀) L₀ r ≤ 0} := by rfl

/-- Fundamental properties of `outerShellRadius M₀ L₀` (`R₁`) for `M₀ ≥ 0` and `L₀ ≥ L_thresh M₀`:
- `R₀ + δ < R₁ ≤ R₀ + 50 δ`, with `r₂ < R₁ ≤ r₂ x(r₂) / (x(r₂) - 3 / 4)`,
- `γ(R₁) = 0` and `γ > 0` everywhere on `(R₀, R₁)`,
- strict positivity of `ρ, p, p_T` on `(R₀, R₁)` and vanishing at `R₀` and `R₁`,
- `3 / 4 ≤ 2 m(R₁) / R₁` (hence `R₁ < photonSphereRadius (m R₁)`), `M₀ < m(R₁)`, and
  `γ'(R₁) < 0`. -/
theorem outerShellRadius_spec {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀) :
    let R₀ := innerShellRadius M₀ L₀
    let R₁ := outerShellRadius M₀ L₀
    let μ := shellMuSol M₀ L₀
    let m := shellMassSol M₀ L₀
    R₀ + shellScale < R₁ ∧ R₁ ≤ R₀ + 50 * shellScale ∧
      gammaExponent μ L₀ R₁ = 0 ∧
      (∀ r ∈ Set.Ioo R₀ R₁, 0 < gammaExponent μ L₀ r) ∧
      (∀ r ∈ Set.Ioo R₀ R₁,
        0 < polytropicRhoZeroHalf 1 L₀ μ r ∧
          0 < polytropicPressZeroHalf 1 L₀ μ r ∧
          0 < polytropicTangPressZeroHalf 1 L₀ μ r) ∧
      (polytropicRhoZeroHalf 1 L₀ μ R₀ = 0 ∧
        polytropicPressZeroHalf 1 L₀ μ R₀ = 0 ∧
        polytropicTangPressZeroHalf 1 L₀ μ R₀ = 0) ∧
      (polytropicRhoZeroHalf 1 L₀ μ R₁ = 0 ∧
        polytropicPressZeroHalf 1 L₀ μ R₁ = 0 ∧
        polytropicTangPressZeroHalf 1 L₀ μ R₁ = 0) ∧
      3 / 4 ≤ 2 * m R₁ / R₁ ∧ R₁ < photonSphereRadius (m R₁) ∧
      M₀ < m R₁ ∧ deriv (gammaExponent μ L₀) R₁ < 0 := by
  intro R₀ R₁ μ m
  obtain ⟨hcrit, hL₀_pos, hR₀_pos, hR₀_big, hR₀_1000⟩ := thresh_setup hM₀ hL₀
  have hδ_pos := shellScale_pos
  have hδ_lt := shellScale_lt_one
  have hsol := isShellOdeSolOn_shellSol (Rmax := R₀ + 50 * shellScale) hM₀ hcrit
  obtain ⟨r₂, hr₂_mem, hr₂_eq, hr₂_gt⟩ := exists_return_radius_le hM₀ hL₀ hsol
  obtain ⟨hγ_on_I₁, hγ_r₁⟩ := gamma_ge_on_I₁ hM₀ hL₀ hsol
  have hγ_on_r₂ : ∀ s ∈ Icc (R₀ + shellScale) r₂, 0 < gammaExponent μ L₀ s := fun s hs ↦ by
    have hstar := gammaStar_pos hR₀_pos.le
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · exact lt_of_lt_of_le hstar hγ_r₁
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · rwa [hr₂_eq]
      · exact lt_trans hstar (hr₂_gt s ⟨hgt, hlt⟩)
  have hγ_on_I₁' : ∀ s ∈ Ioc R₀ (R₀ + shellScale), 0 < gammaExponent μ L₀ s := fun s hs ↦
    lt_of_lt_of_le (div_pos (sub_pos.mpr hs.1) (by linarith [lt_trans hR₀_pos hs.1]))
      (hγ_on_I₁ s ⟨hs.1.le, hs.2⟩)
  let S : Set ℝ :=
    {r ∈ Icc (R₀ + shellScale) (R₀ + 50 * shellScale) | gammaExponent μ L₀ r ≤ 0}
  have hR₁_eq : R₁ = sInf S := outerShellRadius_def M₀ L₀
  have hS_ne : S.Nonempty := by
    by_contra! h_empty
    have hR'_pos : ∀ s ∈ Icc r₂ (R₀ + 50 * shellScale), 0 < gammaExponent μ L₀ s := fun s hs ↦ by
      by_contra! hnp
      exact Set.notMem_empty s (h_empty ▸ ⟨⟨hr₂_mem.1.le.trans hs.1, hs.2⟩, hnp⟩)
    obtain ⟨hbad, _⟩ := makino_exit_upper_bound hM₀ hL₀ hr₂_mem hr₂_eq hr₂_gt
      (by linarith [hr₂_mem.2]) le_rfl hR'_pos
    linarith
  have hS_bdd : BddBelow S := ⟨R₀ + shellScale, fun _ hs ↦ hs.1.1⟩
  have hμ_50 : ContinuousOn μ (Icc R₀ (R₀ + 50 * shellScale)) :=
    (continuousOn_shellMuSol hM₀ hcrit).mono fun _ h ↦ h.1
  obtain ⟨hγ_cont, _⟩ := continuousOn_and_hasDerivAt_gammaExponent hL₀_pos hR₀_pos hμ_50
  have hS_closed : IsClosed S :=
    (hγ_cont.mono (Icc_subset_Icc_left (by linarith))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hR₁_S : R₁ ∈ S := hR₁_eq ▸ hS_closed.csInf_mem hS_ne hS_bdd
  have hR₁_mem := hR₁_S.1
  have hR₁_gt_r₂ : r₂ < R₁ := by
    by_contra! hle
    linarith [hγ_on_r₂ R₁ ⟨hR₁_mem.1, hle⟩, hR₁_S.2]
  have hR₁_gt : R₀ + shellScale < R₁ := lt_trans hr₂_mem.1 hR₁_gt_r₂
  have hγ_oo : ∀ r ∈ Ioo R₀ R₁, 0 < gammaExponent μ L₀ r := fun r hr ↦ by
    rcases le_or_gt r (R₀ + shellScale) with h1 | h1
    · exact hγ_on_I₁' r ⟨hr.1, h1⟩
    · rcases le_or_gt r r₂ with h2 | h2
      · exact hγ_on_r₂ r ⟨h1.le, h2⟩
      · by_contra! hnp
        have hmem : r ∈ S := ⟨⟨by linarith, hr.2.le.trans hR₁_mem.2⟩, hnp⟩
        exact not_lt_of_ge (hR₁_eq ▸ csInf_le hS_bdd hmem) hr.2
  have hγ_R₁_ge : 0 ≤ gammaExponent μ L₀ R₁ := by
    by_contra! hneg
    obtain ⟨η, _, hη⟩ := Metric.continuousWithinAt_iff.mp
      (hγ_cont R₁ ⟨by linarith, hR₁_mem.2⟩) (-gammaExponent μ L₀ R₁) (neg_pos.mpr hneg)
    set s := max ((R₀ + R₁) / 2) (R₁ - η / 2)
    have hs_gt : R₀ < s := lt_max_of_lt_left (by linarith)
    have hs_lt : s < R₁ := max_lt (by linarith) (by linarith)
    have hdist : dist s R₁ < η := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
      linarith [le_max_right ((R₀ + R₁) / 2) (R₁ - η / 2)]
    have hclose := hη ⟨hs_gt.le, hs_lt.le.trans hR₁_mem.2⟩ hdist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).2, hγ_oo s ⟨hs_gt, hs_lt⟩]
  have hγ_R₁_eq : gammaExponent μ L₀ R₁ = 0 := le_antisymm hR₁_S.2 hγ_R₁_ge
  have hr₂_gt_R₀ : R₀ < r₂ := by linarith [hr₂_mem.1]
  have hr₂_pos : 0 < r₂ := lt_trans hR₀_pos hr₂_gt_R₀
  have hR₁_pos : 0 < R₁ := lt_trans hr₂_pos hR₁_gt_r₂
  have hm_R₁_comp : 3 / 8 ≤ m R₁ / R₁ := by
    have hm_r₂ := lemma5_compactness_at_return hM₀ hL₀ hr₂_mem hr₂_eq hr₂_gt
    have hr₁_ge : R₀ ≤ R₁ := hr₂_gt_R₀.le.trans hR₁_gt_r₂.le
    have hm_le := monotoneOn_shellMassSol hM₀ hcrit hr₂_gt_R₀.le hr₁_ge hR₁_gt_r₂.le
    have hrat : 15 / 16 ≤ r₂ / R₁ := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 16) hR₁_pos]
      linarith [hr₂_mem.1, hR₁_mem.2]
    calc (3 / 8 : ℝ) = (15 / 16) * (2 / 5) := by norm_num
      _ ≤ (r₂ / R₁) * (m r₂ / r₂) := mul_le_mul hrat hm_r₂ (by norm_num) (by positivity)
      _ = m r₂ / R₁ := by field_simp [hr₂_pos.ne', hR₁_pos.ne']
      _ ≤ m R₁ / R₁ := div_le_div_of_nonneg_right hm_le hR₁_pos.le
  have h34_comp : 3 / 4 ≤ 2 * m R₁ / R₁ := by
    rw [show 2 * m R₁ / R₁ = 2 * (m R₁ / R₁) by ring]
    linarith
  have hphoton : R₁ < photonSphereRadius (m R₁) := by
    rw [photonSphereRadius_def]
    have := (le_div_iff₀ hR₁_pos).mp h34_comp
    linarith
  have hM₀_lt : M₀ < m R₁ := by
    have hmul := (le_div_iff₀ hR₁_pos).mp h34_comp
    have hM₀_le : 2 * M₀ / R₀ ≤ 1 / (10 : ℝ) ^ 9 := by
      rw [div_le_div_iff₀ hR₀_pos (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 9)]
      linarith
    have h1 := (div_le_iff₀ hR₀_pos).mp hM₀_le
    linarith [hR₁_mem.1]
  have hmatter_pos : ∀ r ∈ Set.Ioo R₀ R₁,
      0 < polytropicRhoZeroHalf 1 L₀ μ r ∧ 0 < polytropicPressZeroHalf 1 L₀ μ r ∧
        0 < polytropicTangPressZeroHalf 1 L₀ μ r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_trans hR₀_pos hr.1
    have ht_gt1 : 1 < r * 1 * Real.exp (-μ r) / Real.sqrt L₀ := by
      rw [mul_one, ← exp_gammaExponent hL₀_pos hr_pos]
      exact Real.one_lt_exp_iff.mpr (hγ_oo r hr)
    have hnot : ¬ r * 1 * Real.exp (-μ r) ≤ Real.sqrt L₀ := fun hle ↦ by
      linarith [(div_le_one (Real.sqrt_pos.mpr hL₀_pos)).mpr hle]
    have hL₀r : 0 < (L₀ / r ^ 2) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    set t := r * 1 * Real.exp (-μ r) / Real.sqrt L₀
    have ht_pos : 0 < t := by positivity
    have ht1 : 0 < t - 1 := sub_pos.mpr ht_gt1
    refine ⟨?_, ?_, ?_⟩
    · rw [polytropicRhoZeroHalf_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      positivity
    · rw [polytropicPressZeroHalf_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      positivity
    · rw [polytropicTangPressZeroHalf_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      positivity
  have hinit_zero : polytropicRhoZeroHalf 1 L₀ μ R₀ = 0 ∧
      polytropicPressZeroHalf 1 L₀ μ R₀ = 0 ∧ polytropicTangPressZeroHalf 1 L₀ μ R₀ = 0 := by
    have h := gammaExponent_and_matter_init_eq_zero hM₀ hcrit hsol
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  have hR₁_zero := matter_eq_zero_of_gamma_nonpos hL₀_pos hR₁_pos hγ_R₁_eq.le
  have hdγ_neg : deriv (gammaExponent μ L₀) R₁ < 0 := by
    have hR₁_gt_R₀ : R₀ < R₁ := by linarith [hR₁_mem.1]
    have hd_μ := hasDerivAt_shellMuSol hM₀ hcrit hR₁_gt_R₀
    obtain ⟨_, hγ_deriv'⟩ := continuousOn_and_hasDerivAt_gammaExponent hL₀_pos hR₀_pos
      ((continuousOn_shellMuSol hM₀ hcrit).mono fun _ h ↦ h.1 : ContinuousOn μ (Icc R₀ (R₁ + 1)))
    have hd_γ := hγ_deriv' R₁ ⟨hR₁_gt_R₀, by linarith⟩ _ hd_μ
    rw [hd_γ.deriv, hR₁_zero.2.1, mul_zero, add_zero]
    have h12_pos : 0 < 1 - 2 * m R₁ / R₁ := by
      linarith [shellMassSol_compactness_lt hM₀ hcrit R₁ hR₁_gt_R₀.le]
    have hid :
        R₁ * ((m R₁ / R₁ ^ 2) / (1 - 2 * m R₁ / R₁)) = (m R₁ / R₁) / (1 - 2 * m R₁ / R₁) := by
      field_simp [hR₁_pos.ne', h12_pos.ne']
    have hmul : 3 / 2 ≤ (m R₁ / R₁) / (1 - 2 * m R₁ / R₁) := by
      rw [le_div_iff₀ h12_pos]
      have h34' : 3 / 4 ≤ 2 * (m R₁ / R₁) := by
        rw [show 2 * (m R₁ / R₁) = 2 * m R₁ / R₁ by ring]
        exact h34_comp
      linarith
    have hdiv_ge : (3 / 2) / R₁ ≤ (m R₁ / R₁ ^ 2) / (1 - 2 * m R₁ / R₁) := by
      rw [div_le_iff₀' hR₁_pos, hid]
      exact hmul
    dsimp only [m] at hdiv_ge
    linarith [div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 3 / 2) hR₁_pos]
  exact ⟨hR₁_gt, hR₁_mem.2, hγ_R₁_eq, hγ_oo, hmatter_pos, hinit_zero, hR₁_zero,
    h34_comp, hphoton, hM₀_lt, hdγ_neg⟩

/-- Explicit Makino upper bound `r₂ < R₁ ≤ r₂ x(r₂) / (x(r₂) - 3 / 4)` for `M₀ ≥ 0`,
`L₀ ≥ L_thresh M₀`, and any first return radius `r₂ ∈ (R₀ + δ, R₀ + 11 δ]`. -/
theorem outerShellRadius_le_makino_exit {M₀ L₀ r₂ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : L_thresh M₀ ≤ L₀)
    (hr₂ : r₂ ∈ Set.Ioc (innerShellRadius M₀ L₀ + shellScale)
      (innerShellRadius M₀ L₀ + 11 * shellScale))
    (hγ_eq : gammaExponent (shellMuSol M₀ L₀) L₀ r₂ = gammaStar (innerShellRadius M₀ L₀))
    (hγ_gt : ∀ s ∈ Set.Ioo (innerShellRadius M₀ L₀ + shellScale) r₂,
      gammaStar (innerShellRadius M₀ L₀) < gammaExponent (shellMuSol M₀ L₀) L₀ s) :
    r₂ < outerShellRadius M₀ L₀ ∧
      outerShellRadius M₀ L₀ ≤ r₂ * makinoVar M₀ L₀ r₂ / (makinoVar M₀ L₀ r₂ - 3 / 4) := by
  obtain ⟨hcrit, _, hR₀_pos, _, _⟩ := thresh_setup hM₀ hL₀
  have hspec := outerShellRadius_spec hM₀ hL₀
  set R₁ := outerShellRadius M₀ L₀
  have hγ_r₂_nn : 0 < gammaExponent (shellMuSol M₀ L₀) L₀ r₂ := by
    rw [hγ_eq]
    exact gammaStar_pos hR₀_pos.le
  have hr₂_lt : r₂ < R₁ := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [hspec.2.2.1]
    · have := hγ_gt R₁ ⟨hspec.1, hlt⟩
      have := gammaStar_pos hR₀_pos.le
      linarith [hspec.2.2.1]
  refine ⟨hr₂_lt, le_of_tendsto (f := fun s : ℝ ↦ s)
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio R₁) tendsto_id) ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hr₂_lt] with s hs
  have hpos_on : ∀ t ∈ Icc r₂ s, 0 < gammaExponent (shellMuSol M₀ L₀) L₀ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact hγ_r₂_nn
    · exact hspec.2.2.2.1 t ⟨by linarith [hr₂.1, shellScale_pos], lt_of_le_of_lt ht.2 hs.2⟩
  exact (makino_exit_upper_bound hM₀ hL₀ hr₂ hγ_eq hγ_gt hs.1.le
    (hs.2.le.trans hspec.2.1) hpos_on).1.le

end MakinoExitAndOuterRadius

/-! ### 5. Thin-Shell Limit, Buchdahl Saturation, and Theorem 2 -/

section ThinShellAndTheoremTwo

/-- Glued shell mass profile equal to `shellMassSol M₀ L₀ r` on `r ≤ R₁` and constant `m(R₁)`
for `r > R₁`. -/
noncomputable def gluedShellMass (M₀ L₀ r : ℝ) : ℝ :=
  if r ≤ outerShellRadius M₀ L₀ then shellMassSol M₀ L₀ r
  else shellMassSol M₀ L₀ (outerShellRadius M₀ L₀)

theorem gluedShellMass_def (M₀ L₀ r : ℝ) :
    gluedShellMass M₀ L₀ r =
      if r ≤ outerShellRadius M₀ L₀ then shellMassSol M₀ L₀ r
      else shellMassSol M₀ L₀ (outerShellRadius M₀ L₀) := by rfl

private theorem tendsto_angularMomentumOfRadius_atTop {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    Tendsto (angularMomentumOfRadius M₀) atTop atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨max (B + 1) (3 * M₀ + 1), fun R₀ hR₀ ↦ ?_⟩
  have h1 := le_trans (le_max_right (B + 1) (3 * M₀ + 1)) hR₀
  have hB := le_trans (le_max_left (B + 1) (3 * M₀ + 1)) hR₀
  have hR2 : R₀ ≤ R₀ ^ 2 := by nlinarith
  rw [angularMomentumOfRadius_def, le_div_iff₀ (by linarith : 0 < R₀ - 2 * M₀)]
  nlinarith

private theorem compactnessRatio_gluedShellMass_lt {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : L_thresh M₀ ≤ L₀) :
    compactnessRatio (gluedShellMass M₀ L₀) (innerShellRadius M₀ L₀) < 8 / 9 ∧
      BddAbove
        ((fun r ↦ 2 * gluedShellMass M₀ L₀ r / r) '' Set.Ici (innerShellRadius M₀ L₀)) := by
  have hcrit := lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀
  have hR₀_pos := innerShellRadius_pos hM₀ hcrit
  have hR₁_ge : innerShellRadius M₀ L₀ ≤ outerShellRadius M₀ L₀ := by
    linarith [(outerShellRadius_spec hM₀ hL₀).1, shellScale_pos]
  refine compactnessRatio_lt_eight_ninths hR₀_pos hR₁_ge
    (((continuousOn_shellMassSol hM₀ hcrit).mono Icc_subset_Ici_self).congr fun r hr ↦ by
      rw [gluedShellMass_def, ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h])
    (fun r hr ↦ by
      rw [gluedShellMass_def, ite_eq_left_iff.mpr fun h ↦ absurd hr.2 h]
      exact shellMassSol_compactness_lt hM₀ hcrit r hr.1)
    (fun r hr ↦ by
      rcases eq_or_lt_of_le hr with rfl | hlt
      · rfl
      · rw [gluedShellMass_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt),
          gluedShellMass_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h])
    (by
      rw [gluedShellMass_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      exact le_trans hM₀ (shellMassSol_ge_M₀ hM₀ hcrit hR₁_ge))

/-- Thin-shell limit (11): `R₁ / R₀ → 1` as `L₀ → ∞`. -/
theorem tendsto_outerShellRadius_div_innerShellRadius {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    Tendsto (fun L₀ ↦ outerShellRadius M₀ L₀ / innerShellRadius M₀ L₀) atTop (𝓝 1) := by
  have hsup : Tendsto (fun L₀ ↦ 1 + (50 * shellScale) / innerShellRadius M₀ L₀) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_innerShellRadius_atTop hM₀))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup ?_ ?_
  · filter_upwards [eventually_ge_atTop (L_thresh M₀)] with L₀ hL₀
    have hR₀_pos := innerShellRadius_pos hM₀
      (lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀)
    have hδ := shellScale_pos
    exact (one_le_div hR₀_pos).mpr (by linarith [(outerShellRadius_spec hM₀ hL₀).1])
  · filter_upwards [eventually_ge_atTop (L_thresh M₀)] with L₀ hL₀
    have hR₀_pos := innerShellRadius_pos hM₀
      (lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀)
    rw [← div_self hR₀_pos.ne', ← add_div]
    exact div_le_div_of_nonneg_right (outerShellRadius_spec hM₀ hL₀).2.1 hR₀_pos.le

private theorem tendsto_atTop_of_innerShellRadius {M₀ : ℝ} (hM₀ : 0 ≤ M₀) {f : ℝ → ℝ → ℝ}
    {a : ℝ} (hf : Tendsto (fun L₀ ↦ f L₀ (innerShellRadius M₀ L₀)) atTop (𝓝 a)) :
    Tendsto (fun R₀ ↦ f (angularMomentumOfRadius M₀ R₀) R₀) atTop (𝓝 a) := by
  refine (hf.comp (tendsto_angularMomentumOfRadius_atTop hM₀)).congr' ?_
  filter_upwards [eventually_gt_atTop (3 * M₀)] with R₀ hR₀
  dsimp only [Function.comp_def]
  rw [innerShellRadius_angularMomentumOfRadius hM₀ hR₀]

/-- Thin-shell limit in the `R₀ → ∞` parameterization using `angularMomentumOfRadius M₀ R₀`. -/
theorem tendsto_outerShellRadius_div_self_atTop {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    Tendsto (fun R₀ ↦ outerShellRadius M₀ (angularMomentumOfRadius M₀ R₀) / R₀) atTop (𝓝 1) :=
  tendsto_atTop_of_innerShellRadius hM₀ (f := fun L₀ R₀ ↦ outerShellRadius M₀ L₀ / R₀)
    (tendsto_outerShellRadius_div_innerShellRadius hM₀)

/-- Buchdahl compactness saturation `2 m(R₁) / R₁ → 8 / 9` as `L₀ → ∞`. -/
theorem tendsto_two_mul_mass_div_outerShellRadius {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    Tendsto
      (fun L₀ ↦ 2 * shellMassSol M₀ L₀ (outerShellRadius M₀ L₀) / outerShellRadius M₀ L₀)
      atTop (𝓝 (8 / 9)) := by
  have h_u : Tendsto
      (fun L₀ ↦ Real.sqrt (1 - 2 * (shellMassSol M₀ L₀ (outerShellRadius M₀ L₀) /
        outerShellRadius M₀ L₀))) atTop (𝓝 (1 / 3)) := by
    have h_rat :
        Tendsto (fun L₀ ↦ innerShellRadius M₀ L₀ / outerShellRadius M₀ L₀) atTop (𝓝 1) := by
      simpa using (tendsto_outerShellRadius_div_innerShellRadius hM₀).inv₀ one_ne_zero
    have h_arg : Tendsto (fun L₀ ↦ shellMuSol M₀ L₀ (innerShellRadius M₀ L₀) -
        shellMuSol M₀ L₀ (outerShellRadius M₀ L₀)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun L₀ ↦ -(80000 * (50 * shellScale) / innerShellRadius M₀ L₀))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop (tendsto_innerShellRadius_atTop hM₀)).neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (L_thresh M₀)] with L₀ hL₀
        have hspec := outerShellRadius_spec hM₀ hL₀
        have hδ := shellScale_pos
        have hμ := shellMuSol_sub_init_le_on_shell hM₀ hL₀ ⟨by linarith [hspec.1], hspec.2.1⟩
        have hR₀_pos := innerShellRadius_pos hM₀
          (lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀)
        have h1 : 80000 * (outerShellRadius M₀ L₀ - innerShellRadius M₀ L₀) /
            innerShellRadius M₀ L₀ ≤ 80000 * (50 * shellScale) / innerShellRadius M₀ L₀ := by
          gcongr
          linarith [hspec.2.1]
        linarith [hμ.2]
      · filter_upwards [eventually_ge_atTop (L_thresh M₀)] with L₀ hL₀
        have hspec := outerShellRadius_spec hM₀ hL₀
        have hδ := shellScale_pos
        linarith [(shellMuSol_sub_init_le_on_shell hM₀ hL₀ ⟨by linarith [hspec.1], hspec.2.1⟩).1]
    have h_exp : Tendsto (fun L₀ ↦ Real.exp (shellMuSol M₀ L₀ (innerShellRadius M₀ L₀) -
        shellMuSol M₀ L₀ (outerShellRadius M₀ L₀))) atTop (𝓝 1) := by
      rw [← Real.exp_zero]
      exact Real.continuous_exp.continuousAt.tendsto.comp h_arg
    have h_u₀ :
        Tendsto (fun L₀ ↦ Real.sqrt (1 - 2 * M₀ / innerShellRadius M₀ L₀)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun L₀ ↦ 1 - 2 * M₀ / innerShellRadius M₀ L₀) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := 2 * M₀)).div_atTop (tendsto_innerShellRadius_atTop hM₀))
      simpa using h1.sqrt
    have h_err : Tendsto (fun L₀ ↦
        (4 * ((1 - (innerShellRadius M₀ L₀ / outerShellRadius M₀ L₀) *
          Real.exp (shellMuSol M₀ L₀ (innerShellRadius M₀ L₀) -
            shellMuSol M₀ L₀ (outerShellRadius M₀ L₀))) +
          (1 - Real.sqrt (1 - 2 * M₀ / innerShellRadius M₀ L₀)))) * 2) atTop (𝓝 0) := by
      have hlim : (4 * (((1 : ℝ) - 1 * 1) + (1 - 1))) * 2 = 0 := by ring
      rw [← hlim]
      exact (((tendsto_const_nhds.sub (h_rat.mul h_exp)).add
        (tendsto_const_nhds.sub h_u₀)).const_mul 4).mul_const 2
    have h_diff : Tendsto
        (fun L₀ ↦ Real.sqrt (1 - 2 * (shellMassSol M₀ L₀ (outerShellRadius M₀ L₀) /
          outerShellRadius M₀ L₀)) - 1 / 3) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_err ?_ ?_
      · filter_upwards [eventually_ge_atTop (L_thresh M₀)] with L₀ hL₀
        have hcrit := lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀
        have hδ := shellScale_pos
        have hcomp := shellMassSol_compactness_lt hM₀ hcrit (outerShellRadius M₀ L₀)
          (by linarith [(outerShellRadius_spec hM₀ hL₀).1])
        have hsq : (1 / 3 : ℝ) ^ 2 < 1 - 2 * (shellMassSol M₀ L₀ (outerShellRadius M₀ L₀) /
            outerShellRadius M₀ L₀) := by
          rw [mul_div_assoc']
          linarith
        linarith [Real.lt_sqrt_of_sq_lt hsq]
      · filter_upwards [eventually_ge_atTop (L_thresh M₀)] with L₀ hL₀
        obtain ⟨hcrit, _, hR₀_pos, _, _⟩ := thresh_setup hM₀ hL₀
        have hspec := outerShellRadius_spec hM₀ hL₀
        have hδ := shellScale_pos
        have hR₁_ge : innerShellRadius M₀ L₀ ≤ outerShellRadius M₀ L₀ := by linarith [hspec.1]
        have hdef := buchdahl_tov_deficit_ineq hM₀ hcrit hR₁_ge
        dsimp only at hdef
        set u := Real.sqrt (1 - 2 * (shellMassSol M₀ L₀ (outerShellRadius M₀ L₀) /
          outerShellRadius M₀ L₀))
        set u₀ := Real.sqrt (1 - 2 * M₀ / innerShellRadius M₀ L₀)
        set α := (innerShellRadius M₀ L₀ / outerShellRadius M₀ L₀) *
          Real.exp (shellMuSol M₀ L₀ (innerShellRadius M₀ L₀) -
            shellMuSol M₀ L₀ (outerShellRadius M₀ L₀))
        rw [hspec.2.2.2.2.2.2.1.2.1, mul_zero] at hdef
        have hcomp := shellMassSol_compactness_lt hM₀ hcrit (outerShellRadius M₀ L₀) hR₁_ge
        have h12_pos : 0 < 1 - 2 * (shellMassSol M₀ L₀ (outerShellRadius M₀ L₀) /
            outerShellRadius M₀ L₀) := by
          rw [mul_div_assoc']
          linarith
        have hu_sq : u ^ 2 = 1 - 2 * (shellMassSol M₀ L₀ (outerShellRadius M₀ L₀) /
            outerShellRadius M₀ L₀) := Real.sq_sqrt h12_pos.le
        have hu_le : u ≤ 1 / 2 := by
          have h34 := hspec.2.2.2.2.2.2.2.1
          rw [← mul_div_assoc'] at h34
          refine le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) ?_
          rw [hu_sq]
          linarith
        have hu_gt : 1 / 3 < u := by
          rw [← mul_div_assoc'] at hcomp
          exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by linarith : (1 / 3) ^ 2 < u ^ 2)
        have hR₁_pos : 0 < outerShellRadius M₀ L₀ := by linarith [hR₀_pos, hR₁_ge]
        have hα_le : α ≤ 1 := by
          have h1 := (div_le_one hR₁_pos).mpr hR₁_ge
          have h2 : Real.exp (shellMuSol M₀ L₀ (innerShellRadius M₀ L₀) -
              shellMuSol M₀ L₀ (outerShellRadius M₀ L₀)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (sub_nonpos.mpr (shellMuSol_ge_init hM₀ hcrit hR₁_ge))
          calc α ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
            _ = 1 := one_mul 1
        have hα_nn : 0 ≤ α := mul_nonneg (div_nonneg hR₀_pos.le hR₁_pos.le) (Real.exp_pos _).le
        have h1u0_nn : (0 : ℝ) ≤ 1 - u₀ := by
          linarith [Real.sqrt_le_one.mpr (sub_le_self (1 : ℝ)
            (div_nonneg (mul_nonneg zero_le_two hM₀) hR₀_pos.le))]
        have h1u_le : u * (1 - u) ≤ 1 := by nlinarith
        have h1 : 4 * (1 - α) * u * (1 - u) ≤ 4 * (1 - α) := by nlinarith [sub_nonneg.mpr hα_le]
        have h2 : 4 * α * u * (1 - u₀) ≤ 4 * (1 - u₀) := by
          have : 4 * α * u ≤ 4 := by nlinarith
          exact mul_le_mul_of_nonneg_right this h1u0_nn
        have hleft_ge : (1 / 2 : ℝ) * (3 * u - 1) ≤ (1 - u) * (3 * u - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
    simpa using h_diff.add_const (1 / 3 : ℝ)
  have h_sq : Tendsto
      (fun L₀ ↦ 1 - (Real.sqrt (1 - 2 * (shellMassSol M₀ L₀ (outerShellRadius M₀ L₀) /
        outerShellRadius M₀ L₀))) ^ 2) atTop (𝓝 (8 / 9)) := by
    have h : Tendsto (fun L₀ ↦ (1 : ℝ) - (Real.sqrt (1 - 2 *
        (shellMassSol M₀ L₀ (outerShellRadius M₀ L₀) / outerShellRadius M₀ L₀))) ^ 2)
        atTop (𝓝 ((1 : ℝ) - (1 / 3) ^ 2)) := tendsto_const_nhds.sub (h_u.pow 2)
    norm_num at h
    exact h
  refine h_sq.congr' ?_
  filter_upwards [eventually_ge_atTop (L_thresh M₀)] with L₀ hL₀
  have hcrit := lt_of_lt_of_le (criticalAngularMomentum_lt_L_thresh M₀) hL₀
  have hδ := shellScale_pos
  have hcomp := shellMassSol_compactness_lt hM₀ hcrit (outerShellRadius M₀ L₀)
    (by linarith [(outerShellRadius_spec hM₀ hL₀).1])
  rw [← mul_div_assoc'] at hcomp
  rw [Real.sq_sqrt (by linarith)]
  ring

/-- **Buchdahl saturation for the glued shell**: `compactnessRatio (gluedShellMass M₀ L₀) R₀`
tends to `8 / 9` as `L₀ → ∞`. -/
theorem tendsto_gluedShell_compactnessRatio {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    Tendsto
      (fun L₀ ↦ compactnessRatio (gluedShellMass M₀ L₀) (innerShellRadius M₀ L₀))
      atTop (𝓝 (8 / 9)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_two_mul_mass_div_outerShellRadius hM₀) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (L_thresh M₀)] with L₀ hL₀
    have hδ := shellScale_pos
    have hR₁_ge : innerShellRadius M₀ L₀ ≤ outerShellRadius M₀ L₀ := by
      linarith [(outerShellRadius_spec hM₀ hL₀).1]
    rw [compactnessRatio_def]
    refine le_csSup (compactnessRatio_gluedShellMass_lt hM₀ hL₀).2
      ⟨outerShellRadius M₀ L₀, hR₁_ge, ?_⟩
    dsimp only
    rw [gluedShellMass_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  · filter_upwards [eventually_ge_atTop (L_thresh M₀)] with L₀ hL₀
    exact (compactnessRatio_gluedShellMass_lt hM₀ hL₀).1.le

/-- Buchdahl compactness saturation in the `R₀ → ∞` parameterization. -/
theorem tendsto_gluedShell_compactnessRatio_atTop {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    Tendsto (fun R₀ ↦ compactnessRatio (gluedShellMass M₀ (angularMomentumOfRadius M₀ R₀)) R₀)
      atTop (𝓝 (8 / 9)) :=
  tendsto_atTop_of_innerShellRadius hM₀
    (f := fun L₀ R₀ ↦ compactnessRatio (gluedShellMass M₀ L₀) R₀)
    (tendsto_gluedShell_compactnessRatio hM₀)

/-- **Theorem 3.10**: for `M₀ ≥ 0` and all sufficiently large `R₀` (or `L₀`),
there exists `R₁ ∈ (R₀ + δ, R₀ + 50 δ]` such that the shell matter components are positive
on `(R₀, R₁)` and vanish at `R₀` and `R₁`, `R₁ / R₀ → 1`, and `Γ → 8 / 9` as `R₀ → ∞`. -/
theorem theorem_two_shell_support_and_compactness {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    (∀ᶠ R₀ in atTop,
      let L₀ := angularMomentumOfRadius M₀ R₀
      let R₁ := outerShellRadius M₀ L₀
      let μ := shellMuSol M₀ L₀
      R₀ + shellScale < R₁ ∧ R₁ ≤ R₀ + 50 * shellScale ∧
        (∀ r ∈ Set.Ioo R₀ R₁,
          0 < polytropicRhoZeroHalf 1 L₀ μ r ∧
            0 < polytropicPressZeroHalf 1 L₀ μ r ∧
            0 < polytropicTangPressZeroHalf 1 L₀ μ r) ∧
        (polytropicRhoZeroHalf 1 L₀ μ R₀ = 0 ∧
          polytropicPressZeroHalf 1 L₀ μ R₀ = 0 ∧
          polytropicTangPressZeroHalf 1 L₀ μ R₀ = 0) ∧
        (polytropicRhoZeroHalf 1 L₀ μ R₁ = 0 ∧
          polytropicPressZeroHalf 1 L₀ μ R₁ = 0 ∧
          polytropicTangPressZeroHalf 1 L₀ μ R₁ = 0) ∧
        compactnessRatio (gluedShellMass M₀ L₀) R₀ < 8 / 9) ∧
      Tendsto (fun R₀ ↦ outerShellRadius M₀ (angularMomentumOfRadius M₀ R₀) / R₀) atTop (𝓝 1) ∧
      Tendsto (fun R₀ ↦
        compactnessRatio (gluedShellMass M₀ (angularMomentumOfRadius M₀ R₀)) R₀) atTop
        (𝓝 (8 / 9)) := by
  refine ⟨?_, tendsto_outerShellRadius_div_self_atTop hM₀,
    tendsto_gluedShell_compactnessRatio_atTop hM₀⟩
  have hev := (tendsto_angularMomentumOfRadius_atTop hM₀).eventually
    (eventually_ge_atTop (L_thresh M₀))
  filter_upwards [hev, eventually_gt_atTop (3 * M₀)] with R₀ hL₀_ge hR₀_gt3
  have hspec := outerShellRadius_spec hM₀ hL₀_ge
  have hcomp_lt := (compactnessRatio_gluedShellMass_lt hM₀ hL₀_ge).1
  rw [innerShellRadius_angularMomentumOfRadius hM₀ hR₀_gt3] at hspec hcomp_lt
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1, hcomp_lt⟩

end ThinShellAndTheoremTwo

end Papers.arxiv_2102_08170
