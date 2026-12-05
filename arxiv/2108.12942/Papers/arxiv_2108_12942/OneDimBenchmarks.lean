module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wing Tat Leung, Guang Lin, and Zecheng Zhang,
"NH-PINN: Neural homogenization based physics-informed neural network for multiscale problems"
("Neural homogenization and the physics-informed neural network for the multiscale problems"),
arXiv:2108.12942 (v1), https://arxiv.org/abs/2108.12942.
Original paper copyright (c) 2021 Wing Tat Leung, Guang Lin, and Zecheng Zhang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
formulations, derivations, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12942.OneDimQuantitative

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Trigonometric Homogenization Benchmarks (Sections 2.1, 2.2, and 5.3)

Exact analytic evaluation of the one-dimensional multiscale benchmarks in `arXiv:2108.12942v1`:

1. Section 2.2 (`sec22Perm x = 15 * sin^2 x + 1`): arithmetic average `ā = 17/2`, harmonic
   average `a* = 4`, ratio `a* / ā = 8/17`, relative `L^2` error `1 - a* / ā = 9/17 > 1/2`,
   and the `ε → 0⁺` relative `L^2` error limit theorem `sec22Perm_coarse_relL2_tendsto`.
2. General harmonic-average formula `harmonicAverageInterval_add_mul_sin_two_pi` for
   `y ↦ A + B * sin(2π y)` (`|B| < A`), yielding `√(A^2 - B^2)`.
3. Section 2.1 (`sec21Perm y = 0.5 sin(2π y) + 2`): `a* = √15 / 2 < 2 = ā`.
4. Section 5.3 (`sec53SlowPerm x y = 0.5 sin(2π y) + sin x + 2`): closed form
   `a*(x) = √((sin x + 2)^2 - 1/4)` and exact slow derivative (Figure 11).

## Main declarations

* `sec22Perm`, `complianceAverageInterval_sec22Perm`,
  `harmonicAverageInterval_sec22Perm`, `sec22Perm_homog_ratio`,
  `sec22Perm_rel_error_exact`, `sec22Perm_coarse_relL2_tendsto`
* `harmonicAverageInterval_add_mul_sin_two_pi`,
  `sec21Perm`, `harmonicAverageInterval_sec21Perm`,
  `complianceAverageInterval_sec21Perm`, `sec21Perm_harmonic_lt_compliance`,
  `sec53SlowPerm`, `sec53HomogCoeff`,
  `sec53HomogCoeff_eq`, `hasDerivAt_sec53HomogCoeff`

## Source correspondence

* Section 2.1 (`arXiv:2108.12942v1`, lines 185–210): `sec21Perm`,
  `harmonicAverageInterval_sec21Perm`, `complianceAverageInterval_sec21Perm`,
  `sec21Perm_harmonic_lt_compliance`.
* Section 2.2 (lines 212–244): `sec22Perm`,
  `complianceAverageInterval_sec22Perm`, `harmonicAverageInterval_sec22Perm`,
  `sec22Perm_homog_ratio`, `sec22Perm_rel_error_exact`, `sec22Perm_coarse_relL2_tendsto`.
* Section 5.3 (lines 623–705): `sec53SlowPerm`,
  `sec53HomogCoeff`, `sec53HomogCoeff_eq`, `hasDerivAt_sec53HomogCoeff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_12942

open MeasureTheory Set Filter Topology TauCeti.PDE

private lemma hasDerivAt_const_mul_id (c x : ℝ) : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
  simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul c

/-! ### Section 2.2 Benchmark: `15 sin² x + 1` -/

/-- Section 2.2 benchmark permeability `sec22Perm x = 15 * sin(x)^2 + 1`. -/
def sec22Perm (x : ℝ) : ℝ := 15 * Real.sin x ^ 2 + 1

theorem sec22Perm_def (x : ℝ) : sec22Perm x = 15 * Real.sin x ^ 2 + 1 := by rfl

private lemma continuous_sec22Perm : Continuous sec22Perm := by
  rw [show sec22Perm = fun x ↦ 15 * Real.sin x ^ 2 + 1 from funext fun x ↦ sec22Perm_def x]
  fun_prop

private lemma sec22Perm_pos (x : ℝ) : 0 < sec22Perm x := by rw [sec22Perm_def]; positivity

private lemma sec22Perm_periodic : Function.Periodic sec22Perm Real.pi := fun x ↦ by
  rw [sec22Perm_def, sec22Perm_def, Real.sin_add_pi, neg_sq]

/-- Exact arithmetic average of `sec22Perm` on `[0, π]`:
`complianceAverageInterval sec22Perm 0 π = 17/2`. -/
theorem complianceAverageInterval_sec22Perm :
    complianceAverageInterval sec22Perm 0 Real.pi = 17 / 2 := by
  have hF : ∀ x : ℝ, HasDerivAt (fun t ↦ (17 / 2 : ℝ) * t - (15 / 4 : ℝ) * Real.sin (2 * t))
      (sec22Perm x) x := fun x ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ (15 / 4 : ℝ) * Real.sin (2 * t))
        ((15 / 4 : ℝ) * (Real.cos (2 * x) * 2)) x := by
      convert ((Real.hasDerivAt_sin (2 * x)).comp x (hasDerivAt_const_mul_id 2 x)).const_mul
        (15 / 4 : ℝ) using 1
      ext t; simp
    convert (hasDerivAt_const_mul_id (17 / 2 : ℝ) x).sub h2 using 1
    rw [sec22Perm_def, Real.cos_two_mul', Real.cos_sq']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
    (continuous_sec22Perm.intervalIntegrable 0 Real.pi)
  rw [mul_zero, Real.sin_two_pi, mul_zero, show (2 : ℝ) * 0 = 0 from mul_zero 2, Real.sin_zero,
    mul_zero, sub_zero, sub_zero, sub_zero] at hftc
  rw [complianceAverageInterval_eq_div, sub_zero, hftc, mul_div_cancel_right₀ _ Real.pi_pos.ne']

/-- Exact harmonic average of `sec22Perm` on `[0, π]`:
`harmonicAverageInterval sec22Perm 0 π = 4`. -/
theorem harmonicAverageInterval_sec22Perm :
    harmonicAverageInterval sec22Perm 0 Real.pi = 4 := by
  let den : ℝ → ℝ := fun x ↦ 5 - 3 * Real.cos (2 * x)
  have hden_ne : ∀ x : ℝ, den x ≠ 0 := fun x ↦ by
    have : 2 ≤ den x := by dsimp only [den]; linarith [Real.cos_le_one (2 * x)]
    linarith
  let q : ℝ → ℝ := fun x ↦ 3 * Real.sin (2 * x) / den x
  let G : ℝ → ℝ := fun x ↦ (1 / 4 : ℝ) * (x + Real.arctan (q x))
  have hG : ∀ x : ℝ, HasDerivAt G ((sec22Perm x)⁻¹) x := fun x ↦ by
    have h2x := hasDerivAt_const_mul_id 2 x
    have hsin2 : HasDerivAt (fun t : ℝ ↦ 3 * Real.sin (2 * t)) (6 * Real.cos (2 * x)) x := by
      convert ((Real.hasDerivAt_sin (2 * x)).comp x h2x).const_mul 3 using 1
      · ext t; simp
      · ring
    have hden : HasDerivAt den (6 * Real.sin (2 * x)) x := by
      convert (((Real.hasDerivAt_cos (2 * x)).comp x h2x).const_mul 3).const_sub 5 using 1
      · ext t; dsimp only [den]; simp
      · ring
    have hsum : HasDerivAt (fun y : ℝ ↦ y + Real.arctan (q y))
        (1 + 1 / (1 + q x ^ 2) *
          ((6 * Real.cos (2 * x) * den x - 3 * Real.sin (2 * x) * (6 * Real.sin (2 * x))) /
            (den x) ^ 2)) x :=
      (hasDerivAt_id x).add (hsin2.div hden (hden_ne x)).arctan
    convert hsum.const_mul (1 / 4 : ℝ) using 1
    have htrig := Real.cos_sq_add_sin_sq (2 * x)
    have hcos_eq : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
      rw [Real.cos_two_mul', Real.cos_sq']; ring
    have h1q : (den x) ^ 2 + (3 * Real.sin (2 * x)) ^ 2 = 4 * sec22Perm x := by
      dsimp only [den]; rw [sec22Perm_def]
      calc (5 - 3 * Real.cos (2 * x)) ^ 2 + (3 * Real.sin (2 * x)) ^ 2
          = 25 - 30 * Real.cos (2 * x) + 9 * (Real.cos (2 * x) ^ 2 + Real.sin (2 * x) ^ 2) := by
              ring
        _ = 25 - 30 * Real.cos (2 * x) + 9 * 1 := by rw [htrig]
        _ = 4 * (15 * ((1 - Real.cos (2 * x)) / 2) + 1) := by ring
        _ = 4 * (15 * Real.sin x ^ 2 + 1) := by rw [hcos_eq]; ring
    have hnum_eq : (den x) ^ 2 + (3 * Real.sin (2 * x)) ^ 2 +
        (6 * Real.cos (2 * x) * den x - 3 * Real.sin (2 * x) * (6 * Real.sin (2 * x))) = 16 := by
      dsimp only [den]
      calc (5 - 3 * Real.cos (2 * x)) ^ 2 + (3 * Real.sin (2 * x)) ^ 2 +
            (6 * Real.cos (2 * x) * (5 - 3 * Real.cos (2 * x)) -
              3 * Real.sin (2 * x) * (6 * Real.sin (2 * x)))
          = 25 - 9 * (Real.cos (2 * x) ^ 2 + Real.sin (2 * x) ^ 2) := by ring
        _ = 25 - 9 * 1 := by rw [htrig]
        _ = 16 := by ring
    dsimp only [q]
    have hden_ne' := hden_ne x
    have hperm_ne := (sec22Perm_pos x).ne'
    have h_inner : 1 + 1 / (1 + (3 * Real.sin (2 * x) / den x) ^ 2) *
        ((6 * Real.cos (2 * x) * den x - 3 * Real.sin (2 * x) * (6 * Real.sin (2 * x))) /
          den x ^ 2) = 4 * (sec22Perm x)⁻¹ := by
      have h1q' : (den x) ^ 2 + (3 * Real.sin (2 * x)) ^ 2 = 4 * sec22Perm x := h1q
      have hnum' : (den x) ^ 2 + (3 * Real.sin (2 * x)) ^ 2 +
          (6 * Real.cos (2 * x) * den x - 3 * Real.sin (2 * x) * (6 * Real.sin (2 * x))) = 16 :=
        hnum_eq
      field_simp [hden_ne', hperm_ne]
      calc (den x ^ 2 + 3 ^ 2 * Real.sin (2 * x) ^ 2 +
            6 * (den x * Real.cos (2 * x) - 3 * Real.sin (2 * x) ^ 2)) * sec22Perm x
          = ((den x) ^ 2 + (3 * Real.sin (2 * x)) ^ 2 +
              (6 * Real.cos (2 * x) * den x - 3 * Real.sin (2 * x) * (6 * Real.sin (2 * x)))) *
              sec22Perm x := by ring
        _ = 16 * sec22Perm x := by rw [hnum']
        _ = (4 * sec22Perm x) * 4 := by ring
        _ = ((den x) ^ 2 + (3 * Real.sin (2 * x)) ^ 2) * 4 := by rw [← h1q']
        _ = (den x ^ 2 + 3 ^ 2 * Real.sin (2 * x) ^ 2) * 4 := by ring
    rw [h_inner]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG x)
    ((continuous_sec22Perm.inv₀ fun x ↦ (sec22Perm_pos x).ne').intervalIntegrable 0 Real.pi)
  have hG0 : G 0 = 0 := by dsimp only [G, q, den]; simp [Real.arctan_zero]
  have hGpi : G Real.pi = Real.pi / 4 := by
    dsimp only [G, q, den]; rw [Real.sin_two_pi, mul_zero, zero_div, Real.arctan_zero, add_zero]
    ring
  rw [hGpi, hG0, sub_zero] at hftc
  rw [harmonicAverageInterval_eq_div, sub_zero, hftc]
  field_simp [Real.pi_pos.ne']

/-- Exact homogenized-to-arithmetic ratio for Section 2.2: `a* / ā = 8 / 17`. -/
theorem sec22Perm_homog_ratio :
    harmonicAverageInterval sec22Perm 0 Real.pi / complianceAverageInterval sec22Perm 0 Real.pi =
      8 / 17 := by
  rw [harmonicAverageInterval_sec22Perm, complianceAverageInterval_sec22Perm]; norm_num

/-- Exact relative `L^2` error of the arithmetic-averaged coarse-FEM approximation for
Section 2.2: `1 - 8/17 = 9/17 > 1/2`. -/
theorem sec22Perm_rel_error_exact :
    1 - harmonicAverageInterval sec22Perm 0 Real.pi /
      complianceAverageInterval sec22Perm 0 Real.pi = 9 / 17 ∧ (1 / 2 : ℝ) < 9 / 17 := by
  rw [sec22Perm_homog_ratio]; norm_num

/-- Instantiation of the `ε → 0⁺` relative `L^2` error limit (`→ 9 / 17`) on `[0, π]` with
`f(x) = sin x` for the rescaled `1`-periodic permeability `x ↦ sec22Perm (π * x)`. -/
theorem sec22Perm_coarse_relL2_tendsto :
    let a₁ : ℝ → ℝ := fun y ↦ sec22Perm (Real.pi * y)
    let u_bar := oneDimDirichletBVP (fun _ ↦ complianceAverageInterval a₁ 0 1) Real.sin 0 Real.pi
    Tendsto (fun ε ↦
      Real.sqrt (∫ x in (0 : ℝ)..Real.pi,
        (u_bar x - oneDimDirichletBVP (fun x ↦ a₁ (x / ε)) Real.sin 0 Real.pi x) ^ 2) /
      Real.sqrt (∫ x in (0 : ℝ)..Real.pi,
        (oneDimDirichletBVP (fun x ↦ a₁ (x / ε)) Real.sin 0 Real.pi x) ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds (9 / 17)) := by
  intro a₁ u_bar
  have ha₁_cont : Continuous a₁ := continuous_sec22Perm.comp (continuous_const.mul continuous_id)
  have ha₁_per : Function.Periodic a₁ 1 := fun y ↦ by
    dsimp only [a₁]; rw [mul_add, mul_one]; exact sec22Perm_periodic (Real.pi * y)
  have ha₁_pos : ∀ y, 0 < a₁ y := fun y ↦ sec22Perm_pos (Real.pi * y)
  have h_avg_bar : complianceAverageInterval a₁ 0 1 = 17 / 2 := by
    have hcomp : ∫ y in (0 : ℝ)..1, a₁ y = Real.pi⁻¹ * ∫ x in (0 : ℝ)..Real.pi, sec22Perm x := by
      simpa only [mul_zero, mul_one, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_left sec22Perm Real.pi_pos.ne' (a := 0) (b := 1)
    rw [complianceAverageInterval_def, sub_zero, inv_one, one_mul, hcomp,
      ← complianceAverageInterval_sec22Perm, complianceAverageInterval_def, sub_zero]
  have h_avg_harm : harmonicAverageInterval a₁ 0 1 = 4 := by
    have hcomp : ∫ y in (0 : ℝ)..1, (a₁ y)⁻¹ =
        Real.pi⁻¹ * ∫ x in (0 : ℝ)..Real.pi, (sec22Perm x)⁻¹ := by
      simpa only [mul_zero, mul_one, smul_eq_mul] using
        intervalIntegral.integral_comp_mul_left (fun x ↦ (sec22Perm x)⁻¹) Real.pi_pos.ne'
          (a := 0) (b := 1)
    rw [harmonicAverageInterval_eq_div, sub_zero, hcomp, one_div, mul_inv, inv_inv,
      ← harmonicAverageInterval_sec22Perm, harmonicAverageInterval_eq_div, sub_zero, div_eq_mul_inv,
      mul_comm Real.pi _]
  have hu0_nz : 0 < ∫ x in (0 : ℝ)..Real.pi,
      (oneDimDirichletBVP (fun _ ↦ harmonicAverageInterval a₁ 0 1) Real.sin 0 Real.pi x) ^ 2 := by
    let u₀ := oneDimDirichletBVP (fun _ ↦ harmonicAverageInterval a₁ 0 1) Real.sin 0 Real.pi
    have hF_eval : ∀ x : ℝ, oneDimForcePrim Real.sin 0 x = Real.cos x - 1 := fun x ↦ by
      rw [oneDimForcePrim_def]
      have hcos : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ -Real.cos y) (Real.sin t) t := fun t ↦ by
        convert (Real.hasDerivAt_cos t).neg using 1
        simp
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcos t)
        (Real.continuous_sin.intervalIntegrable 0 x)
      rw [hftc, Real.cos_zero]; ring
    have hc_eval : oneDimDirichletFluxConst (fun _ ↦ (4 : ℝ)) Real.sin 0 Real.pi = 1 := by
      have hint_F : ∫ s in (0 : ℝ)..Real.pi, (4 : ℝ)⁻¹ * (Real.cos s - 1) =
          (4 : ℝ)⁻¹ * (-Real.pi) := by
        rw [intervalIntegral.integral_const_mul]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (Real.hasDerivAt_sin t).sub (hasDerivAt_id t))
          ((Real.continuous_cos.sub continuous_const).intervalIntegrable 0 Real.pi)
        simp only [Pi.sub_apply, id_eq, Real.sin_pi, Real.sin_zero] at hftc
        rw [hftc]; ring
      rw [oneDimDirichletFluxConst_def, show ∫ s in (0 : ℝ)..Real.pi,
          (4 : ℝ)⁻¹ * oneDimForcePrim Real.sin 0 s = (4 : ℝ)⁻¹ * (-Real.pi) by
        rw [← hint_F]; exact intervalIntegral.integral_congr fun s _ ↦ by rw [hF_eval s],
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp [Real.pi_pos.ne']
    have hu_sin : ∀ x : ℝ, u₀ x = Real.sin x / 4 := fun x ↦ by
      dsimp only [u₀]; rw [h_avg_harm, oneDimDirichletBVP_def, hc_eval]
      rw [show ∫ s in (0 : ℝ)..x, (4 : ℝ)⁻¹ * (oneDimForcePrim Real.sin 0 s + 1) =
          ∫ s in (0 : ℝ)..x, (4 : ℝ)⁻¹ * Real.cos s from
          intervalIntegral.integral_congr fun s _ ↦ by rw [hF_eval s]; ring,
        intervalIntegral.integral_const_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_sin t)
        (Real.continuous_cos.intervalIntegrable 0 x)
      rw [hftc, Real.sin_zero, sub_zero]; ring
    have hint_sin2 : ∫ x in (0 : ℝ)..Real.pi, Real.sin x ^ 2 = Real.pi / 2 := by
      have hder : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t / 2 - Real.sin (2 * t) / 4)
          (Real.sin x ^ 2) x := fun x ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := by
          convert (hasDerivAt_id x).mul_const (1 / 2 : ℝ) using 1
          · ext t; simp [div_eq_mul_inv]
          · ring
        have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * x) / 2) x := by
          convert ((Real.hasDerivAt_sin (2 * x)).comp x (hasDerivAt_const_mul_id 2 x)).mul_const
            (1 / 4 : ℝ) using 1
          · ext t; simp [div_eq_mul_inv]
          · ring
        convert h1.sub h2 using 1
        rw [Real.cos_two_mul', Real.cos_sq']; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x)
        ((Real.continuous_sin.pow 2).intervalIntegrable 0 Real.pi)
      rw [hftc, Real.sin_two_pi, mul_zero, Real.sin_zero]; ring
    rw [show ∫ x in (0 : ℝ)..Real.pi, u₀ x ^ 2 =
        ∫ x in (0 : ℝ)..Real.pi, (1 / 16 : ℝ) * Real.sin x ^ 2 from
        intervalIntegral.integral_congr fun x _ ↦ by rw [hu_sin x]; ring,
      intervalIntegral.integral_const_mul, hint_sin2]
    positivity
  have ht := tendsto_relL2_arithAvgSol_sub_multiscale Real.pi_pos ha₁_cont ha₁_per ha₁_pos
    Real.continuous_sin.continuousOn hu0_nz
  change Tendsto (fun ε ↦ Real.sqrt (∫ x in (0 : ℝ)..Real.pi,
      (u_bar x - oneDimDirichletBVP (fun x ↦ a₁ (x / ε)) Real.sin 0 Real.pi x) ^ 2) /
    Real.sqrt (∫ x in (0 : ℝ)..Real.pi,
      (oneDimDirichletBVP (fun x ↦ a₁ (x / ε)) Real.sin 0 Real.pi x) ^ 2))
    (nhdsWithin 0 (Ioi 0))
    (nhds (1 - harmonicAverageInterval a₁ 0 1 / complianceAverageInterval a₁ 0 1)) at ht
  rw [h_avg_harm, h_avg_bar] at ht
  norm_num at ht; exact ht

/-! ### Sections 2.1 and 5.3 Harmonic Averages -/

/-- Exact harmonic-average evaluation for `y ↦ A + B * sin(2π y)` when `|B| < A`:
`∫ y in 0..1, (A + B * sin(2π y))⁻¹ = (Real.sqrt (A ^ 2 - B ^ 2))⁻¹` and
`harmonicAverageInterval (fun y ↦ A + B * sin(2π y)) 0 1 = Real.sqrt (A ^ 2 - B ^ 2)`. -/
theorem harmonicAverageInterval_add_mul_sin_two_pi {A B : ℝ} (hBA : |B| < A) :
    ∫ y in (0 : ℝ)..1, (A + B * Real.sin (2 * Real.pi * y))⁻¹ = (Real.sqrt (A ^ 2 - B ^ 2))⁻¹ ∧
      harmonicAverageInterval (fun y ↦ A + B * Real.sin (2 * Real.pi * y)) 0 1 =
        Real.sqrt (A ^ 2 - B ^ 2) := by
  have hA_pos : 0 < A := lt_of_le_of_lt (abs_nonneg B) hBA
  have hAB_pos : 0 < A ^ 2 - B ^ 2 := by
    have hsq : B ^ 2 < A ^ 2 := by
      rw [← sq_abs B, ← sq_abs A, abs_of_pos hA_pos]
      exact sq_lt_sq' (by linarith [abs_nonneg B]) hBA
    linarith
  set S : ℝ := Real.sqrt (A ^ 2 - B ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hAB_pos
  have hS_sq : S ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hAB_pos.le
  let a : ℝ → ℝ := fun y ↦ A + B * Real.sin (2 * Real.pi * y)
  have ha_pos : ∀ y : ℝ, 0 < a y := fun y ↦ by
    have h1 : |B * Real.sin (2 * Real.pi * y)| ≤ |B| := by
      rw [abs_mul]
      calc |B| * |Real.sin (2 * Real.pi * y)| ≤ |B| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |B| := mul_one _
    linarith [neg_abs_le (B * Real.sin (2 * Real.pi * y)), hBA]
  let den : ℝ → ℝ := fun y ↦ A + S + B * Real.sin (2 * Real.pi * y)
  have hden_pos : ∀ y : ℝ, 0 < den y := fun y ↦ by dsimp only [den]; linarith [ha_pos y, hS_pos]
  let q : ℝ → ℝ := fun y ↦ B * Real.cos (2 * Real.pi * y) / den y
  let K : ℝ → ℝ := fun y ↦ S⁻¹ * (y + Real.pi⁻¹ * Real.arctan (q y))
  have hK : ∀ y : ℝ, HasDerivAt K ((a y)⁻¹) y := fun y ↦ by
    have h2py := hasDerivAt_const_mul_id (2 * Real.pi) y
    have hnum : HasDerivAt (fun t : ℝ ↦ B * Real.cos (2 * Real.pi * t))
        (-2 * Real.pi * B * Real.sin (2 * Real.pi * y)) y := by
      convert ((Real.hasDerivAt_cos (2 * Real.pi * y)).comp y h2py).const_mul B using 1
      · ext t; simp
      · ring
    have hden : HasDerivAt den (2 * Real.pi * B * Real.cos (2 * Real.pi * y)) y := by
      convert (((Real.hasDerivAt_sin (2 * Real.pi * y)).comp y h2py).const_mul B).const_add (A + S)
        using 1
      · ext t; dsimp only [den]; simp
      · ring
    have hsum : HasDerivAt (fun t : ℝ ↦ t + Real.pi⁻¹ * Real.arctan (q t))
        (1 + Real.pi⁻¹ * (1 / (1 + q y ^ 2) *
          ((-2 * Real.pi * B * Real.sin (2 * Real.pi * y) * den y -
            B * Real.cos (2 * Real.pi * y) * (2 * Real.pi * B * Real.cos (2 * Real.pi * y))) /
            den y ^ 2))) y :=
      (hasDerivAt_id y).add ((hnum.div hden (hden_pos y).ne').arctan.const_mul Real.pi⁻¹)
    convert hsum.const_mul S⁻¹ using 1
    have hcos_sq : Real.cos (2 * Real.pi * y) ^ 2 = 1 - Real.sin (2 * Real.pi * y) ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (2 * Real.pi * y)]
    have h1q_exact : (den y) ^ 2 + B ^ 2 * Real.cos (2 * Real.pi * y) ^ 2 =
        2 * (A + S) * a y := by
      dsimp only [den, a]; rw [hcos_sq]
      calc (A + S + B * Real.sin (2 * Real.pi * y)) ^ 2 +
            B ^ 2 * (1 - Real.sin (2 * Real.pi * y) ^ 2)
          = A ^ 2 - B ^ 2 + S ^ 2 + 2 * A * S + 2 * B ^ 2 +
              2 * (A + S) * B * Real.sin (2 * Real.pi * y) := by ring
        _ = 2 * (A ^ 2 - B ^ 2) + 2 * A * S + 2 * B ^ 2 +
              2 * (A + S) * B * Real.sin (2 * Real.pi * y) := by rw [hS_sq]; ring
        _ = 2 * (A + S) * (A + B * Real.sin (2 * Real.pi * y)) := by ring
    have hnum_exact : (den y) ^ 2 + B ^ 2 * Real.cos (2 * Real.pi * y) ^ 2 +
        (-2 * B * Real.sin (2 * Real.pi * y) * den y -
          2 * B ^ 2 * Real.cos (2 * Real.pi * y) ^ 2) = 2 * S * (A + S) := by
      dsimp only [den]; rw [hcos_sq]
      calc (A + S + B * Real.sin (2 * Real.pi * y)) ^ 2 +
            B ^ 2 * (1 - Real.sin (2 * Real.pi * y) ^ 2) +
            (-2 * B * Real.sin (2 * Real.pi * y) * (A + S + B * Real.sin (2 * Real.pi * y)) -
              2 * B ^ 2 * (1 - Real.sin (2 * Real.pi * y) ^ 2))
          = (A ^ 2 - B ^ 2) + S ^ 2 + 2 * A * S := by ring
        _ = 2 * S * (A + S) := by rw [← hS_sq]; ring
    dsimp only [q]
    have h_inner : 1 + Real.pi⁻¹ * (1 / (1 + (B * Real.cos (2 * Real.pi * y) / den y) ^ 2) *
        ((-2 * Real.pi * B * Real.sin (2 * Real.pi * y) * den y -
          B * Real.cos (2 * Real.pi * y) * (2 * Real.pi * B * Real.cos (2 * Real.pi * y))) /
          den y ^ 2)) = S * (a y)⁻¹ := by
      have hden_ne' := (hden_pos y).ne'
      have ha_ne' := (ha_pos y).ne'
      have hpi_ne' := Real.pi_pos.ne'
      field_simp [hden_ne', ha_ne', hS_pos.ne', hpi_ne']
      have h_id_num : (den y ^ 2 + B ^ 2 * Real.cos (Real.pi * 2 * y) ^ 2 +
          B * 2 * (-(den y * Real.sin (Real.pi * 2 * y)) - B * Real.cos (Real.pi * 2 * y) ^ 2)) =
          (den y) ^ 2 + B ^ 2 * Real.cos (2 * Real.pi * y) ^ 2 +
          (-2 * B * Real.sin (2 * Real.pi * y) * den y -
            2 * B ^ 2 * Real.cos (2 * Real.pi * y) ^ 2) := by
        rw [mul_comm Real.pi 2]; ring
      have hlhs : a y * (den y ^ 2 + B ^ 2 * Real.cos (Real.pi * 2 * y) ^ 2 +
          B * 2 * (-(den y * Real.sin (Real.pi * 2 * y)) - B * Real.cos (Real.pi * 2 * y) ^ 2)) =
          a y * (2 * S * (A + S)) := by rw [h_id_num, hnum_exact]
      have hrhs : S * (den y ^ 2 + B ^ 2 * Real.cos (Real.pi * 2 * y) ^ 2) =
          S * (2 * (A + S) * a y) := by rw [mul_comm Real.pi 2, h1q_exact]
      calc (den y ^ 2 + B ^ 2 * Real.cos (Real.pi * 2 * y) ^ 2 +
            B * 2 * (-(den y * Real.sin (Real.pi * 2 * y)) -
              B * Real.cos (Real.pi * 2 * y) ^ 2)) * a y
          = a y * (den y ^ 2 + B ^ 2 * Real.cos (Real.pi * 2 * y) ^ 2 +
            B * 2 * (-(den y * Real.sin (Real.pi * 2 * y)) -
              B * Real.cos (Real.pi * 2 * y) ^ 2)) := by ring
        _ = a y * (2 * S * (A + S)) := hlhs
        _ = S * (2 * (A + S) * a y) := by ring
        _ = S * (den y ^ 2 + B ^ 2 * Real.cos (Real.pi * 2 * y) ^ 2) := hrhs.symm
        _ = (den y ^ 2 + B ^ 2 * Real.cos (Real.pi * 2 * y) ^ 2) * S := mul_comm _ _
    rw [h_inner]; field_simp [hS_pos.ne']
  have hint : IntervalIntegrable (fun y ↦ (a y)⁻¹) volume 0 1 :=
    (Continuous.inv₀ (continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
      fun y ↦ (ha_pos y).ne').intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hK y) hint
  have hK_diff : K 1 - K 0 = S⁻¹ := by
    have hq_01 : q 1 = q 0 := by
      dsimp only [q, den]
      rw [mul_one, mul_zero, Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero]
    dsimp only [K]; rw [hq_01]; ring
  rw [hK_diff] at hftc
  refine ⟨hftc, ?_⟩
  rw [harmonicAverageInterval_eq_div, sub_zero, hftc, one_div, inv_inv]

/-- Section 2.1 permeability `sec21Perm y = (1 / 2) * sin(2π y) + 2`. -/
def sec21Perm (y : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sin (2 * Real.pi * y) + 2

theorem sec21Perm_def (y : ℝ) : sec21Perm y = (1 / 2 : ℝ) * Real.sin (2 * Real.pi * y) + 2 := by
  rfl

/-- Exact harmonic average for Section 2.1: `harmonicAverageInterval sec21Perm 0 1 = √15 / 2`. -/
theorem harmonicAverageInterval_sec21Perm :
    harmonicAverageInterval sec21Perm 0 1 = Real.sqrt 15 / 2 := by
  have heq : sec21Perm = fun y ↦ (2 : ℝ) + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * y) :=
    funext fun y ↦ by rw [sec21Perm_def]; ring
  rw [heq, (harmonicAverageInterval_add_mul_sin_two_pi (A := 2) (B := 1 / 2) (by norm_num)).2,
    show (2 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2 = 15 / 4 by norm_num,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 15),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Exact arithmetic average for Section 2.1: `complianceAverageInterval sec21Perm 0 1 = 2`. -/
theorem complianceAverageInterval_sec21Perm :
    complianceAverageInterval sec21Perm 0 1 = 2 := by
  have hF : ∀ y : ℝ, HasDerivAt
      (fun t ↦ 2 * t - (1 / (4 * Real.pi)) * Real.cos (2 * Real.pi * t))
      (sec21Perm y) y := fun y ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / (4 * Real.pi)) * Real.cos (2 * Real.pi * t))
        ((1 / (4 * Real.pi)) * (-Real.sin (2 * Real.pi * y) * (2 * Real.pi))) y := by
      convert ((Real.hasDerivAt_cos (2 * Real.pi * y)).comp y
        (hasDerivAt_const_mul_id (2 * Real.pi) y)).const_mul (1 / (4 * Real.pi)) using 1
      ext t; simp
    convert (hasDerivAt_const_mul_id 2 y).sub h2 using 1
    rw [sec21Perm_def]; field_simp [Real.pi_pos.ne']; ring
  have hcont : Continuous sec21Perm := by
    rw [show sec21Perm = fun y ↦ (1 / 2 : ℝ) * Real.sin (2 * Real.pi * y) + 2 from
      funext fun y ↦ sec21Perm_def y]
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF y)
    (hcont.intervalIntegrable 0 1)
  rw [mul_one, mul_zero, show (2 * Real.pi * 1 : ℝ) = 2 * Real.pi from mul_one _,
    Real.cos_two_pi, mul_zero, Real.cos_zero] at hftc
  rw [complianceAverageInterval_eq_div, sub_zero, div_one, hftc]; ring

/-- Strict HM–AM gap for Section 2.1: `harmonicAverageInterval sec21Perm 0 1 = √15 / 2 < 2`. -/
theorem sec21Perm_harmonic_lt_compliance :
    harmonicAverageInterval sec21Perm 0 1 < complianceAverageInterval sec21Perm 0 1 := by
  rw [harmonicAverageInterval_sec21Perm, complianceAverageInterval_sec21Perm]
  have hsq : Real.sqrt 15 < 4 := by
    rw [← show Real.sqrt 16 = 4 from by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Section 5.3 slowly varying periodic permeability
`sec53SlowPerm x y = (1 / 2) * sin(2π y) + sin x + 2`. -/
def sec53SlowPerm (x y : ℝ) : ℝ := (1 / 2 : ℝ) * Real.sin (2 * Real.pi * y) + Real.sin x + 2

theorem sec53SlowPerm_def (x y : ℝ) :
    sec53SlowPerm x y = (1 / 2 : ℝ) * Real.sin (2 * Real.pi * y) + Real.sin x + 2 := by rfl

/-- Effective homogenized coefficient `a*(x) = harmonicAverageInterval (sec53SlowPerm x) 0 1`
for Section 5.3. -/
def sec53HomogCoeff (x : ℝ) : ℝ := harmonicAverageInterval (sec53SlowPerm x) 0 1

theorem sec53HomogCoeff_def (x : ℝ) :
    sec53HomogCoeff x = harmonicAverageInterval (sec53SlowPerm x) 0 1 := by rfl

/-- Exact closed form for Section 5.3's slowly varying homogenized coefficient:
`sec53HomogCoeff x = Real.sqrt ((Real.sin x + 2) ^ 2 - 1 / 4)` for all `x : ℝ`. -/
theorem sec53HomogCoeff_eq (x : ℝ) :
    sec53HomogCoeff x = Real.sqrt ((Real.sin x + 2) ^ 2 - 1 / 4) := by
  have heq : sec53SlowPerm x =
      fun y ↦ (Real.sin x + 2) + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * y) :=
    funext fun y ↦ by rw [sec53SlowPerm_def]; ring
  have hBA : |(1 / 2 : ℝ)| < Real.sin x + 2 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [Real.neg_one_le_sin x]
  rw [sec53HomogCoeff_def, heq, (harmonicAverageInterval_add_mul_sin_two_pi hBA).2]
  norm_num

/-- Exact derivative of Section 5.3's slowly varying homogenized coefficient (Figure 11):
`(d/dx) a*(x) = (sin x + 2) * cos x / Real.sqrt ((sin x + 2) ^ 2 - 1 / 4)` for all `x : ℝ`. -/
theorem hasDerivAt_sec53HomogCoeff (x : ℝ) :
    HasDerivAt sec53HomogCoeff
      ((Real.sin x + 2) * Real.cos x / Real.sqrt ((Real.sin x + 2) ^ 2 - 1 / 4)) x := by
  have hinner : HasDerivAt (fun t : ℝ ↦ (Real.sin t + 2) ^ 2 - 1 / 4)
      (2 * (Real.sin x + 2) * Real.cos x) x := by
    convert (((Real.hasDerivAt_sin x).add_const 2).pow 2).sub_const (1 / 4 : ℝ) using 1
    simp only [Nat.cast_ofNat]; ring
  have hne : (Real.sin x + 2) ^ 2 - 1 / 4 ≠ 0 := by nlinarith [Real.neg_one_le_sin x]
  rw [show sec53HomogCoeff = fun t ↦ Real.sqrt ((Real.sin t + 2) ^ 2 - 1 / 4) from
    funext sec53HomogCoeff_eq]
  convert hinner.sqrt hne using 1; ring

end Papers.arxiv_2108_12942
