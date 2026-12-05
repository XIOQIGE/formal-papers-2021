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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2102_08170.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vacuum Photon Sphere Cubic and Inner Shell Radius Asymptotics

Formalizes the Schwarzschild vacuum threshold cubic `(1 - 2 M₀ / r) (L₀ / r²) = E₀²`, its scaling
invariance in `(E₀, L₀)`, its largest real root `innerShellRadius M₀ L₀` strictly outside the
photon sphere `3 M₀`, uniqueness of the root on `(3 M₀, ∞)`, the explicit asymptotic estimate
`Lemma \ref{Walpha}` (`R₀ / √L₀ → 1` as `L₀ → ∞`), and the inverse parameterization
`angularMomentumOfRadius M₀ R₀`.

## Main declarations

- `vacuumPhotonEq_scale`, `vacuumPhotonLHS_le_div_critical`, `vacuumPhotonLHS_photonSphereRadius`:
  scaling removal of `L₀` and photon-sphere maximum `L₀ / (27 M₀²)` at `r = 3 M₀`.
- `innerShellRadius`, `innerShellRadius_spec`, `innerShellRadius_gt_photonSphere`,
  `innerShellRadius_pos`, `two_mul_lt_innerShellRadius`, `innerShellRadius_le_sqrt`,
  `innerShellRadius_eq_sqrt_of_zero`, `innerShellRadius_unique`: trigonometric Cardano root `R₀`
  and its exact bounds and uniqueness on `(3 M₀, ∞)`.
- `innerShellRadius_asymptotic`, `exists_innerShellRadius_asymptotic`,
  `tendsto_innerShellRadius_div_sqrt`, `tendsto_innerShellRadius_atTop`: `Lemma \ref{Walpha}`.
- `angularMomentumOfRadius`, `angularMomentumOfRadius_gt_critical`,
  `innerShellRadius_angularMomentumOfRadius`: inverse parameterization `R₀ ↦ L₀`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Section 3):
equation `\eqref{groundequation}`, parameter-rescaling remark, critical angular momentum
`L_* = 27 M₀²`, photon sphere `r_* = 3 M₀`, and `Lemma \ref{Walpha}`.

## Formalization notes

None.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2102_08170

section VacuumPhotonSphere

/-- Rescaling identity removing `L₀ > 0` by replacing `E₀` with `E₀ / √L₀`. -/
theorem vacuumPhotonEq_scale {M₀ L₀ E₀ r : ℝ} (hL₀ : 0 < L₀) :
    vacuumPhotonEq M₀ L₀ E₀ r ↔ vacuumPhotonEq M₀ 1 (E₀ / Real.sqrt L₀) r := by
  rw [vacuumPhotonEq_iff, vacuumPhotonEq_iff, div_pow, Real.sq_sqrt hL₀.le]
  have hne : L₀ ≠ 0 := hL₀.ne'
  constructor
  · intro h
    calc (1 - 2 * M₀ / r) * (1 / r ^ 2)
        = ((1 - 2 * M₀ / r) * (L₀ / r ^ 2)) / L₀ := by field_simp [hne]
      _ = E₀ ^ 2 / L₀ := by rw [h]
  · intro h
    calc (1 - 2 * M₀ / r) * (L₀ / r ^ 2)
        = L₀ * ((1 - 2 * M₀ / r) * (1 / r ^ 2)) := by ring
      _ = L₀ * (E₀ ^ 2 / L₀) := by rw [h]
      _ = E₀ ^ 2 := by field_simp [hne]

/-- Maximum of the vacuum threshold function `(1 - 2 M₀ / r) (L₀ / r²)` on `(0, ∞)` is
`L₀ / (27 M₀²)`, attained at the photon sphere `r = 3 M₀`. -/
theorem vacuumPhotonLHS_le_div_critical {M₀ L₀ r : ℝ} (hM₀ : 0 < M₀) (hL₀ : 0 ≤ L₀)
    (hr : 0 < r) :
    vacuumPhotonLHS M₀ L₀ r ≤ L₀ / criticalAngularMomentum M₀ 1 := by
  rw [← sub_nonneg]
  have hdiff : L₀ / criticalAngularMomentum M₀ 1 - vacuumPhotonLHS M₀ L₀ r =
      L₀ * (r - 3 * M₀) ^ 2 * (r + 6 * M₀) / (27 * M₀ ^ 2 * r ^ 3) := by
    rw [vacuumPhotonLHS_def, criticalAngularMomentum_def]
    field_simp [hM₀.ne', hr.ne']
    ring
  rw [hdiff]
  positivity

/-- Value of the vacuum threshold function at the photon sphere `r = 3 M₀`. -/
theorem vacuumPhotonLHS_photonSphereRadius {M₀ L₀ : ℝ} (hM₀ : M₀ ≠ 0) :
    vacuumPhotonLHS M₀ L₀ (photonSphereRadius M₀) = L₀ / criticalAngularMomentum M₀ 1 := by
  rw [vacuumPhotonLHS_def, photonSphereRadius_def, criticalAngularMomentum_def]
  field_simp [hM₀]
  ring

/-- Largest real root `R₀` of the Schwarzschild vacuum threshold equation
`(1 - 2 M₀ / r) (L₀ / r²) = 1` for `L₀ > 27 M₀²` (valid uniformly for all `M₀ ≥ 0`, reducing to
`√L₀` when `M₀ = 0`). -/
noncomputable def innerShellRadius (M₀ L₀ : ℝ) : ℝ :=
  2 * Real.sqrt (L₀ / 3) *
    Real.cos ((Real.pi / 2 + Real.arctan (M₀ / Real.sqrt (L₀ / 27 - M₀ ^ 2))) / 3)

theorem innerShellRadius_def (M₀ L₀ : ℝ) :
    innerShellRadius M₀ L₀ =
      2 * Real.sqrt (L₀ / 3) *
        Real.cos ((Real.pi / 2 + Real.arctan (M₀ / Real.sqrt (L₀ / 27 - M₀ ^ 2))) / 3) := by rfl

private theorem innerShellRadius_angle_mem {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    let a := M₀ / Real.sqrt (L₀ / 27 - M₀ ^ 2)
    let θ := (Real.pi / 2 + Real.arctan a) / 3
    0 ≤ a ∧ Real.pi / 6 ≤ θ ∧ θ < Real.pi / 3 := by
  have hsub : 0 < L₀ / 27 - M₀ ^ 2 := by
    rw [criticalAngularMomentum_def] at hL₀
    linarith
  have ha : 0 ≤ M₀ / Real.sqrt (L₀ / 27 - M₀ ^ 2) :=
    div_nonneg hM₀ (Real.sqrt_nonneg _)
  have harctan_nn : 0 ≤ Real.arctan (M₀ / Real.sqrt (L₀ / 27 - M₀ ^ 2)) :=
    Real.arctan_nonneg.mpr ha
  have harctan_lt : Real.arctan (M₀ / Real.sqrt (L₀ / 27 - M₀ ^ 2)) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two _
  refine ⟨ha, by linarith, by linarith⟩

/-- For `M₀ ≥ 0` and `L₀ > 27 M₀²`, the inner shell radius `R₀` lies strictly outside the photon
sphere `3 M₀`. -/
theorem innerShellRadius_gt_photonSphere {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    photonSphereRadius M₀ < innerShellRadius M₀ L₀ := by
  obtain ⟨_, hθ_ge, hθ_lt⟩ := innerShellRadius_angle_mem hM₀ hL₀
  set θ := (Real.pi / 2 + Real.arctan (M₀ / Real.sqrt (L₀ / 27 - M₀ ^ 2))) / 3
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcos_gt : 1 / 2 < Real.cos θ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith⟩ hθ_lt
  have hL₀_gt : 27 * M₀ ^ 2 < L₀ := by
    rw [criticalAngularMomentum_def] at hL₀
    linarith
  have hL₀_pos : 0 < L₀ := by nlinarith [sq_nonneg M₀]
  have hsqrt_gt : 3 * M₀ < Real.sqrt (L₀ / 3) := by
    have hsq : (3 * M₀) ^ 2 < L₀ / 3 := by nlinarith
    exact Real.lt_sqrt_of_sq_lt hsq
  have hsqrt_pos : 0 < Real.sqrt (L₀ / 3) := Real.sqrt_pos.mpr (div_pos hL₀_pos (by norm_num))
  rw [photonSphereRadius_def, innerShellRadius_def]
  calc 3 * M₀ < 2 * Real.sqrt (L₀ / 3) * (1 / 2) := by linarith
    _ < 2 * Real.sqrt (L₀ / 3) * Real.cos θ := by gcongr

/-- Positivity of `innerShellRadius M₀ L₀` for `M₀ ≥ 0` and `L₀ > 27 M₀²`. -/
theorem innerShellRadius_pos {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    0 < innerShellRadius M₀ L₀ := by
  have hnn : 0 ≤ photonSphereRadius M₀ := by
    rw [photonSphereRadius_def]
    positivity
  exact lt_of_le_of_lt hnn (innerShellRadius_gt_photonSphere hM₀ hL₀)

/-- Strict lower bound `2 M₀ < innerShellRadius M₀ L₀` keeping the shell outside the horizon. -/
theorem two_mul_lt_innerShellRadius {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    2 * M₀ < innerShellRadius M₀ L₀ := by
  have h := innerShellRadius_gt_photonSphere hM₀ hL₀
  rw [photonSphereRadius_def] at h
  linarith

/-- Upper bound `innerShellRadius M₀ L₀ ≤ √L₀`. -/
theorem innerShellRadius_le_sqrt {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    innerShellRadius M₀ L₀ ≤ Real.sqrt L₀ := by
  obtain ⟨_, hθ_ge, hθ_lt⟩ := innerShellRadius_angle_mem hM₀ hL₀
  set θ := (Real.pi / 2 + Real.arctan (M₀ / Real.sqrt (L₀ / 27 - M₀ ^ 2))) / 3
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcos_le : Real.cos θ ≤ Real.sqrt 3 / 2 := by
    rw [← Real.cos_pi_div_six]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hθ_ge
  have hL₀_gt : 27 * M₀ ^ 2 < L₀ := by
    rw [criticalAngularMomentum_def] at hL₀
    linarith
  have hL₀_pos : 0 < L₀ := by nlinarith [sq_nonneg M₀]
  rw [innerShellRadius_def, Real.sqrt_div hL₀_pos.le 3]
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  calc 2 * (Real.sqrt L₀ / Real.sqrt 3) * Real.cos θ
      ≤ 2 * (Real.sqrt L₀ / Real.sqrt 3) * (Real.sqrt 3 / 2) := by
        gcongr
    _ = Real.sqrt L₀ := by
        field_simp [hsqrt3_pos.ne']

/-- Zero-black-hole specialization `innerShellRadius 0 L₀ = √L₀` for `L₀ > 0`. -/
theorem innerShellRadius_eq_sqrt_of_zero {L₀ : ℝ} (hL₀ : 0 < L₀) :
    innerShellRadius 0 L₀ = Real.sqrt L₀ := by
  rw [innerShellRadius_def, zero_div, Real.arctan_zero, add_zero]
  have harg : Real.pi / 2 / 3 = Real.pi / 6 := by ring
  rw [harg, Real.cos_pi_div_six, Real.sqrt_div hL₀.le 3]
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  field_simp [hsqrt3_pos.ne']

/-- `innerShellRadius M₀ L₀` solves `(1 - 2 M₀ / r) (L₀ / r²) = 1`. -/
theorem innerShellRadius_spec {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    vacuumPhotonEq M₀ L₀ 1 (innerShellRadius M₀ L₀) := by
  have hr_pos : 0 < innerShellRadius M₀ L₀ := innerShellRadius_pos hM₀ hL₀
  rw [vacuumPhotonEq_iff_cubic hr_pos.ne', one_pow, one_mul]
  have hL₀_gt : 27 * M₀ ^ 2 < L₀ := by
    rw [criticalAngularMomentum_def] at hL₀
    linarith
  have hL₀_pos : 0 < L₀ := by nlinarith [sq_nonneg M₀]
  have hsub_pos : 0 < L₀ / 27 - M₀ ^ 2 := by linarith
  set a := M₀ / Real.sqrt (L₀ / 27 - M₀ ^ 2)
  set θ := (Real.pi / 2 + Real.arctan a) / 3
  have hcos3 : Real.cos (3 * θ) = -Real.sin (Real.arctan a) := by
    have h3 : 3 * θ = Real.pi / 2 + Real.arctan a := by ring
    rw [h3, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have h1a : 1 + a ^ 2 = (L₀ / 27) / (L₀ / 27 - M₀ ^ 2) := by
    rw [div_pow, Real.sq_sqrt hsub_pos.le, one_add_div hsub_pos.ne']
    ring
  have hsin_a : Real.sin (Real.arctan a) = 3 * Real.sqrt 3 * M₀ / Real.sqrt L₀ := by
    rw [Real.sin_arctan, h1a, Real.sqrt_div (div_nonneg hL₀_pos.le (by norm_num)),
      Real.sqrt_div hL₀_pos.le 27]
    have h27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
      rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (sq_nonneg 3),
        Real.sqrt_sq (by norm_num)]
    have hs1 : Real.sqrt (L₀ / 27 - M₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub_pos).ne'
    have hs2 : Real.sqrt L₀ ≠ 0 := (Real.sqrt_pos.mpr hL₀_pos).ne'
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [h27]
    dsimp only [a]
    field_simp [hs1, hs2, hs3]
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (by linarith)).ne']
  have htriple : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ :=
    Real.cos_three_mul θ
  have hcubic_cos : 4 * Real.cos θ ^ 3 - 3 * Real.cos θ =
      -(3 * Real.sqrt 3 * M₀ / Real.sqrt L₀) := by
    rw [← htriple, hcos3, hsin_a]
  rw [innerShellRadius_def]
  set s := Real.sqrt (L₀ / 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hL₀_pos (by norm_num))
  have hs_sq : s ^ 2 = L₀ / 3 := Real.sq_sqrt (div_pos hL₀_pos (by norm_num)).le
  have hs3 : s * Real.sqrt 3 = Real.sqrt L₀ := by
    rw [← Real.sqrt_mul (div_pos hL₀_pos (by norm_num)).le, div_mul_cancel₀ _ (by norm_num)]
  calc (2 * s * Real.cos θ) ^ 3 - L₀ * (2 * s * Real.cos θ) + 2 * M₀ * L₀
      = 2 * s ^ 3 * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) +
          2 * s * Real.cos θ * (3 * s ^ 2 - L₀) + 2 * M₀ * L₀ := by ring
    _ = 2 * s ^ 3 * (-(3 * Real.sqrt 3 * M₀ / Real.sqrt L₀)) +
          2 * s * Real.cos θ * (3 * (L₀ / 3) - L₀) + 2 * M₀ * L₀ := by
          rw [hcubic_cos, hs_sq]
    _ = -2 * M₀ * (s ^ 2 * 3) * ((s * Real.sqrt 3) / Real.sqrt L₀) + 2 * M₀ * L₀ := by ring
    _ = -2 * M₀ * L₀ * 1 + 2 * M₀ * L₀ := by
          rw [hs_sq, hs3, div_self (Real.sqrt_pos.mpr hL₀_pos).ne']
          ring
    _ = 0 := by ring

/-- Uniqueness of the outer root `R₀` on `(3 M₀, ∞)`: `R₀` is the only solution of
`(1 - 2 M₀ / r) (L₀ / r²) = 1` strictly greater than `3 M₀`. -/
theorem innerShellRadius_unique {M₀ L₀ r : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) (hr : photonSphereRadius M₀ < r)
    (heq : vacuumPhotonEq M₀ L₀ 1 r) :
    r = innerShellRadius M₀ L₀ := by
  set R₀ := innerShellRadius M₀ L₀
  have hR₀_gt : 3 * M₀ < R₀ := by
    simpa [photonSphereRadius_def] using innerShellRadius_gt_photonSphere hM₀ hL₀
  have hr_gt : 3 * M₀ < r := by simpa [photonSphereRadius_def] using hr
  have hr_pos : 0 < r := by linarith
  have hR₀_pos : 0 < R₀ := by linarith
  have hL₀_eq : L₀ = R₀ ^ 3 / (R₀ - 2 * M₀) := by
    have hspec := innerShellRadius_spec hM₀ hL₀
    rw [vacuumPhotonEq_iff_cubic hR₀_pos.ne', one_pow, one_mul] at hspec
    rw [eq_div_iff (by linarith)]
    linarith
  have hcub_r : r ^ 3 - L₀ * r + 2 * M₀ * L₀ = 0 := by
    rw [vacuumPhotonEq_iff_cubic hr_pos.ne', one_pow, one_mul] at heq
    exact heq
  have hcub_R₀ : R₀ ^ 3 - L₀ * R₀ + 2 * M₀ * L₀ = 0 := by
    have h := innerShellRadius_spec hM₀ hL₀
    rw [vacuumPhotonEq_iff_cubic hR₀_pos.ne', one_pow, one_mul] at h
    exact h
  have hfact : r ^ 3 - L₀ * r + 2 * M₀ * L₀ = (r - R₀) * (r ^ 2 + R₀ * r + R₀ ^ 2 - L₀) := by
    linear_combination hcub_R₀
  rw [hcub_r] at hfact
  have hquad_pos : 0 < r ^ 2 + R₀ * r + R₀ ^ 2 - L₀ := by
    rw [hL₀_eq]
    have hdecomp : r ^ 2 + R₀ * r + R₀ ^ 2 - R₀ ^ 3 / (R₀ - 2 * M₀) =
        (r - 3 * M₀) * (r + 3 * M₀ + R₀) +
          M₀ * (R₀ - 3 * M₀) * (R₀ + 6 * M₀) / (R₀ - 2 * M₀) := by
      field_simp [show R₀ - 2 * M₀ ≠ 0 by linarith]
      ring
    rw [hdecomp]
    have h1 : 0 < (r - 3 * M₀) * (r + 3 * M₀ + R₀) :=
      mul_pos (by linarith) (by linarith)
    have h2 : 0 ≤ M₀ * (R₀ - 3 * M₀) * (R₀ + 6 * M₀) / (R₀ - 2 * M₀) :=
      div_nonneg (mul_nonneg (mul_nonneg hM₀ (by linarith)) (by linarith)) (by linarith)
    linarith
  rcases mul_eq_zero.mp hfact.symm with hzero | hzero
  · exact sub_eq_zero.mp hzero
  · linarith

/-- Explicit asymptotic estimate (`Lemma \ref{Walpha}`): for `M₀ ≥ 0` and `L₀ ≥ 54 M₀² + 1`,
`1 - (2 √2 M₀ + 1) / √L₀ ≤ R₀ / √L₀ ≤ 1`. -/
theorem innerShellRadius_asymptotic {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀) (hL₀ : 54 * M₀ ^ 2 + 1 ≤ L₀) :
    1 - (2 * Real.sqrt 2 * M₀ + 1) / Real.sqrt L₀ ≤ innerShellRadius M₀ L₀ / Real.sqrt L₀ ∧
      innerShellRadius M₀ L₀ / Real.sqrt L₀ ≤ 1 := by
  have hcrit : criticalAngularMomentum M₀ 1 < L₀ := by
    rw [criticalAngularMomentum_def]
    nlinarith [sq_nonneg M₀]
  have hL₀_pos : 0 < L₀ := by nlinarith [sq_nonneg M₀]
  have hsqrtL_pos : 0 < Real.sqrt L₀ := Real.sqrt_pos.mpr hL₀_pos
  refine ⟨?_, (div_le_one hsqrtL_pos).mpr (innerShellRadius_le_sqrt hM₀ hcrit)⟩
  set a := M₀ / Real.sqrt (L₀ / 27 - M₀ ^ 2)
  set θ := (Real.pi / 2 + Real.arctan a) / 3
  have ha_nn : 0 ≤ a := div_nonneg hM₀ (Real.sqrt_nonneg _)
  have harctan_le : Real.arctan a ≤ a := by
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · simp [← ha0]
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x ↦ (1 + x ^ 2)⁻¹) ha_pos
        (fun x _ ↦ (Real.hasDerivAt_arctan x).continuousAt.continuousWithinAt)
        (fun x _ ↦ by simpa [one_div] using Real.hasDerivAt_arctan x)
      rw [Real.arctan_zero, sub_zero, sub_zero, eq_div_iff ha_pos.ne'] at hc
      have hinv : (1 + c ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg c])
      nlinarith
  have hcos_diff : Real.sqrt 3 / 2 - Real.cos θ ≤ a / 3 := by
    have h1 : |Real.cos (Real.pi / 6) - Real.cos θ| ≤ |Real.pi / 6 - θ| :=
      Real.abs_cos_sub_cos_le (Real.pi / 6) θ
    have h2 : |Real.pi / 6 - θ| = Real.arctan a / 3 := by
      rw [show Real.pi / 6 - θ = -(Real.arctan a / 3) by ring, abs_neg,
        abs_of_nonneg (div_nonneg (Real.arctan_nonneg.mpr ha_nn) (by norm_num))]
    rw [Real.cos_pi_div_six] at h1
    linarith [le_abs_self (Real.sqrt 3 / 2 - Real.cos θ)]
  have hsub_ge : L₀ / 54 ≤ L₀ / 27 - M₀ ^ 2 := by linarith
  have ha_le : a ≤ 3 * Real.sqrt 6 * M₀ / Real.sqrt L₀ := by
    have h54 : Real.sqrt 54 = 3 * Real.sqrt 6 := by
      rw [show (54 : ℝ) = 3 ^ 2 * 6 by norm_num, Real.sqrt_mul (sq_nonneg 3),
        Real.sqrt_sq (by norm_num)]
    have hsqrt_ge : Real.sqrt L₀ / (3 * Real.sqrt 6) ≤ Real.sqrt (L₀ / 27 - M₀ ^ 2) := by
      rw [← h54, ← Real.sqrt_div hL₀_pos.le 54]
      exact Real.sqrt_le_sqrt hsub_ge
    have hs_pos : 0 < Real.sqrt L₀ / (3 * Real.sqrt 6) := by positivity
    calc a = M₀ / Real.sqrt (L₀ / 27 - M₀ ^ 2) := rfl
      _ ≤ M₀ / (Real.sqrt L₀ / (3 * Real.sqrt 6)) :=
          div_le_div_of_nonneg_left hM₀ hs_pos hsqrt_ge
      _ = 3 * Real.sqrt 6 * M₀ / Real.sqrt L₀ := by
          rw [div_div_eq_mul_div]
          ring
  have hratio : innerShellRadius M₀ L₀ / Real.sqrt L₀ = (2 / Real.sqrt 3) * Real.cos θ := by
    have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
    calc innerShellRadius M₀ L₀ / Real.sqrt L₀
        = 2 * (Real.sqrt L₀ / Real.sqrt 3) * Real.cos θ / Real.sqrt L₀ := by
          rw [innerShellRadius_def, Real.sqrt_div hL₀_pos.le 3]
      _ = (2 / Real.sqrt 3) * Real.cos θ := by
          field_simp [hsqrt3_pos.ne', hsqrtL_pos.ne']
  have herr : (2 / Real.sqrt 3) * (a / 3) ≤ 2 * Real.sqrt 2 * M₀ / Real.sqrt L₀ := by
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul zero_le_two]
    have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
    calc (2 / Real.sqrt 3) * (a / 3)
        ≤ (2 / Real.sqrt 3) * ((3 * Real.sqrt 6 * M₀ / Real.sqrt L₀) / 3) := by
          gcongr
      _ = 2 * Real.sqrt 2 * M₀ / Real.sqrt L₀ := by
          rw [h6]
          field_simp [hsqrt3_pos.ne', hsqrtL_pos.ne']
  have h1_pos : 0 < 1 / Real.sqrt L₀ := div_pos zero_lt_one hsqrtL_pos
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  refine le_of_lt ?_
  calc 1 - (2 * Real.sqrt 2 * M₀ + 1) / Real.sqrt L₀
      < 1 - 2 * Real.sqrt 2 * M₀ / Real.sqrt L₀ := by
        rw [add_div]
        linarith
    _ ≤ 1 - (2 / Real.sqrt 3) * (a / 3) := by linarith
    _ ≤ 1 - (2 / Real.sqrt 3) * (Real.sqrt 3 / 2 - Real.cos θ) := by
        gcongr
    _ = (2 / Real.sqrt 3) * Real.cos θ := by
        field_simp [hsqrt3_pos.ne']
        ring
    _ = innerShellRadius M₀ L₀ / Real.sqrt L₀ := hratio.symm

/-- **Lemma `\ref{Walpha}`**: for any black hole mass `M₀ ≥ 0`, there exists `C > 0` such that
`1 - C / √L₀ ≤ R₀ / √L₀ ≤ 1` for all sufficiently large `L₀`. -/
theorem exists_innerShellRadius_asymptotic {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ C > 0, ∀ᶠ L₀ in Filter.atTop,
      1 - C / Real.sqrt L₀ ≤ innerShellRadius M₀ L₀ / Real.sqrt L₀ ∧
        innerShellRadius M₀ L₀ / Real.sqrt L₀ ≤ 1 := by
  refine ⟨2 * Real.sqrt 2 * M₀ + 1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (54 * M₀ ^ 2 + 1)] with L₀ hL₀
  exact innerShellRadius_asymptotic hM₀ hL₀

/-- Asymptotic ratio limit `R₀ / √L₀ → 1` as `L₀ → ∞` (`Lemma \ref{Walpha}`). -/
theorem tendsto_innerShellRadius_div_sqrt {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    Filter.Tendsto (fun L₀ ↦ innerShellRadius M₀ L₀ / Real.sqrt L₀) Filter.atTop (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := exists_innerShellRadius_asymptotic hM₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
    (hC.mono fun _ h ↦ h.1) (hC.mono fun _ h ↦ h.2)
  have hdiv : Filter.Tendsto (fun L₀ : ℝ ↦ C / Real.sqrt L₀) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  simpa using tendsto_const_nhds.sub hdiv

/-- Divergence `R₀ → ∞` as `L₀ → ∞`. -/
theorem tendsto_innerShellRadius_atTop {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    Filter.Tendsto (innerShellRadius M₀) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto
      (fun L₀ ↦ (innerShellRadius M₀ L₀ / Real.sqrt L₀) * Real.sqrt L₀)
      Filter.atTop Filter.atTop :=
    (tendsto_innerShellRadius_div_sqrt hM₀).pos_mul_atTop zero_lt_one
      (Real.tendsto_sqrt_atTop.comp tendsto_id)
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L₀ hL₀
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hL₀).ne'

/-- Angular momentum parameter `L₀ = R₀³ / (R₀ - 2 M₀)` corresponding to a prescribed inner shell
radius `R₀ > 3 M₀`. -/
noncomputable def angularMomentumOfRadius (M₀ R₀ : ℝ) : ℝ :=
  R₀ ^ 3 / (R₀ - 2 * M₀)

theorem angularMomentumOfRadius_def (M₀ R₀ : ℝ) :
    angularMomentumOfRadius M₀ R₀ = R₀ ^ 3 / (R₀ - 2 * M₀) := by rfl

/-- Strictly supercritical angular momentum bound `L_* < L₀(R₀)` whenever `R₀ > 3 M₀`. -/
theorem angularMomentumOfRadius_gt_critical {M₀ R₀ : ℝ} (hM₀ : 0 ≤ M₀) (hR₀ : 3 * M₀ < R₀) :
    criticalAngularMomentum M₀ 1 < angularMomentumOfRadius M₀ R₀ := by
  rw [criticalAngularMomentum_def, angularMomentumOfRadius_def, ← sub_pos]
  have hsub : 0 < R₀ - 2 * M₀ := by linarith
  have hid : R₀ ^ 3 / (R₀ - 2 * M₀) - 27 * M₀ ^ 2 * 1 ^ 2 =
      (R₀ - 3 * M₀) ^ 2 * (R₀ + 6 * M₀) / (R₀ - 2 * M₀) := by
    field_simp [hsub.ne']
    ring
  rw [hid]
  have h1 : 0 < (R₀ - 3 * M₀) ^ 2 := sq_pos_of_pos (by linarith)
  have h2 : 0 < R₀ + 6 * M₀ := by linarith
  positivity

/-- Positivity of `angularMomentumOfRadius M₀ R₀` for `M₀ ≥ 0` and `3 M₀ < R₀`. -/
theorem angularMomentumOfRadius_pos {M₀ R₀ : ℝ} (hM₀ : 0 ≤ M₀) (hR₀ : 3 * M₀ < R₀) :
    0 < angularMomentumOfRadius M₀ R₀ := by
  have hcrit : 0 ≤ criticalAngularMomentum M₀ 1 := by
    rw [criticalAngularMomentum_def]
    positivity
  exact lt_of_le_of_lt hcrit (angularMomentumOfRadius_gt_critical hM₀ hR₀)

/-- Right inverse `R₀(L₀(R₀)) = R₀` for `R₀ > 3 M₀`. -/
theorem innerShellRadius_angularMomentumOfRadius {M₀ R₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hR₀ : 3 * M₀ < R₀) :
    innerShellRadius M₀ (angularMomentumOfRadius M₀ R₀) = R₀ := by
  symm
  have hgt_ps : photonSphereRadius M₀ < R₀ := by
    rw [photonSphereRadius_def]
    exact hR₀
  refine innerShellRadius_unique hM₀ (angularMomentumOfRadius_gt_critical hM₀ hR₀) hgt_ps ?_
  have hR₀_pos : 0 < R₀ := by linarith
  have hsub : R₀ - 2 * M₀ ≠ 0 := by linarith
  rw [vacuumPhotonEq_iff, angularMomentumOfRadius_def]
  field_simp [hR₀_pos.ne', hsub]

/-- Left inverse `L₀(R₀(L₀)) = L₀` for `L₀ > 27 M₀²`. -/
theorem angularMomentumOfRadius_innerShellRadius {M₀ L₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hL₀ : criticalAngularMomentum M₀ 1 < L₀) :
    angularMomentumOfRadius M₀ (innerShellRadius M₀ L₀) = L₀ := by
  set R₀ := innerShellRadius M₀ L₀
  have hR₀_gt : 2 * M₀ < R₀ := two_mul_lt_innerShellRadius hM₀ hL₀
  have hR₀_pos : 0 < R₀ := innerShellRadius_pos hM₀ hL₀
  have hspec := innerShellRadius_spec hM₀ hL₀
  rw [vacuumPhotonEq_iff_cubic hR₀_pos.ne', one_pow, one_mul] at hspec
  rw [angularMomentumOfRadius_def, div_eq_iff (by linarith)]
  linarith

end VacuumPhotonSphere

end Papers.arxiv_2102_08170
