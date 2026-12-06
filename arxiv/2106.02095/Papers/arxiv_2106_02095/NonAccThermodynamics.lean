module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Usman A. Gillani, Rehana Rahim, Khalid
   Saifullah, "The non-Kerr black hole with acceleration", arXiv:2106.02095 (v1),
   https://arxiv.org/abs/2106.02095, DOI: https://doi.org/10.1140/epjc/s10052-021-09641-4.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2106_02095.SpacetimeGeometry
public import Papers.arxiv_2106_02095.Thermodynamics

import Mathlib.Topology.Order.IntermediateValue

/-!
# Uncharged, Non-Accelerating, and Sign-Behavior Black Hole Thermodynamics

Formalization of the remaining spacetime-horizon and thermodynamic results from Sections 2, 3.2, 4,
and 5 of Gillani, Rahim, and Saifullah, *The non-Kerr black hole with acceleration* under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2106_02095.horizonFn_deform_zero_eq`,
  `Papers.arxiv_2106_02095.horizonFn_deform_zero_charge_zero_eq`,
  `Papers.arxiv_2106_02095.horizonFn_deform_zero_outer_root`,
  `Papers.arxiv_2106_02095.unchargedMetricMatrix_det_eq_zero_of_one_add_deform_eq_zero`,
  `Papers.arxiv_2106_02095.rhoSq_eq_zero_iff`: Kerr--Newman / Kerr horizon factorization at
  $\varepsilon = 0$, determinant vanishing on the uncharged singularity surface `1 + h = 0`, and the
  Kerr-like ring singularity locus `ρ² = 0`.
* `Papers.arxiv_2106_02095.unchargedSurfaceGravity_eq`,
  `Papers.arxiv_2106_02095.unchargedHawkingTemp_eq`,
  `Papers.arxiv_2106_02095.unchargedAngularVelocity_eq`,
  `Papers.arxiv_2106_02095.unchargedHorizonArea_eq`,
  `Papers.arxiv_2106_02095.unchargedBhEntropy_eq`: uncharged accelerating thermodynamic
  identities (`q = 0`).
* `Papers.arxiv_2106_02095.nonKerrMatrix`,
  `Papers.arxiv_2106_02095.nonKerrMatrix_deform_zero`,
  `Papers.arxiv_2106_02095.nonAccSurfaceGravity_eq`,
  `Papers.arxiv_2106_02095.nonAccHawkingTemp_eq`,
  `Papers.arxiv_2106_02095.nonAccAngularVelocity_eq`,
  `Papers.arxiv_2106_02095.nonAccHorizonArea_eq`,
  `Papers.arxiv_2106_02095.nonAccBhEntropy_eq`,
  `Papers.arxiv_2106_02095.nonAccFirstLaw_substitution_eq`: non-accelerating, uncharged non-Kerr
  metric tensor and thermodynamic identities (`α = 0, q = 0`).
* `Papers.arxiv_2106_02095.hawkingTemp_nonAcc_pos_of_pos`,
  `Papers.arxiv_2106_02095.hawkingTemp_nonAcc_equatorial_pos`,
  `Papers.arxiv_2106_02095.exists_horizon_hawkingTemp_pos_nonAcc`,
  `Papers.arxiv_2106_02095.surfaceGravity_neg_of_accel_ge_inv`,
  `Papers.arxiv_2106_02095.hawkingTemp_neg_of_accel_ge_inv`,
  `Papers.arxiv_2106_02095.exists_horizon_hawkingTemp_neg_accel`,
  `Papers.arxiv_2106_02095.hawkingTemp_pos_of_small_accel`,
  `Papers.arxiv_2106_02095.exists_horizon_hawkingTemp_pos_table2`,
  `Papers.arxiv_2106_02095.hawkingTemp_equatorial_strictAnti_accel`,
  `Papers.arxiv_2106_02095.exists_horizon_table2_temp_lt_nonAcc`: Hawking temperature positivity
  for non-accelerating and small-acceleration regimes, negativity for `1 - α^2 * r_+^2 ≤ 0`,
  strict decrease with acceleration `α`, and Table 2 horizon root witnesses.
* `Papers.arxiv_2106_02095.bhEntropy_on_equatorial_horizon`,
  `Papers.arxiv_2106_02095.bhEntropy_deform_zero_accel_zero_on_horizon`,
  `Papers.arxiv_2106_02095.bhEntropy_kerrNewman_strictMono_mass`,
  `Papers.arxiv_2106_02095.bhEntropy_kerrNewman_strictAnti_charge`,
  `Papers.arxiv_2106_02095.bhEntropy_nonAcc_strictMono_mass`,
  `Papers.arxiv_2106_02095.exists_horizon_charge_decreases_entropy_accel`,
  `Papers.arxiv_2106_02095.exists_horizon_second_law_accel_table1`: Second Law monotonicity in
  mass and charge-induced entropy reduction.

## Source correspondence and errata

* `ThermoAccNkerr_v10.tex` (`arXiv:2106.02095v1`):
  - Secs. 2.1--2.2: `h = 0` factorization of Eq. (`2.4`), uncharged `1 + h = 0` determinant
    vanishing (`horizonFn_deform_zero_eq`,
    `unchargedMetricMatrix_det_eq_zero_of_one_add_deform_eq_zero`), and Kerr-like ring singularity
    at `r = 0, cos θ = 0` (`rhoSq_eq_zero_iff`).
  - Sec. 3.2, Eqs. (`5.5`), (`5.6`), lines 464, 488, 492, Table 1: uncharged
    accelerating thermodynamic formulas, omitting the extraneous `P` factor from Eq. (`5.6`) and
    line 488.
  - Sec. 4, Eqs. (`3.9a`), (`3.10a`), lines 537, 550, 553, 565--568, Table 2:
    non-accelerating, uncharged non-Kerr formulas, correcting source typos: Eq. (`3.9a`) and lines
    565--568 wrote `M` in place of `M^3`; line 537 wrote `2π` and `M` in place of `4π` and `M^3`
    (Table 2 col. 3 uses `4π` whereas Fig. `jpt` plots `2π`); lines 550 and 553 omitted outer
    parentheses around the numerators; Table 2 acceleration comparison (`α` decreases `T_H`).
  - Sec. 5, Figs. `cht`, `nt`, `jpt`, `cent`, `ent`, `sjp`, Tables 1 and 2:
    temperature sign behavior for `α < 1 / r_+` vs `α ≥ 1 / r_+`, Second Law entropy
    monotonicity, and charge decreasing entropy.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_02095

/-! ### 1. Horizon Factorization (`h = 0`) and Uncharged Determinant Vanishing -/

/-- When the deformation vanishes (`ε = 0`) and `a² + q² ≤ M²`, `horizonFn` factors into the
Kerr--Newman event/Cauchy roots and the acceleration factor `1 - α² r²`. -/
theorem horizonFn_deform_zero_eq (M a q α r θ : ℝ) (hdisc : a ^ 2 + q ^ 2 ≤ M ^ 2) :
    horizonFn M a q α 0 r θ =
      (r - (M + Real.sqrt (M ^ 2 - a ^ 2 - q ^ 2))) *
        (r - (M - Real.sqrt (M ^ 2 - a ^ 2 - q ^ 2))) * (1 - α ^ 2 * r ^ 2) := by
  rw [horizonFn_deform_zero, radialMetricPoly_def]
  have hnonneg : 0 ≤ M ^ 2 - a ^ 2 - q ^ 2 := by linarith
  have hsq : Real.sqrt (M ^ 2 - a ^ 2 - q ^ 2) ^ 2 = M ^ 2 - a ^ 2 - q ^ 2 :=
    Real.sq_sqrt hnonneg
  linear_combination (1 - α ^ 2 * r ^ 2) * hsq

/-- Uncharged specialization (`q = 0`) of the Kerr horizon factorization at `ε = 0`. -/
theorem horizonFn_deform_zero_charge_zero_eq (M a α r θ : ℝ) (hdisc : a ^ 2 ≤ M ^ 2) :
    horizonFn M a 0 α 0 r θ =
      (r - (M + Real.sqrt (M ^ 2 - a ^ 2))) *
        (r - (M - Real.sqrt (M ^ 2 - a ^ 2))) * (1 - α ^ 2 * r ^ 2) := by
  simpa using horizonFn_deform_zero_eq M a 0 α r θ (by simpa using hdisc)

/-- The outer Kerr--Newman radius `M + √(M² - a² - q²)` is an exact root of `horizonFn` when
`ε = 0` and `a² + q² ≤ M²`. -/
theorem horizonFn_deform_zero_outer_root (M a q α θ : ℝ) (hdisc : a ^ 2 + q ^ 2 ≤ M ^ 2) :
    horizonFn M a q α 0 (M + Real.sqrt (M ^ 2 - a ^ 2 - q ^ 2)) θ = 0 := by
  rw [horizonFn_deform_zero_eq M a q α _ θ hdisc, sub_self, zero_mul, zero_mul]

/-- Determinant of the uncharged accelerating non-Kerr metric tensor vanishes on the intrinsic
curvature singularity surface `1 + h = 0`. -/
theorem unchargedMetricMatrix_det_eq_zero_of_one_add_deform_eq_zero (M a α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hP : polarMetricPoly M a 0 α θ ≠ 0) (hH : horizonFn M a 0 α ε r θ ≠ 0)
    (hh : 1 + deformFn M a ε r θ = 0) :
    (unchargedMetricMatrix M a α ε r θ).det = 0 := by
  rw [← metricMatrix_charge_zero]
  exact metricMatrix_det_eq_zero_of_one_add_deform_eq_zero M a 0 α ε r θ hρ hΩ hP hH hh

/-- For nonzero spin `a ≠ 0`, the Kerr-like denominator `ρ² = r² + a² cos² θ` vanishes if and
only if `r = 0` and `cos θ = 0` (the equatorial ring `θ = π/2` mod `π`), contrasting with the
deformed curvature singularity locus `1 + h = 0`. -/
theorem rhoSq_eq_zero_iff {a r θ : ℝ} (ha : a ≠ 0) :
    rhoSq a r θ = 0 ↔ r = 0 ∧ Real.cos θ = 0 := by
  rw [rhoSq_def, add_eq_zero_iff_of_nonneg (sq_nonneg r) (mul_nonneg (sq_nonneg a) (sq_nonneg _))]
  simp [ha]

/-! ### 2. Uncharged Accelerating Thermodynamic Identities (`q = 0`) -/

/-- Uncharged (`q = 0`) accelerating surface gravity at horizon radius `rp` and angle `θ`. -/
theorem unchargedSurfaceGravity_eq (M a α ε rp θ : ℝ) :
    surfaceGravity M a 0 α ε rp θ =
      conformalFactor α rp θ ^ 2 / (2 * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        ((1 - α ^ 2 * rp ^ 2) * (2 * rp - 2 * M) -
          2 * α ^ 2 * rp * (a ^ 2 + rp ^ 2 - 2 * M * rp) +
          a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
            (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
              4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) := by
  rw [surfaceGravity_eq]
  ring_nf

/-- Uncharged (`q = 0`) accelerating Hawking temperature at horizon radius `rp` and angle `θ`. -/
theorem unchargedHawkingTemp_eq (M a α ε rp θ : ℝ) :
    hawkingTemp M a 0 α ε rp θ =
      conformalFactor α rp θ ^ 2 /
          (4 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        ((1 - α ^ 2 * rp ^ 2) * (2 * rp - 2 * M) -
          2 * α ^ 2 * rp * (a ^ 2 + rp ^ 2 - 2 * M * rp) +
          a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
            (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
              4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) := by
  rw [hawkingTemp_eq]
  ring_nf

/-- Uncharged (`q = 0`) accelerating angular velocity `-g_{tφ} / g_{φφ}` without the extraneous
`P` factor in the numerator, on the regular domain where `g_{φφ} ≠ 0` (`hden`). -/
theorem unchargedAngularVelocity_eq {M a α ε rp θ : ℝ}
    (hs : Real.sin θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0) (hΩ : conformalFactor α rp θ ≠ 0)
    (hden : polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2) * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    angularVelocity M a 0 α ε rp θ =
      a * (polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) -
          (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2)) *
          (1 + deformFn M a ε rp θ) /
        (polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) ^ 2 -
          (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2) * a ^ 2 *
            Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ)) := by
  have hden' : polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a 0 α rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0 := by
    rw [radialMetricPoly_def]
    simpa using hden
  rw [angularVelocity_eq hs hρ hΩ hden', radialMetricPoly_def]
  ring_nf

/-- Uncharged (`q = 0`) accelerating horizon area without the extraneous `P` factor in the
denominator, on the regular domain where `g_{φφ} ≠ 0` (`hden`). -/
theorem unchargedHorizonArea_eq {M a α ε rp θ : ℝ}
    (ha : a ≠ 0) (hs : Real.sin θ ≠ 0)
    (hPQ : polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) -
      (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2) ≠ 0)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0)
    (hρ : rhoSq a rp θ ≠ 0) (hΩ : conformalFactor α rp θ ≠ 0)
    (hden : polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2) * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    horizonArea M a 0 α ε rp θ =
      4 * Real.pi *
          (polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) ^ 2 -
            a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
              (1 - α ^ 2 * rp ^ 2) * (1 + deformFn M a ε rp θ)) /
        ((polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) -
            (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2)) *
          (1 + deformFn M a ε rp θ)) := by
  have hPQ' : polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) -
      radialMetricPoly M a 0 α rp ≠ 0 := by
    rw [radialMetricPoly_def]
    simpa using hPQ
  have hden' : polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a 0 α rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0 := by
    rw [radialMetricPoly_def]
    simpa using hden
  rw [horizonArea_eq_horizonAreaExpr ha hs hPQ' h1h hρ hΩ hden', horizonAreaExpr_def,
    radialMetricPoly_def]
  ring_nf

/-- Uncharged (`q = 0`) accelerating Bekenstein--Hawking entropy `S = A / 4`. -/
theorem unchargedBhEntropy_eq (M a α ε rp θ : ℝ) :
    bhEntropy M a 0 α ε rp θ =
      Real.pi *
          (polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) ^ 2 -
            a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
              (1 - α ^ 2 * rp ^ 2) * (1 + deformFn M a ε rp θ)) /
        ((polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) -
            (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2)) *
          (1 + deformFn M a ε rp θ)) := by
  rw [bhEntropy_eq, radialMetricPoly_def]
  ring_nf

/-! ### 3. Non-Accelerating, Uncharged Non-Kerr Black Hole (`α = 0, q = 0`) -/

/-- Coordinate metric tensor of the non-accelerating, uncharged non-Kerr spacetime (`q = 0` in the
charged non-Kerr metric). -/
def nonKerrMatrix (M a ε r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  chargedNonKerr23aMatrix M a 0 ε r θ

theorem nonKerrMatrix_def (M a ε r θ : ℝ) :
    nonKerrMatrix M a ε r θ = chargedNonKerr23aMatrix M a 0 ε r θ := by rfl

/-- Setting the deformation parameter `ε = 0` in `nonKerrMatrix` recovers the Kerr metric
whenever `ρ² ≠ 0`. -/
theorem nonKerrMatrix_deform_zero (M a r θ : ℝ) (hρ : rhoSq a r θ ≠ 0) :
    nonKerrMatrix M a 0 r θ = kerrMatrix M a r θ := by
  rw [nonKerrMatrix_def]
  exact chargedNonKerr23aMatrix_deform_zero_charge_zero M a r θ hρ

/-- Non-accelerating, uncharged (`α = 0, q = 0`) surface gravity with corrected `M³` factor. -/
theorem nonAccSurfaceGravity_eq (M a ε rp θ : ℝ) :
    surfaceGravity M a 0 0 ε rp θ =
      1 / (2 * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        (2 * rp - 2 * M +
          a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
            (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
              4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) := by
  rw [surfaceGravity_eq, conformalFactor_zero]
  ring_nf

/-- Non-accelerating, uncharged (`α = 0, q = 0`) Hawking temperature with corrected `4π`
denominator and `M³` factor. -/
theorem nonAccHawkingTemp_eq (M a ε rp θ : ℝ) :
    hawkingTemp M a 0 0 ε rp θ =
      1 / (4 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        (2 * rp - 2 * M +
          a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
            (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
              4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) := by
  rw [hawkingTemp_eq, conformalFactor_zero]
  ring_nf

/-- Non-accelerating, uncharged (`α = 0, q = 0`) angular velocity matching `angularVelocity`,
on the regular domain where `g_{φφ} ≠ 0` (`hden`). -/
theorem nonAccAngularVelocity_eq {M a ε rp θ : ℝ}
    (hs : Real.sin θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0)
    (hden : (rp ^ 2 + a ^ 2) ^ 2 -
      a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    angularVelocity M a 0 0 ε rp θ =
      a * ((rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2)) *
          (1 + deformFn M a ε rp θ) /
        ((rp ^ 2 + a ^ 2) ^ 2 -
          a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
            (1 + deformFn M a ε rp θ)) := by
  have hden' : polarMetricPoly M a 0 0 θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a 0 0 rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0 := by
    rw [polarMetricPoly_accel_zero, radialMetricPoly_accel_zero]
    convert hden using 1
    ring
  rw [angularVelocity_eq hs hρ (by simp) hden', polarMetricPoly_accel_zero,
    radialMetricPoly_accel_zero]
  ring_nf

/-- Non-accelerating, uncharged (`α = 0, q = 0`) horizon area with parenthesized numerator, on the
regular domain where `g_{φφ} ≠ 0` (`hden`). -/
theorem nonAccHorizonArea_eq {M a ε rp θ : ℝ}
    (ha : a ≠ 0) (hs : Real.sin θ ≠ 0) (hM : M ≠ 0) (hrp : rp ≠ 0)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0)
    (hden : (rp ^ 2 + a ^ 2) ^ 2 -
      a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    horizonArea M a 0 0 ε rp θ =
      4 * Real.pi *
          ((rp ^ 2 + a ^ 2) ^ 2 -
            a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
              (1 + deformFn M a ε rp θ)) /
        (((rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2)) *
          (1 + deformFn M a ε rp θ)) := by
  have hPQ : polarMetricPoly M a 0 0 θ * (rp ^ 2 + a ^ 2) -
      radialMetricPoly M a 0 0 rp ≠ 0 := by
    rw [polarMetricPoly_accel_zero, radialMetricPoly_accel_zero]
    have h2 : 2 * M * rp ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hM) hrp
    convert h2 using 1
    ring
  have hden' : polarMetricPoly M a 0 0 θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a 0 0 rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0 := by
    rw [polarMetricPoly_accel_zero, radialMetricPoly_accel_zero]
    convert hden using 1
    ring
  rw [horizonArea_eq_horizonAreaExpr ha hs hPQ h1h hρ (by simp) hden', horizonAreaExpr_def,
    polarMetricPoly_accel_zero, radialMetricPoly_accel_zero]
  ring_nf

/-- Non-accelerating, uncharged (`α = 0, q = 0`) Bekenstein--Hawking entropy with parenthesized
numerator. -/
theorem nonAccBhEntropy_eq (M a ε rp θ : ℝ) :
    bhEntropy M a 0 0 ε rp θ =
      Real.pi *
          ((rp ^ 2 + a ^ 2) ^ 2 -
            a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
              (1 + deformFn M a ε rp θ)) /
        (((rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2)) *
          (1 + deformFn M a ε rp θ)) := by
  rw [bhEntropy_eq, polarMetricPoly_accel_zero, radialMetricPoly_accel_zero]
  ring_nf

/-- Non-accelerating, uncharged (`α = 0, q = 0`) substituted first law with corrected `M³`
factor on the regular domain where `1 + h ≠ 0` and `g_{φφ} ≠ 0` (`hden`). -/
theorem nonAccFirstLaw_substitution_eq {M a ε rp θ dA dJ : ℝ}
    (hs : Real.sin θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0)
    (hden : (rp ^ 2 + a ^ 2) ^ 2 -
      a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    surfaceGravity M a 0 0 ε rp θ / (8 * Real.pi) * dA +
        angularVelocity M a 0 0 ε rp θ * dJ =
      1 / (16 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
          (2 * rp - 2 * M +
            a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
              (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
                4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) * dA +
        a * ((rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2)) *
            (1 + deformFn M a ε rp θ) * dJ /
          ((rp ^ 2 + a ^ 2) ^ 2 -
            a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
              (1 + deformFn M a ε rp θ)) := by
  have hcoeff : 1 / (2 * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) / (8 * Real.pi) =
      1 / (16 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) := by
    field_simp [h1h, hρ, Real.pi_pos.ne']
    ring
  have h1 : surfaceGravity M a 0 0 ε rp θ / (8 * Real.pi) =
      1 / (16 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        (2 * rp - 2 * M +
          a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
            (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
              4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) := by
    rw [nonAccSurfaceGravity_eq, mul_comm (1 / _), ← mul_div_assoc', ← hcoeff]
    ring
  rw [h1, nonAccAngularVelocity_eq hs hρ hden]
  ring

/-! ### 4. Hawking Temperature Sign Behavior -/

private lemma continuousOn_horizonFn {M a q α ε lo hi θ : ℝ} (hlo : 0 < lo) :
    ContinuousOn (fun r ↦ horizonFn M a q α ε r θ) (Set.Icc lo hi) := fun _ hr ↦
  (hasDerivAt_horizonFn
    (rhoSq_pos_of_ne_zero (lt_of_lt_of_le hlo hr.1).ne').ne').continuousAt.continuousWithinAt

private lemma exists_horizon_Icc_of_le {M a q α ε lo hi θ : ℝ}
    (hlo : 0 < lo) (hle : lo ≤ hi)
    (h1 : horizonFn M a q α ε lo θ ≤ 0) (h2 : 0 ≤ horizonFn M a q α ε hi θ) :
    ∃ rp ∈ Set.Icc lo hi, horizonFn M a q α ε rp θ = 0 :=
  intermediate_value_Icc hle (continuousOn_horizonFn hlo) ⟨h1, h2⟩

private lemma exists_horizon_Ioo_of_pos_neg {M a q α ε lo hi θ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi)
    (h1 : 0 < horizonFn M a q α ε lo θ) (h2 : horizonFn M a q α ε hi θ < 0) :
    ∃ rp ∈ Set.Ioo lo hi, horizonFn M a q α ε rp θ = 0 := by
  rcases intermediate_value_Icc' hlt.le (continuousOn_horizonFn hlo) ⟨h2.le, h1.le⟩ with
    ⟨rp, hmem, hrp⟩
  refine ⟨rp, ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩, hrp⟩
  · intro heq; subst heq; linarith
  · intro heq; subst heq; linarith

private lemma exists_horizon_Ioo_of_neg_pos {M a q α ε lo hi θ : ℝ}
    (hlo : 0 < lo) (hlt : lo < hi)
    (h1 : horizonFn M a q α ε lo θ < 0) (h2 : 0 < horizonFn M a q α ε hi θ) :
    ∃ rp ∈ Set.Ioo lo hi, horizonFn M a q α ε rp θ = 0 := by
  rcases intermediate_value_Icc hlt.le (continuousOn_horizonFn hlo) ⟨h1.le, h2.le⟩ with
    ⟨rp, hmem, hrp⟩
  refine ⟨rp, ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩, hrp⟩
  · intro heq; subst heq; linarith
  · intro heq; subst heq; linarith

private lemma horizonFn_equatorial_eq {M a q α ε r : ℝ} (hr : r ≠ 0) :
    horizonFn M a q α ε r (Real.pi / 2) =
      (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2) * (1 - α ^ 2 * r ^ 2) +
        a ^ 2 * ε * M ^ 3 / r ^ 3 := by
  rw [horizonFn_def, radialMetricPoly_def, deformFn_def, rhoSq_def, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  field_simp [hr]
  ring

private lemma radial_deform_deriv_lower_bound {a r θ : ℝ} (hr : 0 < r) :
    -3 / r ^ 4 ≤
      1 / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
        4 * r ^ 2 / (r ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3 := by
  set u := r ^ 2 + a ^ 2 * Real.cos θ ^ 2
  have hu : r ^ 2 ≤ u := by
    dsimp [u]
    linarith [mul_nonneg (sq_nonneg a) (sq_nonneg (Real.cos θ))]
  have hu_pos : 0 < u := lt_of_lt_of_le (sq_pos_of_ne_zero hr.ne') hu
  have h1 : 1 / u ^ 2 - 4 * r ^ 2 / u ^ 3 = (a ^ 2 * Real.cos θ ^ 2 - 3 * r ^ 2) / u ^ 3 := by
    field_simp [hu_pos.ne']
    dsimp [u]
    ring
  have h2 : (-3 * r ^ 2) / u ^ 3 ≤ (a ^ 2 * Real.cos θ ^ 2 - 3 * r ^ 2) / u ^ 3 := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg hu_pos.le 3)
    linarith [mul_nonneg (sq_nonneg a) (sq_nonneg (Real.cos θ))]
  have h3 : -3 / r ^ 4 ≤ (-3 * r ^ 2) / u ^ 3 := by
    have hu3 : (r ^ 2) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (sq_nonneg r) hu 3
    rw [div_le_div_iff₀ (pow_pos hr 4) (pow_pos hu_pos 3)]
    nlinarith [sq_nonneg r]
  linarith

/-- For non-accelerating uncharged non-Kerr parameters (`α = 0, q = 0`), the Hawking temperature
is strictly positive whenever `0 < 1 + h` and the radial mass excess `2(r_+ - M)` dominates the
deformation term `3 a² ε M³ / r_+⁴`. -/
theorem hawkingTemp_nonAcc_pos_of_pos {M a ε rp θ : ℝ}
    (hM : 0 ≤ M) (hrp : 0 < rp) (hε : 0 ≤ ε)
    (h1h : 0 < 1 + deformFn M a ε rp θ)
    (hbound : 3 * a ^ 2 * ε * M ^ 3 / rp ^ 4 < 2 * (rp - M)) :
    0 < hawkingTemp M a 0 0 ε rp θ := by
  rw [nonAccHawkingTemp_eq]
  have hρ : 0 < rhoSq a rp θ := rhoSq_pos_of_ne_zero hrp.ne'
  have hpre : 0 < 1 / (4 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) :=
    div_pos one_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) h1h) hρ)
  have hlow := radial_deform_deriv_lower_bound (a := a) (θ := θ) hrp
  set X := 1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
    4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3
  have hc_nonneg : 0 ≤ a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 := by positivity
  have hC_nonneg : 0 ≤ a ^ 2 * ε * M ^ 3 := by positivity
  have hc_le : a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 ≤ a ^ 2 * ε * M ^ 3 := by
    calc a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2
        ≤ a ^ 2 * ε * M ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (Real.sin_sq_le_one θ) hC_nonneg
      _ = a ^ 2 * ε * M ^ 3 := mul_one _
  have hterm : -(3 * a ^ 2 * ε * M ^ 3 / rp ^ 4) ≤
      a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 * X := by
    by_cases hX : 0 ≤ X
    · have h0 : -(3 * a ^ 2 * ε * M ^ 3 / rp ^ 4) ≤ 0 := neg_nonpos.mpr (by positivity)
      exact h0.trans (mul_nonneg hc_nonneg hX)
    · push Not at hX
      have h1 : a ^ 2 * ε * M ^ 3 * X ≤ a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 * X := by nlinarith
      have h2 : a ^ 2 * ε * M ^ 3 * (-3 / rp ^ 4) ≤ a ^ 2 * ε * M ^ 3 * X :=
        mul_le_mul_of_nonneg_left hlow hC_nonneg
      have h3 : a ^ 2 * ε * M ^ 3 * (-3 / rp ^ 4) = -(3 * a ^ 2 * ε * M ^ 3 / rp ^ 4) := by ring
      linarith
  exact mul_pos hpre (by linarith)

/-- On the equatorial plane `θ = π / 2`, the non-accelerating uncharged Hawking temperature is
strictly positive across the horizon band `r_+ ≥ (3/2) M` whenever `0 < M`, `a² ≤ M² / 4`, and
`0 ≤ ε ≤ 1`. -/
theorem hawkingTemp_nonAcc_equatorial_pos {M a ε rp : ℝ}
    (hM : 0 < M) (ha : a ^ 2 ≤ M ^ 2 / 4) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hrp : (3 / 2) * M ≤ rp) :
    0 < hawkingTemp M a 0 0 ε rp (Real.pi / 2) := by
  have hrp_pos : 0 < rp := by linarith
  have hρ_eq : rhoSq a rp (Real.pi / 2) = rp ^ 2 := by
    rw [rhoSq_def, Real.cos_pi_div_two]
    ring
  have h1h : 0 < 1 + deformFn M a ε rp (Real.pi / 2) := by
    rw [deformFn_def, hρ_eq]
    have hh : 0 ≤ ε * M ^ 3 * rp / (rp ^ 2) ^ 2 := by positivity
    linarith
  have hbound : 3 * a ^ 2 * ε * M ^ 3 / rp ^ 4 < 2 * (rp - M) := by
    have hrp4 : ((3 / 2 : ℝ) * M) ^ 4 ≤ rp ^ 4 := pow_le_pow_left₀ (by linarith) hrp 4
    have hnum : 3 * a ^ 2 * ε * M ^ 3 ≤ 3 * (M ^ 2 / 4) * 1 * M ^ 3 := by
      have hae : a ^ 2 * ε ≤ (M ^ 2 / 4) * 1 := mul_le_mul ha hε1 hε0 (by positivity)
      nlinarith [pow_nonneg hM.le 3]
    have hdiv : 3 * a ^ 2 * ε * M ^ 3 / rp ^ 4 ≤
        (3 * (M ^ 2 / 4) * 1 * M ^ 3) / ((3 / 2 * M) ^ 4) :=
      div_le_div₀ (by positivity) hnum (by positivity) hrp4
    have hval : (3 * (M ^ 2 / 4) * 1 * M ^ 3) / ((3 / 2 * M) ^ 4) = 4 / 27 * M := by
      field_simp [hM.ne']
      ring
    linarith
  exact hawkingTemp_nonAcc_pos_of_pos hM.le hrp_pos hε0 h1h hbound

/-- Existence of an equatorial horizon root `r_+ ∈ [(3/2) M, 2 M]` with strictly positive
Hawking temperature for the non-accelerating uncharged non-Kerr black hole. -/
theorem exists_horizon_hawkingTemp_pos_nonAcc {M a ε : ℝ}
    (hM : 0 < M) (ha : a ^ 2 ≤ M ^ 2 / 4) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ rp ∈ Set.Icc ((3 / 2) * M) (2 * M),
      horizonFn M a 0 0 ε rp (Real.pi / 2) = 0 ∧
      0 < hawkingTemp M a 0 0 ε rp (Real.pi / 2) := by
  have hlo : horizonFn M a 0 0 ε ((3 / 2) * M) (Real.pi / 2) ≤ 0 := by
    rw [horizonFn_equatorial_eq (by linarith)]
    have hae : a ^ 2 * ε ≤ M ^ 2 / 4 := by nlinarith
    have heq : a ^ 2 * ε * M ^ 3 / ((3 / 2 : ℝ) * M) ^ 3 = (8 / 27 : ℝ) * (a ^ 2 * ε) := by
      field_simp [hM.ne']
      ring
    nlinarith [sq_nonneg M]
  have hhi : 0 ≤ horizonFn M a 0 0 ε (2 * M) (Real.pi / 2) := by
    rw [horizonFn_equatorial_eq (by linarith)]
    have h1 : (a ^ 2 + 0 ^ 2 - 2 * M * (2 * M) + (2 * M) ^ 2) * (1 - 0 ^ 2 * (2 * M) ^ 2) =
        a ^ 2 := by ring
    rw [h1]
    have h2 : 0 ≤ a ^ 2 * ε * M ^ 3 / (2 * M) ^ 3 := by positivity
    linarith [sq_nonneg a]
  rcases exists_horizon_Icc_of_le (by linarith) (by linarith) hlo hhi with ⟨rp, hrp, hH⟩
  exact ⟨rp, hrp, hH, hawkingTemp_nonAcc_equatorial_pos hM ha hε0 hε1 hrp.1⟩

/-- Concrete non-vacuity witness at `a = 1 / 2, ε = 1 / 2, θ = π / 2` covering all masses `1 ≤ M`
(including `M = 30, 35, 40, 45, 50`). -/
theorem nonAcc_table2_pos_witness {M : ℝ} (hM : 1 ≤ M) :
    ∃ rp ∈ Set.Icc ((3 / 2) * M) (2 * M),
      horizonFn M (1 / 2) 0 0 (1 / 2) rp (Real.pi / 2) = 0 ∧
      0 < hawkingTemp M (1 / 2) 0 0 (1 / 2) rp (Real.pi / 2) :=
  exists_horizon_hawkingTemp_pos_nonAcc (by linarith) (by nlinarith) (by norm_num) (by norm_num)

/-- When `1 - α² r_+² ≤ 0` (`α ≥ 1 / r_+`), `M < r_+`, `0 < α`, `0 < a² + q² + r_+² - 2 M r_+`,
`0 ≤ ε`, `0 < 1 + h`, `Ω ≠ 0`, and `a² cos² θ ≤ 3 r_+²`, the surface gravity is strictly
negative. -/
theorem surfaceGravity_neg_of_accel_ge_inv {M a q α ε rp θ : ℝ}
    (hα : 0 < α) (hrp : 0 < rp) (hM : 0 ≤ M) (hMrp : M < rp)
    (hαr : 1 - α ^ 2 * rp ^ 2 ≤ 0) (hQ : 0 < a ^ 2 + q ^ 2 + rp ^ 2 - 2 * M * rp)
    (hε : 0 ≤ ε) (h1h : 0 < 1 + deformFn M a ε rp θ) (hΩ : conformalFactor α rp θ ≠ 0)
    (hcos : a ^ 2 * Real.cos θ ^ 2 ≤ 3 * rp ^ 2) :
    surfaceGravity M a q α ε rp θ < 0 := by
  rw [surfaceGravity_eq]
  have hρ : 0 < rhoSq a rp θ := rhoSq_pos_of_ne_zero hrp.ne'
  have hpre : 0 < conformalFactor α rp θ ^ 2 / (2 * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) :=
    div_pos (sq_pos_of_ne_zero hΩ) (mul_pos (mul_pos two_pos h1h) hρ)
  have ht1 : (1 - α ^ 2 * rp ^ 2) * (2 * rp - 2 * M) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hαr (by linarith)
  have ht2 : 0 < 2 * α ^ 2 * rp * (a ^ 2 + q ^ 2 + rp ^ 2 - 2 * M * rp) := by positivity
  have ht3 : a ^ 2 * ε * M ^ 3 * Real.sin θ ^ 2 *
      (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
        4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3) ≤ 0 := by
    set u := rp ^ 2 + a ^ 2 * Real.cos θ ^ 2
    have hu_pos : 0 < u := by
      dsimp [u]
      have h1 : 0 < rp ^ 2 := sq_pos_of_ne_zero hrp.ne'
      have h2 : 0 ≤ a ^ 2 * Real.cos θ ^ 2 := by positivity
      linarith
    have hdiff : 1 / u ^ 2 - 4 * rp ^ 2 / u ^ 3 =
        (a ^ 2 * Real.cos θ ^ 2 - 3 * rp ^ 2) / u ^ 3 := by
      field_simp [hu_pos.ne']
      dsimp [u]
      ring
    rw [hdiff]
    have hnonpos : (a ^ 2 * Real.cos θ ^ 2 - 3 * rp ^ 2) / u ^ 3 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hu_pos.le 3)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
  exact mul_neg_of_pos_of_neg hpre (by linarith)

/-- Under the same large-acceleration hypotheses (`α ≥ 1 / r_+`), the Hawking temperature is
strictly negative. -/
theorem hawkingTemp_neg_of_accel_ge_inv {M a q α ε rp θ : ℝ}
    (hα : 0 < α) (hrp : 0 < rp) (hM : 0 ≤ M) (hMrp : M < rp)
    (hαr : 1 - α ^ 2 * rp ^ 2 ≤ 0) (hQ : 0 < a ^ 2 + q ^ 2 + rp ^ 2 - 2 * M * rp)
    (hε : 0 ≤ ε) (h1h : 0 < 1 + deformFn M a ε rp θ) (hΩ : conformalFactor α rp θ ≠ 0)
    (hcos : a ^ 2 * Real.cos θ ^ 2 ≤ 3 * rp ^ 2) :
    hawkingTemp M a q α ε rp θ < 0 := by
  rw [hawkingTemp_def]
  exact div_neg_of_neg_of_pos
    (surfaceGravity_neg_of_accel_ge_inv hα hrp hM hMrp hαr hQ hε h1h hΩ hcos)
    (by positivity)

/-- Non-vacuity witness at `M = 60, a = 1 / 2, α = 1 / 100, ε = 1 / 2, θ = π / 2` (for any
`q² ≤ 1 / 4`, covering both `q = 1 / 2` and `q = 0`): an actual equatorial horizon root exists in
`(119, 120)` where `1 - α² r_+² < 0`, surface gravity is negative, and Hawking temperature is
negative. -/
theorem exists_horizon_hawkingTemp_neg_accel {q : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    ∃ rp ∈ Set.Ioo (119 : ℝ) 120,
      horizonFn 60 (1 / 2) q (1 / 100) (1 / 2) rp (Real.pi / 2) = 0 ∧
      surfaceGravity 60 (1 / 2) q (1 / 100) (1 / 2) rp (Real.pi / 2) < 0 ∧
      hawkingTemp 60 (1 / 2) q (1 / 100) (1 / 2) rp (Real.pi / 2) < 0 := by
  have hlo : 0 < horizonFn 60 (1 / 2) q (1 / 100) (1 / 2) 119 (Real.pi / 2) := by
    rw [horizonFn_equatorial_eq (by norm_num)]
    nlinarith [sq_nonneg q]
  have hhi : horizonFn 60 (1 / 2) q (1 / 100) (1 / 2) 120 (Real.pi / 2) < 0 := by
    rw [horizonFn_equatorial_eq (by norm_num)]
    nlinarith [sq_nonneg q]
  rcases exists_horizon_Ioo_of_pos_neg (by norm_num) (by norm_num) hlo hhi with ⟨rp, hrp, hH⟩
  have hαr : 1 - (1 / 100 : ℝ) ^ 2 * rp ^ 2 < 0 := by nlinarith [hrp.1]
  have hQneg : ((1 / 2 : ℝ) ^ 2 + q ^ 2 - 2 * 60 * rp + rp ^ 2) *
      (1 - (1 / 100 : ℝ) ^ 2 * rp ^ 2) < 0 := by
    have heq := hH
    rw [horizonFn_equatorial_eq (by linarith [hrp.1])] at heq
    have hdef : 0 < (1 / 2 : ℝ) ^ 2 * (1 / 2) * 60 ^ 3 / rp ^ 3 := by
      have : 0 < rp := by linarith [hrp.1]
      positivity
    linarith
  have hQpos : 0 < (1 / 2 : ℝ) ^ 2 + q ^ 2 + rp ^ 2 - 2 * 60 * rp := by
    nlinarith
  have h1h : 0 < 1 + deformFn 60 (1 / 2) (1 / 2) rp (Real.pi / 2) := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    have : 0 < rp := by linarith [hrp.1]
    have hh : 0 ≤ (1 / 2 : ℝ) * 60 ^ 3 * rp / (rp ^ 2 + (1 / 2) ^ 2 * 0 ^ 2) ^ 2 := by positivity
    linarith
  have hΩ : conformalFactor (1 / 100) rp (Real.pi / 2) ≠ 0 := by
    rw [conformalFactor_def, Real.cos_pi_div_two]
    norm_num
  have hcos : (1 / 2 : ℝ) ^ 2 * Real.cos (Real.pi / 2) ^ 2 ≤ 3 * rp ^ 2 := by
    rw [Real.cos_pi_div_two]
    nlinarith [hrp.1]
  refine ⟨rp, hrp, hH, ?_, ?_⟩
  · exact surfaceGravity_neg_of_accel_ge_inv (by norm_num) (by linarith [hrp.1])
      (by norm_num) (by linarith [hrp.1]) hαr.le hQpos (by norm_num) h1h hΩ hcos
  · exact hawkingTemp_neg_of_accel_ge_inv (by norm_num) (by linarith [hrp.1])
      (by norm_num) (by linarith [hrp.1]) hαr.le hQpos (by norm_num) h1h hΩ hcos

private lemma hawkingTemp_equatorial_eq {M a q α ε rp : ℝ} (hrp : rp ≠ 0) :
    hawkingTemp M a q α ε rp (Real.pi / 2) =
      1 / (4 * Real.pi * (1 + deformFn M a ε rp (Real.pi / 2)) * rp ^ 2) *
        (2 * (rp - M) - 3 * a ^ 2 * ε * M ^ 3 / rp ^ 4 -
          2 * α ^ 2 * rp * (2 * rp ^ 2 - 3 * M * rp + a ^ 2 + q ^ 2)) := by
  rw [hawkingTemp_eq, conformalFactor_def, rhoSq_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
  field_simp [Real.pi_pos.ne', hrp]
  ring

/-- On the equatorial plane `θ = π / 2`, the Hawking temperature remains strictly positive for
sufficiently small acceleration `α` whenever the `α = 0` radial-deformation numerator is
strictly positive. -/
theorem hawkingTemp_pos_of_small_accel {M a q α ε rp : ℝ}
    (hM : 0 ≤ M) (hrp : 0 < rp)
    (h1h : 0 < 1 + deformFn M a ε rp (Real.pi / 2))
    (hα : α ^ 2 * (2 * rp * (2 * rp ^ 2 + a ^ 2 + q ^ 2)) <
      2 * (rp - M) - 3 * a ^ 2 * ε * M ^ 3 / rp ^ 4) :
    0 < hawkingTemp M a q α ε rp (Real.pi / 2) := by
  rw [hawkingTemp_equatorial_eq hrp.ne']
  have hpre : 0 < 1 / (4 * Real.pi * (1 + deformFn M a ε rp (Real.pi / 2)) * rp ^ 2) :=
    div_pos one_pos
      (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) h1h) (sq_pos_of_ne_zero hrp.ne'))
  have hle : 2 * α ^ 2 * rp * (2 * rp ^ 2 - 3 * M * rp + a ^ 2 + q ^ 2) ≤
      α ^ 2 * (2 * rp * (2 * rp ^ 2 + a ^ 2 + q ^ 2)) := by
    have hdiff : α ^ 2 * (2 * rp * (2 * rp ^ 2 + a ^ 2 + q ^ 2)) -
        2 * α ^ 2 * rp * (2 * rp ^ 2 - 3 * M * rp + a ^ 2 + q ^ 2) =
        6 * α ^ 2 * M * rp ^ 2 := by ring
    have hnonneg : 0 ≤ 6 * α ^ 2 * M * rp ^ 2 := by positivity
    linarith
  exact mul_pos hpre (by linarith)

/-- Concrete small-acceleration non-vacuity witness at `M = 30, a = 1 / 2, α = 1 / 100, ε = 1 / 2,
θ = π / 2` (for any `q² ≤ 1 / 4`, covering both `q = 1 / 2` and `q = 0`): an equatorial horizon
root exists in `(59, 60)` with strictly positive Hawking temperature. -/
theorem exists_horizon_hawkingTemp_pos_table2 {q : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    ∃ rp ∈ Set.Ioo (59 : ℝ) 60,
      horizonFn 30 (1 / 2) q (1 / 100) (1 / 2) rp (Real.pi / 2) = 0 ∧
      0 < hawkingTemp 30 (1 / 2) q (1 / 100) (1 / 2) rp (Real.pi / 2) := by
  have hlo : horizonFn 30 (1 / 2) q (1 / 100) (1 / 2) 59 (Real.pi / 2) < 0 := by
    rw [horizonFn_equatorial_eq (by norm_num)]
    nlinarith [sq_nonneg q]
  have hhi : 0 < horizonFn 30 (1 / 2) q (1 / 100) (1 / 2) 60 (Real.pi / 2) := by
    rw [horizonFn_equatorial_eq (by norm_num)]
    nlinarith [sq_nonneg q]
  rcases exists_horizon_Ioo_of_neg_pos (by norm_num) (by norm_num) hlo hhi with ⟨rp, hrp, hH⟩
  have hrp_pos : 0 < rp := by linarith [hrp.1]
  have h1h : 0 < 1 + deformFn 30 (1 / 2) (1 / 2) rp (Real.pi / 2) := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    have hh : 0 ≤ (1 / 2 : ℝ) * 30 ^ 3 * rp / (rp ^ 2 + (1 / 2) ^ 2 * 0 ^ 2) ^ 2 := by positivity
    linarith
  have hdef_ub : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 30 ^ 3 / rp ^ 4 < 1 := by
    have hrp4 : (59 : ℝ) ^ 4 ≤ rp ^ 4 := pow_le_pow_left₀ (by norm_num) hrp.1.le 4
    have hdiv : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 30 ^ 3 / rp ^ 4 ≤
        3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 30 ^ 3 / 59 ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrp4
    linarith
  refine ⟨rp, hrp, hH, ?_⟩
  rw [hawkingTemp_equatorial_eq hrp_pos.ne']
  have hpre :
      0 < 1 / (4 * Real.pi * (1 + deformFn 30 (1 / 2) (1 / 2) rp (Real.pi / 2)) * rp ^ 2) :=
    div_pos one_pos
      (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) h1h) (sq_pos_of_ne_zero hrp_pos.ne'))
  have h1 : 57 < 2 * (rp - 30) - 3 * (1 / 2) ^ 2 * (1 / 2) * 30 ^ 3 / rp ^ 4 := by
    linarith [hrp.1, hdef_ub]
  have hpoly : 2 * rp ^ 2 - 3 * 30 * rp + (1 / 2 : ℝ) ^ 2 + q ^ 2 ≤ 1891 := by
    nlinarith only [hrp.1, hrp.2, hq]
  have hprod : 2 * rp * (2 * rp ^ 2 - 3 * 30 * rp + (1 / 2 : ℝ) ^ 2 + q ^ 2) ≤ 2 * 60 * 1891 := by
    nlinarith only [hrp.1, hrp.2, hpoly]
  exact mul_pos hpre (by nlinarith only [h1, hprod])

/-- On the equatorial plane `θ = π / 2`, whenever `0 < r_+`, `0 < 1 + h`, and
`0 < 2 r_+² - 3 M r_+ + a² + q²`, the Hawking temperature strictly decreases as `α²` increases. -/
theorem hawkingTemp_equatorial_strictAnti_accel {M a q α₁ α₂ ε rp : ℝ}
    (hrp : 0 < rp) (h1h : 0 < 1 + deformFn M a ε rp (Real.pi / 2))
    (hpoly : 0 < 2 * rp ^ 2 - 3 * M * rp + a ^ 2 + q ^ 2) (hα : α₁ ^ 2 < α₂ ^ 2) :
    hawkingTemp M a q α₂ ε rp (Real.pi / 2) < hawkingTemp M a q α₁ ε rp (Real.pi / 2) := by
  rw [hawkingTemp_equatorial_eq hrp.ne', hawkingTemp_equatorial_eq hrp.ne']
  have hpre : 0 < 1 / (4 * Real.pi * (1 + deformFn M a ε rp (Real.pi / 2)) * rp ^ 2) :=
    div_pos one_pos
      (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) h1h) (sq_pos_of_ne_zero hrp.ne'))
  have hdiff : 2 * α₁ ^ 2 * rp * (2 * rp ^ 2 - 3 * M * rp + a ^ 2 + q ^ 2) <
      2 * α₂ ^ 2 * rp * (2 * rp ^ 2 - 3 * M * rp + a ^ 2 + q ^ 2) := by
    have hcoeff : 0 < 2 * rp * (2 * rp ^ 2 - 3 * M * rp + a ^ 2 + q ^ 2) :=
      mul_pos (mul_pos two_pos hrp) hpoly
    calc 2 * α₁ ^ 2 * rp * (2 * rp ^ 2 - 3 * M * rp + a ^ 2 + q ^ 2)
        = α₁ ^ 2 * (2 * rp * (2 * rp ^ 2 - 3 * M * rp + a ^ 2 + q ^ 2)) := by ring
      _ < α₂ ^ 2 * (2 * rp * (2 * rp ^ 2 - 3 * M * rp + a ^ 2 + q ^ 2)) :=
          mul_lt_mul_of_pos_right hα hcoeff
      _ = 2 * α₂ ^ 2 * rp * (2 * rp ^ 2 - 3 * M * rp + a ^ 2 + q ^ 2) := by ring
  exact mul_lt_mul_of_pos_left (by linarith only [hdiff]) hpre

/-- Table 2 acceleration comparison (`M = 30, a = 1 / 2, ε = 1 / 2, q = 0, θ = π / 2`): on actual
equatorial horizon roots in `(599 / 10, 60)`, nonzero acceleration (`α = 1 / 100`) yields a
strictly smaller Hawking temperature than the non-accelerating black hole (`α = 0`). -/
theorem exists_horizon_table2_temp_lt_nonAcc :
    ∃ r_acc ∈ Set.Ioo (599 / 10 : ℝ) 60, ∃ r_nonAcc ∈ Set.Ioo (599 / 10 : ℝ) 60,
      horizonFn 30 (1 / 2) 0 (1 / 100) (1 / 2) r_acc (Real.pi / 2) = 0 ∧
      horizonFn 30 (1 / 2) 0 0 (1 / 2) r_nonAcc (Real.pi / 2) = 0 ∧
      hawkingTemp 30 (1 / 2) 0 (1 / 100) (1 / 2) r_acc (Real.pi / 2) <
        hawkingTemp 30 (1 / 2) 0 0 (1 / 2) r_nonAcc (Real.pi / 2) := by
  have hlo_acc : horizonFn 30 (1 / 2) 0 (1 / 100) (1 / 2) (599 / 10) (Real.pi / 2) < 0 := by
    rw [horizonFn_equatorial_eq (by norm_num)]; norm_num
  have hhi_acc : 0 < horizonFn 30 (1 / 2) 0 (1 / 100) (1 / 2) 60 (Real.pi / 2) := by
    rw [horizonFn_equatorial_eq (by norm_num)]; norm_num
  have hlo_non : horizonFn 30 (1 / 2) 0 0 (1 / 2) (599 / 10) (Real.pi / 2) < 0 := by
    rw [horizonFn_equatorial_eq (by norm_num)]; norm_num
  have hhi_non : 0 < horizonFn 30 (1 / 2) 0 0 (1 / 2) 60 (Real.pi / 2) := by
    rw [horizonFn_equatorial_eq (by norm_num)]; norm_num
  rcases exists_horizon_Ioo_of_neg_pos (by norm_num) (by norm_num) hlo_acc hhi_acc with
    ⟨r_acc, hr_acc, hH_acc⟩
  rcases exists_horizon_Ioo_of_neg_pos (by norm_num) (by norm_num) hlo_non hhi_non with
    ⟨r_nonAcc, hr_non, hH_non⟩
  have hr_acc_pos : 0 < r_acc := by linarith only [hr_acc.1]
  have hr_non_pos : 0 < r_nonAcc := by linarith only [hr_non.1]
  have hdef_acc : deformFn 30 (1 / 2) (1 / 2) r_acc (Real.pi / 2) =
      (1 / 2 : ℝ) * 30 ^ 3 / r_acc ^ 3 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    field_simp [hr_acc_pos.ne']
    ring
  have h1h_acc : 1 ≤ 1 + deformFn 30 (1 / 2) (1 / 2) r_acc (Real.pi / 2) := by
    rw [hdef_acc]
    have : (0 : ℝ) ≤ (1 / 2) * 30 ^ 3 / r_acc ^ 3 := by positivity
    linarith only [this]
  have hden_acc : (599 / 10 : ℝ) ^ 2 ≤
      (1 + deformFn 30 (1 / 2) (1 / 2) r_acc (Real.pi / 2)) * r_acc ^ 2 := by
    have hr2 : (599 / 10 : ℝ) ^ 2 ≤ r_acc ^ 2 := pow_le_pow_left₀ (by norm_num) hr_acc.1.le 2
    nlinarith only [hr2, h1h_acc]
  have hpoly_acc : (599 / 10 : ℝ) * (2 * (599 / 10) - 90) ≤
      2 * r_acc ^ 2 - 3 * 30 * r_acc + (1 / 2 : ℝ) ^ 2 + 0 ^ 2 := by
    nlinarith only [hr_acc.1]
  have hnum_acc :
      2 * (r_acc - 30) - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 30 ^ 3 / r_acc ^ 4 -
        2 * (1 / 100 : ℝ) ^ 2 * r_acc *
          (2 * r_acc ^ 2 - 3 * 30 * r_acc + (1 / 2 : ℝ) ^ 2 + 0 ^ 2) < 40 := by
    have hq_nonneg : (0 : ℝ) ≤ 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 30 ^ 3 / r_acc ^ 4 := by
      positivity
    nlinarith only [hr_acc.1, hr_acc.2, hpoly_acc, hq_nonneg]
  have hT_acc_ub :
      hawkingTemp 30 (1 / 2) 0 (1 / 100) (1 / 2) r_acc (Real.pi / 2) <
        40 / (4 * Real.pi * (599 / 10) ^ 2) := by
    rw [hawkingTemp_equatorial_eq hr_acc_pos.ne']
    have hpre_acc :
        0 < 1 / (4 * Real.pi * (1 + deformFn 30 (1 / 2) (1 / 2) r_acc (Real.pi / 2)) *
          r_acc ^ 2) :=
      div_pos one_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith))
        (sq_pos_of_ne_zero hr_acc_pos.ne'))
    have hpre_le :
        1 / (4 * Real.pi * (1 + deformFn 30 (1 / 2) (1 / 2) r_acc (Real.pi / 2)) *
            r_acc ^ 2) * 40 ≤ 40 / (4 * Real.pi * (599 / 10) ^ 2) := by
      rw [one_div_mul_eq_div]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      calc 4 * Real.pi * (599 / 10) ^ 2
          ≤ 4 * Real.pi * ((1 + deformFn 30 (1 / 2) (1 / 2) r_acc (Real.pi / 2)) * r_acc ^ 2) :=
            mul_le_mul_of_nonneg_left hden_acc (by positivity)
        _ = 4 * Real.pi * (1 + deformFn 30 (1 / 2) (1 / 2) r_acc (Real.pi / 2)) * r_acc ^ 2 := by
            ring
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hnum_acc hpre_acc) hpre_le
  have hdef_non : deformFn 30 (1 / 2) (1 / 2) r_nonAcc (Real.pi / 2) =
      (1 / 2 : ℝ) * 30 ^ 3 / r_nonAcc ^ 3 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    field_simp [hr_non_pos.ne']
    ring
  have h1h_non_pos : 0 < 1 + deformFn 30 (1 / 2) (1 / 2) r_nonAcc (Real.pi / 2) := by
    rw [hdef_non]; positivity
  have h1h_non_ub : 1 + deformFn 30 (1 / 2) (1 / 2) r_nonAcc (Real.pi / 2) ≤ 11 / 10 := by
    rw [hdef_non]
    have hr3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 599 / 10) hr_non.1.le 3
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ (1 / 2) * 30 ^ 3)
      (by norm_num) hr3
    linarith only [hdiv]
  have hden_non :
      (1 + deformFn 30 (1 / 2) (1 / 2) r_nonAcc (Real.pi / 2)) * r_nonAcc ^ 2 ≤
        (11 / 10 : ℝ) * 60 ^ 2 := by
    have hr2 : r_nonAcc ^ 2 ≤ (60 : ℝ) ^ 2 := pow_le_pow_left₀ hr_non_pos.le hr_non.2.le 2
    exact mul_le_mul h1h_non_ub hr2 (sq_nonneg _) (by positivity)
  have hdef4_non : 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 30 ^ 3 / r_nonAcc ^ 4 ≤ 1 := by
    have hr4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 599 / 10) hr_non.1.le 4
    have hdiv := div_le_div_of_nonneg_left
      (by norm_num : (0 : ℝ) ≤ 3 * (1 / 2) ^ 2 * (1 / 2) * 30 ^ 3) (by norm_num) hr4
    linarith only [hdiv]
  have hnum_non :
      58 < 2 * (r_nonAcc - 30) - 3 * (1 / 2 : ℝ) ^ 2 * (1 / 2) * 30 ^ 3 / r_nonAcc ^ 4 -
        2 * (0 : ℝ) ^ 2 * r_nonAcc *
          (2 * r_nonAcc ^ 2 - 3 * 30 * r_nonAcc + (1 / 2 : ℝ) ^ 2 + 0 ^ 2) := by
    linarith only [hr_non.1, hdef4_non]
  have hT_non_lb :
      58 / (4 * Real.pi * ((11 / 10 : ℝ) * 60 ^ 2)) <
        hawkingTemp 30 (1 / 2) 0 0 (1 / 2) r_nonAcc (Real.pi / 2) := by
    rw [hawkingTemp_equatorial_eq hr_non_pos.ne']
    have hpre_non :
        0 < 1 / (4 * Real.pi * (1 + deformFn 30 (1 / 2) (1 / 2) r_nonAcc (Real.pi / 2)) *
          r_nonAcc ^ 2) :=
      div_pos one_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) h1h_non_pos)
        (sq_pos_of_ne_zero hr_non_pos.ne'))
    have hpre_ge :
        58 / (4 * Real.pi * ((11 / 10 : ℝ) * 60 ^ 2)) ≤
          1 / (4 * Real.pi * (1 + deformFn 30 (1 / 2) (1 / 2) r_nonAcc (Real.pi / 2)) *
            r_nonAcc ^ 2) * 58 := by
      rw [one_div_mul_eq_div]
      have hden_pos :
          0 < 4 * Real.pi * (1 + deformFn 30 (1 / 2) (1 / 2) r_nonAcc (Real.pi / 2)) *
            r_nonAcc ^ 2 :=
        mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) h1h_non_pos)
          (sq_pos_of_ne_zero hr_non_pos.ne')
      refine div_le_div_of_nonneg_left (by norm_num) hden_pos ?_
      calc 4 * Real.pi * (1 + deformFn 30 (1 / 2) (1 / 2) r_nonAcc (Real.pi / 2)) * r_nonAcc ^ 2
          = 4 * Real.pi * ((1 + deformFn 30 (1 / 2) (1 / 2) r_nonAcc (Real.pi / 2)) *
              r_nonAcc ^ 2) := by ring
        _ ≤ 4 * Real.pi * ((11 / 10 : ℝ) * 60 ^ 2) :=
            mul_le_mul_of_nonneg_left hden_non (by positivity)
    exact lt_of_le_of_lt hpre_ge (mul_lt_mul_of_pos_left hnum_non hpre_non)
  have hgap : 40 / (4 * Real.pi * (599 / 10) ^ 2) <
      58 / (4 * Real.pi * ((11 / 10 : ℝ) * 60 ^ 2)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hcoeff : (40 : ℝ) * (4 * ((11 / 10 : ℝ) * 60 ^ 2)) < 58 * (4 * (599 / 10) ^ 2) := by
      norm_num
    nlinarith only [hcoeff, Real.pi_pos]
  exact ⟨r_acc, hr_acc, r_nonAcc, hr_non, hH_acc, hH_non, hT_acc_ub.trans (hgap.trans hT_non_lb)⟩

/-! ### 5. Entropy Monotonicity (Second Law) and Charge Decreases Entropy -/

/-- Simplified Bekenstein--Hawking entropy on any equatorial horizon `horizonFn = 0`. -/
theorem bhEntropy_on_equatorial_horizon {M a q α ε rp : ℝ}
    (hH : horizonFn M a q α ε rp (Real.pi / 2) = 0) :
    bhEntropy M a q α ε rp (Real.pi / 2) =
      Real.pi * ((rp ^ 2 + a ^ 2) ^ 2 +
          a ^ 4 * deformFn M a ε rp (Real.pi / 2) * (1 + deformFn M a ε rp (Real.pi / 2))) /
        ((rp ^ 2 + a ^ 2 * (1 + deformFn M a ε rp (Real.pi / 2))) *
          (1 + deformFn M a ε rp (Real.pi / 2))) := by
  have hQ : radialMetricPoly M a q α rp = -(a ^ 2 * deformFn M a ε rp (Real.pi / 2)) := by
    rw [horizonFn_def, Real.sin_pi_div_two] at hH
    linarith
  have hP : polarMetricPoly M a q α (Real.pi / 2) = 1 := by
    rw [polarMetricPoly_def, Real.cos_pi_div_two]
    ring
  rw [bhEntropy_eq, hP, hQ, Real.sin_pi_div_two]
  ring_nf

/-- For the Kerr--Newman / Kerr limit (`α = 0, ε = 0`) at any angle `θ`, the horizon entropy
reduces to `π (r_+² + a²)` whenever `r_+² + a² ≠ 0`. -/
theorem bhEntropy_deform_zero_accel_zero_on_horizon {M a q rp θ : ℝ}
    (hH : horizonFn M a q 0 0 rp θ = 0) (hra : rp ^ 2 + a ^ 2 ≠ 0) :
    bhEntropy M a q 0 0 rp θ = Real.pi * (rp ^ 2 + a ^ 2) := by
  have hQ : radialMetricPoly M a q 0 rp = 0 := by simpa using hH
  rw [bhEntropy_eq, polarMetricPoly_accel_zero, deformFn_zero, hQ]
  field_simp [hra]
  ring

/-- On the equatorial plane `θ = π / 2` with vanishing deformation (`ε = 0`) and arbitrary
acceleration `α`, the horizon entropy reduces to `π (r_+² + a²)`. -/
theorem bhEntropy_deform_zero_equatorial_on_horizon {M a q α rp : ℝ}
    (hH : horizonFn M a q α 0 rp (Real.pi / 2) = 0) (hra : rp ^ 2 + a ^ 2 ≠ 0) :
    bhEntropy M a q α 0 rp (Real.pi / 2) = Real.pi * (rp ^ 2 + a ^ 2) := by
  have hQ : radialMetricPoly M a q α rp = 0 := by simpa using hH
  have hP : polarMetricPoly M a q α (Real.pi / 2) = 1 := by
    rw [polarMetricPoly_def, Real.cos_pi_div_two]
    ring
  rw [bhEntropy_eq, hP, hQ, deformFn_zero]
  field_simp [hra]
  ring

/-- Second Law for the Kerr--Newman outer horizon (`ε = 0, α = 0`): entropy strictly increases
with mass `M`. -/
theorem bhEntropy_kerrNewman_strictMono_mass {M₁ M₂ a q θ : ℝ}
    (hM₁ : 0 < M₁) (hMlt : M₁ < M₂) (hdisc : a ^ 2 + q ^ 2 ≤ M₁ ^ 2) :
    bhEntropy M₁ a q 0 0 (M₁ + Real.sqrt (M₁ ^ 2 - a ^ 2 - q ^ 2)) θ <
      bhEntropy M₂ a q 0 0 (M₂ + Real.sqrt (M₂ ^ 2 - a ^ 2 - q ^ 2)) θ := by
  have hdisc₂ : a ^ 2 + q ^ 2 ≤ M₂ ^ 2 := by nlinarith
  set r₁ := M₁ + Real.sqrt (M₁ ^ 2 - a ^ 2 - q ^ 2)
  set r₂ := M₂ + Real.sqrt (M₂ ^ 2 - a ^ 2 - q ^ 2)
  have hr₁_pos : 0 < r₁ := by
    have : 0 ≤ Real.sqrt (M₁ ^ 2 - a ^ 2 - q ^ 2) := Real.sqrt_nonneg _
    linarith
  have hsqrt : Real.sqrt (M₁ ^ 2 - a ^ 2 - q ^ 2) ≤ Real.sqrt (M₂ ^ 2 - a ^ 2 - q ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hr_lt : r₁ < r₂ := by linarith
  rw [bhEntropy_deform_zero_accel_zero_on_horizon
      (horizonFn_deform_zero_outer_root M₁ a q 0 θ hdisc) (by positivity),
    bhEntropy_deform_zero_accel_zero_on_horizon
      (horizonFn_deform_zero_outer_root M₂ a q 0 θ hdisc₂) (by nlinarith [hr₁_pos, hr_lt])]
  exact mul_lt_mul_of_pos_left (by nlinarith) Real.pi_pos

/-- Charge decreases entropy for the Kerr--Newman outer horizon (`ε = 0, α = 0`): entropy
strictly decreases as `|q|` increases. -/
theorem bhEntropy_kerrNewman_strictAnti_charge {M a q₁ q₂ θ : ℝ}
    (hM : 0 < M) (hq : |q₁| < |q₂|) (hdisc : a ^ 2 + q₂ ^ 2 ≤ M ^ 2) :
    bhEntropy M a q₂ 0 0 (M + Real.sqrt (M ^ 2 - a ^ 2 - q₂ ^ 2)) θ <
      bhEntropy M a q₁ 0 0 (M + Real.sqrt (M ^ 2 - a ^ 2 - q₁ ^ 2)) θ := by
  have hq2 : q₁ ^ 2 < q₂ ^ 2 := sq_lt_sq.mpr hq
  have hdisc₁ : a ^ 2 + q₁ ^ 2 ≤ M ^ 2 := by linarith
  set r₁ := M + Real.sqrt (M ^ 2 - a ^ 2 - q₁ ^ 2)
  set r₂ := M + Real.sqrt (M ^ 2 - a ^ 2 - q₂ ^ 2)
  have hr₂_pos : 0 < r₂ := by
    have : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2 - q₂ ^ 2) := Real.sqrt_nonneg _
    linarith
  have hsqrt : Real.sqrt (M ^ 2 - a ^ 2 - q₂ ^ 2) < Real.sqrt (M ^ 2 - a ^ 2 - q₁ ^ 2) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hr_lt : r₂ < r₁ := by linarith
  rw [bhEntropy_deform_zero_accel_zero_on_horizon
      (horizonFn_deform_zero_outer_root M a q₂ 0 θ hdisc) (by positivity),
    bhEntropy_deform_zero_accel_zero_on_horizon
      (horizonFn_deform_zero_outer_root M a q₁ 0 θ hdisc₁) (by nlinarith [hr₂_pos, hr_lt])]
  exact mul_lt_mul_of_pos_left (by nlinarith) Real.pi_pos

private def eqEntropyRatio (a r h : ℝ) : ℝ :=
  ((r ^ 2 + a ^ 2) ^ 2 + a ^ 4 * h * (1 + h)) / ((r ^ 2 + a ^ 2 * (1 + h)) * (1 + h))

private lemma eqEntropyRatio_lt_of_r_lt {a r₁ r₂ h : ℝ}
    (hr₁ : 0 < r₁) (hlt : r₁ < r₂) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    eqEntropyRatio a r₁ h < eqEntropyRatio a r₂ h := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hlt
  have h1 : 0 < 1 + h := by linarith
  have hd₁ : 0 < (r₁ ^ 2 + a ^ 2 * (1 + h)) * (1 + h) :=
    mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr₁.ne')
      (mul_nonneg (sq_nonneg a) h1.le)) h1
  have hd₂ : 0 < (r₂ ^ 2 + a ^ 2 * (1 + h)) * (1 + h) :=
    mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr₂.ne')
      (mul_nonneg (sq_nonneg a) h1.le)) h1
  rw [eqEntropyRatio, eqEntropyRatio, div_lt_div_iff₀ hd₁ hd₂]
  have hdiff : ((r₂ ^ 2 + a ^ 2) ^ 2 + a ^ 4 * h * (1 + h)) *
        ((r₁ ^ 2 + a ^ 2 * (1 + h)) * (1 + h)) -
      ((r₁ ^ 2 + a ^ 2) ^ 2 + a ^ 4 * h * (1 + h)) *
        ((r₂ ^ 2 + a ^ 2 * (1 + h)) * (1 + h)) =
      (r₂ - r₁) * (r₁ + r₂) * (1 + h) *
        (r₁ ^ 2 * r₂ ^ 2 + a ^ 2 * (1 + h) * (r₁ ^ 2 + r₂ ^ 2) +
          a ^ 4 * (1 + h * (1 - h))) := by ring
  have hpos1 : 0 < (r₂ - r₁) * (r₁ + r₂) * (1 + h) :=
    mul_pos (mul_pos (sub_pos.mpr hlt) (add_pos hr₁ hr₂)) h1
  have hpos2 : 0 < r₁ ^ 2 * r₂ ^ 2 + a ^ 2 * (1 + h) * (r₁ ^ 2 + r₂ ^ 2) +
      a ^ 4 * (1 + h * (1 - h)) := by
    have hrr : 0 < r₁ ^ 2 * r₂ ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hr₁.ne') (sq_pos_of_ne_zero hr₂.ne')
    have ha1 : 0 ≤ a ^ 2 * (1 + h) * (r₁ ^ 2 + r₂ ^ 2) := by positivity
    have hhh : 0 ≤ h * (1 - h) := mul_nonneg hh0 (sub_nonneg.mpr hh1)
    have ha4_nonneg : 0 ≤ a ^ 4 := by positivity
    have ha4 : 0 ≤ a ^ 4 * (1 + h * (1 - h)) := mul_nonneg ha4_nonneg (by linarith)
    linarith
  linarith [mul_pos hpos1 hpos2]

private lemma eqEntropyRatio_le_of_h_le {a r h₁ h₂ : ℝ}
    (hr : 0 < r) (hh₂ : 0 ≤ h₂) (hle : h₂ ≤ h₁) (hh₁ : h₁ ≤ 1) :
    eqEntropyRatio a r h₁ ≤ eqEntropyRatio a r h₂ := by
  have h1a : 0 < 1 + h₁ := by linarith
  have h1b : 0 < 1 + h₂ := by linarith
  have hd₁ : 0 < (r ^ 2 + a ^ 2 * (1 + h₁)) * (1 + h₁) :=
    mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr.ne')
      (mul_nonneg (sq_nonneg a) h1a.le)) h1a
  have hd₂ : 0 < (r ^ 2 + a ^ 2 * (1 + h₂)) * (1 + h₂) :=
    mul_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr.ne')
      (mul_nonneg (sq_nonneg a) h1b.le)) h1b
  rw [eqEntropyRatio, eqEntropyRatio, div_le_div_iff₀ hd₁ hd₂]
  have hdiff : ((r ^ 2 + a ^ 2) ^ 2 + a ^ 4 * h₂ * (1 + h₂)) *
        ((r ^ 2 + a ^ 2 * (1 + h₁)) * (1 + h₁)) -
      ((r ^ 2 + a ^ 2) ^ 2 + a ^ 4 * h₁ * (1 + h₁)) *
        ((r ^ 2 + a ^ 2 * (1 + h₂)) * (1 + h₂)) =
      (r ^ 2 + a ^ 2) * (h₁ - h₂) *
        (r ^ 4 + 3 * a ^ 2 * r ^ 2 + a ^ 2 * (h₁ + h₂) * r ^ 2 + a ^ 4 * (1 - h₁ * h₂)) := by
    ring
  have hh_prod : h₁ * h₂ ≤ 1 := by nlinarith
  have hnonneg : 0 ≤ (r ^ 2 + a ^ 2) * (h₁ - h₂) *
      (r ^ 4 + 3 * a ^ 2 * r ^ 2 + a ^ 2 * (h₁ + h₂) * r ^ 2 + a ^ 4 * (1 - h₁ * h₂)) := by
    have hA : 0 ≤ r ^ 2 + a ^ 2 := by positivity
    have hB : 0 ≤ h₁ - h₂ := sub_nonneg.mpr hle
    have hC : 0 ≤ r ^ 4 + 3 * a ^ 2 * r ^ 2 + a ^ 2 * (h₁ + h₂) * r ^ 2 +
        a ^ 4 * (1 - h₁ * h₂) := by
      have ha4_nonneg : 0 ≤ a ^ 4 := by positivity
      have ha4 : 0 ≤ a ^ 4 * (1 - h₁ * h₂) := mul_nonneg ha4_nonneg (sub_nonneg.mpr hh_prod)
      have hh_sum : 0 ≤ h₁ + h₂ := by linarith
      have ha2 : 0 ≤ a ^ 2 * (h₁ + h₂) * r ^ 2 := by positivity
      have hr4 : 0 ≤ r ^ 4 + 3 * a ^ 2 * r ^ 2 := by positivity
      linarith
    exact mul_nonneg (mul_nonneg hA hB) hC
  linarith

private lemma bhEntropy_on_eq_horizon_eqRatio {M a q α ε rp : ℝ}
    (hH : horizonFn M a q α ε rp (Real.pi / 2) = 0) :
    bhEntropy M a q α ε rp (Real.pi / 2) =
      Real.pi * eqEntropyRatio a rp (deformFn M a ε rp (Real.pi / 2)) := by
  rw [bhEntropy_on_equatorial_horizon hH, eqEntropyRatio, mul_div_assoc]

/-- For fixed mass `M`, spin `a`, and deformation `ε ≥ 0`, equatorial horizon entropy strictly
increases with horizon radius `r_+` whenever `ε M³ ≤ r₁³`. -/
theorem bhEntropy_equatorial_lt_of_horizon_lt {M a q₁ q₂ α₁ α₂ ε r₁ r₂ : ℝ}
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hr₁ : 0 < r₁) (hlt : r₁ < r₂)
    (hh_bound : ε * M ^ 3 ≤ r₁ ^ 3)
    (hH₁ : horizonFn M a q₁ α₁ ε r₁ (Real.pi / 2) = 0)
    (hH₂ : horizonFn M a q₂ α₂ ε r₂ (Real.pi / 2) = 0) :
    bhEntropy M a q₁ α₁ ε r₁ (Real.pi / 2) < bhEntropy M a q₂ α₂ ε r₂ (Real.pi / 2) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hlt
  have hdef₁ : deformFn M a ε r₁ (Real.pi / 2) = ε * M ^ 3 / r₁ ^ 3 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    field_simp [hr₁.ne']
    ring
  have hdef₂ : deformFn M a ε r₂ (Real.pi / 2) = ε * M ^ 3 / r₂ ^ 3 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    field_simp [hr₂.ne']
    ring
  have hh₂_nonneg : 0 ≤ deformFn M a ε r₂ (Real.pi / 2) := by
    rw [hdef₂]
    positivity
  have hh₁_le_one : deformFn M a ε r₁ (Real.pi / 2) ≤ 1 := by
    rw [hdef₁]
    exact (div_le_one (pow_pos hr₁ 3)).mpr hh_bound
  have hh₂_le_hh₁ : deformFn M a ε r₂ (Real.pi / 2) ≤ deformFn M a ε r₁ (Real.pi / 2) := by
    rw [hdef₁, hdef₂]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hr₁ 3)
      (pow_le_pow_left₀ hr₁.le hlt.le 3)
  rw [bhEntropy_on_eq_horizon_eqRatio hH₁, bhEntropy_on_eq_horizon_eqRatio hH₂]
  have hstep1 := eqEntropyRatio_le_of_h_le (a := a) hr₁ hh₂_nonneg hh₂_le_hh₁ hh₁_le_one
  have hstep2 := eqEntropyRatio_lt_of_r_lt (a := a) hr₁ hlt hh₂_nonneg (hh₂_le_hh₁.trans hh₁_le_one)
  exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hstep1 hstep2) Real.pi_pos

/-- Second Law for the deformed non-accelerating uncharged black hole (`α = 0, q = 0`, nonzero
deformation `0 ≤ ε ≤ 1`): along the physical equatorial horizon band `r_+ ∈ [(3/2) M, 2 M]`,
both the horizon radius and the Bekenstein--Hawking entropy strictly increase with mass `M`. -/
theorem bhEntropy_nonAcc_strictMono_mass {M₁ M₂ a ε r₁ r₂ : ℝ}
    (hM₁ : 0 < M₁) (hMlt : M₁ < M₂) (ha : a ^ 2 ≤ M₁ ^ 2 / 4)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hr₁ : r₁ ∈ Set.Icc ((3 / 2) * M₁) (2 * M₁))
    (hH₁ : horizonFn M₁ a 0 0 ε r₁ (Real.pi / 2) = 0)
    (hr₂ : r₂ ∈ Set.Icc ((3 / 2) * M₂) (2 * M₂))
    (hH₂ : horizonFn M₂ a 0 0 ε r₂ (Real.pi / 2) = 0) :
    r₁ < r₂ ∧
      bhEntropy M₁ a 0 0 ε r₁ (Real.pi / 2) < bhEntropy M₂ a 0 0 ε r₂ (Real.pi / 2) := by
  have hM₂ : 0 < M₂ := lt_trans hM₁ hMlt
  have hr₁_pos : 0 < r₁ := by linarith [hr₁.1]
  have hr₂_pos : 0 < r₂ := by linarith [hr₂.1]
  have hdef₁ : deformFn M₁ a ε r₁ (Real.pi / 2) = ε * M₁ ^ 3 / r₁ ^ 3 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    field_simp [hr₁_pos.ne']
    ring
  have hdef₂ : deformFn M₂ a ε r₂ (Real.pi / 2) = ε * M₂ ^ 3 / r₂ ^ 3 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    field_simp [hr₂_pos.ne']
    ring
  by_cases ha0 : a = 0
  · subst ha0
    have hH₁' : r₁ ^ 2 - 2 * M₁ * r₁ = 0 := by
      have := hH₁
      rw [horizonFn_equatorial_eq hr₁_pos.ne'] at this
      ring_nf at this; linarith
    have hH₂' : r₂ ^ 2 - 2 * M₂ * r₂ = 0 := by
      have := hH₂
      rw [horizonFn_equatorial_eq hr₂_pos.ne'] at this
      ring_nf at this; linarith
    have hr₁_eq : r₁ = 2 * M₁ := by nlinarith
    have hr₂_eq : r₂ = 2 * M₂ := by nlinarith
    have hr_lt : r₁ < r₂ := by linarith
    refine ⟨hr_lt, ?_⟩
    rw [bhEntropy_on_eq_horizon_eqRatio hH₁, bhEntropy_on_eq_horizon_eqRatio hH₂]
    have hh₁ : deformFn M₁ 0 ε r₁ (Real.pi / 2) = ε / 8 := by
      rw [hdef₁, hr₁_eq]
      field_simp [hM₁.ne']
      ring
    have hh₂ : deformFn M₂ 0 ε r₂ (Real.pi / 2) = ε / 8 := by
      rw [hdef₂, hr₂_eq]
      field_simp [hM₂.ne']
      ring
    have h18 : 0 < 1 + ε / 8 := by linarith only [hε0]
    have hR₁ : eqEntropyRatio 0 r₁ (ε / 8) = r₁ ^ 2 / (1 + ε / 8) := by
      rw [eqEntropyRatio]
      field_simp [h18.ne', hr₁_pos.ne']
      ring
    have hR₂ : eqEntropyRatio 0 r₂ (ε / 8) = r₂ ^ 2 / (1 + ε / 8) := by
      rw [eqEntropyRatio]
      field_simp [h18.ne', hr₂_pos.ne']
      ring
    rw [hh₁, hh₂, hR₁, hR₂]
    exact mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (by nlinarith only [hr₁_pos, hr_lt]) h18) Real.pi_pos
  · set u₁ := r₁ / M₁
    set u₂ := r₂ / M₂
    have hu₁_lo : (3 / 2 : ℝ) ≤ u₁ := (le_div_iff₀ hM₁).mpr hr₁.1
    have hu₁_hi : u₁ ≤ 2 := (div_le_iff₀ hM₁).mpr hr₁.2
    have hu₂_lo : (3 / 2 : ℝ) ≤ u₂ := (le_div_iff₀ hM₂).mpr hr₂.1
    have hu₂_hi : u₂ ≤ 2 := (div_le_iff₀ hM₂).mpr hr₂.2
    have hu₁_pos : 0 < u₁ := by linarith only [hu₁_lo]
    have hu₂_pos : 0 < u₂ := by linarith only [hu₂_lo]
    have hbal₁ : M₁ ^ 2 * (2 * u₁ - u₁ ^ 2) = a ^ 2 * (1 + ε / u₁ ^ 3) := by
      have := hH₁
      rw [horizonFn_equatorial_eq hr₁_pos.ne'] at this
      have hr₁u : r₁ = u₁ * M₁ := by dsimp [u₁]; field_simp [hM₁.ne']
      rw [hr₁u] at this
      have : M₁ ^ 2 * (2 * u₁ - u₁ ^ 2) - a ^ 2 * (1 + ε / u₁ ^ 3) = 0 := by
        field_simp [hM₁.ne', hu₁_pos.ne'] at this ⊢
        linarith only [this]
      linarith only [this]
    have hbal₂ : M₂ ^ 2 * (2 * u₂ - u₂ ^ 2) = a ^ 2 * (1 + ε / u₂ ^ 3) := by
      have := hH₂
      rw [horizonFn_equatorial_eq hr₂_pos.ne'] at this
      have hr₂u : r₂ = u₂ * M₂ := by dsimp [u₂]; field_simp [hM₂.ne']
      rw [hr₂u] at this
      have : M₂ ^ 2 * (2 * u₂ - u₂ ^ 2) - a ^ 2 * (1 + ε / u₂ ^ 3) = 0 := by
        field_simp [hM₂.ne', hu₂_pos.ne'] at this ⊢
        linarith only [this]
      linarith only [this]
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha0
    have h1u₁ : 0 < 1 + ε / u₁ ^ 3 := by
      have : 0 ≤ ε / u₁ ^ 3 := by positivity
      linarith only [this]
    have h1u₂ : 0 < 1 + ε / u₂ ^ 3 := by
      have : 0 ≤ ε / u₂ ^ 3 := by positivity
      linarith only [this]
    have h2u₁ : 0 < 2 * u₁ - u₁ ^ 2 :=
      (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hM₁.ne')).mp
        (hbal₁.symm ▸ mul_pos ha2 h1u₁)
    have h2u₂ : 0 < 2 * u₂ - u₂ ^ 2 :=
      (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hM₂.ne')).mp
        (hbal₂.symm ▸ mul_pos ha2 h1u₂)
    have hratio : (1 + ε / u₁ ^ 3) * (2 * u₂ - u₂ ^ 2) <
        (1 + ε / u₂ ^ 3) * (2 * u₁ - u₁ ^ 2) := by
      have hm : M₁ ^ 2 < M₂ ^ 2 := by nlinarith only [hM₁, hMlt]
      have hkey₁ : M₁ ^ 2 * (2 * u₁ - u₁ ^ 2) * (1 + ε / u₂ ^ 3) =
          a ^ 2 * (1 + ε / u₁ ^ 3) * (1 + ε / u₂ ^ 3) := by
        rw [hbal₁]
      have hkey₂ : M₂ ^ 2 * (2 * u₂ - u₂ ^ 2) * (1 + ε / u₁ ^ 3) =
          a ^ 2 * (1 + ε / u₂ ^ 3) * (1 + ε / u₁ ^ 3) := by
        rw [hbal₂]
      have hmain : M₁ ^ 2 * ((1 + ε / u₂ ^ 3) * (2 * u₁ - u₁ ^ 2)) =
          M₂ ^ 2 * ((1 + ε / u₁ ^ 3) * (2 * u₂ - u₂ ^ 2)) := by
        linear_combination hkey₁ - hkey₂
      have hlhs_pos : 0 < (1 + ε / u₁ ^ 3) * (2 * u₂ - u₂ ^ 2) := mul_pos h1u₁ h2u₂
      nlinarith only [hmain, hm, hlhs_pos]
    set K := u₁ ^ 3 * u₂ ^ 3 * (u₁ + u₂ - 2) +
      ε * ((u₁ ^ 3 + u₂ ^ 3) * (u₁ + u₂ - 2) - u₁ * u₂ * (4 - (2 - u₁) * (2 - u₂)))
    have hdiff : (1 + ε / u₂ ^ 3) * (2 * u₁ - u₁ ^ 2) - (1 + ε / u₁ ^ 3) * (2 * u₂ - u₂ ^ 2) =
        (u₂ - u₁) * K / (u₁ ^ 3 * u₂ ^ 3) := by
      dsimp [K]
      field_simp [hu₁_pos.ne', hu₂_pos.ne']
      ring
    have hK_pos : 0 < K := by
      dsimp [K]
      have hu₁₂ : 1 ≤ u₁ + u₂ - 2 := by linarith only [hu₁_lo, hu₂_lo]
      have hu12_lb : (9 / 4 : ℝ) ≤ u₁ * u₂ := by nlinarith only [hu₁_lo, hu₂_lo]
      have hpow : (81 / 16 : ℝ) ≤ u₁ ^ 2 * u₂ ^ 2 := by
        have hsq : (9 / 4 : ℝ) ^ 2 ≤ (u₁ * u₂) ^ 2 := pow_le_pow_left₀ (by norm_num) hu12_lb 2
        have hsq' : (u₁ * u₂) ^ 2 = u₁ ^ 2 * u₂ ^ 2 := by ring
        linarith only [hsq, hsq']
      have hpow3 : 4 < u₁ ^ 2 * u₂ ^ 2 * (u₁ + u₂ - 2) := by
        have hpow_nonneg : 0 ≤ u₁ ^ 2 * u₂ ^ 2 := by positivity
        have hm := mul_le_mul hpow hu₁₂ (by norm_num) hpow_nonneg
        linarith only [hm]
      have hu12_prod : 0 ≤ (2 - u₁) * (2 - u₂) :=
        mul_nonneg (by linarith only [hu₁_hi]) (by linarith only [hu₂_hi])
      have hu_prod : 0 < u₁ * u₂ := mul_pos hu₁_pos hu₂_pos
      have h1 : 4 * (u₁ * u₂) < u₁ ^ 3 * u₂ ^ 3 * (u₁ + u₂ - 2) := by
        calc 4 * (u₁ * u₂)
            < u₁ ^ 2 * u₂ ^ 2 * (u₁ + u₂ - 2) * (u₁ * u₂) :=
              mul_lt_mul_of_pos_right hpow3 hu_prod
          _ = u₁ ^ 3 * u₂ ^ 3 * (u₁ + u₂ - 2) := by ring
      have h2 : ε * (u₁ * u₂ * (4 - (2 - u₁) * (2 - u₂))) ≤ 4 * (u₁ * u₂) := by
        have h4 : u₁ * u₂ * (4 - (2 - u₁) * (2 - u₂)) ≤ 4 * (u₁ * u₂) := by
          nlinarith only [hu_prod, hu12_prod]
        calc ε * (u₁ * u₂ * (4 - (2 - u₁) * (2 - u₂)))
            ≤ ε * (4 * (u₁ * u₂)) := mul_le_mul_of_nonneg_left h4 hε0
          _ ≤ 1 * (4 * (u₁ * u₂)) := mul_le_mul_of_nonneg_right hε1 (by linarith only [hu_prod])
          _ = 4 * (u₁ * u₂) := one_mul _
      have h3 : 0 ≤ ε * ((u₁ ^ 3 + u₂ ^ 3) * (u₁ + u₂ - 2)) := by positivity
      linarith only [h1, h2, h3]
    have hu_lt : u₁ < u₂ := by
      have hsub_pos_div : 0 < (1 + ε / u₂ ^ 3) * (2 * u₁ - u₁ ^ 2) -
          (1 + ε / u₁ ^ 3) * (2 * u₂ - u₂ ^ 2) := sub_pos.mpr hratio
      have hpos_div : 0 < (u₂ - u₁) * K / (u₁ ^ 3 * u₂ ^ 3) := hdiff ▸ hsub_pos_div
      have hden : 0 < u₁ ^ 3 * u₂ ^ 3 := by positivity
      have hnum_pos : 0 < (u₂ - u₁) * K := (div_pos_iff_of_pos_right hden).mp hpos_div
      have hsub_pos : 0 < u₂ - u₁ := (mul_pos_iff_of_pos_right hK_pos).mp hnum_pos
      linarith only [hsub_pos]
    have hr_lt : r₁ < r₂ := by
      have hr₁u : r₁ = u₁ * M₁ := by dsimp [u₁]; field_simp [hM₁.ne']
      have hr₂u : r₂ = u₂ * M₂ := by dsimp [u₂]; field_simp [hM₂.ne']
      rw [hr₁u, hr₂u]
      calc u₁ * M₁ < u₂ * M₁ := mul_lt_mul_of_pos_right hu_lt hM₁
        _ < u₂ * M₂ := mul_lt_mul_of_pos_left hMlt hu₂_pos
    refine ⟨hr_lt, ?_⟩
    have hh₁_eq : deformFn M₁ a ε r₁ (Real.pi / 2) = ε / u₁ ^ 3 := by
      rw [hdef₁]
      dsimp [u₁]
      field_simp [hM₁.ne', hr₁_pos.ne']
    have hh₂_eq : deformFn M₂ a ε r₂ (Real.pi / 2) = ε / u₂ ^ 3 := by
      rw [hdef₂]
      dsimp [u₂]
      field_simp [hM₂.ne', hr₂_pos.ne']
    have hh₂_nonneg : 0 ≤ deformFn M₂ a ε r₂ (Real.pi / 2) := by
      rw [hh₂_eq]; positivity
    have hh₁_le_one : deformFn M₁ a ε r₁ (Real.pi / 2) ≤ 1 := by
      rw [hh₁_eq, div_le_one (pow_pos hu₁_pos 3)]
      have hp : (3 / 2 : ℝ) ^ 3 ≤ u₁ ^ 3 := pow_le_pow_left₀ (by norm_num) hu₁_lo 3
      linarith only [hp, hε1]
    have hh₂_le_hh₁ : deformFn M₂ a ε r₂ (Real.pi / 2) ≤
        deformFn M₁ a ε r₁ (Real.pi / 2) := by
      rw [hh₁_eq, hh₂_eq]
      exact div_le_div_of_nonneg_left hε0 (pow_pos hu₁_pos 3)
        (pow_le_pow_left₀ hu₁_pos.le hu_lt.le 3)
    rw [bhEntropy_on_eq_horizon_eqRatio hH₁, bhEntropy_on_eq_horizon_eqRatio hH₂]
    have hstep1 := eqEntropyRatio_le_of_h_le (a := a) hr₁_pos hh₂_nonneg hh₂_le_hh₁ hh₁_le_one
    have hstep2 := eqEntropyRatio_lt_of_r_lt (a := a) hr₁_pos hr_lt hh₂_nonneg
      (hh₂_le_hh₁.trans hh₁_le_one)
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hstep1 hstep2) Real.pi_pos

private lemma horizonFn_table1_strictAnti {M q : ℝ} (ε : ℝ) (hM : 55 ≤ M) (hε : 0 ≤ ε) :
    StrictAntiOn (fun r ↦ horizonFn M (1 / 2) q (1 / 100) ε r (Real.pi / 2))
      (Set.Icc (2 * M - 1) (2 * M)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hr₁_pos : 0 < r₁ := by linarith [hr₁.1]
  have hr₂_pos : 0 < r₂ := by linarith [hr₂.1]
  dsimp only
  rw [horizonFn_equatorial_eq hr₁_pos.ne', horizonFn_equatorial_eq hr₂_pos.ne']
  set c : ℝ := (1 / 2) ^ 2 + q ^ 2
  have hc_nonneg : 0 ≤ c := by positivity
  have hQdiff : (c - 2 * M * r₁ + r₁ ^ 2) * (1 - (1 / 100 : ℝ) ^ 2 * r₁ ^ 2) -
      (c - 2 * M * r₂ + r₂ ^ 2) * (1 - (1 / 100 : ℝ) ^ 2 * r₂ ^ 2) =
      (r₂ - r₁) * ((1 / 100 : ℝ) ^ 2 *
        (r₁ ^ 2 * (r₁ - 2 * M) + r₂ ^ 2 * (r₂ - 2 * M) + r₁ * r₂ * (r₁ + r₂ - 2 * M) +
          c * (r₁ + r₂)) + (2 * M - r₁ - r₂)) := by ring
  have h1 : 109 ≤ r₁ := by linarith [hr₁.1]
  have h2 : 109 ≤ r₂ := by linarith [hr₂.1]
  have hm1 : -(2 * M) ^ 2 ≤ r₁ ^ 2 * (r₁ - 2 * M) := by nlinarith [hr₁.1, hr₁.2]
  have hm2 : -(2 * M) ^ 2 ≤ r₂ ^ 2 * (r₂ - 2 * M) := by nlinarith [hr₂.1, hr₂.2]
  have hm3 : (2 * M - 1) ^ 2 * (2 * M - 2) ≤ r₁ * r₂ * (r₁ + r₂ - 2 * M) := by
    have ha : (2 * M - 1) ^ 2 ≤ r₁ * r₂ := by nlinarith [hr₁.1, hr₂.1]
    have hb : 2 * M - 2 ≤ r₁ + r₂ - 2 * M := by linarith [hr₁.1, hr₂.1]
    nlinarith
  have hc_term : 0 ≤ c * (r₁ + r₂) := by positivity
  have hM3 : 0 < (1 / 100 : ℝ) ^ 2 *
      (r₁ ^ 2 * (r₁ - 2 * M) + r₂ ^ 2 * (r₂ - 2 * M) + r₁ * r₂ * (r₁ + r₂ - 2 * M) +
        c * (r₁ + r₂)) + (2 * M - r₁ - r₂) := by
    have hpoly : 0 < (1 / 100 : ℝ) ^ 2 *
        (-4 * M ^ 2 - 4 * M ^ 2 + (2 * M - 1) ^ 2 * (2 * M - 2)) - 2 * M := by
      have hM0 : 0 ≤ M - 55 := by linarith
      nlinarith [sq_nonneg (M - 55)]
    nlinarith [hr₁.2, hr₂.2]
  have hQ_gt : (c - 2 * M * r₂ + r₂ ^ 2) * (1 - (1 / 100 : ℝ) ^ 2 * r₂ ^ 2) <
      (c - 2 * M * r₁ + r₁ ^ 2) * (1 - (1 / 100 : ℝ) ^ 2 * r₁ ^ 2) := by
    have := mul_pos (sub_pos.mpr hlt) hM3
    linarith
  have hh_ge : (1 / 2 : ℝ) ^ 2 * ε * M ^ 3 / r₂ ^ 3 ≤
      (1 / 2 : ℝ) ^ 2 * ε * M ^ 3 / r₁ ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hr₁_pos 3)
      (pow_le_pow_left₀ hr₁_pos.le hlt.le 3)
  linarith

private lemma exists_horizon_table1_Ioo {M q : ℝ} (hM : 55 ≤ M) (hq : q ^ 2 ≤ 1 / 4) :
    ∃ rp ∈ Set.Ioo (2 * M - 1) (2 * M),
      horizonFn M (1 / 2) q (1 / 100) (1 / 2) rp (Real.pi / 2) = 0 := by
  have hlo : 0 < horizonFn M (1 / 2) q (1 / 100) (1 / 2) (2 * M - 1) (Real.pi / 2) := by
    rw [horizonFn_equatorial_eq (by linarith)]
    have hfac1 : (1 / 2 : ℝ) ^ 2 + q ^ 2 - 2 * M * (2 * M - 1) + (2 * M - 1) ^ 2 ≤
        -(2 * M) + 3 / 2 := by nlinarith
    have hfac2 : 1 - (1 / 100 : ℝ) ^ 2 * (2 * M - 1) ^ 2 ≤ -1881 / 10000 := by nlinarith
    have hQ : 0 < ((1 / 2 : ℝ) ^ 2 + q ^ 2 - 2 * M * (2 * M - 1) + (2 * M - 1) ^ 2) *
        (1 - (1 / 100 : ℝ) ^ 2 * (2 * M - 1) ^ 2) := by nlinarith
    have h2M1 : 0 < 2 * M - 1 := by linarith
    have hh : 0 ≤ (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / (2 * M - 1) ^ 3 := by positivity
    linarith
  have hhi : horizonFn M (1 / 2) q (1 / 100) (1 / 2) (2 * M) (Real.pi / 2) < 0 := by
    rw [horizonFn_equatorial_eq (by linarith)]
    have hh : (1 / 2 : ℝ) ^ 2 * (1 / 2) * M ^ 3 / (2 * M) ^ 3 = 1 / 64 := by
      field_simp [show M ≠ 0 by linarith]
      ring
    rw [hh]
    have hfac2 : 1 - (1 / 100 : ℝ) ^ 2 * (2 * M) ^ 2 ≤ -21 / 100 := by nlinarith
    nlinarith [sq_nonneg q]
  exact exists_horizon_Ioo_of_pos_neg (by linarith) (by linarith) hlo hhi

/-- Charge decreases entropy in the accelerating deformed regime (Table 1 parameters: `55 ≤ M`,
`a = 1 / 2`, `0 < q² ≤ 1 / 4`, `α = 1 / 100`, `ε = 1 / 2`, `θ = π / 2`): unique equatorial
horizon roots `rc, ru ∈ (2 M - 1, 2 M)` exist for the charged and uncharged black holes and
satisfy `rc < ru` and `bhEntropy(q, rc) < bhEntropy(0, ru)`. -/
theorem exists_horizon_charge_decreases_entropy_accel {M q : ℝ}
    (hM : 55 ≤ M) (hq0 : q ≠ 0) (hq : q ^ 2 ≤ 1 / 4) :
    ∃ rc ∈ Set.Ioo (2 * M - 1) (2 * M), ∃ ru ∈ Set.Ioo (2 * M - 1) (2 * M),
      horizonFn M (1 / 2) q (1 / 100) (1 / 2) rc (Real.pi / 2) = 0 ∧
      horizonFn M (1 / 2) 0 (1 / 100) (1 / 2) ru (Real.pi / 2) = 0 ∧
      (∀ r ∈ Set.Icc (2 * M - 1) (2 * M),
        horizonFn M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) = 0 → r = rc) ∧
      (∀ r ∈ Set.Icc (2 * M - 1) (2 * M),
        horizonFn M (1 / 2) 0 (1 / 100) (1 / 2) r (Real.pi / 2) = 0 → r = ru) ∧
      rc < ru ∧
      bhEntropy M (1 / 2) q (1 / 100) (1 / 2) rc (Real.pi / 2) <
        bhEntropy M (1 / 2) 0 (1 / 100) (1 / 2) ru (Real.pi / 2) := by
  rcases exists_horizon_table1_Ioo hM hq with ⟨rc, hrc, hHc⟩
  rcases exists_horizon_table1_Ioo (q := 0) hM (by norm_num) with ⟨ru, hru, hHu⟩
  have hanti_c := horizonFn_table1_strictAnti (q := q) (1 / 2) hM (by norm_num)
  have hanti_u := horizonFn_table1_strictAnti (q := 0) (1 / 2) hM (by norm_num)
  have huniq_c : ∀ r ∈ Set.Icc (2 * M - 1) (2 * M),
      horizonFn M (1 / 2) q (1 / 100) (1 / 2) r (Real.pi / 2) = 0 → r = rc := by
    intro r hr hHr
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hanti_c hr ⟨hrc.1.le, hrc.2.le⟩ hlt).ne (by dsimp only; rw [hHr, hHc])
    · exact (hanti_c ⟨hrc.1.le, hrc.2.le⟩ hr hgt).ne (by dsimp only; rw [hHr, hHc])
  have huniq_u : ∀ r ∈ Set.Icc (2 * M - 1) (2 * M),
      horizonFn M (1 / 2) 0 (1 / 100) (1 / 2) r (Real.pi / 2) = 0 → r = ru := by
    intro r hr hHr
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hanti_u hr ⟨hru.1.le, hru.2.le⟩ hlt).ne (by dsimp only; rw [hHr, hHu])
    · exact (hanti_u ⟨hru.1.le, hru.2.le⟩ hr hgt).ne (by dsimp only; rw [hHr, hHu])
  have hcu : horizonFn M (1 / 2) q (1 / 100) (1 / 2) ru (Real.pi / 2) < 0 := by
    have hdiff : horizonFn M (1 / 2) q (1 / 100) (1 / 2) ru (Real.pi / 2) -
        horizonFn M (1 / 2) 0 (1 / 100) (1 / 2) ru (Real.pi / 2) =
        q ^ 2 * (1 - (1 / 100 : ℝ) ^ 2 * ru ^ 2) := by
      rw [horizonFn_equatorial_eq (by linarith [hru.1]),
        horizonFn_equatorial_eq (by linarith [hru.1])]
      ring
    have h1a : 1 - (1 / 100 : ℝ) ^ 2 * ru ^ 2 < 0 := by nlinarith [hru.1]
    have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq0
    linarith [mul_neg_of_pos_of_neg hq2 h1a]
  have hrc_lt_ru : rc < ru := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq, hHc] at hcu; exact lt_irrefl 0 hcu
    · have hgt' := hanti_c ⟨hru.1.le, hru.2.le⟩ ⟨hrc.1.le, hrc.2.le⟩ hgt
      dsimp only at hgt'
      linarith
  have hrc_pos : 0 < rc := by linarith [hrc.1]
  have hbound : (1 / 2 : ℝ) * M ^ 3 ≤ rc ^ 3 := by
    have hM_nonneg : 0 ≤ M := by linarith only [hM]
    have hM_le_rc : M ≤ rc := by linarith only [hM, hrc.1]
    have h3 : M ^ 3 ≤ rc ^ 3 := pow_le_pow_left₀ hM_nonneg hM_le_rc 3
    have hM3_nonneg : 0 ≤ M ^ 3 := pow_nonneg hM_nonneg 3
    linarith only [h3, hM3_nonneg]
  exact ⟨rc, hrc, ru, hru, hHc, hHu, huniq_c, huniq_u, hrc_lt_ru,
    bhEntropy_equatorial_lt_of_horizon_lt (M := M) (by linarith) (by norm_num) hrc_pos hrc_lt_ru
      hbound hHc hHu⟩

/-- Second Law witness across Table 1 masses (`M₁ = 55` vs `M₂ = 70`, `a = 1 / 2`, `α = 1 / 100`,
`ε = 1 / 2`, `θ = π / 2`, for any `q² ≤ 1 / 4`): the horizon entropy at `M = 70` strictly
exceeds that at `M = 55`. -/
theorem exists_horizon_second_law_accel_table1 {q : ℝ} (hq : q ^ 2 ≤ 1 / 4) :
    ∃ r₁ ∈ Set.Ioo (109 : ℝ) 110, ∃ r₂ ∈ Set.Ioo (139 : ℝ) 140,
      horizonFn 55 (1 / 2) q (1 / 100) (1 / 2) r₁ (Real.pi / 2) = 0 ∧
      horizonFn 70 (1 / 2) q (1 / 100) (1 / 2) r₂ (Real.pi / 2) = 0 ∧
      bhEntropy 55 (1 / 2) q (1 / 100) (1 / 2) r₁ (Real.pi / 2) <
        bhEntropy 70 (1 / 2) q (1 / 100) (1 / 2) r₂ (Real.pi / 2) := by
  rcases exists_horizon_table1_Ioo (M := 55) (by norm_num) hq with ⟨r₁, hr₁, hH₁⟩
  rcases exists_horizon_table1_Ioo (M := 70) (by norm_num) hq with ⟨r₂, hr₂, hH₂⟩
  norm_num at hr₁ hr₂
  have hr₁_pos : 0 < r₁ := by linarith [hr₁.1]
  have hr₂_pos : 0 < r₂ := by linarith [hr₂.1]
  have hdef₁ : 0 ≤ deformFn 55 (1 / 2) (1 / 2) r₁ (Real.pi / 2) := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    positivity
  have hdef₁_ub : deformFn 55 (1 / 2) (1 / 2) r₁ (Real.pi / 2) ≤ 1 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    have : (1 / 2 : ℝ) * 55 ^ 3 * r₁ / (r₁ ^ 2 + (1 / 2) ^ 2 * 0 ^ 2) ^ 2 =
        (1 / 2 : ℝ) * 55 ^ 3 / r₁ ^ 3 := by
      field_simp [hr₁_pos.ne']
      ring
    rw [this, div_le_one (pow_pos hr₁_pos 3)]
    nlinarith [hr₁.1]
  have hdef₂_nonneg : 0 ≤ deformFn 70 (1 / 2) (1 / 2) r₂ (Real.pi / 2) := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    positivity
  have hdef₂_ub : deformFn 70 (1 / 2) (1 / 2) r₂ (Real.pi / 2) ≤ 1 / 10 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
    have : (1 / 2 : ℝ) * 70 ^ 3 * r₂ / (r₂ ^ 2 + (1 / 2) ^ 2 * 0 ^ 2) ^ 2 =
        (1 / 2 : ℝ) * 70 ^ 3 / r₂ ^ 3 := by
      field_simp [hr₂_pos.ne']
      ring
    rw [this]
    have hr₂3 : (139 : ℝ) ^ 3 ≤ r₂ ^ 3 := pow_le_pow_left₀ (by norm_num) hr₂.1.le 3
    have hdiv : (1 / 2 : ℝ) * 70 ^ 3 / r₂ ^ 3 ≤ (1 / 2 : ℝ) * 70 ^ 3 / 139 ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr₂3
    linarith
  have hs₁ : eqEntropyRatio (1 / 2) r₁ (deformFn 55 (1 / 2) (1 / 2) r₁ (Real.pi / 2)) ≤
      110 ^ 2 + (1 / 2 : ℝ) ^ 2 := by
    have h0 := eqEntropyRatio_le_of_h_le (a := 1 / 2) hr₁_pos le_rfl hdef₁ hdef₁_ub
    have h0' : eqEntropyRatio (1 / 2) r₁ 0 = r₁ ^ 2 + (1 / 2 : ℝ) ^ 2 := by
      rw [eqEntropyRatio]
      field_simp
      ring
    nlinarith [hr₁.1, hr₁.2]
  have hs₂ : 110 ^ 2 + (1 / 2 : ℝ) ^ 2 <
      eqEntropyRatio (1 / 2) r₂ (deformFn 70 (1 / 2) (1 / 2) r₂ (Real.pi / 2)) := by
    have hA : eqEntropyRatio (1 / 2) 139 (1 / 10) ≤ eqEntropyRatio (1 / 2) r₂ (1 / 10) :=
      (eqEntropyRatio_lt_of_r_lt (a := 1 / 2) (by norm_num) hr₂.1 (by norm_num) (by norm_num)).le
    have hB : eqEntropyRatio (1 / 2) r₂ (1 / 10) ≤
        eqEntropyRatio (1 / 2) r₂ (deformFn 70 (1 / 2) (1 / 2) r₂ (Real.pi / 2)) :=
      eqEntropyRatio_le_of_h_le (a := 1 / 2) hr₂_pos hdef₂_nonneg hdef₂_ub (by norm_num)
    have hnum : (110 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 < eqEntropyRatio (1 / 2) 139 (1 / 10) := by
      rw [eqEntropyRatio]
      norm_num
    linarith
  refine ⟨r₁, hr₁, r₂, hr₂, hH₁, hH₂, ?_⟩
  rw [bhEntropy_on_eq_horizon_eqRatio hH₁, bhEntropy_on_eq_horizon_eqRatio hH₂]
  exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hs₁ hs₂) Real.pi_pos

end Papers.arxiv_2106_02095
