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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2106_02095.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Spacetime Geometry of the Accelerating Non-Kerr Black Hole

Limiting metric reductions (Sec. 1), metric determinant formula, intrinsic curvature singularity
surface `1 + h = 0`, explicit block-inverse metric `metricInvMatrix` with radial component
`g^{rr}`, acceleration-horizon behavior at `r_A = 1 / α` and `r_α = 1 / (α cos θ)`, infinite
redshift surface `g_{tt} = 0`, and ergosphere characterization with non-vacuity witnesses for the
charged and uncharged accelerating non-Kerr spacetimes.

## Main declarations

* `Papers.arxiv_2106_02095.chargedNonKerr23aMatrix_deform_zero`,
  `Papers.arxiv_2106_02095.chargedNonKerr23aMatrix_deform_zero_charge_zero`,
  `Papers.arxiv_2106_02095.accChargedMatrix_accel_zero`,
  `Papers.arxiv_2106_02095.accChargedMatrix_accel_zero_charge_zero`: Sec. 1 limiting reductions
  to the Kerr--Newman and Kerr metrics.
* `Papers.arxiv_2106_02095.metricMatrix_det`,
  `Papers.arxiv_2106_02095.unchargedMetricMatrix_det`: explicit determinant of the charged and
  uncharged accelerating non-Kerr metric tensors.
* `Papers.arxiv_2106_02095.metricMatrix_det_eq_zero_of_one_add_deform_eq_zero`,
  `Papers.arxiv_2106_02095.deformFn_add_one_eq_zero_iff`,
  `Papers.arxiv_2106_02095.exists_singularity_of_deform_neg`: vanishing of the metric
  determinant at `1 + h = 0` and existence of positive-radius equatorial singularities for
  `ε < 0`.
* `Papers.arxiv_2106_02095.metricInvMatrix`, `Papers.arxiv_2106_02095.metricMatrix_inv`,
  `Papers.arxiv_2106_02095.metricMatrix_inv_rr`,
  `Papers.arxiv_2106_02095.metricInvMatrix_rr_eq_zero_iff`: explicit block-inverse metric,
  radial component `g^{rr}`, and horizon equation `horizonFn = 0`.
* `Papers.arxiv_2106_02095.horizonFn_at_inv_accel`,
  `Papers.arxiv_2106_02095.horizonFn_at_inv_accel_ne_zero`,
  `Papers.arxiv_2106_02095.conformalFactor_eq_zero_iff`: behavior at the acceleration
  radii `r_A = 1 / α` and `r_α = 1 / (α cos θ)`.
* `Papers.arxiv_2106_02095.metricMatrix_tt_eq_zero_iff`,
  `Papers.arxiv_2106_02095.metricMatrix_tt_eq_zero_iff_regular`,
  `Papers.arxiv_2106_02095.unchargedMetricMatrix_tt_eq_zero_iff_accUncharged`,
* `Papers.arxiv_2106_02095.ergosphereSet`, `Papers.arxiv_2106_02095.ergosphereSet_gtt_pos`,
  `Papers.arxiv_2106_02095.unchargedErgosphereSet_gtt_pos`,
  `Papers.arxiv_2106_02095.ergosphereSet_nonempty_standard`,
  `Papers.arxiv_2106_02095.unchargedErgosphereSet_nonempty_standard`,
  `Papers.arxiv_2106_02095.unchargedErgosphereSet_nonempty_deformed`: infinite redshift
  surface and ergosphere properties with charged and uncharged non-vacuity witnesses.
* `Papers.arxiv_2106_02095.horizonFn_equatorial_eq_redshiftFn_add`,
  `Papers.arxiv_2106_02095.one_add_deformFn_equatorial_eq_zero_iff`,
  `Papers.arxiv_2106_02095.equatorial_triple_intersection_of_redshift_eq_zero`,
  `Papers.arxiv_2106_02095.equatorial_triple_intersection_iff`,
  `Papers.arxiv_2106_02095.horizonFn_equatorial_pos_iff_eps_gt`,
  `Papers.arxiv_2106_02095.horizonFn_equatorial_eq_zero_iff_eps_eq`: equatorial `(r, ε)`
  horizon, redshift, and `1 + h = 0` curve relations and triple intersections.

## Source correspondence

* `ThermoAccNkerr_v10.tex` (`arXiv:2106.02095v1`):
  - Sec. 1, Eqs. (`2.3a`), (`h`), (`2.1a`)--(`2.2a`): limiting reductions of the charged non-Kerr
    and accelerating charged metrics to Kerr--Newman and Kerr
    (`chargedNonKerr23aMatrix_deform_zero`, `accChargedMatrix_accel_zero`).
  - Sec. 2.1, Eqs. (`2.4`)--(`2.4a`), (`det1`), `g_{tt} = 0`, and Fig. `redshift`: horizon equation,
    acceleration horizons, metric determinant, singularity surface `1 + h = 0`, infinite redshift
    surface, `(r, ε)` triple intersections, and ergosphere.
  - Sec. 2.2, Figs. `nergo`, `redshift1`: uncharged specialization `q = 0` for determinant,
    `ε`-independent redshift surface, `(r, ε)` curve relations, and ergosphere.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_02095

/-! ### 0. Sec. 1 Metric Reductions -/

private lemma metricMatrix_accel_zero_deform_zero_eq_23a (M a q r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) :
    metricMatrix M a q 0 0 r θ = chargedNonKerr23aMatrix M a q 0 r θ := by
  ext i j
  by_cases hij : i = 3 ∧ j = 3
  · rcases hij with ⟨rfl, rfl⟩
    have hsub := metricMatrix_accel_zero_phi_phi_sub_23a M a q 0 r θ hρ
    simp only [deformFn_zero, zero_mul, zero_div, neg_zero] at hsub
    exact sub_eq_zero.mp hsub
  · exact metricMatrix_accel_zero_eq_23a_off_phi_phi M a q 0 r θ hρ hij

/-- Setting the deformation parameter `ε = 0` in the charged non-Kerr metric (`2.3a`) yields
the Kerr--Newman metric whenever `ρ² ≠ 0`. -/
theorem chargedNonKerr23aMatrix_deform_zero (M a q r θ : ℝ) (hρ : rhoSq a r θ ≠ 0) :
    chargedNonKerr23aMatrix M a q 0 r θ = kerrNewmanMatrix M a q r θ := by
  rw [← metricMatrix_accel_zero_deform_zero M a q r θ hρ,
    metricMatrix_accel_zero_deform_zero_eq_23a M a q r θ hρ]

/-- Setting `q = 0` and `ε = 0` in the charged non-Kerr metric (`2.3a`) yields the Kerr metric
whenever `ρ² ≠ 0`. -/
theorem chargedNonKerr23aMatrix_deform_zero_charge_zero (M a r θ : ℝ) (hρ : rhoSq a r θ ≠ 0) :
    chargedNonKerr23aMatrix M a 0 0 r θ = kerrMatrix M a r θ := by
  rw [← metricMatrix_accel_zero_charge_zero_deform_zero M a r θ hρ,
    metricMatrix_accel_zero_deform_zero_eq_23a M a 0 r θ hρ]

/-- Setting the acceleration parameter `α = 0` in the charged accelerating metric (`2.1a`)
recovers the Kerr--Newman metric whenever `ρ² ≠ 0`. -/
theorem accChargedMatrix_accel_zero (M a q r θ : ℝ) (hρ : rhoSq a r θ ≠ 0) :
    accChargedMatrix M a q 0 r θ = kerrNewmanMatrix M a q r θ := by
  rw [← metricMatrix_deform_zero, metricMatrix_accel_zero_deform_zero M a q r θ hρ]

/-- Setting `α = 0` and `q = 0` in the charged accelerating metric (`2.1a`) recovers the Kerr
metric whenever `ρ² ≠ 0`. -/
theorem accChargedMatrix_accel_zero_charge_zero (M a r θ : ℝ) (hρ : rhoSq a r θ ≠ 0) :
    accChargedMatrix M a 0 0 r θ = kerrMatrix M a r θ := by
  rw [← metricMatrix_deform_zero,
    metricMatrix_accel_zero_charge_zero_deform_zero M a r θ hρ]

/-! ### 1. Metric Determinant -/

/-- Determinant of the charged accelerating non-Kerr metric `metricMatrix` (Eq. `det1`). -/
theorem metricMatrix_det (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hP : polarMetricPoly M a q α θ ≠ 0) (hH : horizonFn M a q α ε r θ ≠ 0) :
    (metricMatrix M a q α ε r θ).det =
      -((deformFn M a ε r θ + 1) ^ 2 * Real.sin θ ^ 2 /
          (conformalFactor α r θ ^ 8 *
            (a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2 +
              radialMetricPoly M a q α r)) *
        (a ^ 4 * (deformFn M a ε r θ + 1) * radialMetricPoly M a q α r *
            Real.sin θ ^ 4 +
          a ^ 2 * (a ^ 2 + r ^ 2) * Real.sin θ ^ 2 *
            (a ^ 2 * deformFn M a ε r θ * polarMetricPoly M a q α θ +
              deformFn M a ε r θ * polarMetricPoly M a q α θ * r ^ 2 -
              2 * (deformFn M a ε r θ + 1) * radialMetricPoly M a q α r) +
          radialMetricPoly M a q α r * (a ^ 2 + r ^ 2) ^ 2)) := by
  have hH' : radialMetricPoly M a q α r +
      a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2 ≠ 0 := by
    rwa [← horizonFn_def]
  have hH'' : a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2 +
      radialMetricPoly M a q α r ≠ 0 := by
    rw [add_comm]
    exact hH'
  rw [Matrix.det_fin_four]
  simp only [metricMatrix_01, metricMatrix_02, metricMatrix_10, metricMatrix_12,
    metricMatrix_13, metricMatrix_20, metricMatrix_21, metricMatrix_23,
    metricMatrix_31, metricMatrix_32, zero_mul, mul_zero, sub_zero, add_zero, zero_sub]
  rw [metricMatrix_tt, metricMatrix_tphi, metricMatrix_phit, metricMatrix_rr,
    metricMatrix_thetatheta, metricMatrix_phiphi]
  field_simp [hρ, hΩ, hP, hH', hH'']
  ring

/-- Determinant of the uncharged accelerating non-Kerr metric (`q = 0`). -/
theorem unchargedMetricMatrix_det (M a α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hP : polarMetricPoly M a 0 α θ ≠ 0) (hH : horizonFn M a 0 α ε r θ ≠ 0) :
    (unchargedMetricMatrix M a α ε r θ).det =
      -((deformFn M a ε r θ + 1) ^ 2 * Real.sin θ ^ 2 /
          (conformalFactor α r θ ^ 8 *
            (a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2 +
              radialMetricPoly M a 0 α r)) *
        (a ^ 4 * (deformFn M a ε r θ + 1) * radialMetricPoly M a 0 α r *
            Real.sin θ ^ 4 +
          a ^ 2 * (a ^ 2 + r ^ 2) * Real.sin θ ^ 2 *
            (a ^ 2 * deformFn M a ε r θ * polarMetricPoly M a 0 α θ +
              deformFn M a ε r θ * polarMetricPoly M a 0 α θ * r ^ 2 -
              2 * (deformFn M a ε r θ + 1) * radialMetricPoly M a 0 α r) +
          radialMetricPoly M a 0 α r * (a ^ 2 + r ^ 2) ^ 2)) := by
  rw [← metricMatrix_charge_zero]
  exact metricMatrix_det M a 0 α ε r θ hρ hΩ hP hH

/-! ### 2. Intrinsic Singularity Surface `1 + h = 0` -/

/-- The metric determinant vanishes on the intrinsic singularity surface `1 + h = 0`. -/
theorem metricMatrix_det_eq_zero_of_one_add_deform_eq_zero (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hP : polarMetricPoly M a q α θ ≠ 0) (hH : horizonFn M a q α ε r θ ≠ 0)
    (hh : 1 + deformFn M a ε r θ = 0) :
    (metricMatrix M a q α ε r θ).det = 0 := by
  rw [metricMatrix_det M a q α ε r θ hρ hΩ hP hH]
  have hh' : deformFn M a ε r θ + 1 = 0 := by linarith
  simp [hh']

/-- Polynomial characterization of the singularity surface `1 + h = 0` away from `ρ² = 0`. -/
theorem deformFn_add_one_eq_zero_iff (M a ε r θ : ℝ) (hρ : rhoSq a r θ ≠ 0) :
    1 + deformFn M a ε r θ = 0 ↔ (rhoSq a r θ) ^ 2 + ε * M ^ 3 * r = 0 := by
  rw [deformFn_def]
  have hρ2 : (rhoSq a r θ) ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  rw [one_add_div hρ2, div_eq_zero_iff]
  simp [hρ2]

/-- For negative deformation parameter `ε < 0` and positive mass `0 < M`, the singularity
surface `1 + h = 0` meets the equatorial plane at positive radius `r = (-ε)^(1/3) * M`. -/
theorem exists_singularity_of_deform_neg {M a ε : ℝ} (hε : ε < 0) (hM : 0 < M) :
    ∃ r > 0, 1 + deformFn M a ε r (Real.pi / 2) = 0 := by
  let r : ℝ := (-ε) ^ (1 / 3 : ℝ) * M
  have hr : 0 < r := mul_pos (Real.rpow_pos_of_pos (neg_pos.mpr hε) _) hM
  refine ⟨r, hr, ?_⟩
  have hρ_eq : rhoSq a r (Real.pi / 2) = r ^ 2 := by
    rw [rhoSq_def, Real.cos_pi_div_two]
    ring
  have hρ : rhoSq a r (Real.pi / 2) ≠ 0 := by
    rw [hρ_eq]
    exact pow_ne_zero 2 hr.ne'
  rw [deformFn_add_one_eq_zero_iff M a ε r (Real.pi / 2) hρ, hρ_eq]
  have hr3 : r ^ 3 = -ε * M ^ 3 := by
    dsimp [r]
    rw [mul_pow, ← Real.rpow_natCast ((-ε) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (neg_pos.mpr hε).le]
    norm_num
  calc (r ^ 2) ^ 2 + ε * M ^ 3 * r
      = r * (r ^ 3 + ε * M ^ 3) := by ring
    _ = r * (-ε * M ^ 3 + ε * M ^ 3) := by rw [hr3]
    _ = 0 := by ring

/-! ### 3. Inverse Metric, `g^{rr}`, and Acceleration Horizons -/

/-- Explicit block-inverse matrix `g^{μν}` of `metricMatrix`, obtained by inverting the
`(t, φ)` 2x2 block and taking reciprocals of the `(r, r)` and `(θ, θ)` diagonal entries. -/
def metricInvMatrix (M a q α ε r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let g := metricMatrix M a q α ε r θ
  let d := g 0 0 * g 3 3 - g 0 3 ^ 2
  let Ω := conformalFactor α r θ
  let ρ2 := rhoSq a r θ
  let P := polarMetricPoly M a q α θ
  let h := deformFn M a ε r θ
  let H := horizonFn M a q α ε r θ
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => g 3 3 / d
    | 0, 3 => -g 0 3 / d
    | 3, 0 => -g 0 3 / d
    | 1, 1 => Ω ^ 2 * H / (ρ2 * (1 + h))
    | 2, 2 => Ω ^ 2 * P / ρ2
    | 3, 3 => g 0 0 / d
    | _, _ => 0

theorem metricInvMatrix_def (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ =
      let g := metricMatrix M a q α ε r θ
      let d := g 0 0 * g 3 3 - g 0 3 ^ 2
      let Ω := conformalFactor α r θ
      let ρ2 := rhoSq a r θ
      let P := polarMetricPoly M a q α θ
      let h := deformFn M a ε r θ
      let H := horizonFn M a q α ε r θ
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => g 3 3 / d
        | 0, 3 => -g 0 3 / d
        | 3, 0 => -g 0 3 / d
        | 1, 1 => Ω ^ 2 * H / (ρ2 * (1 + h))
        | 2, 2 => Ω ^ 2 * P / ρ2
        | 3, 3 => g 0 0 / d
        | _, _ => 0 := by rfl

theorem metricInvMatrix_symm (M a q α ε r θ : ℝ) :
    (metricInvMatrix M a q α ε r θ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem metricInvMatrix_tt (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 0 0 =
      metricMatrix M a q α ε r θ 3 3 /
        (metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 3 3 -
          metricMatrix M a q α ε r θ 0 3 ^ 2) := by rfl

theorem metricInvMatrix_tphi (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 0 3 =
      -metricMatrix M a q α ε r θ 0 3 /
        (metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 3 3 -
          metricMatrix M a q α ε r θ 0 3 ^ 2) := by rfl

theorem metricInvMatrix_phit (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 3 0 =
      -metricMatrix M a q α ε r θ 0 3 /
        (metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 3 3 -
          metricMatrix M a q α ε r θ 0 3 ^ 2) := by rfl

@[simp]
theorem metricInvMatrix_rr (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 1 1 =
      conformalFactor α r θ ^ 2 * horizonFn M a q α ε r θ /
        (rhoSq a r θ * (1 + deformFn M a ε r θ)) := by rfl

@[simp]
theorem metricInvMatrix_thetatheta (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 2 2 =
      conformalFactor α r θ ^ 2 * polarMetricPoly M a q α θ / rhoSq a r θ := by rfl

theorem metricInvMatrix_phiphi (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 3 3 =
      metricMatrix M a q α ε r θ 0 0 /
        (metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 3 3 -
          metricMatrix M a q α ε r θ 0 3 ^ 2) := by rfl

@[simp]
theorem metricInvMatrix_01 (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 0 1 = 0 := by rfl

@[simp]
theorem metricInvMatrix_02 (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 0 2 = 0 := by rfl

@[simp]
theorem metricInvMatrix_10 (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 1 0 = 0 := by rfl

@[simp]
theorem metricInvMatrix_12 (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 1 2 = 0 := by rfl

@[simp]
theorem metricInvMatrix_13 (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 1 3 = 0 := by rfl

@[simp]
theorem metricInvMatrix_20 (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 2 0 = 0 := by rfl

@[simp]
theorem metricInvMatrix_21 (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 2 1 = 0 := by rfl

@[simp]
theorem metricInvMatrix_23 (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 2 3 = 0 := by rfl

@[simp]
theorem metricInvMatrix_31 (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 3 1 = 0 := by rfl

@[simp]
theorem metricInvMatrix_32 (M a q α ε r θ : ℝ) :
    metricInvMatrix M a q α ε r θ 3 2 = 0 := by rfl

/-- Right inverse identity `g * g⁻¹ = 1` on the nondegenerate domain. -/
theorem metricMatrix_mul_metricInvMatrix (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hP : polarMetricPoly M a q α θ ≠ 0) (hh : 1 + deformFn M a ε r θ ≠ 0)
    (hH : horizonFn M a q α ε r θ ≠ 0)
    (hd : metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 3 3 -
      metricMatrix M a q α ε r θ 0 3 ^ 2 ≠ 0) :
    metricMatrix M a q α ε r θ * metricInvMatrix M a q α ε r θ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  have hg30 : metricMatrix M a q α ε r θ 3 0 = metricMatrix M a q α ε r θ 0 3 := by
    rw [metricMatrix_phit, metricMatrix_tphi]
  have hcases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun k ↦ by
    fin_cases k <;> simp
  rcases hcases i with rfl | rfl | rfl | rfl <;>
    rcases hcases j with rfl | rfl | rfl | rfl
  · rw [Matrix.one_apply_eq, metricMatrix_01, metricMatrix_02, metricInvMatrix_tt,
      metricInvMatrix_phit]
    simp only [zero_mul, add_zero]
    field_simp [hd]
    ring
  · rw [Matrix.one_apply_ne (by decide), metricInvMatrix_01, metricMatrix_01, metricMatrix_02,
      metricInvMatrix_31]
    ring
  · rw [Matrix.one_apply_ne (by decide), metricInvMatrix_02, metricMatrix_01, metricMatrix_02,
      metricInvMatrix_32]
    ring
  · rw [Matrix.one_apply_ne (by decide), metricMatrix_01, metricMatrix_02, metricInvMatrix_tphi,
      metricInvMatrix_phiphi]
    ring
  · rw [Matrix.one_apply_ne (by decide), metricMatrix_10, metricMatrix_12, metricMatrix_13,
      metricInvMatrix_10]
    ring
  · rw [Matrix.one_apply_eq, metricMatrix_10, metricMatrix_12, metricMatrix_13, metricMatrix_rr,
      metricInvMatrix_rr, ← horizonFn_def]
    simp only [zero_mul, zero_add, add_zero]
    field_simp [hΩ, hρ, hh, hH]
  · rw [Matrix.one_apply_ne (by decide), metricMatrix_10, metricInvMatrix_12, metricMatrix_12,
      metricMatrix_13]
    ring
  · rw [Matrix.one_apply_ne (by decide), metricMatrix_10, metricInvMatrix_13, metricMatrix_12,
      metricMatrix_13]
    ring
  · rw [Matrix.one_apply_ne (by decide), metricMatrix_20, metricMatrix_21, metricInvMatrix_20,
      metricMatrix_23]
    ring
  · rw [Matrix.one_apply_ne (by decide), metricMatrix_20, metricMatrix_21, metricInvMatrix_21,
      metricMatrix_23]
    ring
  · rw [Matrix.one_apply_eq, metricMatrix_20, metricMatrix_21, metricMatrix_23,
      metricMatrix_thetatheta, metricInvMatrix_thetatheta]
    simp only [zero_mul, zero_add, add_zero]
    field_simp [hΩ, hρ, hP]
  · rw [Matrix.one_apply_ne (by decide), metricMatrix_20, metricMatrix_21, metricInvMatrix_23,
      metricMatrix_23]
    ring
  · rw [Matrix.one_apply_ne (by decide), metricMatrix_31, metricMatrix_32, hg30,
      metricInvMatrix_tt, metricInvMatrix_phit]
    ring
  · rw [Matrix.one_apply_ne (by decide), metricInvMatrix_01, metricMatrix_31, metricMatrix_32,
      metricInvMatrix_31]
    ring
  · rw [Matrix.one_apply_ne (by decide), metricInvMatrix_02, metricMatrix_31, metricMatrix_32,
      metricInvMatrix_32]
    ring
  · rw [Matrix.one_apply_eq, metricMatrix_31, metricMatrix_32, hg30, metricInvMatrix_tphi,
      metricInvMatrix_phiphi]
    simp only [zero_mul, add_zero]
    field_simp [hd]
    ring

/-- Left inverse identity `g⁻¹ * g = 1` on the nondegenerate domain. -/
theorem metricInvMatrix_mul_metricMatrix (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hP : polarMetricPoly M a q α θ ≠ 0) (hh : 1 + deformFn M a ε r θ ≠ 0)
    (hH : horizonFn M a q α ε r θ ≠ 0)
    (hd : metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 3 3 -
      metricMatrix M a q α ε r θ 0 3 ^ 2 ≠ 0) :
    metricInvMatrix M a q α ε r θ * metricMatrix M a q α ε r θ = 1 := by
  have hmul := metricMatrix_mul_metricInvMatrix M a q α ε r θ hρ hΩ hP hh hH hd
  have hT := congrArg Matrix.transpose hmul
  rw [Matrix.transpose_mul, Matrix.transpose_one,
    (metricMatrix_symm M a q α ε r θ).eq,
    (metricInvMatrix_symm M a q α ε r θ).eq] at hT
  exact hT

/-- The Mathlib matrix inverse `(metricMatrix ...)⁻¹` equals `metricInvMatrix`. -/
theorem metricMatrix_inv (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hP : polarMetricPoly M a q α θ ≠ 0) (hh : 1 + deformFn M a ε r θ ≠ 0)
    (hH : horizonFn M a q α ε r θ ≠ 0)
    (hd : metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 3 3 -
      metricMatrix M a q α ε r θ 0 3 ^ 2 ≠ 0) :
    (metricMatrix M a q α ε r θ)⁻¹ = metricInvMatrix M a q α ε r θ :=
  Matrix.inv_eq_right_inv (metricMatrix_mul_metricInvMatrix M a q α ε r θ hρ hΩ hP hh hH hd)

/-- The radial inverse metric component `(metricMatrix ...)⁻¹ 1 1 = g^{rr}`. -/
theorem metricMatrix_inv_rr (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hP : polarMetricPoly M a q α θ ≠ 0) (hh : 1 + deformFn M a ε r θ ≠ 0)
    (hH : horizonFn M a q α ε r θ ≠ 0)
    (hd : metricMatrix M a q α ε r θ 0 0 * metricMatrix M a q α ε r θ 3 3 -
      metricMatrix M a q α ε r θ 0 3 ^ 2 ≠ 0) :
    (metricMatrix M a q α ε r θ)⁻¹ 1 1 =
      conformalFactor α r θ ^ 2 * horizonFn M a q α ε r θ /
        (rhoSq a r θ * (1 + deformFn M a ε r θ)) := by
  rw [metricMatrix_inv M a q α ε r θ hρ hΩ hP hh hH hd, metricInvMatrix_rr]

/-- Away from `Ω = 0`, `ρ² = 0`, and `1 + h = 0`, the horizon condition `g^{rr} = 0` is
equivalent to `horizonFn M a q α ε r θ = 0`. -/
theorem metricInvMatrix_rr_eq_zero_iff (M a q α ε r θ : ℝ)
    (hΩ : conformalFactor α r θ ≠ 0) (hρ : rhoSq a r θ ≠ 0)
    (hh : 1 + deformFn M a ε r θ ≠ 0) :
    metricInvMatrix M a q α ε r θ 1 1 = 0 ↔ horizonFn M a q α ε r θ = 0 := by
  rw [metricInvMatrix_rr]
  have hden : rhoSq a r θ * (1 + deformFn M a ε r θ) ≠ 0 := mul_ne_zero hρ hh
  have hΩ2 : conformalFactor α r θ ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
  rw [div_eq_zero_iff, mul_eq_zero]
  simp [hden, hΩ2]

/-- At `r_A = 1 / α` (`α ≠ 0`), `Q(1 / α) = 0`, leaving `horizonFn = a² h sin² θ`. -/
theorem horizonFn_at_inv_accel (M a q α ε θ : ℝ) (hα : α ≠ 0) :
    horizonFn M a q α ε (1 / α) θ =
      a ^ 2 * deformFn M a ε (1 / α) θ * Real.sin θ ^ 2 := by
  rw [horizonFn_def, radialMetricPoly_def]
  have hfac : 1 - α ^ 2 * (1 / α) ^ 2 = 0 := by
    field_simp [hα]
    ring
  rw [hfac, mul_zero, zero_add]

/-- When `ε = 0`, `r_A = 1 / α` is an acceleration root of `horizonFn`. -/
theorem horizonFn_at_inv_accel_eq_zero_of_deform_zero (M a q α ε θ : ℝ)
    (hα : α ≠ 0) (hε : ε = 0) :
    horizonFn M a q α ε (1 / α) θ = 0 := by
  rw [horizonFn_at_inv_accel M a q α ε θ hα, hε, deformFn_zero, mul_zero, zero_mul]

/-- When `deformFn = 0` at `r_A = 1 / α`, `r_A = 1 / α` is a root of `horizonFn`. -/
theorem horizonFn_at_inv_accel_eq_zero_of_deformFn_zero (M a q α ε θ : ℝ)
    (hα : α ≠ 0) (hh : deformFn M a ε (1 / α) θ = 0) :
    horizonFn M a q α ε (1 / α) θ = 0 := by
  rw [horizonFn_at_inv_accel M a q α ε θ hα, hh, mul_zero, zero_mul]

/-- On the polar axis `sin θ = 0`, `r_A = 1 / α` remains a root of `horizonFn`. -/
theorem horizonFn_at_inv_accel_eq_zero_of_axis (M a q α ε θ : ℝ)
    (hα : α ≠ 0) (hs : Real.sin θ = 0) :
    horizonFn M a q α ε (1 / α) θ = 0 := by
  rw [horizonFn_at_inv_accel M a q α ε θ hα, hs]
  ring

/-- In the non-rotating limit `a = 0`, `r_A = 1 / α` remains a root of `horizonFn`. -/
theorem horizonFn_at_inv_accel_eq_zero_of_spin_zero (M a q α ε θ : ℝ)
    (hα : α ≠ 0) (ha : a = 0) :
    horizonFn M a q α ε (1 / α) θ = 0 := by
  rw [horizonFn_at_inv_accel M a q α ε θ hα, ha]
  ring

/-- For nonzero `α`, `a`, `ε`, `M`, and `sin θ`, the acceleration horizon `r_A = 1 / α` does
not exist (`horizonFn ≠ 0`). -/
theorem horizonFn_at_inv_accel_ne_zero (M a q α ε θ : ℝ)
    (hα : α ≠ 0) (ha : a ≠ 0) (hε : ε ≠ 0) (hM : M ≠ 0) (hs : Real.sin θ ≠ 0) :
    horizonFn M a q α ε (1 / α) θ ≠ 0 := by
  rw [horizonFn_at_inv_accel M a q α ε θ hα]
  have hr : (1 / α : ℝ) ≠ 0 := one_div_ne_zero hα
  have hρ : rhoSq a (1 / α) θ ≠ 0 := (rhoSq_pos_of_ne_zero hr).ne'
  have hh : deformFn M a ε (1 / α) θ ≠ 0 := by
    rw [deformFn_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hε (pow_ne_zero 3 hM)) hr) (pow_ne_zero 2 hρ)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hh) (pow_ne_zero 2 hs)

/-- Characterization of the conformal acceleration horizon `Ω = 0` at `r_α = 1 / (α cos θ)`. -/
theorem conformalFactor_eq_zero_iff (α r θ : ℝ) (h : α * Real.cos θ ≠ 0) :
    conformalFactor α r θ = 0 ↔ r = 1 / (α * Real.cos θ) := by
  rw [conformalFactor_def]
  constructor
  · intro h0
    apply eq_div_of_mul_eq h
    linarith
  · intro hr
    rw [hr]
    have hmul : α * (1 / (α * Real.cos θ)) * Real.cos θ =
        (α * Real.cos θ) * (1 / (α * Real.cos θ)) := by
      ring
    rw [hmul, mul_one_div_cancel h, sub_self]

/-! ### 4. Infinite Redshift Surface `g_{tt} = 0` and Ergosphere -/

/-- Away from `ρ² = 0` and `Ω = 0`, `g_{tt} = 0` factors into the singularity branch
`1 + h = 0` and the infinite redshift surface `redshiftFn = 0`. -/
theorem metricMatrix_tt_eq_zero_iff (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0) :
    metricMatrix M a q α ε r θ 0 0 = 0 ↔
      1 + deformFn M a ε r θ = 0 ∨ redshiftFn M a q α r θ = 0 := by
  have hform : metricMatrix M a q α ε r θ 0 0 =
      -(redshiftFn M a q α r θ * (1 + deformFn M a ε r θ)) /
        (rhoSq a r θ * conformalFactor α r θ ^ 2) := by
    rw [metricMatrix_tt, redshiftFn_def]
    field_simp [hρ, hΩ]
  rw [hform, div_eq_zero_iff, neg_eq_zero, mul_eq_zero]
  have hden : rhoSq a r θ * conformalFactor α r θ ^ 2 ≠ 0 :=
    mul_ne_zero hρ (pow_ne_zero 2 hΩ)
  simp [hden, or_comm]

/-- Away from the singularity `1 + h = 0`, `g_{tt} = 0` reduces to `redshiftFn = 0`,
independent of the deformation parameter `ε`. -/
theorem metricMatrix_tt_eq_zero_iff_regular (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hh : 1 + deformFn M a ε r θ ≠ 0) :
    metricMatrix M a q α ε r θ 0 0 = 0 ↔ redshiftFn M a q α r θ = 0 := by
  rw [metricMatrix_tt_eq_zero_iff M a q α ε r θ hρ hΩ]
  simp [hh]

/-- Infinite redshift surface `g_{tt} = 0` for the undeformed charged accelerating black hole
`accChargedMatrix` (`ε = 0`). -/
theorem accChargedMatrix_tt_eq_zero_iff (M a q α r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0) :
    accChargedMatrix M a q α r θ 0 0 = 0 ↔ redshiftFn M a q α r θ = 0 := by
  rw [← metricMatrix_deform_zero]
  exact metricMatrix_tt_eq_zero_iff_regular M a q α 0 r θ hρ hΩ (by simp)

/-- Away from `1 + h = 0`, the infinite redshift locus of `metricMatrix` coincides with that
of the undeformed charged accelerating metric `accChargedMatrix`. -/
theorem metricMatrix_tt_eq_zero_iff_accCharged (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hh : 1 + deformFn M a ε r θ ≠ 0) :
    metricMatrix M a q α ε r θ 0 0 = 0 ↔ accChargedMatrix M a q α r θ 0 0 = 0 := by
  rw [metricMatrix_tt_eq_zero_iff_regular M a q α ε r θ hρ hΩ hh,
    accChargedMatrix_tt_eq_zero_iff M a q α r θ hρ hΩ]

/-- In the uncharged case (`q = 0`), `g_{tt} = 0` factors into `1 + h = 0` and
`redshiftFn M a 0 α r θ = 0`. -/
theorem unchargedMetricMatrix_tt_eq_zero_iff (M a α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0) :
    unchargedMetricMatrix M a α ε r θ 0 0 = 0 ↔
      1 + deformFn M a ε r θ = 0 ∨ redshiftFn M a 0 α r θ = 0 := by
  rw [← metricMatrix_charge_zero]
  exact metricMatrix_tt_eq_zero_iff M a 0 α ε r θ hρ hΩ

/-- In the uncharged case (`q = 0`), `g_{tt} = 0` away from `1 + h = 0` is given by
`redshiftFn M a 0 α r θ = 0`, independent of `ε`. -/
theorem unchargedMetricMatrix_tt_eq_zero_iff_regular (M a α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hh : 1 + deformFn M a ε r θ ≠ 0) :
    unchargedMetricMatrix M a α ε r θ 0 0 = 0 ↔ redshiftFn M a 0 α r θ = 0 := by
  rw [← metricMatrix_charge_zero]
  exact metricMatrix_tt_eq_zero_iff_regular M a 0 α ε r θ hρ hΩ hh

/-- In the uncharged case (`q = 0`), away from `1 + h = 0`, `ρ² = 0`, and `Ω = 0`, the infinite
redshift locus of `unchargedMetricMatrix` coincides with that of the undeformed uncharged
accelerating metric `accChargedMatrix M a 0 α r θ` (Sec. 2.2). -/
theorem unchargedMetricMatrix_tt_eq_zero_iff_accUncharged (M a α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hh : 1 + deformFn M a ε r θ ≠ 0) :
    unchargedMetricMatrix M a α ε r θ 0 0 = 0 ↔ accChargedMatrix M a 0 α r θ 0 0 = 0 := by
  rw [← metricMatrix_charge_zero]
  exact metricMatrix_tt_eq_zero_iff_accCharged M a 0 α ε r θ hρ hΩ hh

/-- Explicit polynomial expansion of `redshiftFn` in the uncharged case `q = 0`
(Sec. 2.2). -/
theorem redshiftFn_charge_zero (M a α r θ : ℝ) :
    redshiftFn M a 0 α r θ =
      (a ^ 2 - 2 * M * r + r ^ 2) * (1 - α ^ 2 * r ^ 2) -
        a ^ 2 * (1 - 2 * α * M * Real.cos θ + a ^ 2 * α ^ 2 * Real.cos θ ^ 2) *
          Real.sin θ ^ 2 := by
  rw [redshiftFn_def, radialMetricPoly_def, polarMetricPoly_def]
  ring

/-- The ergosphere set of the charged accelerating non-Kerr spacetime: regular points outside
the event horizon (`0 < horizonFn`) and inside the outer infinite redshift surface
(`redshiftFn < 0`). -/
def ergosphereSet (M a q α ε : ℝ) : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ |
    conformalFactor α (x 1) (x 2) ≠ 0 ∧
    0 < rhoSq a (x 1) (x 2) ∧
    0 < polarMetricPoly M a q α (x 2) ∧
    0 < 1 + deformFn M a ε (x 1) (x 2) ∧
    0 < horizonFn M a q α ε (x 1) (x 2) ∧
    redshiftFn M a q α (x 1) (x 2) < 0}

theorem ergosphereSet_def (M a q α ε : ℝ) :
    ergosphereSet M a q α ε =
      {x : Fin 4 → ℝ |
        conformalFactor α (x 1) (x 2) ≠ 0 ∧
        0 < rhoSq a (x 1) (x 2) ∧
        0 < polarMetricPoly M a q α (x 2) ∧
        0 < 1 + deformFn M a ε (x 1) (x 2) ∧
        0 < horizonFn M a q α ε (x 1) (x 2) ∧
        redshiftFn M a q α (x 1) (x 2) < 0} := by rfl

@[simp]
theorem mem_ergosphereSet_iff {M a q α ε : ℝ} {x : Fin 4 → ℝ} :
    x ∈ ergosphereSet M a q α ε ↔
      conformalFactor α (x 1) (x 2) ≠ 0 ∧
      0 < rhoSq a (x 1) (x 2) ∧
      0 < polarMetricPoly M a q α (x 2) ∧
      0 < 1 + deformFn M a ε (x 1) (x 2) ∧
      0 < horizonFn M a q α ε (x 1) (x 2) ∧
      redshiftFn M a q α (x 1) (x 2) < 0 := by rfl

/-- Inside `ergosphereSet`, the timelike Killing coefficient satisfies `0 < g_{tt}` (the
coordinate vector `∂_t` is spacelike). -/
theorem ergosphereSet_gtt_pos {M a q α ε : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ ergosphereSet M a q α ε) :
    0 < metricMatrix M a q α ε (x 1) (x 2) 0 0 := by
  rcases mem_ergosphereSet_iff.mp hx with ⟨hΩ, hρ, _, hh, _, hred⟩
  have hform : metricMatrix M a q α ε (x 1) (x 2) 0 0 =
      (-redshiftFn M a q α (x 1) (x 2)) * (1 + deformFn M a ε (x 1) (x 2)) /
        (rhoSq a (x 1) (x 2) * conformalFactor α (x 1) (x 2) ^ 2) := by
    rw [metricMatrix_tt, redshiftFn_def]
    field_simp [hρ.ne', hΩ]
  rw [hform]
  exact div_pos (mul_pos (neg_pos.mpr hred) hh) (mul_pos hρ (sq_pos_of_ne_zero hΩ))

/-- Non-vacuity witness for the ergosphere and exterior Lorentzian domain on rotating charged
accelerating parameters `(M = 1, a = 7/10, q = 3/5, α = 1/20, ε = 0)` at equatorial radius
`r = 8/5` (which lies strictly between the event horizon and the infinite redshift radius
`M + √(M² - q²) = 9/5`). -/
theorem ergosphereSet_inter_exteriorDomain_nonempty_standard :
    (ergosphereSet 1 (7 / 10) (3 / 5) (1 / 20) 0 ∩
      (exteriorDomain 1 (7 / 10) (3 / 5) (1 / 20) 0 : Set (Fin 4 → ℝ))).Nonempty := by
  refine ⟨![0, 8 / 5, Real.pi / 2, 0], ?_, ?_⟩
  · rw [mem_ergosphereSet_iff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      conformalFactor_def, rhoSq_def, polarMetricPoly_def, radialMetricPoly_def,
      deformFn_def, horizonFn_def, redshiftFn_def]
    norm_num
  · change ![0, 8 / 5, Real.pi / 2, 0] ∈ exteriorDomain 1 (7 / 10) (3 / 5) (1 / 20) 0
    rw [mem_exteriorDomain_iff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      conformalFactor_def, rhoSq_def, polarMetricPoly_def, radialMetricPoly_def,
      deformFn_def, metricMatrix_tt, metricMatrix_tphi, metricMatrix_phiphi]
    norm_num

/-- Non-vacuity witness for `ergosphereSet` on rotating charged accelerating parameters
`(M = 1, a = 7/10, q = 3/5, α = 1/20, ε = 0)`. -/
theorem ergosphereSet_nonempty_standard :
    (ergosphereSet 1 (7 / 10) (3 / 5) (1 / 20) 0).Nonempty := by
  rcases ergosphereSet_inter_exteriorDomain_nonempty_standard with ⟨x, hx, _⟩
  exact ⟨x, hx⟩

/-- Non-vacuity witness for the deformed ergosphere and exterior Lorentzian domain at nonzero
deformation `ε = 1/10` (`M = 1, a = 7/10, q = 3/5, α = 1/20, r = 8/5, θ = π/2`). -/
theorem ergosphereSet_nonempty_deformed :
    (ergosphereSet 1 (7 / 10) (3 / 5) (1 / 20) (1 / 10) ∩
      (exteriorDomain 1 (7 / 10) (3 / 5) (1 / 20) (1 / 10) : Set (Fin 4 → ℝ))).Nonempty := by
  refine ⟨![0, 8 / 5, Real.pi / 2, 0], ?_, ?_⟩
  · rw [mem_ergosphereSet_iff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      conformalFactor_def, rhoSq_def, polarMetricPoly_def, radialMetricPoly_def,
      deformFn_def, horizonFn_def, redshiftFn_def]
    norm_num
  · change ![0, 8 / 5, Real.pi / 2, 0] ∈ exteriorDomain 1 (7 / 10) (3 / 5) (1 / 20) (1 / 10)
    rw [mem_exteriorDomain_iff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      conformalFactor_def, rhoSq_def, polarMetricPoly_def, radialMetricPoly_def,
      deformFn_def, metricMatrix_tt, metricMatrix_tphi, metricMatrix_phiphi]
    norm_num

/-- Inside the uncharged ergosphere `ergosphereSet M a 0 α ε`, the uncharged timelike Killing
coefficient satisfies `0 < g_{tt}` (`∂_t` is spacelike, Sec. 2.2 / Fig. `nergo`). -/
theorem unchargedErgosphereSet_gtt_pos {M a α ε : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ ergosphereSet M a 0 α ε) :
    0 < unchargedMetricMatrix M a α ε (x 1) (x 2) 0 0 := by
  rw [← metricMatrix_charge_zero]
  exact ergosphereSet_gtt_pos hx

private lemma unchargedErgosphere_witness_mem {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ![0, 9 / 5, Real.pi / 2, 0] ∈
      ergosphereSet 1 (7 / 10) 0 (1 / 20) ε ∩
        (exteriorDomain 1 (7 / 10) 0 (1 / 20) ε : Set (Fin 4 → ℝ)) := by
  refine ⟨?_, ?_⟩
  · rw [mem_ergosphereSet_iff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      conformalFactor_def, rhoSq_def, polarMetricPoly_def, radialMetricPoly_def,
      deformFn_def, horizonFn_def, redshiftFn_def]
    norm_num
    constructor <;> linarith
  · change ![0, 9 / 5, Real.pi / 2, 0] ∈ exteriorDomain 1 (7 / 10) 0 (1 / 20) ε
    rw [mem_exteriorDomain_iff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      conformalFactor_def, rhoSq_def, polarMetricPoly_def, radialMetricPoly_def,
      deformFn_def, metricMatrix_tt, metricMatrix_tphi, metricMatrix_phiphi]
    norm_num
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    nlinarith [sq_nonneg ε]

/-- Non-vacuity witness for the uncharged undeformed ergosphere and exterior Lorentzian domain
(`M = 1, a = 7/10, q = 0, α = 1/20, ε = 0` at `r = 9/5, θ = π/2`). -/
theorem unchargedErgosphereSet_nonempty_standard :
    (ergosphereSet 1 (7 / 10) 0 (1 / 20) 0 ∩
      (exteriorDomain 1 (7 / 10) 0 (1 / 20) 0 : Set (Fin 4 → ℝ))).Nonempty :=
  ⟨![0, 9 / 5, Real.pi / 2, 0], unchargedErgosphere_witness_mem le_rfl (by norm_num)⟩

/-- Non-vacuity witness for the uncharged deformed ergosphere and exterior Lorentzian domain at
nonzero deformation `ε = 1/10` (`M = 1, a = 7/10, q = 0, α = 1/20, r = 9/5, θ = π/2`). -/
theorem unchargedErgosphereSet_nonempty_deformed :
    (ergosphereSet 1 (7 / 10) 0 (1 / 20) (1 / 10) ∩
      (exteriorDomain 1 (7 / 10) 0 (1 / 20) (1 / 10) : Set (Fin 4 → ℝ))).Nonempty :=
  ⟨![0, 9 / 5, Real.pi / 2, 0],
    unchargedErgosphere_witness_mem (by norm_num) (by norm_num)⟩

/-! ### 5. Equatorial `(r, ε)` Horizon, Redshift, and Singularity Curves -/

/-- On the equatorial plane `θ = π / 2`, `horizonFn` decomposes into `redshiftFn` plus
`a^2 * (1 + deformFn)`. -/
theorem horizonFn_equatorial_eq_redshiftFn_add (M a q α ε r : ℝ) :
    horizonFn M a q α ε r (Real.pi / 2) =
      redshiftFn M a q α r (Real.pi / 2) + a ^ 2 * (1 + deformFn M a ε r (Real.pi / 2)) := by
  have hP : polarMetricPoly M a q α (Real.pi / 2) = 1 := by
    rw [polarMetricPoly_def, Real.cos_pi_div_two]; ring
  rw [horizonFn_def, redshiftFn_def, hP, Real.sin_pi_div_two]
  ring

/-- On the equatorial plane `θ = π / 2` with `M ≠ 0` and `r ≠ 0`, `1 + h = 0` holds iff
`ε = -(r / M)^3`. -/
theorem one_add_deformFn_equatorial_eq_zero_iff {M a ε r : ℝ} (hM : M ≠ 0) (hr : r ≠ 0) :
    1 + deformFn M a ε r (Real.pi / 2) = 0 ↔ ε = -(r / M) ^ 3 := by
  have hr4 : (r ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hr)
  rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  have hfac : 1 + ε * M ^ 3 * r / (r ^ 2) ^ 2 = (r ^ 3 + ε * M ^ 3) / r ^ 3 := by
    field_simp [hr]
  rw [hfac, div_eq_zero_iff, or_iff_left (pow_ne_zero 3 hr)]
  constructor
  · intro h
    have hM3 : M ^ 3 ≠ 0 := pow_ne_zero 3 hM
    field_simp [hM]
    linear_combination h
  · intro h
    rw [h]
    field_simp [hM]
    ring

/-- On the equatorial plane `θ = π / 2`, any infinite redshift radius `r` paired with the
singularity curve `ε = -(r / M)^3` produces a triple intersection of `redshiftFn = 0`,
`1 + h = 0`, and `horizonFn = 0` (Figs. `3` and `6`). -/
theorem equatorial_triple_intersection_of_redshift_eq_zero {M a q α r : ℝ}
    (hM : M ≠ 0) (hr : r ≠ 0) (hR : redshiftFn M a q α r (Real.pi / 2) = 0) :
    1 + deformFn M a (-(r / M) ^ 3) r (Real.pi / 2) = 0 ∧
      horizonFn M a q α (-(r / M) ^ 3) r (Real.pi / 2) = 0 := by
  have hh : 1 + deformFn M a (-(r / M) ^ 3) r (Real.pi / 2) = 0 :=
    (one_add_deformFn_equatorial_eq_zero_iff (a := a) hM hr).mpr rfl
  refine ⟨hh, ?_⟩
  rw [horizonFn_equatorial_eq_redshiftFn_add, hR, hh, mul_zero, add_zero]

/-- On the equatorial plane `θ = π / 2` with `a ≠ 0`, any two of `{horizonFn = 0, redshiftFn = 0,
1 + h = 0}` imply all three. -/
theorem equatorial_triple_intersection_iff {M a q α ε r : ℝ} (ha : a ≠ 0) :
    ((horizonFn M a q α ε r (Real.pi / 2) = 0 ∧ redshiftFn M a q α r (Real.pi / 2) = 0) ↔
      (redshiftFn M a q α r (Real.pi / 2) = 0 ∧ 1 + deformFn M a ε r (Real.pi / 2) = 0)) ∧
      ((horizonFn M a q α ε r (Real.pi / 2) = 0 ∧ 1 + deformFn M a ε r (Real.pi / 2) = 0) ↔
        (redshiftFn M a q α r (Real.pi / 2) = 0 ∧ 1 + deformFn M a ε r (Real.pi / 2) = 0)) := by
  have hid := horizonFn_equatorial_eq_redshiftFn_add M a q α ε r
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  refine ⟨⟨fun ⟨hH, hR⟩ ↦ ⟨hR, ?_⟩, fun ⟨hR, hh⟩ ↦ ⟨?_, hR⟩⟩,
    ⟨fun ⟨hH, hh⟩ ↦ ⟨?_, hh⟩, fun ⟨hR, hh⟩ ↦ ⟨?_, hh⟩⟩⟩
  · have h0 : a ^ 2 * (1 + deformFn M a ε r (Real.pi / 2)) = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left ha2
  · rw [hid, hR, hh, mul_zero, add_zero]
  · rw [hH, hh, mul_zero, add_zero] at hid
    exact hid.symm
  · rw [hid, hR, hh, mul_zero, add_zero]

/-- For `a ≠ 0`, `0 < M`, and `0 < r`, equatorial horizon positivity `0 < horizonFn` holds iff
`ε` lies strictly above the critical horizon curve `-(Q * r^3 / (a^2 * M^3))`. -/
theorem horizonFn_equatorial_pos_iff_eps_gt {M a q α ε r : ℝ}
    (ha : a ≠ 0) (hM : 0 < M) (hr : 0 < r) :
    0 < horizonFn M a q α ε r (Real.pi / 2) ↔
      -(radialMetricPoly M a q α r * r ^ 3 / (a ^ 2 * M ^ 3)) < ε := by
  have heq : horizonFn M a q α ε r (Real.pi / 2) =
      (a ^ 2 * M ^ 3 / r ^ 3) *
        (ε + radialMetricPoly M a q α r * r ^ 3 / (a ^ 2 * M ^ 3)) := by
    rw [horizonFn_def, deformFn_def, rhoSq_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    field_simp [ha, hM.ne', hr.ne']
    ring
  have hfac : 0 < a ^ 2 * M ^ 3 / r ^ 3 :=
    div_pos (mul_pos (sq_pos_of_ne_zero ha) (pow_pos hM 3)) (pow_pos hr 3)
  rw [heq, mul_pos_iff_of_pos_left hfac]
  constructor <;> intro h <;> linarith

/-- For `a ≠ 0`, `M ≠ 0`, and `r ≠ 0`, the equatorial horizon equation `horizonFn = 0` holds iff
`ε = -(Q * r^3 / (a^2 * M^3))`. -/
theorem horizonFn_equatorial_eq_zero_iff_eps_eq {M a q α ε r : ℝ}
    (ha : a ≠ 0) (hM : M ≠ 0) (hr : r ≠ 0) :
    horizonFn M a q α ε r (Real.pi / 2) = 0 ↔
      ε = -(radialMetricPoly M a q α r * r ^ 3 / (a ^ 2 * M ^ 3)) := by
  have heq : horizonFn M a q α ε r (Real.pi / 2) =
      (a ^ 2 * M ^ 3 / r ^ 3) *
        (ε + radialMetricPoly M a q α r * r ^ 3 / (a ^ 2 * M ^ 3)) := by
    rw [horizonFn_def, deformFn_def, rhoSq_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    field_simp [ha, hM, hr]
    ring
  have hfac : a ^ 2 * M ^ 3 / r ^ 3 ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 3 hM)) (pow_ne_zero 3 hr)
  rw [heq, mul_eq_zero, or_iff_right hfac]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2106_02095
