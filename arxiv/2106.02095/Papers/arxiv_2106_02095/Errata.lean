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

public import Papers.arxiv_2106_02095.Defs
public import Papers.arxiv_2106_02095.SpacetimeGeometry
public import Papers.arxiv_2106_02095.Thermodynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formalization Notes and Discrepancy Proofs for Accelerating Non-Kerr Black Holes

Formalized counterexamples, exact algebraic differences, and consistency checks on non-degenerate
physical exterior and horizon black-hole parameters under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for compiled algebraic and typographical discrepancies in the
source paper.

## Main declarations

* `Papers.arxiv_2106_02095.exterior_accel_zero_ne_23a_phi_phi`,
  `Papers.arxiv_2106_02095.metricMatrix_accel_zero_ne_23a_witness`: non-equivalence of the
  accelerating metric at zero acceleration with the reference charged non-Kerr metric in
  `exteriorDomain`.
* `Papers.arxiv_2106_02095.eq24LHS`,
  `Papers.arxiv_2106_02095.eq24LHS_ne_metricMatrix_inv_rr_witness`,
  `Papers.arxiv_2106_02095.eq24LHS_root_mismatch_witness`,
  `Papers.arxiv_2106_02095.eq24aLHS`,
  `Papers.arxiv_2106_02095.eq24aLHS_ne_metricMatrix_inv_rr_witness`: value and horizon-root
  discrepancies between the printed radial horizon LHS (`2.4` and `2.4a`) and the true inverse
  radial component `g^{rr}`.
* `Papers.arxiv_2106_02095.trSectorWSource382`,
  `Papers.arxiv_2106_02095.trSectorWSource382_ne_trSectorW_witness`,
  `Papers.arxiv_2106_02095.exists_horizon_tendsto_trSectorWSource382_ne_surfaceGravity`:
  misplaced `\sin^2\theta` bracket in the `t-r` sector weight `W(r, θ)` and resulting horizon
  surface-gravity limit discrepancy.
* `Papers.arxiv_2106_02095.omegaSource43`, `Papers.arxiv_2106_02095.areaSource418`,
  `Papers.arxiv_2106_02095.omegaSource43_and_areaSource418_ne_witness`,
  `Papers.arxiv_2106_02095.bhEntropy_matches_corrected_area_div_four`: bracket and
  extraneous-`P` discrepancies in angular velocity and area (charged and uncharged), and
  verification that the printed entropy matches `horizonAreaExpr / 4`.
* `Papers.arxiv_2106_02095.phiSource45`,
  `Papers.arxiv_2106_02095.phiSource45_ne_electrostaticPotential_witness`: omitted polar
  polynomial `P` in the electrostatic potential.
* `Papers.arxiv_2106_02095.firstLawDACoeffSource`,
  `Papers.arxiv_2106_02095.firstLaw_coeffs_ne_exact_witness`: first-law coefficient typos
  (`-2αr₊`, `a²εM`, and inherited `dJ`/`dq` typos).
* `Papers.arxiv_2106_02095.kappaSource39a`, `Papers.arxiv_2106_02095.tempSource537`,
  `Papers.arxiv_2106_02095.omegaSource310a`, `Papers.arxiv_2106_02095.areaSource550`,
  `Papers.arxiv_2106_02095.entropySource553`: non-Kerr (`α = 0, q = 0`) thermodynamic
  discrepancies (`a²εM`, missing factor of `2` in `T`, mismatch of `ω₊` with the reference
  non-Kerr metric, and missing outer numerator parentheses in `A` and `S`).

## Source correspondence

* `ThermoAccNkerr_v10.tex` (`arXiv:2106.02095v1`):
  - Line 171, Eq. (`2.1`) vs. Eq. (`2.3a`) at `α = 0`: `g_{φφ}` mismatch when `a, ε, M, r, sin θ`
    are nonzero (`metricMatrix_accel_zero_ne_23a_witness`).
  - Line 181, Eq. (`2.4`) and line 186, Eq. (`2.4a`): doubled `(1 - α²r²)` factor (`2.4`) and
    inverted `Ω² / (1 + h)` factor (`2.4` and `2.4a`) (`eq24LHS`, `eq24LHS_root_mismatch_witness`,
    `eq24aLHS`, `eq24aLHS_ne_metricMatrix_inv_rr_witness`).
  - Line 382, `W(r, θ)`: closing bracket placed before `\sin^2\theta`, turning
    `Q - a^2 P \sin^2\theta` into `(Q - a^2 P)\sin^2\theta` (`trSectorWSource382`).
  - Lines 410, 418, 423, 480, 488, 492, Eqs. (`4.3`), (`area`), (`5.6`): extraneous factored `P` in
    `ω₊` and `A` for charged and uncharged cases, whereas `S` keeps `P` inside the bracket.
  - Line 444, Eq. (`4.5`): omitted `P` in both numerator and denominator of `φ₊` (`phiSource45`).
  - Lines 449--453, Eq. (`l1`) and lines 524--525, Eq. (`l2`): `-2αr₊` for `-2α²r₊` and `a²εM` for
    `a²εM³` in the `dA` term, plus inherited `dJ` and `dq` errors (`firstLawDACoeffSource`).
  - Lines 534, 537, 547, 550, 553, 566--567, Sec. 4 (`thermojp`), Eqs. (`3.9a`), (`3.10a`):
    `a²εM` in `κ₊`, `T`, and `dm`; `2π` for `4π` in `T`; `ω₊` matching `metricMatrix` at `α = 0`
    rather than Eq. (`2.3a`); and missing outer parentheses in `A` and `S`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_02095

private lemma sin_pi_div_three_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
  rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### 1. Zero-Acceleration Limit vs. Reference Non-Kerr Metric -/

/-- Any regular exterior point at zero acceleration with nonzero mass, spin, deformation, and
radius exhibits the `g_{φφ}` discrepancy against the reference charged non-Kerr metric. -/
theorem exterior_accel_zero_ne_23a_phi_phi {M a q ε : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ exteriorDomain M a q 0 ε)
    (hM : M ≠ 0) (ha : a ≠ 0) (hε : ε ≠ 0) (hx1 : x 1 ≠ 0) :
    metricMatrix M a q 0 ε (x 1) (x 2) 3 3 ≠
      chargedNonKerr23aMatrix M a q ε (x 1) (x 2) 3 3 :=
  metricMatrix_accel_zero_ne_23a_phi_phi hM ha hε hx1 (mem_exteriorDomain_iff.mp hx).2.2.1

/-- Regular equatorial exterior witness `(M = 1, a = 1/2, q = 1/2, α = 0, ε = 1/2, r = 3,
θ = π/2)` lies in `exteriorDomain` and refutes equality with the reference charged non-Kerr
metric at `g_{φφ}`. -/
theorem metricMatrix_accel_zero_ne_23a_witness :
    (![0, 3, Real.pi / 2, 0] ∈ exteriorDomain 1 (1 / 2) (1 / 2) 0 (1 / 2)) ∧
      metricMatrix 1 (1 / 2) (1 / 2) 0 (1 / 2) 3 (Real.pi / 2) 3 3 ≠
        chargedNonKerr23aMatrix 1 (1 / 2) (1 / 2) (1 / 2) 3 (Real.pi / 2) 3 3 := by
  have hx : ![0, 3, Real.pi / 2, 0] ∈ exteriorDomain 1 (1 / 2) (1 / 2) 0 (1 / 2) := by
    rw [mem_exteriorDomain_iff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      conformalFactor_def, rhoSq_def, polarMetricPoly_def, radialMetricPoly_def,
      deformFn_def, metricMatrix_tt, metricMatrix_tphi, metricMatrix_phiphi]
    norm_num
  refine ⟨hx, exterior_accel_zero_ne_23a_phi_phi hx (by norm_num) (by norm_num) (by norm_num)
    (by simp)⟩

/-- Matrix-level corollary of the zero-acceleration discrepancy on the standard witness. -/
theorem metricMatrix_accel_zero_ne_23a_matrix_witness :
    metricMatrix 1 (1 / 2) (1 / 2) 0 (1 / 2) 3 (Real.pi / 2) ≠
      chargedNonKerr23aMatrix 1 (1 / 2) (1 / 2) (1 / 2) 3 (Real.pi / 2) := fun heq ↦
  metricMatrix_accel_zero_ne_23a_witness.2 (congrArg (fun m ↦ m 3 3) heq)

/-! ### 2. Inverse Radial Component and Horizon Equation Discrepancy -/

/-- Literal left-hand side of the source radial horizon equation. -/
def eq24LHS (M a q α ε r θ : ℝ) : ℝ :=
  (radialMetricPoly M a q α r * (1 - α ^ 2 * r ^ 2) +
      a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2) /
    (rhoSq a r θ * conformalFactor α r θ ^ 2)

theorem eq24LHS_def (M a q α ε r θ : ℝ) :
    eq24LHS M a q α ε r θ =
      (radialMetricPoly M a q α r * (1 - α ^ 2 * r ^ 2) +
          a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2) /
        (rhoSq a r θ * conformalFactor α r θ ^ 2) := by rfl

/-- Exact algebraic difference between `eq24LHS` and `metricInvMatrix ... 1 1`. -/
theorem eq24LHS_sub_metricInvMatrix_rr (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hh : 1 + deformFn M a ε r θ ≠ 0) :
    eq24LHS M a q α ε r θ - metricInvMatrix M a q α ε r θ 1 1 =
      ((radialMetricPoly M a q α r * (1 - α ^ 2 * r ^ 2) +
          a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2) * (1 + deformFn M a ε r θ) -
        conformalFactor α r θ ^ 4 * horizonFn M a q α ε r θ) /
        (rhoSq a r θ * conformalFactor α r θ ^ 2 * (1 + deformFn M a ε r θ)) := by
  rw [eq24LHS_def, metricInvMatrix_rr, horizonFn_def]
  field_simp [hρ, hΩ, hh]

/-- General value discrepancy between `eq24LHS` and `metricInvMatrix ... 1 1`. -/
theorem eq24LHS_ne_metricInvMatrix_rr (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hh : 1 + deformFn M a ε r θ ≠ 0)
    (hnum : (radialMetricPoly M a q α r * (1 - α ^ 2 * r ^ 2) +
        a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2) * (1 + deformFn M a ε r θ) -
      conformalFactor α r θ ^ 4 * horizonFn M a q α ε r θ ≠ 0) :
    eq24LHS M a q α ε r θ ≠ metricInvMatrix M a q α ε r θ 1 1 := by
  rw [← sub_ne_zero, eq24LHS_sub_metricInvMatrix_rr M a q α ε r θ hρ hΩ hh]
  exact div_ne_zero hnum (mul_ne_zero (mul_ne_zero hρ (pow_ne_zero 2 hΩ)) hh)

/-- Discrepancy with `(metricMatrix ...)⁻¹ 1 1` on any regular exterior point satisfying the
numerator mismatch condition. -/
theorem eq24LHS_ne_metricMatrix_inv_rr_of_exterior {M a q α ε : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ exteriorDomain M a q α ε)
    (hnum : (radialMetricPoly M a q α (x 1) * (1 - α ^ 2 * (x 1) ^ 2) +
        a ^ 2 * deformFn M a ε (x 1) (x 2) * Real.sin (x 2) ^ 2) *
        (1 + deformFn M a ε (x 1) (x 2)) -
      conformalFactor α (x 1) (x 2) ^ 4 * horizonFn M a q α ε (x 1) (x 2) ≠ 0) :
    eq24LHS M a q α ε (x 1) (x 2) ≠
      (metricMatrix M a q α ε (x 1) (x 2))⁻¹ 1 1 := by
  have hx' := mem_exteriorDomain_iff.mp hx
  have hH : horizonFn M a q α ε (x 1) (x 2) ≠ 0 := by
    rw [horizonFn_def]; exact hx'.2.2.2.2.2.1.ne'
  rw [metricMatrix_inv_rr M a q α ε (x 1) (x 2) hx'.2.1.ne' hx'.1 hx'.2.2.2.1.ne'
    hx'.2.2.2.2.1.ne' hH hx'.2.2.2.2.2.2.2.ne, ← metricInvMatrix_rr]
  exact eq24LHS_ne_metricInvMatrix_rr M a q α ε (x 1) (x 2) hx'.2.1.ne' hx'.1
    hx'.2.2.2.2.1.ne' hnum

/-- General discrepancy in the undeformed accelerating case (`ε = 0`) when `Q ≠ 0` and
`Ω⁴ ≠ 1 - α² r²`. -/
theorem eq24LHS_ne_metricInvMatrix_rr_deform_zero (M a q α r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hQ : radialMetricPoly M a q α r ≠ 0)
    (hfac : conformalFactor α r θ ^ 4 ≠ 1 - α ^ 2 * r ^ 2) :
    eq24LHS M a q α 0 r θ ≠ metricInvMatrix M a q α 0 r θ 1 1 := by
  apply eq24LHS_ne_metricInvMatrix_rr M a q α 0 r θ hρ hΩ (by simp)
  rw [deformFn_zero, horizonFn_deform_zero]
  have hdiff : (radialMetricPoly M a q α r * (1 - α ^ 2 * r ^ 2) + a ^ 2 * 0 * Real.sin θ ^ 2) *
      (1 + 0) - conformalFactor α r θ ^ 4 * radialMetricPoly M a q α r =
      radialMetricPoly M a q α r * ((1 - α ^ 2 * r ^ 2) - conformalFactor α r θ ^ 4) := by ring
  rw [hdiff]
  exact mul_ne_zero hQ (sub_ne_zero.mpr hfac.symm)

/-- General discrepancy in the zero-acceleration deformed case (`α = 0`) away from the horizon. -/
theorem eq24LHS_ne_metricInvMatrix_rr_accel_zero (M a q ε r θ : ℝ)
    (hM : M ≠ 0) (hε : ε ≠ 0) (hr : r ≠ 0)
    (hh : 1 + deformFn M a ε r θ ≠ 0) (hH : horizonFn M a q 0 ε r θ ≠ 0) :
    eq24LHS M a q 0 ε r θ ≠ metricInvMatrix M a q 0 ε r θ 1 1 := by
  have hρ : rhoSq a r θ ≠ 0 := (rhoSq_pos_of_ne_zero hr).ne'
  apply eq24LHS_ne_metricInvMatrix_rr M a q 0 ε r θ hρ (by simp) hh
  have hfac : (radialMetricPoly M a q 0 r * (1 - 0 ^ 2 * r ^ 2) +
      a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2) * (1 + deformFn M a ε r θ) -
      conformalFactor 0 r θ ^ 4 * horizonFn M a q 0 ε r θ =
      deformFn M a ε r θ * horizonFn M a q 0 ε r θ := by
    rw [conformalFactor_zero, horizonFn_def]; ring
  rw [hfac]
  have hdef : deformFn M a ε r θ ≠ 0 := by
    rw [deformFn_def]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hε (pow_ne_zero 3 hM)) hr) (pow_ne_zero 2 hρ)
  exact mul_ne_zero hdef hH

/-- Concrete regular exterior witness `(M = 1, a = 1/2, q = 1/2, α = 1/100, ε = 1/2, r = 3,
θ = π/2)` showing `eq24LHS` disagrees with both `metricInvMatrix 1 1` and
`(metricMatrix ...)⁻¹ 1 1`. -/
theorem eq24LHS_ne_metricMatrix_inv_rr_witness :
    (![0, 3, Real.pi / 2, 0] ∈ exteriorDomain 1 (1 / 2) (1 / 2) (1 / 100) (1 / 2)) ∧
      eq24LHS 1 (1 / 2) (1 / 2) (1 / 100) (1 / 2) 3 (Real.pi / 2) ≠
        metricInvMatrix 1 (1 / 2) (1 / 2) (1 / 100) (1 / 2) 3 (Real.pi / 2) 1 1 ∧
      eq24LHS 1 (1 / 2) (1 / 2) (1 / 100) (1 / 2) 3 (Real.pi / 2) ≠
        (metricMatrix 1 (1 / 2) (1 / 2) (1 / 100) (1 / 2) 3 (Real.pi / 2))⁻¹ 1 1 := by
  have hmem : ![0, 3, Real.pi / 2, 0] ∈ exteriorDomain 1 (1 / 2) (1 / 2) (1 / 100) (1 / 2) := by
    rw [mem_exteriorDomain_iff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      conformalFactor_def, rhoSq_def, polarMetricPoly_def, radialMetricPoly_def,
      deformFn_def, metricMatrix_tt, metricMatrix_tphi, metricMatrix_phiphi]
    norm_num
  refine ⟨hmem, ?_, ?_⟩
  · simp only [eq24LHS_def, metricInvMatrix_rr, horizonFn_def, radialMetricPoly_def,
      deformFn_def, rhoSq_def, conformalFactor_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  · exact eq24LHS_ne_metricMatrix_inv_rr_of_exterior hmem (by
      simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
        radialMetricPoly_def, deformFn_def, rhoSq_def, conformalFactor_def, horizonFn_def]
      norm_num)

/-- General root-set mismatch: on any genuine horizon point with nonzero `α`, `r`, `Q`, `ρ²`,
`Ω`, and `1 + h`, `metricInvMatrix ... 1 1 = 0` while `eq24LHS ≠ 0`. -/
theorem eq24LHS_root_mismatch (M a q α ε r θ : ℝ)
    (hH : horizonFn M a q α ε r θ = 0)
    (hΩ : conformalFactor α r θ ≠ 0) (hρ : rhoSq a r θ ≠ 0)
    (hh : 1 + deformFn M a ε r θ ≠ 0)
    (hα : α ≠ 0) (hr : r ≠ 0) (hQ : radialMetricPoly M a q α r ≠ 0) :
    metricInvMatrix M a q α ε r θ 1 1 = 0 ∧ eq24LHS M a q α ε r θ ≠ 0 := by
  refine ⟨(metricInvMatrix_rr_eq_zero_iff M a q α ε r θ hΩ hρ hh).mpr hH, ?_⟩
  have hah : a ^ 2 * deformFn M a ε r θ * Real.sin θ ^ 2 = -radialMetricPoly M a q α r := by
    rw [horizonFn_def] at hH; linarith
  rw [eq24LHS_def, hah]
  have hnum : radialMetricPoly M a q α r * (1 - α ^ 2 * r ^ 2) +
      -radialMetricPoly M a q α r = -(radialMetricPoly M a q α r * α ^ 2 * r ^ 2) := by ring
  rw [hnum]
  exact div_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hQ (pow_ne_zero 2 hα)) (pow_ne_zero 2 hr)))
    (mul_ne_zero hρ (pow_ne_zero 2 hΩ))

/-- Concrete nonzero black-hole horizon parameter witness `(M = 1, a = 1/2, q = 0, α = 1/10,
ε = -192/25, r = 2, θ = π/2)` where `g^{rr} = 0` (`horizonFn = 0`) while `eq24LHS ≠ 0`. -/
theorem eq24LHS_root_mismatch_witness :
    conformalFactor (1 / 10) 2 (Real.pi / 2) ≠ 0 ∧
      0 < rhoSq (1 / 2) 2 (Real.pi / 2) ∧
      0 < 1 + deformFn 1 (1 / 2) (-192 / 25) 2 (Real.pi / 2) ∧
      horizonFn 1 (1 / 2) 0 (1 / 10) (-192 / 25) 2 (Real.pi / 2) = 0 ∧
      metricInvMatrix 1 (1 / 2) 0 (1 / 10) (-192 / 25) 2 (Real.pi / 2) 1 1 = 0 ∧
      eq24LHS 1 (1 / 2) 0 (1 / 10) (-192 / 25) 2 (Real.pi / 2) ≠ 0 := by
  have hΩ : conformalFactor (1 / 10) 2 (Real.pi / 2) ≠ 0 := by
    rw [conformalFactor_def, Real.cos_pi_div_two]; norm_num
  have hρ : 0 < rhoSq (1 / 2) 2 (Real.pi / 2) := by
    rw [rhoSq_def, Real.cos_pi_div_two]; norm_num
  have h1h : 0 < 1 + deformFn 1 (1 / 2) (-192 / 25) 2 (Real.pi / 2) := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]; norm_num
  have hH : horizonFn 1 (1 / 2) 0 (1 / 10) (-192 / 25) 2 (Real.pi / 2) = 0 := by
    rw [horizonFn_def, radialMetricPoly_def, deformFn_def, rhoSq_def,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have hQ : radialMetricPoly 1 (1 / 2) 0 (1 / 10) 2 ≠ 0 := by
    rw [radialMetricPoly_def]; norm_num
  have hmis := eq24LHS_root_mismatch 1 (1 / 2) 0 (1 / 10) (-192 / 25) 2 (Real.pi / 2)
    hH hΩ hρ.ne' h1h.ne' (by norm_num) (by norm_num) hQ
  exact ⟨hΩ, hρ, h1h, hH, hmis.1, hmis.2⟩

/-- Literal left-hand side of source Eq. (`2.4a`), which drops the doubled `(1 - α² r²)` factor
from `eq24LHS` while retaining the inverted `Ω² / (1 + h)` prefactor. -/
def eq24aLHS (M a q α ε r θ : ℝ) : ℝ :=
  horizonFn M a q α ε r θ / (rhoSq a r θ * conformalFactor α r θ ^ 2)

theorem eq24aLHS_def (M a q α ε r θ : ℝ) :
    eq24aLHS M a q α ε r θ =
      horizonFn M a q α ε r θ / (rhoSq a r θ * conformalFactor α r θ ^ 2) := by rfl

/-- Away from `ρ² = 0` and `Ω = 0`, `eq24aLHS` vanishes iff `horizonFn = 0`. -/
theorem eq24aLHS_eq_zero_iff (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0) :
    eq24aLHS M a q α ε r θ = 0 ↔ horizonFn M a q α ε r θ = 0 := by
  rw [eq24aLHS_def, div_eq_zero_iff]
  simp [mul_ne_zero hρ (pow_ne_zero 2 hΩ)]

/-- Exact algebraic difference between `eq24aLHS` and `metricInvMatrix ... 1 1`. -/
theorem eq24aLHS_sub_metricInvMatrix_rr (M a q α ε r θ : ℝ)
    (hρ : rhoSq a r θ ≠ 0) (hΩ : conformalFactor α r θ ≠ 0)
    (hh : 1 + deformFn M a ε r θ ≠ 0) :
    eq24aLHS M a q α ε r θ - metricInvMatrix M a q α ε r θ 1 1 =
      horizonFn M a q α ε r θ * (1 + deformFn M a ε r θ - conformalFactor α r θ ^ 4) /
        (rhoSq a r θ * conformalFactor α r θ ^ 2 * (1 + deformFn M a ε r θ)) := by
  rw [eq24aLHS_def, metricInvMatrix_rr]
  field_simp [hρ, hΩ, hh]

/-- Off the horizon (`horizonFn ≠ 0`), `eq24aLHS` differs from `(metricMatrix ...)⁻¹ 1 1`
whenever `1 + h ≠ Ω⁴`. -/
theorem eq24aLHS_ne_metricMatrix_inv_rr_of_exterior {M a q α ε : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ exteriorDomain M a q α ε)
    (hfac : 1 + deformFn M a ε (x 1) (x 2) ≠ conformalFactor α (x 1) (x 2) ^ 4) :
    eq24aLHS M a q α ε (x 1) (x 2) ≠
      (metricMatrix M a q α ε (x 1) (x 2))⁻¹ 1 1 := by
  have hx' := mem_exteriorDomain_iff.mp hx
  have hH : horizonFn M a q α ε (x 1) (x 2) ≠ 0 := by
    rw [horizonFn_def]; exact hx'.2.2.2.2.2.1.ne'
  rw [metricMatrix_inv_rr M a q α ε (x 1) (x 2) hx'.2.1.ne' hx'.1 hx'.2.2.2.1.ne'
    hx'.2.2.2.2.1.ne' hH hx'.2.2.2.2.2.2.2.ne, ← metricInvMatrix_rr, ← sub_ne_zero,
    eq24aLHS_sub_metricInvMatrix_rr M a q α ε (x 1) (x 2) hx'.2.1.ne' hx'.1
      hx'.2.2.2.2.1.ne']
  exact div_ne_zero (mul_ne_zero hH (sub_ne_zero.mpr hfac))
    (mul_ne_zero (mul_ne_zero hx'.2.1.ne' (pow_ne_zero 2 hx'.1)) hx'.2.2.2.2.1.ne')

/-- Concrete regular exterior witness showing `eq24aLHS` disagrees with `(metricMatrix ...)⁻¹ 1 1`.
-/
theorem eq24aLHS_ne_metricMatrix_inv_rr_witness :
    (![0, 3, Real.pi / 2, 0] ∈ exteriorDomain 1 (1 / 2) (1 / 2) (1 / 100) (1 / 2)) ∧
      eq24aLHS 1 (1 / 2) (1 / 2) (1 / 100) (1 / 2) 3 (Real.pi / 2) ≠
        (metricMatrix 1 (1 / 2) (1 / 2) (1 / 100) (1 / 2) 3 (Real.pi / 2))⁻¹ 1 1 := by
  have hmem := eq24LHS_ne_metricMatrix_inv_rr_witness.1
  refine ⟨hmem, eq24aLHS_ne_metricMatrix_inv_rr_of_exterior hmem ?_⟩
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    deformFn_def, rhoSq_def, conformalFactor_def]
  norm_num

/-! ### 3. $t$-$r$ Sector Surface-Gravity Weight Discrepancy -/

/-- Source `t-r` weight `W(r, θ)` (`ThermoAccNkerr_v10.tex:382`) placing `\sin^2\theta` outside
`[Q - a^2 P]`. -/
def trSectorWSource382 (M a q α ε r θ : ℝ) : ℝ :=
  Real.sqrt
      (horizonFn M a q α ε r θ *
        |(radialMetricPoly M a q α r - a ^ 2 * polarMetricPoly M a q α θ) *
          Real.sin θ ^ 2|) /
    rhoSq a r θ

theorem trSectorWSource382_def (M a q α ε r θ : ℝ) :
    trSectorWSource382 M a q α ε r θ =
      Real.sqrt
          (horizonFn M a q α ε r θ *
            |(radialMetricPoly M a q α r - a ^ 2 * polarMetricPoly M a q α θ) *
              Real.sin θ ^ 2|) /
        rhoSq a r θ := by rfl

/-- General non-equatorial discrepancy between `trSectorWSource382` and `trSectorW`. -/
theorem trSectorWSource382_ne_trSectorW (M a q α ε r θ : ℝ)
    (hH : 0 < horizonFn M a q α ε r θ) (hρ : rhoSq a r θ ≠ 0)
    (hQ : radialMetricPoly M a q α r ≠ 0) (hc : Real.cos θ ≠ 0)
    (hsum : radialMetricPoly M a q α r * (1 + Real.sin θ ^ 2) ≠
      2 * a ^ 2 * polarMetricPoly M a q α θ * Real.sin θ ^ 2) :
    trSectorWSource382 M a q α ε r θ ≠ trSectorW M a q α ε r θ := by
  rw [trSectorWSource382_def, trSectorW_def, ne_eq, div_left_inj₀ hρ]
  intro heq
  have hsq : horizonFn M a q α ε r θ *
      |(radialMetricPoly M a q α r - a ^ 2 * polarMetricPoly M a q α θ) * Real.sin θ ^ 2| =
      horizonFn M a q α ε r θ * |redshiftFn M a q α r θ| := by
    have h1 := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (mul_nonneg hH.le (abs_nonneg _)),
      Real.sq_sqrt (mul_nonneg hH.le (abs_nonneg _))] at h1
    exact h1
  have habs : |(radialMetricPoly M a q α r - a ^ 2 * polarMetricPoly M a q α θ) *
      Real.sin θ ^ 2| = |redshiftFn M a q α r θ| :=
    mul_left_cancel₀ hH.ne' hsq
  rcases abs_eq_abs.mp habs with h_eq | h_neg
  · have hdiff : radialMetricPoly M a q α r * Real.cos θ ^ 2 = 0 := by
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      rw [redshiftFn_def] at h_eq
      linear_combination -h_eq + radialMetricPoly M a q α r * hsc
    rcases mul_eq_zero.mp hdiff with hq0 | hc2
    · exact hQ hq0
    · exact hc (sq_eq_zero_iff.mp hc2)
  · apply hsum
    rw [redshiftFn_def] at h_neg
    linear_combination h_neg

/-- Non-equatorial exterior witness (`θ = π/3`) showing `trSectorWSource382 ≠ trSectorW`. -/
theorem trSectorWSource382_ne_trSectorW_witness :
    (![0, 3, Real.pi / 3, 0] ∈ exteriorDomain 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2)) ∧
      trSectorWSource382 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) ≠
        trSectorW 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) := by
  have h1 : (![0, 3, Real.pi / 3, 0] : Fin 4 → ℝ) 1 = 3 := rfl
  have h2 : (![0, 3, Real.pi / 3, 0] : Fin 4 → ℝ) 2 = Real.pi / 3 := rfl
  have hmem : ![0, 3, Real.pi / 3, 0] ∈ exteriorDomain 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) := by
    rw [mem_exteriorDomain_iff, h1, h2]
    simp only [conformalFactor_def, rhoSq_def, polarMetricPoly_def, radialMetricPoly_def,
      deformFn_def, metricMatrix_tt, metricMatrix_tphi, metricMatrix_phiphi]
    rw [Real.cos_pi_div_three, sin_pi_div_three_sq]
    norm_num
  have hc := mem_exteriorDomain_iff.mp hmem
  rw [h1, h2] at hc
  have hH : 0 < horizonFn 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) := by
    rw [horizonFn_def]; exact hc.2.2.2.2.2.1
  refine ⟨hmem, trSectorWSource382_ne_trSectorW 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3)
      hH hc.2.1.ne' ?_ ?_ ?_⟩
  · rw [radialMetricPoly_def]; norm_num
  · rw [Real.cos_pi_div_three]; norm_num
  · rw [radialMetricPoly_def, polarMetricPoly_def, Real.cos_pi_div_three, sin_pi_div_three_sq]
    norm_num

private lemma continuous_rhoSq_err (a θ : ℝ) : Continuous (fun r ↦ rhoSq a r θ) := by
  have : (fun r ↦ rhoSq a r θ) = fun r ↦ r ^ 2 + a ^ 2 * Real.cos θ ^ 2 := by
    ext r; rw [rhoSq_def]
  rw [this]; fun_prop

private lemma continuous_conformalFactor_err (α θ : ℝ) :
    Continuous (fun r ↦ conformalFactor α r θ) := by
  have : (fun r ↦ conformalFactor α r θ) = fun r ↦ 1 - α * r * Real.cos θ := by
    ext r; rw [conformalFactor_def]
  rw [this]; fun_prop

private lemma continuousAt_deformFn_err {M a ε rp θ : ℝ} (hρ : rhoSq a rp θ ≠ 0) :
    ContinuousAt (fun r ↦ deformFn M a ε r θ) rp := by
  have hf : (fun r ↦ deformFn M a ε r θ) = fun r ↦ ε * M ^ 3 * r / rhoSq a r θ ^ 2 := by
    ext r; rw [deformFn_def]
  rw [hf]
  exact (continuous_const.mul continuous_id).continuousAt.div
    ((continuous_rhoSq_err a θ).continuousAt.pow 2) (pow_ne_zero 2 hρ)

private lemma hasDerivAt_radialPoly_err (M a q α r : ℝ) :
    HasDerivAt (fun s ↦ radialMetricPoly M a q α s)
      ((1 - α ^ 2 * r ^ 2) * (2 * r - 2 * M) -
        2 * α ^ 2 * r * (a ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r)) r := by
  have hf : (fun s ↦ radialMetricPoly M a q α s) =
      fun s ↦ (a ^ 2 + q ^ 2 - 2 * M * s + s ^ 2) * (1 - α ^ 2 * s ^ 2) := by
    ext s; rw [radialMetricPoly_def]
  rw [hf]
  have h0 : HasDerivAt (fun s ↦ (2 * M) * s) (2 * M) r := by
    simpa using (hasDerivAt_id r).const_mul (2 * M)
  have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun s ↦ a ^ 2 + q ^ 2 - 2 * M * s + s ^ 2) (2 * r - 2 * M) r :=
    (((hasDerivAt_const r (a ^ 2 + q ^ 2)).fun_sub h0).fun_add hp).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s ↦ 1 - α ^ 2 * s ^ 2) (-(2 * α ^ 2 * r)) r :=
    ((hasDerivAt_const r 1).fun_sub (hp.const_mul (α ^ 2))).congr_deriv (by ring)
  exact (h1.fun_mul h2).congr_deriv (by ring)

/-- Horizon limit of `trSectorPrefactor * deriv trSectorWSource382` equals
`Real.sqrt (|(Q - a^2 P) sin^2 θ| / |redshiftFn|) * surfaceGravity`, which disagrees with
`surfaceGravity` whenever `|(Q - a^2 P) sin^2 θ| ≠ |redshiftFn|` and `surfaceGravity ≠ 0`. -/
theorem tendsto_trSectorPrefactor_mul_deriv_trSectorWSource382 {M a q α ε rp θ : ℝ}
    (hH0 : horizonFn M a q α ε rp θ = 0) (hR0 : redshiftFn M a q α rp θ ≠ 0)
    (hA0 : (radialMetricPoly M a q α rp - a ^ 2 * polarMetricPoly M a q α θ) *
      Real.sin θ ^ 2 ≠ 0)
    (h1h0 : 1 + deformFn M a ε rp θ ≠ 0) (hρ0 : rhoSq a rp θ ≠ 0)
    (hH' : 0 < horizonFnDeriv M a q α ε rp θ) :
    Filter.Tendsto
      (fun r ↦ trSectorPrefactor M a q α ε r θ *
        deriv (fun s ↦ trSectorWSource382 M a q α ε s θ) r)
      (nhdsWithin rp (Set.Ioi rp))
      (nhds (Real.sqrt
        (|(radialMetricPoly M a q α rp - a ^ 2 * polarMetricPoly M a q α θ) * Real.sin θ ^ 2| /
          |redshiftFn M a q α rp θ|) * surfaceGravity M a q α ε rp θ)) := by
  let A : ℝ → ℝ := fun r ↦
    (radialMetricPoly M a q α r - a ^ 2 * polarMetricPoly M a q α θ) * Real.sin θ ^ 2
  let R : ℝ → ℝ := fun r ↦ redshiftFn M a q α r θ
  let c : ℝ := if 0 < A rp / R rp then 1 else -1
  let scale : ℝ → ℝ := fun r ↦ Real.sqrt (c * (A r / R r))
  have hQ'_c : Continuous (fun r ↦ (1 - α ^ 2 * r ^ 2) * (2 * r - 2 * M) -
      2 * α ^ 2 * r * (a ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r)) := by fun_prop
  have hA_cont : Continuous A := by
    have : A = fun r ↦ ((a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2) * (1 - α ^ 2 * r ^ 2) -
        a ^ 2 * polarMetricPoly M a q α θ) * Real.sin θ ^ 2 := by
      ext r; dsimp [A]; rw [radialMetricPoly_def]
    rw [this]; fun_prop
  have hR_cont : Continuous R := by
    have : R = fun r ↦ (a ^ 2 + q ^ 2 - 2 * M * r + r ^ 2) * (1 - α ^ 2 * r ^ 2) -
        a ^ 2 * polarMetricPoly M a q α θ * Real.sin θ ^ 2 := by
      ext r; dsimp [R]; rw [redshiftFn_def, radialMetricPoly_def]
    rw [this]; fun_prop
  have hc_pos0 : 0 < c * (A rp / R rp) := by
    have hdiv0 : A rp / R rp ≠ 0 := div_ne_zero hA0 hR0
    dsimp [c]
    split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) hdiv0]
  have hc_cont : ContinuousAt (fun r ↦ c * (A r / R r)) rp :=
    continuousAt_const.mul (hA_cont.continuousAt.div hR_cont.continuousAt hR0)
  have hscale_abs : ∀ r : ℝ, 0 < c * (A r / R r) → R r ≠ 0 →
      scale r = Real.sqrt (|A r| / |R r|) := by
    intro r hpos hRr
    have hratio : |A r| / |R r| = c * (A r / R r) := by
      rw [← abs_div]
      dsimp [c] at hpos ⊢
      split_ifs at hpos ⊢
      · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
      · rw [neg_one_mul] at hpos ⊢; exact abs_of_neg (neg_pos.mp hpos)
    dsimp [scale]; rw [hratio]
  have hev_reg : ∀ᶠ r in nhdsWithin rp (Set.Ioi rp),
      0 < horizonFn M a q α ε r θ ∧ R r ≠ 0 ∧ 0 < c * (A r / R r) ∧
        1 + deformFn M a ε r θ ≠ 0 ∧ rhoSq a r θ ≠ 0 := by
    have h1 : ∀ᶠ r in nhdsWithin rp (Set.Ioi rp), rhoSq a r θ ≠ 0 :=
      ((continuous_rhoSq_err a θ).continuousAt.eventually_ne hρ0).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ r in nhdsWithin rp (Set.Ioi rp), R r ≠ 0 :=
      (hR_cont.continuousAt.eventually_ne hR0).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ r in nhdsWithin rp (Set.Ioi rp), 0 < c * (A r / R r) :=
      (hc_cont.eventually (eventually_gt_nhds hc_pos0)).filter_mono nhdsWithin_le_nhds
    have h4 : ∀ᶠ r in nhdsWithin rp (Set.Ioi rp), 1 + deformFn M a ε r θ ≠ 0 :=
      ((continuousAt_const.add (continuousAt_deformFn_err hρ0)).eventually_ne
        h1h0).filter_mono nhdsWithin_le_nhds
    have hslope := ((hasDerivAt_iff_tendsto_slope_left_right.mp
      (hasDerivAt_horizonFn (M := M) (q := q) (α := α) (ε := ε) hρ0)).2).eventually
      (eventually_gt_nhds hH')
    have h0 : ∀ᶠ r in nhdsWithin rp (Set.Ioi rp), 0 < horizonFn M a q α ε r θ := by
      filter_upwards [hslope, eventually_mem_nhdsWithin] with r hr hrgt
      have hsub : 0 < r - rp := sub_pos.mpr hrgt
      rw [slope_def_field, hH0, sub_zero] at hr
      have hmul := mul_pos hr hsub
      rwa [div_mul_cancel₀ _ hsub.ne'] at hmul
    filter_upwards [h0, h2, h3, h4, h1] with r a0 a2 a3 a4 a1
    exact ⟨a0, a2, a3, a4, a1⟩
  have hev_nhds := (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr hev_reg
  let AD : ℝ → ℝ := fun r ↦
    ((1 - α ^ 2 * r ^ 2) * (2 * r - 2 * M) -
      2 * α ^ 2 * r * (a ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r)) * Real.sin θ ^ 2
  let RD : ℝ → ℝ := fun r ↦
    (1 - α ^ 2 * r ^ 2) * (2 * r - 2 * M) -
      2 * α ^ 2 * r * (a ^ 2 + q ^ 2 + r ^ 2 - 2 * M * r)
  let scaleDeriv : ℝ → ℝ := fun r ↦
    c * ((AD r * R r - A r * RD r) / R r ^ 2) / (2 * scale r)
  have hscale_deriv : ∀ r : ℝ, R r ≠ 0 → 0 < c * (A r / R r) →
      HasDerivAt scale (scaleDeriv r) r := by
    intro r hRr hpos
    have hAd : HasDerivAt A (AD r) r := by
      have hA_eq : A = fun s ↦ (radialMetricPoly M a q α s -
          a ^ 2 * polarMetricPoly M a q α θ) * Real.sin θ ^ 2 := rfl
      rw [hA_eq]
      simpa only [sub_zero] using ((hasDerivAt_radialPoly_err M a q α r).fun_sub
        (hasDerivAt_const r (a ^ 2 * polarMetricPoly M a q α θ))).mul_const (Real.sin θ ^ 2)
    have hRd : HasDerivAt R (RD r) r := by
      have : R = fun s ↦ radialMetricPoly M a q α s -
          a ^ 2 * polarMetricPoly M a q α θ * Real.sin θ ^ 2 := by
        ext s; dsimp [R]; rw [redshiftFn_def]
      rw [this]
      simpa only [sub_zero] using (hasDerivAt_radialPoly_err M a q α r).fun_sub
        (hasDerivAt_const r (a ^ 2 * polarMetricPoly M a q α θ * Real.sin θ ^ 2))
    have hquot : HasDerivAt (fun s ↦ c * (A s / R s))
        (c * ((AD r * R r - A r * RD r) / R r ^ 2)) r :=
      (hAd.div hRd hRr).const_mul c
    exact ((Real.hasDerivAt_sqrt hpos.ne').comp r hquot).congr_deriv
      (by dsimp [scaleDeriv, scale]; ring)
  have hW_id : ∀ r : ℝ, 0 < horizonFn M a q α ε r θ → R r ≠ 0 → 0 < c * (A r / R r) →
      trSectorWSource382 M a q α ε r θ = scale r * trSectorW M a q α ε r θ := by
    intro r hH hRr hpos
    rw [hscale_abs r hpos hRr, trSectorWSource382_def, trSectorW_def, mul_div_assoc',
      ← Real.sqrt_mul (div_nonneg (abs_nonneg _) (abs_nonneg _))]
    have habs_eq : |A r| / |R r| * (horizonFn M a q α ε r θ * |R r|) =
        horizonFn M a q α ε r θ * |A r| := by
      have hRabs : |R r| ≠ 0 := abs_ne_zero.mpr hRr
      field_simp [hRabs]
    rw [habs_eq]
  have hW_deriv : ∀ᶠ r in nhdsWithin rp (Set.Ioi rp),
      deriv (fun s ↦ trSectorWSource382 M a q α ε s θ) r =
        scaleDeriv r * trSectorW M a q α ε r θ +
          scale r * deriv (fun s ↦ trSectorW M a q α ε s θ) r := by
    filter_upwards [hev_reg, hev_nhds] with r ⟨hH, hRr, hpos, _, hρ⟩ hr
    have hloc : (fun s ↦ trSectorWSource382 M a q α ε s θ) =ᶠ[nhds r]
        fun s ↦ scale s * trSectorW M a q α ε s θ := by
      filter_upwards [hr] with s ⟨hsH, hsR, hspos, _, _⟩
      exact hW_id s hsH hsR hspos
    have hdW := hasDerivAt_trSectorW (M := M) (q := q) (α := α) (ε := ε) ⟨hH, hRr, hρ⟩
    rw [hloc.deriv_eq, ((hscale_deriv r hRr hpos).fun_mul hdW).deriv, hdW.deriv]
  have h_decomp : (fun r ↦ trSectorPrefactor M a q α ε r θ *
      deriv (fun s ↦ trSectorWSource382 M a q α ε s θ) r) =ᶠ[nhdsWithin rp (Set.Ioi rp)]
      fun r ↦ (trSectorPrefactor M a q α ε r θ * trSectorW M a q α ε r θ) * scaleDeriv r +
        scale r * (trSectorPrefactor M a q α ε r θ *
          deriv (fun s ↦ trSectorW M a q α ε s θ) r) := by
    filter_upwards [hW_deriv] with r hw
    rw [hw]; ring
  have hpreW_eq : (fun r ↦ trSectorPrefactor M a q α ε r θ * trSectorW M a q α ε r θ)
      =ᶠ[nhdsWithin rp (Set.Ioi rp)]
      fun r ↦ conformalFactor α r θ ^ 2 * horizonFn M a q α ε r θ /
        ((1 + deformFn M a ε r θ) * rhoSq a r θ) := by
    filter_upwards [hev_reg] with r ⟨hH, hRr, _, h1h, hρ⟩
    rw [trSectorPrefactor_def, trSectorW_def, Real.sqrt_mul hH.le]
    have hsR : Real.sqrt |R r| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hRr)).ne'
    have hRdef : redshiftFn M a q α r θ = R r := rfl
    rw [hRdef]
    field_simp [h1h, hρ, hsR]
    rw [Real.sq_sqrt hH.le]
  have h_lim_preW : Filter.Tendsto
      (fun r ↦ trSectorPrefactor M a q α ε r θ * trSectorW M a q α ε r θ)
      (nhdsWithin rp (Set.Ioi rp)) (nhds 0) := by
    have hc_H := (hasDerivAt_horizonFn (M := M) (q := q) (α := α) (ε := ε) hρ0).continuousAt
    have hc_den : ContinuousAt (fun r ↦ (1 + deformFn M a ε r θ) * rhoSq a r θ) rp :=
      (continuousAt_const.add (continuousAt_deformFn_err hρ0)).mul
        (continuous_rhoSq_err a θ).continuousAt
    have hc_q := (((continuous_conformalFactor_err α θ).continuousAt.pow 2).mul hc_H).div
      hc_den (mul_ne_zero h1h0 hρ0)
    have hval0 : conformalFactor α rp θ ^ 2 * horizonFn M a q α ε rp θ /
        ((1 + deformFn M a ε rp θ) * rhoSq a rp θ) = 0 := by
      rw [hH0, mul_zero, zero_div]
    rw [← hval0]
    exact (hc_q.tendsto.mono_left nhdsWithin_le_nhds).congr' hpreW_eq.symm
  have h_lim_sd :
      Filter.Tendsto scaleDeriv (nhdsWithin rp (Set.Ioi rp)) (nhds (scaleDeriv rp)) := by
    have hAD : Continuous AD := by dsimp [AD]; fun_prop
    have hRD : Continuous RD := by dsimp [RD]; fun_prop
    have hsc_c : ContinuousAt scale rp := (Real.continuous_sqrt.continuousAt).comp hc_cont
    have hsc_ne : 2 * scale rp ≠ 0 := by
      dsimp [scale]; exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hc_pos0).ne'
    have hsd_c : ContinuousAt scaleDeriv rp := by
      dsimp [scaleDeriv]
      exact (continuousAt_const.mul
        (((hAD.continuousAt.mul hR_cont.continuousAt).sub
          (hA_cont.continuousAt.mul hRD.continuousAt)).div
          (hR_cont.continuousAt.pow 2) (pow_ne_zero 2 hR0))).div
        (continuousAt_const.mul hsc_c) hsc_ne
    exact hsd_c.tendsto.mono_left nhdsWithin_le_nhds
  have h_lim_scale : Filter.Tendsto scale (nhdsWithin rp (Set.Ioi rp))
      (nhds (Real.sqrt (|A rp| / |R rp|))) := by
    rw [← hscale_abs rp hc_pos0 hR0]
    exact ((Real.continuous_sqrt.continuousAt.comp hc_cont).tendsto.mono_left nhdsWithin_le_nhds)
  have h_lim_main := tendsto_trSectorPrefactor_mul_deriv_trSectorW hH0 hR0 h1h0 hρ0 hH'
  have h_sum := ((h_lim_preW.mul h_lim_sd).add (h_lim_scale.mul h_lim_main)).congr' h_decomp.symm
  simpa only [zero_mul, zero_add] using h_sum

/-- Existence of a physical non-equatorial horizon (`M = 1, a = 1/2, q = 0, α = 0, ε = 1/2,
θ = π/3`) where the horizon limit of `trSectorPrefactor * deriv trSectorWSource382` is strictly
less than (and hence unequal to) the exact surface gravity `surfaceGravity`. -/
theorem exists_horizon_tendsto_trSectorWSource382_ne_surfaceGravity :
    ∃ rp ∈ Set.Ioo (9 / 5 : ℝ) 2,
      horizonFn 1 (1 / 2) 0 0 (1 / 2) rp (Real.pi / 3) = 0 ∧
      0 < surfaceGravity 1 (1 / 2) 0 0 (1 / 2) rp (Real.pi / 3) ∧
      Filter.Tendsto
        (fun r ↦ trSectorPrefactor 1 (1 / 2) 0 0 (1 / 2) r (Real.pi / 3) *
          deriv (fun s ↦ trSectorWSource382 1 (1 / 2) 0 0 (1 / 2) s (Real.pi / 3)) r)
        (nhdsWithin rp (Set.Ioi rp))
        (nhds (Real.sqrt
          (|(radialMetricPoly 1 (1 / 2) 0 0 rp -
              (1 / 2 : ℝ) ^ 2 * polarMetricPoly 1 (1 / 2) 0 0 (Real.pi / 3)) *
              Real.sin (Real.pi / 3) ^ 2| /
            |redshiftFn 1 (1 / 2) 0 0 rp (Real.pi / 3)|) *
          surfaceGravity 1 (1 / 2) 0 0 (1 / 2) rp (Real.pi / 3))) ∧
      Real.sqrt
        (|(radialMetricPoly 1 (1 / 2) 0 0 rp -
            (1 / 2 : ℝ) ^ 2 * polarMetricPoly 1 (1 / 2) 0 0 (Real.pi / 3)) *
            Real.sin (Real.pi / 3) ^ 2| /
          |redshiftFn 1 (1 / 2) 0 0 rp (Real.pi / 3)|) *
        surfaceGravity 1 (1 / 2) 0 0 (1 / 2) rp (Real.pi / 3) <
        surfaceGravity 1 (1 / 2) 0 0 (1 / 2) rp (Real.pi / 3) := by
  have hcont : ContinuousOn (fun r ↦ horizonFn 1 (1 / 2) 0 0 (1 / 2) r (Real.pi / 3))
      (Set.Icc (9 / 5) 2) := fun r hr ↦
    (hasDerivAt_horizonFn (M := 1) (q := 0) (α := 0) (ε := 1 / 2)
      (rhoSq_pos_of_ne_zero (by linarith [hr.1])).ne').continuousAt.continuousWithinAt
  have hlo : horizonFn 1 (1 / 2) 0 0 (1 / 2) (9 / 5) (Real.pi / 3) < 0 := by
    rw [horizonFn_def, radialMetricPoly_def, deformFn_def, rhoSq_def,
      Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num
  have hhi : 0 < horizonFn 1 (1 / 2) 0 0 (1 / 2) 2 (Real.pi / 3) := by
    rw [horizonFn_def, radialMetricPoly_def, deformFn_def, rhoSq_def,
      Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num
  obtain ⟨rp, hrpIcc, hH0⟩ := intermediate_value_Icc (by norm_num : (9 / 5 : ℝ) ≤ 2) hcont
    ⟨hlo.le, hhi.le⟩
  have hrp : rp ∈ Set.Ioo (9 / 5 : ℝ) 2 := ⟨lt_of_le_of_ne hrpIcc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hrpIcc.2 (by rintro rfl; linarith)⟩
  have hrp_pos : 0 < rp := by linarith [hrp.1]
  have hρ_lb : 3 < rhoSq (1 / 2) rp (Real.pi / 3) := by
    rw [rhoSq_def, Real.cos_pi_div_three]; nlinarith [hrp.1]
  have hρ0 : rhoSq (1 / 2) rp (Real.pi / 3) ≠ 0 := by linarith
  have h1h : 0 < 1 + deformFn 1 (1 / 2) (1 / 2) rp (Real.pi / 3) := by
    rw [deformFn_def]; positivity
  have hQ_neg : radialMetricPoly 1 (1 / 2) 0 0 rp < 0 := by
    have hdef : 0 < (1 / 2 : ℝ) ^ 2 * deformFn 1 (1 / 2) (1 / 2) rp (Real.pi / 3) *
        Real.sin (Real.pi / 3) ^ 2 := by
      rw [deformFn_def, sin_pi_div_three_sq]; positivity
    dsimp only at hH0
    rw [horizonFn_def] at hH0; linarith
  have hP : polarMetricPoly 1 (1 / 2) 0 0 (Real.pi / 3) = 1 := by
    rw [polarMetricPoly_def]; ring
  have hA_neg : (radialMetricPoly 1 (1 / 2) 0 0 rp -
      (1 / 2 : ℝ) ^ 2 * polarMetricPoly 1 (1 / 2) 0 0 (Real.pi / 3)) *
      Real.sin (Real.pi / 3) ^ 2 < 0 := by
    rw [hP, sin_pi_div_three_sq]; linarith
  have hR_neg : redshiftFn 1 (1 / 2) 0 0 rp (Real.pi / 3) < 0 := by
    rw [redshiftFn_def, hP, sin_pi_div_three_sq]; linarith
  have hH' : 0 < horizonFnDeriv 1 (1 / 2) 0 0 (1 / 2) rp (Real.pi / 3) := by
    rw [horizonFnDeriv_def, radialMetricPolyDeriv_def, rhoSq_def,
      Real.cos_pi_div_three, sin_pi_div_three_sq]
    set u := rp ^ 2 + (1 / 2 : ℝ) ^ 2 * (1 / 2) ^ 2
    have hu_lb : 3 < u := by dsimp [u]; nlinarith [hrp.1]
    have hterm : -1 / 3 ≤ 1 / u ^ 2 - 4 * rp ^ 2 / u ^ 3 := by
      have hu2 : 9 < u ^ 2 := by nlinarith
      have hr2_ub : rp ^ 2 ≤ u := by dsimp [u]; linarith
      have h1 : -3 / u ^ 2 ≤ -3 * rp ^ 2 / u ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg u]
      have h2 : -3 * rp ^ 2 / u ^ 3 ≤ (1 * u - 4 * rp ^ 2) / u ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      have h3 : 1 / u ^ 2 - 4 * rp ^ 2 / u ^ 3 = (1 * u - 4 * rp ^ 2) / u ^ 3 := by
        field_simp [show u ≠ 0 by linarith]
      have h4 : -1 / 3 ≤ -3 / u ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
    have hmul : -(1 / 16 : ℝ) ≤
        (1 / 2 : ℝ) ^ 2 * (1 / 2) * 1 ^ 3 * (3 / 4) * (1 / u ^ 2 - 4 * rp ^ 2 / u ^ 3) := by
      nlinarith
    linarith [hrp.1]
  have hkap : 0 < surfaceGravity 1 (1 / 2) 0 0 (1 / 2) rp (Real.pi / 3) := by
    rw [surfaceGravity_def, conformalFactor_zero, one_pow]
    exact mul_pos (div_pos one_pos (mul_pos (mul_pos two_pos h1h) (by linarith))) hH'
  have hscale_lt : Real.sqrt
      (|(radialMetricPoly 1 (1 / 2) 0 0 rp -
          (1 / 2 : ℝ) ^ 2 * polarMetricPoly 1 (1 / 2) 0 0 (Real.pi / 3)) *
          Real.sin (Real.pi / 3) ^ 2| /
        |redshiftFn 1 (1 / 2) 0 0 rp (Real.pi / 3)|) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, abs_of_neg hA_neg, abs_of_neg hR_neg,
      div_lt_one (neg_pos.mpr hR_neg)]
    rw [redshiftFn_def, hP, sin_pi_div_three_sq]
    linarith
  refine ⟨rp, hrp, hH0, hkap,
    tendsto_trSectorPrefactor_mul_deriv_trSectorWSource382 hH0 hR_neg.ne hA_neg.ne h1h.ne' hρ0 hH',
    ?_⟩
  exact mul_lt_of_lt_one_left hkap hscale_lt

/-! ### 4. Factored-Out Polar Polynomial in Angular Velocity and Horizon Area -/

/-- Literal source expression for horizon angular velocity with factored-out `P`. -/
def omegaSource43 (M a q α ε rp θ : ℝ) : ℝ :=
  let P := polarMetricPoly M a q α θ
  let Q := radialMetricPoly M a q α rp
  let h1 := 1 + deformFn M a ε rp θ
  a * P * (rp ^ 2 + a ^ 2 - Q) * h1 /
    (P * (rp ^ 2 + a ^ 2) ^ 2 - Q * a ^ 2 * Real.sin θ ^ 2 * h1)

theorem omegaSource43_def (M a q α ε rp θ : ℝ) :
    omegaSource43 M a q α ε rp θ =
      a * polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2 - radialMetricPoly M a q α rp) *
          (1 + deformFn M a ε rp θ) /
        (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
          radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
            (1 + deformFn M a ε rp θ)) := by rfl

/-- Exact equality of `omegaSource43` at `q = 0` with the uncharged source formula. -/
theorem omegaSource43_charge_zero_eq (M a α ε rp θ : ℝ) :
    omegaSource43 M a 0 α ε rp θ =
      a * (1 - 2 * α * M * Real.cos θ + α ^ 2 * a ^ 2 * Real.cos θ ^ 2) *
          (rp ^ 2 + a ^ 2 - (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2)) *
          (1 + deformFn M a ε rp θ) /
        ((1 - 2 * α * M * Real.cos θ + α ^ 2 * a ^ 2 * Real.cos θ ^ 2) *
            (rp ^ 2 + a ^ 2) ^ 2 -
          (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2) *
            a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ)) := by
  rw [omegaSource43_def, polarMetricPoly_def, radialMetricPoly_def]; ring

/-- Literal source expression for horizon area with factored-out `P`. -/
def areaSource418 (M a q α ε rp θ : ℝ) : ℝ :=
  let P := polarMetricPoly M a q α θ
  let Q := radialMetricPoly M a q α rp
  let h1 := 1 + deformFn M a ε rp θ
  4 * Real.pi * (P * (rp ^ 2 + a ^ 2) ^ 2 - Q * a ^ 2 * Real.sin θ ^ 2 * h1) /
    (P * (rp ^ 2 + a ^ 2 - Q) * h1)

theorem areaSource418_def (M a q α ε rp θ : ℝ) :
    areaSource418 M a q α ε rp θ =
      4 * Real.pi *
          (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
            radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
              (1 + deformFn M a ε rp θ)) /
        (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2 - radialMetricPoly M a q α rp) *
          (1 + deformFn M a ε rp θ)) := by rfl

/-- Exact equality of `areaSource418` at `q = 0` with the uncharged area formula. -/
theorem areaSource418_charge_zero_eq (M a α ε rp θ : ℝ) :
    areaSource418 M a 0 α ε rp θ =
      4 * Real.pi *
          ((1 - 2 * α * M * Real.cos θ + α ^ 2 * a ^ 2 * Real.cos θ ^ 2) *
              (rp ^ 2 + a ^ 2) ^ 2 -
            a ^ 2 * Real.sin θ ^ 2 *
              (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2) *
              (1 + deformFn M a ε rp θ)) /
        ((1 - 2 * α * M * Real.cos θ + α ^ 2 * a ^ 2 * Real.cos θ ^ 2) *
            (rp ^ 2 + a ^ 2 - (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2)) *
          (1 + deformFn M a ε rp θ)) := by
  rw [areaSource418_def, polarMetricPoly_def, radialMetricPoly_def]; ring

/-- Exact difference between `omegaSource43` and `angularVelocity`. -/
theorem omegaSource43_sub_angularVelocity (M a q α ε rp θ : ℝ)
    (hs : Real.sin θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0) (hΩ : conformalFactor α rp θ ≠ 0)
    (hden : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    omegaSource43 M a q α ε rp θ - angularVelocity M a q α ε rp θ =
      a * radialMetricPoly M a q α rp * (1 - polarMetricPoly M a q α θ) *
          (1 + deformFn M a ε rp θ) /
        (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
          radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
            (1 + deformFn M a ε rp θ)) := by
  rw [omegaSource43_def, angularVelocity_eq hs hρ hΩ hden, div_sub_div_same]
  congr 1; ring

/-- General discrepancy between `omegaSource43` and `angularVelocity`. -/
theorem omegaSource43_ne_angularVelocity (M a q α ε rp θ : ℝ)
    (ha : a ≠ 0) (hs : Real.sin θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0)
    (hΩ : conformalFactor α rp θ ≠ 0) (hQ : radialMetricPoly M a q α rp ≠ 0)
    (hP1 : polarMetricPoly M a q α θ ≠ 1) (h1h : 1 + deformFn M a ε rp θ ≠ 0)
    (hden : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    omegaSource43 M a q α ε rp θ ≠ angularVelocity M a q α ε rp θ := by
  rw [← sub_ne_zero, omegaSource43_sub_angularVelocity M a q α ε rp θ hs hρ hΩ hden]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hQ) (sub_ne_zero.mpr hP1.symm)) h1h) hden

/-- General discrepancy between `areaSource418` and `horizonArea` (and `horizonAreaExpr`). -/
theorem areaSource418_ne_horizonArea (M a q α ε rp θ : ℝ)
    (ha : a ≠ 0) (hs : Real.sin θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0)
    (hΩ : conformalFactor α rp θ ≠ 0) (hQ : radialMetricPoly M a q α rp ≠ 0)
    (hP0 : polarMetricPoly M a q α θ ≠ 0) (hP1 : polarMetricPoly M a q α θ ≠ 1)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0)
    (hrQ : rp ^ 2 + a ^ 2 - radialMetricPoly M a q α rp ≠ 0)
    (hPQ : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp ≠ 0)
    (hden : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    areaSource418 M a q α ε rp θ ≠ horizonArea M a q α ε rp θ := by
  rw [horizonArea_eq_horizonAreaExpr ha hs hPQ h1h hρ hΩ hden, areaSource418_def,
    horizonAreaExpr_def, ← sub_ne_zero]
  have hd1 : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2 - radialMetricPoly M a q α rp) *
      (1 + deformFn M a ε rp θ) ≠ 0 := mul_ne_zero (mul_ne_zero hP0 hrQ) h1h
  have hd2 : (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp) *
      (1 + deformFn M a ε rp θ) ≠ 0 := mul_ne_zero hPQ h1h
  rw [div_sub_div _ _ hd1 hd2]
  have hnum : 4 * Real.pi * (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
        radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ)) *
      ((polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp) *
        (1 + deformFn M a ε rp θ)) -
      polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2 - radialMetricPoly M a q α rp) *
        (1 + deformFn M a ε rp θ) *
      (4 * Real.pi * (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
        radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ))) =
      4 * Real.pi * (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
        radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ)) *
        radialMetricPoly M a q α rp * (polarMetricPoly M a q α θ - 1) *
        (1 + deformFn M a ε rp θ) := by ring
  rw [hnum]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      Real.pi_pos.ne') hden) hQ) (sub_ne_zero.mpr hP1)) h1h)
    (mul_ne_zero hd1 hd2)

private lemma exterior_non_equatorial_charged_mem :
    ![0, 3, Real.pi / 3, 0] ∈ exteriorDomain 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) := by
  have h1 : (![0, 3, Real.pi / 3, 0] : Fin 4 → ℝ) 1 = 3 := rfl
  have h2 : (![0, 3, Real.pi / 3, 0] : Fin 4 → ℝ) 2 = Real.pi / 3 := rfl
  rw [mem_exteriorDomain_iff, h1, h2]
  simp only [conformalFactor_def, rhoSq_def, polarMetricPoly_def, radialMetricPoly_def,
    deformFn_def, metricMatrix_tt, metricMatrix_tphi, metricMatrix_phiphi]
  rw [Real.cos_pi_div_three, sin_pi_div_three_sq]
  norm_num

private lemma exterior_non_equatorial_uncharged_mem :
    ![0, 3, Real.pi / 3, 0] ∈ exteriorDomain 1 (1 / 2) 0 (1 / 10) (1 / 2) := by
  have h1 : (![0, 3, Real.pi / 3, 0] : Fin 4 → ℝ) 1 = 3 := rfl
  have h2 : (![0, 3, Real.pi / 3, 0] : Fin 4 → ℝ) 2 = Real.pi / 3 := rfl
  rw [mem_exteriorDomain_iff, h1, h2]
  simp only [conformalFactor_def, rhoSq_def, polarMetricPoly_def, radialMetricPoly_def,
    deformFn_def, metricMatrix_tt, metricMatrix_tphi, metricMatrix_phiphi]
  rw [Real.cos_pi_div_three, sin_pi_div_three_sq]
  norm_num

/-- Non-equatorial exterior witness (`θ = π/3`, charged `q = 1/2` and uncharged `q = 0`) showing
`omegaSource43 ≠ angularVelocity` and `areaSource418 ≠ horizonArea`. -/
theorem omegaSource43_and_areaSource418_ne_witness :
    (![0, 3, Real.pi / 3, 0] ∈ exteriorDomain 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2)) ∧
      (![0, 3, Real.pi / 3, 0] ∈ exteriorDomain 1 (1 / 2) 0 (1 / 10) (1 / 2)) ∧
      omegaSource43 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) ≠
        angularVelocity 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) ∧
      areaSource418 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) ≠
        horizonArea 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) ∧
      omegaSource43 1 (1 / 2) 0 (1 / 10) (1 / 2) 3 (Real.pi / 3) ≠
        angularVelocity 1 (1 / 2) 0 (1 / 10) (1 / 2) 3 (Real.pi / 3) ∧
      areaSource418 1 (1 / 2) 0 (1 / 10) (1 / 2) 3 (Real.pi / 3) ≠
        horizonArea 1 (1 / 2) 0 (1 / 10) (1 / 2) 3 (Real.pi / 3) := by
  have hc := mem_exteriorDomain_iff.mp exterior_non_equatorial_charged_mem
  have hu := mem_exteriorDomain_iff.mp exterior_non_equatorial_uncharged_mem
  have hQc : radialMetricPoly 1 (1 / 2) (1 / 2) (1 / 10) 3 ≠ 0 := by
    rw [radialMetricPoly_def]; norm_num
  have hPc : polarMetricPoly 1 (1 / 2) (1 / 2) (1 / 10) (Real.pi / 3) ≠ 1 := by
    rw [polarMetricPoly_def, Real.cos_pi_div_three]; norm_num
  have hdc : polarMetricPoly 1 (1 / 2) (1 / 2) (1 / 10) (Real.pi / 3) * (3 ^ 2 + (1 / 2) ^ 2) ^ 2 -
      radialMetricPoly 1 (1 / 2) (1 / 2) (1 / 10) 3 * (1 / 2) ^ 2 * Real.sin (Real.pi / 3) ^ 2 *
        (1 + deformFn 1 (1 / 2) (1 / 2) 3 (Real.pi / 3)) ≠ 0 := by
    rw [polarMetricPoly_def, radialMetricPoly_def, deformFn_def, rhoSq_def,
      Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num
  have hQu : radialMetricPoly 1 (1 / 2) 0 (1 / 10) 3 ≠ 0 := by
    rw [radialMetricPoly_def]; norm_num
  have hPu : polarMetricPoly 1 (1 / 2) 0 (1 / 10) (Real.pi / 3) ≠ 1 := by
    rw [polarMetricPoly_def, Real.cos_pi_div_three]; norm_num
  have hdu : polarMetricPoly 1 (1 / 2) 0 (1 / 10) (Real.pi / 3) * (3 ^ 2 + (1 / 2) ^ 2) ^ 2 -
      radialMetricPoly 1 (1 / 2) 0 (1 / 10) 3 * (1 / 2) ^ 2 * Real.sin (Real.pi / 3) ^ 2 *
        (1 + deformFn 1 (1 / 2) (1 / 2) 3 (Real.pi / 3)) ≠ 0 := by
    rw [polarMetricPoly_def, radialMetricPoly_def, deformFn_def, rhoSq_def,
      Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num
  refine ⟨exterior_non_equatorial_charged_mem, exterior_non_equatorial_uncharged_mem,
    omegaSource43_ne_angularVelocity _ _ _ _ _ _ _ (by norm_num) hc.2.2.1 hc.2.1.ne' hc.1
      hQc hPc hc.2.2.2.2.1.ne' hdc,
    areaSource418_ne_horizonArea _ _ _ _ _ _ _ (by norm_num) hc.2.2.1 hc.2.1.ne' hc.1
      hQc hc.2.2.2.1.ne' hPc hc.2.2.2.2.1.ne' (by rw [radialMetricPoly_def]; norm_num)
      (by rw [polarMetricPoly_def, radialMetricPoly_def, Real.cos_pi_div_three]; norm_num) hdc,
    omegaSource43_ne_angularVelocity _ _ _ _ _ _ _ (by norm_num) hu.2.2.1 hu.2.1.ne' hu.1
      hQu hPu hu.2.2.2.2.1.ne' hdu,
    areaSource418_ne_horizonArea _ _ _ _ _ _ _ (by norm_num) hu.2.2.1 hu.2.1.ne' hu.1
      hQu hu.2.2.2.1.ne' hPu hu.2.2.2.2.1.ne' (by rw [radialMetricPoly_def]; norm_num)
      (by rw [polarMetricPoly_def, radialMetricPoly_def, Real.cos_pi_div_three]; norm_num) hdu⟩

/-- The printed entropy expressions in both the charged and uncharged cases match the corrected
area `horizonAreaExpr / 4 = bhEntropy` rather than `areaSource418 / 4`. -/
theorem bhEntropy_matches_corrected_area_div_four (M a q α ε rp θ : ℝ) :
    bhEntropy M a q α ε rp θ = horizonAreaExpr M a q α ε rp θ / 4 ∧
      bhEntropy M a 0 α ε rp θ =
        Real.pi *
            (polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) ^ 2 -
              (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2) *
                a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ)) /
          ((polarMetricPoly M a 0 α θ * (rp ^ 2 + a ^ 2) -
              (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 - α ^ 2 * rp ^ 2)) *
            (1 + deformFn M a ε rp θ)) := by
  refine ⟨bhEntropy_def M a q α ε rp θ, ?_⟩
  rw [bhEntropy_eq, radialMetricPoly_def]; ring

/-! ### 5. Omitted Polar Polynomial in the Electrostatic Potential -/

/-- Literal source expression for horizon electrostatic potential omitting `P`. -/
def phiSource45 (M a q α ε rp θ : ℝ) : ℝ :=
  let Q := radialMetricPoly M a q α rp
  let h1 := 1 + deformFn M a ε rp θ
  q * rp * (rp ^ 2 + a ^ 2 - Q) * h1 /
    ((rp ^ 2 + a ^ 2) ^ 2 - Q * a ^ 2 * Real.sin θ ^ 2 * h1)

theorem phiSource45_def (M a q α ε rp θ : ℝ) :
    phiSource45 M a q α ε rp θ =
      q * rp * (rp ^ 2 + a ^ 2 - radialMetricPoly M a q α rp) * (1 + deformFn M a ε rp θ) /
        ((rp ^ 2 + a ^ 2) ^ 2 -
          radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
            (1 + deformFn M a ε rp θ)) := by rfl

/-- Exact algebraic difference between `phiSource45` and `electrostaticPotential`. -/
theorem phiSource45_sub_electrostaticPotential (M a q α ε rp θ : ℝ)
    (hPQ : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp ≠ 0)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0)
    (hden1 : (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ) ≠ 0)
    (hden2 : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ) ≠ 0) :
    phiSource45 M a q α ε rp θ - electrostaticPotential M a q α ε rp θ =
      q * rp * (1 + deformFn M a ε rp θ) * (polarMetricPoly M a q α θ - 1) *
          radialMetricPoly M a q α rp * (rp ^ 2 + a ^ 2) *
          (a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ) - (rp ^ 2 + a ^ 2)) /
        (((rp ^ 2 + a ^ 2) ^ 2 -
            radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
              (1 + deformFn M a ε rp θ)) *
          (polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
            radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 *
              (1 + deformFn M a ε rp θ))) := by
  rw [phiSource45_def, electrostaticPotential_eq hPQ h1h hden2, div_sub_div _ _ hden1 hden2]
  congr 1; ring

/-- General discrepancy between `phiSource45` and `electrostaticPotential`. -/
theorem phiSource45_ne_electrostaticPotential (M a q α ε rp θ : ℝ)
    (hq : q ≠ 0) (hrp : rp ≠ 0) (h1h : 1 + deformFn M a ε rp θ ≠ 0)
    (hP1 : polarMetricPoly M a q α θ ≠ 1) (hQ : radialMetricPoly M a q α rp ≠ 0)
    (hr2a2 : rp ^ 2 + a ^ 2 ≠ 0)
    (hgeom : a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ) ≠ rp ^ 2 + a ^ 2)
    (hPQ : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) - radialMetricPoly M a q α rp ≠ 0)
    (hden1 : (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ) ≠ 0)
    (hden2 : polarMetricPoly M a q α θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a q α rp * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ) ≠ 0) :
    phiSource45 M a q α ε rp θ ≠ electrostaticPotential M a q α ε rp θ := by
  rw [← sub_ne_zero, phiSource45_sub_electrostaticPotential M a q α ε rp θ hPQ h1h hden1 hden2]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq hrp) h1h)
      (sub_ne_zero.mpr hP1)) hQ) hr2a2) (sub_ne_zero.mpr hgeom))
    (mul_ne_zero hden1 hden2)

/-- Non-equatorial exterior witness (`θ = π/3`, `q = 1/2`) showing
`phiSource45 ≠ electrostaticPotential`. -/
theorem phiSource45_ne_electrostaticPotential_witness :
    (![0, 3, Real.pi / 3, 0] ∈ exteriorDomain 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2)) ∧
      phiSource45 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) ≠
        electrostaticPotential 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) := by
  have hc := mem_exteriorDomain_iff.mp exterior_non_equatorial_charged_mem
  refine ⟨exterior_non_equatorial_charged_mem, ?_⟩
  exact phiSource45_ne_electrostaticPotential 1 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3)
    (by norm_num) (by norm_num) hc.2.2.2.2.1.ne'
    (by rw [polarMetricPoly_def, Real.cos_pi_div_three]; norm_num)
    (by rw [radialMetricPoly_def]; norm_num) (by norm_num)
    (by rw [deformFn_def, rhoSq_def, Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num)
    (by rw [polarMetricPoly_def, radialMetricPoly_def, Real.cos_pi_div_three]; norm_num)
    (by
      rw [radialMetricPoly_def, deformFn_def, rhoSq_def,
        Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num)
    (by
      rw [polarMetricPoly_def, radialMetricPoly_def, deformFn_def, rhoSq_def,
        Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num)

/-! ### 6. First-Law Coefficient Discrepancies -/

/-- Literal source `dA` coefficient in the substituted first law (`-2αr₊` and `a²εM`
replacing `-2α²r₊` and `a²εM³`). -/
def firstLawDACoeffSource (M a q α ε rp θ : ℝ) : ℝ :=
  conformalFactor α rp θ ^ 2 /
      (16 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
    ((1 - α ^ 2 * rp ^ 2) * (2 * rp - 2 * M) -
      2 * α * rp * (a ^ 2 + q ^ 2 + rp ^ 2 - 2 * M * rp) +
      a ^ 2 * ε * M * Real.sin θ ^ 2 *
        (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
          4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3))

theorem firstLawDACoeffSource_def (M a q α ε rp θ : ℝ) :
    firstLawDACoeffSource M a q α ε rp θ =
      conformalFactor α rp θ ^ 2 /
          (16 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        ((1 - α ^ 2 * rp ^ 2) * (2 * rp - 2 * M) -
          2 * α * rp * (a ^ 2 + q ^ 2 + rp ^ 2 - 2 * M * rp) +
          a ^ 2 * ε * M * Real.sin θ ^ 2 *
            (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
              4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) := by rfl

/-- Exact algebraic discrepancy between `firstLawDACoeffSource` and `κ₊ / (8π)`. -/
theorem firstLawDACoeffSource_sub_exact (M a q α ε rp θ : ℝ) :
    firstLawDACoeffSource M a q α ε rp θ - surfaceGravity M a q α ε rp θ / (8 * Real.pi) =
      conformalFactor α rp θ ^ 2 /
          (16 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        (2 * α * (α - 1) * rp * (a ^ 2 + q ^ 2 + rp ^ 2 - 2 * M * rp) +
          a ^ 2 * ε * (M - M ^ 3) * Real.sin θ ^ 2 *
            (1 / rhoSq a rp θ ^ 2 - 4 * rp ^ 2 / rhoSq a rp θ ^ 3)) := by
  rw [firstLawDACoeffSource_def, surfaceGravity_eq, rhoSq_def]
  have hdiv : ∀ x y z w : ℝ, x / y * z / w = x / (w * y) * z := fun x y z w ↦ by
    rw [mul_div_right_comm, div_div, mul_comm y w]
  have hden : 8 * Real.pi * (2 * (1 + deformFn M a ε rp θ) * (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2)) =
      16 * Real.pi * (1 + deformFn M a ε rp θ) * (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) := by ring
  rw [hdiv, hden]
  ring

/-- General discrepancy for the `dA` coefficient in the substituted first law. -/
theorem firstLawDACoeffSource_ne_exact (M a q α ε rp θ : ℝ)
    (hΩ : conformalFactor α rp θ ≠ 0) (hh : 1 + deformFn M a ε rp θ ≠ 0)
    (hρ : rhoSq a rp θ ≠ 0)
    (herr : 2 * α * (α - 1) * rp * (a ^ 2 + q ^ 2 + rp ^ 2 - 2 * M * rp) +
      a ^ 2 * ε * (M - M ^ 3) * Real.sin θ ^ 2 *
        (1 / rhoSq a rp θ ^ 2 - 4 * rp ^ 2 / rhoSq a rp θ ^ 3) ≠ 0) :
    firstLawDACoeffSource M a q α ε rp θ ≠ surfaceGravity M a q α ε rp θ / (8 * Real.pi) := by
  rw [← sub_ne_zero, firstLawDACoeffSource_sub_exact]
  have hden : 16 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hh) hρ
  exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 hΩ) hden) herr

/-- Concrete witnesses at `M = 2, a = 1/2, α = 1/10, ε = 1/2, r = 3` (equatorial `θ = π/2` and
non-equatorial `θ = π/3`, charged `q = 1/2` and uncharged `q = 0`) showing discrepancies in all
three substituted first-law coefficients (`dA`, `dJ`, `dq`). -/
theorem firstLaw_coeffs_ne_exact_witness :
    firstLawDACoeffSource 2 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 2) ≠
        surfaceGravity 2 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 2) / (8 * Real.pi) ∧
      firstLawDACoeffSource 2 (1 / 2) 0 (1 / 10) (1 / 2) 3 (Real.pi / 2) ≠
        surfaceGravity 2 (1 / 2) 0 (1 / 10) (1 / 2) 3 (Real.pi / 2) / (8 * Real.pi) ∧
      firstLawDACoeffSource 2 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) ≠
        surfaceGravity 2 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) / (8 * Real.pi) ∧
      omegaSource43 2 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) ≠
        angularVelocity 2 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) ∧
      phiSource45 2 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) ≠
        electrostaticPotential 2 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3) ∧
      omegaSource43 2 (1 / 2) 0 (1 / 10) (1 / 2) 3 (Real.pi / 3) ≠
        angularVelocity 2 (1 / 2) 0 (1 / 10) (1 / 2) 3 (Real.pi / 3) := by
  have hs3 : Real.sin (Real.pi / 3) ≠ 0 := by rw [Real.sin_pi_div_three]; positivity
  have hρ3 : rhoSq (1 / 2) 3 (Real.pi / 3) ≠ 0 := by
    rw [rhoSq_def, Real.cos_pi_div_three]; norm_num
  have hΩ3 : conformalFactor (1 / 10) 3 (Real.pi / 3) ≠ 0 := by
    rw [conformalFactor_def, Real.cos_pi_div_three]; norm_num
  have h1h3 : 1 + deformFn 2 (1 / 2) (1 / 2) 3 (Real.pi / 3) ≠ 0 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_three]; norm_num
  have hQc : radialMetricPoly 2 (1 / 2) (1 / 2) (1 / 10) 3 ≠ 0 := by
    rw [radialMetricPoly_def]; norm_num
  have hPc : polarMetricPoly 2 (1 / 2) (1 / 2) (1 / 10) (Real.pi / 3) ≠ 1 := by
    rw [polarMetricPoly_def, Real.cos_pi_div_three]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact firstLawDACoeffSource_ne_exact 2 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 2)
      (by rw [conformalFactor_def, Real.cos_pi_div_two]; norm_num)
      (by rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]; norm_num)
      (by rw [rhoSq_def, Real.cos_pi_div_two]; norm_num)
      (by rw [rhoSq_def, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num)
  · exact firstLawDACoeffSource_ne_exact 2 (1 / 2) 0 (1 / 10) (1 / 2) 3 (Real.pi / 2)
      (by rw [conformalFactor_def, Real.cos_pi_div_two]; norm_num)
      (by rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]; norm_num)
      (by rw [rhoSq_def, Real.cos_pi_div_two]; norm_num)
      (by rw [rhoSq_def, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num)
  · exact firstLawDACoeffSource_ne_exact 2 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3)
      hΩ3 h1h3 hρ3 (by rw [rhoSq_def, Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num)
  · exact omegaSource43_ne_angularVelocity 2 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3)
      (by norm_num) hs3 hρ3 hΩ3 hQc hPc h1h3
      (by
        rw [polarMetricPoly_def, radialMetricPoly_def, deformFn_def, rhoSq_def,
          Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num)
  · exact phiSource45_ne_electrostaticPotential 2 (1 / 2) (1 / 2) (1 / 10) (1 / 2) 3 (Real.pi / 3)
      (by norm_num) (by norm_num) h1h3 hPc hQc (by norm_num)
      (by rw [deformFn_def, rhoSq_def, Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num)
      (by rw [polarMetricPoly_def, radialMetricPoly_def, Real.cos_pi_div_three]; norm_num)
      (by
        rw [radialMetricPoly_def, deformFn_def, rhoSq_def,
          Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num)
      (by
        rw [polarMetricPoly_def, radialMetricPoly_def, deformFn_def, rhoSq_def,
          Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num)
  · exact omegaSource43_ne_angularVelocity 2 (1 / 2) 0 (1 / 10) (1 / 2) 3 (Real.pi / 3)
      (by norm_num) hs3 hρ3 hΩ3 (by rw [radialMetricPoly_def]; norm_num)
      (by rw [polarMetricPoly_def, Real.cos_pi_div_three]; norm_num) h1h3
      (by
        rw [polarMetricPoly_def, radialMetricPoly_def, deformFn_def, rhoSq_def,
          Real.cos_pi_div_three, sin_pi_div_three_sq]; norm_num)

/-! ### 7. Uncharged Zero-Acceleration Non-Kerr Thermodynamic Discrepancies -/

/-- Literal source expression for non-Kerr surface gravity (`a²εM` in place of `a²εM³`). -/
def kappaSource39a (M a ε rp θ : ℝ) : ℝ :=
  1 / (2 * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
    ((2 * rp - 2 * M) +
      a ^ 2 * ε * M * Real.sin θ ^ 2 *
        (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
          4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3))

theorem kappaSource39a_def (M a ε rp θ : ℝ) :
    kappaSource39a M a ε rp θ =
      1 / (2 * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        ((2 * rp - 2 * M) +
          a ^ 2 * ε * M * Real.sin θ ^ 2 *
            (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
              4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) := by rfl

/-- Literal source expression for non-Kerr Hawking temperature (`2π` in the denominator instead
of `4π` and `a²εM` in place of `a²εM³`). -/
def tempSource537 (M a ε rp θ : ℝ) : ℝ :=
  1 / (2 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
    ((2 * rp - 2 * M) +
      a ^ 2 * ε * M * Real.sin θ ^ 2 *
        (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
          4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3))

theorem tempSource537_def (M a ε rp θ : ℝ) :
    tempSource537 M a ε rp θ =
      1 / (2 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) *
        ((2 * rp - 2 * M) +
          a ^ 2 * ε * M * Real.sin θ ^ 2 *
            (1 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 2 -
              4 * rp ^ 2 / (rp ^ 2 + a ^ 2 * Real.cos θ ^ 2) ^ 3)) := by rfl

/-- `tempSource537` is twice `kappaSource39a / (2π)`. -/
theorem tempSource537_eq_two_mul (M a ε rp θ : ℝ) :
    tempSource537 M a ε rp θ = 2 * (kappaSource39a M a ε rp θ / (2 * Real.pi)) := by
  rw [tempSource537_def, kappaSource39a_def]
  by_cases h0 : (1 + deformFn M a ε rp θ) * rhoSq a rp θ = 0
  · have hmul : ∀ c : ℝ, c * (1 + deformFn M a ε rp θ) * rhoSq a rp θ = 0 := fun c ↦ by
      rw [mul_assoc, h0, mul_zero]
    simp only [hmul, div_zero, zero_mul, zero_div, mul_zero]
  · have h1 : 1 / (2 * Real.pi * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) =
        2 * (1 / (2 * (1 + deformFn M a ε rp θ) * rhoSq a rp θ) / (2 * Real.pi)) := by
      field_simp [Real.pi_pos.ne', h0]
    rw [h1]
    ring

/-- Concrete witness (`M = 2, a = 1/2, ε = 1/2, r = 3, θ = π/2` and `ε = 0`) showing
`kappaSource39a` disagrees with `surfaceGravity`, its `dA` coefficient disagrees with
`surfaceGravity / (8π)`, and `tempSource537` disagrees with both `kappaSource39a / (2π)` and
`hawkingTemp` even at `ε = 0`. -/
theorem kappaSource39a_and_tempSource537_ne_witness :
    kappaSource39a 2 (1 / 2) (1 / 2) 3 (Real.pi / 2) ≠
        surfaceGravity 2 (1 / 2) 0 0 (1 / 2) 3 (Real.pi / 2) ∧
      kappaSource39a 2 (1 / 2) (1 / 2) 3 (Real.pi / 2) / (8 * Real.pi) ≠
        surfaceGravity 2 (1 / 2) 0 0 (1 / 2) 3 (Real.pi / 2) / (8 * Real.pi) ∧
      tempSource537 2 (1 / 2) 0 3 (Real.pi / 2) ≠
        kappaSource39a 2 (1 / 2) 0 3 (Real.pi / 2) / (2 * Real.pi) ∧
      tempSource537 2 (1 / 2) 0 3 (Real.pi / 2) ≠
        hawkingTemp 2 (1 / 2) 0 0 0 3 (Real.pi / 2) ∧
      tempSource537 2 (1 / 2) (1 / 2) 3 (Real.pi / 2) ≠
        kappaSource39a 2 (1 / 2) (1 / 2) 3 (Real.pi / 2) / (2 * Real.pi) ∧
      tempSource537 2 (1 / 2) (1 / 2) 3 (Real.pi / 2) ≠
        hawkingTemp 2 (1 / 2) 0 0 (1 / 2) 3 (Real.pi / 2) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hkap : kappaSource39a 2 (1 / 2) (1 / 2) 3 (Real.pi / 2) ≠
      surfaceGravity 2 (1 / 2) 0 0 (1 / 2) 3 (Real.pi / 2) := by
    rw [kappaSource39a_def, surfaceGravity_eq, conformalFactor_zero, deformFn_def, rhoSq_def,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
  have hne_div : ∀ a ε : ℝ, kappaSource39a 2 a ε 3 (Real.pi / 2) ≠ 0 →
      tempSource537 2 a ε 3 (Real.pi / 2) ≠ kappaSource39a 2 a ε 3 (Real.pi / 2) / (2 * Real.pi) :=
    fun a ε hk heq ↦ by
      rw [tempSource537_eq_two_mul] at heq
      have hzero : kappaSource39a 2 a ε 3 (Real.pi / 2) / (2 * Real.pi) = 0 := by linarith
      exact hk ((div_eq_zero_iff.mp hzero).resolve_right (mul_ne_zero two_ne_zero hpi))
  have hk0 : kappaSource39a 2 (1 / 2) 0 3 (Real.pi / 2) ≠ 0 := by
    rw [kappaSource39a_def, deformFn_zero, rhoSq_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have hk1 : kappaSource39a 2 (1 / 2) (1 / 2) 3 (Real.pi / 2) ≠ 0 := by
    rw [kappaSource39a_def, deformFn_def, rhoSq_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  refine ⟨hkap, fun heq ↦ hkap ((div_left_inj₀ (mul_ne_zero (by norm_num) hpi)).mp heq),
    hne_div _ _ hk0, ?_, hne_div _ _ hk1, ?_⟩
  · rw [tempSource537_eq_two_mul, hawkingTemp_def, kappaSource39a_def, surfaceGravity_eq,
      conformalFactor_zero, deformFn_zero, rhoSq_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    intro heq
    have heq' := (div_left_inj₀ (mul_ne_zero two_ne_zero hpi)).mp (by
      simpa [mul_div_assoc'] using heq)
    norm_num at heq'
  · rw [tempSource537_eq_two_mul, hawkingTemp_def, kappaSource39a_def, surfaceGravity_eq,
      conformalFactor_zero, deformFn_def, rhoSq_def, Real.cos_pi_div_two, Real.sin_pi_div_two]
    intro heq
    have heq' := (div_left_inj₀ (mul_ne_zero two_ne_zero hpi)).mp (by
      simpa [mul_div_assoc'] using heq)
    norm_num at heq'

/-- Literal source expression for non-Kerr horizon angular velocity. -/
def omegaSource310a (M a ε rp θ : ℝ) : ℝ :=
  let h1 := 1 + deformFn M a ε rp θ
  let Δ0 := a ^ 2 - 2 * M * rp + rp ^ 2
  a * ((rp ^ 2 + a ^ 2) - Δ0) * h1 /
    ((rp ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Real.sin θ ^ 2 * Δ0 * h1)

theorem omegaSource310a_def (M a ε rp θ : ℝ) :
    omegaSource310a M a ε rp θ =
      a * ((rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2)) *
          (1 + deformFn M a ε rp θ) /
        ((rp ^ 2 + a ^ 2) ^ 2 -
          a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
            (1 + deformFn M a ε rp θ)) := by rfl

/-- `omegaSource310a` equals `-g_{tφ} / g_{φφ}` computed from `metricMatrix` at `α = 0, q = 0`
on the regular domain where `g_{φφ} ≠ 0` (`hden`). -/
theorem omegaSource310a_eq_angularVelocity (M a ε rp θ : ℝ)
    (hs : Real.sin θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0)
    (hden : (rp ^ 2 + a ^ 2) ^ 2 -
      a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    omegaSource310a M a ε rp θ = angularVelocity M a 0 0 ε rp θ := by
  have hden' : polarMetricPoly M a 0 0 θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a 0 0 rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0 := by
    rw [polarMetricPoly_accel_zero, radialMetricPoly_accel_zero]
    convert hden using 1
    ring
  rw [omegaSource310a_def, angularVelocity_eq hs hρ (by simp) hden', polarMetricPoly_accel_zero,
    radialMetricPoly_accel_zero]
  congr 1 <;> ring

/-- General discrepancy showing `omegaSource310a` differs from `-g_{tφ} / g_{φφ}` of the
reference non-Kerr metric whenever `M, a, ε, r₊, sin θ` and the metric components are
nonzero. -/
theorem omegaSource310a_ne_23a (M a ε rp θ : ℝ)
    (hM : M ≠ 0) (ha : a ≠ 0) (hε : ε ≠ 0) (hr : rp ≠ 0) (hs : Real.sin θ ≠ 0)
    (h03 : metricMatrix M a 0 0 ε rp θ 0 3 ≠ 0)
    (hm33 : metricMatrix M a 0 0 ε rp θ 3 3 ≠ 0)
    (hc33 : chargedNonKerr23aMatrix M a 0 ε rp θ 3 3 ≠ 0) :
    omegaSource310a M a ε rp θ ≠
      -(chargedNonKerr23aMatrix M a 0 ε rp θ 0 3) /
        (chargedNonKerr23aMatrix M a 0 ε rp θ 3 3) := by
  have hρ : rhoSq a rp θ ≠ 0 := (rhoSq_pos_of_ne_zero hr).ne'
  have hden : (rp ^ 2 + a ^ 2) ^ 2 -
      a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
        (1 + deformFn M a ε rp θ) ≠ 0 := by
    intro h0
    apply hm33
    rw [metricMatrix_phiphi, conformalFactor_zero, polarMetricPoly_accel_zero,
      radialMetricPoly_accel_zero]
    have hsub : 1 * (rp ^ 2 + a ^ 2) ^ 2 / rhoSq a rp θ -
        (a ^ 2 + 0 ^ 2 - 2 * M * rp + rp ^ 2) * a ^ 2 * Real.sin θ ^ 2 *
          (1 + deformFn M a ε rp θ) / rhoSq a rp θ =
        ((rp ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
          (1 + deformFn M a ε rp θ)) / rhoSq a rp θ := by ring
    rw [hsub, h0, zero_div, mul_zero, zero_div]
  rw [omegaSource310a_eq_angularVelocity M a ε rp θ hs hρ hden, angularVelocity_def]
  have h03_eq : chargedNonKerr23aMatrix M a 0 ε rp θ 0 3 =
      metricMatrix M a 0 0 ε rp θ 0 3 :=
    (metricMatrix_accel_zero_eq_23a_off_phi_phi M a 0 ε rp θ hρ (by decide)).symm
  rw [h03_eq]
  intro heq
  have hnum : -(metricMatrix M a 0 0 ε rp θ 0 3) ≠ 0 := neg_ne_zero.mpr h03
  rw [div_eq_div_iff hm33 hc33] at heq
  have h33 : chargedNonKerr23aMatrix M a 0 ε rp θ 3 3 = metricMatrix M a 0 0 ε rp θ 3 3 :=
    mul_left_cancel₀ hnum (by linear_combination heq)
  exact metricMatrix_accel_zero_ne_23a_phi_phi hM ha hε hr hs h33.symm

/-- Concrete witness (`M = 1, a = 1/2, ε = 1/2, r = 3, θ = π/2`) showing `omegaSource310a`
matches `-g_{tφ} / g_{φφ}` of `metricMatrix` at `α = 0, q = 0` and disagrees with that of the
reference non-Kerr metric. -/
theorem omegaSource310a_witness :
    omegaSource310a 1 (1 / 2) (1 / 2) 3 (Real.pi / 2) =
        -(metricMatrix 1 (1 / 2) 0 0 (1 / 2) 3 (Real.pi / 2) 0 3) /
          metricMatrix 1 (1 / 2) 0 0 (1 / 2) 3 (Real.pi / 2) 3 3 ∧
      omegaSource310a 1 (1 / 2) (1 / 2) 3 (Real.pi / 2) ≠
        -(chargedNonKerr23aMatrix 1 (1 / 2) 0 (1 / 2) 3 (Real.pi / 2) 0 3) /
          chargedNonKerr23aMatrix 1 (1 / 2) 0 (1 / 2) 3 (Real.pi / 2) 3 3 := by
  have hs : Real.sin (Real.pi / 2) ≠ 0 := by simp
  have hρ : rhoSq (1 / 2) 3 (Real.pi / 2) ≠ 0 := by
    rw [rhoSq_def, Real.cos_pi_div_two]; norm_num
  have hden : (3 ^ 2 + (1 / 2 : ℝ) ^ 2) ^ 2 -
      (1 / 2) ^ 2 * Real.sin (Real.pi / 2) ^ 2 * ((1 / 2) ^ 2 - 2 * 1 * 3 + 3 ^ 2) *
        (1 + deformFn 1 (1 / 2) (1 / 2) 3 (Real.pi / 2)) ≠ 0 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
  refine ⟨?_, ?_⟩
  · rw [omegaSource310a_eq_angularVelocity 1 (1 / 2) (1 / 2) 3 (Real.pi / 2) hs hρ hden,
      angularVelocity_def]
  · refine omegaSource310a_ne_23a 1 (1 / 2) (1 / 2) 3 (Real.pi / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs ?_ ?_ ?_
    · simp only [metricMatrix_tphi, conformalFactor_zero, polarMetricPoly_accel_zero,
        radialMetricPoly_accel_zero, deformFn_def, rhoSq_def]; norm_num
    · simp only [metricMatrix_phiphi, conformalFactor_zero, polarMetricPoly_accel_zero,
        radialMetricPoly_accel_zero, deformFn_def, rhoSq_def]; norm_num
    · have hsub := metricMatrix_accel_zero_phi_phi_sub_23a 1 (1 / 2) 0 (1 / 2) 3
        (Real.pi / 2) hρ
      have h23a : chargedNonKerr23aMatrix 1 (1 / 2) 0 (1 / 2) 3 (Real.pi / 2) 3 3 =
          metricMatrix 1 (1 / 2) 0 0 (1 / 2) 3 (Real.pi / 2) 3 3 +
            deformFn 1 (1 / 2) (1 / 2) 3 (Real.pi / 2) * (1 / 2) ^ 2 *
              Real.sin (Real.pi / 2) ^ 4 *
              (2 * 3 ^ 2 + (1 / 2) ^ 2 * (1 + Real.cos (Real.pi / 2) ^ 2)) /
              rhoSq (1 / 2) 3 (Real.pi / 2) := by linarith
      rw [h23a]
      simp only [metricMatrix_phiphi, conformalFactor_zero, polarMetricPoly_accel_zero,
        radialMetricPoly_accel_zero, deformFn_def, rhoSq_def]; norm_num

/-- Literal source expression for non-Kerr horizon area with missing outer numerator
parentheses. -/
def areaSource550 (M a ε rp θ : ℝ) : ℝ :=
  let h1 := 1 + deformFn M a ε rp θ
  let Δ0 := a ^ 2 - 2 * M * rp + rp ^ 2
  (4 * Real.pi * (rp ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Real.sin θ ^ 2 * Δ0 * h1) /
    (((rp ^ 2 + a ^ 2) - Δ0) * h1)

theorem areaSource550_def (M a ε rp θ : ℝ) :
    areaSource550 M a ε rp θ =
      (4 * Real.pi * (rp ^ 2 + a ^ 2) ^ 2 -
          a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
            (1 + deformFn M a ε rp θ)) /
        (((rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2)) *
          (1 + deformFn M a ε rp θ)) := by rfl

/-- Literal source expression for non-Kerr entropy with missing outer numerator parentheses. -/
def entropySource553 (M a ε rp θ : ℝ) : ℝ :=
  let h1 := 1 + deformFn M a ε rp θ
  let Δ0 := a ^ 2 - 2 * M * rp + rp ^ 2
  (Real.pi * (rp ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Real.sin θ ^ 2 * Δ0 * h1) /
    (((rp ^ 2 + a ^ 2) - Δ0) * h1)

theorem entropySource553_def (M a ε rp θ : ℝ) :
    entropySource553 M a ε rp θ =
      (Real.pi * (rp ^ 2 + a ^ 2) ^ 2 -
          a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
            (1 + deformFn M a ε rp θ)) /
        (((rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2)) *
          (1 + deformFn M a ε rp θ)) := by rfl

private lemma horizonArea_uncharged_zero_accel {M a ε rp θ : ℝ}
    (ha : a ≠ 0) (hs : Real.sin θ ≠ 0) (hM : M ≠ 0) (hr : rp ≠ 0)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0)
    (hden : (rp ^ 2 + a ^ 2) ^ 2 -
      a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    horizonArea M a 0 0 ε rp θ =
      4 * Real.pi * ((rp ^ 2 + a ^ 2) ^ 2 -
        (a ^ 2 - 2 * M * rp + rp ^ 2) * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ)) /
        (2 * M * rp * (1 + deformFn M a ε rp θ)) := by
  have hPQ : polarMetricPoly M a 0 0 θ * (rp ^ 2 + a ^ 2) -
      radialMetricPoly M a 0 0 rp ≠ 0 := by
    rw [polarMetricPoly_accel_zero, radialMetricPoly_accel_zero]
    have heq : 1 * (rp ^ 2 + a ^ 2) - (a ^ 2 + 0 ^ 2 - 2 * M * rp + rp ^ 2) = 2 * M * rp := by
      ring
    rw [heq]; exact mul_ne_zero (mul_ne_zero two_ne_zero hM) hr
  have hden' : polarMetricPoly M a 0 0 θ * (rp ^ 2 + a ^ 2) ^ 2 -
      radialMetricPoly M a 0 0 rp * a ^ 2 * Real.sin θ ^ 2 *
        (1 + deformFn M a ε rp θ) ≠ 0 := by
    rw [polarMetricPoly_accel_zero, radialMetricPoly_accel_zero]
    convert hden using 1
    ring
  rw [horizonArea_eq_horizonAreaExpr ha hs hPQ h1h hρ (by simp) hden', horizonAreaExpr_def,
    polarMetricPoly_accel_zero, radialMetricPoly_accel_zero]
  congr 1 <;> ring

/-- General discrepancy between `areaSource550` and `4πa / angularVelocity` (`horizonArea`). -/
theorem areaSource550_ne_horizonArea (M a ε rp θ : ℝ)
    (ha : a ≠ 0) (hs : Real.sin θ ≠ 0) (hM : M ≠ 0) (hr : rp ≠ 0)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0)
    (hΔ : a ^ 2 - 2 * M * rp + rp ^ 2 ≠ 0)
    (hden : (rp ^ 2 + a ^ 2) ^ 2 -
      a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    areaSource550 M a ε rp θ ≠ 4 * Real.pi * a / angularVelocity M a 0 0 ε rp θ := by
  rw [← horizonArea_def, horizonArea_uncharged_zero_accel ha hs hM hr h1h hρ hden,
    areaSource550_def, ← sub_ne_zero]
  have hden2 : 2 * M * rp * (1 + deformFn M a ε rp θ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hM) hr) h1h
  have hsub : (4 * Real.pi * (rp ^ 2 + a ^ 2) ^ 2 -
      a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 + deformFn M a ε rp θ)) /
      (((rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2)) * (1 + deformFn M a ε rp θ)) -
      4 * Real.pi * ((rp ^ 2 + a ^ 2) ^ 2 -
        (a ^ 2 - 2 * M * rp + rp ^ 2) * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ)) /
      (2 * M * rp * (1 + deformFn M a ε rp θ)) =
      (4 * Real.pi - 1) * a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
        (1 + deformFn M a ε rp θ) / (2 * M * rp * (1 + deformFn M a ε rp θ)) := by
    have hden' : (rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2) = 2 * M * rp := by ring
    rw [hden', div_sub_div_same]; congr 1; ring
  rw [hsub]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by linarith [Real.two_le_pi]) (pow_ne_zero 2 ha)) (pow_ne_zero 2 hs)) hΔ) h1h) hden2

/-- General discrepancy between `entropySource553` and `horizonArea / 4`, as well as
`areaSource550 / 4`. -/
theorem entropySource553_ne_bhEntropy (M a ε rp θ : ℝ)
    (ha : a ≠ 0) (hs : Real.sin θ ≠ 0) (hM : M ≠ 0) (hr : rp ≠ 0)
    (h1h : 1 + deformFn M a ε rp θ ≠ 0) (hρ : rhoSq a rp θ ≠ 0)
    (hΔ : a ^ 2 - 2 * M * rp + rp ^ 2 ≠ 0)
    (hden : (rp ^ 2 + a ^ 2) ^ 2 -
      a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
        (1 + deformFn M a ε rp θ) ≠ 0) :
    entropySource553 M a ε rp θ ≠ horizonArea M a 0 0 ε rp θ / 4 ∧
      entropySource553 M a ε rp θ ≠ areaSource550 M a ε rp θ / 4 := by
  have hden2 : 2 * M * rp * (1 + deformFn M a ε rp θ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hM) hr) h1h
  have hden' : (rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2) = 2 * M * rp := by ring
  refine ⟨?_, ?_⟩
  · rw [horizonArea_uncharged_zero_accel ha hs hM hr h1h hρ hden, entropySource553_def,
      ← sub_ne_zero]
    have hsub : (Real.pi * (rp ^ 2 + a ^ 2) ^ 2 -
        a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 + deformFn M a ε rp θ)) /
        (((rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2)) * (1 + deformFn M a ε rp θ)) -
        4 * Real.pi * ((rp ^ 2 + a ^ 2) ^ 2 -
          (a ^ 2 - 2 * M * rp + rp ^ 2) * a ^ 2 * Real.sin θ ^ 2 * (1 + deformFn M a ε rp θ)) /
        (2 * M * rp * (1 + deformFn M a ε rp θ)) / 4 =
        (Real.pi - 1) * a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
          (1 + deformFn M a ε rp θ) / (2 * M * rp * (1 + deformFn M a ε rp θ)) := by
      rw [hden']; field_simp [hden2]; ring
    rw [hsub]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by linarith [Real.two_le_pi]) (pow_ne_zero 2 ha)) (pow_ne_zero 2 hs)) hΔ) h1h) hden2
  · rw [entropySource553_def, areaSource550_def, ← sub_ne_zero]
    have hsub : (Real.pi * (rp ^ 2 + a ^ 2) ^ 2 -
        a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 + deformFn M a ε rp θ)) /
        (((rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2)) * (1 + deformFn M a ε rp θ)) -
        (4 * Real.pi * (rp ^ 2 + a ^ 2) ^ 2 -
          a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) * (1 + deformFn M a ε rp θ)) /
        (((rp ^ 2 + a ^ 2) - (a ^ 2 - 2 * M * rp + rp ^ 2)) * (1 + deformFn M a ε rp θ)) / 4 =
        -(3 / 4 * a ^ 2 * Real.sin θ ^ 2 * (a ^ 2 - 2 * M * rp + rp ^ 2) *
          (1 + deformFn M a ε rp θ)) / (2 * M * rp * (1 + deformFn M a ε rp θ)) := by
      rw [hden']; field_simp [hden2]; ring
    rw [hsub]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (pow_ne_zero 2 ha)) (pow_ne_zero 2 hs)) hΔ) h1h)) hden2

/-- Concrete witness (`M = 1, a = 1/2, ε = 1/2, r = 3, θ = π/2`) showing `areaSource550` and
`entropySource553` fail to match `4πa / angularVelocity` and `horizonArea / 4`, respectively. -/
theorem areaSource550_and_entropySource553_witness :
    areaSource550 1 (1 / 2) (1 / 2) 3 (Real.pi / 2) ≠
        4 * Real.pi * (1 / 2) / angularVelocity 1 (1 / 2) 0 0 (1 / 2) 3 (Real.pi / 2) ∧
      entropySource553 1 (1 / 2) (1 / 2) 3 (Real.pi / 2) ≠
        horizonArea 1 (1 / 2) 0 0 (1 / 2) 3 (Real.pi / 2) / 4 ∧
      entropySource553 1 (1 / 2) (1 / 2) 3 (Real.pi / 2) ≠
        areaSource550 1 (1 / 2) (1 / 2) 3 (Real.pi / 2) / 4 := by
  have hs : Real.sin (Real.pi / 2) ≠ 0 := by simp
  have h1h : 1 + deformFn 1 (1 / 2) (1 / 2) 3 (Real.pi / 2) ≠ 0 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two]; norm_num
  have hρ : rhoSq (1 / 2) 3 (Real.pi / 2) ≠ 0 := by
    rw [rhoSq_def, Real.cos_pi_div_two]; norm_num
  have hΔ : (1 / 2 : ℝ) ^ 2 - 2 * 1 * 3 + 3 ^ 2 ≠ 0 := by norm_num
  have hden : (3 ^ 2 + (1 / 2 : ℝ) ^ 2) ^ 2 -
      (1 / 2) ^ 2 * Real.sin (Real.pi / 2) ^ 2 * ((1 / 2) ^ 2 - 2 * 1 * 3 + 3 ^ 2) *
        (1 + deformFn 1 (1 / 2) (1 / 2) 3 (Real.pi / 2)) ≠ 0 := by
    rw [deformFn_def, rhoSq_def, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
  have hS := entropySource553_ne_bhEntropy 1 (1 / 2) (1 / 2) 3 (Real.pi / 2)
    (by norm_num) hs (by norm_num) (by norm_num) h1h hρ hΔ hden
  exact ⟨areaSource550_ne_horizonArea 1 (1 / 2) (1 / 2) 3 (Real.pi / 2)
    (by norm_num) hs (by norm_num) (by norm_num) h1h hρ hΔ hden, hS.1, hS.2⟩

end Papers.arxiv_2106_02095
