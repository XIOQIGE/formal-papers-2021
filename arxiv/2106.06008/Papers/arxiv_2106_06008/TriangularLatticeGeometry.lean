module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassel Al Homssi, Akram Al-Hourani,
   Sathyanarayanan Chandrasekharan, Karina Mabell Gomez, Sithamparanathan Kandeepan, "On the
   Bound of Energy Consumption in Cellular IoT Networks", arXiv:2106.06008 (v1),
   https://arxiv.org/abs/2106.06008, DOI: https://doi.org/10.1109/TGCN.2019.2960061. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.ContactDistribution.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2106_06008.TriangularLatticeVoronoi

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Triangular Lattice Contact Distance Distribution and Shifted Point Process

Building on `Papers.arxiv_2106_06008.TriangularLatticeVoronoi` (planar triangular lattice
`triLatticeSet`, regular hexagonal Voronoi cell `hexVoronoiRegion`, polar-coordinate reduction,
and exact Voronoi cell area `1 / lam`), this module formalizes the closed-form triangular-lattice
contact distance CDF and PDF, proves their exact geometric and `sphericalContact` identification
for the uniformly shifted triangular lattice point process, and establishes global continuity,
differentiability, monotonicity, bounds, and unit total integral normalization.

## Main declarations

- `Papers.arxiv_2106_06008.triContactCDF`, `Papers.arxiv_2106_06008.triContactPDF`:
  closed-form contact distance cumulative distribution function and probability density function.
- `Papers.arxiv_2106_06008.volumeReal_voronoiCell_inter_closedBall_eq`: scaled area of
  `Metric.voronoiCell (triLatticeSet lam) 0 ∩ Metric.closedBall 0 r` equal to `triContactCDF`.
- `Papers.arxiv_2106_06008.triShiftMeasure`, `Papers.arxiv_2106_06008.triLatticeProcess`,
  `Papers.arxiv_2106_06008.isProbabilityMeasure_triShiftMeasure`,
  `Papers.arxiv_2106_06008.measurable_triLatticeProcess`,
  `Papers.arxiv_2106_06008.toReal_sphericalContact_triLatticeProcess_eq`: stationary shifted
  triangular lattice point process and evaluation of `MeasureTheory.Measure.sphericalContact`.
- `Papers.arxiv_2106_06008.continuous_triContactCDF`,
  `Papers.arxiv_2106_06008.continuous_triContactPDF`,
  `Papers.arxiv_2106_06008.triContactCDF_eq_integral_triContactPDF`,
  `Papers.arxiv_2106_06008.hasDerivAt_triContactCDF`,
  `Papers.arxiv_2106_06008.triContactPDF_nonneg`,
  `Papers.arxiv_2106_06008.triContactCDF_mono`,
  `Papers.arxiv_2106_06008.triContactCDF_nonneg`,
  `Papers.arxiv_2106_06008.triContactCDF_le_one`,
  `Papers.arxiv_2106_06008.integral_triContactPDF_eq_one`,
  `Papers.arxiv_2106_06008.triLattice_unit_intensity_witness`: regularity, fundamental-theorem
  derivative relation, monotonicity, bounds, total integral normalization, and non-vacuity.

## Source correspondence

- `Energy_Bounds.tex` (`arXiv:2106.06008v1`):
  - ``, ``: `triShiftMeasure`, `triLatticeProcess`,
    `toReal_sphericalContact_triLatticeProcess_eq`.
  - Section 5.1.3 ("Gateways as a triangular lattice"), ``:
    `triContactCDF`, `volumeReal_voronoiCell_inter_closedBall_eq`.
  - ``: `triContactPDF`, `continuous_triContactPDF`,
    `hasDerivAt_triContactCDF`, `integral_triContactPDF_eq_one`.

## Formalization Notes

None for the triangular-lattice contact CDF and PDF formulas; negative radii are explicitly
assigned `0` in `triContactCDF` and `triContactPDF` for total-function consistency on `ℝ`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2106_06008

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Triangular Lattice Contact Distance CDF and PDF -/

/-- Closed-form contact distance cumulative distribution function of a planar triangular lattice
of intensity `lam` at radius `r`, extended by `0` for `r < 0`. -/
def triContactCDF (lam r : ℝ) : ℝ :=
  if r < 0 then 0
  else if r ≤ triInradius lam then Real.pi * lam * r ^ 2
  else if r ≤ triCircumradius lam then
    Real.pi * lam * r ^ 2 + Real.sqrt (6 * Real.sqrt 3 * lam * r ^ 2 - 3) -
      6 * lam * r ^ 2 * Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)))
  else 1

/-- Definitional equality for `triContactCDF`. -/
lemma triContactCDF_def (lam r : ℝ) :
    triContactCDF lam r =
      if r < 0 then 0
      else if r ≤ triInradius lam then Real.pi * lam * r ^ 2
      else if r ≤ triCircumradius lam then
        Real.pi * lam * r ^ 2 + Real.sqrt (6 * Real.sqrt 3 * lam * r ^ 2 - 3) -
          6 * lam * r ^ 2 * Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)))
      else 1 := by rfl

/-- Closed-form contact distance probability density function of a planar triangular lattice
of intensity `lam` at radius `r`, extended by `0` for `r < 0`. -/
def triContactPDF (lam r : ℝ) : ℝ :=
  if r < 0 then 0
  else if r ≤ triInradius lam then 2 * Real.pi * lam * r
  else if r ≤ triCircumradius lam then
    2 * Real.pi * lam * r -
      12 * lam * r * Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)))
  else 0

/-- Definitional equality for `triContactPDF`. -/
lemma triContactPDF_def (lam r : ℝ) :
    triContactPDF lam r =
      if r < 0 then 0
      else if r ≤ triInradius lam then 2 * Real.pi * lam * r
      else if r ≤ triCircumradius lam then
        2 * Real.pi * lam * r -
          12 * lam * r * Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)))
      else 0 := by rfl

/-- Evaluation of `triContactCDF` for negative radii `r < 0`. -/
lemma triContactCDF_of_lt_zero (lam : ℝ) {r : ℝ} (hr : r < 0) :
    triContactCDF lam r = 0 := by rw [triContactCDF_def]; split_ifs; rfl

/-- Evaluation of `triContactCDF` on `[0, triInradius lam]`. -/
lemma triContactCDF_of_nonneg_of_le_triInradius (lam : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ triInradius lam) :
    triContactCDF lam r = Real.pi * lam * r ^ 2 := by
  rw [triContactCDF_def]; split_ifs <;> first | rfl | linarith

/-- Evaluation of `triContactCDF` on `(triInradius lam, triCircumradius lam]`. -/
lemma triContactCDF_of_triInradius_lt_of_le_triCircumradius {lam : ℝ} (hlam : 0 < lam) {r : ℝ}
    (hr1 : triInradius lam < r) (hr2 : r ≤ triCircumradius lam) :
    triContactCDF lam r =
      Real.pi * lam * r ^ 2 + Real.sqrt (6 * Real.sqrt 3 * lam * r ^ 2 - 3) -
        6 * lam * r ^ 2 * Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2))) := by
  have hr1_pos : 0 < triInradius lam := triInradius_pos hlam
  rw [triContactCDF_def]; split_ifs <;> first | rfl | linarith

/-- Evaluation of `triContactCDF` for radii strictly above `triCircumradius lam`. -/
lemma triContactCDF_of_triCircumradius_lt {lam : ℝ} (hlam : 0 < lam) {r : ℝ}
    (hr2 : triCircumradius lam < r) : triContactCDF lam r = 1 := by
  have hr1_pos : 0 < triInradius lam := triInradius_pos hlam
  have hlt : triInradius lam < triCircumradius lam := triInradius_lt_triCircumradius hlam
  rw [triContactCDF_def]; split_ifs <;> first | rfl | linarith

/-- Evaluation of `triContactPDF` for negative radii `r < 0`. -/
lemma triContactPDF_of_lt_zero (lam : ℝ) {r : ℝ} (hr : r < 0) :
    triContactPDF lam r = 0 := by rw [triContactPDF_def]; split_ifs; rfl

/-- Evaluation of `triContactPDF` on `[0, triInradius lam]`. -/
lemma triContactPDF_of_nonneg_of_le_triInradius (lam : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ triInradius lam) :
    triContactPDF lam r = 2 * Real.pi * lam * r := by
  rw [triContactPDF_def]; split_ifs <;> first | rfl | linarith

/-- Evaluation of `triContactPDF` on `(triInradius lam, triCircumradius lam]`. -/
lemma triContactPDF_of_triInradius_lt_of_le_triCircumradius {lam : ℝ} (hlam : 0 < lam) {r : ℝ}
    (hr1 : triInradius lam < r) (hr2 : r ≤ triCircumradius lam) :
    triContactPDF lam r =
      2 * Real.pi * lam * r -
        12 * lam * r * Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2))) := by
  have hr1_pos : 0 < triInradius lam := triInradius_pos hlam
  rw [triContactPDF_def]; split_ifs <;> first | rfl | linarith

/-- Evaluation of `triContactPDF` for radii strictly above `triCircumradius lam`. -/
lemma triContactPDF_of_triCircumradius_lt {lam : ℝ} (hlam : 0 < lam) {r : ℝ}
    (hr2 : triCircumradius lam < r) : triContactPDF lam r = 0 := by
  have hr1_pos : 0 < triInradius lam := triInradius_pos hlam
  have hlt : triInradius lam < triCircumradius lam := triInradius_lt_triCircumradius hlam
  rw [triContactPDF_def]; split_ifs <;> first | rfl | linarith

/-! ### Exact Closed-Form Area of `voronoiCell (triLatticeSet lam) 0 ∩ closedBall 0 r` -/

private lemma cos_pos_of_mem_Icc_pi_div_six {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) (Real.pi / 6)) : 0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩

private lemma volumeReal_hexVoronoiRegion_inter_closedBall_eval {lam r : ℝ} (hlam : 0 < lam)
    (hr : 0 ≤ r) :
    lam * volume.real (hexVoronoiRegion lam ∩ Metric.closedBall 0 r) = triContactCDF lam r := by
  rw [volumeReal_hexVoronoiRegion_inter_closedBall hlam hr]
  set r₁ := triInradius lam
  set r₂ := triCircumradius lam
  have hr₁_pos : 0 < r₁ := triInradius_pos hlam
  have hpi6 : (0 : ℝ) ≤ Real.pi / 6 := by positivity
  by_cases hr1 : r ≤ r₁
  · have hcongr : ∀ φ ∈ Set.uIcc 0 (Real.pi / 6), (min r (r₁ / Real.cos φ)) ^ 2 = r ^ 2 := by
      intro φ hφ
      rw [Set.uIcc_of_le hpi6] at hφ
      have hcos := cos_pos_of_mem_Icc_pi_div_six hφ
      have hle : r ≤ r₁ / Real.cos φ := by
        rw [le_div_iff₀ hcos]
        exact (mul_le_mul_of_nonneg_left (Real.cos_le_one φ) hr).trans (by simpa using hr1)
      rw [min_eq_left hle]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, triContactCDF_of_nonneg_of_le_triInradius lam hr hr1]
    ring
  · push Not at hr1
    by_cases hr2 : r ≤ r₂
    · set φ₀ : ℝ := Real.arccos (r₁ / r)
      have hr0 : 0 < r := hr₁_pos.trans hr1
      have hratio_le : Real.sqrt 3 / 2 ≤ r₁ / r := by
        rw [le_div_iff₀ hr0]
        have hr2' : r ≤ 2 / Real.sqrt 3 * r₁ := by
          dsimp only [r₁]
          rw [← triCircumradius_eq_two_div_sqrt_three_mul_triInradius lam]
          exact hr2
        calc Real.sqrt 3 / 2 * r
            ≤ Real.sqrt 3 / 2 * (2 / Real.sqrt 3 * r₁) :=
              mul_le_mul_of_nonneg_left hr2' (by positivity)
          _ = r₁ := by field_simp [(by positivity : Real.sqrt 3 ≠ 0)]
      have hratio_lt : r₁ / r < 1 := (div_lt_one hr0).mpr hr1
      have hφ₀_pos : 0 < φ₀ := Real.arccos_pos.mpr hratio_lt
      have hφ₀_le : φ₀ ≤ Real.pi / 6 := by
        rw [← Real.arccos_cos hpi6 (by linarith [Real.pi_pos]), Real.cos_pi_div_six]
        exact Real.arccos_le_arccos hratio_le
      have hcos_φ₀ : Real.cos φ₀ = r₁ / r :=
        Real.cos_arccos (by linarith [hratio_le, (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)])
          hratio_lt.le
      have hcont_min : ContinuousOn (fun φ : ℝ ↦ (min r (r₁ / Real.cos φ)) ^ 2)
          (Set.Icc 0 (Real.pi / 6)) := by
        have hdiv : ContinuousOn (fun φ : ℝ ↦ r₁ / Real.cos φ) (Set.Icc 0 (Real.pi / 6)) :=
          continuousOn_const.div Real.continuous_cos.continuousOn
            fun φ hφ ↦ (cos_pos_of_mem_Icc_pi_div_six hφ).ne'
        change ContinuousOn (fun φ : ℝ ↦ (r ⊓ (r₁ / Real.cos φ)) ^ 2) (Set.Icc 0 (Real.pi / 6))
        exact (continuousOn_const.inf hdiv).pow 2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_min.mono (Set.Icc_subset_Icc le_rfl hφ₀_le)).intervalIntegrable_of_Icc
          (μ := volume) hφ₀_pos.le)
        ((hcont_min.mono (Set.Icc_subset_Icc hφ₀_pos.le le_rfl)).intervalIntegrable_of_Icc
          (μ := volume) hφ₀_le)
      have hleft : ∫ φ in 0..φ₀, (min r (r₁ / Real.cos φ)) ^ 2 = r₁ ^ 2 * Real.tan φ₀ := by
        have hcongr : ∀ φ ∈ Set.uIcc 0 φ₀,
            (min r (r₁ / Real.cos φ)) ^ 2 = r₁ ^ 2 * (1 / Real.cos φ) ^ 2 := by
          intro φ hφ
          rw [Set.uIcc_of_le hφ₀_pos.le] at hφ
          have hcos := cos_pos_of_mem_Icc_pi_div_six ⟨hφ.1, hφ.2.trans hφ₀_le⟩
          have hcos_ge : Real.cos φ₀ ≤ Real.cos φ :=
            Real.strictAntiOn_cos.antitoneOn
              ⟨hφ.1, hφ.2.trans (by linarith [hφ₀_le, Real.pi_pos])⟩
              ⟨hφ₀_pos.le, by linarith [hφ₀_le, Real.pi_pos]⟩ hφ.2
          have hle : r₁ / Real.cos φ ≤ r := by
            rw [div_le_iff₀ hcos]
            calc r₁ = r * (r₁ / r) := by field_simp [hr0.ne']
              _ = r * Real.cos φ₀ := by rw [hcos_φ₀]
              _ ≤ r * Real.cos φ := mul_le_mul_of_nonneg_left hcos_ge hr
          rw [min_eq_right hle, div_eq_mul_one_div, mul_pow]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
          integral_sec_sq_eq_tan hφ₀_pos.le (by linarith [Real.pi_pos])
            (by linarith [hφ₀_le, Real.pi_pos]), Real.tan_zero, sub_zero]
      have hright : ∫ φ in φ₀..(Real.pi / 6), (min r (r₁ / Real.cos φ)) ^ 2 =
          r ^ 2 * (Real.pi / 6 - φ₀) := by
        have hcongr : ∀ φ ∈ Set.uIcc φ₀ (Real.pi / 6),
            (min r (r₁ / Real.cos φ)) ^ 2 = r ^ 2 := by
          intro φ hφ
          rw [Set.uIcc_of_le hφ₀_le] at hφ
          have hcos := cos_pos_of_mem_Icc_pi_div_six ⟨hφ₀_pos.le.trans hφ.1, hφ.2⟩
          have hcos_le : Real.cos φ ≤ Real.cos φ₀ :=
            Real.strictAntiOn_cos.antitoneOn
              ⟨hφ₀_pos.le, by linarith [hφ₀_le, Real.pi_pos]⟩
              ⟨hφ₀_pos.le.trans hφ.1, by linarith [hφ.2, Real.pi_pos]⟩ hφ.1
          have hle : r ≤ r₁ / Real.cos φ := by
            rw [le_div_iff₀ hcos]
            calc r * Real.cos φ ≤ r * Real.cos φ₀ := mul_le_mul_of_nonneg_left hcos_le hr
              _ = r₁ := by rw [hcos_φ₀]; field_simp [hr0.ne']
          rw [min_eq_left hle]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have htan : 6 * lam * r₁ ^ 2 * Real.tan φ₀ =
          Real.sqrt (6 * Real.sqrt 3 * lam * r ^ 2 - 3) := by
        have htan_eq : Real.tan φ₀ = Real.sqrt (r ^ 2 - r₁ ^ 2) / r₁ := by
          rw [Real.tan_eq_sin_div_cos, show φ₀ = Real.arccos (r₁ / r) from rfl,
            Real.sin_arccos, hcos_φ₀]
          have hnum : Real.sqrt (1 - (r₁ / r) ^ 2) = Real.sqrt (r ^ 2 - r₁ ^ 2) / r := by
            have hdiv : 1 - (r₁ / r) ^ 2 = (r ^ 2 - r₁ ^ 2) / r ^ 2 := by field_simp [hr0.ne']
            rw [hdiv, Real.sqrt_div (by nlinarith [hr1, hr₁_pos]), Real.sqrt_sq hr0.le]
          rw [hnum]; field_simp [hr0.ne', hr₁_pos.ne']
        rw [htan_eq]
        have hsq_eq : (6 * lam * r₁ ^ 2 * (Real.sqrt (r ^ 2 - r₁ ^ 2) / r₁)) ^ 2 =
            6 * Real.sqrt 3 * lam * r ^ 2 - 3 := by
          have hs_sq : r₁ ^ 2 = 1 / (2 * Real.sqrt 3 * lam) := sq_triInradius hlam
          calc (6 * lam * r₁ ^ 2 * (Real.sqrt (r ^ 2 - r₁ ^ 2) / r₁)) ^ 2
              = 36 * lam ^ 2 * r₁ ^ 2 * (Real.sqrt (r ^ 2 - r₁ ^ 2)) ^ 2 := by
                field_simp [hr₁_pos.ne']; ring
            _ = 36 * lam ^ 2 * r₁ ^ 2 * (r ^ 2 - r₁ ^ 2) := by
                rw [Real.sq_sqrt (by nlinarith [hr1, hr₁_pos])]
            _ = 6 * Real.sqrt 3 * lam * r ^ 2 - 3 := by
                have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
                have h3c : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
                rw [hs_sq]; field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]
                ring_nf; rw [h3c, h3]; ring
        have hnonneg : 0 ≤ 6 * lam * r₁ ^ 2 * (Real.sqrt (r ^ 2 - r₁ ^ 2) / r₁) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlam.le) (sq_nonneg r₁))
            (div_nonneg (Real.sqrt_nonneg _) hr₁_pos.le)
        rw [← Real.sqrt_sq hnonneg, hsq_eq]
      have hratio_sq : r₁ / r = Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)) := by
        rw [← Real.sqrt_sq (div_nonneg hr₁_pos.le hr0.le), div_pow, sq_triInradius hlam]
        congr 1; field_simp [hlam.ne', hr0.ne', (by positivity : Real.sqrt 3 ≠ 0)]
      rw [← hsplit, hleft, hright,
        triContactCDF_of_triInradius_lt_of_le_triCircumradius hlam hr1 hr2]
      calc lam * (6 * (r₁ ^ 2 * Real.tan φ₀ + r ^ 2 * (Real.pi / 6 - φ₀)))
          = Real.pi * lam * r ^ 2 + 6 * lam * r₁ ^ 2 * Real.tan φ₀ -
              6 * lam * r ^ 2 * φ₀ := by ring
        _ = Real.pi * lam * r ^ 2 + Real.sqrt (6 * Real.sqrt 3 * lam * r ^ 2 - 3) -
              6 * lam * r ^ 2 *
                Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2))) := by
            rw [htan, show φ₀ = Real.arccos (r₁ / r) from rfl, hratio_sq]
    · push Not at hr2
      have hcongr : ∀ φ ∈ Set.uIcc 0 (Real.pi / 6),
          (min r (r₁ / Real.cos φ)) ^ 2 = r₁ ^ 2 * (1 / Real.cos φ) ^ 2 := by
        intro φ hφ
        rw [Set.uIcc_of_le hpi6] at hφ
        have hcos := cos_pos_of_mem_Icc_pi_div_six hφ
        have hcos_lb := sqrt_three_div_two_le_cos_of_mem_Icc hφ
        have hle : r₁ / Real.cos φ ≤ r := by
          rw [div_le_iff₀ hcos]
          have hr2' : 2 / Real.sqrt 3 * r₁ < r := by
            dsimp only [r₁]
            rw [← triCircumradius_eq_two_div_sqrt_three_mul_triInradius lam]
            exact hr2
          calc r₁ = (2 / Real.sqrt 3 * r₁) * (Real.sqrt 3 / 2) := by
                field_simp [(by positivity : Real.sqrt 3 ≠ 0)]
            _ ≤ r * Real.cos φ := mul_le_mul hr2'.le hcos_lb (by positivity) hr
        rw [min_eq_right hle, div_eq_mul_one_div, mul_pow]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        integral_sec_sq_eq_tan hpi6 (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
        Real.tan_zero, sub_zero, Real.tan_pi_div_six, triContactCDF_of_triCircumradius_lt hlam hr2]
      have hs_sq : r₁ ^ 2 = 1 / (2 * Real.sqrt 3 * lam) := sq_triInradius hlam
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [hs_sq]; field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]
      ring_nf; rw [h3]; norm_num

/-- For `0 < lam` and every `r : ℝ`, the scaled area of the Voronoi cell intersected with
`Metric.closedBall 0 r` equals `triContactCDF lam r`. -/
theorem volumeReal_voronoiCell_inter_closedBall_eq {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    lam * volume.real (Metric.voronoiCell (triLatticeSet lam) 0 ∩ Metric.closedBall 0 r) =
      triContactCDF lam r := by
  rw [voronoiCell_triLatticeSet_eq_hexVoronoiRegion hlam]
  by_cases hr : 0 ≤ r
  · exact volumeReal_hexVoronoiRegion_inter_closedBall_eval hlam hr
  · have hr' : r < 0 := lt_of_not_ge hr
    rw [Metric.closedBall_eq_empty.mpr hr', Set.inter_empty, measureReal_empty, mul_zero,
      triContactCDF_of_lt_zero lam hr']

/-! ### Shifted Triangular Lattice Point Process and Spherical Contact Distribution -/

/-- Uniform probability measure supported on the fundamental Voronoi cell of `triLatticeSet lam`,
representing a uniform random shift `u`. -/
def triShiftMeasure (lam : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (ENNReal.ofReal lam) • (volume.restrict (Metric.voronoiCell (triLatticeSet lam) 0))

/-- Definitional equality for `triShiftMeasure`. -/
lemma triShiftMeasure_def (lam : ℝ) :
    triShiftMeasure lam =
      (ENNReal.ofReal lam) • (volume.restrict (Metric.voronoiCell (triLatticeSet lam) 0)) := by
  rfl

/-- Shifted planar triangular lattice point process evaluated at shift `u`, modeled as the
`ℤ × ℤ`-indexed sum of Dirac masses at `(m • b₁ + n • b₂) - u`. -/
def triLatticeProcess (lam : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  Measure.sum fun p : ℤ × ℤ ↦
    Measure.dirac
      ((p.1 • triBasis1 (triLatticeSpacing lam) +
        p.2 • triBasis2 (triLatticeSpacing lam)) - u)

/-- Definitional equality for `triLatticeProcess`. -/
lemma triLatticeProcess_def (lam : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    triLatticeProcess lam u =
      Measure.sum fun p : ℤ × ℤ ↦
        Measure.dirac
          ((p.1 • triBasis1 (triLatticeSpacing lam) +
            p.2 • triBasis2 (triLatticeSpacing lam)) - u) := by rfl

private lemma volume_voronoiCell_lt_top {lam : ℝ} (hlam : 0 < lam) :
    volume (Metric.voronoiCell (triLatticeSet lam) 0) < ⊤ := by
  rw [voronoiCell_triLatticeSet_eq_hexVoronoiRegion hlam]
  exact (measure_mono (hexVoronoiRegion_subset_closedBall hlam)).trans_lt measure_closedBall_lt_top

/-- `triShiftMeasure lam` is a probability measure whenever `0 < lam`. -/
theorem isProbabilityMeasure_triShiftMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (triShiftMeasure lam) := by
  refine ⟨?_⟩
  rw [triShiftMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  have hfin : volume (Metric.voronoiCell (triLatticeSet lam) 0) ≠ ⊤ :=
    (volume_voronoiCell_lt_top hlam).ne
  have hreal : volume (Metric.voronoiCell (triLatticeSet lam) 0) =
      ENNReal.ofReal (volume.real (Metric.voronoiCell (triLatticeSet lam) 0)) :=
    (ENNReal.ofReal_toReal hfin).symm
  rw [hreal, volumeReal_voronoiCell_triLatticeSet_eq hlam, ← ENNReal.ofReal_mul hlam.le,
    mul_one_div_cancel hlam.ne', ENNReal.ofReal_one]

/-- Measurability of the shifted triangular lattice point process `triLatticeProcess lam` as a
measure-valued map. -/
theorem measurable_triLatticeProcess (lam : ℝ) : Measurable (triLatticeProcess lam) := by
  refine Measure.measurable_measure.2 fun s hs ↦ ?_
  have heq : (fun u : E2 ↦ triLatticeProcess lam u s) =
      fun u : E2 ↦ ∑' p : ℤ × ℤ,
        s.indicator 1 ((p.1 • triBasis1 (triLatticeSpacing lam) +
          p.2 • triBasis2 (triLatticeSpacing lam)) - u) := by
    ext u
    rw [triLatticeProcess_def, Measure.sum_apply _ hs]
    refine tsum_congr fun p ↦ ?_
    rw [Measure.dirac_apply' _ hs]
  rw [heq]
  refine Measurable.tsum fun p ↦ ?_
  exact (measurable_one.indicator hs).comp (continuous_const.sub continuous_id).measurable

/-- Exact identification of the real spherical contact distribution of the shifted triangular
lattice point process `(triShiftMeasure lam, triLatticeProcess lam)` with `triContactCDF lam r`
for `0 < lam`. -/
theorem toReal_sphericalContact_triLatticeProcess_eq {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    ((triShiftMeasure lam).sphericalContact (triLatticeProcess lam) 0 r).toReal =
      triContactCDF lam r := by
  set C : Set E2 := Metric.voronoiCell (triLatticeSet lam) 0
  set A : Set E2 := {u | triLatticeProcess lam u (Metric.closedBall 0 r) ≠ 0}
  have hA_meas : MeasurableSet A :=
    (measurableSet_singleton 0).compl.preimage
      ((Measure.measurable_coe measurableSet_closedBall).comp (measurable_triLatticeProcess lam))
  have hset : A ∩ C = C ∩ Metric.closedBall 0 r := by
    ext u
    simp only [A, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun ⟨huA, huC⟩ ↦ ⟨huC, ?_⟩, fun ⟨huC, hur⟩ ↦ ⟨?_, huC⟩⟩
    · rw [triLatticeProcess_def, ne_eq, Measure.sum_apply_eq_zero] at huA
      push Not at huA
      obtain ⟨p, hp⟩ := huA
      have hmem : (p.1 • triBasis1 (triLatticeSpacing lam) +
          p.2 • triBasis2 (triLatticeSpacing lam)) - u ∈ Metric.closedBall 0 r := by
        by_contra hnot
        apply hp
        rw [Measure.dirac_apply' _ measurableSet_closedBall, Set.indicator_of_notMem hnot]
      rw [Metric.mem_closedBall, dist_zero_right, norm_sub_rev, ← dist_eq_norm] at hmem
      have hz : p.1 • triBasis1 (triLatticeSpacing lam) +
          p.2 • triBasis2 (triLatticeSpacing lam) ∈ triLatticeSet lam := by
        rw [triLatticeSet_def]; exact ⟨p.1, p.2, rfl⟩
      rw [← dist_zero_right u]
      exact (Metric.mem_voronoiCell_iff.mp huC _ hz).trans hmem
    · rw [triLatticeProcess_def, ne_eq, Measure.sum_apply_eq_zero]
      push Not
      refine ⟨(0, 0), ?_⟩
      have h0 : ((0 : ℤ) • triBasis1 (triLatticeSpacing lam) +
          (0 : ℤ) • triBasis2 (triLatticeSpacing lam)) - u ∈ Metric.closedBall 0 r := by
        simpa [Metric.mem_closedBall, dist_zero_right, norm_neg] using hur
      rw [Measure.dirac_apply' _ measurableSet_closedBall, Set.indicator_of_mem h0]
      simp
  rw [Measure.sphericalContact_def, triShiftMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply hA_meas, hset, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]
  exact volumeReal_voronoiCell_inter_closedBall_eq hlam r

/-! ### Continuity, Differentiability, Monotonicity, and Integrability of `triContactCDF` / `PDF` -/

private lemma arccos_sqrt_three_div_four : Real.arccos (Real.sqrt (3 / 4)) = Real.pi / 6 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsq34 : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num), h4]
  rw [hsq34, ← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma one_div_two_sqrt3_at_triCircumradius {lam : ℝ} (hlam : 0 < lam) :
    1 / (2 * Real.sqrt 3 * lam * triCircumradius lam ^ 2) = 3 / 4 := by
  rw [sq_triCircumradius hlam]
  field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]
  norm_num

private lemma triContactCDF_middle_at_triInradius {lam : ℝ} (hlam : 0 < lam) :
    Real.pi * lam * triInradius lam ^ 2 +
        Real.sqrt (6 * Real.sqrt 3 * lam * triInradius lam ^ 2 - 3) -
        6 * lam * triInradius lam ^ 2 *
          Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * triInradius lam ^ 2))) =
      Real.pi * lam * triInradius lam ^ 2 := by
  have hsq := sq_triInradius hlam
  have h6 : 6 * Real.sqrt 3 * lam * triInradius lam ^ 2 - 3 = 0 := by
    rw [hsq]; field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]; norm_num
  have h1 : 1 / (2 * Real.sqrt 3 * lam * triInradius lam ^ 2) = 1 := by
    rw [hsq]; field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]
  rw [h6, Real.sqrt_zero, h1, Real.sqrt_one, Real.arccos_one]
  ring

private lemma triContactCDF_middle_at_triCircumradius {lam : ℝ} (hlam : 0 < lam) :
    Real.pi * lam * triCircumradius lam ^ 2 +
        Real.sqrt (6 * Real.sqrt 3 * lam * triCircumradius lam ^ 2 - 3) -
        6 * lam * triCircumradius lam ^ 2 *
          Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * triCircumradius lam ^ 2))) = 1 := by
  have h6 : 6 * Real.sqrt 3 * lam * triCircumradius lam ^ 2 - 3 = 1 := by
    rw [sq_triCircumradius hlam]; field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]; norm_num
  rw [h6, Real.sqrt_one, one_div_two_sqrt3_at_triCircumradius hlam, arccos_sqrt_three_div_four]
  ring

private lemma continuous_of_four_closed {f : ℝ → ℝ} (r₁ r₂ : ℝ)
    (hc0 : ContinuousOn f (Set.Iic 0)) (hc1 : ContinuousOn f (Set.Icc 0 r₁))
    (hc2 : ContinuousOn f (Set.Icc r₁ r₂)) (hc3 : ContinuousOn f (Set.Ici r₂)) :
    Continuous f := by
  rw [← continuousOn_univ]
  have huniv : Set.Iic 0 ∪ Set.Icc 0 r₁ ∪ Set.Icc r₁ r₂ ∪ Set.Ici r₂ = Set.univ := by
    ext r
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici, Set.mem_univ, iff_true]
    rcases le_or_gt r 0 with h0 | h0
    · exact Or.inl (Or.inl (Or.inl h0))
    · rcases le_or_gt r r₁ with h1 | h1
      · exact Or.inl (Or.inl (Or.inr ⟨h0.le, h1⟩))
      · rcases le_or_gt r r₂ with h2 | h2
        · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
        · exact Or.inr h2.le
  rw [← huniv]
  exact (((hc0.union_of_isClosed hc1 isClosed_Iic isClosed_Icc).union_of_isClosed
    hc2 (isClosed_Iic.union isClosed_Icc) isClosed_Icc).union_of_isClosed
    hc3 ((isClosed_Iic.union isClosed_Icc).union isClosed_Icc) isClosed_Ici)

private lemma continuousOn_arccos_tri_aux {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (fun r : ℝ ↦ Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2))))
      (Set.Icc (triInradius lam) (triCircumradius lam)) := by
  have hr₁_pos : 0 < triInradius lam := triInradius_pos hlam
  have hden : ∀ r ∈ Set.Icc (triInradius lam) (triCircumradius lam),
      2 * Real.sqrt 3 * lam * r ^ 2 ≠ 0 := fun r hr ↦ by
    have : 0 < r := hr₁_pos.trans_le hr.1
    positivity
  have harg : ContinuousOn (fun r : ℝ ↦ 1 / (2 * Real.sqrt 3 * lam * r ^ 2))
      (Set.Icc (triInradius lam) (triCircumradius lam)) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) hden
  exact Real.continuous_arccos.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn harg)

/-- Global continuity of `triContactCDF lam` on `ℝ` when `0 < lam`. -/
theorem continuous_triContactCDF {lam : ℝ} (hlam : 0 < lam) :
    Continuous (triContactCDF lam) := by
  set r₁ := triInradius lam
  set r₂ := triCircumradius lam
  have hr₁_pos : 0 < r₁ := triInradius_pos hlam
  have hr₁_lt : r₁ < r₂ := triInradius_lt_triCircumradius hlam
  let mid : ℝ → ℝ := fun r ↦ Real.pi * lam * r ^ 2 +
    Real.sqrt (6 * Real.sqrt 3 * lam * r ^ 2 - 3) -
      6 * lam * r ^ 2 * Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)))
  have hc0 : ContinuousOn (triContactCDF lam) (Set.Iic 0) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun r hr ↦ ?_
    rcases lt_or_eq_of_le hr with hlt | rfl
    · exact triContactCDF_of_lt_zero lam hlt
    · simp [triContactCDF_of_nonneg_of_le_triInradius lam le_rfl hr₁_pos.le]
  have hc1 : ContinuousOn (triContactCDF lam) (Set.Icc 0 r₁) := by
    refine ((continuousOn_const (c := Real.pi * lam)).mul (continuousOn_pow 2)).congr
      fun r hr ↦ ?_
    simpa [mul_assoc] using triContactCDF_of_nonneg_of_le_triInradius lam hr.1 hr.2
  have hc2 : ContinuousOn (triContactCDF lam) (Set.Icc r₁ r₂) := by
    have hcont_mid : ContinuousOn mid (Set.Icc r₁ r₂) :=
      ((continuousOn_const.mul (continuousOn_pow 2)).add
        (Real.continuous_sqrt.comp_continuousOn
          ((continuousOn_const.mul (continuousOn_pow 2)).sub continuousOn_const))).sub
        ((continuousOn_const.mul (continuousOn_pow 2)).mul (continuousOn_arccos_tri_aux hlam))
    refine hcont_mid.congr fun r hr ↦ ?_
    rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · dsimp only [mid]
      rw [triContactCDF_of_nonneg_of_le_triInradius lam hr₁_pos.le le_rfl]
      exact (triContactCDF_middle_at_triInradius hlam).symm
    · exact triContactCDF_of_triInradius_lt_of_le_triCircumradius hlam hlt hr.2
  have hc3 : ContinuousOn (triContactCDF lam) (Set.Ici r₂) := by
    refine (continuousOn_const (c := (1 : ℝ))).congr fun r hr ↦ ?_
    rcases eq_or_lt_of_le hr with rfl | hlt
    · rw [triContactCDF_of_triInradius_lt_of_le_triCircumradius hlam hr₁_lt le_rfl]
      exact triContactCDF_middle_at_triCircumradius hlam
    · exact triContactCDF_of_triCircumradius_lt hlam hlt
  exact continuous_of_four_closed r₁ r₂ hc0 hc1 hc2 hc3

/-- Global continuity of `triContactPDF lam` on `ℝ` when `0 < lam`. -/
theorem continuous_triContactPDF {lam : ℝ} (hlam : 0 < lam) :
    Continuous (triContactPDF lam) := by
  set r₁ := triInradius lam
  set r₂ := triCircumradius lam
  have hr₁_pos : 0 < r₁ := triInradius_pos hlam
  have hr₁_lt : r₁ < r₂ := triInradius_lt_triCircumradius hlam
  let mid : ℝ → ℝ := fun r ↦ 2 * Real.pi * lam * r -
    12 * lam * r * Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)))
  have hc0 : ContinuousOn (triContactPDF lam) (Set.Iic 0) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun r hr ↦ ?_
    rcases lt_or_eq_of_le hr with hlt | rfl
    · exact triContactPDF_of_lt_zero lam hlt
    · simp [triContactPDF_of_nonneg_of_le_triInradius lam le_rfl hr₁_pos.le]
  have hc1 : ContinuousOn (triContactPDF lam) (Set.Icc 0 r₁) := by
    refine ((continuousOn_const (c := 2 * Real.pi * lam)).mul continuousOn_id).congr
      fun r hr ↦ ?_
    exact triContactPDF_of_nonneg_of_le_triInradius lam hr.1 hr.2
  have hc2 : ContinuousOn (triContactPDF lam) (Set.Icc r₁ r₂) := by
    have hcont_mid : ContinuousOn mid (Set.Icc r₁ r₂) :=
      (continuousOn_const.mul continuousOn_id).sub
        ((continuousOn_const.mul continuousOn_id).mul (continuousOn_arccos_tri_aux hlam))
    refine hcont_mid.congr fun r hr ↦ ?_
    rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · dsimp only [mid]
      rw [triContactPDF_of_nonneg_of_le_triInradius lam hr₁_pos.le le_rfl]
      have h1 : 1 / (2 * Real.sqrt 3 * lam * r₁ ^ 2) = 1 := by
        rw [sq_triInradius hlam]; field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]
      rw [h1, Real.sqrt_one, Real.arccos_one]; ring
    · exact triContactPDF_of_triInradius_lt_of_le_triCircumradius hlam hlt hr.2
  have hc3 : ContinuousOn (triContactPDF lam) (Set.Ici r₂) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun r hr ↦ ?_
    rcases eq_or_lt_of_le hr with rfl | hlt
    · rw [triContactPDF_of_triInradius_lt_of_le_triCircumradius hlam hr₁_lt le_rfl,
        one_div_two_sqrt3_at_triCircumradius hlam, arccos_sqrt_three_div_four]
      ring
    · exact triContactPDF_of_triCircumradius_lt hlam hlt
  exact continuous_of_four_closed r₁ r₂ hc0 hc1 hc2 hc3

private lemma hasDerivAt_triContactCDF_middle {lam r : ℝ} (hlam : 0 < lam)
    (hr1 : triInradius lam < r) (hr2 : r < triCircumradius lam) :
    HasDerivAt (triContactCDF lam) (triContactPDF lam r) r := by
  have hr₁_pos : 0 < triInradius lam := triInradius_pos hlam
  have hr0 : 0 < r := hr₁_pos.trans hr1
  have hlt : 1 / (2 * Real.sqrt 3 * lam) < r ^ 2 := by
    rw [← sq_triInradius hlam]
    nlinarith [hr1, hr₁_pos]
  have hv_lt : 1 / (2 * Real.sqrt 3 * lam * r ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * Real.sqrt 3 * lam)
    simpa [mul_assoc, hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)] using this
  have hu_pos : 0 < 6 * Real.sqrt 3 * lam * r ^ 2 - 3 := by
    have := (div_lt_one (by positivity : 0 < 2 * Real.sqrt 3 * lam * r ^ 2)).mp hv_lt
    linarith
  have hv_pos : 0 < 1 / (2 * Real.sqrt 3 * lam * r ^ 2) := by positivity
  have hsqrt_v_ne1 : Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)) ≠ 1 :=
    ((Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact hv_lt)).ne
  have hsqrt_v_ne_neg1 : Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)) ≠ -1 := by
    linarith [Real.sqrt_nonneg (1 / (2 * Real.sqrt 3 * lam * r ^ 2))]
  have hd_u : HasDerivAt (fun x : ℝ ↦ 6 * Real.sqrt 3 * lam * x ^ 2 - 3)
      (12 * Real.sqrt 3 * lam * r) r := by
    simpa using (((hasDerivAt_pow 2 r).const_mul (6 * Real.sqrt 3 * lam)).sub_const 3).congr_deriv
      (by ring)
  have hd_sqrt_u : HasDerivAt (fun x : ℝ ↦ Real.sqrt (6 * Real.sqrt 3 * lam * x ^ 2 - 3))
      (12 * Real.sqrt 3 * lam * r / (2 * Real.sqrt (6 * Real.sqrt 3 * lam * r ^ 2 - 3))) r :=
    hd_u.sqrt hu_pos.ne'
  have hd_v : HasDerivAt (fun x : ℝ ↦ 1 / (2 * Real.sqrt 3 * lam * x ^ 2))
      (-(2 / (2 * Real.sqrt 3 * lam * r ^ 3))) r := by
    have hpow : HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt 3 * lam * x ^ 2)
        (4 * Real.sqrt 3 * lam * r) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul (2 * Real.sqrt 3 * lam)).congr_deriv (by ring)
    refine ((hasDerivAt_const r (1 : ℝ)).div hpow (by positivity)).congr_deriv ?_
    field_simp [hlam.ne', hr0.ne', (by positivity : Real.sqrt 3 ≠ 0)]; ring
  have hd_sqrt_v : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 / (2 * Real.sqrt 3 * lam * x ^ 2)))
      (-(2 / (2 * Real.sqrt 3 * lam * r ^ 3)) /
        (2 * Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)))) r :=
    hd_v.sqrt hv_pos.ne'
  have hd_arccos : HasDerivAt
      (fun x : ℝ ↦ Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * x ^ 2))))
      (-(1 / Real.sqrt (1 - (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2))) ^ 2)) *
        (-(2 / (2 * Real.sqrt 3 * lam * r ^ 3)) /
          (2 * Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2))))) r :=
    HasDerivAt.comp (h₂ := Real.arccos)
      (h := fun x : ℝ ↦ Real.sqrt (1 / (2 * Real.sqrt 3 * lam * x ^ 2))) r
      (Real.hasDerivAt_arccos hsqrt_v_ne_neg1 hsqrt_v_ne1) hd_sqrt_v
  have hd_poly : HasDerivAt (fun x : ℝ ↦ Real.pi * lam * x ^ 2) (2 * Real.pi * lam * r) r := by
    simpa using ((hasDerivAt_pow 2 r).const_mul (Real.pi * lam)).congr_deriv (by ring)
  have hd_coeff : HasDerivAt (fun x : ℝ ↦ 6 * lam * x ^ 2) (12 * lam * r) r := by
    simpa using ((hasDerivAt_pow 2 r).const_mul (6 * lam)).congr_deriv (by ring)
  have hd_mid := (hd_poly.add hd_sqrt_u).sub (hd_coeff.mul hd_arccos)
  have hcancel :
      12 * Real.sqrt 3 * lam * r / (2 * Real.sqrt (6 * Real.sqrt 3 * lam * r ^ 2 - 3)) -
        6 * lam * r ^ 2 *
          (-(1 / Real.sqrt (1 - (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2))) ^ 2)) *
            (-(2 / (2 * Real.sqrt 3 * lam * r ^ 3)) /
              (2 * Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2))))) = 0 := by
    rw [Real.sq_sqrt hv_pos.le]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3c : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, h3]
    have hprod_sqrt :
        Real.sqrt (1 - 1 / (2 * Real.sqrt 3 * lam * r ^ 2)) *
            Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)) =
          Real.sqrt (6 * Real.sqrt 3 * lam * r ^ 2 - 3) / (6 * lam * r ^ 2) := by
      rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_sq (by positivity : 0 ≤ 6 * lam * r ^ 2),
        ← Real.sqrt_div hu_pos.le]
      congr 1
      field_simp [hlam.ne', hr0.ne', (by positivity : Real.sqrt 3 ≠ 0)]
      ring_nf; rw [h3c, h3]; ring
    have hs1 : Real.sqrt (1 - 1 / (2 * Real.sqrt 3 * lam * r ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith)).ne'
    have hs2 : Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr hv_pos).ne'
    have h12 :
        6 * lam * r ^ 2 *
          (-(1 / Real.sqrt (1 - 1 / (2 * Real.sqrt 3 * lam * r ^ 2))) *
            (-(2 / (2 * Real.sqrt 3 * lam * r ^ 3)) /
              (2 * Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2))))) =
          (3 / (r * Real.sqrt 3)) /
            (Real.sqrt (1 - 1 / (2 * Real.sqrt 3 * lam * r ^ 2)) *
              Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2))) := by
      field_simp [hs1, hs2, hlam.ne', hr0.ne', (by positivity : Real.sqrt 3 ≠ 0)]; ring
    rw [h12, hprod_sqrt]
    have hsqrt_u_ne : Real.sqrt (6 * Real.sqrt 3 * lam * r ^ 2 - 3) ≠ 0 :=
      (Real.sqrt_pos.mpr hu_pos).ne'
    field_simp [hsqrt_u_ne, hlam.ne', hr0.ne', (by positivity : Real.sqrt 3 ≠ 0)]
    ring_nf; rw [h3]; ring
  have hcongr :
      (fun x : ℝ ↦ Real.pi * lam * x ^ 2 + Real.sqrt (6 * Real.sqrt 3 * lam * x ^ 2 - 3) -
          6 * lam * x ^ 2 *
            Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * x ^ 2)))) =ᶠ[𝓝 r]
        triContactCDF lam := by
    filter_upwards [Ioo_mem_nhds hr1 hr2] with x hx
    exact (triContactCDF_of_triInradius_lt_of_le_triCircumradius hlam hx.1 hx.2.le).symm
  refine (hd_mid.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  rw [triContactPDF_of_triInradius_lt_of_le_triCircumradius hlam hr1 hr2.le]
  linarith

/-- Integral representation `triContactCDF lam r = ∫ u in 0..r, triContactPDF lam u` for `0 < lam`
and all `r : ℝ`. -/
theorem triContactCDF_eq_integral_triContactPDF {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    triContactCDF lam r = ∫ u in (0 : ℝ)..r, triContactPDF lam u := by
  set r₁ := triInradius lam
  set r₂ := triCircumradius lam
  have hr₁_pos : 0 < r₁ := triInradius_pos hlam
  have hr₁_lt : r₁ < r₂ := triInradius_lt_triCircumradius hlam
  have hcont_cdf := continuous_triContactCDF hlam
  have hcont_pdf := continuous_triContactPDF hlam
  have h_Iio0 : ∀ x ∈ Set.Iio (0 : ℝ), HasDerivAt (triContactCDF lam) (triContactPDF lam x) x := by
    intro x hx
    have h0 : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 x] triContactCDF lam :=
      Filter.Eventually.mono (Iio_mem_nhds hx) fun y hy ↦ (triContactCDF_of_lt_zero lam hy).symm
    rw [triContactPDF_of_lt_zero lam hx]
    exact (hasDerivAt_const x 0).congr_of_eventuallyEq h0.symm
  have h_Ioo01 : ∀ x ∈ Set.Ioo (0 : ℝ) r₁,
      HasDerivAt (triContactCDF lam) (triContactPDF lam x) x := by
    intro x hx
    have h0 : (fun y : ℝ ↦ Real.pi * lam * y ^ 2) =ᶠ[𝓝 x] triContactCDF lam :=
      Filter.Eventually.mono (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
        (triContactCDF_of_nonneg_of_le_triInradius lam hy.1.le hy.2.le).symm
    rw [triContactPDF_of_nonneg_of_le_triInradius lam hx.1.le hx.2.le]
    exact (((hasDerivAt_pow 2 x).const_mul (Real.pi * lam)).congr_deriv
      (by ring)).congr_of_eventuallyEq h0.symm
  have h_Ioi2 : ∀ x ∈ Set.Ioi r₂, HasDerivAt (triContactCDF lam) (triContactPDF lam x) x := by
    intro x hx
    have h0 : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 x] triContactCDF lam :=
      Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦
        (triContactCDF_of_triCircumradius_lt hlam hy).symm
    rw [triContactPDF_of_triCircumradius_lt hlam hx]
    exact (hasDerivAt_const x 1).congr_of_eventuallyEq h0.symm
  have hcdf0 : triContactCDF lam 0 = 0 := by
    simp [triContactCDF_of_nonneg_of_le_triInradius lam le_rfl hr₁_pos.le]
  have hint_01 : ∀ b, 0 ≤ b → b ≤ r₁ →
      ∫ u in (0 : ℝ)..b, triContactPDF lam u = triContactCDF lam b := by
    intro b hb0 hb1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb0
      hcont_cdf.continuousOn (fun x hx ↦ h_Ioo01 x ⟨hx.1, hx.2.trans_le hb1⟩)
      (hcont_pdf.intervalIntegrable 0 b)
    linarith [h, hcdf0]
  have hint_12 : ∀ b, r₁ ≤ b → b ≤ r₂ →
      ∫ u in r₁..b, triContactPDF lam u = triContactCDF lam b - triContactCDF lam r₁ := by
    intro b hb1 hb2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb1
      hcont_cdf.continuousOn (fun x hx ↦ hasDerivAt_triContactCDF_middle hlam hx.1
        (hx.2.trans_le hb2))
      (hcont_pdf.intervalIntegrable r₁ b)
  rcases le_or_gt r 0 with hr0 | hr0
  · have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr0
      hcont_cdf.continuousOn (fun x hx ↦ h_Iio0 x hx.2) (hcont_pdf.intervalIntegrable r 0)
    rw [intervalIntegral.integral_symm r 0]
    linarith [h, hcdf0]
  · rcases le_or_gt r r₁ with hr1 | hr1
    · exact (hint_01 r hr0.le hr1).symm
    · rcases le_or_gt r r₂ with hr2 | hr2
      · rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont_pdf.intervalIntegrable 0 r₁) (hcont_pdf.intervalIntegrable r₁ r),
          hint_01 r₁ hr₁_pos.le le_rfl, hint_12 r hr1.le hr2]
        ring
      · have h2r := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr2.le
          hcont_cdf.continuousOn (fun x hx ↦ h_Ioi2 x hx.1)
          (hcont_pdf.intervalIntegrable r₂ r)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont_pdf.intervalIntegrable 0 r₂) (hcont_pdf.intervalIntegrable r₂ r),
          ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_pdf.intervalIntegrable 0 r₁) (hcont_pdf.intervalIntegrable r₁ r₂),
          hint_01 r₁ hr₁_pos.le le_rfl, hint_12 r₂ hr₁_lt.le le_rfl, h2r]
        ring

/-- Fundamental-theorem derivative relation
`HasDerivAt (triContactCDF lam) (triContactPDF lam r) r` for `0 < lam` and every `r : ℝ`. -/
theorem hasDerivAt_triContactCDF {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    HasDerivAt (triContactCDF lam) (triContactPDF lam r) r := by
  have hcont := continuous_triContactPDF hlam
  have hfun : triContactCDF lam = fun u ↦ ∫ t in (0 : ℝ)..u, triContactPDF lam t :=
    funext (triContactCDF_eq_integral_triContactPDF hlam)
  rw [hfun]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

/-- Nonnegativity of `triContactPDF lam r` for `0 < lam` and every `r : ℝ`. -/
theorem triContactPDF_nonneg {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    0 ≤ triContactPDF lam r := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · rw [triContactPDF_of_lt_zero lam hr0]
  · rcases le_or_gt r (triInradius lam) with hr1 | hr1
    · rw [triContactPDF_of_nonneg_of_le_triInradius lam hr0 hr1]
      positivity
    · rcases le_or_gt r (triCircumradius lam) with hr2 | hr2
      · have hr0' : 0 < r := (triInradius_pos hlam).trans hr1
        rw [triContactPDF_of_triInradius_lt_of_le_triCircumradius hlam hr1 hr2]
        have hratio_le : Real.sqrt 3 / 2 ≤
            Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2)) := by
          have h4 : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
          rw [show Real.sqrt 3 / 2 = Real.sqrt (3 / 4) by rw [Real.sqrt_div (by norm_num), h4]]
          apply Real.sqrt_le_sqrt
          have hr2_sq : r ^ 2 ≤ 2 / (3 * Real.sqrt 3 * lam) := by
            rw [← sq_triCircumradius hlam]
            exact sq_le_sq' (by linarith [triCircumradius_pos hlam]) hr2
          rw [le_div_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hr2_sq (by positivity : 0 ≤ 2 * Real.sqrt 3 * lam)
          calc (3 / 4 : ℝ) * (2 * Real.sqrt 3 * lam * r ^ 2)
              ≤ (3 / 4 : ℝ) * (2 * Real.sqrt 3 * lam * (2 / (3 * Real.sqrt 3 * lam))) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 1 := by field_simp [hlam.ne', (by positivity : Real.sqrt 3 ≠ 0)]; norm_num
        have harccos : Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2))) ≤
            Real.pi / 6 := by
          have hpi6 : Real.arccos (Real.sqrt 3 / 2) = Real.pi / 6 := by
            rw [← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
          exact (Real.arccos_le_arccos hratio_le).trans_eq hpi6
        have h12 : 12 * lam * r *
            Real.arccos (Real.sqrt (1 / (2 * Real.sqrt 3 * lam * r ^ 2))) ≤
            12 * lam * r * (Real.pi / 6) :=
          mul_le_mul_of_nonneg_left harccos (by positivity)
        linarith
      · rw [triContactPDF_of_triCircumradius_lt hlam hr2]

private lemma volume_voronoiCell_inter_lt_top {lam r : ℝ} (hlam : 0 < lam) :
    volume (Metric.voronoiCell (triLatticeSet lam) 0 ∩ Metric.closedBall 0 r) < ⊤ :=
  (measure_mono Set.inter_subset_left).trans_lt (volume_voronoiCell_lt_top hlam)

/-- Monotonicity of `triContactCDF lam` on `ℝ` when `0 < lam`. -/
theorem triContactCDF_mono {lam : ℝ} (hlam : 0 < lam) : Monotone (triContactCDF lam) := by
  intro a b hab
  rw [← volumeReal_voronoiCell_inter_closedBall_eq hlam a,
    ← volumeReal_voronoiCell_inter_closedBall_eq hlam b]
  refine mul_le_mul_of_nonneg_left ?_ hlam.le
  exact measureReal_mono (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall hab))
    (volume_voronoiCell_inter_lt_top hlam).ne

/-- Nonnegativity of `triContactCDF lam r` for `0 < lam` and every `r : ℝ`. -/
theorem triContactCDF_nonneg {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    0 ≤ triContactCDF lam r := by
  rw [← volumeReal_voronoiCell_inter_closedBall_eq hlam r]
  exact mul_nonneg hlam.le measureReal_nonneg

/-- Upper bound `triContactCDF lam r ≤ 1` for `0 < lam` and every `r : ℝ`. -/
theorem triContactCDF_le_one {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    triContactCDF lam r ≤ 1 := by
  rw [← volumeReal_voronoiCell_inter_closedBall_eq hlam r]
  have hle : volume.real (Metric.voronoiCell (triLatticeSet lam) 0 ∩ Metric.closedBall 0 r) ≤
      volume.real (Metric.voronoiCell (triLatticeSet lam) 0) :=
    measureReal_mono Set.inter_subset_left (volume_voronoiCell_lt_top hlam).ne
  calc lam * volume.real (Metric.voronoiCell (triLatticeSet lam) 0 ∩ Metric.closedBall 0 r)
      ≤ lam * volume.real (Metric.voronoiCell (triLatticeSet lam) 0) :=
        mul_le_mul_of_nonneg_left hle hlam.le
    _ = 1 := by
        rw [volumeReal_voronoiCell_triLatticeSet_eq hlam, mul_one_div_cancel hlam.ne']

/-- Total integral normalization `∫ r in Ioi 0, triContactPDF lam r = 1` for `0 < lam`. -/
theorem integral_triContactPDF_eq_one {lam : ℝ} (hlam : 0 < lam) :
    ∫ r in Set.Ioi (0 : ℝ), triContactPDF lam r = 1 := by
  set r₂ := triCircumradius lam
  have hr₂_pos : 0 < r₂ := triCircumradius_pos hlam
  have hcongr : Set.EqOn (triContactPDF lam) ((Set.Iic r₂).indicator (triContactPDF lam))
      (Set.Ioi (0 : ℝ)) := by
    intro r _
    by_cases hr2 : r ≤ r₂
    · rw [Set.indicator_of_mem hr2]
    · rw [Set.indicator_of_notMem hr2,
        triContactPDF_of_triCircumradius_lt hlam (lt_of_not_ge hr2)]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Iic,
    Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le hr₂_pos.le,
    ← triContactCDF_eq_integral_triContactPDF hlam r₂]
  have hr₁_lt : triInradius lam < r₂ := triInradius_lt_triCircumradius hlam
  rw [triContactCDF_of_triInradius_lt_of_le_triCircumradius hlam hr₁_lt le_rfl]
  exact triContactCDF_middle_at_triCircumradius hlam

/-- Non-vacuity and unit-intensity witness (`lam = 1`): confirms joint satisfiability of the
lattice Voronoi cell, probability measure normalization, and contact distribution evaluation. -/
theorem triLattice_unit_intensity_witness :
    0 < (1 : ℝ) ∧
      triInradius 1 < triCircumradius 1 ∧
      IsProbabilityMeasure (triShiftMeasure 1) ∧
      volume.real (Metric.voronoiCell (triLatticeSet 1) 0) = 1 ∧
      ((triShiftMeasure 1).sphericalContact (triLatticeProcess 1) 0 (triInradius 1)).toReal =
        Real.pi / (2 * Real.sqrt 3) := by
  refine ⟨one_pos, triInradius_lt_triCircumradius one_pos,
    isProbabilityMeasure_triShiftMeasure one_pos, ?_, ?_⟩
  · rw [volumeReal_voronoiCell_triLatticeSet_eq one_pos, one_div_one]
  · rw [toReal_sphericalContact_triLatticeProcess_eq one_pos (triInradius 1),
      triContactCDF_of_nonneg_of_le_triInradius 1 (triInradius_pos one_pos).le le_rfl,
      mul_one, sq_triInradius one_pos]
    ring

end Papers.arxiv_2106_06008

end
