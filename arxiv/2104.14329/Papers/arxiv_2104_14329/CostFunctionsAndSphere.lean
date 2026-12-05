module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Esteban G. Tabak, Giulio Trigila, and Wenjun Zhao, "Distributional barycenter problem through
data-driven flows", arXiv:2104.14329 (v1), https://arxiv.org/abs/2104.14329. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Euclidean.RodriguesRotation
public import PaperLib.Geometry.Sphere.GeographicChart
public import PaperLib.Geometry.Sphere.GreatSubsphere
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv

/-!
# Cost Functions, Spherical Geodesic Distance, and Rodrigues Half-Turns on `S²`

This module formalizes the mathematical cost functions, spherical geometry, and hidden-signal
dynamics on the unit `2`-sphere from Section 6 of Tabak, Trigila, and Zhao, "Distributional
barycenter problem through data-driven flows" (`arXiv:2104.14329v1`).

1. **Smoothed coordinate `Lᵖ` cost**: the coordinate `p`-cost `∑ i, |x i - y i| ^ p`, the
   regularized absolute value `smoothAbs ε x = √(x² + ε) - √ε` resolving the Hessian degeneracy
   at `x = 0`, its `√ε`-approximation error bound, exact first and second derivatives, and global
   strict convexity for `0 < ε`.
2. **Distortion-sensitive near-isometry cost**: the non-pairwise cost penalizing pairwise squared
   distance distortion plus an `L²` anchoring term, its nonnegativity, exact evaluation on
   isometries and rigid translations, and unique zero characterization for `0 < N`, `0 < ω`, and
   injective configurations.
3. **Unit sphere `S²`, Haversine distance, and polar symmetry**: the bridge from
   `Geometry.Sphere.unitNormal` to `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`, the Haversine
   geodesic distance formula, its exact identity with intrinsic `Metric.sphericalDist 1`, metric
   properties, equatorial equidistance to the north and south poles, symmetric opposite-hemisphere
   midpoints, and a witness showing that swapping the latitude and longitude arguments in the
   Haversine formula violates spherical distance.
4. **Rodrigues half-turn reflections and invertible spherical dynamics**: the half-turn
specialization
   `Matrix.rodrigues v π = I + 2 K(v)²` in `SO(3)` (using canonical `TauCeti.crossProductMatrix ℝ`
   and `Matrix.rodrigues`), its orthogonal involution and inner-product preservation properties, the
   bisector-axis half-turn mapping the north pole to `Geometry.Sphere.unitNormal φ̃ θ̃` and its
   tangent plane isometrically onto `T_{x̃} S²`, and the sphere-preserving, invertible spherical
   time-series step for hidden variability recovery.

## Main declarations

* `Papers.arxiv_2104_14329.lpCoordCost`, `Papers.arxiv_2104_14329.smoothAbs`,
  `Papers.arxiv_2104_14329.smoothLpCoordCost`,
  `Papers.arxiv_2104_14329.abs_smoothAbs_sub_abs_le`,
  `Papers.arxiv_2104_14329.hasDerivAt_smoothAbs`,
  `Papers.arxiv_2104_14329.hasDerivAt_deriv_smoothAbs`,
  `Papers.arxiv_2104_14329.strictConvexOn_smoothAbs`:
  smoothed `Lᵖ` coordinate cost and strict convexity of the regularized absolute value.
* `Papers.arxiv_2104_14329.distortionTerm`, `Papers.arxiv_2104_14329.distortionCost`,
  `Papers.arxiv_2104_14329.distortionCost_nonneg`,
  `Papers.arxiv_2104_14329.distortionTerm_comp_isometry`,
  `Papers.arxiv_2104_14329.distortionTerm_zero_comp_isometry`,
  `Papers.arxiv_2104_14329.distortionCost_zero_add_const`,
  `Papers.arxiv_2104_14329.distortionCost_zero_eq_zero_iff`: distortion-sensitive cost and
  isometry characterization.
* `Papers.arxiv_2104_14329.unitSpherePoint`, `Papers.arxiv_2104_14329.haversineArg`,
  `Papers.arxiv_2104_14329.haversineDist`,
  `Papers.arxiv_2104_14329.haversineArg_eq_one_sub_dot_div_two`,
  `Papers.arxiv_2104_14329.haversineArg_mem_Icc`,
  `Papers.arxiv_2104_14329.haversineDist_eq_sphericalDist`,
  `Papers.arxiv_2104_14329.haversineDist_northPole_equator`,
  `Papers.arxiv_2104_14329.haversineDist_southPole_equator`,
  `Papers.arxiv_2104_14329.haversineDist_neg_lat_same_lon`,
  `Papers.arxiv_2104_14329.haversineDist_swapped_args_witness`: Haversine spherical distance,
  polar equidistance, and latitude-longitude swap witness.
* `Papers.arxiv_2104_14329.rodriguesHalfTurn`,
  `Papers.arxiv_2104_14329.rodriguesHalfTurn_eq_one_add_two_smul_sq`,
  `Papers.arxiv_2104_14329.rodriguesHalfTurn_mul_self`,
  `Papers.arxiv_2104_14329.rodriguesHalfTurn_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2104_14329.rodriguesHalfTurn_det`,
  `Papers.arxiv_2104_14329.rodriguesHalfTurn_dotProduct`,
  `Papers.arxiv_2104_14329.bisectorAxis`,
  `Papers.arxiv_2104_14329.rodriguesHalfTurn_bisectorAxis_northPole`,
  `Papers.arxiv_2104_14329.rodriguesHalfTurn_bisectorAxis_tangent`,
  `Papers.arxiv_2104_14329.sphericalDetStep`,
  `Papers.arxiv_2104_14329.sphericalTimeSeriesStep`,
  `Papers.arxiv_2104_14329.sphericalTimeSeriesStep_dot_self`,
  `Papers.arxiv_2104_14329.sphericalTimeSeriesStep_bijective`: Rodrigues half-turn in `SO(3)`,
  tangent plane isometry, and invertible spherical hidden-signal dynamics.

## Source correspondence

Read against `TabakTrigilaZhao.tex` (`arXiv:2104.14329v1`),
Section 6:

* Subsection 6.1: `lpCoordCost`, `smoothAbs`, `smoothLpCoordCost`,
  `smoothAbs_zero`, `smoothAbs_neg`, `smoothAbs_nonneg`, `smoothAbs_le_abs`,
  `abs_sub_sqrt_le_smoothAbs`, `abs_smoothAbs_sub_abs_le`, `hasDerivAt_smoothAbs`,
  `hasDerivAt_deriv_smoothAbs`, `strictConvexOn_smoothAbs`.
* Subsection 6.2.2 (Equation (27)): `distortionTerm`,
  `distortionCost`, `distortionCost_nonneg`, `distortionTerm_comp_isometry`,
  `distortionTerm_zero_comp_isometry`, `distortionCost_zero_add_const`,
  `distortionCost_zero_eq_zero_iff`.
* Subsection 6.3: `unitSpherePoint`, `haversineArg`, `haversineDist`,
  `haversineArg_eq_one_sub_dot_div_two`, `haversineArg_mem_Icc`,
  `haversineDist_eq_sphericalDist`, `haversineDist_nonneg`, `haversineDist_le_pi`,
  `haversineDist_comm`, `haversineDist_self`, `haversineDist_triangle`,
  `haversineDist_northPole_equator`, `haversineDist_southPole_equator`,
  `haversineDist_lat_equator`, `haversineDist_neg_lat_equator`,
  `haversineDist_neg_lat_same_lon`, `haversineDist_swapped_args_witness`.
* Subsection 6.4 (Equations (28)–(30)): `rodriguesHalfTurn`,
  `rodriguesHalfTurn_eq_one_add_two_smul_sq`,
  `rodriguesHalfTurn_mulVec`, `rodriguesHalfTurn_transpose`, `rodriguesHalfTurn_mul_self`,
  `rodriguesHalfTurn_mem_specialOrthogonalGroup`, `rodriguesHalfTurn_det`,
  `rodriguesHalfTurn_dotProduct`, `bisectorAxis`, `rodriguesHalfTurn_bisectorAxis_northPole`,
  `rodriguesHalfTurn_bisectorAxis_unitNormal`, `rodriguesHalfTurn_bisectorAxis_tangent`,
  `rodriguesHalfTurn_bisectorAxis_tangent_dot`, `sphericalDetStep`, `sphericalTimeSeriesStep`,
  `sphericalTimeSeriesStep_dot_self`, `sphericalTimeSeriesStep_involutive`,
  `sphericalTimeSeriesStep_bijective`.

## Formalization notes

In Subsection 6.3 (`TabakTrigilaZhao.tex`, `arXiv:2104.14329v1`), the prose on line 706 describes
`θ ∈ [0, 2π)` as longitude and `φ ∈ [-π/2, π/2]` as latitude, reversing the roles used in both
the coordinate equations `(cos θ cos φ, cos θ sin φ, sin θ)` on line 703 and the Haversine formula
on line 708 (where `θ` is latitude and `φ` is longitude). In addition, line 708 omits the opening
absolute-value bar in `φ_x - φ_y |` (a typographical omission with no effect on the squared sine).
The witness `haversineDist_swapped_args_witness` confirms that evaluating the Haversine formula
with latitude and longitude interchanged yields `0` between `(lat = 0, lon = π / 2)` and
`(lat = π / 2, lon = π / 2)`, whereas their true spherical distance is `π / 2`.
-/

public section

namespace Papers.arxiv_2104_14329

open Geometry.Sphere
open scoped Matrix RealInnerProductSpace

/-! ### Smoothed Coordinate `Lᵖ` Cost Function -/

section SmoothLpCost

/-- Coordinate `Lᵖ` cost function `∑ i, |x i - y i| ^ p` on `Fin d → ℝ`. -/
noncomputable def lpCoordCost {d : ℕ} (p : ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, |x i - y i| ^ p

/-- Definitional unfolding of `Papers.arxiv_2104_14329.lpCoordCost`. -/
theorem lpCoordCost_def {d : ℕ} (p : ℝ) (x y : Fin d → ℝ) :
    lpCoordCost p x y = ∑ i : Fin d, |x i - y i| ^ p := by
  rfl

/-- Smooth approximation `√(x² + ε) - √ε` to `|x|` with regularization parameter `ε`. -/
noncomputable def smoothAbs (ε x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + ε) - Real.sqrt ε

/-- Definitional unfolding of `Papers.arxiv_2104_14329.smoothAbs`. -/
theorem smoothAbs_def (ε x : ℝ) :
    smoothAbs ε x = Real.sqrt (x ^ 2 + ε) - Real.sqrt ε := by
  rfl

/-- Smoothed coordinate `Lᵖ` cost function `∑ i, (smoothAbs ε (x i - y i)) ^ p` on `Fin d → ℝ`. -/
noncomputable def smoothLpCoordCost {d : ℕ} (p ε : ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (smoothAbs ε (x i - y i)) ^ p

/-- Definitional unfolding of `Papers.arxiv_2104_14329.smoothLpCoordCost`. -/
theorem smoothLpCoordCost_def {d : ℕ} (p ε : ℝ) (x y : Fin d → ℝ) :
    smoothLpCoordCost p ε x y = ∑ i : Fin d, (smoothAbs ε (x i - y i)) ^ p := by
  rfl

@[simp, grind =]
theorem smoothAbs_zero (ε : ℝ) : smoothAbs ε 0 = 0 := by
  simp [smoothAbs_def]

@[simp, grind =]
theorem smoothAbs_neg (ε x : ℝ) : smoothAbs ε (-x) = smoothAbs ε x := by
  simp [smoothAbs_def]

/-- The smoothed absolute value is nonnegative for every `ε` and `x`. -/
theorem smoothAbs_nonneg (ε x : ℝ) : 0 ≤ smoothAbs ε x := by
  rw [smoothAbs_def, sub_nonneg]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])

/-- For `0 ≤ ε`, `smoothAbs ε x` never exceeds `|x|`. -/
theorem smoothAbs_le_abs {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) : smoothAbs ε x ≤ |x| := by
  rw [smoothAbs_def, sub_le_iff_le_add]
  have hsq : x ^ 2 + ε ≤ (|x| + Real.sqrt ε) ^ 2 := by
    have h1 : |x| ^ 2 = x ^ 2 := sq_abs x
    have h2 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε
    have h3 : 0 ≤ |x| * Real.sqrt ε := mul_nonneg (abs_nonneg x) (Real.sqrt_nonneg ε)
    nlinarith
  calc
    Real.sqrt (x ^ 2 + ε) ≤ Real.sqrt ((|x| + Real.sqrt ε) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |x| + Real.sqrt ε := Real.sqrt_sq (add_nonneg (abs_nonneg x) (Real.sqrt_nonneg ε))

/-- For `0 ≤ ε`, `|x| - √ε ≤ smoothAbs ε x`. -/
theorem abs_sub_sqrt_le_smoothAbs {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    |x| - Real.sqrt ε ≤ smoothAbs ε x := by
  rw [smoothAbs_def]
  have h : |x| ≤ Real.sqrt (x ^ 2 + ε) := by
    calc
      |x| = Real.sqrt (x ^ 2) := (Real.sqrt_sq_eq_abs x).symm
      _ ≤ Real.sqrt (x ^ 2 + ε) := Real.sqrt_le_sqrt (by linarith)
  linarith

/-- Uniform approximation bound: for `0 ≤ ε`, `|smoothAbs ε x - |x|| ≤ √ε`. -/
theorem abs_smoothAbs_sub_abs_le {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    |smoothAbs ε x - (|x|)| ≤ Real.sqrt ε := by
  rw [abs_le]
  constructor
  · linarith [abs_sub_sqrt_le_smoothAbs hε x]
  · linarith [smoothAbs_le_abs hε x, Real.sqrt_nonneg ε]

/-- The smoothed `Lᵖ` cost is nonnegative for every `p`, `ε`, `x`, and `y`. -/
theorem smoothLpCoordCost_nonneg {d : ℕ} (p ε : ℝ) (x y : Fin d → ℝ) :
    0 ≤ smoothLpCoordCost p ε x y := by
  rw [smoothLpCoordCost_def]
  exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (smoothAbs_nonneg ε (x i - y i)) p

/-- First derivative of `smoothAbs ε`: for `0 < ε`,
`(d/dx) (√(x² + ε) - √ε) = x / √(x² + ε)`. -/
theorem hasDerivAt_smoothAbs {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothAbs ε) (x / Real.sqrt (x ^ 2 + ε)) x := by
  have hpos : 0 < x ^ 2 + ε := by nlinarith [sq_nonneg x]
  have hpoly : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ε) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const ε)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ε))
      (1 / (2 * Real.sqrt (x ^ 2 + ε)) * (2 * x)) x :=
    HasDerivAt.comp x (Real.hasDerivAt_sqrt hpos.ne') hpoly
  have hsub : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ε) - Real.sqrt ε)
      (1 / (2 * Real.sqrt (x ^ 2 + ε)) * (2 * x)) x :=
    hsqrt.sub_const (Real.sqrt ε)
  have hval : 1 / (2 * Real.sqrt (x ^ 2 + ε)) * (2 * x) = x / Real.sqrt (x ^ 2 + ε) := by
    field_simp
  rw [hval] at hsub
  exact hsub

/-- Exact derivative formula `deriv (smoothAbs ε) x = x / √(x² + ε)` for `0 < ε`. -/
@[simp, grind =]
theorem deriv_smoothAbs {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (smoothAbs ε) x = x / Real.sqrt (x ^ 2 + ε) :=
  (hasDerivAt_smoothAbs hε x).deriv

/-- Second derivative of `smoothAbs ε`: for `0 < ε`, the derivative of `deriv (smoothAbs ε)` at
every `x : ℝ` (including `x = 0`) is `ε / (√(x² + ε)) ^ 3`. -/
theorem hasDerivAt_deriv_smoothAbs {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (deriv (smoothAbs ε)) (ε / (Real.sqrt (x ^ 2 + ε)) ^ 3) x := by
  have hfn : deriv (smoothAbs ε) = fun t : ℝ ↦ t / Real.sqrt (t ^ 2 + ε) := by
    ext t
    exact deriv_smoothAbs hε t
  rw [hfn]
  have hpos : 0 < x ^ 2 + ε := by nlinarith [sq_nonneg x]
  have hspos : 0 < Real.sqrt (x ^ 2 + ε) := Real.sqrt_pos.2 hpos
  have hdenom : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ε))
      (x / Real.sqrt (x ^ 2 + ε)) x := by
    have h := (hasDerivAt_smoothAbs hε x).add_const (Real.sqrt ε)
    simpa [smoothAbs_def] using h
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (t ^ 2 + ε))
      ((1 * Real.sqrt (x ^ 2 + ε) - x * (x / Real.sqrt (x ^ 2 + ε))) /
        (Real.sqrt (x ^ 2 + ε)) ^ 2) x :=
    (hasDerivAt_id x).div hdenom hspos.ne'
  have hsimp :
      (1 * Real.sqrt (x ^ 2 + ε) - x * (x / Real.sqrt (x ^ 2 + ε))) /
          (Real.sqrt (x ^ 2 + ε)) ^ 2 =
        ε / (Real.sqrt (x ^ 2 + ε)) ^ 3 := by
    have hsq : Real.sqrt (x ^ 2 + ε) ^ 2 = x ^ 2 + ε := Real.sq_sqrt hpos.le
    field_simp [hspos.ne']
    nlinarith [hsq]
  rw [hsimp] at hdiv
  exact hdiv

/-- For `0 < ε`, the second derivative of `smoothAbs ε` is strictly positive everywhere on `ℝ`. -/
theorem deriv_deriv_smoothAbs_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 < deriv (deriv (smoothAbs ε)) x := by
  rw [(hasDerivAt_deriv_smoothAbs hε x).deriv]
  have hpos : 0 < x ^ 2 + ε := by nlinarith [sq_nonneg x]
  exact div_pos hε (pow_pos (Real.sqrt_pos.2 hpos) 3)

/-- For `0 < ε`, `smoothAbs ε` is strictly convex on all of `ℝ`. -/
theorem strictConvexOn_smoothAbs {ε : ℝ} (hε : 0 < ε) :
    StrictConvexOn ℝ Set.univ (smoothAbs ε) := by
  have hcont : Continuous (smoothAbs ε) :=
    continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_smoothAbs hε x).continuousAt
  refine strictConvexOn_univ_of_deriv2_pos hcont fun x ↦ ?_
  simpa [Function.iterate_succ_apply'] using deriv_deriv_smoothAbs_pos hε x

end SmoothLpCost

/-! ### Distortion-Sensitive Near-Isometry Cost Function -/

section DistortionCost

variable {E : Type*} [NormedAddCommGroup E]

/-- Pairwise distortion penalty term
`(1 / N²) * ∑ i, ∑ j ∈ univ.erase i, (‖y i - y j‖² / (‖x i - x j‖² + ε²) - 1)²`. -/
noncomputable def distortionTerm {N : ℕ} (ε : ℝ) (x y : Fin N → E) : ℝ :=
  (1 / (N : ℝ) ^ 2) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      (‖y i - y j‖ ^ 2 / (‖x i - x j‖ ^ 2 + ε ^ 2) - 1) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2104_14329.distortionTerm`. -/
theorem distortionTerm_def {N : ℕ} (ε : ℝ) (x y : Fin N → E) :
    distortionTerm ε x y =
      (1 / (N : ℝ) ^ 2) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (‖y i - y j‖ ^ 2 / (‖x i - x j‖ ^ 2 + ε ^ 2) - 1) ^ 2 := by
  rfl

/-- Distortion-sensitive near-isometry cost function combining pairwise distance distortion with an
`L²` anchoring penalty weighted by `ω`. -/
noncomputable def distortionCost {N : ℕ} (ε ω : ℝ) (x y : Fin N → E) : ℝ :=
  distortionTerm ε x y + ω * (1 / (N : ℝ)) * ∑ i : Fin N, ‖y i - x i‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2104_14329.distortionCost`. -/
theorem distortionCost_def {N : ℕ} (ε ω : ℝ) (x y : Fin N → E) :
    distortionCost ε ω x y =
      (1 / (N : ℝ) ^ 2) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (‖y i - y j‖ ^ 2 / (‖x i - x j‖ ^ 2 + ε ^ 2) - 1) ^ 2 +
        ω * (1 / (N : ℝ)) * ∑ i : Fin N, ‖y i - x i‖ ^ 2 := by
  rfl

/-- The distortion term is always nonnegative. -/
theorem distortionTerm_nonneg {N : ℕ} (ε : ℝ) (x y : Fin N → E) :
    0 ≤ distortionTerm ε x y := by
  rw [distortionTerm_def]
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- The distortion-sensitive cost is nonnegative whenever `0 ≤ ω`. -/
theorem distortionCost_nonneg {N : ℕ} {ε ω : ℝ} (hω : 0 ≤ ω) (x y : Fin N → E) :
    0 ≤ distortionCost ε ω x y := by
  rw [distortionCost_def]
  have h1 : 0 ≤ distortionTerm ε x y := distortionTerm_nonneg ε x y
  rw [distortionTerm_def] at h1
  have h2 : 0 ≤ ω * (1 / (N : ℝ)) * ∑ i : Fin N, ‖y i - x i‖ ^ 2 :=
    mul_nonneg (mul_nonneg hω (by positivity))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  exact add_nonneg h1 h2

/-- Under an isometry `f : E → E` applied to an injective configuration `x` (or for any `x` with
`ε ≠ 0`), the distortion term simplifies to the exact regularization residual
`(1 / N²) * ∑ i, ∑ j ∈ univ.erase i, (ε² / (‖x i - x j‖² + ε²))²`. -/
theorem distortionTerm_comp_isometry {N : ℕ} (ε : ℝ) {x : Fin N → E}
    (hx : Function.Injective x) {f : E → E} (hf : Isometry f) :
    distortionTerm ε x (f ∘ x) =
      (1 / (N : ℝ) ^ 2) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          (ε ^ 2 / (‖x i - x j‖ ^ 2 + ε ^ 2)) ^ 2 := by
  rw [distortionTerm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hdist : ‖f (x i) - f (x j)‖ = ‖x i - x j‖ := by
    simpa [dist_eq_norm] using hf.dist_eq (x i) (x j)
  have hne : ‖x i - x j‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact fun h ↦ hji (hx h).symm
  have hdenom : ‖x i - x j‖ ^ 2 + ε ^ 2 ≠ 0 := by
    have hpos : 0 < ‖x i - x j‖ ^ 2 := sq_pos_of_ne_zero hne
    linarith [sq_nonneg ε]
  change (‖f (x i) - f (x j)‖ ^ 2 / (‖x i - x j‖ ^ 2 + ε ^ 2) - 1) ^ 2 =
    (ε ^ 2 / (‖x i - x j‖ ^ 2 + ε ^ 2)) ^ 2
  rw [hdist]
  have hfrac :
      ‖x i - x j‖ ^ 2 / (‖x i - x j‖ ^ 2 + ε ^ 2) - 1 =
        -(ε ^ 2 / (‖x i - x j‖ ^ 2 + ε ^ 2)) := by
    field_simp [hdenom]
    ring
  rw [hfrac, neg_sq]

/-- Isometry invariance at `ε = 0`: if `f` is an isometry and `x` is injective, the distortion
term vanishes identically. -/
theorem distortionTerm_zero_comp_isometry {N : ℕ} {x : Fin N → E}
    (hx : Function.Injective x) {f : E → E} (hf : Isometry f) :
    distortionTerm 0 x (f ∘ x) = 0 := by
  rw [distortionTerm_comp_isometry 0 hx hf]
  simp

/-- Rigid translation evaluation: if `y i = x i + v` for a constant shift `v : E`, then for
`ε = 0`, `0 < N`, and injective `x`, the distortion-sensitive cost reduces strictly to the
anchoring term `ω * ‖v‖ ^ 2`. -/
theorem distortionCost_zero_add_const {N : ℕ} (hN : 0 < N) (ω : ℝ) {x : Fin N → E}
    (hx : Function.Injective x) (v : E) :
    distortionCost 0 ω x (fun i ↦ x i + v) = ω * ‖v‖ ^ 2 := by
  have hterm : distortionTerm 0 x (fun i ↦ x i + v) = 0 := by
    rw [distortionTerm_def]
    have hsum0 :
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            (‖(x i + v) - (x j + v)‖ ^ 2 / (‖x i - x j‖ ^ 2 + (0 : ℝ) ^ 2) - 1) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hne : ‖x i - x j‖ ≠ 0 := by
        rw [norm_ne_zero_iff, sub_ne_zero]
        exact fun h ↦ hji (hx h).symm
      have hsqne : ‖x i - x j‖ ^ 2 ≠ 0 := pow_ne_zero 2 hne
      have hsub : (x i + v) - (x j + v) = x i - x j := by abel
      rw [hsub, zero_pow two_ne_zero, add_zero, div_self hsqne, sub_self, zero_pow two_ne_zero]
    rw [hsum0, mul_zero]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [distortionCost_def, ← distortionTerm_def, hterm, zero_add]
  have hsum : ∑ i : Fin N, ‖x i + v - x i‖ ^ 2 = (N : ℝ) * ‖v‖ ^ 2 := by
    simp only [add_sub_cancel_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum]
  field_simp [hNne]

/-- Unique zero characterization: for `0 < N`, `0 < ω`, and injective `x`, the unregularized
distortion-sensitive cost vanishes if and only if `y = x`. -/
theorem distortionCost_zero_eq_zero_iff {N : ℕ} (hN : 0 < N) {ω : ℝ} (hω : 0 < ω)
    {x y : Fin N → E} (hx : Function.Injective x) :
    distortionCost 0 ω x y = 0 ↔ y = x := by
  constructor
  · intro hzero
    have hterm_nonneg : 0 ≤ distortionTerm 0 x y := distortionTerm_nonneg 0 x y
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hanchor_nonneg : 0 ≤ ω * (1 / (N : ℝ)) * ∑ i : Fin N, ‖y i - x i‖ ^ 2 :=
      mul_nonneg (mul_nonneg hω.le (by positivity))
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hanchor_zero : ω * (1 / (N : ℝ)) * ∑ i : Fin N, ‖y i - x i‖ ^ 2 = 0 := by
      rw [distortionCost_def, ← distortionTerm_def] at hzero
      linarith
    have hcoeff_ne : ω * (1 / (N : ℝ)) ≠ 0 :=
      mul_ne_zero hω.ne' (one_div_ne_zero hNpos.ne')
    have hsum_zero : ∑ i : Fin N, ‖y i - x i‖ ^ 2 = 0 :=
      (mul_eq_zero.1 hanchor_zero).resolve_left hcoeff_ne
    ext i
    have hi : ‖y i - x i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 hsum_zero i (Finset.mem_univ i)
    have hnorm : ‖y i - x i‖ = 0 := sq_eq_zero_iff.1 hi
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)
  · rintro rfl
    have h := distortionCost_zero_add_const hN ω hx 0
    simpa using h

end DistortionCost

/-! ### Unit Sphere `S²`, Spherical Coordinates, and Haversine Geodesic Distance -/

section HaversineSphere

/-- Bridge from geographic coordinates `(lat, lon)` via `Geometry.Sphere.unitNormal` to a point
on the canonical unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
noncomputable def unitSpherePoint (lat lon : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 (unitNormal lat lon), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 (unitNormal lat lon)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hdot := unitNormal_dot_self lat lon
      rw [Matrix.vec3_dotProduct] at hdot
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      linarith [sq (unitNormal lat lon 0), sq (unitNormal lat lon 1), sq (unitNormal lat lon 2)]
    nlinarith [norm_nonneg (WithLp.toLp 2 (unitNormal lat lon))]⟩

/-- Definitional unfolding of `Papers.arxiv_2104_14329.unitSpherePoint`. -/
theorem coe_unitSpherePoint (lat lon : ℝ) :
    (unitSpherePoint lat lon : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 (unitNormal lat lon) := by
  rfl

/-- Ambient inner product of two geographic unit-sphere points equals the Euclidean dot product of
their `unitNormal` vectors. -/
@[simp, grind =]
theorem inner_unitSpherePoint (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    ⟪(unitSpherePoint lat₁ lon₁ : EuclideanSpace ℝ (Fin 3)),
      (unitSpherePoint lat₂ lon₂ : EuclideanSpace ℝ (Fin 3))⟫ =
      unitNormal lat₁ lon₁ ⬝ᵥ unitNormal lat₂ lon₂ := by
  rw [coe_unitSpherePoint, coe_unitSpherePoint, PiLp.inner_apply, Matrix.vec3_dotProduct]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- Argument inside the square root of the Haversine formula:
`sin²((lat₁ - lat₂) / 2) + cos lat₁ cos lat₂ sin²((lon₁ - lon₂) / 2)`. -/
noncomputable def haversineArg (lat₁ lon₁ lat₂ lon₂ : ℝ) : ℝ :=
  Real.sin ((lat₁ - lat₂) / 2) ^ 2 +
    Real.cos lat₁ * Real.cos lat₂ * Real.sin ((lon₁ - lon₂) / 2) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2104_14329.haversineArg`. -/
theorem haversineArg_def (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineArg lat₁ lon₁ lat₂ lon₂ =
      Real.sin ((lat₁ - lat₂) / 2) ^ 2 +
        Real.cos lat₁ * Real.cos lat₂ * Real.sin ((lon₁ - lon₂) / 2) ^ 2 := by
  rfl

/-- Haversine geodesic distance `2 arcsin √(haversineArg lat₁ lon₁ lat₂ lon₂)` on the unit
`2`-sphere `S²`. -/
noncomputable def haversineDist (lat₁ lon₁ lat₂ lon₂ : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sqrt (haversineArg lat₁ lon₁ lat₂ lon₂))

/-- Definitional unfolding of `Papers.arxiv_2104_14329.haversineDist`. -/
theorem haversineDist_def (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineDist lat₁ lon₁ lat₂ lon₂ =
      2 * Real.arcsin (Real.sqrt (haversineArg lat₁ lon₁ lat₂ lon₂)) := by
  rfl

/-- Exact trigonometric identity relating the Haversine argument to the dot product of
`Geometry.Sphere.unitNormal` vectors:
`haversineArg lat₁ lon₁ lat₂ lon₂ = (1 - unitNormal lat₁ lon₁ ⬝ᵥ unitNormal lat₂ lon₂) / 2`. -/
theorem haversineArg_eq_one_sub_dot_div_two (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineArg lat₁ lon₁ lat₂ lon₂ =
      (1 - unitNormal lat₁ lon₁ ⬝ᵥ unitNormal lat₂ lon₂) / 2 := by
  have hhalf_lat : Real.sin ((lat₁ - lat₂) / 2) ^ 2 = (1 - Real.cos (lat₁ - lat₂)) / 2 := by
    have hc := Real.cos_two_mul ((lat₁ - lat₂) / 2)
    have h2 : 2 * ((lat₁ - lat₂) / 2) = lat₁ - lat₂ := by ring
    rw [h2] at hc
    linarith [Real.sin_sq_add_cos_sq ((lat₁ - lat₂) / 2)]
  have hhalf_lon : Real.sin ((lon₁ - lon₂) / 2) ^ 2 = (1 - Real.cos (lon₁ - lon₂)) / 2 := by
    have hc := Real.cos_two_mul ((lon₁ - lon₂) / 2)
    have h2 : 2 * ((lon₁ - lon₂) / 2) = lon₁ - lon₂ := by ring
    rw [h2] at hc
    linarith [Real.sin_sq_add_cos_sq ((lon₁ - lon₂) / 2)]
  rw [haversineArg_def, hhalf_lat, hhalf_lon, unitNormal_def, unitNormal_def,
    Matrix.vec3_dotProduct, Real.cos_sub, Real.cos_sub]
  dsimp only [Matrix.cons_val]
  ring

/-- The Haversine argument always lies in `[0, 1]` for all real angles `lat₁, lon₁, lat₂, lon₂`. -/
theorem haversineArg_mem_Icc (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineArg lat₁ lon₁ lat₂ lon₂ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [haversineArg_eq_one_sub_dot_div_two]
  have hcs : |⟪(unitSpherePoint lat₁ lon₁ : EuclideanSpace ℝ (Fin 3)),
      (unitSpherePoint lat₂ lon₂ : EuclideanSpace ℝ (Fin 3))⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm
      (unitSpherePoint lat₁ lon₁ : EuclideanSpace ℝ (Fin 3))
      (unitSpherePoint lat₂ lon₂ : EuclideanSpace ℝ (Fin 3))
    rw [mem_sphere_zero_iff_norm.1 (unitSpherePoint lat₁ lon₁).2,
      mem_sphere_zero_iff_norm.1 (unitSpherePoint lat₂ lon₂).2, mul_one] at h
    exact h
  rw [inner_unitSpherePoint, abs_le] at hcs
  exact ⟨by linarith [hcs.2], by linarith [hcs.1]⟩

/-- The Haversine formula equals the intrinsic spherical geodesic distance
`Metric.sphericalDist 1` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem haversineDist_eq_sphericalDist (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineDist lat₁ lon₁ lat₂ lon₂ =
      Metric.sphericalDist 1 (unitSpherePoint lat₁ lon₁) (unitSpherePoint lat₂ lon₂) := by
  have hmem := haversineArg_mem_Icc lat₁ lon₁ lat₂ lon₂
  have hsq_nonneg : 0 ≤ Real.sqrt (haversineArg lat₁ lon₁ lat₂ lon₂) := Real.sqrt_nonneg _
  have hsq_le_one : Real.sqrt (haversineArg lat₁ lon₁ lat₂ lon₂) ≤ 1 := by
    calc
      Real.sqrt (haversineArg lat₁ lon₁ lat₂ lon₂) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hmem.2
      _ = 1 := Real.sqrt_one
  have hhalf_nonneg : 0 ≤ Real.arcsin (Real.sqrt (haversineArg lat₁ lon₁ lat₂ lon₂)) :=
    Real.arcsin_nonneg.2 hsq_nonneg
  have hhalf_le : Real.arcsin (Real.sqrt (haversineArg lat₁ lon₁ lat₂ lon₂)) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  have hcos :
      Real.cos (haversineDist lat₁ lon₁ lat₂ lon₂) =
        unitNormal lat₁ lon₁ ⬝ᵥ unitNormal lat₂ lon₂ := by
    rw [haversineDist_def, Real.cos_two_mul']
    have hsin : Real.sin (Real.arcsin (Real.sqrt (haversineArg lat₁ lon₁ lat₂ lon₂))) =
        Real.sqrt (haversineArg lat₁ lon₁ lat₂ lon₂) :=
      Real.sin_arcsin (by linarith) hsq_le_one
    have hpyth := Real.sin_sq_add_cos_sq
      (Real.arcsin (Real.sqrt (haversineArg lat₁ lon₁ lat₂ lon₂)))
    have hsin2 : Real.sin (Real.arcsin (Real.sqrt (haversineArg lat₁ lon₁ lat₂ lon₂))) ^ 2 =
        haversineArg lat₁ lon₁ lat₂ lon₂ := by
      rw [hsin, Real.sq_sqrt hmem.1]
    have harg := haversineArg_eq_one_sub_dot_div_two lat₁ lon₁ lat₂ lon₂
    linarith
  rw [Metric.sphericalDist_one, InnerProductGeometry.angle,
    mem_sphere_zero_iff_norm.1 (unitSpherePoint lat₁ lon₁).2,
    mem_sphere_zero_iff_norm.1 (unitSpherePoint lat₂ lon₂).2,
    mul_one, div_one, inner_unitSpherePoint, ← hcos]
  have hnonneg : 0 ≤ haversineDist lat₁ lon₁ lat₂ lon₂ := by
    rw [haversineDist_def]
    linarith [hhalf_nonneg]
  have hlepi : haversineDist lat₁ lon₁ lat₂ lon₂ ≤ Real.pi := by
    rw [haversineDist_def]
    linarith [hhalf_le]
  exact (Real.arccos_cos hnonneg hlepi).symm

/-- Nonnegativity of Haversine geodesic distance. -/
theorem haversineDist_nonneg (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    0 ≤ haversineDist lat₁ lon₁ lat₂ lon₂ := by
  rw [haversineDist_eq_sphericalDist]
  exact Metric.sphericalDist_nonneg zero_le_one _ _

/-- Upper bound `haversineDist ≤ π`. -/
theorem haversineDist_le_pi (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineDist lat₁ lon₁ lat₂ lon₂ ≤ Real.pi := by
  rw [haversineDist_eq_sphericalDist]
  simpa using Metric.sphericalDist_le_mul_pi zero_le_one
    (unitSpherePoint lat₁ lon₁) (unitSpherePoint lat₂ lon₂)

/-- Symmetry of Haversine geodesic distance. -/
theorem haversineDist_comm (lat₁ lon₁ lat₂ lon₂ : ℝ) :
    haversineDist lat₁ lon₁ lat₂ lon₂ = haversineDist lat₂ lon₂ lat₁ lon₁ := by
  rw [haversineDist_eq_sphericalDist, haversineDist_eq_sphericalDist, Metric.sphericalDist_comm]

/-- Self-distance vanishes. -/
@[simp, grind =]
theorem haversineDist_self (lat lon : ℝ) : haversineDist lat lon lat lon = 0 := by
  rw [haversineDist_eq_sphericalDist]
  exact Metric.sphericalDist_self zero_le_one _

/-- Triangle inequality for Haversine geodesic distance. -/
theorem haversineDist_triangle (lat₁ lon₁ lat₂ lon₂ lat₃ lon₃ : ℝ) :
    haversineDist lat₁ lon₁ lat₃ lon₃ ≤
      haversineDist lat₁ lon₁ lat₂ lon₂ + haversineDist lat₂ lon₂ lat₃ lon₃ := by
  rw [haversineDist_eq_sphericalDist, haversineDist_eq_sphericalDist,
    haversineDist_eq_sphericalDist]
  exact Metric.sphericalDist_triangle zero_le_one _ _ _

/-- Every equatorial point `(0, lon)` has spherical distance `π / 2` from the north pole
`(π / 2, lon₁)` regardless of longitude. -/
@[simp, grind =]
theorem haversineDist_northPole_equator (lon₁ lon : ℝ) :
    haversineDist (Real.pi / 2) lon₁ 0 lon = Real.pi / 2 := by
  rw [haversineDist_eq_sphericalDist, Metric.sphericalDist_one, InnerProductGeometry.angle,
    mem_sphere_zero_iff_norm.1 (unitSpherePoint _ _).2,
    mem_sphere_zero_iff_norm.1 (unitSpherePoint _ _).2,
    mul_one, div_one, inner_unitSpherePoint, unitNormal_def, unitNormal_def,
    Matrix.vec3_dotProduct]
  simp

/-- Every equatorial point `(0, lon)` has spherical distance `π / 2` from the south pole
`(-π / 2, lon₂)` regardless of longitude. -/
@[simp, grind =]
theorem haversineDist_southPole_equator (lon₂ lon : ℝ) :
    haversineDist (-Real.pi / 2) lon₂ 0 lon = Real.pi / 2 := by
  rw [haversineDist_eq_sphericalDist, Metric.sphericalDist_one, InnerProductGeometry.angle,
    mem_sphere_zero_iff_norm.1 (unitSpherePoint _ _).2,
    mem_sphere_zero_iff_norm.1 (unitSpherePoint _ _).2,
    mul_one, div_one, inner_unitSpherePoint, unitNormal_def, unitNormal_def,
    Matrix.vec3_dotProduct]
  simp [neg_div]

private lemma haversineDist_same_lon_of_abs_le_pi {lat₁ lat₂ lon : ℝ}
    (h : |lat₁ - lat₂| ≤ Real.pi) :
    haversineDist lat₁ lon lat₂ lon = |lat₁ - lat₂| := by
  rw [haversineDist_def, haversineArg_def]
  have hsin0 : Real.sin ((lon - lon) / 2) = 0 := by simp
  rw [hsin0, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs]
  have habs_le : |(lat₁ - lat₂) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    linarith
  have hsin_eq : |Real.sin ((lat₁ - lat₂) / 2)| = Real.sin |(lat₁ - lat₂) / 2| := by
    rcases le_total 0 ((lat₁ - lat₂) / 2) with hnn | hnp
    · rw [abs_of_nonneg hnn]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by
        have hle : (lat₁ - lat₂) / 2 ≤ Real.pi / 2 := by rwa [abs_of_nonneg hnn] at habs_le
        linarith [Real.pi_pos]))
    · rw [abs_of_nonpos hnp, Real.sin_neg]
      have hneg_nn : 0 ≤ -((lat₁ - lat₂) / 2) := by linarith
      have hneg_le : -((lat₁ - lat₂) / 2) ≤ Real.pi / 2 := by
        rwa [abs_of_nonpos hnp] at habs_le
      have hsin_nn : 0 ≤ Real.sin (-((lat₁ - lat₂) / 2)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hneg_nn (by linarith [Real.pi_pos])
      rw [Real.sin_neg] at hsin_nn
      rw [abs_of_nonpos (by linarith)]
  rw [hsin_eq, Real.arcsin_sin (by linarith [abs_nonneg ((lat₁ - lat₂) / 2)]) habs_le,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  ring

/-- On a fixed meridian `lon`, the distance from `(lat, lon)` with `lat ∈ [-π/2, π/2]` to the
equatorial point `(0, lon)` equals `|lat|`. -/
theorem haversineDist_lat_equator {lat : ℝ} (hlat : lat ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (lon : ℝ) :
    haversineDist lat lon 0 lon = |lat| := by
  have h := haversineDist_same_lon_of_abs_le_pi (lat₁ := lat) (lat₂ := 0) (lon := lon) (by
    rw [sub_zero, abs_le]
    exact ⟨by linarith [hlat.1, Real.pi_pos], by linarith [hlat.2, Real.pi_pos]⟩)
  simpa using h

/-- On a fixed meridian `lon`, the distance from `(-lat, lon)` with `lat ∈ [-π/2, π/2]` to the
equatorial point `(0, lon)` equals `|lat|`. -/
theorem haversineDist_neg_lat_equator {lat : ℝ}
    (hlat : lat ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) (lon : ℝ) :
    haversineDist (-lat) lon 0 lon = |lat| := by
  have hneg : -lat ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [hlat.2], by linarith [hlat.1]⟩
  simpa using haversineDist_lat_equator hneg lon

/-- For opposite-hemisphere points `(lat, lon)` and `(-lat, lon)` with `lat ∈ [-π/2, π/2]`, their
geodesic distance is `2 * |lat|`, so `(0, lon)` is their exact geodesic midpoint. -/
theorem haversineDist_neg_lat_same_lon {lat : ℝ}
    (hlat : lat ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) (lon : ℝ) :
    haversineDist lat lon (-lat) lon = 2 * |lat| := by
  have h := haversineDist_same_lon_of_abs_le_pi (lat₁ := lat) (lat₂ := -lat) (lon := lon) (by
    rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have habs : |lat| ≤ Real.pi / 2 := abs_le.2 ⟨by linarith [hlat.1], hlat.2⟩
    linarith)
  rw [h, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]

/-- Witness for the latitude-longitude prose swap: evaluating `haversineDist` with longitude and
latitude interchanged at `(lat = 0, lon = π / 2)` and `(lat = π / 2, lon = π / 2)` gives `0`,
whereas their actual spherical geodesic distance is `π / 2`. -/
theorem haversineDist_swapped_args_witness :
    haversineDist (Real.pi / 2) 0 (Real.pi / 2) (Real.pi / 2) = 0 ∧
      haversineDist 0 (Real.pi / 2) (Real.pi / 2) (Real.pi / 2) = Real.pi / 2 := by
  constructor
  · rw [haversineDist_def, haversineArg_def]
    simp
  · rw [haversineDist_comm, haversineDist_northPole_equator]

end HaversineSphere

/-! ### Rodrigues Half-Turn Reflections and Invertible Dynamics on `S²` -/

section RodriguesHalfTurn

/-- Rodrigues half-turn matrix `Matrix.rodrigues v π = I + 2 K(v)²` representing the `180°`
rotation about the axis `v` (when `v` is a unit vector). -/
noncomputable def rodriguesHalfTurn (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.rodrigues v Real.pi

/-- Definitional unfolding of `Papers.arxiv_2104_14329.rodriguesHalfTurn`. -/
theorem rodriguesHalfTurn_def (v : Fin 3 → ℝ) :
    rodriguesHalfTurn v = Matrix.rodrigues v Real.pi := by
  rfl

/-- Explicit matrix formula `I + 2 K(v)²` for the Rodrigues half-turn in terms of the canonical
skew-symmetric cross-product matrix `TauCeti.crossProductMatrix ℝ v`. -/
theorem rodriguesHalfTurn_eq_one_add_two_smul_sq (v : Fin 3 → ℝ) :
    rodriguesHalfTurn v = 1 + (2 : ℝ) • (TauCeti.crossProductMatrix ℝ v) ^ 2 := by
  rw [rodriguesHalfTurn_def, Matrix.rodrigues_def, Real.sin_pi, Real.cos_pi, zero_smul, add_zero,
    sq]
  norm_num

/-- Action of the Rodrigues half-turn on vectors: for any unit vector `v` (`v · v = 1`),
`(I + 2 K(v)²) w = 2 (v · w) v - w`. -/
theorem rodriguesHalfTurn_mulVec {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (w : Fin 3 → ℝ) :
    rodriguesHalfTurn v *ᵥ w = (2 * (v ⬝ᵥ w)) • v - w := by
  rw [rodriguesHalfTurn_def, Matrix.rodrigues_mulVec_of_unit hv Real.pi w, Real.cos_pi, Real.sin_pi]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Rodrigues half-turn matrix is symmetric: `(I + 2 K(v)²)ᵀ = I + 2 K(v)²`. -/
@[simp, grind =]
theorem rodriguesHalfTurn_transpose (v : Fin 3 → ℝ) :
    (rodriguesHalfTurn v)ᵀ = rodriguesHalfTurn v := by
  rw [rodriguesHalfTurn_def, Matrix.rodrigues_transpose, ← Matrix.rodrigues_add_two_pi]
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hpi]

/-- For a unit axis `v` (`v · v = 1`), `rodriguesHalfTurn v` is an orthogonal involution:
`(I + 2 K(v)²) (I + 2 K(v)²) = I`. -/
theorem rodriguesHalfTurn_mul_self {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    rodriguesHalfTurn v * rodriguesHalfTurn v = 1 := by
  rw [rodriguesHalfTurn_def, ← Matrix.rodrigues_add hv, ← two_mul, Matrix.rodrigues_two_pi]

/-- For a unit axis `v` (`v · v = 1`), `rodriguesHalfTurn v` belongs to the special orthogonal
group `SO(3)`. -/
theorem rodriguesHalfTurn_mem_specialOrthogonalGroup {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    rodriguesHalfTurn v ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.rodrigues_mem_specialOrthogonalGroup hv Real.pi

/-- For a unit axis `v` (`v · v = 1`), `rodriguesHalfTurn v` has determinant `1`, hence belongs to
`SO(3)`. -/
theorem rodriguesHalfTurn_det {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    (rodriguesHalfTurn v).det = 1 :=
  (rodriguesHalfTurn_mem_specialOrthogonalGroup hv).2

/-- For a unit axis `v` (`v · v = 1`), `rodriguesHalfTurn v` preserves the Euclidean dot product
(hence norms and the unit sphere `S²`). -/
theorem rodriguesHalfTurn_dotProduct {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (u w : Fin 3 → ℝ) :
    (rodriguesHalfTurn v *ᵥ u) ⬝ᵥ (rodriguesHalfTurn v *ᵥ w) = u ⬝ᵥ w := by
  rw [rodriguesHalfTurn_mulVec hv, rodriguesHalfTurn_mulVec hv]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hv,
    mul_one]
  rw [dotProduct_comm u v]
  ring

/-- Axis bisecting the meridian angle between the north pole `![0, 0, 1]` and
`unitNormal lat lon`, at latitude `(lat + π / 2) / 2` and longitude `lon`. -/
noncomputable def bisectorAxis (lat lon : ℝ) : Fin 3 → ℝ :=
  unitNormal ((lat + Real.pi / 2) / 2) lon

/-- Definitional unfolding of `Papers.arxiv_2104_14329.bisectorAxis`. -/
theorem bisectorAxis_def (lat lon : ℝ) :
    bisectorAxis lat lon = unitNormal ((lat + Real.pi / 2) / 2) lon := by
  rfl

/-- The bisector axis is a unit vector for all `(lat, lon)`. -/
@[simp, grind =]
theorem bisectorAxis_dot_self (lat lon : ℝ) :
    bisectorAxis lat lon ⬝ᵥ bisectorAxis lat lon = 1 :=
  unitNormal_dot_self _ _

/-- The Rodrigues half-turn about `bisectorAxis lat lon` maps the north pole `![0, 0, 1]` to
`unitNormal lat lon`. -/
theorem rodriguesHalfTurn_bisectorAxis_northPole (lat lon : ℝ) :
    rodriguesHalfTurn (bisectorAxis lat lon) *ᵥ ![0, 0, 1] = unitNormal lat lon := by
  rw [rodriguesHalfTurn_mulVec (bisectorAxis_dot_self lat lon)]
  have hdot : bisectorAxis lat lon ⬝ᵥ ![0, 0, 1] = Real.sin ((lat + Real.pi / 2) / 2) := by
    rw [bisectorAxis_def, unitNormal_def, Matrix.vec3_dotProduct]
    simp
  rw [hdot]
  have h2sin_cos : 2 * Real.sin ((lat + Real.pi / 2) / 2) * Real.cos ((lat + Real.pi / 2) / 2) =
      Real.cos lat := by
    have h1 := Real.sin_two_mul ((lat + Real.pi / 2) / 2)
    have h2 : 2 * ((lat + Real.pi / 2) / 2) = lat + Real.pi / 2 := by ring
    rw [h2, Real.sin_add_pi_div_two] at h1
    linarith
  have h2sin_sq : 2 * Real.sin ((lat + Real.pi / 2) / 2) ^ 2 - 1 = Real.sin lat := by
    have h1 := Real.cos_two_mul' ((lat + Real.pi / 2) / 2)
    have h2 : 2 * ((lat + Real.pi / 2) / 2) = lat + Real.pi / 2 := by ring
    rw [h2, Real.cos_add_pi_div_two] at h1
    linarith [Real.sin_sq_add_cos_sq ((lat + Real.pi / 2) / 2)]
  ext i
  fin_cases i
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bisectorAxis_def, unitNormal_def]
    change 2 * Real.sin ((lat + Real.pi / 2) / 2) *
        (Real.cos ((lat + Real.pi / 2) / 2) * Real.cos lon) - 0 = Real.cos lat * Real.cos lon
    linear_combination Real.cos lon * h2sin_cos
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bisectorAxis_def, unitNormal_def]
    change 2 * Real.sin ((lat + Real.pi / 2) / 2) *
        (Real.cos ((lat + Real.pi / 2) / 2) * Real.sin lon) - 0 = Real.cos lat * Real.sin lon
    linear_combination Real.sin lon * h2sin_cos
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bisectorAxis_def, unitNormal_def]
    change 2 * Real.sin ((lat + Real.pi / 2) / 2) * Real.sin ((lat + Real.pi / 2) / 2) - 1 =
      Real.sin lat
    linear_combination h2sin_sq

/-- By involution, the Rodrigues half-turn about `bisectorAxis lat lon` maps `unitNormal lat lon`
back to the north pole `![0, 0, 1]`. -/
theorem rodriguesHalfTurn_bisectorAxis_unitNormal (lat lon : ℝ) :
    rodriguesHalfTurn (bisectorAxis lat lon) *ᵥ unitNormal lat lon = ![0, 0, 1] := by
  rw [← rodriguesHalfTurn_bisectorAxis_northPole lat lon, Matrix.mulVec_mulVec,
    rodriguesHalfTurn_mul_self (bisectorAxis_dot_self lat lon), Matrix.one_mulVec]

/-- Tangent-plane transport: every vector `u` tangent to `S²` at the north pole
(`u · ![0, 0, 1] = 0`) is mapped by `rodriguesHalfTurn (bisectorAxis lat lon)` to a vector
tangent to `S²` at `unitNormal lat lon`. -/
theorem rodriguesHalfTurn_bisectorAxis_tangent (lat lon : ℝ) {u : Fin 3 → ℝ}
    (hu : u ⬝ᵥ ![0, 0, 1] = 0) :
    (rodriguesHalfTurn (bisectorAxis lat lon) *ᵥ u) ⬝ᵥ unitNormal lat lon = 0 := by
  rw [← rodriguesHalfTurn_bisectorAxis_northPole lat lon,
    rodriguesHalfTurn_dotProduct (bisectorAxis_dot_self lat lon), hu]

/-- Isometry on tangent planes: `rodriguesHalfTurn (bisectorAxis lat lon)` preserves inner products
(and hence norms) on vectors, mapping the tangent plane at the north pole isometrically onto the
tangent plane at `unitNormal lat lon`. -/
theorem rodriguesHalfTurn_bisectorAxis_tangent_dot (lat lon : ℝ) (u w : Fin 3 → ℝ) :
    (rodriguesHalfTurn (bisectorAxis lat lon) *ᵥ u) ⬝ᵥ
        (rodriguesHalfTurn (bisectorAxis lat lon) *ᵥ w) = u ⬝ᵥ w :=
  rodriguesHalfTurn_dotProduct (bisectorAxis_dot_self lat lon) u w

/-- Deterministic spherical coordinate update `(φ, θ) ↦ (φ, θ + sin θ + 1 / 2)` for the
hidden-variability time series on `S²`. -/
noncomputable def sphericalDetStep (φ θ : ℝ) : ℝ × ℝ :=
  (φ, θ + Real.sin θ + 1 / 2)

/-- Definitional unfolding of `Papers.arxiv_2104_14329.sphericalDetStep`. -/
theorem sphericalDetStep_def (φ θ : ℝ) :
    sphericalDetStep φ θ = (φ, θ + Real.sin θ + 1 / 2) := by
  rfl

/-- Full spherical time-series transition combining the deterministic coordinate update with the
hidden-variability perturbation `w` via the Rodrigues half-turn about
`bisectorAxis φ (θ + sin θ + 1 / 2)`. -/
noncomputable def sphericalTimeSeriesStep (φ θ : ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  rodriguesHalfTurn (bisectorAxis (sphericalDetStep φ θ).1 (sphericalDetStep φ θ).2) *ᵥ w

/-- Definitional unfolding of `Papers.arxiv_2104_14329.sphericalTimeSeriesStep`. -/
theorem sphericalTimeSeriesStep_def (φ θ : ℝ) (w : Fin 3 → ℝ) :
    sphericalTimeSeriesStep φ θ w =
      rodriguesHalfTurn (bisectorAxis φ (θ + Real.sin θ + 1 / 2)) *ᵥ w := by
  rfl

/-- Sphere preservation: if `w` lies on `S²` (`w · w = 1`), then `sphericalTimeSeriesStep φ θ w`
also lies on `S²`. -/
theorem sphericalTimeSeriesStep_dot_self (φ θ : ℝ) {w : Fin 3 → ℝ} (hw : w ⬝ᵥ w = 1) :
    sphericalTimeSeriesStep φ θ w ⬝ᵥ sphericalTimeSeriesStep φ θ w = 1 := by
  rw [sphericalTimeSeriesStep_def,
    rodriguesHalfTurn_dotProduct (bisectorAxis_dot_self _ _), hw]

/-- Exact inversion of the hidden-variability update: applying `sphericalTimeSeriesStep φ θ`
twice recovers `w`, enabling unique recovery of `w` from `(x^{n+1}, φ^n, θ^n)`. -/
@[simp, grind =]
theorem sphericalTimeSeriesStep_involutive (φ θ : ℝ) :
    Function.Involutive (sphericalTimeSeriesStep φ θ) := by
  intro w
  rw [sphericalTimeSeriesStep_def, sphericalTimeSeriesStep_def, Matrix.mulVec_mulVec,
    rodriguesHalfTurn_mul_self (bisectorAxis_dot_self _ _), Matrix.one_mulVec]

/-- Bijectivity of `sphericalTimeSeriesStep φ θ` in the hidden-variability vector `w`. -/
theorem sphericalTimeSeriesStep_bijective (φ θ : ℝ) :
    Function.Bijective (sphericalTimeSeriesStep φ θ) :=
  (sphericalTimeSeriesStep_involutive φ θ).bijective

end RodriguesHalfTurn

end Papers.arxiv_2104_14329
