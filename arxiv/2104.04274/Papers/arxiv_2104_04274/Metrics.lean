module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Temel Ermiş, Özcan Gelişgen, "Does The
   Monge Theorem Apply To Some Non-Euclidean Geometries ?", arXiv:2104.04274 (v1),
   https://arxiv.org/abs/2104.04274. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Planar $\alpha$-Metrics and Real/Complex $\ell_p$-Spaces

Foundational metric and normed-space structures for planar $\alpha$-geometry and finite-dimensional
real and complex $\ell_p$-geometry, together with explicit characterizations of metric circles in
the $\alpha$-plane and $\ell_p$-plane.

## Main declarations

* `Papers.arxiv_2104_04274.planePoint`, `Papers.arxiv_2104_04274.coordMaxDiff`,
  `Papers.arxiv_2104_04274.coordMinDiff`: planar point constructor on `Fin 2 → ℝ` and maximum
  and minimum absolute coordinate differences $\Delta_{AB}$ and $\delta_{AB}$.
* `Papers.arxiv_2104_04274.euclideanPlaneDist`, `Papers.arxiv_2104_04274.maxPlaneDist`,
  `Papers.arxiv_2104_04274.taxicabPlaneDist`, `Papers.arxiv_2104_04274.chineseCheckerDist`,
  `Papers.arxiv_2104_04274.alphaCoeff`, `Papers.arxiv_2104_04274.alphaPlaneDist`: planar
  Euclidean, maximum, taxicab, Chinese checker, and $\alpha$-metrics, convex-combination
  representation, special values at $\alpha = 0$ and $\alpha = \pi/4$, and the left limit as
  $\alpha \to (\pi/2)^-$.
* `Papers.arxiv_2104_04274.AlphaPlane`, `Papers.arxiv_2104_04274.alphaPoint`,
  `Papers.arxiv_2104_04274.alphaCoordLinearEquiv`, `Papers.arxiv_2104_04274.finrank_alphaPlane`:
  the $\alpha$-plane equipped with its two-dimensional real normed-space (Minkowski plane)
  structure for $\alpha \in [0, \pi/2)$.
* `Papers.arxiv_2104_04274.LpSpace`, `Papers.arxiv_2104_04274.ComplexLpSpace`,
  `Papers.arxiv_2104_04274.LpPlane`, `Papers.arxiv_2104_04274.lpCoordLinearEquiv`,
  `Papers.arxiv_2104_04274.lpPoint`, `Papers.arxiv_2104_04274.norm_lpSpace_ofReal`,
  `Papers.arxiv_2104_04274.tendsto_lpNorm_atTop`,
  `Papers.arxiv_2104_04274.norm_complexLpSpace_ofReal`,
  `Papers.arxiv_2104_04274.tendsto_complexLpNorm_atTop`,
  `Papers.arxiv_2104_04274.mem_sphere_alphaPlane_zero_iff`,
  `Papers.arxiv_2104_04274.mem_sphere_alphaPlane_pi_div_four_iff`,
  `Papers.arxiv_2104_04274.mem_sphere_lpPlane_top_iff`,
  `Papers.arxiv_2104_04274.mem_sphere_lpPlane_one_iff`,
  `Papers.arxiv_2104_04274.mem_sphere_lpPlane_two_iff`,
  `Papers.arxiv_2104_04274.alphaZeroEquivLpOne`: finite-dimensional real and complex
  $\ell_p$-spaces and $\ell_p$-planes, norm and metric formulas, $p \to \infty$ limits to the
  supremum norm, planar specializations and circle characterizations at $\alpha = 0, \pi/4$ and
  $p = \infty, 1, 2$, and the linear isometry between `AlphaPlane 0` and `LpPlane 1`.

## Source correspondence

* `bjourdoc.tex` (`arXiv:2104.04274v1`):
  - Section 1, lines 112–155 (Definition 1.1, Figure 1, and Minkowski $\alpha$-plane structure):
    `planePoint`, `coordMaxDiff`, `coordMinDiff`, `euclideanPlaneDist`, `maxPlaneDist`,
    `taxicabPlaneDist`, `chineseCheckerDist`, `alphaCoeff`, `alphaPlaneDist`, `AlphaPlane`.
  - Section 1, lines 173–192 (Definition 1.2, real and complex $\ell_p$-norms, $\ell_p$-metrics,
    and $p \to \infty$ limits): `LpSpace`, `ComplexLpSpace`, `LpPlane`, `norm_lpSpace_ofReal`,
    `dist_lpSpace_ofReal`, `norm_lpSpace_top_eq_sup'`, `tendsto_lpNorm_atTop`,
    `tendsto_lpNorm_atTop_sup'`, `norm_complexLpSpace_ofReal`, `dist_complexLpSpace_ofReal`,
    `norm_complexLpSpace_top_eq_sup'`, `tendsto_complexLpNorm_atTop`,
    `tendsto_complexLpNorm_atTop_sup'`.
  - Section 2, lines 193–222 (Figure 2, limiting/special cases $\alpha \to \pi/2$, $\alpha = 0$,
    $\alpha = \pi/4$, and $p = \infty, 1, 2$, and circle characterizations):
    `mem_sphere_alphaPlane_zero_iff`, `mem_sphere_alphaPlane_pi_div_four_iff`,
    `mem_sphere_lpPlane_top_iff`, `mem_sphere_lpPlane_one_iff`, `mem_sphere_lpPlane_two_iff`,
    `dist_lpPlane_top_eq_maxPlaneDist`, `dist_lpPlane_one_eq_taxicabPlaneDist`,
    `dist_lpPlane_two_eq_euclideanPlaneDist`, `alphaZeroEquivLpOne`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Metric Module Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2104_04274

/-! ### 1. Planar Coordinates and Coordinate Differences -/

/-- Construct a point $(x, y)$ in the coordinate plane $\mathrm{Fin}\, 2 \to \mathbb{R}$. -/
@[expose] def planePoint (x y : ℝ) : Fin 2 → ℝ := ![x, y]

/-- Unfolding equation for `planePoint`. -/
theorem planePoint_def (x y : ℝ) : planePoint x y = ![x, y] := rfl

/-- First coordinate of `planePoint x y`. -/
@[simp, grind =] theorem planePoint_zero (x y : ℝ) : planePoint x y 0 = x := rfl

/-- Second coordinate of `planePoint x y`. -/
@[simp, grind =] theorem planePoint_one (x y : ℝ) : planePoint x y 1 = y := rfl

/-- Two planar coordinate pairs are equal if and only if both coordinates agree. -/
theorem planePoint_ext_iff {x₁ y₁ x₂ y₂ : ℝ} :
    planePoint x₁ y₁ = planePoint x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩

/-- The origin $(0, 0)$ equals the zero function in $\mathrm{Fin}\, 2 \to \mathbb{R}$. -/
@[simp, grind =] theorem planePoint_zero_zero : planePoint 0 0 = 0 := by ext i; fin_cases i <;> rfl

/-- Componentwise addition of planar points. -/
@[simp, grind =] theorem planePoint_add (x₁ y₁ x₂ y₂ : ℝ) :
    planePoint x₁ y₁ + planePoint x₂ y₂ = planePoint (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl

/-- Componentwise subtraction of planar points. -/
@[simp, grind =] theorem planePoint_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planePoint x₁ y₁ - planePoint x₂ y₂ = planePoint (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl

/-- Componentwise negation of planar points. -/
@[simp, grind =] theorem planePoint_neg (x y : ℝ) : -planePoint x y = planePoint (-x) (-y) := by
  ext i; fin_cases i <;> rfl

/-- Componentwise scalar multiplication of planar points. -/
@[simp, grind =] theorem planePoint_smul (c x y : ℝ) :
    c • planePoint x y = planePoint (c * x) (c * y) := by
  ext i; fin_cases i <;> simp [planePoint]

/-- Reconstructing any point $A : \mathrm{Fin}\, 2 \to \mathbb{R}$ from its two coordinates. -/
@[simp] theorem planePoint_coords (A : Fin 2 → ℝ) : planePoint (A 0) (A 1) = A := by
  ext i; fin_cases i <;> rfl

/-- Maximum absolute coordinate difference $\Delta_{AB} = \max(|x_A - x_B|, |y_A - y_B|)$. -/
def coordMaxDiff (A B : Fin 2 → ℝ) : ℝ := max |A 0 - B 0| |A 1 - B 1|

/-- Unfolding equation for `coordMaxDiff`. -/
theorem coordMaxDiff_def (A B : Fin 2 → ℝ) :
    coordMaxDiff A B = max |A 0 - B 0| |A 1 - B 1| := by rfl

/-- Minimum absolute coordinate difference $\delta_{AB} = \min(|x_A - x_B|, |y_A - y_B|)$. -/
def coordMinDiff (A B : Fin 2 → ℝ) : ℝ := min |A 0 - B 0| |A 1 - B 1|

/-- Unfolding equation for `coordMinDiff`. -/
theorem coordMinDiff_def (A B : Fin 2 → ℝ) :
    coordMinDiff A B = min |A 0 - B 0| |A 1 - B 1| := by rfl

/-- Evaluation of `coordMaxDiff` on `planePoint` arguments. -/
@[simp, grind =] theorem coordMaxDiff_planePoint (x₁ y₁ x₂ y₂ : ℝ) :
    coordMaxDiff (planePoint x₁ y₁) (planePoint x₂ y₂) = max |x₁ - x₂| |y₁ - y₂| := by rfl

/-- Evaluation of `coordMinDiff` on `planePoint` arguments. -/
@[simp, grind =] theorem coordMinDiff_planePoint (x₁ y₁ x₂ y₂ : ℝ) :
    coordMinDiff (planePoint x₁ y₁) (planePoint x₂ y₂) = min |x₁ - x₂| |y₁ - y₂| := by rfl

/-- Nonnegativity of $\Delta_{AB}$. -/
theorem coordMaxDiff_nonneg (A B : Fin 2 → ℝ) : 0 ≤ coordMaxDiff A B := by
  rw [coordMaxDiff_def]; positivity

/-- Nonnegativity of $\delta_{AB}$. -/
theorem coordMinDiff_nonneg (A B : Fin 2 → ℝ) : 0 ≤ coordMinDiff A B := by
  rw [coordMinDiff_def]; positivity

/-- Symmetry of $\Delta_{AB}$. -/
theorem coordMaxDiff_comm (A B : Fin 2 → ℝ) : coordMaxDiff A B = coordMaxDiff B A := by
  simp only [coordMaxDiff_def, abs_sub_comm]

/-- Symmetry of $\delta_{AB}$. -/
theorem coordMinDiff_comm (A B : Fin 2 → ℝ) : coordMinDiff A B = coordMinDiff B A := by
  simp only [coordMinDiff_def, abs_sub_comm]

/-- Vanishing of $\Delta_{AA}$. -/
@[simp, grind =] theorem coordMaxDiff_self (A : Fin 2 → ℝ) : coordMaxDiff A A = 0 := by
  simp [coordMaxDiff_def]

/-- Vanishing of $\delta_{AA}$. -/
@[simp, grind =] theorem coordMinDiff_self (A : Fin 2 → ℝ) : coordMinDiff A A = 0 := by
  simp [coordMinDiff_def]

/-- Translation invariance of $\Delta_{AB}$ via difference with the origin. -/
theorem coordMaxDiff_eq_sub_zero (A B : Fin 2 → ℝ) : coordMaxDiff A B = coordMaxDiff (A - B) 0 := by
  simp [coordMaxDiff_def]

/-- Translation invariance of $\delta_{AB}$ via difference with the origin. -/
theorem coordMinDiff_eq_sub_zero (A B : Fin 2 → ℝ) : coordMinDiff A B = coordMinDiff (A - B) 0 := by
  simp [coordMinDiff_def]

/-- Negation invariance of $\Delta$ at the origin. -/
theorem coordMaxDiff_neg_zero (A : Fin 2 → ℝ) : coordMaxDiff (-A) 0 = coordMaxDiff A 0 := by
  simp [coordMaxDiff_def]

/-- Negation invariance of $\delta$ at the origin. -/
theorem coordMinDiff_neg_zero (A : Fin 2 → ℝ) : coordMinDiff (-A) 0 = coordMinDiff A 0 := by
  simp [coordMinDiff_def]

/-- Homogeneity of $\Delta$ with respect to scalar multiplication at the origin. -/
theorem coordMaxDiff_smul_zero (c : ℝ) (A : Fin 2 → ℝ) :
    coordMaxDiff (c • A) 0 = |c| * coordMaxDiff A 0 := by
  simp only [coordMaxDiff_def, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_zero, abs_mul]
  exact (mul_max_of_nonneg |A 0| |A 1| (abs_nonneg c)).symm

/-- Homogeneity of $\delta$ with respect to scalar multiplication at the origin. -/
theorem coordMinDiff_smul_zero (c : ℝ) (A : Fin 2 → ℝ) :
    coordMinDiff (c • A) 0 = |c| * coordMinDiff A 0 := by
  simp only [coordMinDiff_def, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_zero, abs_mul]
  exact (mul_min_of_nonneg |A 0| |A 1| (abs_nonneg c)).symm

/-- Order comparison $\delta_{AB} \le \Delta_{AB}$. -/
theorem coordMinDiff_le_coordMaxDiff (A B : Fin 2 → ℝ) : coordMinDiff A B ≤ coordMaxDiff A B :=
  min_le_max

/-- Vanishing of $\Delta_{AB}$ characterizes equality of points $A$ and $B$. -/
@[simp] theorem coordMaxDiff_eq_zero_iff {A B : Fin 2 → ℝ} : coordMaxDiff A B = 0 ↔ A = B := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 : |A 0 - B 0| ≤ 0 := by rw [← h, coordMaxDiff_def]; exact le_max_left _ _
    have h1 : |A 1 - B 1| ≤ 0 := by rw [← h, coordMaxDiff_def]; exact le_max_right _ _
    ext i; fin_cases i
    · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))
    · exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
  · rintro rfl; exact coordMaxDiff_self A

/-- Sum of $\Delta_{AB}$ and $\delta_{AB}$ equals the $\ell_1$ coordinate sum. -/
theorem coordMaxDiff_add_coordMinDiff (A B : Fin 2 → ℝ) :
    coordMaxDiff A B + coordMinDiff A B = |A 0 - B 0| + |A 1 - B 1| :=
  max_add_min |A 0 - B 0| |A 1 - B 1|

/-- Sum of squares of $\Delta_{AB}$ and $\delta_{AB}$ equals the squared Euclidean sum. -/
theorem coordMaxDiff_sq_add_coordMinDiff_sq (A B : Fin 2 → ℝ) :
    coordMaxDiff A B ^ 2 + coordMinDiff A B ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
  rw [coordMaxDiff_def, coordMinDiff_def]
  rcases le_total |A 0 - B 0| |A 1 - B 1| with h | h
  · rw [max_eq_right h, min_eq_left h, sq_abs, sq_abs, add_comm]
  · rw [max_eq_left h, min_eq_right h, sq_abs, sq_abs]

/-! ### 2. Planar Euclidean, Maximum, Taxicab, Chinese Checker, and $\alpha$-Distances -/

/-- Planar Euclidean distance $d_E(A, B) = (\Delta_{AB}^2 + \delta_{AB}^2)^{1/2}$. -/
noncomputable def euclideanPlaneDist (A B : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (coordMaxDiff A B ^ 2 + coordMinDiff A B ^ 2)

/-- Unfolding equation for `euclideanPlaneDist`. -/
theorem euclideanPlaneDist_def (A B : Fin 2 → ℝ) :
    euclideanPlaneDist A B = Real.sqrt (coordMaxDiff A B ^ 2 + coordMinDiff A B ^ 2) := by rfl

/-- Coordinate formula for `euclideanPlaneDist`. -/
theorem euclideanPlaneDist_eq_sqrt_coords (A B : Fin 2 → ℝ) :
    euclideanPlaneDist A B = Real.sqrt ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) := by
  rw [euclideanPlaneDist_def, coordMaxDiff_sq_add_coordMinDiff_sq]

/-- Agreement of `euclideanPlaneDist` with the distance on `PiLp 2`. -/
theorem euclideanPlaneDist_eq_dist_piLp_two (A B : Fin 2 → ℝ) :
    euclideanPlaneDist A B = dist (WithLp.toLp 2 A) (WithLp.toLp 2 B) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [PiLp.dist_eq_sum hp, euclideanPlaneDist_eq_sqrt_coords, Fin.sum_univ_two]
  simp only [Real.dist_eq, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]

/-- Planar maximum (Chebyshev) distance $d_M(A, B) = \Delta_{AB}$. -/
def maxPlaneDist (A B : Fin 2 → ℝ) : ℝ := coordMaxDiff A B

/-- Unfolding equation for `maxPlaneDist`. -/
theorem maxPlaneDist_def (A B : Fin 2 → ℝ) : maxPlaneDist A B = coordMaxDiff A B := by rfl

/-- Nonnegativity of `maxPlaneDist`. -/
theorem maxPlaneDist_nonneg (A B : Fin 2 → ℝ) : 0 ≤ maxPlaneDist A B :=
  coordMaxDiff_nonneg A B

/-- Vanishing of `maxPlaneDist` on identical points. -/
@[simp, grind =]
theorem maxPlaneDist_self (A : Fin 2 → ℝ) : maxPlaneDist A A = 0 :=
  coordMaxDiff_self A

/-- Symmetry of `maxPlaneDist`. -/
theorem maxPlaneDist_comm (A B : Fin 2 → ℝ) : maxPlaneDist A B = maxPlaneDist B A :=
  coordMaxDiff_comm A B

/-- Triangle inequality for `maxPlaneDist`. -/
theorem maxPlaneDist_triangle (A B C : Fin 2 → ℝ) :
    maxPlaneDist A C ≤ maxPlaneDist A B + maxPlaneDist B C := by
  simp only [maxPlaneDist_def, coordMaxDiff_def]
  refine max_le ?_ ?_
  · calc
      |A 0 - C 0| = |(A 0 - B 0) + (B 0 - C 0)| := by ring_nf
      _ ≤ |A 0 - B 0| + |B 0 - C 0| := abs_add_le _ _
      _ ≤ max |A 0 - B 0| |A 1 - B 1| + max |B 0 - C 0| |B 1 - C 1| :=
        add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc
      |A 1 - C 1| = |(A 1 - B 1) + (B 1 - C 1)| := by ring_nf
      _ ≤ |A 1 - B 1| + |B 1 - C 1| := abs_add_le _ _
      _ ≤ max |A 0 - B 0| |A 1 - B 1| + max |B 0 - C 0| |B 1 - C 1| :=
        add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Planar taxicab (Manhattan) distance $d_T(A, B) = |x_A - x_B| + |y_A - y_B|$. -/
def taxicabPlaneDist (A B : Fin 2 → ℝ) : ℝ := |A 0 - B 0| + |A 1 - B 1|

/-- Unfolding equation for `taxicabPlaneDist`. -/
theorem taxicabPlaneDist_def (A B : Fin 2 → ℝ) :
    taxicabPlaneDist A B = |A 0 - B 0| + |A 1 - B 1| := by rfl

/-- Decomposition $d_T(A, B) = \Delta_{AB} + \delta_{AB}$. -/
theorem taxicabPlaneDist_eq_add_diffs (A B : Fin 2 → ℝ) :
    taxicabPlaneDist A B = coordMaxDiff A B + coordMinDiff A B :=
  (coordMaxDiff_add_coordMinDiff A B).symm

/-- Nonnegativity of `taxicabPlaneDist`. -/
theorem taxicabPlaneDist_nonneg (A B : Fin 2 → ℝ) : 0 ≤ taxicabPlaneDist A B := by
  rw [taxicabPlaneDist_def]; positivity

/-- Vanishing of `taxicabPlaneDist` on identical points. -/
@[simp, grind =]
theorem taxicabPlaneDist_self (A : Fin 2 → ℝ) : taxicabPlaneDist A A = 0 := by
  simp [taxicabPlaneDist_def]

/-- Symmetry of `taxicabPlaneDist`. -/
theorem taxicabPlaneDist_comm (A B : Fin 2 → ℝ) : taxicabPlaneDist A B = taxicabPlaneDist B A := by
  simp only [taxicabPlaneDist_def, abs_sub_comm]

/-- Triangle inequality for `taxicabPlaneDist`. -/
theorem taxicabPlaneDist_triangle (A B C : Fin 2 → ℝ) :
    taxicabPlaneDist A C ≤ taxicabPlaneDist A B + taxicabPlaneDist B C := by
  simp only [taxicabPlaneDist_def]
  have h0 : |A 0 - C 0| ≤ |A 0 - B 0| + |B 0 - C 0| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (A 0 - B 0) (B 0 - C 0)
  have h1 : |A 1 - C 1| ≤ |A 1 - B 1| + |B 1 - C 1| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (A 1 - B 1) (B 1 - C 1)
  linarith

/-- Planar Chinese checker distance $d_{CC}(A, B) = \Delta_{AB} + (\sqrt{2} - 1)\delta_{AB}$. -/
noncomputable def chineseCheckerDist (A B : Fin 2 → ℝ) : ℝ :=
  coordMaxDiff A B + (Real.sqrt 2 - 1) * coordMinDiff A B

/-- Unfolding equation for `chineseCheckerDist`. -/
theorem chineseCheckerDist_def (A B : Fin 2 → ℝ) :
    chineseCheckerDist A B = coordMaxDiff A B + (Real.sqrt 2 - 1) * coordMinDiff A B := by rfl

/-- Angular weight $\sec\alpha - \tan\alpha$ appearing in the planar $\alpha$-metric. -/
noncomputable def alphaCoeff (α : ℝ) : ℝ := (Real.cos α)⁻¹ - Real.tan α

/-- Unfolding equation for `alphaCoeff`. -/
theorem alphaCoeff_def (α : ℝ) : alphaCoeff α = (Real.cos α)⁻¹ - Real.tan α := by rfl

/-- At $\alpha = 0$, the angular weight $\sec 0 - \tan 0$ equals $1$. -/
@[simp, grind =]
theorem alphaCoeff_zero : alphaCoeff 0 = 1 := by
  simp [alphaCoeff_def]

/-- At $\alpha = \pi / 4$, the angular weight $\sec(\pi/4) - \tan(\pi/4)$ equals $\sqrt{2} - 1$. -/
@[simp, grind =]
theorem alphaCoeff_pi_div_four : alphaCoeff (Real.pi / 4) = Real.sqrt 2 - 1 := by
  rw [alphaCoeff_def, Real.cos_pi_div_four, Real.tan_pi_div_four]
  have h2 : (Real.sqrt 2 / 2)⁻¹ = Real.sqrt 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    rw [inv_div]
    exact (div_eq_iff hne).mpr hsq.symm
  rw [h2]

/-- Strict positivity of $\cos\alpha$ for $\alpha \in [0, \pi/2)$. -/
private theorem cos_pos_of_mem_Ico_pi_div_two {α : ℝ} (hα : α ∈ Set.Ico 0 (Real.pi / 2)) :
    0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩

/-- Single-fraction form $\sec\alpha - \tan\alpha = (1 - \sin\alpha) / \cos\alpha$ for
$\alpha \in [0, \pi/2)$. -/
theorem alphaCoeff_eq_one_sub_sin_div_cos {α : ℝ} (hα : α ∈ Set.Ico 0 (Real.pi / 2)) :
    alphaCoeff α = (1 - Real.sin α) / Real.cos α := by
  have hcos : Real.cos α ≠ 0 := (cos_pos_of_mem_Ico_pi_div_two hα).ne'
  rw [eq_div_iff hcos, alphaCoeff_def, Real.tan_eq_sin_div_cos, sub_mul, inv_mul_cancel₀ hcos,
    div_mul_cancel₀ _ hcos]

/-- Nonnegativity of `alphaCoeff α` on $[0, \pi/2)$. -/
theorem alphaCoeff_nonneg {α : ℝ} (hα : α ∈ Set.Ico 0 (Real.pi / 2)) : 0 ≤ alphaCoeff α := by
  rw [alphaCoeff_eq_one_sub_sin_div_cos hα]
  exact div_nonneg (sub_nonneg.mpr (Real.sin_le_one α)) (cos_pos_of_mem_Ico_pi_div_two hα).le

/-- Upper bound `alphaCoeff α ≤ 1` on $[0, \pi/2)$. -/
theorem alphaCoeff_le_one {α : ℝ} (hα : α ∈ Set.Ico 0 (Real.pi / 2)) : alphaCoeff α ≤ 1 := by
  have hcos : 0 < Real.cos α := cos_pos_of_mem_Ico_pi_div_two hα
  rw [alphaCoeff_eq_one_sub_sin_div_cos hα, div_le_one hcos]
  have hsin : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_le_one α, Real.cos_le_one α]

/-- Strict positivity of `alphaCoeff α` on $(0, \pi/2)$. -/
theorem alphaCoeff_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < alphaCoeff α := by
  have hIco : α ∈ Set.Ico 0 (Real.pi / 2) := ⟨hα.1.le, hα.2⟩
  rw [alphaCoeff_eq_one_sub_sin_div_cos hIco]
  have hcos : 0 < Real.cos α := cos_pos_of_mem_Ico_pi_div_two hIco
  have hsin_lt : Real.sin α < 1 := by
    by_contra hge
    have hsin1 : Real.sin α = 1 := le_antisymm (Real.sin_le_one α) (not_lt.mp hge)
    nlinarith [Real.sin_sq_add_cos_sq α]
  exact div_pos (sub_pos.mpr hsin_lt) hcos

/-- Strict upper bound `alphaCoeff α < 1` on $(0, \pi/2)$. -/
theorem alphaCoeff_lt_one {α : ℝ} (hα : α ∈ Set.Ioo 0 (Real.pi / 2)) : alphaCoeff α < 1 := by
  have hIco : α ∈ Set.Ico 0 (Real.pi / 2) := ⟨hα.1.le, hα.2⟩
  rw [alphaCoeff_eq_one_sub_sin_div_cos hIco]
  have hcos : 0 < Real.cos α := cos_pos_of_mem_Ico_pi_div_two hIco
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
  rw [div_lt_one hcos]
  have hprod : 0 < 2 * Real.sin α * Real.cos α := by positivity
  have hsq_sum : (Real.sin α + Real.cos α) ^ 2 > 1 := by nlinarith [Real.sin_sq_add_cos_sq α]
  nlinarith [add_pos hsin hcos]

/-- Left-hand limit $\lim_{\alpha \to (\pi/2)^-} (\sec\alpha - \tan\alpha) = 0$. -/
theorem tendsto_alphaCoeff_pi_div_two :
    Filter.Tendsto alphaCoeff (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) := by
  have hpi2 : (0 : ℝ) < Real.pi / 2 := div_pos Real.pi_pos two_pos
  have h_eq : alphaCoeff =ᶠ[nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))]
      fun α ↦ Real.cos α / (1 + Real.sin α) := by
    have h_open : Set.Ioo 0 (Real.pi / 2) ∈ nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, hpi2, fun x hx ↦ ⟨hx.1, hx.2⟩⟩
    filter_upwards [h_open] with α hα
    rw [alphaCoeff_eq_one_sub_sin_div_cos ⟨hα.1.le, hα.2⟩]
    have hcos : Real.cos α ≠ 0 := (cos_pos_of_mem_Ico_pi_div_two ⟨hα.1.le, hα.2⟩).ne'
    have hsin : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
    rw [div_eq_div_iff hcos (by linarith)]
    nlinarith [Real.sin_sq_add_cos_sq α]
  have h_cont : ContinuousAt (fun α ↦ Real.cos α / (1 + Real.sin α)) (Real.pi / 2) :=
    Real.continuous_cos.continuousAt.div
      (continuousAt_const.add Real.continuous_sin.continuousAt)
      (by rw [Real.sin_pi_div_two]; norm_num)
  have h_lim : Filter.Tendsto (fun α ↦ Real.cos α / (1 + Real.sin α))
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) := by
    have hval : Real.cos (Real.pi / 2) / (1 + Real.sin (Real.pi / 2)) = 0 := by
      simp [Real.cos_pi_div_two]
    rw [← hval]
    exact h_cont.tendsto.mono_left nhdsWithin_le_nhds
  exact h_lim.congr' h_eq.symm

/-- Planar $\alpha$-distance $d_\alpha(A, B) = \Delta_{AB} + (\sec\alpha - \tan\alpha)\delta_{AB}$
on `Fin 2 → ℝ`. -/
noncomputable def alphaPlaneDist (α : ℝ) (A B : Fin 2 → ℝ) : ℝ :=
  coordMaxDiff A B + alphaCoeff α * coordMinDiff A B

/-- Unfolding equation for `alphaPlaneDist`. -/
theorem alphaPlaneDist_def (α : ℝ) (A B : Fin 2 → ℝ) :
    alphaPlaneDist α A B = coordMaxDiff A B + alphaCoeff α * coordMinDiff A B := by rfl

/-- Convex-combination identity expressing $d_\alpha$ in terms of $d_M$ and $d_T$. -/
theorem alphaPlaneDist_eq_convex_comb (α : ℝ) (A B : Fin 2 → ℝ) :
    alphaPlaneDist α A B =
      (1 - alphaCoeff α) * maxPlaneDist A B + alphaCoeff α * taxicabPlaneDist A B := by
  rw [alphaPlaneDist_def, maxPlaneDist_def, taxicabPlaneDist_eq_add_diffs]; ring

/-- Vanishing of `alphaPlaneDist` on identical points. -/
@[simp, grind =]
theorem alphaPlaneDist_self (α : ℝ) (A : Fin 2 → ℝ) : alphaPlaneDist α A A = 0 := by
  simp [alphaPlaneDist_def]

/-- Symmetry of `alphaPlaneDist`. -/
theorem alphaPlaneDist_comm (α : ℝ) (A B : Fin 2 → ℝ) :
    alphaPlaneDist α A B = alphaPlaneDist α B A := by
  simp only [alphaPlaneDist_def, coordMaxDiff_comm, coordMinDiff_comm]

/-- Translation invariance $d_\alpha(A, B) = d_\alpha(A - B, 0)$. -/
theorem alphaPlaneDist_eq_sub_zero (α : ℝ) (A B : Fin 2 → ℝ) :
    alphaPlaneDist α A B = alphaPlaneDist α (A - B) 0 := by
  rw [alphaPlaneDist_def, alphaPlaneDist_def, coordMaxDiff_eq_sub_zero, coordMinDiff_eq_sub_zero]

/-- Negation invariance $d_\alpha(-A, 0) = d_\alpha(A, 0)$. -/
theorem alphaPlaneDist_neg_zero (α : ℝ) (A : Fin 2 → ℝ) :
    alphaPlaneDist α (-A) 0 = alphaPlaneDist α A 0 := by
  rw [alphaPlaneDist_def, alphaPlaneDist_def, coordMaxDiff_neg_zero, coordMinDiff_neg_zero]

/-- Homogeneity $d_\alpha(c \cdot A, 0) = |c|\, d_\alpha(A, 0)$. -/
theorem alphaPlaneDist_smul_zero (α c : ℝ) (A : Fin 2 → ℝ) :
    alphaPlaneDist α (c • A) 0 = |c| * alphaPlaneDist α A 0 := by
  rw [alphaPlaneDist_def, alphaPlaneDist_def, coordMaxDiff_smul_zero, coordMinDiff_smul_zero]
  ring

/-- Lower bound $\Delta_{AB} \le d_\alpha(A, B)$ when $\alpha \in [0, \pi/2)$. -/
theorem coordMaxDiff_le_alphaPlaneDist {α : ℝ} (hα : α ∈ Set.Ico 0 (Real.pi / 2))
    (A B : Fin 2 → ℝ) : coordMaxDiff A B ≤ alphaPlaneDist α A B := by
  rw [alphaPlaneDist_def]
  linarith [mul_nonneg (alphaCoeff_nonneg hα) (coordMinDiff_nonneg A B)]

/-- Nonnegativity of `alphaPlaneDist` when $\alpha \in [0, \pi/2)$. -/
theorem alphaPlaneDist_nonneg {α : ℝ} (hα : α ∈ Set.Ico 0 (Real.pi / 2)) (A B : Fin 2 → ℝ) :
    0 ≤ alphaPlaneDist α A B :=
  (coordMaxDiff_nonneg A B).trans (coordMaxDiff_le_alphaPlaneDist hα A B)

/-- Triangle inequality for `alphaPlaneDist` when $\alpha \in [0, \pi/2)$. -/
theorem alphaPlaneDist_triangle {α : ℝ} (hα : α ∈ Set.Ico 0 (Real.pi / 2)) (A B C : Fin 2 → ℝ) :
    alphaPlaneDist α A C ≤ alphaPlaneDist α A B + alphaPlaneDist α B C := by
  rw [alphaPlaneDist_eq_convex_comb α A C, alphaPlaneDist_eq_convex_comb α A B,
    alphaPlaneDist_eq_convex_comb α B C]
  have hM := mul_le_mul_of_nonneg_left (maxPlaneDist_triangle A B C)
    (sub_nonneg.mpr (alphaCoeff_le_one hα))
  have hT := mul_le_mul_of_nonneg_left (taxicabPlaneDist_triangle A B C) (alphaCoeff_nonneg hα)
  linarith

/-- At $\alpha = 0$, the $\alpha$-distance coincides with the taxicab distance $d_T$. -/
@[simp, grind =]
theorem alphaPlaneDist_zero (A B : Fin 2 → ℝ) :
    alphaPlaneDist 0 A B = taxicabPlaneDist A B := by
  rw [alphaPlaneDist_def, alphaCoeff_zero, one_mul, taxicabPlaneDist_eq_add_diffs]

/-- At $\alpha = \pi / 4$, the $\alpha$-distance coincides with `chineseCheckerDist` ($d_{CC}$). -/
@[simp, grind =]
theorem alphaPlaneDist_pi_div_four (A B : Fin 2 → ℝ) :
    alphaPlaneDist (Real.pi / 4) A B = chineseCheckerDist A B := by
  rw [alphaPlaneDist_def, alphaCoeff_pi_div_four, chineseCheckerDist_def]

/-- As $\alpha \to (\pi/2)^-$, the $\alpha$-distance $d_\alpha(A, B)$ converges to $d_M(A, B)$. -/
theorem tendsto_alphaPlaneDist_pi_div_two (A B : Fin 2 → ℝ) :
    Filter.Tendsto (fun α ↦ alphaPlaneDist α A B)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds (maxPlaneDist A B)) := by
  have h : maxPlaneDist A B = coordMaxDiff A B + 0 * coordMinDiff A B := by simp [maxPlaneDist_def]
  rw [h]
  exact tendsto_const_nhds.add (tendsto_alphaCoeff_pi_div_two.mul tendsto_const_nhds)

/-! ### 3. The $\alpha$-Plane as a Two-Dimensional Real Normed Plane -/

/-- The planar carrier $\mathbb{R}^2$ equipped with parameter $\alpha \in \mathbb{R}$ for the
Minkowski $\alpha$-plane geometry. -/
@[ext]
structure AlphaPlane (α : ℝ) where
  /-- Construct a point of `AlphaPlane α` from its coordinate function `Fin 2 → ℝ`. -/
  ofCoords ::
  /-- Underlying Cartesian coordinate function `Fin 2 → ℝ`. -/
  coords : Fin 2 → ℝ

/-- Construct the point $(x, y)$ in `AlphaPlane α`. -/
@[expose] def alphaPoint (α : ℝ) (x y : ℝ) : AlphaPlane α := ⟨planePoint x y⟩

/-- Unfolding equation for `alphaPoint`. -/
theorem alphaPoint_def (α : ℝ) (x y : ℝ) : alphaPoint α x y = ⟨planePoint x y⟩ := rfl

/-- Underlying coordinate function of `alphaPoint α x y`. -/
@[simp, grind =] theorem coords_alphaPoint (α : ℝ) (x y : ℝ) :
    (alphaPoint α x y).coords = planePoint x y := rfl

/-- First coordinate of `alphaPoint α x y`. -/
@[simp, grind =] theorem coords_alphaPoint_zero (α : ℝ) (x y : ℝ) :
    (alphaPoint α x y).coords 0 = x := rfl

/-- Second coordinate of `alphaPoint α x y`. -/
@[simp, grind =] theorem coords_alphaPoint_one (α : ℝ) (x y : ℝ) :
    (alphaPoint α x y).coords 1 = y := rfl

/-- Equality of two points built via `alphaPoint`. -/
@[simp] theorem alphaPoint_ext_iff {α x₁ y₁ x₂ y₂ : ℝ} :
    alphaPoint α x₁ y₁ = alphaPoint α x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  rw [AlphaPlane.ext_iff, coords_alphaPoint, coords_alphaPoint, planePoint_ext_iff]

/-- Every point of `AlphaPlane α` is uniquely reconstructed from its two coordinates. -/
@[simp] theorem alphaPoint_coords {α : ℝ} (A : AlphaPlane α) :
    alphaPoint α (A.coords 0) (A.coords 1) = A := by ext i; fin_cases i <;> rfl

/-- Coordinate equivalence between `AlphaPlane α` and `Fin 2 → ℝ`. -/
@[expose] def alphaCoordEquiv (α : ℝ) : AlphaPlane α ≃ (Fin 2 → ℝ) where
  toFun := AlphaPlane.coords
  invFun := AlphaPlane.ofCoords
  left_inv _ := rfl
  right_inv _ := rfl

/-- Zero vector in `AlphaPlane α`. -/
instance instZeroAlphaPlane (α : ℝ) : Zero (AlphaPlane α) := ⟨⟨0⟩⟩

/-- Vector addition in `AlphaPlane α`. -/
instance instAddAlphaPlane (α : ℝ) : Add (AlphaPlane α) :=
  ⟨fun A B ↦ ⟨A.coords + B.coords⟩⟩

/-- Vector negation in `AlphaPlane α`. -/
instance instNegAlphaPlane (α : ℝ) : Neg (AlphaPlane α) := ⟨fun A ↦ ⟨-A.coords⟩⟩

/-- Vector subtraction in `AlphaPlane α`. -/
instance instSubAlphaPlane (α : ℝ) : Sub (AlphaPlane α) :=
  ⟨fun A B ↦ ⟨A.coords - B.coords⟩⟩

/-- Scalar multiplication on `AlphaPlane α` by any scalar type acting on `Fin 2 → ℝ`. -/
instance instSMulAlphaPlane (α : ℝ) (R : Type*) [SMul R (Fin 2 → ℝ)] :
    SMul R (AlphaPlane α) := ⟨fun c A ↦ ⟨c • A.coords⟩⟩

/-- Coordinates of `0` in `AlphaPlane α`. -/
@[simp, grind =] theorem coords_zero (α : ℝ) : (0 : AlphaPlane α).coords = 0 := rfl

/-- Coordinates of `A + B` in `AlphaPlane α`. -/
@[simp, grind =] theorem coords_add {α : ℝ} (A B : AlphaPlane α) :
    (A + B).coords = A.coords + B.coords := rfl

/-- Coordinates of `-A` in `AlphaPlane α`. -/
@[simp, grind =] theorem coords_neg {α : ℝ} (A : AlphaPlane α) : (-A).coords = -A.coords := rfl

/-- Coordinates of `A - B` in `AlphaPlane α`. -/
@[simp, grind =] theorem coords_sub {α : ℝ} (A B : AlphaPlane α) :
    (A - B).coords = A.coords - B.coords := rfl

/-- Coordinates of `c • A` in `AlphaPlane α`. -/
@[simp, grind =] theorem coords_smul {α : ℝ} {R : Type*} [SMul R (Fin 2 → ℝ)]
    (c : R) (A : AlphaPlane α) : (c • A).coords = c • A.coords := rfl

/-- The origin `alphaPoint α 0 0` is `0` in `AlphaPlane α`. -/
@[simp, grind =] theorem alphaPoint_zero_zero (α : ℝ) : alphaPoint α 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- Addition of `alphaPoint` values. -/
@[simp, grind =] theorem alphaPoint_add (α x₁ y₁ x₂ y₂ : ℝ) :
    alphaPoint α x₁ y₁ + alphaPoint α x₂ y₂ = alphaPoint α (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl

/-- Subtraction of `alphaPoint` values. -/
@[simp, grind =] theorem alphaPoint_sub (α x₁ y₁ x₂ y₂ : ℝ) :
    alphaPoint α x₁ y₁ - alphaPoint α x₂ y₂ = alphaPoint α (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl

/-- Negation of `alphaPoint` values. -/
@[simp, grind =] theorem alphaPoint_neg (α x y : ℝ) :
    -alphaPoint α x y = alphaPoint α (-x) (-y) := by ext i; fin_cases i <;> rfl

/-- Real scalar multiplication of `alphaPoint` values. -/
@[simp, grind =] theorem alphaPoint_smul (α c x y : ℝ) :
    c • alphaPoint α x y = alphaPoint α (c * x) (c * y) := by
  ext i; fin_cases i <;> simp [alphaPoint, planePoint]

/-- Additive commutative group structure on `AlphaPlane α`. -/
instance instAddCommGroupAlphaPlane (α : ℝ) : AddCommGroup (AlphaPlane α) :=
  Function.Injective.addCommGroup AlphaPlane.coords (fun _ _ h ↦ AlphaPlane.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `AlphaPlane α`. -/
instance instModuleAlphaPlane (α : ℝ) : Module ℝ (AlphaPlane α) :=
  Function.Injective.module ℝ
    { toFun := AlphaPlane.coords, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ AlphaPlane.ext h) (fun _ _ ↦ rfl)

/-- Canonical ℝ-linear isomorphism between `AlphaPlane α` and `Fin 2 → ℝ`. -/
@[expose] def alphaCoordLinearEquiv (α : ℝ) : AlphaPlane α ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := AlphaPlane.coords
  invFun := AlphaPlane.ofCoords
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `alphaCoordLinearEquiv α` extracts `.coords`. -/
@[simp, grind =] theorem alphaCoordLinearEquiv_apply (α : ℝ) (A : AlphaPlane α) :
    alphaCoordLinearEquiv α A = A.coords := rfl

/-- Applying `(alphaCoordLinearEquiv α).symm` wraps a coordinate vector into `AlphaPlane α`. -/
@[simp, grind =] theorem alphaCoordLinearEquiv_symm_apply (α : ℝ) (v : Fin 2 → ℝ) :
    (alphaCoordLinearEquiv α).symm v = ⟨v⟩ := rfl

/-- Finite-dimensionality of `AlphaPlane α` over `ℝ`. -/
instance instFiniteDimensionalAlphaPlane (α : ℝ) :
    FiniteDimensional ℝ (AlphaPlane α) :=
  Module.Finite.equiv (alphaCoordLinearEquiv α).symm

/-- The real dimension of `AlphaPlane α` is `2`. -/
@[simp, grind =] theorem finrank_alphaPlane (α : ℝ) : Module.finrank ℝ (AlphaPlane α) = 2 := by
  rw [LinearEquiv.finrank_eq (alphaCoordLinearEquiv α), Module.finrank_fin_fun]

/-- Norm instance on `AlphaPlane α` given by $d_\alpha(A, 0)$. -/
noncomputable instance instNormAlphaPlane (α : ℝ) : Norm (AlphaPlane α) :=
  ⟨fun A ↦ alphaPlaneDist α A.coords 0⟩

/-- Distance instance on `AlphaPlane α` given by $d_\alpha(A, B)$. -/
noncomputable instance instDistAlphaPlane (α : ℝ) : Dist (AlphaPlane α) :=
  ⟨fun A B ↦ alphaPlaneDist α A.coords B.coords⟩

/-- Explicit formula for the norm on `AlphaPlane α`. -/
@[simp, grind =] theorem norm_alphaPlane_eq (α : ℝ) (A : AlphaPlane α) :
    ‖A‖ = alphaPlaneDist α A.coords 0 := rfl

/-- Explicit formula for the distance on `AlphaPlane α`. -/
@[simp, grind =] theorem dist_alphaPlane_eq (α : ℝ) (A B : AlphaPlane α) :
    dist A B = alphaPlaneDist α A.coords B.coords := rfl

/-- Normed additive commutative group structure on `AlphaPlane α` for $\alpha \in [0, \pi/2)$. -/
noncomputable instance instNormedAddCommGroupAlphaPlane (α : ℝ)
    [hα : Fact (α ∈ Set.Ico 0 (Real.pi / 2))] : NormedAddCommGroup (AlphaPlane α) where
  norm A := alphaPlaneDist α A.coords 0
  dist A B := alphaPlaneDist α A.coords B.coords
  dist_self A := alphaPlaneDist_self α A.coords
  dist_comm A B := alphaPlaneDist_comm α A.coords B.coords
  dist_triangle A B C := alphaPlaneDist_triangle hα.out A.coords B.coords C.coords
  eq_of_dist_eq_zero {A B} h := by
    have hle : coordMaxDiff A.coords B.coords ≤ 0 := by
      simpa only [h] using coordMaxDiff_le_alphaPlaneDist hα.out A.coords B.coords
    exact AlphaPlane.ext <| coordMaxDiff_eq_zero_iff.mp <|
      le_antisymm hle (coordMaxDiff_nonneg A.coords B.coords)
  dist_eq A B := by
    change alphaPlaneDist α A.coords B.coords = alphaPlaneDist α (-A.coords + B.coords) 0
    have hneg : -A.coords + B.coords = -(A.coords - B.coords) := by abel
    rw [hneg, alphaPlaneDist_neg_zero, ← alphaPlaneDist_eq_sub_zero]

/-- Real normed space (Minkowski plane) structure on `AlphaPlane α` for $\alpha \in [0, \pi/2)$. -/
noncomputable instance instNormedSpaceAlphaPlane (α : ℝ)
    [Fact (α ∈ Set.Ico 0 (Real.pi / 2))] : NormedSpace ℝ (AlphaPlane α) where
  norm_smul_le c A := by
    rw [norm_alphaPlane_eq, coords_smul, alphaPlaneDist_smul_zero, Real.norm_eq_abs,
      norm_alphaPlane_eq]

/-- Admissibility witness $0 \in [0, \pi/2)$ enabling `NormedSpace ℝ (AlphaPlane 0)`. -/
scoped instance instFactZeroMemIcoPiDivTwo : Fact ((0 : ℝ) ∈ Set.Ico 0 (Real.pi / 2)) :=
  ⟨⟨le_rfl, div_pos Real.pi_pos two_pos⟩⟩

/-- Admissibility witness $\pi/4 \in [0, \pi/2)$ enabling
`NormedSpace ℝ (AlphaPlane (Real.pi / 4))`. -/
scoped instance instFactPiDivFourMemIcoPiDivTwo : Fact (Real.pi / 4 ∈ Set.Ico 0 (Real.pi / 2)) :=
  ⟨⟨by positivity, by linarith [Real.pi_pos]⟩⟩

/-- Admissibility witness $\pi/6 \in [0, \pi/2)$ enabling
`NormedSpace ℝ (AlphaPlane (Real.pi / 6))`. -/
scoped instance instFactPiDivSixMemIcoPiDivTwo : Fact (Real.pi / 6 ∈ Set.Ico 0 (Real.pi / 2)) :=
  ⟨⟨by positivity, by linarith [Real.pi_pos]⟩⟩

/-! ### 4. Finite-Dimensional $\ell_p$-Spaces and the $\ell_p$-Plane -/

/-- The $n$-dimensional real $\ell_p$-space $(\mathbb{R}^n, d_{\ell_p})$ for $p \in [0, \infty]$. -/
abbrev LpSpace (p : ℝ≥0∞) (n : ℕ) : Type := PiLp p (fun _ : Fin n ↦ ℝ)

/-- The $n$-dimensional complex $\ell_p$-space $(\mathbb{C}^n, d_{\ell_p})$ for
$p \in [0, \infty]$. -/
abbrev ComplexLpSpace (p : ℝ≥0∞) (n : ℕ) : Type := PiLp p (fun _ : Fin n ↦ ℂ)

/-- The two-dimensional real $\ell_p$-plane $(\mathbb{R}^2, d_{\ell_p})$. -/
abbrev LpPlane (p : ℝ≥0∞) : Type := PiLp p (fun _ : Fin 2 ↦ ℝ)

/-- The real dimension of `LpPlane p` is `2`. -/
@[simp, grind =] theorem finrank_lpPlane (p : ℝ≥0∞) : Module.finrank ℝ (LpPlane p) = 2 := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv p ℝ (Fin 2 → ℝ)), Module.finrank_fin_fun]

/-- Canonical ℝ-linear isomorphism between `LpSpace p n` and `Fin n → ℝ`. -/
@[expose] def lpCoordLinearEquiv (p : ℝ≥0∞) (n : ℕ) : LpSpace p n ≃ₗ[ℝ] (Fin n → ℝ) :=
  WithLp.linearEquiv p ℝ (Fin n → ℝ)

/-- Applying `lpCoordLinearEquiv p n` extracts the underlying coordinate function. -/
@[simp, grind =] theorem lpCoordLinearEquiv_apply (p : ℝ≥0∞) (n : ℕ) (X : LpSpace p n) :
    lpCoordLinearEquiv p n X = X.ofLp := rfl

/-- Applying `(lpCoordLinearEquiv p n).symm` wraps a coordinate vector via `WithLp.toLp p`. -/
@[simp, grind =] theorem lpCoordLinearEquiv_symm_apply (p : ℝ≥0∞) (n : ℕ) (X : Fin n → ℝ) :
    (lpCoordLinearEquiv p n).symm X = WithLp.toLp p X := rfl

/-- Construct the point $(x, y)$ in the $\ell_p$-plane `LpPlane p`. -/
@[expose] def lpPoint (p : ℝ≥0∞) (x y : ℝ) : LpPlane p := WithLp.toLp p (planePoint x y)

/-- Unfolding equation for `lpPoint`. -/
theorem lpPoint_def (p : ℝ≥0∞) (x y : ℝ) : lpPoint p x y = WithLp.toLp p (planePoint x y) := rfl

/-- Underlying coordinate vector of `lpPoint p x y`. -/
@[simp, grind =] theorem ofLp_lpPoint (p : ℝ≥0∞) (x y : ℝ) :
    (lpPoint p x y).ofLp = planePoint x y := rfl

/-- First coordinate of `lpPoint p x y`. -/
@[simp, grind =] theorem lpPoint_apply_zero (p : ℝ≥0∞) (x y : ℝ) : lpPoint p x y 0 = x := rfl

/-- Second coordinate of `lpPoint p x y`. -/
@[simp, grind =] theorem lpPoint_apply_one (p : ℝ≥0∞) (x y : ℝ) : lpPoint p x y 1 = y := rfl

/-- Equality of two `lpPoint` values. -/
@[simp] theorem lpPoint_ext_iff {p : ℝ≥0∞} {x₁ y₁ x₂ y₂ : ℝ} :
    lpPoint p x₁ y₁ = lpPoint p x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  rw [lpPoint_def, lpPoint_def, WithLp.toLp.injEq, planePoint_ext_iff]

/-- The origin `lpPoint p 0 0` is `0` in `LpPlane p`. -/
@[simp, grind =] theorem lpPoint_zero_zero (p : ℝ≥0∞) : lpPoint p 0 0 = 0 := by simp [lpPoint_def]

/-- Addition of `lpPoint` values. -/
@[simp, grind =] theorem lpPoint_add (p : ℝ≥0∞) (x₁ y₁ x₂ y₂ : ℝ) :
    lpPoint p x₁ y₁ + lpPoint p x₂ y₂ = lpPoint p (x₁ + x₂) (y₁ + y₂) := by
  rw [lpPoint_def, lpPoint_def, ← WithLp.toLp_add, planePoint_add, ← lpPoint_def]

/-- Subtraction of `lpPoint` values. -/
@[simp, grind =] theorem lpPoint_sub (p : ℝ≥0∞) (x₁ y₁ x₂ y₂ : ℝ) :
    lpPoint p x₁ y₁ - lpPoint p x₂ y₂ = lpPoint p (x₁ - x₂) (y₁ - y₂) := by
  rw [lpPoint_def, lpPoint_def, ← WithLp.toLp_sub, planePoint_sub, ← lpPoint_def]

/-- Scalar multiplication of `lpPoint` values. -/
@[simp, grind =] theorem lpPoint_smul (p : ℝ≥0∞) (c x y : ℝ) :
    c • lpPoint p x y = lpPoint p (c * x) (c * y) := by
  rw [lpPoint_def, ← WithLp.toLp_smul, planePoint_smul, ← lpPoint_def]

/-- Reconstructing any point $X \in \mathrm{LpPlane}\, p$ from its two coordinates. -/
@[simp] theorem lpPoint_coords {p : ℝ≥0∞} (X : LpPlane p) : lpPoint p (X 0) (X 1) = X := by
  ext i; fin_cases i <;> rfl

/-- Explicit $\ell_p$-norm formula $\|X\|_p = \bigl(\sum_{i=1}^n |x_i|^p\bigr)^{1/p}$ for finite
real $p \ge 1$. -/
theorem norm_lpSpace_ofReal {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (X : Fin n → ℝ) :
    ‖(WithLp.toLp (ENNReal.ofReal p) X : LpSpace (ENNReal.ofReal p) n)‖ =
      (∑ i : Fin n, |X i| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hp' : 0 < (ENNReal.ofReal p).toReal := by rwa [htoReal]
  rw [PiLp.norm_eq_sum hp', htoReal]
  simp only [Real.norm_eq_abs]

/-- Explicit $\ell_p$-metric formula
$d_{\ell_p}(X, Y) = \bigl(\sum_{i=1}^n |x_i - y_i|^p\bigr)^{1/p}$ for finite real $p \ge 1$. -/
theorem dist_lpSpace_ofReal {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (X Y : Fin n → ℝ) :
    dist (WithLp.toLp (ENNReal.ofReal p) X : LpSpace (ENNReal.ofReal p) n)
      (WithLp.toLp (ENNReal.ofReal p) Y) = (∑ i : Fin n, |X i - Y i| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hp' : 0 < (ENNReal.ofReal p).toReal := by rwa [htoReal]
  rw [PiLp.dist_eq_sum hp', htoReal]
  simp only [Real.dist_eq]

/-- Explicit $\ell_\infty$-norm formula $\|X\|_\infty = \max_i |x_i|$ for $n \ge 1$. -/
theorem norm_lpSpace_top_eq_sup' {n : ℕ} [NeZero n] (X : Fin n → ℝ) :
    ‖(WithLp.toLp ⊤ X : LpSpace ⊤ n)‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |X i|) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [PiLp.norm_eq_ciSup]
  simp only [Real.norm_eq_abs, ← Finset.sup'_univ_eq_ciSup]

/-- Convergence $\lim_{p \to \infty} \bigl(\sum_{i=1}^n \|x_i\|^p\bigr)^{1/p} = \|X\|_\infty$ for
any normed additive commutative group. -/
private theorem tendsto_piLp_norm_atTop {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (X : Fin n → E) :
    Filter.Tendsto (fun p : ℝ ↦ (∑ i : Fin n, ‖X i‖ ^ p) ^ (1 / p))
      Filter.atTop (nhds ‖(WithLp.toLp ⊤ X : PiLp ⊤ (fun _ : Fin n ↦ E))‖) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hzero : ‖(WithLp.toLp ⊤ X : PiLp ⊤ (fun _ : Fin 0 ↦ E))‖ = 0 := by
      rw [PiLp.norm_eq_ciSup]; simp
    rw [hzero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
    have h0 : (∑ i : Fin 0, ‖X i‖ ^ p) = 0 := by simp
    rw [h0, Real.zero_rpow (one_div_pos.mpr hp).ne']
  · have : NeZero n := ⟨hn⟩
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
    let M : ℝ := ‖(WithLp.toLp ⊤ X : PiLp ⊤ (fun _ : Fin n ↦ E))‖
    change Filter.Tendsto (fun p : ℝ ↦ (∑ i : Fin n, ‖X i‖ ^ p) ^ (1 / p))
      Filter.atTop (nhds M)
    have hM_eq : M = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖X i‖) := by
      dsimp [M]; rw [PiLp.norm_eq_ciSup, ← Finset.sup'_univ_eq_ciSup]
    have hM_nonneg : 0 ≤ M := norm_nonneg _
    rcases hM_nonneg.eq_or_lt with hM0 | hM_pos
    · rw [← hM0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with p hp
      have hXi : ∀ i : Fin n, ‖X i‖ = 0 := fun i ↦
        le_antisymm
          (by rw [hM0, hM_eq]; exact Finset.le_sup' (fun j ↦ ‖X j‖) (Finset.mem_univ i))
          (norm_nonneg _)
      have hsum0 : (∑ i : Fin n, ‖X i‖ ^ p) = 0 := by simp [hXi, Real.zero_rpow hp.ne']
      rw [hsum0, Real.zero_rpow (one_div_pos.mpr hp).ne']
    · obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin n ↦ ‖X i‖)
      have hi₀M : ‖X i₀‖ = M := by rw [hM_eq, hi₀]
      have h_lower : ∀ᶠ p : ℝ in Filter.atTop, M ≤ (∑ i : Fin n, ‖X i‖ ^ p) ^ (1 / p) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with p hp
        have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
        have hterm : M ^ p ≤ ∑ i : Fin n, ‖X i‖ ^ p := by
          rw [← hi₀M]
          exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
            (Finset.mem_univ i₀)
        calc
          M = (M ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          _ ≤ (∑ i : Fin n, ‖X i‖ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (by positivity) hterm (by positivity)
      have h_upper : ∀ᶠ p : ℝ in Filter.atTop,
          (∑ i : Fin n, ‖X i‖ ^ p) ^ (1 / p) ≤ (n : ℝ) ^ (1 / p) * M := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with p hp
        have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
        have hsum_le : ∑ i : Fin n, ‖X i‖ ^ p ≤ (n : ℝ) * M ^ p := by
          calc
            ∑ i : Fin n, ‖X i‖ ^ p ≤ ∑ _i : Fin n, M ^ p :=
              Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow (norm_nonneg _)
                (by rw [hM_eq]; exact Finset.le_sup' (fun k ↦ ‖X k‖) (Finset.mem_univ j))
                hp_pos.le
            _ = (n : ℝ) * M ^ p := by simp
        calc
          (∑ i : Fin n, ‖X i‖ ^ p) ^ (1 / p) ≤ ((n : ℝ) * M ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
              hsum_le (by positivity)
          _ = (n : ℝ) ^ (1 / p) * (M ^ p) ^ (1 / p) :=
            Real.mul_rpow (Nat.cast_nonneg n) (by positivity)
          _ = (n : ℝ) ^ (1 / p) * M := by
            rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      have h_inv : Filter.Tendsto (fun p : ℝ ↦ 1 / p) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h_rpow : Filter.Tendsto (fun p : ℝ ↦ (n : ℝ) ^ (1 / p)) Filter.atTop (nhds 1) := by
        have hcont :
            Filter.Tendsto (fun t : ℝ ↦ (n : ℝ) ^ t) (nhds 0) (nhds ((n : ℝ) ^ (0 : ℝ))) :=
          (Real.continuousAt_const_rpow hn_pos.ne').tendsto
        rw [Real.rpow_zero] at hcont
        exact hcont.comp h_inv
      have h_top : Filter.Tendsto (fun p : ℝ ↦ (n : ℝ) ^ (1 / p) * M) Filter.atTop (nhds M) := by
        simpa only [one_mul] using h_rpow.mul tendsto_const_nhds
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_top h_lower h_upper

/-- Convergence $\lim_{p \to \infty} \bigl(\sum_{i=1}^n |x_i|^p\bigr)^{1/p} = \|X\|_\infty$ in
any dimension $n$. -/
theorem tendsto_lpNorm_atTop {n : ℕ} (X : Fin n → ℝ) :
    Filter.Tendsto (fun p : ℝ ↦ (∑ i : Fin n, |X i| ^ p) ^ (1 / p))
      Filter.atTop (nhds ‖(WithLp.toLp ⊤ X : LpSpace ⊤ n)‖) := by
  simpa only [Real.norm_eq_abs] using tendsto_piLp_norm_atTop X

/-- Convergence $\lim_{p \to \infty} \bigl(\sum_{i=1}^n |x_i|^p\bigr)^{1/p} = \max_i |x_i|$ for
nonempty coordinate index sets ($n \ge 1$). -/
theorem tendsto_lpNorm_atTop_sup' {n : ℕ} [NeZero n] (X : Fin n → ℝ) :
    Filter.Tendsto (fun p : ℝ ↦ (∑ i : Fin n, |X i| ^ p) ^ (1 / p)) Filter.atTop
      (nhds (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |X i|))) := by
  rw [← norm_lpSpace_top_eq_sup']
  exact tendsto_lpNorm_atTop X

/-- Explicit complex $\ell_p$-norm formula $\|X\|_p = \bigl(\sum_{i=1}^n \|x_i\|^p\bigr)^{1/p}$ for
finite real $p \ge 1$. -/
theorem norm_complexLpSpace_ofReal {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (X : Fin n → ℂ) :
    ‖(WithLp.toLp (ENNReal.ofReal p) X : ComplexLpSpace (ENNReal.ofReal p) n)‖ =
      (∑ i : Fin n, ‖X i‖ ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hp' : 0 < (ENNReal.ofReal p).toReal := by rwa [htoReal]
  rw [PiLp.norm_eq_sum hp', htoReal]

/-- Explicit complex $\ell_p$-metric formula
$d_{\ell_p}(X, Y) = \bigl(\sum_{i=1}^n \|x_i - y_i\|^p\bigr)^{1/p}$ for finite real $p \ge 1$. -/
theorem dist_complexLpSpace_ofReal {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (X Y : Fin n → ℂ) :
    dist (WithLp.toLp (ENNReal.ofReal p) X : ComplexLpSpace (ENNReal.ofReal p) n)
      (WithLp.toLp (ENNReal.ofReal p) Y) = (∑ i : Fin n, ‖X i - Y i‖ ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hp' : 0 < (ENNReal.ofReal p).toReal := by rwa [htoReal]
  rw [PiLp.dist_eq_sum hp', htoReal]
  simp only [Complex.dist_eq]

/-- Explicit complex $\ell_\infty$-norm formula $\|X\|_\infty = \max_i \|x_i\|$ for $n \ge 1$. -/
theorem norm_complexLpSpace_top_eq_sup' {n : ℕ} [NeZero n] (X : Fin n → ℂ) :
    ‖(WithLp.toLp ⊤ X : ComplexLpSpace ⊤ n)‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖X i‖) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [PiLp.norm_eq_ciSup, ← Finset.sup'_univ_eq_ciSup]

/-- Convergence $\lim_{p \to \infty} \bigl(\sum_{i=1}^n \|x_i\|^p\bigr)^{1/p} = \|X\|_\infty$ in
any complex dimension $n$. -/
theorem tendsto_complexLpNorm_atTop {n : ℕ} (X : Fin n → ℂ) :
    Filter.Tendsto (fun p : ℝ ↦ (∑ i : Fin n, ‖X i‖ ^ p) ^ (1 / p))
      Filter.atTop (nhds ‖(WithLp.toLp ⊤ X : ComplexLpSpace ⊤ n)‖) :=
  tendsto_piLp_norm_atTop X

/-- Convergence $\lim_{p \to \infty} \bigl(\sum_{i=1}^n \|x_i\|^p\bigr)^{1/p} = \max_i \|x_i\|$
for nonempty complex coordinate index sets ($n \ge 1$). -/
theorem tendsto_complexLpNorm_atTop_sup' {n : ℕ} [NeZero n] (X : Fin n → ℂ) :
    Filter.Tendsto (fun p : ℝ ↦ (∑ i : Fin n, ‖X i‖ ^ p) ^ (1 / p)) Filter.atTop
      (nhds (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖X i‖))) := by
  rw [← norm_complexLpSpace_top_eq_sup']
  exact tendsto_complexLpNorm_atTop X

/-- In the $\ell_\infty$-plane `LpPlane ⊤`, the distance equals `maxPlaneDist` ($d_M$). -/
theorem dist_lpPlane_top_eq_maxPlaneDist (A B : Fin 2 → ℝ) :
    dist (WithLp.toLp ⊤ A : LpPlane ⊤) (WithLp.toLp ⊤ B) = maxPlaneDist A B := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, norm_lpSpace_top_eq_sup']
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [maxPlaneDist_def, coordMaxDiff_def, huniv]

/-- In the $\ell_1$-plane `LpPlane 1`, the distance equals `taxicabPlaneDist` ($d_T$). -/
theorem dist_lpPlane_one_eq_taxicabPlaneDist (A B : Fin 2 → ℝ) :
    dist (WithLp.toLp 1 A : LpPlane 1) (WithLp.toLp 1 B) = taxicabPlaneDist A B := by
  have hp : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  rw [PiLp.dist_eq_sum hp, Fin.sum_univ_two, taxicabPlaneDist_def]
  simp [Real.dist_eq]

/-- In the $\ell_2$-plane `LpPlane 2`, the distance equals `euclideanPlaneDist` ($d_E$). -/
theorem dist_lpPlane_two_eq_euclideanPlaneDist (A B : Fin 2 → ℝ) :
    dist (WithLp.toLp 2 A : LpPlane 2) (WithLp.toLp 2 B) = euclideanPlaneDist A B :=
  (euclideanPlaneDist_eq_dist_piLp_two A B).symm

/-- Characterization of metric circles in `AlphaPlane 0` via the taxicab distance $d_T$. -/
theorem mem_sphere_alphaPlane_zero_iff (M X : AlphaPlane 0) (r : ℝ) :
    X ∈ Metric.sphere M r ↔ taxicabPlaneDist X.coords M.coords = r := by
  rw [Metric.mem_sphere, dist_alphaPlane_eq, alphaPlaneDist_zero]

/-- Characterization of metric circles in `AlphaPlane (Real.pi / 4)` via the Chinese checker
distance $d_{CC}$. -/
theorem mem_sphere_alphaPlane_pi_div_four_iff (M X : AlphaPlane (Real.pi / 4)) (r : ℝ) :
    X ∈ Metric.sphere M r ↔ chineseCheckerDist X.coords M.coords = r := by
  rw [Metric.mem_sphere, dist_alphaPlane_eq, alphaPlaneDist_pi_div_four]

/-- Characterization of metric circles in `LpPlane ⊤` via the maximum distance $d_M$. -/
theorem mem_sphere_lpPlane_top_iff (M X : LpPlane ⊤) (r : ℝ) :
    X ∈ Metric.sphere M r ↔ maxPlaneDist X.ofLp M.ofLp = r := by
  rw [Metric.mem_sphere, ← dist_lpPlane_top_eq_maxPlaneDist, WithLp.toLp_ofLp, WithLp.toLp_ofLp]

/-- Characterization of metric circles in `LpPlane 1` via the taxicab distance $d_T$. -/
theorem mem_sphere_lpPlane_one_iff (M X : LpPlane 1) (r : ℝ) :
    X ∈ Metric.sphere M r ↔ taxicabPlaneDist X.ofLp M.ofLp = r := by
  rw [Metric.mem_sphere, ← dist_lpPlane_one_eq_taxicabPlaneDist, WithLp.toLp_ofLp, WithLp.toLp_ofLp]

/-- Characterization of metric circles in `LpPlane 2` via the Euclidean distance $d_E$. -/
theorem mem_sphere_lpPlane_two_iff (M X : LpPlane 2) (r : ℝ) :
    X ∈ Metric.sphere M r ↔ euclideanPlaneDist X.ofLp M.ofLp = r := by
  rw [Metric.mem_sphere, ← dist_lpPlane_two_eq_euclideanPlaneDist, WithLp.toLp_ofLp,
    WithLp.toLp_ofLp]

/-- Linear isometry identifying `AlphaPlane 0` (the taxicab $\alpha$-plane) with `LpPlane 1`. -/
noncomputable def alphaZeroEquivLpOne : AlphaPlane 0 ≃ₗᵢ[ℝ] LpPlane 1 where
  toLinearEquiv := (alphaCoordLinearEquiv 0).trans (lpCoordLinearEquiv 1 2).symm
  norm_map' A := by
    change ‖(WithLp.toLp 1 A.coords : LpPlane 1)‖ = ‖A‖
    rw [← dist_zero_right, ← WithLp.toLp_zero, dist_lpPlane_one_eq_taxicabPlaneDist,
      norm_alphaPlane_eq, alphaPlaneDist_zero]

/-- Applying `alphaZeroEquivLpOne` transports coordinates via `WithLp.toLp 1`. -/
@[simp, grind =]
theorem alphaZeroEquivLpOne_apply (A : AlphaPlane 0) :
    alphaZeroEquivLpOne A = WithLp.toLp 1 A.coords := by rfl

/-- Applying `alphaZeroEquivLpOne.symm` extracts coordinates into `AlphaPlane 0`. -/
@[simp, grind =]
theorem alphaZeroEquivLpOne_symm_apply (X : LpPlane 1) :
    alphaZeroEquivLpOne.symm X = ⟨X.ofLp⟩ := by rfl

end Papers.arxiv_2104_04274
