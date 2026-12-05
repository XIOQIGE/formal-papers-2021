module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Değirmen, "Some Fixed-Circle Results
   in C-Algebra Valued Metric Spaces", arXiv:2104.03070 (v1), https://arxiv.org/abs/2104.03070.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.CStarMetricExt
public import Papers.arxiv_2104_03070.FixedCircleExistence
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Matrix and Product Space Examples for Fixed Circles

This module formalizes all $2 \times 2$ matrix-valued and product-valued $C^*$-algebra metric
space examples, explicit circle computations, and sharpness counterexamples for the fixed-circle
existence theorems in Değirmen (`arXiv:2104.03070v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_03070.diag2`, `Papers.arxiv_2104_03070.diag2_nonneg_iff`,
  `Papers.arxiv_2104_03070.diag2_le_diag2_iff`, `Papers.arxiv_2104_03070.norm_diag2`:
  diagonal $2 \times 2$ complex matrices with real entries, spectral order characterization, and
  operator norm formula.
- `Papers.arxiv_2104_03070.diagRealMetric`, `Papers.arxiv_2104_03070.prodRealMetric`,
  `Papers.arxiv_2104_03070.prodBoxMetric`, `Papers.arxiv_2104_03070.discreteMat2Metric`,
  `Papers.arxiv_2104_03070.expDiagMetric`: concrete $C^*$-algebra valued metrics on
  $\mathbb{R}$, $\mathbb{R}^2$, and $[-1, 1]^2$.
- `Papers.arxiv_2104_03070.example6_circle_r1`, `Papers.arxiv_2104_03070.example6_circle_r2`,
  `Papers.arxiv_2104_03070.example7_circle_box`,
  `Papers.arxiv_2104_03070.example7_circle_real2`,
  `Papers.arxiv_2104_03070.example8_circle`, `Papers.arxiv_2104_03070.example9_circle_r1`,
  `Papers.arxiv_2104_03070.example9_circle_r2`: explicit characterizations of operator-valued
  circles.
- `Papers.arxiv_2104_03070.example11Map`, `Papers.arxiv_2104_03070.example12Map`,
  `Papers.arxiv_2104_03070.example13Map`, `Papers.arxiv_2104_03070.example15Map`,
  `Papers.arxiv_2104_03070.example18Map`: illustrating self-mappings and sharpness examples
  for the Caristi-type, additive radial-sum, and conjugated-contraction fixed-circle theorems.

## Source correspondence

- Example 2: `Papers.arxiv_2104_03070.diagRealMetric`.
- Example 3: `Papers.arxiv_2104_03070.prodBoxMetric`,
  `Papers.arxiv_2104_03070.prodRealMetric`.
- Example 4: `Papers.arxiv_2104_03070.discreteMat2Metric`.
- Example 6: `Papers.arxiv_2104_03070.example6_circle_r1`,
  `Papers.arxiv_2104_03070.example6_circle_r2`.
- Example 7: `Papers.arxiv_2104_03070.example7_not_mem_box`,
  `Papers.arxiv_2104_03070.example7_circle_box`,
  `Papers.arxiv_2104_03070.example7_circle_real2`.
- Example 8: `Papers.arxiv_2104_03070.example8_circle`.
- Example 9: `Papers.arxiv_2104_03070.expDiagMetric`,
  `Papers.arxiv_2104_03070.example9_circle_r1`,
  `Papers.arxiv_2104_03070.example9_circle_r2`.
- Example 11: `Papers.arxiv_2104_03070.example11Map`,
  `Papers.arxiv_2104_03070.example11_satisfies_caristi_descent`,
  `Papers.arxiv_2104_03070.example11_not_lower_radial`,
  `Papers.arxiv_2104_03070.example11_not_isFixedCircle`.
- Example 12: `Papers.arxiv_2104_03070.example12Map`,
  `Papers.arxiv_2104_03070.example12_codomain_not_in_box`,
  `Papers.arxiv_2104_03070.example12_satisfies_lower_radial`,
  `Papers.arxiv_2104_03070.example12_not_caristi_descent`,
  `Papers.arxiv_2104_03070.example12_not_isFixedCircle`.
- Example 13: `Papers.arxiv_2104_03070.example13Map`,
  `Papers.arxiv_2104_03070.example13_satisfies_sum_radial_one`,
  `Papers.arxiv_2104_03070.example13_satisfies_sum_radial_two`,
  `Papers.arxiv_2104_03070.example13_isFixedCircle`.
- Example 14: `Papers.arxiv_2104_03070.example14_satisfies_sum_radial_one`,
  `Papers.arxiv_2104_03070.example14_not_sum_radial_two`,
  `Papers.arxiv_2104_03070.example14_not_isFixedCircle`.
- Example 15: `Papers.arxiv_2104_03070.example15Map`,
  `Papers.arxiv_2104_03070.example15_satisfies_sum_radial_two`,
  `Papers.arxiv_2104_03070.example15_not_sum_radial_one`,
  `Papers.arxiv_2104_03070.example15_not_isFixedCircle`.
- Example 16: `Papers.arxiv_2104_03070.example16Matrix`,
  `Papers.arxiv_2104_03070.norm_example16Matrix`,
  `Papers.arxiv_2104_03070.example16_satisfies_contractive_radial_one`,
  `Papers.arxiv_2104_03070.example16_satisfies_contractive_radial_two`,
  `Papers.arxiv_2104_03070.example16_isFixedCircle`.
- Example 17: `Papers.arxiv_2104_03070.example17_satisfies_contractive_radial_one`,
  `Papers.arxiv_2104_03070.example17_not_contractive_identity_bound`,
  `Papers.arxiv_2104_03070.example17_not_contractive_radial_two`,
  `Papers.arxiv_2104_03070.example17_not_isFixedCircle`.
- Example 18: `Papers.arxiv_2104_03070.example18Map`,
  `Papers.arxiv_2104_03070.example18Matrix`,
  `Papers.arxiv_2104_03070.norm_example18Matrix`,
  `Papers.arxiv_2104_03070.example18_satisfies_contractive_radial_two`,
  `Papers.arxiv_2104_03070.example18_not_contractive_radial_one`,
  `Papers.arxiv_2104_03070.example18_not_isFixedCircle`.

## Formalization Notes

- Examples 7 and 12: when restricted to $[-1, 1]^2$, $(-3/2, \pm 1) \notin [-1, 1]^2$, so the
  circle around $(-1/2, 0)$ of radius $(1, 1)$ has only two points (`example7_circle_box`), and
  the piecewise target values in Example 12 lie outside $[-1, 1]^2$
  (`example12_codomain_not_in_box`); both results also hold on the ambient plane $\mathbb{R}^2$
  (`example7_circle_real2`, `example12_satisfies_lower_radial`).
-/

public section

namespace Papers.arxiv_2104_03070

open CStarMetric CStarValuedMetricSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section Diag2Helpers

/-- Diagonal $2 \times 2$ complex matrix $\mathrm{diag}(a, b)$ with real entries $a, b$. -/
@[expose]
def diag2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(a : ℂ), (b : ℂ)]

/-- Function-level unfolding of `diag2`. -/
theorem diag2_def (a b : ℝ) :
    diag2 a b = Matrix.diagonal ![(a : ℂ), (b : ℂ)] := rfl

/-- The $(0, 0)$ entry of `diag2 a b` is `(a : ℂ)`. -/
@[simp, grind =]
theorem diag2_apply_zero_zero (a b : ℝ) : diag2 a b 0 0 = (a : ℂ) := by
  simp [diag2]

/-- The $(1, 1)$ entry of `diag2 a b` is `(b : ℂ)`. -/
@[simp, grind =]
theorem diag2_apply_one_one (a b : ℝ) : diag2 a b 1 1 = (b : ℂ) := by
  simp [diag2]

/-- The $(0, 1)$ entry of `diag2 a b` is `0`. -/
@[simp, grind =]
theorem diag2_apply_zero_one (a b : ℝ) : diag2 a b 0 1 = 0 := by
  simp [diag2]

/-- The $(1, 0)$ entry of `diag2 a b` is `0`. -/
@[simp, grind =]
theorem diag2_apply_one_zero (a b : ℝ) : diag2 a b 1 0 = 0 := by
  simp [diag2]

/-- `diag2 0 0` is the zero $2 \times 2$ matrix. -/
@[simp]
theorem diag2_zero : diag2 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `diag2 1 1` is the $2 \times 2$ identity matrix. -/
@[simp]
theorem diag2_one : diag2 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Addition of real $2 \times 2$ diagonal matrices. -/
theorem diag2_add (a₁ b₁ a₂ b₂ : ℝ) :
    diag2 a₁ b₁ + diag2 a₂ b₂ = diag2 (a₁ + a₂) (b₁ + b₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Subtraction of real $2 \times 2$ diagonal matrices. -/
theorem diag2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    diag2 a₁ b₁ - diag2 a₂ b₂ = diag2 (a₁ - a₂) (b₁ - b₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Negation of a real $2 \times 2$ diagonal matrix. -/
theorem diag2_neg (a b : ℝ) :
    -diag2 a b = diag2 (-a) (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Multiplication of real $2 \times 2$ diagonal matrices. -/
theorem diag2_mul (a₁ b₁ a₂ b₂ : ℝ) :
    diag2 a₁ b₁ * diag2 a₂ b₂ = diag2 (a₁ * a₂) (b₁ * b₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Every real $2 \times 2$ diagonal matrix is self-adjoint. -/
@[simp]
theorem star_diag2 (a b : ℝ) : star (diag2 a b) = diag2 a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

/-- Equality of real $2 \times 2$ diagonal matrices is entrywise equality. -/
@[simp, grind =]
theorem diag2_eq_iff (a₁ b₁ a₂ b₂ : ℝ) :
    diag2 a₁ b₁ = diag2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h₀ := congr_fun (congr_fun h 0) 0
      simpa using h₀
    · have h₁ := congr_fun (congr_fun h 1) 1
      simpa using h₁
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Positive semidefiniteness of `diag2 a b` is equivalent to `0 ≤ a ∧ 0 ≤ b`. -/
@[simp]
theorem diag2_nonneg_iff (a b : ℝ) :
    (0 : Matrix (Fin 2) (Fin 2) ℂ) ≤ diag2 a b ↔ 0 ≤ a ∧ 0 ≤ b := by
  rw [Matrix.nonneg_iff_posSemidef, diag2_def]
  constructor
  · intro h
    have h₀ := h.diag_nonneg (i := 0)
    have h₁ := h.diag_nonneg (i := 1)
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.zero_le_real] at h₀ h₁
    exact ⟨h₀, h₁⟩
  · rintro ⟨ha, hb⟩
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i
    · simpa using ha
    · simpa using hb

/-- Loewner order on real $2 \times 2$ diagonal matrices is entrywise order. -/
@[simp]
theorem diag2_le_diag2_iff (a₁ b₁ a₂ b₂ : ℝ) :
    diag2 a₁ b₁ ≤ diag2 a₂ b₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by
  rw [← sub_nonneg, diag2_sub, diag2_nonneg_iff, sub_nonneg, sub_nonneg]

/-- Operator norm of `diag2 a b` in $M_2(\mathbb{C})$ equals `max |a| |b|`. -/
@[simp]
theorem norm_diag2 (a b : ℝ) :
    ‖diag2 a b‖ = max |a| |b| := by
  rw [diag2_def, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg a))]
    intro i
    fin_cases i <;> simp [Complex.norm_real]
  · refine max_le ?_ ?_
    · have h₀ := norm_le_pi_norm (![(a : ℂ), (b : ℂ)]) 0
      simpa [Complex.norm_real] using h₀
    · have h₁ := norm_le_pi_norm (![(a : ℂ), (b : ℂ)]) 1
      simpa [Complex.norm_real] using h₁

end Diag2Helpers

section Example2

/-- Example 2 (Ma–Jiang–Sun): the $M_2(\mathbb{C})$-valued metric
$d(x, y) = \mathrm{diag}(|x - y|, \alpha |x - y|)$ on $\mathbb{R}$ for $\alpha \ge 0$. -/
@[expose]
def diagRealMetric (α : ℝ) (hα : 0 ≤ α) :
    CStarValuedMetricSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  dist x y := diag2 |x - y| (α * |x - y|)
  dist_nonneg x y :=
    (diag2_nonneg_iff _ _).mpr ⟨abs_nonneg _, mul_nonneg hα (abs_nonneg _)⟩
  dist_self x := by simp
  eq_of_dist_eq_zero {x y} h := by
    have h₀ : diag2 |x - y| (α * |x - y|) = diag2 0 0 := by simpa using h
    have habs : |x - y| = 0 := ((diag2_eq_iff _ _ _ _).mp h₀).1
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  dist_symm x y := by simp [abs_sub_comm]
  dist_triangle x y z := by
    rw [diag2_add, diag2_le_diag2_iff]
    refine ⟨abs_sub_le x z y, ?_⟩
    simpa [mul_add] using mul_le_mul_of_nonneg_left (abs_sub_le x z y) hα

/-- Evaluation formula for `diagRealMetric`. -/
@[simp]
theorem diagRealMetric_dist (α : ℝ) (hα : 0 ≤ α) (x y : ℝ) :
    (diagRealMetric α hα).dist x y = diag2 |x - y| (α * |x - y|) := rfl

end Example2

section Example3

/-- Example 3 (Batul–Kamran, ambient $\mathbb{R}^2$): the $\mathbb{C} \times \mathbb{C}$-valued
metric $d((x_1, x_2), (y_1, y_2)) = (|x_1 - y_1|, |x_2 - y_2|)$ on
$\mathbb{R} \times \mathbb{R}$. -/
@[expose]
def prodRealMetric : CStarValuedMetricSpace (ℝ × ℝ) (ℂ × ℂ) where
  dist x y := (((|x.1 - y.1| : ℝ) : ℂ), ((|x.2 - y.2| : ℝ) : ℂ))
  dist_nonneg x y := by
    rw [Prod.le_def]
    exact ⟨by simp, by simp⟩
  dist_self x := by simp
  eq_of_dist_eq_zero {x y} h := by
    have h₁ : ((|x.1 - y.1| : ℝ) : ℂ) = 0 := congr_arg Prod.fst h
    have h₂ : ((|x.2 - y.2| : ℝ) : ℂ) = 0 := congr_arg Prod.snd h
    exact Prod.ext
      (sub_eq_zero.mp (abs_eq_zero.mp (Complex.ofReal_eq_zero.mp h₁)))
      (sub_eq_zero.mp (abs_eq_zero.mp (Complex.ofReal_eq_zero.mp h₂)))
  dist_symm x y := by simp [abs_sub_comm]
  dist_triangle x y z := by
    rw [Prod.le_def]
    refine ⟨?_, ?_⟩
    · change ((|x.1 - y.1| : ℝ) : ℂ) ≤ ((|x.1 - z.1| : ℝ) : ℂ) + ((|z.1 - y.1| : ℝ) : ℂ)
      exact_mod_cast abs_sub_le x.1 z.1 y.1
    · change ((|x.2 - y.2| : ℝ) : ℂ) ≤ ((|x.2 - z.2| : ℝ) : ℂ) + ((|z.2 - y.2| : ℝ) : ℂ)
      exact_mod_cast abs_sub_le x.2 z.2 y.2

/-- Evaluation formula for `prodRealMetric`. -/
@[simp]
theorem prodRealMetric_dist (x y : ℝ × ℝ) :
    prodRealMetric.dist x y = (((|x.1 - y.1| : ℝ) : ℂ), ((|x.2 - y.2| : ℝ) : ℂ)) := rfl

/-- Example 3 (Batul–Kamran): the $\mathbb{C} \times \mathbb{C}$-valued metric
$d((x_1, x_2), (y_1, y_2)) = (|x_1 - y_1|, |x_2 - y_2|)$ restricted to $[-1, 1] \times [-1, 1]$. -/
@[expose]
def prodBoxMetric :
    CStarValuedMetricSpace (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) (ℂ × ℂ) where
  dist x y := (((|(x.1 : ℝ) - (y.1 : ℝ)| : ℝ) : ℂ), ((|(x.2 : ℝ) - (y.2 : ℝ)| : ℝ) : ℂ))
  dist_nonneg x y := by
    rw [Prod.le_def]
    exact ⟨by simp, by simp⟩
  dist_self x := by simp
  eq_of_dist_eq_zero {x y} h := by
    have h₁ : ((|(x.1 : ℝ) - (y.1 : ℝ)| : ℝ) : ℂ) = 0 := congr_arg Prod.fst h
    have h₂ : ((|(x.2 : ℝ) - (y.2 : ℝ)| : ℝ) : ℂ) = 0 := congr_arg Prod.snd h
    exact Prod.ext
      (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp (Complex.ofReal_eq_zero.mp h₁))))
      (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp (Complex.ofReal_eq_zero.mp h₂))))
  dist_symm x y := by simp [abs_sub_comm]
  dist_triangle x y z := by
    rw [Prod.le_def]
    refine ⟨?_, ?_⟩
    · change ((|(x.1 : ℝ) - (y.1 : ℝ)| : ℝ) : ℂ) ≤
        ((|(x.1 : ℝ) - (z.1 : ℝ)| : ℝ) : ℂ) + ((|(z.1 : ℝ) - (y.1 : ℝ)| : ℝ) : ℂ)
      exact_mod_cast abs_sub_le (x.1 : ℝ) (z.1 : ℝ) (y.1 : ℝ)
    · change ((|(x.2 : ℝ) - (y.2 : ℝ)| : ℝ) : ℂ) ≤
        ((|(x.2 : ℝ) - (z.2 : ℝ)| : ℝ) : ℂ) + ((|(z.2 : ℝ) - (y.2 : ℝ)| : ℝ) : ℂ)
      exact_mod_cast abs_sub_le (x.2 : ℝ) (z.2 : ℝ) (y.2 : ℝ)

/-- Evaluation formula for `prodBoxMetric`. -/
@[simp]
theorem prodBoxMetric_dist (x y : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    prodBoxMetric.dist x y =
      (((|(x.1 : ℝ) - (y.1 : ℝ)| : ℝ) : ℂ), ((|(x.2 : ℝ) - (y.2 : ℝ)| : ℝ) : ℂ)) := rfl

end Example3

section Example4

/-- Example 4 (Banerjee–Paul): the discrete $M_2(\mathbb{C})$-valued metric on $\mathbb{R}$
taking value $I_2$ on distinct points and $0$ on equal points. -/
@[expose]
noncomputable def discreteMat2Metric :
    CStarValuedMetricSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  discreteMetric ℝ (1 : Matrix (Fin 2) (Fin 2) ℂ) zero_le_one one_ne_zero

/-- Evaluation formula for `discreteMat2Metric`. -/
@[simp]
theorem discreteMat2Metric_dist (x y : ℝ) :
    discreteMat2Metric.dist x y = if x = y then 0 else (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl

end Example4

section Example6

/-- In Example 6, the radius $r_1 = \mathrm{diag}(2, 6)$ lies in $M_2(\mathbb{C})_+$. -/
theorem example6_r1_nonneg :
    (0 : Matrix (Fin 2) (Fin 2) ℂ) ≤ diag2 2 6 := by
  rw [diag2_nonneg_iff]
  norm_num

/-- Example 6 (first radius): for $\alpha = 3$, $x_0 = 0$, and $r_1 = \mathrm{diag}(2, 6)$,
$C_{0, r_1}^{C^*} = \{-2, 2\}$. -/
theorem example6_circle_r1 :
    (diagRealMetric 3 (by norm_num)).circle 0 (diag2 2 6) = {-2, 2} := by
  ext x
  simp only [mem_circle_iff, diagRealMetric_dist, sub_zero, diag2_eq_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, _⟩
    rcases abs_cases x with ⟨hpos, hxpos⟩ | ⟨hneg, hxneg⟩
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl) <;> norm_num

/-- Example 6 (second radius): for $\alpha = 3$, $x_0 = 0$, and
$r_2 = \begin{bmatrix} 2 & 0 \\ -1 & 5 \end{bmatrix}$, $C_{0, r_2}^{C^*} = \emptyset$. -/
theorem example6_circle_r2 :
    (diagRealMetric 3 (by norm_num)).circle 0
      (Matrix.of ![![(2 : ℂ), 0], ![-1, 5]]) = ∅ := by
  ext x
  simp only [mem_circle_iff, diagRealMetric_dist, sub_zero, Set.mem_empty_iff_false, iff_false]
  intro h
  have h₁₀ := congr_fun (congr_fun h 1) 0
  simp at h₁₀

end Example6

section Example7

/-- The first coordinate `-3 / 2` of the points `(-3 / 2, ±1)` in Example 7 lies outside
`[-1, 1]`. -/
theorem example7_not_mem_box : (-3 / 2 : ℝ) ∉ Set.Icc (-1 : ℝ) 1 := by
  norm_num

/-- Example 7 on $[-1, 1] \times [-1, 1]$ (`prodBoxMetric`): around $(-1/2, 0)$ with radius
$(1, 1)$, only $(1/2, -1)$ and $(1/2, 1)$ lie on the circle inside $[-1, 1]^2$. -/
theorem example7_circle_box :
    prodBoxMetric.circle
      (⟨-1 / 2, by norm_num⟩, ⟨0, by norm_num⟩) ((1 : ℂ), (1 : ℂ)) =
      {(⟨1 / 2, by norm_num⟩, ⟨-1, by norm_num⟩),
       (⟨1 / 2, by norm_num⟩, ⟨1, by norm_num⟩)} := by
  ext x
  rcases x with ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
  simp only [mem_circle_iff, prodBoxMetric_dist, Prod.mk.injEq,
    Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
  change ((|x₁ - (-1 / 2 : ℝ)| : ℝ) : ℂ) = ((1 : ℝ) : ℂ) ∧
    ((|x₂ - (0 : ℝ)| : ℝ) : ℂ) = ((1 : ℝ) : ℂ) ↔ _
  simp only [Complex.ofReal_inj]
  rw [Set.mem_Icc] at hx₁ hx₂
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx₁_eq : x₁ = 1 / 2 := by
      rcases abs_cases (x₁ - -1 / 2) with ⟨_, ha⟩ | ⟨_, ha⟩ <;> linarith
    have hx₂_eq : x₂ = -1 ∨ x₂ = 1 := by
      rcases abs_cases (x₂ - 0) with ⟨_, ha⟩ | ⟨_, ha⟩
      · right; linarith
      · left; linarith
    rcases hx₂_eq with rfl | rfl
    · left; exact ⟨hx₁_eq, rfl⟩
    · right; exact ⟨hx₁_eq, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Example 7 on the ambient space $\mathbb{R}^2$ (`prodRealMetric`): around $(-1/2, 0)$ with
radius $(1, 1)$, $C_{(-1/2, 0), (1, 1)}^{C^*} = \{(-3/2, -1), (-3/2, 1), (1/2, -1), (1/2, 1)\}$. -/
theorem example7_circle_real2 :
    prodRealMetric.circle (-1 / 2, 0) ((1 : ℂ), (1 : ℂ)) =
      {(-3 / 2, -1), (-3 / 2, 1), (1 / 2, -1), (1 / 2, 1)} := by
  ext x
  rcases x with ⟨x₁, x₂⟩
  simp only [mem_circle_iff, prodRealMetric_dist, Prod.mk.injEq,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  change ((|x₁ - (-1 / 2 : ℝ)| : ℝ) : ℂ) = ((1 : ℝ) : ℂ) ∧
    ((|x₂ - (0 : ℝ)| : ℝ) : ℂ) = ((1 : ℝ) : ℂ) ↔ _
  simp only [Complex.ofReal_inj]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx₁ : x₁ = -3 / 2 ∨ x₁ = 1 / 2 := by
      rcases abs_cases (x₁ - -1 / 2) with ⟨_, ha⟩ | ⟨_, ha⟩
      · right; linarith
      · left; linarith
    have hx₂ : x₂ = -1 ∨ x₂ = 1 := by
      rcases abs_cases (x₂ - 0) with ⟨_, ha⟩ | ⟨_, ha⟩
      · right; linarith
      · left; linarith
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

end Example7

section Example8

/-- Example 8: in the discrete $M_2(\mathbb{C})$-valued metric space on $\mathbb{R}$, the circle
centered at $3$ of radius $I_2$ is $\mathbb{R} \setminus \{3\}$. -/
theorem example8_circle :
    discreteMat2Metric.circle 3 (1 : Matrix (Fin 2) (Fin 2) ℂ) = ({3} : Set ℝ)ᶜ := by
  ext x
  simp only [mem_circle_iff, discreteMat2Metric_dist, Set.mem_compl_iff, Set.mem_singleton_iff]
  by_cases hx : x = 3
  · subst hx
    simp
  · simp [hx]

end Example8

section Example9

/-- Example 9: the $M_2(\mathbb{C})$-valued metric
$d(x, y) = \mathrm{diag}(|e^x - e^y|, \alpha |e^x - e^y|)$ on $\mathbb{R}$ for $\alpha \ge 0$. -/
@[expose]
noncomputable def expDiagMetric (α : ℝ) (hα : 0 ≤ α) :
    CStarValuedMetricSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  dist x y := diag2 |Real.exp x - Real.exp y| (α * |Real.exp x - Real.exp y|)
  dist_nonneg x y :=
    (diag2_nonneg_iff _ _).mpr ⟨abs_nonneg _, mul_nonneg hα (abs_nonneg _)⟩
  dist_self x := by simp
  eq_of_dist_eq_zero {x y} h := by
    have h₀ : diag2 |Real.exp x - Real.exp y| (α * |Real.exp x - Real.exp y|) = diag2 0 0 := by
      simpa using h
    have habs : |Real.exp x - Real.exp y| = 0 := ((diag2_eq_iff _ _ _ _).mp h₀).1
    exact Real.exp_injective (sub_eq_zero.mp (abs_eq_zero.mp habs))
  dist_symm x y := by simp [abs_sub_comm]
  dist_triangle x y z := by
    rw [diag2_add, diag2_le_diag2_iff]
    refine ⟨abs_sub_le (Real.exp x) (Real.exp z) (Real.exp y), ?_⟩
    simpa [mul_add] using
      mul_le_mul_of_nonneg_left (abs_sub_le (Real.exp x) (Real.exp z) (Real.exp y)) hα

/-- Evaluation formula for `expDiagMetric`. -/
@[simp]
theorem expDiagMetric_dist (α : ℝ) (hα : 0 ≤ α) (x y : ℝ) :
    (expDiagMetric α hα).dist x y =
      diag2 |Real.exp x - Real.exp y| (α * |Real.exp x - Real.exp y|) := rfl

/-- Example 9 (first radius): for $\alpha = 2$, $x_0 = 1$, and
$r_1 = \mathrm{diag}(2e, 4e)$, $C_{1, r_1}^{C^*} = \{1 + \ln 3\}$. -/
theorem example9_circle_r1 :
    (expDiagMetric 2 (by norm_num)).circle 1 (diag2 (2 * Real.exp 1) (4 * Real.exp 1)) =
      {1 + Real.log 3} := by
  ext x
  simp only [mem_circle_iff, expDiagMetric_dist, diag2_eq_iff, Set.mem_singleton_iff]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · rintro ⟨h₁, _⟩
    have hexp_eq : Real.exp x = 3 * Real.exp 1 := by
      rcases abs_cases (Real.exp x - Real.exp 1) with ⟨_, ha⟩ | ⟨_, ha⟩ <;> linarith
    have hrhs : 3 * Real.exp 1 = Real.exp (1 + Real.log 3) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      ring
    exact Real.exp_injective (hexp_eq.trans hrhs)
  · rintro rfl
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    have hdiff : Real.exp 1 * 3 - Real.exp 1 = 2 * Real.exp 1 := by ring
    rw [hdiff, abs_of_pos (by positivity)]
    refine ⟨rfl, by ring⟩

/-- Example 9 (second radius): for $\alpha = 2$, $x_0 = 1$, and
$r_2 = \mathrm{diag}(e/2, e)$, $C_{1, r_2}^{C^*} = \{1 + \ln 3 - \ln 2, 1 - \ln 2\}$. -/
theorem example9_circle_r2 :
    (expDiagMetric 2 (by norm_num)).circle 1 (diag2 (Real.exp 1 / 2) (Real.exp 1)) =
      {1 + Real.log 3 - Real.log 2, 1 - Real.log 2} := by
  ext x
  simp only [mem_circle_iff, expDiagMetric_dist, diag2_eq_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h₁, _⟩
    rcases abs_cases (Real.exp x - Real.exp 1) with ⟨_, ha⟩ | ⟨_, ha⟩
    · left
      have hexp_eq : Real.exp x = Real.exp 1 * 3 / 2 := by linarith
      have hrhs : Real.exp 1 * 3 / 2 = Real.exp (1 + Real.log 3 - Real.log 2) := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3),
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_injective (hexp_eq.trans hrhs)
    · right
      have hexp_eq : Real.exp x = Real.exp 1 / 2 := by linarith
      have hrhs : Real.exp 1 / 2 = Real.exp (1 - Real.log 2) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_injective (hexp_eq.trans hrhs)
  · rintro (rfl | rfl)
    · rw [Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3),
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have hdiff : Real.exp 1 * 3 / 2 - Real.exp 1 = Real.exp 1 / 2 := by ring
      rw [hdiff, abs_of_pos (by positivity)]
      refine ⟨rfl, by ring⟩
    · rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have hdiff : Real.exp 1 / 2 - Real.exp 1 = -(Real.exp 1 / 2) := by ring
      rw [hdiff, abs_neg, abs_of_pos (by positivity)]
      refine ⟨rfl, by ring⟩

end Example9

section Example11

/-- Example 11: the self-mapping $Tx = x^{-1}$ for $x \neq 0$ and $T(0) = 0$ on $\mathbb{R}$. -/
@[expose]
noncomputable def example11Map (x : ℝ) : ℝ :=
  if x = 0 then 0 else x⁻¹

/-- Function-level unfolding of `example11Map`. -/
theorem example11Map_def :
    example11Map = fun x : ℝ ↦ if x = 0 then 0 else x⁻¹ := rfl

/-- Pointwise evaluation of `example11Map`. -/
@[simp, grind =]
theorem example11Map_apply (x : ℝ) :
    example11Map x = if x = 0 then 0 else x⁻¹ := rfl

/-- Example 11 satisfies condition `(2.2)` on $C_{0, r_1}^{C^*} = \{-2, 2\}$. -/
theorem example11_satisfies_caristi_descent :
    let d := diagRealMetric 3 (by norm_num)
    ∀ x ∈ d.circle 0 (diag2 2 6),
      d.dist x (example11Map x) ≤ radialPhi d 0 x - radialPhi d 0 (example11Map x) := by
  intro d x hx
  rw [example6_circle_r1] at hx
  rcases hx with rfl | rfl
  · simp only [d, diagRealMetric_dist, radialPhi_apply, example11Map_apply, sub_zero, diag2_sub,
      diag2_le_diag2_iff]
    norm_num
  · simp only [d, diagRealMetric_dist, radialPhi_apply, example11Map_apply, sub_zero, diag2_sub,
      diag2_le_diag2_iff]
    norm_num

/-- Example 11 violates condition `(2.3)` on $C_{0, r_1}^{C^*} = \{-2, 2\}$. -/
theorem example11_not_lower_radial :
    let d := diagRealMetric 3 (by norm_num)
    ¬ ∀ x ∈ d.circle 0 (diag2 2 6), diag2 2 6 ≤ d.dist (example11Map x) 0 := by
  intro d h
  have h₂ := h 2 (by simp [d, example6_circle_r1])
  simp only [d, diagRealMetric_dist, example11Map_apply, sub_zero, diag2_le_diag2_iff] at h₂
  norm_num at h₂

/-- Example 11: $C_{0, r_1}^{C^*}$ is not a fixed circle of `example11Map`. -/
theorem example11_not_isFixedCircle :
    ¬ IsFixedCircle (diagRealMetric 3 (by norm_num)) example11Map 0 (diag2 2 6) := by
  intro hfc
  have h₂ := hfc 2 (by simp [example6_circle_r1])
  simp only [example11Map_apply] at h₂
  norm_num at h₂

end Example11

section Example12

/-- Example 12: the self-mapping on $\mathbb{R}^2$ sending $(-3/2, \pm 1) \mapsto (-3/2, \pm 2)$,
$(1/2, \pm 1) \mapsto (1/2, \pm 2)$, and all points outside $C_{(-1/2, 0), (1, 1)}^{C^*}$ to
$(1, 5)$. -/
@[expose]
noncomputable def example12Map (x : ℝ × ℝ) : ℝ × ℝ :=
  if x = (-3 / 2, -1) then (-3 / 2, -2)
  else if x = (-3 / 2, 1) then (-3 / 2, 2)
  else if x = (1 / 2, -1) then (1 / 2, -2)
  else if x = (1 / 2, 1) then (1 / 2, 2)
  else (1, 5)

/-- Function-level unfolding of `example12Map`. -/
theorem example12Map_def :
    example12Map = fun x : ℝ × ℝ ↦
      if x = (-3 / 2, -1) then (-3 / 2, -2)
      else if x = (-3 / 2, 1) then (-3 / 2, 2)
      else if x = (1 / 2, -1) then (1 / 2, -2)
      else if x = (1 / 2, 1) then (1 / 2, 2)
      else (1, 5) := rfl

/-- Pointwise evaluation of `example12Map`. -/
@[simp, grind =]
theorem example12Map_apply (x : ℝ × ℝ) :
    example12Map x =
      if x = (-3 / 2, -1) then (-3 / 2, -2)
      else if x = (-3 / 2, 1) then (-3 / 2, 2)
      else if x = (1 / 2, -1) then (1 / 2, -2)
      else if x = (1 / 2, 1) then (1 / 2, 2)
      else (1, 5) := rfl

/-- The values of `example12Map` lie outside $[-1, 1] \times [-1, 1]$, so its codomain is the
ambient plane $\mathbb{R}^2$. -/
theorem example12_codomain_not_in_box :
    example12Map (1 / 2, 1) ∉ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  simp only [example12Map_apply, Set.mem_prod, Set.mem_Icc]
  split_ifs with h₁ h₂ h₃ <;> norm_num at *

/-- Example 12 satisfies condition `(2.3)` on $C_{(-1/2, 0), (1, 1)}^{C^*}$. -/
theorem example12_satisfies_lower_radial :
    ∀ x ∈ prodRealMetric.circle (-1 / 2, 0) ((1 : ℂ), (1 : ℂ)),
      ((1 : ℂ), (1 : ℂ)) ≤ prodRealMetric.dist (example12Map x) (-1 / 2, 0) := by
  intro x hx
  rw [example7_circle_real2] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · simp [example12Map, Prod.le_def]; norm_num
  · simp [example12Map, Prod.le_def]; norm_num
  · simp [example12Map, Prod.le_def]; norm_num
  · simp [example12Map, Prod.le_def]; norm_num

/-- Example 12 violates condition `(2.2)` on $C_{(-1/2, 0), (1, 1)}^{C^*}$. -/
theorem example12_not_caristi_descent :
    ¬ ∀ x ∈ prodRealMetric.circle (-1 / 2, 0) ((1 : ℂ), (1 : ℂ)),
      prodRealMetric.dist x (example12Map x) ≤
        radialPhi prodRealMetric (-1 / 2, 0) x -
          radialPhi prodRealMetric (-1 / 2, 0) (example12Map x) := by
  intro h
  have hpt := h (-3 / 2, -1) (by simp [example7_circle_real2])
  simp only [radialPhi_apply, example12Map_apply, ↓reduceIte, prodRealMetric_dist] at hpt
  have hsnd := (Prod.le_def.mp hpt).2
  change ((|-1 - -2| : ℝ) : ℂ) ≤ ((|-1 - 0| : ℝ) : ℂ) - ((|-2 - 0| : ℝ) : ℂ) at hsnd
  have hsnd_re := (RCLike.le_iff_re_im (K := ℂ)).mp hsnd |>.1
  simp at hsnd_re
  norm_num at hsnd_re

/-- Example 12: $C_{(-1/2, 0), (1, 1)}^{C^*}$ is not a fixed circle of `example12Map`. -/
theorem example12_not_isFixedCircle :
    ¬ IsFixedCircle prodRealMetric example12Map (-1 / 2, 0) ((1 : ℂ), (1 : ℂ)) := by
  intro hfc
  have hpt := hfc (-3 / 2, -1) (by simp [example7_circle_real2])
  simp [example12Map] at hpt

end Example12

section Example13

/-- The second radius $r_2 = \mathrm{diag}(e/2, e)$ from Example 9. -/
@[expose]
noncomputable def example13Radius : Matrix (Fin 2) (Fin 2) ℂ :=
  diag2 (Real.exp 1 / 2) (Real.exp 1)

/-- Function-level unfolding of `example13Radius`. -/
theorem example13Radius_def :
    example13Radius = diag2 (Real.exp 1 / 2) (Real.exp 1) := rfl

/-- Example 13: the self-mapping on $\mathbb{R}$ fixing $C_{1, r_2}^{C^*}$ and sending all
other points to $1 - \ln 3$. -/
@[expose]
noncomputable def example13Map (x : ℝ) : ℝ :=
  @ite _ (x ∈ (expDiagMetric 2 (by norm_num)).circle 1 example13Radius)
    (Classical.propDecidable _) x (1 - Real.log 3)

/-- Function-level unfolding of `example13Map`. -/
theorem example13Map_def :
    example13Map = fun x : ℝ ↦
      @ite _ (x ∈ (expDiagMetric 2 (by norm_num)).circle 1 example13Radius)
        (Classical.propDecidable _) x (1 - Real.log 3) :=
  rfl

/-- Pointwise evaluation of `example13Map`. -/
@[simp, grind =]
theorem example13Map_apply (x : ℝ) :
    example13Map x =
      @ite _ (x ∈ (expDiagMetric 2 (by norm_num)).circle 1 example13Radius)
        (Classical.propDecidable _) x (1 - Real.log 3) :=
  rfl

private theorem example13Map_of_mem {x : ℝ}
    (hx : x ∈ (expDiagMetric 2 (by norm_num)).circle 1 example13Radius) :
    example13Map x = x := by
  classical
  rw [example13Map_apply]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hx)

/-- Example 13 satisfies condition `(2.4)` on $C_{1, r_2}^{C^*}$. -/
theorem example13_satisfies_sum_radial_one :
    let d := expDiagMetric 2 (by norm_num)
    ∀ x ∈ d.circle 1 example13Radius,
      d.dist x (example13Map x) ≤
        radialPhi d 1 x + radialPhi d 1 (example13Map x) -
          (example13Radius + example13Radius) := by
  intro d x hx
  have hTx : example13Map x = x := example13Map_of_mem hx
  have hx₀ : d.dist x 1 = example13Radius := hx
  rw [hTx, d.dist_self, radialPhi_apply, hx₀, sub_self]

/-- Example 13 satisfies condition `(2.5)` on $C_{1, r_2}^{C^*}$. -/
theorem example13_satisfies_sum_radial_two :
    let d := expDiagMetric 2 (by norm_num)
    ∀ x ∈ d.circle 1 example13Radius,
      d.dist (example13Map x) 1 ≤ example13Radius := by
  intro d x hx
  have hTx : example13Map x = x := example13Map_of_mem hx
  have hx₀ : d.dist x 1 = example13Radius := hx
  rw [hTx, hx₀]

/-- Example 13: $C_{1, r_2}^{C^*}$ is a fixed circle of `example13Map`. -/
theorem example13_isFixedCircle :
    IsFixedCircle (expDiagMetric 2 (by norm_num)) example13Map 1 example13Radius :=
  exists_fixedCircle_of_sum_radial _ _ _ _
    example13_satisfies_sum_radial_one example13_satisfies_sum_radial_two

end Example13

section Example14

/-- Example 14: `example12Map` satisfies condition `(2.4)` on $C_{(-1/2, 0), (1, 1)}^{C^*}$. -/
theorem example14_satisfies_sum_radial_one :
    ∀ x ∈ prodRealMetric.circle (-1 / 2, 0) ((1 : ℂ), (1 : ℂ)),
      prodRealMetric.dist x (example12Map x) ≤
        radialPhi prodRealMetric (-1 / 2, 0) x +
          radialPhi prodRealMetric (-1 / 2, 0) (example12Map x) -
          (((1 : ℂ), (1 : ℂ)) + ((1 : ℂ), (1 : ℂ))) := by
  intro x hx
  rw [example7_circle_real2] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · simp [example12Map, Prod.le_def]; norm_num
  · simp [example12Map, Prod.le_def]; norm_num
  · simp [example12Map, Prod.le_def]; norm_num
  · simp [example12Map, Prod.le_def]; norm_num

/-- Example 14: `example12Map` violates condition `(2.5)` on $C_{(-1/2, 0), (1, 1)}^{C^*}$. -/
theorem example14_not_sum_radial_two :
    ¬ ∀ x ∈ prodRealMetric.circle (-1 / 2, 0) ((1 : ℂ), (1 : ℂ)),
      prodRealMetric.dist (example12Map x) (-1 / 2, 0) ≤ ((1 : ℂ), (1 : ℂ)) := by
  intro h
  have hpt := h (-3 / 2, -1) (by simp [example7_circle_real2])
  simp only [example12Map_apply, ↓reduceIte, prodRealMetric_dist, Prod.le_def] at hpt
  have hsnd_re := (RCLike.le_iff_re_im (K := ℂ)).mp hpt.2 |>.1
  simp at hsnd_re

/-- Example 14: $C_{(-1/2, 0), (1, 1)}^{C^*}$ is not a fixed circle of `example12Map`. -/
theorem example14_not_isFixedCircle :
    ¬ IsFixedCircle prodRealMetric example12Map (-1 / 2, 0) ((1 : ℂ), (1 : ℂ)) :=
  example12_not_isFixedCircle

end Example14

section Example15

/-- Example 15: the self-mapping on $\mathbb{R}$ sending $C_{3, I_2}^{C^*}$ to $3$ and all
other points (namely $3$) to $0$. -/
@[expose]
noncomputable def example15Map (x : ℝ) : ℝ :=
  @ite _ (x ∈ (discreteMat2Metric.circle 3 (1 : Matrix (Fin 2) (Fin 2) ℂ) : Set ℝ))
    (Classical.propDecidable _) 3 0

/-- Function-level unfolding of `example15Map`. -/
theorem example15Map_def :
    example15Map = fun x : ℝ ↦
      @ite _ (x ∈ (discreteMat2Metric.circle 3 (1 : Matrix (Fin 2) (Fin 2) ℂ) : Set ℝ))
        (Classical.propDecidable _) 3 0 :=
  rfl

/-- Pointwise evaluation of `example15Map`. -/
@[simp, grind =]
theorem example15Map_apply (x : ℝ) :
    example15Map x =
      @ite _ (x ∈ (discreteMat2Metric.circle 3 (1 : Matrix (Fin 2) (Fin 2) ℂ) : Set ℝ))
        (Classical.propDecidable _) 3 0 :=
  rfl

private theorem example15Map_of_mem {x : ℝ}
    (hx : x ∈ discreteMat2Metric.circle 3 (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    example15Map x = 3 := by
  classical
  rw [example15Map_apply]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hx)

/-- Example 15 satisfies condition `(2.5)` on $C_{3, I_2}^{C^*}$. -/
theorem example15_satisfies_sum_radial_two :
    ∀ x ∈ discreteMat2Metric.circle 3 (1 : Matrix (Fin 2) (Fin 2) ℂ),
      discreteMat2Metric.dist (example15Map x) 3 ≤ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro x hx
  have hTx : example15Map x = 3 := example15Map_of_mem hx
  rw [hTx, discreteMat2Metric.dist_self]
  exact zero_le_one

/-- Example 15 violates condition `(2.4)` on $C_{3, I_2}^{C^*}$. -/
theorem example15_not_sum_radial_one :
    ¬ ∀ x ∈ discreteMat2Metric.circle 3 (1 : Matrix (Fin 2) (Fin 2) ℂ),
      discreteMat2Metric.dist x (example15Map x) ≤
        radialPhi discreteMat2Metric 3 x + radialPhi discreteMat2Metric 3 (example15Map x) -
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) + 1) := by
  intro h
  have hx₀ : (0 : ℝ) ∈ discreteMat2Metric.circle 3 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [example8_circle]
  have h₀ := h 0 hx₀
  have hT₀ : example15Map 0 = 3 := example15Map_of_mem hx₀
  have hd₀ : discreteMat2Metric.dist 0 3 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := hx₀
  rw [hT₀, radialPhi_apply, radialPhi_apply, hd₀, discreteMat2Metric.dist_self, add_zero] at h₀
  rw [← diag2_one, diag2_add, diag2_sub, diag2_le_diag2_iff] at h₀
  norm_num at h₀

/-- Example 15: $C_{3, I_2}^{C^*}$ is not a fixed circle of `example15Map`. -/
theorem example15_not_isFixedCircle :
    ¬ IsFixedCircle discreteMat2Metric example15Map 3 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro hfc
  have hx₀ : (0 : ℝ) ∈ discreteMat2Metric.circle 3 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [example8_circle]
  have h₀ := hfc 0 hx₀
  have hT₀ : example15Map 0 = 3 := example15Map_of_mem hx₀
  rw [hT₀] at h₀
  norm_num at h₀

end Example15

section Example16

/-- The contraction matrix $A = \mathrm{diag}(1/5, -3/5)$ in Example 16. -/
@[expose]
noncomputable def example16Matrix : Matrix (Fin 2) (Fin 2) ℂ :=
  diag2 (1 / 5) (-3 / 5)

/-- Function-level unfolding of `example16Matrix`. -/
theorem example16Matrix_def :
    example16Matrix = diag2 (1 / 5) (-3 / 5) := rfl

/-- The operator norm of `example16Matrix` is `3 / 5`. -/
@[simp]
theorem norm_example16Matrix : ‖example16Matrix‖ = 3 / 5 := by
  rw [example16Matrix_def, norm_diag2]
  norm_num

/-- `example16Matrix` has norm strictly less than `1`. -/
theorem norm_example16Matrix_lt_one : ‖example16Matrix‖ < 1 := by
  rw [norm_example16Matrix]
  norm_num

/-- Example 16 satisfies condition `(2.6)` on $C_{1, r_2}^{C^*}$. -/
theorem example16_satisfies_contractive_radial_one :
    let d := expDiagMetric 2 (by norm_num)
    ∀ x ∈ d.circle 1 example13Radius,
      d.dist x (example13Map x) ≤ radialPhi d 1 x - radialPhi d 1 (example13Map x) := by
  intro d x hx
  have hTx : example13Map x = x := example13Map_of_mem hx
  rw [hTx, d.dist_self, sub_self]

/-- Example 16 satisfies condition `(2.7)` on $C_{1, r_2}^{C^*}$ for
$A = \mathrm{diag}(1/5, -3/5)$. -/
theorem example16_satisfies_contractive_radial_two :
    let d := expDiagMetric 2 (by norm_num)
    ∀ x ∈ d.circle 1 example13Radius,
      example13Radius ≤
        star example16Matrix * d.dist x (example13Map x) * example16Matrix +
          d.dist (example13Map x) 1 := by
  intro d x hx
  have hTx : example13Map x = x := example13Map_of_mem hx
  have hx₀ : d.dist x 1 = example13Radius := hx
  rw [hTx, d.dist_self, mul_zero, zero_mul, zero_add, hx₀]

/-- Example 16: $C_{1, r_2}^{C^*}$ is a fixed circle of `example13Map`. -/
theorem example16_isFixedCircle :
    IsFixedCircle (expDiagMetric 2 (by norm_num)) example13Map 1 example13Radius :=
  exists_fixedCircle_of_contractive_radial _ _ _ _ example16Matrix
    norm_example16Matrix_lt_one
    example16_satisfies_contractive_radial_one
    example16_satisfies_contractive_radial_two

end Example16

section Example17

/-- Example 17: `example15Map` satisfies condition `(2.6)` on $C_{3, I_2}^{C^*}$. -/
theorem example17_satisfies_contractive_radial_one :
    ∀ x ∈ discreteMat2Metric.circle 3 (1 : Matrix (Fin 2) (Fin 2) ℂ),
      discreteMat2Metric.dist x (example15Map x) ≤
        radialPhi discreteMat2Metric 3 x - radialPhi discreteMat2Metric 3 (example15Map x) := by
  intro x hx
  have hTx : example15Map x = 3 := example15Map_of_mem hx
  have hx₀ : discreteMat2Metric.dist x 3 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := hx
  rw [hTx, radialPhi_apply, radialPhi_apply, hx₀, discreteMat2Metric.dist_self, sub_zero]

/-- Example 17: there is no $A \in M_2(\mathbb{C})$ with $\|A\| < 1$ satisfying
$I_2 \preceq A^* I_2 A$. -/
theorem example17_not_contractive_identity_bound :
    ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      ‖A‖ < 1 ∧ (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ star A * 1 * A := by
  rintro ⟨A, hA_norm, hle⟩
  have hnorm_le : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ ‖star A * 1 * A‖ :=
    CStarAlgebra.norm_le_norm_of_le_of_nonneg hle zero_le_one
  have hsub : ‖star A * 1 * A‖ ≤ ‖A‖ ^ 2 := by
    calc
      ‖star A * 1 * A‖ = ‖star A * A‖ := by rw [mul_one]
      _ ≤ ‖star A‖ * ‖A‖ := norm_mul_le _ _
      _ = ‖A‖ ^ 2 := by rw [norm_star, sq]
  rw [norm_one] at hnorm_le
  nlinarith [norm_nonneg A]

/-- Example 17: `example15Map` violates condition `(2.7)` on $C_{3, I_2}^{C^*}$. -/
theorem example17_not_contractive_radial_two :
    ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℂ, ‖A‖ < 1 ∧
      ∀ x ∈ discreteMat2Metric.circle 3 (1 : Matrix (Fin 2) (Fin 2) ℂ),
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤
          star A * discreteMat2Metric.dist x (example15Map x) * A +
            discreteMat2Metric.dist (example15Map x) 3 := by
  rintro ⟨A, hA_norm, h⟩
  have hx₀ : (0 : ℝ) ∈ discreteMat2Metric.circle 3 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [example8_circle]
  have h₀ := h 0 hx₀
  have hT₀ : example15Map 0 = 3 := example15Map_of_mem hx₀
  have hd₀ : discreteMat2Metric.dist 0 3 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := hx₀
  rw [hT₀, hd₀, discreteMat2Metric.dist_self, add_zero] at h₀
  exact example17_not_contractive_identity_bound ⟨A, hA_norm, h₀⟩

/-- Example 17: $C_{3, I_2}^{C^*}$ is not a fixed circle of `example15Map`. -/
theorem example17_not_isFixedCircle :
    ¬ IsFixedCircle discreteMat2Metric example15Map 3 (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  example15_not_isFixedCircle

end Example17

section Example18

/-- Example 18: the self-mapping on $\mathbb{R}$ sending $C_{0, r_1}^{C^*} = \{-2, 2\}$ to $2$
and all other points to $-5$. -/
@[expose]
noncomputable def example18Map (x : ℝ) : ℝ :=
  @ite _ (x ∈ ((diagRealMetric 3 (by norm_num)).circle 0 (diag2 2 6) : Set ℝ))
    (Classical.propDecidable _) 2 (-5)

/-- Function-level unfolding of `example18Map`. -/
theorem example18Map_def :
    example18Map = fun x : ℝ ↦
      @ite _ (x ∈ ((diagRealMetric 3 (by norm_num)).circle 0 (diag2 2 6) : Set ℝ))
        (Classical.propDecidable _) 2 (-5) := rfl

/-- Pointwise evaluation of `example18Map`. -/
@[simp, grind =]
theorem example18Map_apply (x : ℝ) :
    example18Map x =
      @ite _ (x ∈ ((diagRealMetric 3 (by norm_num)).circle 0 (diag2 2 6) : Set ℝ))
        (Classical.propDecidable _) 2 (-5) := rfl

private theorem example18Map_of_mem {x : ℝ}
    (hx : x ∈ (diagRealMetric 3 (by norm_num)).circle 0 (diag2 2 6)) :
    example18Map x = 2 := by
  classical
  rw [example18Map_apply]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hx)

/-- The contraction matrix $A = \mathrm{diag}(-1/2, 1/2)$ in Example 18. -/
@[expose]
noncomputable def example18Matrix : Matrix (Fin 2) (Fin 2) ℂ :=
  diag2 (-1 / 2) (1 / 2)

/-- Function-level unfolding of `example18Matrix`. -/
theorem example18Matrix_def :
    example18Matrix = diag2 (-1 / 2) (1 / 2) := rfl

/-- The operator norm of `example18Matrix` is `1 / 2`. -/
@[simp]
theorem norm_example18Matrix : ‖example18Matrix‖ = 1 / 2 := by
  rw [example18Matrix_def, norm_diag2]
  norm_num

/-- `example18Matrix` has norm strictly less than `1`. -/
theorem norm_example18Matrix_lt_one : ‖example18Matrix‖ < 1 := by
  rw [norm_example18Matrix]
  norm_num

/-- Example 18 satisfies condition `(2.7)` on $C_{0, r_1}^{C^*} = \{-2, 2\}$ for
$A = \mathrm{diag}(-1/2, 1/2)$. -/
theorem example18_satisfies_contractive_radial_two :
    let d := diagRealMetric 3 (by norm_num)
    ∀ x ∈ d.circle 0 (diag2 2 6),
      diag2 2 6 ≤
        star example18Matrix * d.dist x (example18Map x) * example18Matrix +
          d.dist (example18Map x) 0 := by
  intro d x hx
  have hTx : example18Map x = 2 := example18Map_of_mem hx
  rw [example6_circle_r1] at hx
  rcases hx with rfl | rfl
  · rw [hTx]
    simp only [d, diagRealMetric_dist, example18Matrix_def, star_diag2, diag2_mul, diag2_add,
      diag2_le_diag2_iff]
    norm_num
  · rw [hTx]
    simp only [d, diagRealMetric_dist, example18Matrix_def, star_diag2, diag2_mul, diag2_add,
      diag2_le_diag2_iff]
    norm_num

/-- Example 18 violates condition `(2.6)` on $C_{0, r_1}^{C^*} = \{-2, 2\}$. -/
theorem example18_not_contractive_radial_one :
    let d := diagRealMetric 3 (by norm_num)
    ¬ ∀ x ∈ d.circle 0 (diag2 2 6),
      d.dist x (example18Map x) ≤ radialPhi d 0 x - radialPhi d 0 (example18Map x) := by
  intro d h
  have hxneg : (-2 : ℝ) ∈ d.circle 0 (diag2 2 6) := by simp [d, example6_circle_r1]
  have hneg := h (-2) hxneg
  have hTneg : example18Map (-2) = 2 := example18Map_of_mem hxneg
  rw [hTneg] at hneg
  simp only [d, diagRealMetric_dist, radialPhi_apply, sub_zero, diag2_sub,
    diag2_le_diag2_iff] at hneg
  norm_num at hneg

/-- Example 18: $C_{0, r_1}^{C^*}$ is not a fixed circle of `example18Map`. -/
theorem example18_not_isFixedCircle :
    ¬ IsFixedCircle (diagRealMetric 3 (by norm_num)) example18Map 0 (diag2 2 6) := by
  intro hfc
  have hxneg : (-2 : ℝ) ∈ (diagRealMetric 3 (by norm_num)).circle 0 (diag2 2 6) := by
    simp [example6_circle_r1]
  have hneg := hfc (-2) hxneg
  have hTneg : example18Map (-2) = 2 := example18Map_of_mem hxneg
  rw [hTneg] at hneg
  norm_num at hneg

end Example18

end Papers.arxiv_2104_03070
