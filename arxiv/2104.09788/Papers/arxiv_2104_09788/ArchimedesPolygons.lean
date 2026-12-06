module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Amal Nathan, "$\pi$ and Arc-Length",
   arXiv:2104.09788 (v1), https://arxiv.org/abs/2104.09788. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Inscribed and Circumscribed Polygons and Circle Area

Formalizes Sections 2 and 3 of Joseph Amal Nathan, *"$\pi$ and Arc-Length"* (`arXiv:2104.09788v1`).
Starting from regular $k$-gons ($k \ge 3$) inscribing and circumscribing a Euclidean circle of
radius $r > 0$ and repeatedly bisecting central angles to obtain regular $2^n k$-gons, we
establish the five Euclidean Pythagorean relations, the algebraic recurrences for the side
lengths $L_n, U_n$ and heights $a_n, b_n$, the monotonicity and convergence properties (Lemma 1),
the nested-interval characterization of the circle area $\mathcal{A} / r^2 = \pi$ (Theorem 1),
and $\mathcal{A} = \pi r^2$ (Corollary 1).

## Main declarations

- `inscribedSide`, `circumscribedSide`: side lengths $L_n, U_n$ of inscribed and circumscribed
  $2^n k$-gons.
- `apothemDeficit`, `tangentHeight`: radial segments $b_n, a_n$ between chord, arc, and tangents.
- `inscribedPerimeter`, `circumscribedPerimeter`: perimeters $P_n^L, P_n^U$.
- `inscribedArea`, `circumscribedArea`, `circleArea`: polygon areas $A_n^L, A_n^U$ and planar
  Lebesgue disk area $\mathcal{A}$ in `EuclideanSpace ℝ (Fin 2)`.
- `inscribedSide_strictAnti`, `circumscribedSide_strictAnti`,
  `inscribedPerimeter_and_area_strictMono`, `circumscribedPerimeter_and_area_strictAnti`:
  Lemma 1.
- `circleArea_div_radius_sq_eq`: Theorem 1.
- `circle_area_formula`: Corollary 1.

## Source correspondence

- Section 2 (`pi-rnl-rev_3.tex:42-48`, `Fig-1.pdf`): polygon bisection construction and scaling.
- Equations (1)–(7) (`pi-rnl-rev_3.tex:51-67`).
- Lemma 1 (`pi-rnl-rev_3.tex:69-74`).
- Theorem 1 (`pi-rnl-rev_3.tex:76-85`) and Corollary 1 (`pi-rnl-rev_3.tex:86-91`).

## Formalization Notes

- In Section 3 (`pi-rnl-rev_3.tex:73,84`), the intermediate identity
  $2^n k r L_{n-1} / 4 = r P_{n-1}^L / 2$ equals the stage-$n$ inscribed regular $2^n k$-gon area
  $A_n^L$ (`inscribedArea_succ_eq`) rather than $A_{n-1}^L$, and $A_n^L / r^2$ differs from
  $P_n^L / (2r)$ by the apothem ratio $\cos(\pi / (2^n k)) = 1 - b_n / r$ (`inscribedArea_def`).
  Defining $A_n^L = (r - b_n) P_n^L / 2$ preserves strict monotonicity (`Lemma 1(ii)`), the area
  sandwich $A_n^L < \mathcal{A} < A_n^U$ and deficit bounds
  $\mathcal{A} - A_n^L, A_n^U - \mathcal{A} \le \frac{1}{2}(a_n + b_n) P_n^L$
  (`area_sandwich_bounds`), and the limit
  $\mathcal{A}/r^2 = \mathrm{LUB}(\{P_n^L/(2r)\}) = \pi$ (`Theorem 1`).
-/

public section

namespace Papers.arxiv_2104_09788

open Real MeasureTheory Filter Topology Set

/-! ### Polygon Sequences and Euclidean Circle Area -/

/-- Number of sides $2^n k$ at stage $n$ of the bisection construction starting from a $k$-gon. -/
@[expose] def polySides (k n : ℕ) : ℕ := 2 ^ n * k

/-- Half the central angle $\pi / (2^n k)$ subtended by one side at stage $n$. -/
@[expose] noncomputable def polyHalfAngle (k n : ℕ) : ℝ :=
  Real.pi / ((2 : ℝ) ^ n * (k : ℝ))

/-- Side length $L_n = 2 r \sin(\pi / (2^n k))$ of the stage-$n$ inscribed regular $2^n k$-gon. -/
@[expose] noncomputable def inscribedSide (k : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  2 * r * Real.sin (polyHalfAngle k n)

/-- Side length $U_n = 2 r \tan(\pi / (2^n k))$ of the stage-$n$ circumscribed regular
$2^n k$-gon. -/
@[expose] noncomputable def circumscribedSide (k : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  2 * r * Real.tan (polyHalfAngle k n)

/-- Apothem deficit $b_n = r (1 - \cos(\pi / (2^n k)))$ from chord midpoint to circle arc. -/
@[expose] noncomputable def apothemDeficit (k : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  r * (1 - Real.cos (polyHalfAngle k n))

/-- Exterior tangent height $a_n = r (\sec(\pi / (2^n k)) - 1)$ from arc midpoint to tangent
vertex. -/
@[expose] noncomputable def tangentHeight (k : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  r * ((Real.cos (polyHalfAngle k n))⁻¹ - 1)

/-- Perimeter $P_n^L = 2^n k L_n$ of the stage-$n$ inscribed regular $2^n k$-gon. -/
@[expose] noncomputable def inscribedPerimeter (k : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ n * (k : ℝ)) * inscribedSide k r n

/-- Perimeter $P_n^U = 2^n k U_n$ of the stage-$n$ circumscribed regular $2^n k$-gon. -/
@[expose] noncomputable def circumscribedPerimeter (k : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ n * (k : ℝ)) * circumscribedSide k r n

/-- Area $A_n^L = (r - b_n) P_n^L / 2$ of the stage-$n$ inscribed regular $2^n k$-gon. -/
@[expose] noncomputable def inscribedArea (k : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  (r - apothemDeficit k r n) * inscribedPerimeter k r n / 2

/-- Area $A_n^U = r P_n^U / 2$ of the stage-$n$ circumscribed regular $2^n k$-gon. -/
@[expose] noncomputable def circumscribedArea (k : ℕ) (r : ℝ) (n : ℕ) : ℝ :=
  r * circumscribedPerimeter k r n / 2

/-- Euclidean area $\mathcal{A}(r)$ of the closed disk of radius $r$ in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def circleArea (r : ℝ) : ℝ :=
  (MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)).toReal

lemma polySides_def (k n : ℕ) : polySides k n = 2 ^ n * k := rfl

lemma polyHalfAngle_def (k n : ℕ) :
    polyHalfAngle k n = Real.pi / ((2 : ℝ) ^ n * (k : ℝ)) := rfl

lemma inscribedSide_def (k : ℕ) (r : ℝ) (n : ℕ) :
    inscribedSide k r n = 2 * r * Real.sin (polyHalfAngle k n) := rfl

lemma circumscribedSide_def (k : ℕ) (r : ℝ) (n : ℕ) :
    circumscribedSide k r n = 2 * r * Real.tan (polyHalfAngle k n) := rfl

lemma apothemDeficit_def (k : ℕ) (r : ℝ) (n : ℕ) :
    apothemDeficit k r n = r * (1 - Real.cos (polyHalfAngle k n)) := rfl

lemma tangentHeight_def (k : ℕ) (r : ℝ) (n : ℕ) :
    tangentHeight k r n = r * ((Real.cos (polyHalfAngle k n))⁻¹ - 1) := rfl

lemma inscribedPerimeter_def (k : ℕ) (r : ℝ) (n : ℕ) :
    inscribedPerimeter k r n = ((2 : ℝ) ^ n * (k : ℝ)) * inscribedSide k r n := rfl

lemma circumscribedPerimeter_def (k : ℕ) (r : ℝ) (n : ℕ) :
    circumscribedPerimeter k r n = ((2 : ℝ) ^ n * (k : ℝ)) * circumscribedSide k r n := rfl

lemma inscribedArea_def (k : ℕ) (r : ℝ) (n : ℕ) :
    inscribedArea k r n = (r - apothemDeficit k r n) * inscribedPerimeter k r n / 2 := rfl

lemma circumscribedArea_def (k : ℕ) (r : ℝ) (n : ℕ) :
    circumscribedArea k r n = r * circumscribedPerimeter k r n / 2 := rfl

lemma circleArea_def (r : ℝ) :
    circleArea r =
      (MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)).toReal := rfl

/-! ### Angle Bounds and Stage-Zero Scaling (Section 2) -/

/-- For $k \ge 3$, the stage-$n$ half-angle $\pi / (2^n k)$ is strictly positive. -/
lemma polyHalfAngle_pos {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : 0 < polyHalfAngle k n := by
  rw [polyHalfAngle_def]
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact div_pos Real.pi_pos (mul_pos (pow_pos two_pos n) hk0)

/-- For $k \ge 3$, the stage-$n$ half-angle is at most $\pi / 3 < \pi / 2$. -/
lemma polyHalfAngle_le_pi_div_three {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    polyHalfAngle k n ≤ Real.pi / 3 := by
  rw [polyHalfAngle_def]
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
  have hden : (3 : ℝ) ≤ (2 : ℝ) ^ n * (k : ℝ) := by nlinarith
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hden

/-- For $k \ge 3$, the stage-$n$ half-angle lies strictly below $\pi / 2$. -/
lemma polyHalfAngle_lt_pi_div_two {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    polyHalfAngle k n < Real.pi / 2 :=
  lt_of_le_of_lt (polyHalfAngle_le_pi_div_three hk n) (by linarith [Real.pi_pos])

/-- Bisecting a polygon doubles the sides and halves the central angle. -/
lemma polyHalfAngle_succ (k n : ℕ) :
    polyHalfAngle k (n + 1) = polyHalfAngle k n / 2 := by
  rw [polyHalfAngle_def, polyHalfAngle_def, pow_succ']
  ring

/-- Stage-shifted area identity: the stage-$(n+1)$ inscribed regular $2^{n+1}k$-gon has area
$A_{n+1}^L = r P_n^L / 2$ (`pi-rnl-rev_3.tex:73`, corrected from $A_n^L$). -/
theorem inscribedArea_succ_eq (k : ℕ) (r : ℝ) (n : ℕ) :
    inscribedArea k r (n + 1) = r * inscribedPerimeter k r n / 2 := by
  rw [inscribedArea_def, apothemDeficit_def, inscribedPerimeter_def, inscribedPerimeter_def,
    inscribedSide_def, inscribedSide_def, polyHalfAngle_succ, pow_succ']
  have hθ : polyHalfAngle k n = 2 * (polyHalfAngle k n / 2) := by ring
  conv_rhs => rw [hθ, Real.sin_two_mul]
  ring

/-- Stage-zero proportionality $L_0(k, r) r' = L_0(k, r') r$ for circles of radii $r, r'$. -/
theorem inscribedSide_zero_proportional (k : ℕ) (r r' : ℝ) :
    inscribedSide k r 0 * r' = inscribedSide k r' 0 * r := by
  simp only [inscribedSide_def]
  ring

/-- For a regular hexagon ($k = 6$), the stage-zero inscribed side equals the radius: $L_0 = r$. -/
theorem inscribedSide_zero_hexagon (r : ℝ) : inscribedSide 6 r 0 = r := by
  rw [inscribedSide_def, polyHalfAngle_def]
  have h6 : Real.pi / ((2 : ℝ) ^ 0 * ((6 : ℕ) : ℝ)) = Real.pi / 6 := by norm_num
  rw [h6, Real.sin_pi_div_six]
  ring

/-- For $k > 6$ and $r > 0$, the stage-zero inscribed side is strictly less than the radius. -/
theorem inscribedSide_zero_lt_radius {k : ℕ} (hk : 6 < k) {r : ℝ} (hr : 0 < r) :
    inscribedSide k r 0 < r := by
  rw [inscribedSide_def, polyHalfAngle_def]
  have hk6 : (6 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpos := polyHalfAngle_pos (by omega : 3 ≤ k) 0
  rw [polyHalfAngle_def] at hpos
  have hlt : Real.pi / ((2 : ℝ) ^ 0 * (k : ℝ)) < Real.pi / 6 := by
    rw [pow_zero, one_mul]
    exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hk6
  have hsin : Real.sin (Real.pi / ((2 : ℝ) ^ 0 * (k : ℝ))) < Real.sin (Real.pi / 6) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hlt
  rw [Real.sin_pi_div_six] at hsin
  nlinarith

/-! ### Pythagorean Relations and Algebraic Recurrences (Section 3, Equations 1–7) -/

private lemma cos_polyHalfAngle_pos {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    0 < Real.cos (polyHalfAngle k n) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [polyHalfAngle_pos hk n, Real.pi_pos], polyHalfAngle_lt_pi_div_two hk n⟩

private lemma sin_polyHalfAngle_pos {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    0 < Real.sin (polyHalfAngle k n) :=
  Real.sin_pos_of_mem_Ioo ⟨polyHalfAngle_pos hk n,
    lt_trans (polyHalfAngle_lt_pi_div_two hk n) (by linarith [Real.pi_pos])⟩

private lemma cos_polyHalfAngle_lt_one {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    Real.cos (polyHalfAngle k n) < 1 := by
  have hsin := sin_polyHalfAngle_pos hk n
  have hsc := Real.sin_sq_add_cos_sq (polyHalfAngle k n)
  nlinarith

/-- Positivity of $L_n, U_n, b_n, a_n$ for $k \ge 3$ and $r > 0$. -/
lemma stages_pos {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < inscribedSide k r n ∧ 0 < circumscribedSide k r n ∧
      0 < apothemDeficit k r n ∧ 0 < tangentHeight k r n := by
  have hsin := sin_polyHalfAngle_pos hk n
  have hcos := cos_polyHalfAngle_pos hk n
  have hcos1 := cos_polyHalfAngle_lt_one hk n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inscribedSide_def]; positivity
  · rw [circumscribedSide_def, Real.tan_eq_sin_div_cos]; positivity
  · rw [apothemDeficit_def]; nlinarith
  · rw [tangentHeight_def]
    have hinv : 1 < (Real.cos (polyHalfAngle k n))⁻¹ := (one_lt_inv₀ hcos).mpr hcos1
    nlinarith

/-- Eliminated relation $2 r b_{n-1} = L_n^2$ from Eqs. (1) and (2). -/
theorem two_mul_radius_mul_apothemDeficit (k : ℕ) (r : ℝ) (n : ℕ) :
    2 * r * apothemDeficit k r n = (inscribedSide k r (n + 1)) ^ 2 := by
  rw [apothemDeficit_def, inscribedSide_def, polyHalfAngle_succ]
  have hθ : polyHalfAngle k n = 2 * (polyHalfAngle k n / 2) := by ring
  rw [hθ, Real.cos_two_mul]
  have hhalf : 2 * (polyHalfAngle k n / 2) / 2 = polyHalfAngle k n / 2 := by ring
  rw [hhalf]
  have hsc := Real.sin_sq_add_cos_sq (polyHalfAngle k n / 2)
  linear_combination -4 * r ^ 2 * hsc

/-- Eq. (1): $b_{n-1}^2 = L_n^2 - (L_{n-1}/2)^2$. -/
theorem apothemDeficit_sq_eq (k : ℕ) (r : ℝ) (n : ℕ) :
    (apothemDeficit k r n) ^ 2 =
      (inscribedSide k r (n + 1)) ^ 2 - (inscribedSide k r n / 2) ^ 2 := by
  rw [← two_mul_radius_mul_apothemDeficit, apothemDeficit_def, inscribedSide_def]
  have hsc := Real.sin_sq_add_cos_sq (polyHalfAngle k n)
  linear_combination r ^ 2 * hsc

/-- Eq. (2): $(r - b_{n-1})^2 = r^2 - (L_{n-1}/2)^2$. -/
theorem radius_sub_apothemDeficit_sq_eq (k : ℕ) (r : ℝ) (n : ℕ) :
    (r - apothemDeficit k r n) ^ 2 = r ^ 2 - (inscribedSide k r n / 2) ^ 2 := by
  rw [apothemDeficit_def, inscribedSide_def]
  have hsc := Real.sin_sq_add_cos_sq (polyHalfAngle k n)
  linear_combination r ^ 2 * hsc

/-- Eliminated relation $4 r a_{n-1} = U_{n-1} U_n$ from Eqs. (3) and (4). -/
theorem four_mul_radius_mul_tangentHeight {k : ℕ} (hk : 3 ≤ k) (r : ℝ) (n : ℕ) :
    4 * r * tangentHeight k r n = circumscribedSide k r n * circumscribedSide k r (n + 1) := by
  rw [tangentHeight_def, circumscribedSide_def, circumscribedSide_def, polyHalfAngle_succ]
  set φ := polyHalfAngle k n / 2
  have h2φ : polyHalfAngle k n = 2 * φ := by ring
  rw [h2φ, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul]
  have hcos2 : 2 * Real.cos φ ^ 2 - 1 ≠ 0 := by
    rw [← Real.cos_two_mul, ← h2φ]; exact (cos_polyHalfAngle_pos hk n).ne'
  have hcos : Real.cos φ ≠ 0 := by
    have h := cos_polyHalfAngle_pos hk (n + 1)
    rw [polyHalfAngle_succ] at h
    exact h.ne'
  have hsc := Real.sin_sq_add_cos_sq φ
  field_simp [hcos2, hcos]
  rw [← hsc]
  ring

/-- Eq. (4): $(r + a_{n-1})^2 = r^2 + (U_{n-1}/2)^2$. -/
theorem radius_add_tangentHeight_sq_eq {k : ℕ} (hk : 3 ≤ k) (r : ℝ) (n : ℕ) :
    (r + tangentHeight k r n) ^ 2 = r ^ 2 + (circumscribedSide k r n / 2) ^ 2 := by
  rw [tangentHeight_def, circumscribedSide_def, Real.tan_eq_sin_div_cos]
  have hcos : Real.cos (polyHalfAngle k n) ≠ 0 := (cos_polyHalfAngle_pos hk n).ne'
  have hsc := Real.sin_sq_add_cos_sq (polyHalfAngle k n)
  field_simp [hcos]
  linear_combination -r ^ 2 * hsc

/-- Eq. (3) (expanded and factored):
$a_{n-1}^2 = (U_{n-1}/2 - U_n/2)^2 - (U_n/2)^2 = \frac{U_{n-1}}{4}(U_{n-1} - 2 U_n)$. -/
theorem tangentHeight_sq_eq {k : ℕ} (hk : 3 ≤ k) (r : ℝ) (n : ℕ) :
    (tangentHeight k r n) ^ 2 =
      (circumscribedSide k r n / 2 - circumscribedSide k r (n + 1) / 2) ^ 2 -
        (circumscribedSide k r (n + 1) / 2) ^ 2 ∧
    (tangentHeight k r n) ^ 2 =
      circumscribedSide k r n / 4 *
        (circumscribedSide k r n - 2 * circumscribedSide k r (n + 1)) := by
  have h4 := four_mul_radius_mul_tangentHeight hk r n
  have hra := radius_add_tangentHeight_sq_eq hk r n
  refine ⟨?_, ?_⟩
  · linear_combination hra - h4 / 2
  · linear_combination hra - h4 / 2

/-- Eq. (5): $(a_{n-1} + b_{n-1})^2 = (U_{n-1}/2)^2 - (L_{n-1}/2)^2$. -/
theorem tangentHeight_add_apothemDeficit_sq_eq {k : ℕ} (hk : 3 ≤ k) (r : ℝ) (n : ℕ) :
    (tangentHeight k r n + apothemDeficit k r n) ^ 2 =
      (circumscribedSide k r n / 2) ^ 2 - (inscribedSide k r n / 2) ^ 2 := by
  rw [tangentHeight_def, apothemDeficit_def, circumscribedSide_def, inscribedSide_def,
    Real.tan_eq_sin_div_cos]
  have hcos : Real.cos (polyHalfAngle k n) ≠ 0 := (cos_polyHalfAngle_pos hk n).ne'
  have hsc := Real.sin_sq_add_cos_sq (polyHalfAngle k n)
  field_simp [hcos]
  linear_combination (-r ^ 2 + r ^ 2 * Real.cos (polyHalfAngle k n) ^ 2) * hsc

/-- Eq. (6):
$\frac{U_{n-1}}{2r} = \frac{L_{n-1}/(2r)}{\sqrt{1 - (L_{n-1}/(2r))^2}}$. -/
theorem circumscribedSide_ratio_eq {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    circumscribedSide k r n / (2 * r) =
      (inscribedSide k r n / (2 * r)) /
        Real.sqrt (1 - (inscribedSide k r n / (2 * r)) ^ 2) := by
  rw [circumscribedSide_def, inscribedSide_def, Real.tan_eq_sin_div_cos]
  have hcos : 0 < Real.cos (polyHalfAngle k n) := cos_polyHalfAngle_pos hk n
  have hsc : 1 - Real.sin (polyHalfAngle k n) ^ 2 = Real.cos (polyHalfAngle k n) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (polyHalfAngle k n)]
  have h1 : inscribedSide k r n / (2 * r) = Real.sin (polyHalfAngle k n) := by
    rw [inscribedSide_def]; field_simp [hr.ne']
  rw [← inscribedSide_def, h1, hsc, Real.sqrt_sq hcos.le]
  field_simp [hr.ne', hcos.ne']

/-- Eq. (7):
$2 \left(\frac{L_n}{2r}\right)^2 = 1 - \sqrt{1 - \left(\frac{L_{n-1}}{2r}\right)^2}$. -/
theorem inscribedSide_ratio_recurrence {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    2 * (inscribedSide k r (n + 1) / (2 * r)) ^ 2 =
      1 - Real.sqrt (1 - (inscribedSide k r n / (2 * r)) ^ 2) := by
  have hcos : 0 < Real.cos (polyHalfAngle k n) := cos_polyHalfAngle_pos hk n
  have hsc : 1 - Real.sin (polyHalfAngle k n) ^ 2 = Real.cos (polyHalfAngle k n) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (polyHalfAngle k n)]
  have h1 : inscribedSide k r n / (2 * r) = Real.sin (polyHalfAngle k n) := by
    rw [inscribedSide_def]; field_simp [hr.ne']
  rw [h1, hsc, Real.sqrt_sq hcos.le]
  have hb := two_mul_radius_mul_apothemDeficit k r n
  rw [apothemDeficit_def] at hb
  have h2 : (inscribedSide k r (n + 1)) ^ 2 = 2 * r ^ 2 * (1 - Real.cos (polyHalfAngle k n)) := by
    linarith
  field_simp [hr.ne']
  linarith

/-! ### Lemma 1: Monotonicity, Null Convergence, and Radius Independence -/

/-- Lemma 1(i) for $U_n$: $\{U_n\}$ is strictly decreasing. -/
theorem circumscribedSide_strictAnti {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) :
    StrictAnti (circumscribedSide k r) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have ⟨_, hU, _, ha⟩ := stages_pos hk hr n
  have hfac := (tangentHeight_sq_eq hk r n).2
  have ha2 : 0 < (tangentHeight k r n) ^ 2 := sq_pos_of_pos ha
  have hdiff : 0 < circumscribedSide k r n - 2 * circumscribedSide k r (n + 1) := by
    nlinarith
  have ⟨_, hU1, _, _⟩ := stages_pos hk hr (n + 1)
  linarith

/-- Lemma 1(i) for $L_n$: $\{L_n\}$ is strictly decreasing. -/
theorem inscribedSide_strictAnti {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) :
    StrictAnti (inscribedSide k r) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  rw [inscribedSide_def, inscribedSide_def]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by have := polyHalfAngle_pos hk (n + 1); linarith [Real.pi_pos])
    (polyHalfAngle_lt_pi_div_two hk n).le
    (by rw [polyHalfAngle_succ]; linarith [polyHalfAngle_pos hk n])

/-- Lemma 1(i) for $a_n$: $\{a_n\}$ is strictly decreasing. -/
theorem tangentHeight_strictAnti {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) :
    StrictAnti (tangentHeight k r) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hU0 := circumscribedSide_strictAnti hk hr (Nat.lt_succ_self n)
  have hU1 := circumscribedSide_strictAnti hk hr (Nat.lt_succ_self (n + 1))
  have ⟨_, hUp0, _, _⟩ := stages_pos hk hr n
  have ⟨_, hUp1, _, _⟩ := stages_pos hk hr (n + 1)
  have ⟨_, hUp2, _, _⟩ := stages_pos hk hr (n + 2)
  have h40 := four_mul_radius_mul_tangentHeight hk r n
  have h41 := four_mul_radius_mul_tangentHeight hk r (n + 1)
  nlinarith

/-- Lemma 1(i) for $b_n$: $\{b_n\}$ is strictly decreasing. -/
theorem apothemDeficit_strictAnti {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) :
    StrictAnti (apothemDeficit k r) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hL := inscribedSide_strictAnti hk hr (Nat.lt_succ_self (n + 1))
  have ⟨hLp1, _, _, _⟩ := stages_pos hk hr (n + 1)
  have ⟨hLp2, _, _, _⟩ := stages_pos hk hr (n + 2)
  have h20 := two_mul_radius_mul_apothemDeficit k r n
  have h21 := two_mul_radius_mul_apothemDeficit k r (n + 1)
  nlinarith

/-- Algebraic step in Lemma 1(i): setting $k_n = L_n / L_{n+1}$,
$L_{n+1} (L_{n+1}^2 - (4 - k_n^2) r^2) = 0$. -/
theorem inscribedSide_ratio_cubic {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    inscribedSide k r (n + 1) *
      ((inscribedSide k r (n + 1)) ^ 2 -
        (4 - (inscribedSide k r n / inscribedSide k r (n + 1)) ^ 2) * r ^ 2) = 0 := by
  have ⟨hLn, _, _, _⟩ := stages_pos hk hr n
  have ⟨hLn1, _, _, _⟩ := stages_pos hk hr (n + 1)
  have hrec := inscribedSide_ratio_recurrence hk hr n
  have hrad : Real.sqrt (1 - (inscribedSide k r n / (2 * r)) ^ 2) =
      1 - 2 * (inscribedSide k r (n + 1) / (2 * r)) ^ 2 := by linarith
  have hsq : (1 - 2 * (inscribedSide k r (n + 1) / (2 * r)) ^ 2) ^ 2 =
      1 - (inscribedSide k r n / (2 * r)) ^ 2 := by
    rw [← hrad, Real.sq_sqrt]
    rw [inscribedSide_def]
    have h1 : 2 * r * Real.sin (polyHalfAngle k n) / (2 * r) = Real.sin (polyHalfAngle k n) := by
      field_simp [hr.ne']
    rw [h1]
    nlinarith [Real.sin_sq_add_cos_sq (polyHalfAngle k n)]
  field_simp [hr.ne', hLn1.ne'] at hsq ⊢
  linarith

/-- Lemma 1(i) null limits: $\{L_n\}$, $\{U_n\}$, $\{a_n\}$, $\{b_n\}$ all converge to $0$. -/
theorem tendsto_stages_zero {k : ℕ} (hk : 3 ≤ k) (r : ℝ) :
    Tendsto (inscribedSide k r) atTop (𝓝 0) ∧
      Tendsto (circumscribedSide k r) atTop (𝓝 0) ∧
      Tendsto (tangentHeight k r) atTop (𝓝 0) ∧
      Tendsto (apothemDeficit k r) atTop (𝓝 0) := by
  have hθ : Tendsto (polyHalfAngle k) atTop (𝓝 0) := by
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * (k : ℝ)) atTop atTop :=
      Tendsto.atTop_mul_const hk0 (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hdiv : Tendsto (fun n : ℕ ↦ Real.pi / ((2 : ℝ) ^ n * (k : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hpow
    exact hdiv
  have hL : Tendsto (inscribedSide k r) atTop (𝓝 0) := by
    have hsin : Tendsto (fun n ↦ Real.sin (polyHalfAngle k n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sin_zero] using (Real.continuous_sin.tendsto 0).comp hθ
    rw [show inscribedSide k r = fun n ↦ 2 * r * Real.sin (polyHalfAngle k n) from
      funext (inscribedSide_def k r)]
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * r)).mul hsin
  have hcos : Tendsto (fun n ↦ Real.cos (polyHalfAngle k n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hθ
  have hU : Tendsto (circumscribedSide k r) atTop (𝓝 0) := by
    have htan : Tendsto (fun n ↦ Real.tan (polyHalfAngle k n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.tan_zero] using
        (Real.continuousAt_tan.mpr (by norm_num)).tendsto.comp hθ
    rw [show circumscribedSide k r = fun n ↦ 2 * r * Real.tan (polyHalfAngle k n) from
      funext (circumscribedSide_def k r)]
    simpa only [mul_zero] using (tendsto_const_nhds (x := 2 * r)).mul htan
  have hb : Tendsto (apothemDeficit k r) atTop (𝓝 0) := by
    rw [show apothemDeficit k r = fun n ↦ r * (1 - Real.cos (polyHalfAngle k n)) from
      funext (apothemDeficit_def k r)]
    simpa only [sub_self, mul_zero] using
      (tendsto_const_nhds (x := r)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hcos)
  have ha : Tendsto (tangentHeight k r) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ (Real.cos (polyHalfAngle k n))⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hcos.inv₀ one_ne_zero
    rw [show tangentHeight k r = fun n ↦ r * ((Real.cos (polyHalfAngle k n))⁻¹ - 1) from
      funext (tangentHeight_def k r)]
    simpa only [sub_self, mul_zero] using
      (tendsto_const_nhds (x := r)).mul (hinv.sub (tendsto_const_nhds (x := (1 : ℝ))))
  exact ⟨hL, hU, ha, hb⟩

/-- Lemma 1(ii): $\{P_n^L\}$ and $\{A_n^L\}$ are strictly increasing. -/
theorem inscribedPerimeter_and_area_strictMono {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) :
    StrictMono (inscribedPerimeter k r) ∧ StrictMono (inscribedArea k r) := by
  have hP : StrictMono (inscribedPerimeter k r) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    have ⟨hLn, _, hb, _⟩ := stages_pos hk hr n
    have ⟨hLn1, _, _, _⟩ := stages_pos hk hr (n + 1)
    have hb2 : 0 < (apothemDeficit k r n) ^ 2 := sq_pos_of_pos hb
    have hbeq := apothemDeficit_sq_eq k r n
    have hdiv : (inscribedSide k r n / 2) ^ 2 = (inscribedSide k r n) ^ 2 / 4 := by ring
    have hsq : (inscribedSide k r n) ^ 2 < (2 * inscribedSide k r (n + 1)) ^ 2 := by linarith
    have h2L : inscribedSide k r n < 2 * inscribedSide k r (n + 1) := by nlinarith
    rw [inscribedPerimeter_def, inscribedPerimeter_def, pow_succ']
    have hk0 : (0 : ℝ) < (2 : ℝ) ^ n * (k : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    calc
      ((2 : ℝ) ^ n * (k : ℝ)) * inscribedSide k r n
          < ((2 : ℝ) ^ n * (k : ℝ)) * (2 * inscribedSide k r (n + 1)) :=
        mul_lt_mul_of_pos_left h2L hk0
      _ = (2 * (2 : ℝ) ^ n * (k : ℝ)) * inscribedSide k r (n + 1) := by ring
  refine ⟨hP, strictMono_nat_of_lt_succ fun n ↦ ?_⟩
  have ⟨hLn, _, hbn, _⟩ := stages_pos hk hr n
  have hPn : 0 < inscribedPerimeter k r n := by
    rw [inscribedPerimeter_def]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  rw [inscribedArea_def, inscribedArea_succ_eq]
  nlinarith

/-- Lemma 1(iii): $\{P_n^U\}$ and $\{A_n^U\}$ are strictly decreasing. -/
theorem circumscribedPerimeter_and_area_strictAnti {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) :
    StrictAnti (circumscribedPerimeter k r) ∧ StrictAnti (circumscribedArea k r) := by
  have hP : StrictAnti (circumscribedPerimeter k r) := by
    refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    have ⟨_, hUn, _, ha⟩ := stages_pos hk hr n
    have ha2 : 0 < (tangentHeight k r n) ^ 2 := sq_pos_of_pos ha
    have hfac := (tangentHeight_sq_eq hk r n).2
    have h2U : 2 * circumscribedSide k r (n + 1) < circumscribedSide k r n := by nlinarith
    rw [circumscribedPerimeter_def, circumscribedPerimeter_def, pow_succ']
    have hk0 : (0 : ℝ) < (2 : ℝ) ^ n * (k : ℝ) := by
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    calc
      (2 * (2 : ℝ) ^ n * (k : ℝ)) * circumscribedSide k r (n + 1)
          = ((2 : ℝ) ^ n * (k : ℝ)) * (2 * circumscribedSide k r (n + 1)) := by ring
      _ < ((2 : ℝ) ^ n * (k : ℝ)) * circumscribedSide k r n :=
        mul_lt_mul_of_pos_left h2U hk0
  refine ⟨hP, fun m n hmn ↦ ?_⟩
  rw [circumscribedArea_def, circumscribedArea_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hP hmn) hr) two_pos

/-- Lemma 1(iv): $\{P_n^L / (2r)\}$ and $\{P_n^U / (2r)\}$ have values independent of $r > 0$. -/
theorem perimeter_ratios_indep_radius (k : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (n : ℕ) :
    inscribedPerimeter k r₁ n / (2 * r₁) = inscribedPerimeter k r₂ n / (2 * r₂) ∧
      circumscribedPerimeter k r₁ n / (2 * r₁) = circumscribedPerimeter k r₂ n / (2 * r₂) := by
  refine ⟨?_, ?_⟩
  · simp only [inscribedPerimeter_def, inscribedSide_def]
    field_simp [hr₁.ne', hr₂.ne']
  · simp only [circumscribedPerimeter_def, circumscribedSide_def]
    field_simp [hr₁.ne', hr₂.ne']

/-! ### Theorem 1 and Corollary 1: Circle Area Sandwich and $\mathcal{A} = \pi r^2$ -/

/-- Elementary trigonometric sandwich $\sin \theta < \theta < \tan \theta$ for
$0 < \theta < \pi / 2$. -/
private lemma sin_lt_id_lt_tan {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi / 2) :
    Real.sin θ < θ ∧ θ < Real.tan θ :=
  ⟨Real.sin_lt h0, Real.lt_tan h0 hpi⟩

/-- Circle area in `EuclideanSpace ℝ (Fin 2)` equals $\pi r^2$ for $0 \le r$. -/
theorem circleArea_eq_pi_mul_sq {r : ℝ} (hr : 0 ≤ r) : circleArea r = Real.pi * r ^ 2 := by
  rw [circleArea_def, EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_mul, ← ENNReal.ofReal_pow hr, ENNReal.toReal_ofReal (sq_nonneg r),
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

/-- Sandwich bounds (Eq. (8)) for the circle area $\mathcal{A}$:
$A_n^L < \mathcal{A} < A_n^U$, and both $\delta_n^L = \mathcal{A} - A_n^L$ and
$\delta_n^U = A_n^U - \mathcal{A}$ are bounded above by
$2^n k \cdot \frac{1}{2}(a_n + b_n) L_n = \frac{1}{2}(a_n + b_n) P_n^L$. -/
theorem area_sandwich_bounds {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    inscribedArea k r n < circleArea r ∧
      circleArea r < circumscribedArea k r n ∧
      circleArea r - inscribedArea k r n ≤
        (tangentHeight k r n + apothemDeficit k r n) * inscribedPerimeter k r n / 2 ∧
      circumscribedArea k r n - circleArea r ≤
        (tangentHeight k r n + apothemDeficit k r n) * inscribedPerimeter k r n / 2 := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hN : (0 : ℝ) < (2 : ℝ) ^ n * (k : ℝ) := mul_pos (pow_pos two_pos n) hk0
  have hθ0 := polyHalfAngle_pos hk n
  have hθpi := polyHalfAngle_lt_pi_div_two hk n
  obtain ⟨hsinθ, hθtan⟩ := sin_lt_id_lt_tan hθ0 hθpi
  have hA : circleArea r = r ^ 2 * ((2 : ℝ) ^ n * (k : ℝ)) * polyHalfAngle k n := by
    rw [circleArea_eq_pi_mul_sq hr.le, polyHalfAngle_def]
    field_simp [hN.ne']
  have hAL : inscribedArea k r n =
      r ^ 2 * ((2 : ℝ) ^ n * (k : ℝ)) *
        (Real.sin (polyHalfAngle k n) * Real.cos (polyHalfAngle k n)) := by
    rw [inscribedArea_def, apothemDeficit_def, inscribedPerimeter_def, inscribedSide_def]; ring
  have hAU : circumscribedArea k r n =
      r ^ 2 * ((2 : ℝ) ^ n * (k : ℝ)) * Real.tan (polyHalfAngle k n) := by
    rw [circumscribedArea_def, circumscribedPerimeter_def, circumscribedSide_def]; ring
  have hdiff : circumscribedArea k r n - inscribedArea k r n =
      (tangentHeight k r n + apothemDeficit k r n) * inscribedPerimeter k r n / 2 := by
    rw [hAU, hAL, tangentHeight_def, apothemDeficit_def, inscribedPerimeter_def,
      inscribedSide_def, Real.tan_eq_sin_div_cos]
    have hcos : Real.cos (polyHalfAngle k n) ≠ 0 := (cos_polyHalfAngle_pos hk n).ne'
    field_simp [hcos]
    ring
  have hrN : 0 < r ^ 2 * ((2 : ℝ) ^ n * (k : ℝ)) := mul_pos (sq_pos_of_pos hr) hN
  have hcos : 0 < Real.cos (polyHalfAngle k n) := cos_polyHalfAngle_pos hk n
  have hcos1 : Real.cos (polyHalfAngle k n) < 1 := cos_polyHalfAngle_lt_one hk n
  have hsin : 0 < Real.sin (polyHalfAngle k n) := sin_polyHalfAngle_pos hk n
  have hlt1 : inscribedArea k r n < circleArea r := by
    rw [hAL, hA]
    have hsin_cos : Real.sin (polyHalfAngle k n) * Real.cos (polyHalfAngle k n) <
        polyHalfAngle k n := by nlinarith
    exact mul_lt_mul_of_pos_left hsin_cos hrN
  have hlt2 : circleArea r < circumscribedArea k r n := by
    rw [hA, hAU]; exact mul_lt_mul_of_pos_left hθtan hrN
  refine ⟨hlt1, hlt2, by linarith, by linarith⟩

/-- Convergence of $A_n^L \to \mathcal{A}$ and $A_n^U \to \mathcal{A}$ and nested-interval
uniqueness $\bigcap_n [A_n^L, A_n^U] = \{\mathcal{A}\}$. -/
theorem tendsto_areas_and_nested_unique {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) :
    Tendsto (inscribedArea k r) atTop (𝓝 (circleArea r)) ∧
      Tendsto (circumscribedArea k r) atTop (𝓝 (circleArea r)) ∧
      (⋂ n : ℕ, Set.Icc (inscribedArea k r n) (circumscribedArea k r n)) = {circleArea r} := by
  obtain ⟨_, _, ha0, hb0⟩ := tendsto_stages_zero hk r
  have hP_le : ∀ n : ℕ, inscribedPerimeter k r n ≤ 2 * Real.pi * r := by
    intro n
    have hA := (area_sandwich_bounds hk hr (n + 1)).1
    rw [inscribedArea_succ_eq, circleArea_eq_pi_mul_sq hr.le] at hA
    nlinarith
  have hP_nn : ∀ n : ℕ, 0 ≤ inscribedPerimeter k r n := by
    intro n
    have ⟨hLn, _, _, _⟩ := stages_pos hk hr n
    rw [inscribedPerimeter_def]
    positivity
  have hbound : Tendsto
      (fun n ↦ (tangentHeight k r n + apothemDeficit k r n) * inscribedPerimeter k r n / 2)
      atTop (𝓝 0) := by
    have h2 : Tendsto
        (fun n ↦ (tangentHeight k r n + apothemDeficit k r n) * (2 * Real.pi * r) / 2)
        atTop (𝓝 0) := by
      simpa using ((ha0.add hb0).mul_const (2 * Real.pi * r)).div_const 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n ↦ ?_) (fun n ↦ ?_)
    · have := hP_nn n
      have ⟨_, _, hbn, han⟩ := stages_pos hk hr n
      positivity
    · have ⟨_, _, hbn, han⟩ := stages_pos hk hr n
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hP_le n) (by positivity)) two_pos.le
  have hAL : Tendsto (inscribedArea k r) atTop (𝓝 (circleArea r)) := by
    have h0 : Tendsto (fun n ↦ circleArea r - inscribedArea k r n) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun n ↦ by linarith [(area_sandwich_bounds hk hr n).1])
        (fun n ↦ (area_sandwich_bounds hk hr n).2.2.1)
    have h1 : Tendsto (fun n ↦ circleArea r - (circleArea r - inscribedArea k r n)) atTop
        (𝓝 (circleArea r - 0)) := tendsto_const_nhds.sub h0
    simpa only [sub_sub_cancel, sub_zero] using h1
  have hAU : Tendsto (circumscribedArea k r) atTop (𝓝 (circleArea r)) := by
    have h0 : Tendsto (fun n ↦ circumscribedArea k r n - circleArea r) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun n ↦ by linarith [(area_sandwich_bounds hk hr n).2.1])
        (fun n ↦ (area_sandwich_bounds hk hr n).2.2.2)
    have h1 : Tendsto (fun n ↦ (circumscribedArea k r n - circleArea r) + circleArea r) atTop
        (𝓝 (0 + circleArea r)) := h0.add tendsto_const_nhds
    simpa only [sub_add_cancel, zero_add] using h1
  have hinter :
      (⋂ n : ℕ, Set.Icc (inscribedArea k r n) (circumscribedArea k r n)) = {circleArea r} := by
    ext A'
    simp only [Set.mem_iInter, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · intro hA'
      by_contra hne
      have hpos : 0 < |A' - circleArea r| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hdiff0 : Tendsto
          (fun n ↦ circumscribedArea k r n - inscribedArea k r n) atTop (𝓝 0) := by
        simpa using hAU.sub hAL
      obtain ⟨j, hj⟩ := ((tendsto_order.1 hdiff0).2 |A' - circleArea r| hpos).exists
      obtain ⟨hjL, hjU⟩ := hA' j
      obtain ⟨hALc, hAUc, _, _⟩ := area_sandwich_bounds hk hr j
      have habs : |A' - circleArea r| ≤ circumscribedArea k r j - inscribedArea k r j := by
        rw [abs_le]; constructor <;> linarith
      linarith
    · rintro rfl n
      obtain ⟨hALc, hAUc, _, _⟩ := area_sandwich_bounds hk hr n
      exact ⟨hALc.le, hAUc.le⟩
  exact ⟨hAL, hAU, hinter⟩

/-- Theorem 1: For any $k \ge 3$ and $r > 0$,
$\mathcal{A}/r^2 = \mathrm{LUB}(\{P_n^L / (2r)\}) = \mathrm{GLB}(\{P_n^U / (2r)\}) = \pi$,
a constant independent of $r$. -/
theorem circleArea_div_radius_sq_eq {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 0 < r) :
    circleArea r / r ^ 2 = sSup (Set.range fun n ↦ inscribedPerimeter k r n / (2 * r)) ∧
      circleArea r / r ^ 2 = sInf (Set.range fun n ↦ circumscribedPerimeter k r n / (2 * r)) ∧
      circleArea r / r ^ 2 = Real.pi := by
  obtain ⟨hAL, hAU, _⟩ := tendsto_areas_and_nested_unique hk hr
  have hantiU := (circumscribedPerimeter_and_area_strictAnti hk hr).2.antitone
  have hInfA : sInf (Set.range (circumscribedArea k r)) = circleArea r :=
    tendsto_nhds_unique (tendsto_atTop_ciInf hantiU ⟨circleArea r, by
      rintro _ ⟨n, rfl⟩; exact (area_sandwich_bounds hk hr n).2.1.le⟩) hAU
  have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
  have hrelU : (Set.range fun n ↦ circumscribedPerimeter k r n / (2 * r)) =
      (fun x ↦ x / r ^ 2) '' Set.range (circumscribedArea k r) := by
    ext x
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    refine exists_congr fun n ↦ ?_
    rw [circumscribedArea_def]; field_simp [hr.ne']
  have hSupP :
      sSup (Set.range fun n ↦ inscribedPerimeter k r n / (2 * r)) = circleArea r / r ^ 2 := by
    have hmonoP : Monotone (fun n ↦ inscribedPerimeter k r n / (2 * r)) := fun m n hmn ↦
      div_le_div_of_nonneg_right ((inscribedPerimeter_and_area_strictMono hk hr).1.monotone hmn)
        (by positivity)
    have hshift : (fun n ↦ inscribedPerimeter k r n / (2 * r)) =
        fun n ↦ inscribedArea k r (n + 1) / r ^ 2 := by
      ext n; rw [inscribedArea_succ_eq]; field_simp [hr.ne']
    have hbddP : BddAbove (Set.range fun n ↦ inscribedPerimeter k r n / (2 * r)) := by
      refine ⟨circleArea r / r ^ 2, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [hshift]
      exact div_le_div_of_nonneg_right (area_sandwich_bounds hk hr (n + 1)).1.le (sq_nonneg r)
    have hlimP : Tendsto (fun n ↦ inscribedPerimeter k r n / (2 * r)) atTop
        (𝓝 (circleArea r / r ^ 2)) := by
      rw [hshift]
      exact (hAL.comp (tendsto_add_atTop_nat 1)).div_const (r ^ 2)
    exact tendsto_nhds_unique (tendsto_atTop_ciSup hmonoP hbddP) hlimP
  have hInfP :
      sInf (Set.range fun n ↦ circumscribedPerimeter k r n / (2 * r)) = circleArea r / r ^ 2 := by
    have hbdd : BddBelow (Set.range (circumscribedArea k r)) :=
      ⟨circleArea r, by rintro _ ⟨n, rfl⟩; exact (area_sandwich_bounds hk hr n).2.1.le⟩
    have hne : (Set.range (circumscribedArea k r)).Nonempty := ⟨_, ⟨0, rfl⟩⟩
    have hmonoDiv : Monotone (fun x : ℝ ↦ x / r ^ 2) :=
      fun a b hab ↦ div_le_div_of_nonneg_right hab (sq_nonneg r)
    rw [hrelU, ← hInfA]
    exact (Monotone.map_csInf_of_continuousAt (f := fun x : ℝ ↦ x / r ^ 2)
      (continuous_id.div_const (r ^ 2)).continuousAt hmonoDiv hne hbdd).symm
  have hpi : circleArea r / r ^ 2 = Real.pi := by
    rw [circleArea_eq_pi_mul_sq hr.le]; field_simp [hr2]
  exact ⟨hSupP.symm, hInfP.symm, hpi⟩

/-- Corollary 1: The area of the circle with radius $r > 0$ is $\pi r^2$. -/
theorem circle_area_formula {r : ℝ} (hr : 0 < r) : circleArea r = Real.pi * r ^ 2 := by
  have h := (circleArea_div_radius_sq_eq (le_refl 3) hr).2.2
  have hr2 : r ^ 2 ≠ 0 := (sq_pos_of_pos hr).ne'
  field_simp [hr2] at h ⊢
  linarith

end Papers.arxiv_2104_09788
