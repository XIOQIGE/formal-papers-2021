module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjeeva Balasuriya, Erik Bollt, "Globally
   optimal stretching foliations of dynamical systems reveal the organizing skeleton of
   intensive instabilities", arXiv:2101.10387 (v1), https://arxiv.org/abs/2101.10387. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_10387.LocalStretching

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Four-Quadrant Principal Angle Fields, Removable Singularities, and Smooth Slope Charts

Four-quadrant inverse tangent `atan2HalfOpen` on $[-\pi, \pi)$, undirected tangent line angle
`lineAngle` on $[-\pi/2, \pi/2)$, principal stretching angle fields $\theta^\pm$ on $\Omega_0$,
quadrant formulas, removable-singularity limits along $\psi = 0$, rationalized slope fields
$h^\pm, \hdown^\pm$, and $C^1$-smoothness of $\theta^\pm$ modulo $\pi$ on $\Omega_0$.

## Main declarations

* `Papers.arxiv_2101_10387.atan2HalfOpen`, `Papers.arxiv_2101_10387.atan2HalfOpen_mem_Ico`,
  `Papers.arxiv_2101_10387.cos_atan2HalfOpen`, `Papers.arxiv_2101_10387.sin_atan2HalfOpen`,
  `Papers.arxiv_2101_10387.lineAngle`, `Papers.arxiv_2101_10387.lineAngle_smul`,
  `Papers.arxiv_2101_10387.lineAngle_unitDir`,
  `Papers.arxiv_2101_10387.unitDir_two_mul_lineAngle`.
* `Papers.arxiv_2101_10387.thetaPlus`, `Papers.arxiv_2101_10387.thetaMinus`,
  `Papers.arxiv_2101_10387.thetaMinusUnreduced`,
  `Papers.arxiv_2101_10387.inner_unitDir_thetaPlus_thetaMinus`,
  `Papers.arxiv_2101_10387.cos_two_mul_thetaPlus`,
  `Papers.arxiv_2101_10387.sin_two_mul_thetaPlus`,
  `Papers.arxiv_2101_10387.tan_thetaPlus_eq`, `Papers.arxiv_2101_10387.tan_thetaMinus_eq`,
  `Papers.arxiv_2101_10387.thetaPlus_eq_arctan`,
  `Papers.arxiv_2101_10387.thetaMinus_eq_arctan`.
* `Papers.arxiv_2101_10387.tendsto_arctan_thetaPlus_of_pos`,
  `Papers.arxiv_2101_10387.tendsto_unitDir_two_mul_arctan_thetaPlus_of_neg`,
  `Papers.arxiv_2101_10387.tendsto_arctan_thetaMinus_of_neg`,
  `Papers.arxiv_2101_10387.tendsto_unitDir_two_mul_arctan_thetaMinus_of_pos`.
* `Papers.arxiv_2101_10387.phiNegAxis`, `Papers.arxiv_2101_10387.phiPosAxis`,
  `Papers.arxiv_2101_10387.slopeHPlus`, `Papers.arxiv_2101_10387.slopeHDownPlus`,
  `Papers.arxiv_2101_10387.slopeHMinus`, `Papers.arxiv_2101_10387.slopeHDownMinus`,
  `Papers.arxiv_2101_10387.thetaPlusAlt`, `Papers.arxiv_2101_10387.thetaMinusAlt`,
  `Papers.arxiv_2101_10387.contDiffOn_slopeHPlus`,
  `Papers.arxiv_2101_10387.contDiffOn_slopeHDownPlus`,
  `Papers.arxiv_2101_10387.contDiffOn_slopeHMinus`,
  `Papers.arxiv_2101_10387.contDiffOn_slopeHDownMinus`,
  `Papers.arxiv_2101_10387.contDiffOn_thetaPlus`,
  `Papers.arxiv_2101_10387.contDiffOn_thetaMinus`,
  `Papers.arxiv_2101_10387.contDiffOn_unitDir_two_mul_thetaPlus`,
  `Papers.arxiv_2101_10387.contDiffOn_unitDir_two_mul_thetaMinus`.

## Source correspondence

Corresponds to `optimize_stretching_012531.tex`
(`arXiv:2101.10387v1`): Section 3 (lines 357--434), Section 6 (lines 841--890), and Appendix B
(``, lines 1282--1355).
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2101_10387

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma planarPoint_eq_smul_add_smul (x y : ℝ) :
    EuclideanGeometry.planarPoint x y =
      x • EuclideanGeometry.planarPoint 1 0 + y • EuclideanGeometry.planarPoint 0 1 := by
  apply planar_ext <;> simp

private lemma abs_lt_sqrt_sq_add_sq {a b : ℝ} (hb : b ≠ 0) :
    |a| < Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_ne_zero hb))

/-! ### Section 1: Four-Quadrant Angle `atan2HalfOpen` and Undirected Line Angle -/

section Atan2AndLineAngle

/-- Four-quadrant arctangent taking values in $[-\pi, \pi)$, defined by
`-Complex.arg ((x : ℂ) - (y : ℂ) * Complex.I)` so that the negative $x$-axis evaluates to
$-\pi$. -/
noncomputable def atan2HalfOpen (y x : ℝ) : ℝ := -Complex.arg ((x : ℂ) - (y : ℂ) * Complex.I)

/-- Definitional unfolding of `atan2HalfOpen`. -/
theorem atan2HalfOpen_def (y x : ℝ) :
    atan2HalfOpen y x = -Complex.arg ((x : ℂ) - (y : ℂ) * Complex.I) := by rfl

/-- At `(0, 0)`, `atan2HalfOpen 0 0 = 0`. -/
@[simp, grind =]
theorem atan2HalfOpen_zero_zero : atan2HalfOpen 0 0 = 0 := by simp [atan2HalfOpen_def]

/-- Values of `atan2HalfOpen` lie in `Set.Ico (-Real.pi) Real.pi`. -/
theorem atan2HalfOpen_mem_Ico (y x : ℝ) : atan2HalfOpen y x ∈ Set.Ico (-Real.pi) Real.pi := by
  have h := Complex.arg_mem_Ioc ((x : ℂ) - (y : ℂ) * Complex.I)
  exact ⟨neg_le_neg h.2, neg_lt.mp h.1⟩

private lemma complex_sub_mul_I_ne_zero {y x : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    (x : ℂ) - (y : ℂ) * Complex.I ≠ 0 := by
  intro hz
  have hre : ((x : ℂ) - (y : ℂ) * Complex.I).re = 0 := by rw [hz]; simp
  have him : ((x : ℂ) - (y : ℂ) * Complex.I).im = 0 := by rw [hz]; simp
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im, Complex.mul_im,
    add_zero, zero_sub, neg_eq_zero] at hre him
  rcases h with hx | hy <;> [exact hx hre; exact hy him]

private lemma norm_complex_sub_mul_I (x y : ℝ) :
    ‖(x : ℂ) - (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [show (x : ℂ) - (y : ℂ) * Complex.I = (x : ℂ) + ((-y : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_def, Complex.normSq_add_mul_I]
  ring_nf

/-- Cosine of `atan2HalfOpen y x` for `(x, y) ≠ (0, 0)`. -/
theorem cos_atan2HalfOpen {y x : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    Real.cos (atan2HalfOpen y x) = x / Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [atan2HalfOpen_def, Real.cos_neg, Complex.cos_arg (complex_sub_mul_I_ne_zero h),
    norm_complex_sub_mul_I]; simp

/-- Sine of `atan2HalfOpen y x`. -/
theorem sin_atan2HalfOpen (y x : ℝ) :
    Real.sin (atan2HalfOpen y x) = y / Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [atan2HalfOpen_def, Real.sin_neg, Complex.sin_arg, norm_complex_sub_mul_I]; simp [neg_div]

/-- `unitDir (atan2HalfOpen y x)` equals `(x, y) / √(x² + y²)` for `(x, y) ≠ (0, 0)`. -/
theorem unitDir_atan2HalfOpen {y x : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    EuclideanGeometry.unitDir (atan2HalfOpen y x) =
      (Real.sqrt (x ^ 2 + y ^ 2))⁻¹ • EuclideanGeometry.planarPoint x y := by
  apply planar_ext <;> simp [cos_atan2HalfOpen h, sin_atan2HalfOpen, inv_mul_eq_div]

/-- On the open right half-plane `0 < x`, `atan2HalfOpen y x` equals `Real.arctan (y / x)`. -/
theorem atan2HalfOpen_of_pos {y x : ℝ} (hx : 0 < x) :
    atan2HalfOpen y x = Real.arctan (y / x) := by
  have hre : 0 < ((x : ℂ) - (y : ℂ) * Complex.I).re := by simpa using hx
  have hbounds := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  have htan : Real.tan (Complex.arg ((x : ℂ) - (y : ℂ) * Complex.I)) = -(y / x) := by
    rw [Complex.tan_arg]; simp [neg_div]
  rw [atan2HalfOpen_def, ← Real.arctan_tan hbounds.1 hbounds.2, htan, Real.arctan_neg, neg_neg]

/-- Along the negative $x$-axis `x < 0`, `atan2HalfOpen 0 x = -Real.pi`. -/
theorem atan2HalfOpen_zero_of_neg {x : ℝ} (hx : x < 0) : atan2HalfOpen 0 x = -Real.pi := by
  simp [atan2HalfOpen_def, Complex.arg_ofReal_of_neg hx]

/-- Along the nonnegative $x$-axis `0 ≤ x`, `atan2HalfOpen 0 x = 0`. -/
theorem atan2HalfOpen_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) : atan2HalfOpen 0 x = 0 := by
  simp [atan2HalfOpen_def, Complex.arg_ofReal_of_nonneg hx]

/-- Along the positive $y$-axis `0 < y`, `atan2HalfOpen y 0 = Real.pi / 2`. -/
theorem atan2HalfOpen_of_zero_of_pos {y : ℝ} (hy : 0 < y) :
    atan2HalfOpen y 0 = Real.pi / 2 := by
  have harg : Complex.arg (((0 : ℝ) : ℂ) - (y : ℂ) * Complex.I) = -(Real.pi / 2) :=
    Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨by simp, by simp [hy]⟩
  rw [atan2HalfOpen_def, harg, neg_neg]

/-- Along the negative $y$-axis `y < 0`, `atan2HalfOpen y 0 = -(Real.pi / 2)`. -/
theorem atan2HalfOpen_of_zero_of_neg {y : ℝ} (hy : y < 0) :
    atan2HalfOpen y 0 = -(Real.pi / 2) := by
  have harg : Complex.arg (((0 : ℝ) : ℂ) - (y : ℂ) * Complex.I) = Real.pi / 2 :=
    Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp, by simp [hy]⟩
  rw [atan2HalfOpen_def, harg]

/-- In the second quadrant (`x < 0` and `0 < y`), `atan2HalfOpen y x = arctan (y / x) + π`. -/
theorem atan2HalfOpen_of_neg_of_pos {y x : ℝ} (hx : x < 0) (hy : 0 < y) :
    atan2HalfOpen y x = Real.arctan (y / x) + Real.pi := by
  have h1 : (x : ℂ) - (y : ℂ) * Complex.I = -((-x : ℝ) + (y : ℂ) * Complex.I) := by
    push_cast; ring
  have him : 0 < ((-x : ℝ) + (y : ℂ) * Complex.I).im := by simp [hy]
  rw [atan2HalfOpen_def, h1, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
  have hneg : ((-x : ℝ) + (y : ℂ) * Complex.I) =
      ((-x : ℝ) : ℂ) - ((-y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hr : -Complex.arg (((-x : ℝ) : ℂ) - ((-y : ℝ) : ℂ) * Complex.I) =
      Real.arctan ((-y) / (-x)) := atan2HalfOpen_of_pos (neg_pos.mpr hx)
  rw [hneg]
  have hdiv : (-y) / (-x) = y / x := neg_div_neg_eq y x
  rw [hdiv] at hr
  linarith

/-- In the third quadrant (`x < 0` and `y < 0`), `atan2HalfOpen y x = arctan (y / x) - π`. -/
theorem atan2HalfOpen_of_neg_of_neg {y x : ℝ} (hx : x < 0) (hy : y < 0) :
    atan2HalfOpen y x = Real.arctan (y / x) - Real.pi := by
  have h1 : (x : ℂ) - (y : ℂ) * Complex.I = -((-x : ℝ) + (y : ℂ) * Complex.I) := by
    push_cast; ring
  have him : ((-x : ℝ) + (y : ℂ) * Complex.I).im < 0 := by simp [hy]
  rw [atan2HalfOpen_def, h1, Complex.arg_neg_eq_arg_add_pi_of_im_neg him]
  have hneg : ((-x : ℝ) + (y : ℂ) * Complex.I) =
      ((-x : ℝ) : ℂ) - ((-y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hr : -Complex.arg (((-x : ℝ) : ℂ) - ((-y : ℝ) : ℂ) * Complex.I) =
      Real.arctan ((-y) / (-x)) := atan2HalfOpen_of_pos (neg_pos.mpr hx)
  rw [hneg]
  have hdiv : (-y) / (-x) = y / x := neg_div_neg_eq y x
  rw [hdiv] at hr
  linarith

/-- Positive homogeneity of `atan2HalfOpen`. -/
theorem atan2HalfOpen_smul_of_pos {c : ℝ} (hc : 0 < c) (y x : ℝ) :
    atan2HalfOpen (c * y) (c * x) = atan2HalfOpen y x := by
  rw [atan2HalfOpen_def, atan2HalfOpen_def, show ((c * x : ℝ) : ℂ) - ((c * y : ℝ) : ℂ) * Complex.I =
    (c : ℂ) * ((x : ℂ) - (y : ℂ) * Complex.I) by push_cast; ring, Complex.arg_real_mul _ hc]

/-- Undirected tangent-line angle $\theta(v) \in [-\pi/2, \pi/2)$ of a planar vector $v$, defined
by $\frac{1}{2}\tilde{\tan}^{-1}(2 v_0 v_1, v_0^2 - v_1^2)$ so that opposite vectors $v$ and $-v$
receive the same angle (with vertical lines taking $-\pi/2$ and horizontal lines taking $0$). -/
noncomputable def lineAngle (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  atan2HalfOpen (2 * v 0 * v 1) (v 0 ^ 2 - v 1 ^ 2) / 2

/-- Definitional unfolding of `lineAngle`. -/
theorem lineAngle_def (v : EuclideanSpace ℝ (Fin 2)) :
    lineAngle v = atan2HalfOpen (2 * v 0 * v 1) (v 0 ^ 2 - v 1 ^ 2) / 2 := by rfl

/-- Values of `lineAngle` lie in `Set.Ico (-Real.pi / 2) (Real.pi / 2)`. -/
theorem lineAngle_mem_Ico (v : EuclideanSpace ℝ (Fin 2)) :
    lineAngle v ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2) := by
  rcases atan2HalfOpen_mem_Ico (2 * v 0 * v 1) (v 0 ^ 2 - v 1 ^ 2) with ⟨h1, h2⟩
  rw [lineAngle_def]; exact ⟨by linarith, by linarith⟩

/-- `lineAngle` is invariant under nonzero scalar multiplication (`c ≠ 0`). -/
theorem lineAngle_smul {c : ℝ} (hc : c ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    lineAngle (c • v) = lineAngle v := by
  rw [lineAngle_def, lineAngle_def, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [show 2 * (c * v 0) * (c * v 1) = c ^ 2 * (2 * v 0 * v 1) by ring,
    show (c * v 0) ^ 2 - (c * v 1) ^ 2 = c ^ 2 * (v 0 ^ 2 - v 1 ^ 2) by ring,
    atan2HalfOpen_smul_of_pos (sq_pos_of_ne_zero hc)]

/-- `lineAngle` recovers `θ` for any `θ ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)`. -/
theorem lineAngle_unitDir {θ : ℝ} (hθ : θ ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)) :
    lineAngle (EuclideanGeometry.unitDir θ) = θ := by
  rw [lineAngle_def, EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one,
    show 2 * Real.cos θ * Real.sin θ = Real.sin (2 * θ) by rw [Real.sin_two_mul]; ring,
    show Real.cos θ ^ 2 - Real.sin θ ^ 2 = Real.cos (2 * θ) by rw [Real.cos_two_mul'],
    atan2HalfOpen_def]
  have h2θ : 2 * θ ∈ Set.Ico (-Real.pi) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hneg : -(2 * θ) ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith [h2θ.2], by linarith [h2θ.1]⟩
  have hcs : ((Real.cos (2 * θ) : ℝ) : ℂ) - ((Real.sin (2 * θ) : ℝ) : ℂ) * Complex.I =
      Complex.cos ((-(2 * θ) : ℝ) : ℂ) + Complex.sin ((-(2 * θ) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hcs, Complex.arg_cos_add_sin_mul_I hneg]; ring

/-- Doubled-angle unit vector of `lineAngle v` for any nonzero `v : EuclideanSpace ℝ (Fin 2)`. -/
theorem unitDir_two_mul_lineAngle {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    EuclideanGeometry.unitDir (2 * lineAngle v) =
      (v 0 ^ 2 + v 1 ^ 2)⁻¹ •
        EuclideanGeometry.planarPoint (v 0 ^ 2 - v 1 ^ 2) (2 * v 0 * v 1) := by
  have hv01 : v 0 ^ 2 - v 1 ^ 2 ≠ 0 ∨ 2 * v 0 * v 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hsq : (v 0 ^ 2 + v 1 ^ 2) ^ 2 = 0 := by
      calc (v 0 ^ 2 + v 1 ^ 2) ^ 2 = (v 0 ^ 2 - v 1 ^ 2) ^ 2 + (2 * v 0 * v 1) ^ 2 := by ring
        _ = 0 := by rw [h.1, h.2]; ring
    have hsum : v 0 ^ 2 + v 1 ^ 2 = 0 := sq_eq_zero_iff.mp hsq
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    exact hv (planar_ext hv0 hv1)
  have hsqrt : Real.sqrt ((v 0 ^ 2 - v 1 ^ 2) ^ 2 + (2 * v 0 * v 1) ^ 2) = v 0 ^ 2 + v 1 ^ 2 := by
    rw [show (v 0 ^ 2 - v 1 ^ 2) ^ 2 + (2 * v 0 * v 1) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [lineAngle_def, mul_div_cancel₀ _ two_ne_zero, unitDir_atan2HalfOpen hv01, hsqrt]

end Atan2AndLineAngle

/-! ### Section 2: Principal Angle Fields $\theta^\pm$ (Lemma 2) -/

section PrincipalAngles

section
variable (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))

/-- The maximizing principal stretching angle field
$\theta^+(p) = \frac{1}{2} \tilde{\tan}^{-1}(\psi(p), \phi(p)) \in [-\pi/2, \pi/2)$. -/
noncomputable def thetaPlus : ℝ := atan2HalfOpen (stretchingPsi F p) (stretchingPhi F p) / 2

/-- Definitional unfolding of `thetaPlus`. -/
theorem thetaPlus_def :
    thetaPlus F p = atan2HalfOpen (stretchingPsi F p) (stretchingPhi F p) / 2 := by rfl

/-- Values of `thetaPlus` lie in `Set.Ico (-Real.pi / 2) (Real.pi / 2)`. -/
theorem thetaPlus_mem_Ico : thetaPlus F p ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2) := by
  rcases atan2HalfOpen_mem_Ico (stretchingPsi F p) (stretchingPhi F p) with ⟨h1, h2⟩
  rw [thetaPlus_def]; exact ⟨by linarith, by linarith⟩

/-- The minimizing principal stretching angle field
$\theta^-(p) \in [-\pi/2, \pi/2)$, chosen orthogonal to $\theta^+(p)$ modulo $\pi$. -/
noncomputable def thetaMinus : ℝ :=
  if thetaPlus F p < 0 then thetaPlus F p + Real.pi / 2 else thetaPlus F p - Real.pi / 2

/-- Definitional unfolding of `thetaMinus`. -/
theorem thetaMinus_def : thetaMinus F p =
    if thetaPlus F p < 0 then thetaPlus F p + Real.pi / 2 else thetaPlus F p - Real.pi / 2 := by
  rfl

/-- Values of `thetaMinus` lie in `Set.Ico (-Real.pi / 2) (Real.pi / 2)`. -/
theorem thetaMinus_mem_Ico : thetaMinus F p ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2) := by
  rcases thetaPlus_mem_Ico F p with ⟨h1, h2⟩
  rw [thetaMinus_def]
  split_ifs with hlt
  · exact ⟨by linarith, by linarith⟩
  · have hge : 0 ≤ thetaPlus F p := not_lt.mp hlt
    exact ⟨by linarith, by linarith⟩

/-- Unreduced minimizing angle $\tilde{\theta}^-(p) = \frac{\pi}{2} +
\frac{1}{2}\tilde{\tan}^{-1}(\psi(p), \phi(p)) \in [0, \pi)$ without $\bmod\,\pi$ reduction into
$[-\pi/2, \pi/2)$. -/
noncomputable def thetaMinusUnreduced : ℝ :=
  Real.pi / 2 + atan2HalfOpen (stretchingPsi F p) (stretchingPhi F p) / 2

/-- Definitional unfolding of `thetaMinusUnreduced`. -/
theorem thetaMinusUnreduced_def : thetaMinusUnreduced F p =
    Real.pi / 2 + atan2HalfOpen (stretchingPsi F p) (stretchingPhi F p) / 2 := by rfl

/-- Values of `thetaMinusUnreduced` lie in `Set.Ico 0 Real.pi`. -/
theorem thetaMinusUnreduced_mem_Ico : thetaMinusUnreduced F p ∈ Set.Ico 0 Real.pi := by
  rcases atan2HalfOpen_mem_Ico (stretchingPsi F p) (stretchingPhi F p) with ⟨h1, h2⟩
  rw [thetaMinusUnreduced_def]; exact ⟨by linarith, by linarith⟩

/-- Doubling the angle reverses the unit direction vector between $\theta^-$ and $\theta^+$. -/
theorem unitDir_two_mul_thetaMinus :
    EuclideanGeometry.unitDir (2 * thetaMinus F p) =
      -EuclideanGeometry.unitDir (2 * thetaPlus F p) := by
  rw [thetaMinus_def]
  split_ifs
  · rw [show 2 * (thetaPlus F p + Real.pi / 2) = 2 * thetaPlus F p + Real.pi by ring]
    apply planar_ext <;> simp
  · rw [show 2 * (thetaPlus F p - Real.pi / 2) = 2 * thetaPlus F p - Real.pi by ring]
    apply planar_ext <;> simp

/-- `unitDir (thetaMinusUnreduced F p)` is orthogonal to `unitDir (thetaPlus F p)` everywhere. -/
theorem inner_unitDir_thetaPlus_thetaMinusUnreduced :
    ⟪EuclideanGeometry.unitDir (thetaPlus F p),
      EuclideanGeometry.unitDir (thetaMinusUnreduced F p)⟫_ℝ = 0 := by
  rw [EuclideanGeometry.inner_unitDir_unitDir, thetaPlus_def, thetaMinusUnreduced_def,
    show atan2HalfOpen (stretchingPsi F p) (stretchingPhi F p) / 2 -
      (Real.pi / 2 + atan2HalfOpen (stretchingPsi F p) (stretchingPhi F p) / 2) =
      -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]

end

section
variable {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}

/-- When `0 ≤ thetaPlus F p`, `thetaPlus F p - thetaMinus F p = Real.pi / 2`. -/
theorem thetaPlus_sub_thetaMinus_of_nonneg (h : 0 ≤ thetaPlus F p) :
    thetaPlus F p - thetaMinus F p = Real.pi / 2 := by
  rw [thetaMinus_def, ite_eq_right (not_lt.mpr h)]; ring

/-- When `thetaPlus F p < 0`, `thetaPlus F p - thetaMinus F p = -(Real.pi / 2)`. -/
theorem thetaPlus_sub_thetaMinus_of_neg (h : thetaPlus F p < 0) :
    thetaPlus F p - thetaMinus F p = -(Real.pi / 2) := by
  rw [thetaMinus_def, ite_eq_left h]; ring

end

/-- The principal direction vectors `unitDir (thetaPlus F p)` and `unitDir (thetaMinus F p)` are
orthogonal everywhere. -/
theorem inner_unitDir_thetaPlus_thetaMinus
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanGeometry.unitDir (thetaPlus F p),
      EuclideanGeometry.unitDir (thetaMinus F p)⟫_ℝ = 0 := by
  rw [EuclideanGeometry.inner_unitDir_unitDir]
  rcases lt_or_ge (thetaPlus F p) 0 with hneg | hnonneg
  · rw [thetaPlus_sub_thetaMinus_of_neg hneg, Real.cos_neg, Real.cos_pi_div_two]
  · rw [thetaPlus_sub_thetaMinus_of_nonneg hnonneg, Real.cos_pi_div_two]

private lemma two_mul_thetaPlus
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    2 * thetaPlus F p = atan2HalfOpen (stretchingPsi F p) (stretchingPhi F p) := by
  rw [thetaPlus_def, mul_div_cancel₀ _ two_ne_zero]

/-- Double-angle sine formula for $\theta^+$:
$\sin(2\theta^+) = \frac{\psi}{\sqrt{\phi^2 + \psi^2}}$. -/
theorem sin_two_mul_thetaPlus
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (2 * thetaPlus F p) =
      stretchingPsi F p / Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
  rw [two_mul_thetaPlus]; exact sin_atan2HalfOpen (stretchingPsi F p) (stretchingPhi F p)

/-- Double-angle sine formula for $\theta^-$:
$\sin(2\theta^-) = \frac{-\psi}{\sqrt{\phi^2 + \psi^2}}$. -/
theorem sin_two_mul_thetaMinus
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (2 * thetaMinus F p) =
      -stretchingPsi F p / Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
  rw [show Real.sin (2 * thetaMinus F p) = -Real.sin (2 * thetaPlus F p) by
      simpa using congrArg (· 1) (unitDir_two_mul_thetaMinus F p),
    sin_two_mul_thetaPlus F p, neg_div]

section
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
  {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}

/-- Double-angle cosine formula for $\theta^+$ on $\Omega_0$:
$\cos(2\theta^+) = \frac{\phi}{\sqrt{\phi^2 + \psi^2}}$. -/
theorem cos_two_mul_thetaPlus (hp : p ∈ remainingSet Ω F) :
    Real.cos (2 * thetaPlus F p) =
      stretchingPhi F p / Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
  rw [two_mul_thetaPlus]; exact cos_atan2HalfOpen ((mem_remainingSet_iff Ω F p).mp hp).2

/-- Double-angle cosine formula for $\theta^-$ on $\Omega_0$:
$\cos(2\theta^-) = \frac{-\phi}{\sqrt{\phi^2 + \psi^2}}$. -/
theorem cos_two_mul_thetaMinus (hp : p ∈ remainingSet Ω F) :
    Real.cos (2 * thetaMinus F p) =
      -stretchingPhi F p / Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
  rw [show Real.cos (2 * thetaMinus F p) = -Real.cos (2 * thetaPlus F p) by
      simpa using congrArg (· 0) (unitDir_two_mul_thetaMinus F p),
    cos_two_mul_thetaPlus hp, neg_div]

end

private lemma thetaPlus_mem_Ioo_of_psi_ne_zero
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hψ : stretchingPsi F p ≠ 0) :
    thetaPlus F p ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rcases thetaPlus_mem_Ico F p with ⟨_, h2⟩
  refine ⟨lt_of_le_of_ne (by linarith) fun hlt ↦ ?_, h2⟩
  have him := (Complex.arg_eq_pi_iff.mp (show Complex.arg ((stretchingPhi F p : ℂ) -
    (stretchingPsi F p : ℂ) * Complex.I) = Real.pi by
    rw [thetaPlus_def, atan2HalfOpen_def] at hlt; linarith)).2
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, neg_eq_zero] at him
  exact hψ him

private lemma thetaMinus_mem_Ioo_of_psi_ne_zero
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hψ : stretchingPsi F p ≠ 0) :
    thetaMinus F p ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rcases thetaMinus_mem_Ico F p with ⟨_, h2⟩
  refine ⟨lt_of_le_of_ne (by linarith) fun hlt ↦ ?_, h2⟩
  have hplus := thetaPlus_mem_Ioo_of_psi_ne_zero hψ
  rw [thetaMinus_def] at hlt
  split_ifs at hlt with hp_neg
  · linarith [hplus.1]
  · have hp_zero : thetaPlus F p = 0 := by linarith [not_lt.mp hp_neg]
    have him := (Complex.arg_eq_zero_iff.mp (show Complex.arg ((stretchingPhi F p : ℂ) -
      (stretchingPsi F p : ℂ) * Complex.I) = 0 by
      rw [thetaPlus_def, atan2HalfOpen_def] at hp_zero; linarith)).2
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, neg_eq_zero] at him
    exact hψ him

private lemma tan_eq_of_cos_sin_two_mul {θ a b r : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hr : 0 < r) (hb : b ≠ 0)
    (hcos : Real.cos (2 * θ) = a / r) (hsin : Real.sin (2 * θ) = b / r) :
    Real.tan θ = (-a + r) / b := by
  have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ).ne'
  have h1 : 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul']; linarith [Real.cos_sq_add_sin_sq θ]
  have htan : Real.tan θ = (1 - Real.cos (2 * θ)) / Real.sin (2 * θ) := by
    rw [Real.tan_eq_sin_div_cos, h1, Real.sin_two_mul]; field_simp [hcos_ne]
  rw [htan, hcos, hsin]; field_simp [hr.ne', hb]; ring

section
variable {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}

/-- **Tangent formula for $\theta^+$**: whenever $\psi(p) \ne 0$,
$\tan \theta^+(p) = \frac{-\phi(p) + \sqrt{\phi(p)^2 + \psi(p)^2}}{\psi(p)}$. -/
theorem tan_thetaPlus_eq (hψ : stretchingPsi F p ≠ 0) :
    Real.tan (thetaPlus F p) =
      (-stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) /
        stretchingPsi F p := by
  set r : ℝ := Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)
  have hcos : Real.cos (2 * thetaPlus F p) = stretchingPhi F p / r := by
    rw [two_mul_thetaPlus]; exact cos_atan2HalfOpen (Or.inr hψ)
  have hsin : Real.sin (2 * thetaPlus F p) = stretchingPsi F p / r := by
    rw [two_mul_thetaPlus]; exact sin_atan2HalfOpen (stretchingPsi F p) (stretchingPhi F p)
  exact tan_eq_of_cos_sin_two_mul (thetaPlus_mem_Ioo_of_psi_ne_zero hψ)
    (Real.sqrt_pos.mpr (by positivity)) hψ hcos hsin

/-- **Tangent formula for $\theta^-$**: whenever $\psi(p) \ne 0$,
$\tan \theta^-(p) = \frac{-\phi(p) - \sqrt{\phi(p)^2 + \psi(p)^2}}{\psi(p)}$. -/
theorem tan_thetaMinus_eq (hψ : stretchingPsi F p ≠ 0) :
    Real.tan (thetaMinus F p) =
      (-stretchingPhi F p - Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) /
        stretchingPsi F p := by
  set r : ℝ := Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)
  have hcos : Real.cos (2 * thetaMinus F p) = -stretchingPhi F p / r := by
    rw [show Real.cos (2 * thetaMinus F p) = -Real.cos (2 * thetaPlus F p) by
        simpa using congrArg (· 0) (unitDir_two_mul_thetaMinus F p),
      two_mul_thetaPlus, cos_atan2HalfOpen (Or.inr hψ), neg_div]
  have hsin : Real.sin (2 * thetaMinus F p) = -stretchingPsi F p / r := by
    rw [show Real.sin (2 * thetaMinus F p) = -Real.sin (2 * thetaPlus F p) by
        simpa using congrArg (· 1) (unitDir_two_mul_thetaMinus F p),
      two_mul_thetaPlus, sin_atan2HalfOpen (stretchingPsi F p) (stretchingPhi F p), neg_div]
  have hres := tan_eq_of_cos_sin_two_mul (thetaMinus_mem_Ioo_of_psi_ne_zero hψ)
    (Real.sqrt_pos.mpr (by positivity)) (neg_ne_zero.mpr hψ) hcos hsin
  rw [hres, neg_neg, div_neg]; ring

/-- Product identity $\tan \theta^+(p) \tan \theta^-(p) = -1$ whenever $\psi(p) \ne 0$. -/
theorem tan_thetaPlus_mul_tan_thetaMinus (hψ : stretchingPsi F p ≠ 0) :
    Real.tan (thetaPlus F p) * Real.tan (thetaMinus F p) = -1 := by
  rw [tan_thetaPlus_eq hψ, tan_thetaMinus_eq hψ, div_mul_div_comm]
  have hsq : Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) ^ 2 =
      stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2 := Real.sq_sqrt (by positivity)
  rw [div_eq_iff (mul_ne_zero hψ hψ)]
  linear_combination -hsq

/-- **Arctangent representation of $\theta^+$**: whenever $\psi(p) \ne 0$,
$\theta^+(p) = \arctan \frac{-\phi(p) + \sqrt{\phi(p)^2 + \psi(p)^2}}{\psi(p)}$. -/
theorem thetaPlus_eq_arctan (hψ : stretchingPsi F p ≠ 0) :
    thetaPlus F p = Real.arctan
      ((-stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) /
        stretchingPsi F p) := by
  have hmem := thetaPlus_mem_Ioo_of_psi_ne_zero hψ
  rw [← tan_thetaPlus_eq hψ, Real.arctan_tan hmem.1 hmem.2]

/-- **Arctangent representation of $\theta^-$**: whenever $\psi(p) \ne 0$,
$\theta^-(p) = \arctan \frac{-\phi(p) - \sqrt{\phi(p)^2 + \psi(p)^2}}{\psi(p)}$. -/
theorem thetaMinus_eq_arctan (hψ : stretchingPsi F p ≠ 0) :
    thetaMinus F p = Real.arctan
      ((-stretchingPhi F p - Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) /
        stretchingPsi F p) := by
  have hmem := thetaMinus_mem_Ioo_of_psi_ne_zero hψ
  rw [← tan_thetaMinus_eq hψ, Real.arctan_tan hmem.1 hmem.2]

/-- In the right $(\phi, \psi)$-half-plane ($\phi > 0$),
$\theta^+ = \frac{1}{2}\arctan(\psi / \phi)$. -/
theorem thetaPlus_eq_of_pos_phi (hφ : 0 < stretchingPhi F p) :
    thetaPlus F p = Real.arctan (stretchingPsi F p / stretchingPhi F p) / 2 := by
  rw [thetaPlus_def, atan2HalfOpen_of_pos hφ]

/-- In the first $(\phi, \psi)$-quadrant ($\phi > 0, \psi > 0$),
$\theta^+ = \frac{1}{2}\arctan(\psi / \phi) \in (0, \pi/4)$. -/
theorem thetaPlus_eq_of_pos_of_pos (hφ : 0 < stretchingPhi F p) (hψ : 0 < stretchingPsi F p) :
    thetaPlus F p = Real.arctan (stretchingPsi F p / stretchingPhi F p) / 2 ∧
      thetaPlus F p ∈ Set.Ioo 0 (Real.pi / 4) := by
  have heq := thetaPlus_eq_of_pos_phi hφ
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; exact half_pos (Real.arctan_pos.mpr (div_pos hψ hφ))
  · rw [heq]; linarith [Real.arctan_lt_pi_div_two (stretchingPsi F p / stretchingPhi F p)]

/-- In the second $(\phi, \psi)$-quadrant ($\phi < 0, \psi > 0$),
$\theta^+ = \frac{1}{2}\arctan(\psi / \phi) + \frac{\pi}{2} \in (\pi/4, \pi/2)$. -/
theorem thetaPlus_eq_of_neg_of_pos (hφ : stretchingPhi F p < 0) (hψ : 0 < stretchingPsi F p) :
    thetaPlus F p = Real.arctan (stretchingPsi F p / stretchingPhi F p) / 2 + Real.pi / 2 := by
  rw [thetaPlus_def, atan2HalfOpen_of_neg_of_pos hφ hψ]; ring

/-- In the third $(\phi, \psi)$-quadrant ($\phi < 0, \psi < 0$),
$\theta^+ = \frac{1}{2}\arctan(\psi / \phi) - \frac{\pi}{2} \in (-\pi/2, -\pi/4)$. -/
theorem thetaPlus_eq_of_neg_of_neg (hφ : stretchingPhi F p < 0) (hψ : stretchingPsi F p < 0) :
    thetaPlus F p = Real.arctan (stretchingPsi F p / stretchingPhi F p) / 2 - Real.pi / 2 := by
  rw [thetaPlus_def, atan2HalfOpen_of_neg_of_neg hφ hψ]; ring

/-- In the fourth $(\phi, \psi)$-quadrant ($\phi > 0, \psi < 0$),
$\theta^+ = \frac{1}{2}\arctan(\psi / \phi) \in (-\pi/4, 0)$. -/
theorem thetaPlus_eq_of_pos_of_neg (hφ : 0 < stretchingPhi F p) (hψ : stretchingPsi F p < 0) :
    thetaPlus F p = Real.arctan (stretchingPsi F p / stretchingPhi F p) / 2 ∧
      thetaPlus F p ∈ Set.Ioo (-(Real.pi / 4)) 0 := by
  have heq := thetaPlus_eq_of_pos_phi hφ
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; linarith [Real.neg_pi_div_two_lt_arctan (stretchingPsi F p / stretchingPhi F p)]
  · rw [heq]
    have hneg : Real.arctan (stretchingPsi F p / stretchingPhi F p) < 0 := by
      rw [← neg_neg (stretchingPsi F p / stretchingPhi F p), Real.arctan_neg]
      exact neg_lt_zero.mpr (Real.arctan_pos.mpr (neg_pos.mpr (div_neg_of_neg_of_pos hψ hφ)))
    linarith

/-- Along the positive $\psi$-axis ($\phi = 0, \psi > 0$), $\theta^+ = \pi / 4$. -/
theorem thetaPlus_of_phi_eq_zero_of_pos (hφ : stretchingPhi F p = 0) (hψ : 0 < stretchingPsi F p) :
    thetaPlus F p = Real.pi / 4 := by
  rw [thetaPlus_def, hφ, atan2HalfOpen_of_zero_of_pos hψ]; ring

/-- Along the negative $\psi$-axis ($\phi = 0, \psi < 0$), $\theta^+ = -\pi / 4$. -/
theorem thetaPlus_of_phi_eq_zero_of_neg (hφ : stretchingPhi F p = 0) (hψ : stretchingPsi F p < 0) :
    thetaPlus F p = -(Real.pi / 4) := by
  rw [thetaPlus_def, hφ, atan2HalfOpen_of_zero_of_neg hψ]; ring

end

end PrincipalAngles

/-! ### Section 3: Removable Singularities along $\psi = 0$ (Remark 1) -/

section RemovableSingularities

section
variable {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}

/-- Along $\psi(p) = 0$ with $\phi(p) < 0$, $\theta^+(p) = -\pi/2$. -/
theorem thetaPlus_of_psi_eq_zero_of_neg (hφ : stretchingPhi F p < 0)
    (hψ : stretchingPsi F p = 0) : thetaPlus F p = -(Real.pi / 2) := by
  rw [thetaPlus_def, hψ, atan2HalfOpen_zero_of_neg hφ, neg_div]

/-- Along $\psi(p) = 0$ with $0 < \phi(p)$, $\theta^+(p) = 0$. -/
theorem thetaPlus_of_psi_eq_zero_of_pos (hφ : 0 < stretchingPhi F p)
    (hψ : stretchingPsi F p = 0) : thetaPlus F p = 0 := by
  rw [thetaPlus_def, hψ, atan2HalfOpen_zero_of_nonneg hφ.le, zero_div]

/-- Along $\psi(p) = 0$ with $\phi(p) < 0$, $\theta^-(p) = 0$. -/
theorem thetaMinus_of_psi_eq_zero_of_neg (hφ : stretchingPhi F p < 0)
    (hψ : stretchingPsi F p = 0) : thetaMinus F p = 0 := by
  rw [thetaMinus_def, thetaPlus_of_psi_eq_zero_of_neg hφ hψ]
  split_ifs <;> linarith [Real.pi_pos]

/-- Along $\psi(p) = 0$ with $0 < \phi(p)$, $\theta^-(p) = -\pi/2$. -/
theorem thetaMinus_of_psi_eq_zero_of_pos (hφ : 0 < stretchingPhi F p)
    (hψ : stretchingPsi F p = 0) : thetaMinus F p = -(Real.pi / 2) := by
  rw [thetaMinus_def, thetaPlus_of_psi_eq_zero_of_pos hφ hψ]
  split_ifs <;> linarith

end

private lemma rationalized_plus_eq {φ ψ : ℝ} (hψ : ψ ≠ 0) :
    (-φ + Real.sqrt (φ ^ 2 + ψ ^ 2)) / ψ = ψ / (φ + Real.sqrt (φ ^ 2 + ψ ^ 2)) := by
  set r : ℝ := Real.sqrt (φ ^ 2 + ψ ^ 2)
  have hr2 : r ^ 2 = φ ^ 2 + ψ ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < φ + r := by linarith [abs_lt_sqrt_sq_add_sq (a := φ) hψ, neg_abs_le φ]
  refine (div_eq_div_iff hψ hpos.ne').mpr ?_
  calc (-φ + r) * (φ + r) = r ^ 2 - φ ^ 2 := by ring
    _ = ψ * ψ := by rw [hr2]; ring

private lemma rationalized_minus_eq {φ ψ : ℝ} (hψ : ψ ≠ 0) :
    (-φ - Real.sqrt (φ ^ 2 + ψ ^ 2)) / ψ = -ψ / (-φ + Real.sqrt (φ ^ 2 + ψ ^ 2)) := by
  set r : ℝ := Real.sqrt (φ ^ 2 + ψ ^ 2)
  have hr2 : r ^ 2 = φ ^ 2 + ψ ^ 2 := Real.sq_sqrt (by positivity)
  have hpos : 0 < -φ + r := by linarith [abs_lt_sqrt_sq_add_sq (a := φ) hψ, le_abs_self φ]
  refine (div_eq_div_iff hψ hpos.ne').mpr ?_
  calc (-φ - r) * (-φ + r) = φ ^ 2 - r ^ 2 := by ring
    _ = (-ψ) * ψ := by rw [hr2]; ring

/-- For fixed `0 < φ`, the $\theta^+$ arctangent expression converges to `0` as `ψ → 0`
(`ψ ≠ 0`). -/
theorem tendsto_arctan_thetaPlus_of_pos {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun ψ : ℝ ↦ Real.arctan ((-φ + Real.sqrt (φ ^ 2 + ψ ^ 2)) / ψ))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have hden_ne : φ + Real.sqrt (φ ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
    rw [sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq hφ.le]; linarith
  have hsqrt : ContinuousAt (fun ψ : ℝ ↦ Real.sqrt (φ ^ 2 + ψ ^ 2)) 0 :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (continuousAt_id.pow 2))
  have hcont : ContinuousAt
      (fun ψ : ℝ ↦ Real.arctan (ψ / (φ + Real.sqrt (φ ^ 2 + ψ ^ 2)))) 0 :=
    Real.continuous_arctan.continuousAt.comp
      (continuousAt_id.div (continuousAt_const.add hsqrt) hden_ne)
  have hlim : Tendsto (fun ψ : ℝ ↦ Real.arctan (ψ / (φ + Real.sqrt (φ ^ 2 + ψ ^ 2))))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ψ hψ
  rw [rationalized_plus_eq hψ]

/-- For fixed `φ < 0`, the $\theta^+$ arctangent expression converges to `-(π / 2)` as
`ψ → 0⁻`. -/
theorem tendsto_arctan_thetaPlus_nhdsWithin_Iio_of_neg {φ : ℝ} (hφ : φ < 0) :
    Tendsto (fun ψ : ℝ ↦ Real.arctan ((-φ + Real.sqrt (φ ^ 2 + ψ ^ 2)) / ψ))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (-(Real.pi / 2))) := by
  refine (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    (tendsto_atBot.mpr fun b ↦ ?_)
  set M : ℝ := max 1 (-b); have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 (-b))
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨(-φ) / M, div_pos (neg_pos.mpr hφ) hM, fun ψ hdist (hψ : ψ < 0) ↦ ?_⟩)
  have hψ_abs : -ψ < (-φ) / M := by simpa [Real.dist_eq, abs_of_neg hψ] using hdist
  have hnum : -φ < -φ + Real.sqrt (φ ^ 2 + ψ ^ 2) := lt_add_of_pos_right _
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_neg hφ) (sq_nonneg ψ)))
  have hM_mul : M * (-ψ) < -φ := by rw [mul_comm]; exact (lt_div_iff₀ hM).mp hψ_abs
  have hdiv : (-φ + Real.sqrt (φ ^ 2 + ψ ^ 2)) / ψ ≤ -M := (div_le_iff_of_neg hψ).mpr (by linarith)
  exact hdiv.trans (by linarith [le_max_right 1 (-b)])

/-- For fixed `φ < 0`, the $\theta^+$ arctangent expression converges to `π / 2` as `ψ → 0⁺`. -/
theorem tendsto_arctan_thetaPlus_nhdsWithin_Ioi_of_neg {φ : ℝ} (hφ : φ < 0) :
    Tendsto (fun ψ : ℝ ↦ Real.arctan ((-φ + Real.sqrt (φ ^ 2 + ψ ^ 2)) / ψ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
  refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_atTop.mpr fun b ↦ ?_)
  set M : ℝ := max 1 b; have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 b)
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr
    ⟨(-φ) / M, div_pos (neg_pos.mpr hφ) hM, fun ψ hdist (hψ : 0 < ψ) ↦ ?_⟩)
  have hψ_abs : ψ < (-φ) / M := by simpa [Real.dist_eq, abs_of_pos hψ] using hdist
  have hnum : -φ < -φ + Real.sqrt (φ ^ 2 + ψ ^ 2) := lt_add_of_pos_right _
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_neg hφ) (sq_nonneg ψ)))
  have hM_mul : M * ψ < -φ := by rw [mul_comm]; exact (lt_div_iff₀ hM).mp hψ_abs
  exact (le_max_right 1 b).trans ((le_div_iff₀ hψ).mpr (by linarith))

private lemma continuous_unitDir_two_mul :
    Continuous (fun t : ℝ ↦ EuclideanGeometry.unitDir (2 * t)) :=
  EuclideanGeometry.continuous_planarPoint.comp
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).prodMk
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

private lemma unitDir_two_mul_pi_div_two :
    EuclideanGeometry.unitDir (2 * (Real.pi / 2)) =
      EuclideanGeometry.unitDir (2 * -(Real.pi / 2)) := by
  rw [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
    show (2 : ℝ) * -(Real.pi / 2) = -Real.pi by ring]
  apply planar_ext <;> simp

/-- Modulo $\pi$ (via `unitDir (2 * ·)`), for fixed `φ < 0`, the $\theta^+$ arctangent expression
has the two-sided limit `unitDir (2 * -(π / 2))` as `ψ → 0` (`ψ ≠ 0`). -/
theorem tendsto_unitDir_two_mul_arctan_thetaPlus_of_neg {φ : ℝ} (hφ : φ < 0) :
    Tendsto (fun ψ : ℝ ↦
        EuclideanGeometry.unitDir (2 * Real.arctan ((-φ + Real.sqrt (φ ^ 2 + ψ ^ 2)) / ψ)))
      (nhdsWithin 0 {0}ᶜ) (nhds (EuclideanGeometry.unitDir (2 * -(Real.pi / 2)))) := by
  have hleft := (continuous_unitDir_two_mul.tendsto (-(Real.pi / 2))).comp
    (tendsto_arctan_thetaPlus_nhdsWithin_Iio_of_neg hφ)
  have hright := (continuous_unitDir_two_mul.tendsto (Real.pi / 2)).comp
    (tendsto_arctan_thetaPlus_nhdsWithin_Ioi_of_neg hφ)
  rw [unitDir_two_mul_pi_div_two] at hright
  rw [← Set.Iio_union_Ioi, nhdsWithin_union]
  exact hleft.sup hright

/-- For fixed `φ < 0`, the $\theta^-$ arctangent expression converges to `0` as `ψ → 0`
(`ψ ≠ 0`). -/
theorem tendsto_arctan_thetaMinus_of_neg {φ : ℝ} (hφ : φ < 0) :
    Tendsto (fun ψ : ℝ ↦ Real.arctan ((-φ - Real.sqrt (φ ^ 2 + ψ ^ 2)) / ψ))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have hden_ne : -φ + Real.sqrt (φ ^ 2 + (0 : ℝ) ^ 2) ≠ 0 := by
    rw [sq (0 : ℝ), mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hφ]; linarith
  have hsqrt : ContinuousAt (fun ψ : ℝ ↦ Real.sqrt (φ ^ 2 + ψ ^ 2)) 0 :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add (continuousAt_id.pow 2))
  have hcont : ContinuousAt
      (fun ψ : ℝ ↦ Real.arctan (-ψ / (-φ + Real.sqrt (φ ^ 2 + ψ ^ 2)))) 0 :=
    Real.continuous_arctan.continuousAt.comp
      (continuousAt_id.neg.div (continuousAt_const.add hsqrt) hden_ne)
  have hlim : Tendsto (fun ψ : ℝ ↦ Real.arctan (-ψ / (-φ + Real.sqrt (φ ^ 2 + ψ ^ 2))))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ψ hψ
  rw [rationalized_minus_eq hψ]

/-- For fixed `0 < φ`, the $\theta^-$ arctangent expression converges to `-(π / 2)` as
`ψ → 0⁺`. -/
theorem tendsto_arctan_thetaMinus_nhdsWithin_Ioi_of_pos {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun ψ : ℝ ↦ Real.arctan ((-φ - Real.sqrt (φ ^ 2 + ψ ^ 2)) / ψ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(Real.pi / 2))) := by
  refine (tendsto_arctan_thetaPlus_nhdsWithin_Ioi_of_neg (neg_lt_zero.mpr hφ)).neg.congr fun ψ ↦ ?_
  rw [← Real.arctan_neg]; congr 1; simp only [neg_neg, neg_sq]; ring

/-- For fixed `0 < φ`, the $\theta^-$ arctangent expression converges to `π / 2` as `ψ → 0⁻`. -/
theorem tendsto_arctan_thetaMinus_nhdsWithin_Iio_of_pos {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun ψ : ℝ ↦ Real.arctan ((-φ - Real.sqrt (φ ^ 2 + ψ ^ 2)) / ψ))
      (nhdsWithin 0 (Set.Iio 0)) (nhds (Real.pi / 2)) := by
  rw [← neg_neg (Real.pi / 2)]
  refine (tendsto_arctan_thetaPlus_nhdsWithin_Iio_of_neg (neg_lt_zero.mpr hφ)).neg.congr fun ψ ↦ ?_
  rw [← Real.arctan_neg]; congr 1; simp only [neg_neg, neg_sq]; ring

/-- Modulo $\pi$ (via `unitDir (2 * ·)`), for fixed `0 < φ`, the $\theta^-$ arctangent expression
has the two-sided limit `unitDir (2 * -(π / 2))` as `ψ → 0` (`ψ ≠ 0`). -/
theorem tendsto_unitDir_two_mul_arctan_thetaMinus_of_pos {φ : ℝ} (hφ : 0 < φ) :
    Tendsto (fun ψ : ℝ ↦
        EuclideanGeometry.unitDir (2 * Real.arctan ((-φ - Real.sqrt (φ ^ 2 + ψ ^ 2)) / ψ)))
      (nhdsWithin 0 {0}ᶜ) (nhds (EuclideanGeometry.unitDir (2 * -(Real.pi / 2)))) := by
  have hright := (continuous_unitDir_two_mul.tendsto (-(Real.pi / 2))).comp
    (tendsto_arctan_thetaMinus_nhdsWithin_Ioi_of_pos hφ)
  have hleft := (continuous_unitDir_two_mul.tendsto (Real.pi / 2)).comp
    (tendsto_arctan_thetaMinus_nhdsWithin_Iio_of_pos hφ)
  rw [unitDir_two_mul_pi_div_two] at hleft
  rw [← Set.Iio_union_Ioi, nhdsWithin_union]
  exact hleft.sup hright

end RemovableSingularities

/-! ### Section 4: Rationalized Slope Fields and Smoothness (Remark 2) -/

section SlopeFields

section
variable (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))

/-- The negative $\phi$-axis branch cut
$\Phi_- := \{ p \in \mathbb{R}^2 : \phi(p) < 0 \text{ and } \psi(p) = 0 \}$. -/
@[expose] def phiNegAxis : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | stretchingPhi F p < 0 ∧ stretchingPsi F p = 0}

/-- Definitional unfolding of `phiNegAxis`. -/
theorem phiNegAxis_def : phiNegAxis F = {p | stretchingPhi F p < 0 ∧ stretchingPsi F p = 0} := by
  rfl

/-- Membership characterization for `phiNegAxis`. -/
@[grind =] theorem mem_phiNegAxis_iff :
    p ∈ phiNegAxis F ↔ stretchingPhi F p < 0 ∧ stretchingPsi F p = 0 := by rfl

/-- The positive $\phi$-axis branch cut
$\Phi_+ := \{ p \in \mathbb{R}^2 : \phi(p) > 0 \text{ and } \psi(p) = 0 \}$. -/
@[expose] def phiPosAxis : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < stretchingPhi F p ∧ stretchingPsi F p = 0}

/-- Definitional unfolding of `phiPosAxis`. -/
theorem phiPosAxis_def : phiPosAxis F = {p | 0 < stretchingPhi F p ∧ stretchingPsi F p = 0} := by
  rfl

/-- Membership characterization for `phiPosAxis`. -/
@[grind =] theorem mem_phiPosAxis_iff :
    p ∈ phiPosAxis F ↔ 0 < stretchingPhi F p ∧ stretchingPsi F p = 0 := by rfl

/-- Rationalized maximizing slope field
$h^+(p) := \frac{\psi(p)}{\phi(p) + \sqrt{\phi(p)^2 + \psi(p)^2}}$, smooth on
$\Omega_0 \setminus \Phi_-$. -/
noncomputable def slopeHPlus : ℝ := stretchingPsi F p /
    (stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2))

/-- Definitional unfolding of `slopeHPlus`. -/
theorem slopeHPlus_def : slopeHPlus F p = stretchingPsi F p /
    (stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) := by rfl

/-- Rationalized reciprocal maximizing slope field
$\hdown^+(p) := \frac{\psi(p)}{-\phi(p) + \sqrt{\phi(p)^2 + \psi(p)^2}}$, smooth on
$\Omega_0 \setminus \Phi_+$. -/
noncomputable def slopeHDownPlus : ℝ := stretchingPsi F p /
    (-stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2))

/-- Definitional unfolding of `slopeHDownPlus`. -/
theorem slopeHDownPlus_def : slopeHDownPlus F p = stretchingPsi F p /
    (-stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) := by rfl

/-- Rationalized minimizing slope field
$h^-(p) := \frac{-\psi(p)}{-\phi(p) + \sqrt{\phi(p)^2 + \psi(p)^2}}$, smooth on
$\Omega_0 \setminus \Phi_+$. -/
noncomputable def slopeHMinus : ℝ := -stretchingPsi F p /
    (-stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2))

/-- Definitional unfolding of `slopeHMinus`. -/
theorem slopeHMinus_def : slopeHMinus F p = -stretchingPsi F p /
    (-stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) := by rfl

/-- Rationalized reciprocal minimizing slope field
$\hdown^-(p) := \frac{-\psi(p)}{\phi(p) + \sqrt{\phi(p)^2 + \psi(p)^2}}$, smooth on
$\Omega_0 \setminus \Phi_-$. -/
noncomputable def slopeHDownMinus : ℝ := -stretchingPsi F p /
    (stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2))

/-- Definitional unfolding of `slopeHDownMinus`. -/
theorem slopeHDownMinus_def : slopeHDownMinus F p = -stretchingPsi F p /
    (stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) := by rfl

/-- Complementary $C^1$ angle chart $\frac{\pi}{2} - \arctan \hdown^+(p)$ for $\theta^+$ on
$\Omega_0 \setminus \Phi_+$, matching $\theta^+(p)$ modulo $\pi$ everywhere on
$\Omega_0 \setminus \Phi_+$. -/
noncomputable def thetaPlusAlt : ℝ := Real.pi / 2 - Real.arctan (slopeHDownPlus F p)

/-- Definitional unfolding of `thetaPlusAlt`. -/
theorem thetaPlusAlt_def : thetaPlusAlt F p = Real.pi / 2 - Real.arctan (slopeHDownPlus F p) := by
  rfl

/-- Complementary $C^1$ angle chart $\frac{\pi}{2} - \arctan \hdown^-(p)$ for $\theta^-$ on
$\Omega_0 \setminus \Phi_-$, matching $\theta^-(p)$ modulo $\pi$ everywhere on
$\Omega_0 \setminus \Phi_-$. -/
noncomputable def thetaMinusAlt : ℝ := Real.pi / 2 - Real.arctan (slopeHDownMinus F p)

/-- Definitional unfolding of `thetaMinusAlt`. -/
theorem thetaMinusAlt_def :
    thetaMinusAlt F p = Real.pi / 2 - Real.arctan (slopeHDownMinus F p) := by rfl

end

private lemma phi_pos_of_psi_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ remainingSet Ω F \ phiNegAxis F) (hψ : stretchingPsi F p = 0) :
    0 < stretchingPhi F p := by
  rcases ((mem_remainingSet_iff Ω F p).mp hp.1).2 with hne | hne
  · exact lt_of_le_of_ne (not_lt.mp fun h ↦ hp.2 ⟨h, hψ⟩) hne.symm
  · exact absurd hψ hne

private lemma phi_neg_of_psi_zero {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ remainingSet Ω F \ phiPosAxis F) (hψ : stretchingPsi F p = 0) :
    stretchingPhi F p < 0 := by
  rcases ((mem_remainingSet_iff Ω F p).mp hp.1).2 with hne | hne
  · exact lt_of_le_of_ne (not_lt.mp fun h ↦ hp.2 ⟨h, hψ⟩) hne
  · exact absurd hψ hne

private lemma phi_add_sqrt_pos_of_notMem_phiNegAxis {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ remainingSet Ω F \ phiNegAxis F) :
    0 < stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
  by_cases hψ : stretchingPsi F p = 0
  · linarith [phi_pos_of_psi_zero hp hψ,
      Real.sqrt_nonneg (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)]
  · linarith [abs_lt_sqrt_sq_add_sq (a := stretchingPhi F p) hψ, neg_abs_le (stretchingPhi F p)]

private lemma neg_phi_add_sqrt_pos_of_notMem_phiPosAxis {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ remainingSet Ω F \ phiPosAxis F) :
    0 < -stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
  by_cases hψ : stretchingPsi F p = 0
  · linarith [phi_neg_of_psi_zero hp hψ,
      Real.sqrt_nonneg (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)]
  · linarith [abs_lt_sqrt_sq_add_sq (a := stretchingPhi F p) hψ, le_abs_self (stretchingPhi F p)]

private lemma phi_add_sqrt_pos_of_psi_ne_zero
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hψ : stretchingPsi F p ≠ 0) : 0 < stretchingPhi F p +
      Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) :=
  by linarith [abs_lt_sqrt_sq_add_sq (a := stretchingPhi F p) hψ, neg_abs_le (stretchingPhi F p)]

private lemma neg_phi_add_sqrt_pos_of_psi_ne_zero
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hψ : stretchingPsi F p ≠ 0) : 0 < -stretchingPhi F p +
      Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) :=
  by linarith [abs_lt_sqrt_sq_add_sq (a := stretchingPhi F p) hψ, le_abs_self (stretchingPhi F p)]

private lemma sq_sqrt_phi_psi (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) : Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) ^ 2 =
      stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2 := Real.sq_sqrt (by positivity)

section
variable {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}

/-- When $\psi(p) \ne 0$, `slopeHPlus F p` agrees with
$\frac{-\phi(p) + \sqrt{\phi(p)^2 + \psi(p)^2}}{\psi(p)}$. -/
theorem slopeHPlus_eq_of_psi_ne_zero (hψ : stretchingPsi F p ≠ 0) :
    slopeHPlus F p =
      (-stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) /
        stretchingPsi F p := by rw [slopeHPlus_def, rationalized_plus_eq hψ]

/-- When $0 < \phi(p)$ and $\psi(p) = 0$, `slopeHPlus F p = 0`. -/
@[simp] theorem slopeHPlus_of_psi_eq_zero (hφ : 0 < stretchingPhi F p)
    (hψ : stretchingPsi F p = 0) : slopeHPlus F p = 0 := by
  rw [slopeHPlus_def, hψ, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hφ.le, zero_div]

/-- When $\psi(p) \ne 0$, `slopeHDownPlus F p` agrees with
$\frac{\phi(p) + \sqrt{\phi(p)^2 + \psi(p)^2}}{\psi(p)}$. -/
theorem slopeHDownPlus_eq_of_psi_ne_zero (hψ : stretchingPsi F p ≠ 0) :
    slopeHDownPlus F p =
      (stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) /
        stretchingPsi F p := by
  refine (div_eq_div_iff (neg_phi_add_sqrt_pos_of_psi_ne_zero hψ).ne' hψ).mpr ?_
  linear_combination -sq_sqrt_phi_psi F p

/-- When $\phi(p) < 0$ and $\psi(p) = 0$, `slopeHDownPlus F p = 0`. -/
@[simp] theorem slopeHDownPlus_of_psi_eq_zero (hφ : stretchingPhi F p < 0)
    (hψ : stretchingPsi F p = 0) : slopeHDownPlus F p = 0 := by
  rw [slopeHDownPlus_def, hψ, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hφ,
    zero_div]

/-- When $\psi(p) \ne 0$, `slopeHPlus F p * slopeHDownPlus F p = 1`. -/
theorem slopeHPlus_mul_slopeHDownPlus (hψ : stretchingPsi F p ≠ 0) :
    slopeHPlus F p * slopeHDownPlus F p = 1 := by
  rw [slopeHPlus_eq_of_psi_ne_zero hψ, slopeHDownPlus_eq_of_psi_ne_zero hψ, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero hψ hψ)]; linear_combination sq_sqrt_phi_psi F p

/-- When $\psi(p) \ne 0$, `slopeHMinus F p` agrees with
$\frac{-\phi(p) - \sqrt{\phi(p)^2 + \psi(p)^2}}{\psi(p)}$. -/
theorem slopeHMinus_eq_of_psi_ne_zero (hψ : stretchingPsi F p ≠ 0) :
    slopeHMinus F p =
      (-stretchingPhi F p - Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) /
        stretchingPsi F p := by rw [slopeHMinus_def, rationalized_minus_eq hψ]

/-- When $\phi(p) < 0$ and $\psi(p) = 0$, `slopeHMinus F p = 0`. -/
@[simp] theorem slopeHMinus_of_psi_eq_zero (hφ : stretchingPhi F p < 0)
    (hψ : stretchingPsi F p = 0) : slopeHMinus F p = 0 := by
  rw [slopeHMinus_def, hψ, neg_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs,
    abs_of_neg hφ, zero_div]

/-- When $\psi(p) \ne 0$, `slopeHDownMinus F p` agrees with
$\frac{\phi(p) - \sqrt{\phi(p)^2 + \psi(p)^2}}{\psi(p)}$. -/
theorem slopeHDownMinus_eq_of_psi_ne_zero (hψ : stretchingPsi F p ≠ 0) :
    slopeHDownMinus F p =
      (stretchingPhi F p - Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) /
        stretchingPsi F p := by
  refine (div_eq_div_iff (phi_add_sqrt_pos_of_psi_ne_zero hψ).ne' hψ).mpr ?_
  linear_combination sq_sqrt_phi_psi F p

/-- When $0 < \phi(p)$ and $\psi(p) = 0$, `slopeHDownMinus F p = 0`. -/
@[simp] theorem slopeHDownMinus_of_psi_eq_zero (hφ : 0 < stretchingPhi F p)
    (hψ : stretchingPsi F p = 0) : slopeHDownMinus F p = 0 := by
  rw [slopeHDownMinus_def, hψ, neg_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hφ.le,
    zero_div]

/-- When $\psi(p) \ne 0$, `slopeHMinus F p * slopeHDownMinus F p = 1`. -/
theorem slopeHMinus_mul_slopeHDownMinus (hψ : stretchingPsi F p ≠ 0) :
    slopeHMinus F p * slopeHDownMinus F p = 1 := by
  rw [slopeHMinus_eq_of_psi_ne_zero hψ, slopeHDownMinus_eq_of_psi_ne_zero hψ, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero hψ hψ)]; linear_combination sq_sqrt_phi_psi F p

end

private lemma unitDir_two_mul_pi_div_two_sub_arctan {x : ℝ} (hx : x ≠ 0) :
    EuclideanGeometry.unitDir (2 * (Real.pi / 2 - Real.arctan x)) =
      EuclideanGeometry.unitDir (2 * Real.arctan x⁻¹) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [Real.arctan_inv_of_neg hneg]
    have hdiff : 2 * (Real.pi / 2 - Real.arctan x) =
        2 * (-(Real.pi / 2) - Real.arctan x) + 2 * Real.pi := by ring
    rw [hdiff, EuclideanGeometry.unitDir_add]
    apply planar_ext <;> simp
  · rw [Real.arctan_inv_of_pos hpos]

section
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
  {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}

/-- On $\Omega_0 \setminus \Phi_-$, `slopeHPlus F p` equals `Real.tan (thetaPlus F p)`. -/
theorem slopeHPlus_eq_tan_thetaPlus (hp : p ∈ remainingSet Ω F \ phiNegAxis F) :
    slopeHPlus F p = Real.tan (thetaPlus F p) := by
  by_cases hψ : stretchingPsi F p = 0
  · have hφ := phi_pos_of_psi_zero hp hψ
    simp [slopeHPlus_of_psi_eq_zero hφ hψ, thetaPlus_of_psi_eq_zero_of_pos hφ hψ]
  · rw [slopeHPlus_eq_of_psi_ne_zero hψ, tan_thetaPlus_eq hψ]

/-- On $\Omega_0 \setminus \Phi_-$, `thetaPlus F p = Real.arctan (slopeHPlus F p)`. -/
theorem thetaPlus_eq_arctan_slopeHPlus (hp : p ∈ remainingSet Ω F \ phiNegAxis F) :
    thetaPlus F p = Real.arctan (slopeHPlus F p) := by
  by_cases hψ : stretchingPsi F p = 0
  · have hφ := phi_pos_of_psi_zero hp hψ
    simp [slopeHPlus_of_psi_eq_zero hφ hψ, thetaPlus_of_psi_eq_zero_of_pos hφ hψ]
  · rw [slopeHPlus_eq_of_psi_ne_zero hψ, thetaPlus_eq_arctan hψ]

/-- On $\Omega_0 \setminus \Phi_+$, `slopeHDownPlus F p = Real.cot (thetaPlus F p)`. -/
theorem slopeHDownPlus_eq_cot_thetaPlus (hp : p ∈ remainingSet Ω F \ phiPosAxis F) :
    slopeHDownPlus F p = Real.cot (thetaPlus F p) := by
  rw [Real.cot_eq_cos_div_sin, ← inv_div, ← Real.tan_eq_sin_div_cos]
  by_cases hψ : stretchingPsi F p = 0
  · have hφ := phi_neg_of_psi_zero hp hψ
    simp [slopeHDownPlus_of_psi_eq_zero hφ hψ, thetaPlus_of_psi_eq_zero_of_neg hφ hψ]
  · rw [slopeHDownPlus_eq_of_psi_ne_zero hψ, tan_thetaPlus_eq hψ, inv_div]
    refine (div_eq_div_iff hψ (neg_phi_add_sqrt_pos_of_psi_ne_zero hψ).ne').mpr ?_
    linear_combination sq_sqrt_phi_psi F p

/-- On $\Omega_0 \setminus \Phi_+$, `thetaPlusAlt F p` agrees with `thetaPlus F p` modulo $\pi$.
-/
theorem unitDir_two_mul_thetaPlusAlt (hp : p ∈ remainingSet Ω F \ phiPosAxis F) :
    EuclideanGeometry.unitDir (2 * thetaPlusAlt F p) =
      EuclideanGeometry.unitDir (2 * thetaPlus F p) := by
  rw [thetaPlusAlt_def]
  by_cases hψ : stretchingPsi F p = 0
  · have hφ := phi_neg_of_psi_zero hp hψ
    simp only [slopeHDownPlus_of_psi_eq_zero hφ hψ, Real.arctan_zero, sub_zero,
      thetaPlus_of_psi_eq_zero_of_neg hφ hψ]
    exact unitDir_two_mul_pi_div_two
  · have hne : slopeHDownPlus F p ≠ 0 := by
      intro h0
      have hmul := slopeHPlus_mul_slopeHDownPlus hψ
      rw [h0, mul_zero] at hmul
      exact one_ne_zero hmul.symm
    have hinv : (slopeHDownPlus F p)⁻¹ =
        (-stretchingPhi F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) /
          stretchingPsi F p := by
      have hmul := slopeHPlus_mul_slopeHDownPlus hψ
      rw [← slopeHPlus_eq_of_psi_ne_zero hψ, inv_eq_of_mul_eq_one_left hmul]
    rw [unitDir_two_mul_pi_div_two_sub_arctan hne, hinv, ← thetaPlus_eq_arctan hψ]

/-- On $\Omega_0 \setminus \Phi_+$, `slopeHMinus F p = Real.tan (thetaMinus F p)`. -/
theorem slopeHMinus_eq_tan_thetaMinus (hp : p ∈ remainingSet Ω F \ phiPosAxis F) :
    slopeHMinus F p = Real.tan (thetaMinus F p) := by
  by_cases hψ : stretchingPsi F p = 0
  · have hφ := phi_neg_of_psi_zero hp hψ
    simp [slopeHMinus_of_psi_eq_zero hφ hψ, thetaMinus_of_psi_eq_zero_of_neg hφ hψ]
  · rw [slopeHMinus_eq_of_psi_ne_zero hψ, tan_thetaMinus_eq hψ]

/-- On $\Omega_0 \setminus \Phi_+$, `thetaMinus F p = Real.arctan (slopeHMinus F p)`. -/
theorem thetaMinus_eq_arctan_slopeHMinus (hp : p ∈ remainingSet Ω F \ phiPosAxis F) :
    thetaMinus F p = Real.arctan (slopeHMinus F p) := by
  by_cases hψ : stretchingPsi F p = 0
  · have hφ := phi_neg_of_psi_zero hp hψ
    simp [slopeHMinus_of_psi_eq_zero hφ hψ, thetaMinus_of_psi_eq_zero_of_neg hφ hψ]
  · rw [slopeHMinus_eq_of_psi_ne_zero hψ, thetaMinus_eq_arctan hψ]

/-- On $\Omega_0 \setminus \Phi_-$, `slopeHDownMinus F p = Real.cot (thetaMinus F p)`. -/
theorem slopeHDownMinus_eq_cot_thetaMinus (hp : p ∈ remainingSet Ω F \ phiNegAxis F) :
    slopeHDownMinus F p = Real.cot (thetaMinus F p) := by
  rw [Real.cot_eq_cos_div_sin, ← inv_div, ← Real.tan_eq_sin_div_cos]
  by_cases hψ : stretchingPsi F p = 0
  · have hφ := phi_pos_of_psi_zero hp hψ
    simp [slopeHDownMinus_of_psi_eq_zero hφ hψ, thetaMinus_of_psi_eq_zero_of_pos hφ hψ]
  · rw [slopeHDownMinus_eq_of_psi_ne_zero hψ, tan_thetaMinus_eq hψ, inv_div]
    refine (div_eq_div_iff hψ (by linarith [phi_add_sqrt_pos_of_psi_ne_zero hψ])).mpr ?_
    linear_combination sq_sqrt_phi_psi F p

/-- On $\Omega_0 \setminus \Phi_-$, `thetaMinusAlt F p` agrees with `thetaMinus F p` modulo $\pi$.
-/
theorem unitDir_two_mul_thetaMinusAlt (hp : p ∈ remainingSet Ω F \ phiNegAxis F) :
    EuclideanGeometry.unitDir (2 * thetaMinusAlt F p) =
      EuclideanGeometry.unitDir (2 * thetaMinus F p) := by
  rw [thetaMinusAlt_def]
  by_cases hψ : stretchingPsi F p = 0
  · have hφ := phi_pos_of_psi_zero hp hψ
    simp only [slopeHDownMinus_of_psi_eq_zero hφ hψ, Real.arctan_zero, sub_zero,
      thetaMinus_of_psi_eq_zero_of_pos hφ hψ]
    exact unitDir_two_mul_pi_div_two
  · have hne : slopeHDownMinus F p ≠ 0 := by
      intro h0
      have hmul := slopeHMinus_mul_slopeHDownMinus hψ
      rw [h0, mul_zero] at hmul
      exact one_ne_zero hmul.symm
    have hinv : (slopeHDownMinus F p)⁻¹ =
        (-stretchingPhi F p - Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) /
          stretchingPsi F p := by
      have hmul := slopeHMinus_mul_slopeHDownMinus hψ
      rw [← slopeHMinus_eq_of_psi_ne_zero hψ, inv_eq_of_mul_eq_one_left hmul]
    rw [unitDir_two_mul_pi_div_two_sub_arctan hne, hinv, ← thetaMinus_eq_arctan hψ]

/-- On all of $\Omega_0$, `unitDir (2 * thetaPlus F p)` equals the normalized
$(\phi(p), \psi(p))$ vector. -/
theorem unitDir_two_mul_thetaPlus_eq (hp : p ∈ remainingSet Ω F) :
    EuclideanGeometry.unitDir (2 * thetaPlus F p) =
      (Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2))⁻¹ •
        EuclideanGeometry.planarPoint (stretchingPhi F p) (stretchingPsi F p) := by
  apply planar_ext <;> simp [cos_two_mul_thetaPlus hp, sin_two_mul_thetaPlus F p, inv_mul_eq_div]

/-- On all of $\Omega_0$, `unitDir (2 * thetaMinus F p)` equals the negated normalized
$(\phi(p), \psi(p))$ vector. -/
theorem unitDir_two_mul_thetaMinus_eq (hp : p ∈ remainingSet Ω F) :
    EuclideanGeometry.unitDir (2 * thetaMinus F p) =
      -(Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2))⁻¹ •
        EuclideanGeometry.planarPoint (stretchingPhi F p) (stretchingPsi F p) := by
  rw [unitDir_two_mul_thetaMinus, unitDir_two_mul_thetaPlus_eq hp, neg_smul]

end

section
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
  {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

private lemma contDiffOn_sqrt_phi_sq_add_psi_sq (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (fun p ↦ Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2))
      (remainingSet Ω F) := by
  refine ContDiffOn.sqrt
    (((contDiffOn_stretchingPhi hF).mono Set.sdiff_subset |>.pow 2).add
      ((contDiffOn_stretchingPsi hF).mono Set.sdiff_subset |>.pow 2))
    fun p hp ↦ ?_
  rcases ((mem_remainingSet_iff Ω F p).mp hp).2 with h1 | h2 <;> positivity

private lemma contDiffOn_phi_sub (hF : ContDiffOn ℝ 2 F Ω) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    ContDiffOn ℝ 1 (stretchingPhi F) (remainingSet Ω F \ A) :=
  (contDiffOn_stretchingPhi hF).mono (Set.sdiff_subset.trans Set.sdiff_subset)

private lemma contDiffOn_psi_sub (hF : ContDiffOn ℝ 2 F Ω) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    ContDiffOn ℝ 1 (stretchingPsi F) (remainingSet Ω F \ A) :=
  (contDiffOn_stretchingPsi hF).mono (Set.sdiff_subset.trans Set.sdiff_subset)

private lemma contDiffOn_sqrt_sub (hF : ContDiffOn ℝ 2 F Ω) (A : Set (EuclideanSpace ℝ (Fin 2))) :
    ContDiffOn ℝ 1 (fun p ↦ Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2))
      (remainingSet Ω F \ A) := (contDiffOn_sqrt_phi_sq_add_psi_sq hF).mono Set.sdiff_subset

/-- Under `ContDiffOn ℝ 2 F Ω`, `slopeHPlus F` is $C^1$-smooth on $\Omega_0 \setminus \Phi_-$. -/
theorem contDiffOn_slopeHPlus (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (slopeHPlus F) (remainingSet Ω F \ phiNegAxis F) :=
  (contDiffOn_psi_sub hF _).div ((contDiffOn_phi_sub hF _).add (contDiffOn_sqrt_sub hF _))
    fun q hp ↦ (phi_add_sqrt_pos_of_notMem_phiNegAxis (p := q) hp).ne'

/-- Under `ContDiffOn ℝ 2 F Ω`, `slopeHDownPlus F` is $C^1$-smooth on
$\Omega_0 \setminus \Phi_+$. -/
theorem contDiffOn_slopeHDownPlus (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (slopeHDownPlus F) (remainingSet Ω F \ phiPosAxis F) :=
  (contDiffOn_psi_sub hF _).div ((contDiffOn_phi_sub hF _).neg.add (contDiffOn_sqrt_sub hF _))
    fun q hp ↦ (neg_phi_add_sqrt_pos_of_notMem_phiPosAxis (p := q) hp).ne'

/-- Under `ContDiffOn ℝ 2 F Ω`, `slopeHMinus F` is $C^1$-smooth on $\Omega_0 \setminus \Phi_+$. -/
theorem contDiffOn_slopeHMinus (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (slopeHMinus F) (remainingSet Ω F \ phiPosAxis F) :=
  (contDiffOn_psi_sub hF _).neg.div ((contDiffOn_phi_sub hF _).neg.add (contDiffOn_sqrt_sub hF _))
    fun q hp ↦ (neg_phi_add_sqrt_pos_of_notMem_phiPosAxis (p := q) hp).ne'

/-- Under `ContDiffOn ℝ 2 F Ω`, `slopeHDownMinus F` is $C^1$-smooth on
$\Omega_0 \setminus \Phi_-$. -/
theorem contDiffOn_slopeHDownMinus (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (slopeHDownMinus F) (remainingSet Ω F \ phiNegAxis F) :=
  (contDiffOn_psi_sub hF _).neg.div ((contDiffOn_phi_sub hF _).add (contDiffOn_sqrt_sub hF _))
    fun q hp ↦ (phi_add_sqrt_pos_of_notMem_phiNegAxis (p := q) hp).ne'

/-- Under `ContDiffOn ℝ 2 F Ω`, `thetaPlus F` is $C^1$-smooth on $\Omega_0 \setminus \Phi_-$. -/
theorem contDiffOn_thetaPlus (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (thetaPlus F) (remainingSet Ω F \ phiNegAxis F) :=
  (contDiffOn_slopeHPlus hF).arctan.congr fun q hp ↦ thetaPlus_eq_arctan_slopeHPlus (p := q) hp

/-- Under `ContDiffOn ℝ 2 F Ω`, `thetaPlusAlt F` is $C^1$-smooth on $\Omega_0 \setminus \Phi_+$.
-/
theorem contDiffOn_thetaPlusAlt (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (thetaPlusAlt F) (remainingSet Ω F \ phiPosAxis F) :=
  contDiffOn_const.sub (contDiffOn_slopeHDownPlus hF).arctan

/-- Under `ContDiffOn ℝ 2 F Ω`, `thetaMinus F` is $C^1$-smooth on $\Omega_0 \setminus \Phi_+$. -/
theorem contDiffOn_thetaMinus (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (thetaMinus F) (remainingSet Ω F \ phiPosAxis F) :=
  (contDiffOn_slopeHMinus hF).arctan.congr fun q hp ↦ thetaMinus_eq_arctan_slopeHMinus (p := q) hp

/-- Under `ContDiffOn ℝ 2 F Ω`, `thetaMinusAlt F` is $C^1$-smooth on $\Omega_0 \setminus \Phi_-$.
-/
theorem contDiffOn_thetaMinusAlt (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (thetaMinusAlt F) (remainingSet Ω F \ phiNegAxis F) :=
  contDiffOn_const.sub (contDiffOn_slopeHDownMinus hF).arctan

/-- `remainingSet Ω F \ phiNegAxis F` is open in `ℝ²` when `ContDiffOn ℝ 1 F Ω`. -/
theorem isOpen_remainingSet_sdiff_phiNegAxis (hF : ContDiffOn ℝ 1 F Ω) :
    IsOpen (remainingSet Ω F \ phiNegAxis F) := by
  have h1 := (continuousOn_stretchingPhi hF).isOpen_inter_preimage Ω.isOpen
    (isOpen_Ioi (a := (0 : ℝ)))
  have h2 := (continuousOn_stretchingPsi hF).isOpen_inter_preimage Ω.isOpen
    (isOpen_compl_singleton (x := (0 : ℝ)))
  convert h1.union h2 using 1
  ext p
  simp only [Set.mem_sdiff, mem_remainingSet_iff, mem_phiNegAxis_iff, Set.mem_union,
    Set.mem_inter_iff, SetLike.mem_coe, Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hpΩ, hφ | hψ⟩, hnot⟩
    · rcases lt_trichotomy (stretchingPhi F p) 0 with hlt | heq | hgt
      · exact Or.inr ⟨hpΩ, fun hψ0 ↦ hnot ⟨hlt, hψ0⟩⟩
      · exact absurd heq hφ
      · exact Or.inl ⟨hpΩ, hgt⟩
    · exact Or.inr ⟨hpΩ, hψ⟩
  · rintro (⟨hpΩ, hgt⟩ | ⟨hpΩ, hψ⟩)
    · exact ⟨⟨hpΩ, Or.inl hgt.ne'⟩, fun ⟨hlt, _⟩ ↦ hlt.not_ge hgt.le⟩
    · exact ⟨⟨hpΩ, Or.inr hψ⟩, fun ⟨_, hψ0⟩ ↦ hψ hψ0⟩

/-- `remainingSet Ω F \ phiPosAxis F` is open in `ℝ²` when `ContDiffOn ℝ 1 F Ω`. -/
theorem isOpen_remainingSet_sdiff_phiPosAxis (hF : ContDiffOn ℝ 1 F Ω) :
    IsOpen (remainingSet Ω F \ phiPosAxis F) := by
  have h1 := (continuousOn_stretchingPhi hF).isOpen_inter_preimage Ω.isOpen
    (isOpen_Iio (a := (0 : ℝ)))
  have h2 := (continuousOn_stretchingPsi hF).isOpen_inter_preimage Ω.isOpen
    (isOpen_compl_singleton (x := (0 : ℝ)))
  convert h1.union h2 using 1
  ext p
  simp only [Set.mem_sdiff, mem_remainingSet_iff, mem_phiPosAxis_iff, Set.mem_union,
    Set.mem_inter_iff, SetLike.mem_coe, Set.mem_preimage, Set.mem_Iio, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hpΩ, hφ | hψ⟩, hnot⟩
    · rcases lt_trichotomy (stretchingPhi F p) 0 with hlt | heq | hgt
      · exact Or.inl ⟨hpΩ, hlt⟩
      · exact absurd heq hφ
      · exact Or.inr ⟨hpΩ, fun hψ0 ↦ hnot ⟨hgt, hψ0⟩⟩
    · exact Or.inr ⟨hpΩ, hψ⟩
  · rintro (⟨hpΩ, hlt⟩ | ⟨hpΩ, hψ⟩)
    · exact ⟨⟨hpΩ, Or.inl hlt.ne⟩, fun ⟨hgt, _⟩ ↦ hlt.not_ge hgt.le⟩
    · exact ⟨⟨hpΩ, Or.inr hψ⟩, fun ⟨_, hψ0⟩ ↦ hψ hψ0⟩

/-- Modulo $\pi$, $\theta^+$ is $C^1$-smooth on all of $\Omega_0$:
`p ↦ unitDir (2 * thetaPlus F p)` is `ContDiffOn ℝ 1` on `remainingSet Ω F`. -/
theorem contDiffOn_unitDir_two_mul_thetaPlus (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (fun p ↦ EuclideanGeometry.unitDir (2 * thetaPlus F p))
      (remainingSet Ω F) := by
  have hinv : ContDiffOn ℝ 1
      (fun p ↦ (Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2))⁻¹)
      (remainingSet Ω F) :=
    (contDiffOn_sqrt_phi_sq_add_psi_sq hF).inv fun p hp ↦ by
      rcases ((mem_remainingSet_iff Ω F p).mp hp).2 with h1 | h2 <;> positivity
  have hvec : ContDiffOn ℝ 1
      (fun p ↦ stretchingPhi F p • EuclideanGeometry.planarPoint 1 0 +
        stretchingPsi F p • EuclideanGeometry.planarPoint 0 1) (remainingSet Ω F) :=
    (((contDiffOn_stretchingPhi hF).mono Set.sdiff_subset).smul contDiffOn_const).add
      (((contDiffOn_stretchingPsi hF).mono Set.sdiff_subset).smul contDiffOn_const)
  refine (hinv.smul hvec).congr fun p hp ↦ ?_
  rw [unitDir_two_mul_thetaPlus_eq hp, planarPoint_eq_smul_add_smul]; rfl

/-- Modulo $\pi$, $\theta^-$ is $C^1$-smooth on all of $\Omega_0$:
`p ↦ unitDir (2 * thetaMinus F p)` is `ContDiffOn ℝ 1` on `remainingSet Ω F`. -/
theorem contDiffOn_unitDir_two_mul_thetaMinus (hF : ContDiffOn ℝ 2 F Ω) :
    ContDiffOn ℝ 1 (fun p ↦ EuclideanGeometry.unitDir (2 * thetaMinus F p))
      (remainingSet Ω F) := by
  rw [show (fun p ↦ EuclideanGeometry.unitDir (2 * thetaMinus F p)) =
      fun p ↦ -EuclideanGeometry.unitDir (2 * thetaPlus F p) from
    funext (unitDir_two_mul_thetaMinus F)]
  exact (contDiffOn_unitDir_two_mul_thetaPlus hF).neg

end

end SlopeFields

end Papers.arxiv_2101_10387

end
