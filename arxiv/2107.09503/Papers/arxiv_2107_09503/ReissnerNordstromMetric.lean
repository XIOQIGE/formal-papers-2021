module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Özlem YeŞiltaŞ, "Spin 1/2 Particle Dynamics
   Near Reissner-Nordstrom Black Holes: Extremal and Non-Extremal Cases", arXiv:2107.09503 (v1),
   https://arxiv.org/abs/2107.09503. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Diagonal
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Geometry.Manifold.VectorField.ModelChart

/-!
# Reissner–Nordström Metric, Horizon Structure, Tetrad, and Spin-Connection Identities

Formalizes the static, spherically symmetric Reissner–Nordström spacetime geometry from Section 2
(`(z1)`, `(z3)`, `(z4)`, `(z5)`, `(z6)`) and Section 3 of YeŞiltaŞ (`arXiv:2107.09503v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_09503.rnLambda`: radial metric function $\lambda(r) = 1 - 2M/r + Q^2/r^2$,
  derivatives, smoothness off $r = 0$, and full horizon classification (subextremal $|Q| < M$ with
  `rnInnerHorizon`, `rnOuterHorizon`; extremal $|Q| = M$; naked singularity $M^2 < Q^2$ with
  complex conjugate roots `rnLambda_complex_roots_iff`, `rnLambda_complex_root_im_ne_zero`,
  `rnLambda_complex_root_re_eq`, and `rnLambda_complex_root_re_ne_zero`).
* `Papers.arxiv_2107_09503.rnExteriorDomain`, `Papers.arxiv_2107_09503.rnMetricBilin`,
  `Papers.arxiv_2107_09503.rnLorentzianMetric`,
  `Papers.arxiv_2107_09503.rnLorentzianMetric_isLorentzian`,
  `Papers.arxiv_2107_09503.rnTimeOrientation`: 4D Lorentzian RN metric of signature `(3, 1)` on
  `0 < r`, `0 < λ(r)`, `0 < θ < π`, future time-oriented by `∂_t`, with witness at
  `M = 2, Q = 1, r = 4, θ = π / 2`.
* `Papers.arxiv_2107_09503.rnTetrad`, `Papers.arxiv_2107_09503.minkowskiSign`, frame identity
  $g_{\mu\nu} = \sum_a \eta_a e^{(a)}_\mu e^{(a)}_\nu$, and radial/angular spin-connection
  logarithmic derivative identities from `(z5)`–`(z6)`.
-/

public section

noncomputable section

open Bundle FiberBundle Filter Matrix Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2107_09503

/-! ### 1. Metric Function `λ(r)` and Horizon Classification -/

/-- Reissner–Nordström radial metric function $\lambda(r) = 1 - \frac{2M}{r} + \frac{Q^2}{r^2}$
from `(z1)`. -/
def rnLambda (M Q r : ℝ) : ℝ := 1 - 2 * M / r + Q ^ 2 / r ^ 2

/-- Function-level unfolding of `rnLambda`. -/
theorem rnLambda_def (M Q : ℝ) : rnLambda M Q = fun r ↦ 1 - 2 * M / r + Q ^ 2 / r ^ 2 := by rfl

/-- Pointwise evaluation of `rnLambda`. -/
@[simp, grind =]
theorem rnLambda_apply (M Q r : ℝ) : rnLambda M Q r = 1 - 2 * M / r + Q ^ 2 / r ^ 2 := by rfl

/-- Rational form $\lambda(r) = \frac{r^2 - 2Mr + Q^2}{r^2}$ for $r \neq 0$. -/
theorem rnLambda_eq_div {M Q r : ℝ} (hr : r ≠ 0) :
    rnLambda M Q r = (r ^ 2 - 2 * M * r + Q ^ 2) / r ^ 2 := by rw [rnLambda_apply]; field_simp

/-- First derivative of `rnLambda M Q` at any $r \neq 0$. -/
theorem hasDerivAt_rnLambda {M Q r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (rnLambda M Q) (2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3) r := by
  rw [rnLambda_def]
  have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 r := hasDerivAt_const r 1
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * M / s) ((0 * r - 2 * M * 1) / r ^ 2) r :=
    (hasDerivAt_const r (2 * M)).div (hasDerivAt_id r) hr
  have h3 : HasDerivAt (fun s : ℝ ↦ Q ^ 2 / s ^ 2)
      ((0 * r ^ 2 - Q ^ 2 * ((2 : ℕ) * r ^ (2 - 1) * 1)) / (r ^ 2) ^ 2) r :=
    (hasDerivAt_const r (Q ^ 2)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr)
  convert (h1.sub h2).add h3 using 1; field_simp; ring

/-- Formula for `deriv (rnLambda M Q) r` at any $r \neq 0$. -/
theorem deriv_rnLambda {M Q r : ℝ} (hr : r ≠ 0) :
    deriv (rnLambda M Q) r = 2 * M / r ^ 2 - 2 * Q ^ 2 / r ^ 3 := (hasDerivAt_rnLambda hr).deriv

/-- Second derivative of `rnLambda M Q` at any $r \neq 0$. -/
theorem hasDerivAt_deriv_rnLambda {M Q r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (rnLambda M Q)) (-4 * M / r ^ 3 + 6 * Q ^ 2 / r ^ 4) r := by
  have hev : deriv (rnLambda M Q) =ᶠ[𝓝 r] fun s ↦ 2 * M / s ^ 2 - 2 * Q ^ 2 / s ^ 3 := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s hs; exact deriv_rnLambda hs
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * M / s ^ 2)
      ((0 * r ^ 2 - 2 * M * ((2 : ℕ) * r ^ (2 - 1) * 1)) / (r ^ 2) ^ 2) r :=
    (hasDerivAt_const r (2 * M)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr)
  have h3 : HasDerivAt (fun s : ℝ ↦ 2 * Q ^ 2 / s ^ 3)
      ((0 * r ^ 3 - 2 * Q ^ 2 * ((3 : ℕ) * r ^ (3 - 1) * 1)) / (r ^ 3) ^ 2) r :=
    (hasDerivAt_const r (2 * Q ^ 2)).div ((hasDerivAt_id r).pow 3) (pow_ne_zero 3 hr)
  refine (h2.sub h3).congr_of_eventuallyEq hev |>.congr_deriv ?_; field_simp; ring

/-- Formula for `deriv (deriv (rnLambda M Q)) r` at any $r \neq 0$. -/
theorem deriv_deriv_rnLambda {M Q r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (rnLambda M Q)) r = -4 * M / r ^ 3 + 6 * Q ^ 2 / r ^ 4 :=
  (hasDerivAt_deriv_rnLambda hr).deriv

/-- Smoothness (`ContDiffAt`) of `rnLambda M Q` at any $r \neq 0$. -/
theorem contDiffAt_rnLambda {M Q r : ℝ} (hr : r ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n (rnLambda M Q) r := by
  rw [rnLambda_def]
  exact (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hr)).add
    (contDiffAt_const.div (contDiffAt_id.pow 2) (pow_ne_zero 2 hr))

/-- The outer (event) horizon radius $r_+ = M + \sqrt{M^2 - Q^2}$. -/
def rnOuterHorizon (M Q : ℝ) : ℝ := M + Real.sqrt (M ^ 2 - Q ^ 2)

/-- Function-level unfolding of `rnOuterHorizon`. -/
theorem rnOuterHorizon_def : rnOuterHorizon = fun M Q ↦ M + Real.sqrt (M ^ 2 - Q ^ 2) := by rfl

/-- Pointwise evaluation of `rnOuterHorizon`. -/
@[simp, grind =]
theorem rnOuterHorizon_apply (M Q : ℝ) : rnOuterHorizon M Q = M + Real.sqrt (M ^ 2 - Q ^ 2) := by
  rfl

/-- The inner (Cauchy) horizon radius $r_- = M - \sqrt{M^2 - Q^2}$. -/
def rnInnerHorizon (M Q : ℝ) : ℝ := M - Real.sqrt (M ^ 2 - Q ^ 2)

/-- Function-level unfolding of `rnInnerHorizon`. -/
theorem rnInnerHorizon_def : rnInnerHorizon = fun M Q ↦ M - Real.sqrt (M ^ 2 - Q ^ 2) := by rfl

/-- Pointwise evaluation of `rnInnerHorizon`. -/
@[simp, grind =]
theorem rnInnerHorizon_apply (M Q : ℝ) : rnInnerHorizon M Q = M - Real.sqrt (M ^ 2 - Q ^ 2) := by
  rfl

private theorem sq_lt_sq_of_abs_lt {M Q : ℝ} (hQM : |Q| < M) : Q ^ 2 < M ^ 2 :=
  sq_lt_sq.mpr (by simpa [abs_of_pos ((abs_nonneg Q).trans_lt hQM)] using hQM)

/-- Factorization $\lambda(r) = \frac{(r - r_-)(r - r_+)}{r^2}$ for $Q^2 \le M^2$ and $r \neq 0$. -/
theorem rnLambda_eq_factored {M Q r : ℝ} (hQM : Q ^ 2 ≤ M ^ 2) (hr : r ≠ 0) :
    rnLambda M Q r = (r - rnInnerHorizon M Q) * (r - rnOuterHorizon M Q) / r ^ 2 := by
  rw [rnLambda_eq_div hr, rnInnerHorizon_apply, rnOuterHorizon_apply]
  congr 1; linear_combination Real.sq_sqrt (sub_nonneg.mpr hQM)

/-- In the subextremal case $|Q| < M$, $r_- < r_+$. -/
theorem rnInnerHorizon_lt_rnOuterHorizon {M Q : ℝ} (hQM : |Q| < M) :
    rnInnerHorizon M Q < rnOuterHorizon M Q := by
  have hpos := Real.sqrt_pos.mpr (sub_pos.mpr (sq_lt_sq_of_abs_lt hQM))
  rw [rnInnerHorizon_apply, rnOuterHorizon_apply]; linarith

/-- For $0 \le M$, the inner horizon satisfies $0 \le r_-$. -/
theorem rnInnerHorizon_nonneg {M Q : ℝ} (hM : 0 ≤ M) : 0 ≤ rnInnerHorizon M Q := by
  have hle : Real.sqrt (M ^ 2 - Q ^ 2) ≤ M :=
    (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg Q))).trans_eq (Real.sqrt_sq hM)
  rw [rnInnerHorizon_apply]; linarith

/-- For a charged subextremal black hole ($|Q| < M$, $Q \neq 0$), $0 < r_-$. -/
theorem rnInnerHorizon_pos {M Q : ℝ} (hQM : |Q| < M) (hQ : Q ≠ 0) :
    0 < rnInnerHorizon M Q := by
  have hM : 0 < M := (abs_nonneg Q).trans_lt hQM
  have hlt : Real.sqrt (M ^ 2 - Q ^ 2) < M :=
    (Real.sqrt_lt_sqrt (sub_nonneg.mpr (sq_lt_sq_of_abs_lt hQM).le)
      (sub_lt_self _ (sq_pos_of_ne_zero hQ))).trans_eq (Real.sqrt_sq hM.le)
  rw [rnInnerHorizon_apply]; linarith

/-- For $0 < M$, the outer horizon satisfies $0 < r_+$. -/
theorem rnOuterHorizon_pos {M Q : ℝ} (hM : 0 < M) : 0 < rnOuterHorizon M Q := by
  rw [rnOuterHorizon_apply]; linarith [Real.sqrt_nonneg (M ^ 2 - Q ^ 2)]

/-- In the subextremal case $|Q| < M$, the roots of $\lambda(r) = 0$ on $r \neq 0$ are $r_\pm$. -/
theorem rnLambda_eq_zero_iff {M Q r : ℝ} (hQM : |Q| < M) (hr : r ≠ 0) :
    rnLambda M Q r = 0 ↔ r = rnInnerHorizon M Q ∨ r = rnOuterHorizon M Q := by
  rw [rnLambda_eq_factored (sq_lt_sq_of_abs_lt hQM).le hr, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 2 hr), mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- In the subextremal case $|Q| < M$ ($r > 0$), $\lambda(r) > 0$ iff $r < r_-$ or $r_+ < r$. -/
theorem rnLambda_pos_iff {M Q r : ℝ} (hQM : |Q| < M) (hr : 0 < r) :
    0 < rnLambda M Q r ↔ r < rnInnerHorizon M Q ∨ rnOuterHorizon M Q < r := by
  have hlt := rnInnerHorizon_lt_rnOuterHorizon hQM
  rw [rnLambda_eq_factored (sq_lt_sq_of_abs_lt hQM).le hr.ne',
    div_pos_iff_of_pos_right (sq_pos_of_pos hr), mul_pos_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact Or.inr (sub_pos.mp h2)
    · exact Or.inl (sub_neg.mp h1)
  · rintro (h | h)
    · exact Or.inr ⟨sub_neg.mpr h, sub_neg.mpr (h.trans hlt)⟩
    · exact Or.inl ⟨sub_pos.mpr (hlt.trans h), sub_pos.mpr h⟩

/-- In the subextremal case $|Q| < M$ ($r > 0$), $\lambda(r) < 0$ iff $r_- < r < r_+$. -/
theorem rnLambda_neg_iff {M Q r : ℝ} (hQM : |Q| < M) (hr : 0 < r) :
    rnLambda M Q r < 0 ↔ rnInnerHorizon M Q < r ∧ r < rnOuterHorizon M Q := by
  have hlt := rnInnerHorizon_lt_rnOuterHorizon hQM
  rw [rnLambda_eq_factored (sq_lt_sq_of_abs_lt hQM).le hr.ne', div_neg_iff, mul_neg_iff]
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ Or.inr ⟨Or.inl ⟨sub_pos.mpr h1, sub_neg.mpr h2⟩, sq_pos_of_pos hr⟩⟩
  rintro (⟨-, hneg⟩ | ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩)
  · linarith [sq_nonneg r]
  · exact ⟨sub_pos.mp h1, sub_neg.mp h2⟩
  · linarith

/-- In the extremal case $|Q| = M$, the inner horizon equals $M$. -/
theorem rnInnerHorizon_extremal {M Q : ℝ} (hQM : |Q| = M) : rnInnerHorizon M Q = M := by
  have hsq : Q ^ 2 = M ^ 2 := by rw [← sq_abs Q, hQM]
  simp [hsq]

/-- In the extremal case $|Q| = M$, the outer horizon equals $M$. -/
theorem rnOuterHorizon_extremal {M Q : ℝ} (hQM : |Q| = M) : rnOuterHorizon M Q = M := by
  have hsq : Q ^ 2 = M ^ 2 := by rw [← sq_abs Q, hQM]
  simp [hsq]

/-- In the extremal case $|Q| = M$, $\lambda(r) = (1 - M / r)^2$ for $r \neq 0$. -/
theorem rnLambda_extremal {M Q r : ℝ} (hQM : |Q| = M) (hr : r ≠ 0) :
    rnLambda M Q r = (1 - M / r) ^ 2 := by
  have hsq : Q ^ 2 = M ^ 2 := by rw [← sq_abs Q, hQM]
  rw [rnLambda_apply, hsq]; field_simp; ring

/-- In the extremal case $|Q| = M$, $\lambda(r) \ge 0$ for all $r \neq 0$. -/
theorem rnLambda_extremal_nonneg {M Q r : ℝ} (hQM : |Q| = M) (hr : r ≠ 0) :
    0 ≤ rnLambda M Q r := by rw [rnLambda_extremal hQM hr]; exact sq_nonneg _

/-- In the extremal case $|Q| = M$, $r = M$ is the unique root of $\lambda(r) = 0$ on $r \neq 0$. -/
theorem rnLambda_extremal_eq_zero_iff {M Q r : ℝ} (hQM : |Q| = M) (hr : r ≠ 0) :
    rnLambda M Q r = 0 ↔ r = M := by
  rw [rnLambda_extremal hQM hr, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h ↦ by simpa [div_mul_cancel₀ _ hr] using congrArg (· * r) h,
    fun h ↦ by subst h; rw [div_self hr]⟩

/-- In the extremal case $|Q| = M$ with $M \neq 0$, $\lambda'(M) = 0$ (double root). -/
theorem deriv_rnLambda_extremal_at_horizon {M Q : ℝ} (hQM : |Q| = M) (hM : M ≠ 0) :
    deriv (rnLambda M Q) M = 0 := by
  have hsq : Q ^ 2 = M ^ 2 := by rw [← sq_abs Q, hQM]
  rw [deriv_rnLambda hM, hsq]; field_simp; ring

/-- In the naked singularity case $M^2 < Q^2$, $\lambda(r) > 0$ for all $r \neq 0$. -/
theorem rnLambda_naked_pos {M Q r : ℝ} (hQM : M ^ 2 < Q ^ 2) (hr : r ≠ 0) :
    0 < rnLambda M Q r := by
  rw [rnLambda_eq_div hr]; refine div_pos ?_ (sq_pos_of_ne_zero hr)
  have heq : r ^ 2 - 2 * M * r + Q ^ 2 = (r - M) ^ 2 + (Q ^ 2 - M ^ 2) := by ring
  linarith [sq_nonneg (r - M)]

/-- In the naked singularity case $M^2 < Q^2$, $\lambda(r) \neq 0$ for all $r \neq 0$. -/
theorem rnLambda_naked_ne_zero {M Q r : ℝ} (hQM : M ^ 2 < Q ^ 2) (hr : r ≠ 0) :
    rnLambda M Q r ≠ 0 := (rnLambda_naked_pos hQM hr).ne'

/-- In the naked singularity case $M^2 < Q^2$, the complex roots of $\lambda(z) = 0$ on
$z \neq 0$ are the non-real complex conjugate pair $M \pm i\sqrt{Q^2 - M^2}$. -/
theorem rnLambda_complex_roots_iff {M Q : ℝ} (hMQ : M ^ 2 < Q ^ 2) {z : ℂ} (hz : z ≠ 0) :
    (1 : ℂ) - 2 * (M : ℂ) / z + (Q : ℂ) ^ 2 / z ^ 2 = 0 ↔
      z = (M : ℂ) + Complex.I * ((Real.sqrt (Q ^ 2 - M ^ 2) : ℝ) : ℂ) ∨
      z = (M : ℂ) - Complex.I * ((Real.sqrt (Q ^ 2 - M ^ 2) : ℝ) : ℂ) := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have hsq : ((Real.sqrt (Q ^ 2 - M ^ 2) : ℝ) : ℂ) ^ 2 = (Q : ℂ) ^ 2 - (M : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (sub_pos.mpr hMQ).le
  have hfac : ((1 : ℂ) - 2 * (M : ℂ) / z + (Q : ℂ) ^ 2 / z ^ 2) * z ^ 2 =
      (z - ((M : ℂ) + Complex.I * ((Real.sqrt (Q ^ 2 - M ^ 2) : ℝ) : ℂ))) *
      (z - ((M : ℂ) - Complex.I * ((Real.sqrt (Q ^ 2 - M ^ 2) : ℝ) : ℂ))) := by
    have h1 : ((1 : ℂ) - 2 * (M : ℂ) / z + (Q : ℂ) ^ 2 / z ^ 2) * z ^ 2 =
        z ^ 2 - 2 * (M : ℂ) * z + (Q : ℂ) ^ 2 := by field_simp [hz]
    rw [h1]
    calc
      z ^ 2 - 2 * (M : ℂ) * z + (Q : ℂ) ^ 2
          = z ^ 2 - 2 * (M : ℂ) * z + (M : ℂ) ^ 2 + ((Q : ℂ) ^ 2 - (M : ℂ) ^ 2) := by ring
      _ = z ^ 2 - 2 * (M : ℂ) * z + (M : ℂ) ^ 2 -
            Complex.I ^ 2 * ((Real.sqrt (Q ^ 2 - M ^ 2) : ℝ) : ℂ) ^ 2 := by
          rw [hsq, Complex.I_sq]; ring
      _ = _ := by ring
  rw [← mul_eq_zero_iff_right hz2, hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Every complex root of $\lambda(z) = 0$ for $M^2 < Q^2$ ($z \neq 0$) satisfies
$\mathrm{Im}(z) \neq 0$, confirming no real roots exist. -/
theorem rnLambda_complex_root_im_ne_zero {M Q : ℝ} (hMQ : M ^ 2 < Q ^ 2) {z : ℂ} (hz : z ≠ 0)
    (hroot : (1 : ℂ) - 2 * (M : ℂ) / z + (Q : ℂ) ^ 2 / z ^ 2 = 0) : z.im ≠ 0 := by
  have hpos : Real.sqrt (Q ^ 2 - M ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hMQ)).ne'
  rcases (rnLambda_complex_roots_iff hMQ hz).mp hroot with rfl | rfl <;>
    simp [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, hpos]

/-- Every complex root of $\lambda(z) = 0$ for $M^2 < Q^2$ ($z \neq 0$) has real part
$\mathrm{Re}(z) = M$. -/
theorem rnLambda_complex_root_re_eq {M Q : ℝ} (hMQ : M ^ 2 < Q ^ 2) {z : ℂ} (hz : z ≠ 0)
    (hroot : (1 : ℂ) - 2 * (M : ℂ) / z + (Q : ℂ) ^ 2 / z ^ 2 = 0) : z.re = M := by
  rcases (rnLambda_complex_roots_iff hMQ hz).mp hroot with rfl | rfl <;>
    simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]

/-- Every complex root of $\lambda(z) = 0$ for $M^2 < Q^2$ ($z \neq 0$) with $M \neq 0$ has
nonzero real part $\mathrm{Re}(z) \neq 0$. -/
theorem rnLambda_complex_root_re_ne_zero {M Q : ℝ} (hMQ : M ^ 2 < Q ^ 2) (hM : M ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (hroot : (1 : ℂ) - 2 * (M : ℂ) / z + (Q : ℂ) ^ 2 / z ^ 2 = 0) :
    z.re ≠ 0 := by
  rw [rnLambda_complex_root_re_eq hMQ hz hroot]; exact hM

/-! ### 2. 4D Lorentzian Reissner–Nordström Spacetime Metric -/

/-- The coordinate domain `0 < r`, `0 < λ(r)`, `0 < θ < π` in `EuclideanSpace ℝ (Fin 4)` with
coordinates `(t, r, θ, φ)` at indices `0, 1, 2, 3`. -/
def rnExteriorDomain (M Q : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x | 0 < x 1 ∧ 0 < rnLambda M Q (x 1) ∧ 0 < x 2 ∧ x 2 < Real.pi}
  is_open' := by
    rw [isOpen_iff_mem_nhds]; rintro x ⟨hx1, hlam, hx2, hx2pi⟩
    have hp1 : Continuous (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    have hp2 : Continuous (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ rnLambda M Q (y 1)) x :=
      ContinuousAt.comp (g := rnLambda M Q) (contDiffAt_rnLambda (n := 1) hx1.ne').continuousAt
        hp1.continuousAt
    filter_upwards [hp1.continuousAt.eventually (Ioi_mem_nhds hx1),
      hc.eventually (Ioi_mem_nhds hlam), hp2.continuousAt.eventually (Ioo_mem_nhds hx2 hx2pi)]
      with y hy1 hylam hy2
    exact ⟨hy1, hylam, hy2.1, hy2.2⟩

/-- Set-level unfolding of `rnExteriorDomain`. -/
theorem rnExteriorDomain_def (M Q : ℝ) :
    (rnExteriorDomain M Q : Set (EuclideanSpace ℝ (Fin 4))) =
      {x | 0 < x 1 ∧ 0 < rnLambda M Q (x 1) ∧ 0 < x 2 ∧ x 2 < Real.pi} := by rfl

/-- Membership characterization for `rnExteriorDomain`. -/
@[simp, grind =]
theorem mem_rnExteriorDomain_iff (M Q : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ rnExteriorDomain M Q ↔ 0 < x 1 ∧ 0 < rnLambda M Q (x 1) ∧ 0 < x 2 ∧ x 2 < Real.pi := by
  rfl

/-- The Reissner–Nordström continuous bilinear metric form on `EuclideanSpace ℝ (Fin 4)`:
$g_x = -\lambda(r)\,dt^2 + \lambda(r)^{-1}\,dr^2 + r^2\,d\theta^2 + r^2\sin^2\theta\,d\phi^2$. -/
def rnMetricBilin (M Q : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (-rnLambda M Q (x 1)) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))) +
    (rnLambda M Q (x 1))⁻¹ • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) +
    (x 1 ^ 2) • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))) +
    (x 1 ^ 2 * Real.sin (x 2) ^ 2) • ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)))

/-- Function-level unfolding of `rnMetricBilin`. -/
theorem rnMetricBilin_def (M Q : ℝ) :
    rnMetricBilin M Q = fun x ↦
      (-rnLambda M Q (x 1)) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4))) +
        (rnLambda M Q (x 1))⁻¹ • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4))) +
        (x 1 ^ 2) • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))) +
        (x 1 ^ 2 * Real.sin (x 2) ^ 2) • ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))) := by rfl

/-- Pointwise evaluation of `rnMetricBilin`. -/
@[simp, grind =]
theorem rnMetricBilin_apply (M Q : ℝ) (x v w : EuclideanSpace ℝ (Fin 4)) :
    rnMetricBilin M Q x v w =
      -rnLambda M Q (x 1) * v 0 * w 0 + (rnLambda M Q (x 1))⁻¹ * v 1 * w 1 +
        x 1 ^ 2 * v 2 * w 2 + x 1 ^ 2 * Real.sin (x 2) ^ 2 * v 3 * w 3 := by
  simp only [rnMetricBilin, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]; ring

private theorem contDiffAt_rnMetricBilin {M Q : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ rnExteriorDomain M Q) : ContDiffAt ℝ ∞ (rnMetricBilin M Q) x := by
  rcases (mem_rnExteriorDomain_iff M Q x).mp hx with ⟨hx1, hlam, -, -⟩
  have hp1 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt
  have hp2 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffAt
  have hc := ContDiffAt.comp (g := rnLambda M Q) x (contDiffAt_rnLambda hx1.ne') hp1
  have hs := ContDiffAt.comp (g := Real.sin) x Real.contDiff_sin.contDiffAt hp2
  rw [rnMetricBilin_def]
  exact (((hc.neg.smul contDiffAt_const).add ((hc.inv hlam.ne').smul contDiffAt_const)).add
    ((hp1.pow 2).smul contDiffAt_const)).add
    (((hp1.pow 2).mul (hs.pow 2)).smul contDiffAt_const)

private theorem rnMetricBilin_symm (M Q : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (rnMetricBilin M Q x).toBilinForm.IsSymm :=
  ⟨fun v w ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, rnMetricBilin_apply]; ring⟩

private theorem rnMetricBilin_nondegenerate {M Q : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ rnExteriorDomain M Q) : (rnMetricBilin M Q x).toBilinForm.Nondegenerate := by
  rcases (mem_rnExteriorDomain_iff M Q x).mp hx with ⟨hx1, hlam, hx2, hx2pi⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx2 hx2pi
  have hleft : ∀ v : EuclideanSpace ℝ (Fin 4),
      (∀ w, (rnMetricBilin M Q x).toBilinForm v w = 0) → v = 0 := fun v hv ↦ by
    ext i; have hvi := hv (EuclideanSpace.single i 1)
    simp only [ContinuousLinearMap.toBilinForm_apply, rnMetricBilin_apply,
      PiLp.single_apply] at hvi
    fin_cases i
    · exact (mul_eq_zero.mp (by simpa using hvi)).resolve_left (neg_ne_zero.mpr hlam.ne')
    · exact (mul_eq_zero.mp (by simpa using hvi)).resolve_left (inv_ne_zero hlam.ne')
    · exact (mul_eq_zero.mp (by simpa using hvi)).resolve_left (pow_ne_zero 2 hx1.ne')
    · exact (mul_eq_zero.mp (by simpa using hvi)).resolve_left
        (mul_ne_zero (pow_ne_zero 2 hx1.ne') (pow_ne_zero 2 hsin.ne'))
  exact ⟨hleft, fun v hv ↦ hleft v fun w ↦ (rnMetricBilin_symm M Q x).eq v w ▸ hv w⟩

private def rnMetricSection (M Q : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4));
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ,
      fun x : rnExteriorDomain M Q ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ⟯ where
  toFun := TauCeti.Manifold.restrictOpenTangentSpaceBilinear
    (fun y : EuclideanSpace ℝ (Fin 4) ↦
      (rnMetricBilin M Q y :
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ))
    (rnExteriorDomain M Q)
  contMDiff_toFun := fun x₀ ↦ by
    refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear <|
      (contMDiffAt_section_iff (x₀ : EuclideanSpace ℝ (Fin 4))).2 <|
        (contDiffAt_rnMetricBilin x₀.2).contMDiffAt.congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun y ↦ ContinuousLinearMap.ext fun v ↦
            ContinuousLinearMap.ext fun w ↦ by
      let E4 := EuclideanSpace ℝ (Fin 4)
      let b : TangentSpace 𝓘(ℝ, E4) y →L[ℝ] TangentSpace 𝓘(ℝ, E4) y →L[ℝ] ℝ :=
        rnMetricBilin M Q y
      change ((trivializationAt (E4 →L[ℝ] E4 →L[ℝ] ℝ)
        (fun z ↦ TangentSpace 𝓘(ℝ, E4) z →L[ℝ] TangentSpace 𝓘(ℝ, E4) z →L[ℝ] ℝ)
        (x₀ : E4)) ⟨y, b⟩).2 v w = rnMetricBilin M Q y v w
      simp only [hom_trivializationAt_apply]
      rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
      simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
        LinearMap.id_apply]
      have hsymm (u : E4) :
          (trivializationAt E4 (TangentSpace 𝓘(ℝ, E4)) (x₀ : E4)).symm y u = u := by
        have h := (trivializationAt E4 (TangentSpace 𝓘(ℝ, E4)) (x₀ : E4)).symm_apply_apply_mk
          (by simp : y ∈ (trivializationAt E4 (TangentSpace 𝓘(ℝ, E4)) (x₀ : E4)).baseSet)
          (u : TangentSpace 𝓘(ℝ, E4) y)
        rwa [trivializationAt_model_space_apply] at h
      rw [hsymm v, hsymm w]; rfl

private theorem rnMetricSection_apply (M Q : ℝ) (x : rnExteriorDomain M Q)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    rnMetricSection M Q x v w =
      rnMetricBilin M Q x.1
        (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v))
        (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x w)) :=
  TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply _ (rnExteriorDomain M Q) x v w

/-- The smooth nondegenerate Reissner–Nordström Lorentzian metric on `rnExteriorDomain M Q`. -/
def rnLorentzianMetric (M Q : ℝ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := rnExteriorDomain M Q) where
  toContMDiffSection := rnMetricSection M Q
  symm x := ⟨fun v w ↦ by
    change rnMetricSection M Q x v w = rnMetricSection M Q x w v
    rw [rnMetricSection_apply, rnMetricSection_apply]; exact (rnMetricBilin_symm M Q x.1).eq _ _⟩
  nondegenerate x := by
    have hnd := rnMetricBilin_nondegenerate x.2
    have hleft : ∀ v, (∀ w, (rnMetricSection M Q x).toBilinForm v w = 0) → v = 0 := fun v hv ↦ by
      apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        x).injective
      apply (NormedSpace.fromTangentSpace x.1).injective; rw [map_zero, map_zero]
      refine hnd.1 _ fun w ↦ ?_
      have hw := hv ((TauCeti.Manifold.tangentSpaceOpenEquiv x).symm
        ((NormedSpace.fromTangentSpace x.1).symm w))
      change rnMetricSection M Q x v _ = 0 at hw
      rwa [rnMetricSection_apply, (TauCeti.Manifold.tangentSpaceOpenEquiv x).apply_symm_apply,
        (NormedSpace.fromTangentSpace x.1).apply_symm_apply] at hw
    refine ⟨hleft, fun v hv ↦ hleft v fun w ↦ ?_⟩
    change rnMetricSection M Q x v w = 0; rw [rnMetricSection_apply]
    change (rnMetricBilin M Q x.1).toBilinForm _ _ = 0; rw [(rnMetricBilin_symm M Q x.1).eq]
    change rnMetricBilin M Q x.1 _ _ = 0; rw [← rnMetricSection_apply]; exact hv w

/-- Pointwise evaluation of `rnLorentzianMetric`. -/
@[simp, grind =]
theorem rnLorentzianMetric_apply (M Q : ℝ) (x : rnExteriorDomain M Q)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    rnLorentzianMetric M Q x v w =
      -rnLambda M Q (x.1 1) *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 v 0 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 w 0 +
        (rnLambda M Q (x.1 1))⁻¹ *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 v 1 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 w 1 +
        x.1 1 ^ 2 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 v 2 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 w 2 +
        x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 v 3 *
          NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 w 3 := by
  change rnMetricSection M Q x v w = _
  rw [rnMetricSection_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, rnMetricBilin_apply]

/-- `rnLorentzianMetric M Q` is a 4D Lorentzian metric of signature `(3, 1)` on
`rnExteriorDomain M Q`. -/
theorem rnLorentzianMetric_isLorentzian (M Q : ℝ) :
    TauCeti.Manifold.IsLorentzianMetric 3 (rnLorentzianMetric M Q) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]; intro x
  rcases (mem_rnExteriorDomain_iff M Q x.1).mp x.2 with ⟨hx1, hlam, hx2, hx2pi⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx2 hx2pi
  let w : Fin 4 → ℝ := ![-rnLambda M Q (x.1 1), (rnLambda M Q (x.1 1))⁻¹, x.1 1 ^ 2,
    x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2]
  let equiv : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      x).toLinearEquiv.trans ((NormedSpace.fromTangentSpace x.1).toLinearEquiv.trans
        (EuclideanSpace.equiv (Fin 4) ℝ).toLinearEquiv)
  let e : ((rnLorentzianMetric M Q x).toBilinForm.toQuadraticMap).IsometryEquiv
      (QuadraticMap.weightedSumSquares ℝ w) :=
    { toLinearEquiv := equiv
      map_app' := fun v ↦ by
        rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
        simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          rnLorentzianMetric_apply, smul_eq_mul, w, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        change -rnLambda M Q (x.1 1) * (equiv v 0 * equiv v 0) +
            (rnLambda M Q (x.1 1))⁻¹ * (equiv v 1 * equiv v 1) +
            x.1 1 ^ 2 * (equiv v 2 * equiv v 2) +
            x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 * (equiv v 3 * equiv v 3) = _
        have hcomp (i : Fin 4) : equiv v i = NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 v i := by
          change NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v) i =
            _
          rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
        simp only [hcomp]; ring }
  have hpos_set : {i : Fin 4 | 0 < w i} = {1, 2, 3} := by
    ext i; fin_cases i
    · exact iff_of_false (not_lt.mpr (neg_nonpos.mpr hlam.le)) (by decide)
    · exact iff_of_true (inv_pos.mpr hlam) (by decide)
    · exact iff_of_true (sq_pos_of_pos hx1) (by decide)
    · exact iff_of_true (mul_pos (sq_pos_of_pos hx1) (sq_pos_of_pos hsin)) (by decide)
  have hneg_set : {i : Fin 4 | w i < 0} = {0} := by
    ext i; fin_cases i
    · exact iff_of_true (neg_lt_zero.mpr hlam) (by decide)
    · exact iff_of_false (not_lt.mpr (inv_pos.mpr hlam).le) (by decide)
    · exact iff_of_false (not_lt.mpr (sq_pos_of_pos hx1).le) (by decide)
    · exact iff_of_false (not_lt.mpr (mul_pos (sq_pos_of_pos hx1) (sq_pos_of_pos hsin)).le)
        (by decide)
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticForm.sigPos_weightedSumSquares, hpos_set,
      Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_weightedSumSquares, hneg_set,
      Set.ncard_singleton]

/-- The `μ`-th coordinate basis vector field $\partial_\mu$ on `rnExteriorDomain M Q`. -/
def rnCoordVector (M Q : ℝ) (μ : Fin 4) (x : rnExteriorDomain M Q) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).symm
    ((NormedSpace.fromTangentSpace x.1).symm (EuclideanSpace.single μ (1 : ℝ)))

/-- Coordinate evaluation of `rnCoordVector`. -/
@[simp, grind =]
theorem rnCoordVector_apply (M Q : ℝ) (μ : Fin 4) (x : rnExteriorDomain M Q) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 (rnCoordVector M Q μ x) =
      EuclideanSpace.single μ (1 : ℝ) := by
  rw [← TauCeti.Manifold.tangentSpaceOpenEquiv_apply (x := x) (v := rnCoordVector M Q μ x),
    rnCoordVector, (TauCeti.Manifold.tangentSpaceOpenEquiv
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).apply_symm_apply,
    (NormedSpace.fromTangentSpace x.1).apply_symm_apply]

/-- Smoothness of the coordinate vector field `rnCoordVector M Q μ`. -/
theorem contMDiff_rnCoordVector (M Q : ℝ) (μ : Fin 4) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).tangent ∞
      (fun x : rnExteriorDomain M Q ↦
        (⟨x, rnCoordVector M Q μ x⟩ :
          TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (rnExteriorDomain M Q))) := by
  let v₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single μ (1 : ℝ)
  have hinv : ∀ x : rnExteriorDomain M Q,
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : rnExteriorDomain M Q → EuclideanSpace ℝ (Fin 4)) x).IsInvertible :=
    fun x ↦ ⟨TauCeti.Manifold.tangentSpaceOpenEquiv x, by rw [TauCeti.Manifold.mfderiv_subtype_val]⟩
  have heq : rnCoordVector M Q μ = VectorField.mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : rnExteriorDomain M Q → EuclideanSpace ℝ (Fin 4))
      (TauCeti.constVectorField v₀) := by
    funext x
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      x).injective
    rw [rnCoordVector, (TauCeti.Manifold.tangentSpaceOpenEquiv
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x).apply_symm_apply]
    have hm := (hinv x).self_apply_inverse (TauCeti.constVectorField v₀ x.1)
    nth_rw 1 [TauCeti.Manifold.mfderiv_subtype_val] at hm
    rw [TauCeti.constVectorField_apply] at hm
    rw [VectorField.mpullback_apply, TauCeti.constVectorField_apply]; exact hm.symm
  rw [heq]
  exact (TauCeti.contMDiff_constVectorField v₀).mpullback_vectorField
    contMDiff_subtype_val hinv le_rfl

/-- Future time orientation on `rnExteriorDomain M Q` given by $\partial_t = e_0$. -/
def rnTimeOrientation (M Q : ℝ) :
    TauCeti.Manifold.TimeOrientation (rnLorentzianMetric M Q) where
  timeField := ⟨rnCoordVector M Q 0, contMDiff_rnCoordVector M Q 0⟩
  timelike x := by
    have hlam := ((mem_rnExteriorDomain_iff M Q x.1).mp x.2).2.1
    change rnLorentzianMetric M Q x (rnCoordVector M Q 0 x) (rnCoordVector M Q 0 x) < 0
    rw [rnLorentzianMetric_apply]
    have h0 : ∀ i : Fin 4, NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1
        (rnCoordVector M Q 0 x) i = (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) i :=
      fun i ↦ congrArg (· i) (rnCoordVector_apply M Q 0 x)
    simp only [h0, PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one,
      mul_zero, add_zero]
    linarith

/-- Pointwise evaluation of `rnTimeOrientation` in the ambient coordinates. -/
@[simp, grind =]
theorem rnTimeOrientation_apply (M Q : ℝ) (x : rnExteriorDomain M Q) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 (rnTimeOrientation M Q x) =
      EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1 (rnCoordVector M Q 0 x) = _
  rw [rnCoordVector_apply]

/-- Non-vacuity witness at $M = 2, Q = 1, r = 4 > r_+, \theta = \pi / 2$. -/
theorem rnLorentzianMetric_nonvacuity_witness :
    ∃ p : rnExteriorDomain 2 1,
      p.1 = !₂[0, 4, Real.pi / 2, 0] ∧ rnLambda 2 1 4 = 1 / 16 ∧
      (rnLorentzianMetric 2 1).signature p = (3, 1) ∧
      TauCeti.Manifold.IsFutureTimelikeVector (rnTimeOrientation 2 1) p
        (rnCoordVector 2 1 0 p) ∧
      TauCeti.Manifold.IsSpacelikeVector (rnLorentzianMetric 2 1) p
        (rnCoordVector 2 1 1 p) := by
  let x₀ : EuclideanSpace ℝ (Fin 4) := !₂[0, 4, Real.pi / 2, 0]
  have hlam : rnLambda 2 1 4 = 1 / 16 := by rw [rnLambda_apply]; norm_num
  have hx0_lam : 0 < rnLambda 2 1 (x₀ 1) := by
    have : x₀ 1 = 4 := by simp [x₀]
    rw [this, hlam]; norm_num
  let p : rnExteriorDomain 2 1 := ⟨x₀, (mem_rnExteriorDomain_iff 2 1 x₀).mpr
    ⟨by simp [x₀], hx0_lam, by simp [x₀, Real.pi_pos], by simp [x₀, half_lt_self Real.pi_pos]⟩⟩
  refine ⟨p, rfl, hlam,
    (TauCeti.Manifold.isLorentzianMetric_iff 3 _).mp (rnLorentzianMetric_isLorentzian 2 1) p,
    (rnTimeOrientation 2 1).isFutureTimelikeVector_self p, ?_⟩
  rw [TauCeti.Manifold.isSpacelikeVector_iff, rnLorentzianMetric_apply, rnCoordVector_apply]
  have hx1_eq : p.1 1 = 4 := by simp [p, x₀]
  simp only [PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add, hx1_eq, hlam]; norm_num

/-! ### 3. Tetrad `(z4)` and Spin-Connection Identities `(z3)` / `(z5)` -/

/-- Minkowski diagonal signature weights $\eta = (-1, 1, 1, 1)$. -/
def minkowskiSign : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- Function-level unfolding of `minkowskiSign`. -/
theorem minkowskiSign_def : minkowskiSign = ![-1, 1, 1, 1] := by rfl

/-- Pointwise evaluation of `minkowskiSign`. -/
@[simp, grind =]
theorem minkowskiSign_apply (a : Fin 4) : minkowskiSign a = (![-1, 1, 1, 1] : Fin 4 → ℝ) a := by
  rfl

/-- Diagonal tetrad $e^{(a)}_\mu = \mathrm{diag}(\sqrt{\lambda(r)}, \lambda(r)^{-1/2}, r,
r\sin\theta)$ from `(z4)`. -/
def rnTetrad (M Q r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal
  ![Real.sqrt (rnLambda M Q r), (Real.sqrt (rnLambda M Q r))⁻¹, r, r * Real.sin θ]

/-- Function-level unfolding of `rnTetrad`. -/
theorem rnTetrad_def : rnTetrad = fun M Q r θ ↦ Matrix.diagonal
    ![Real.sqrt (rnLambda M Q r), (Real.sqrt (rnLambda M Q r))⁻¹, r, r * Real.sin θ] := by rfl

/-- Pointwise evaluation of `rnTetrad`. -/
@[simp, grind =]
theorem rnTetrad_apply (M Q r θ : ℝ) (a μ : Fin 4) : rnTetrad M Q r θ a μ = Matrix.diagonal
    ![Real.sqrt (rnLambda M Q r), (Real.sqrt (rnLambda M Q r))⁻¹, r, r * Real.sin θ] a μ := by
  rfl

/-- Inverse tetrad $e_{(a)}^\mu = \mathrm{diag}(\lambda(r)^{-1/2}, \sqrt{\lambda(r)}, r^{-1},
(r\sin\theta)^{-1})$. -/
def rnTetradInv (M Q r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal
  ![(Real.sqrt (rnLambda M Q r))⁻¹, Real.sqrt (rnLambda M Q r), r⁻¹, (r * Real.sin θ)⁻¹]

/-- Function-level unfolding of `rnTetradInv`. -/
theorem rnTetradInv_def : rnTetradInv = fun M Q r θ ↦ Matrix.diagonal
    ![(Real.sqrt (rnLambda M Q r))⁻¹, Real.sqrt (rnLambda M Q r), r⁻¹, (r * Real.sin θ)⁻¹] := by
  rfl

/-- Pointwise evaluation of `rnTetradInv`. -/
@[simp, grind =]
theorem rnTetradInv_apply (M Q r θ : ℝ) (μ a : Fin 4) : rnTetradInv M Q r θ μ a = Matrix.diagonal
    ![(Real.sqrt (rnLambda M Q r))⁻¹, Real.sqrt (rnLambda M Q r), r⁻¹,
      (r * Real.sin θ)⁻¹] μ a := by rfl

/-- Left/right inverse identity `e * e⁻¹ = 1` for `0 < λ(r)`, `r ≠ 0`, `sin θ ≠ 0`. -/
theorem rnTetrad_mul_rnTetradInv {M Q r θ : ℝ} (hlam : 0 < rnLambda M Q r)
    (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) : rnTetrad M Q r θ * rnTetradInv M Q r θ = 1 := by
  have hsqrt : Real.sqrt (rnLambda M Q r) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [rnTetrad_def, rnTetradInv_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; ext i; fin_cases i
  · exact mul_inv_cancel₀ hsqrt
  · exact inv_mul_cancel₀ hsqrt
  · exact mul_inv_cancel₀ hr
  · exact mul_inv_cancel₀ (mul_ne_zero hr hsin)

/-- Frame identity $g_{\mu\nu} = \sum_a \eta_a e^{(a)}_\mu e^{(a)}_\nu$ from `(z4)`. -/
theorem rnMetricBilin_eq_sum_tetrad {M Q : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hlam : 0 ≤ rnLambda M Q (x 1)) (μ ν : Fin 4) :
    rnMetricBilin M Q x (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) =
      ∑ a : Fin 4, minkowskiSign a * rnTetrad M Q (x 1) (x 2) a μ *
        rnTetrad M Q (x 1) (x 2) a ν := by
  have hsqrt := Real.mul_self_sqrt hlam
  have hinv : (Real.sqrt (rnLambda M Q (x 1)))⁻¹ * (Real.sqrt (rnLambda M Q (x 1)))⁻¹ =
      (rnLambda M Q (x 1))⁻¹ := by rw [← mul_inv, hsqrt]
  rw [rnMetricBilin_apply]
  fin_cases μ <;> fin_cases ν <;>
    simp [-rnLambda_apply, minkowskiSign_apply, rnTetrad_apply, Matrix.diagonal_apply]
  · linarith [hsqrt]
  · linarith [hinv]
  · ring
  · ring

/-- Intrinsic manifold version of the tetrad frame identity on `rnExteriorDomain M Q`. -/
theorem rnLorentzianMetric_basis_eq_sum_tetrad {M Q : ℝ} (x : rnExteriorDomain M Q)
    (μ ν : Fin 4) :
    rnLorentzianMetric M Q x (rnCoordVector M Q μ x) (rnCoordVector M Q ν x) =
      ∑ a : Fin 4, minkowskiSign a * rnTetrad M Q (x.1 1) (x.1 2) a μ *
        rnTetrad M Q (x.1 1) (x.1 2) a ν := by
  have hlam : 0 ≤ rnLambda M Q (x.1 1) := ((mem_rnExteriorDomain_iff M Q x.1).mp x.2).2.1.le
  rw [← rnMetricBilin_eq_sum_tetrad hlam μ ν, rnMetricBilin_apply, rnLorentzianMetric_apply,
    rnCoordVector_apply, rnCoordVector_apply]

private theorem hasDerivAt_rnRadialWeight {M Q r : ℝ} (hr : r ≠ 0)
    (hlam : 0 < rnLambda M Q r) :
    HasDerivAt (fun s ↦ (rnLambda M Q s) ^ (1 / 4 : ℝ) * s)
      (deriv (rnLambda M Q) r * (1 / 4 : ℝ) * (rnLambda M Q r) ^ ((1 / 4 : ℝ) - 1) * r +
        (rnLambda M Q r) ^ (1 / 4 : ℝ) * 1) r := by
  have hd_lam : HasDerivAt (rnLambda M Q) (deriv (rnLambda M Q) r) r := by
    rw [deriv_rnLambda hr]; exact hasDerivAt_rnLambda hr
  exact (hd_lam.rpow_const (Or.inl hlam.ne')).mul (hasDerivAt_id r)

/-- Radial spin-connection logarithmic derivative identity from `(z5)`–`(z6)`:
$\frac{\lambda'(r)}{4\lambda(r)} + \frac{1}{r} =
\frac{\frac{d}{dr}\left(\lambda(r)^{1/4} r\right)}{\lambda(r)^{1/4} r}$. -/
theorem radial_spinConnection_logDeriv_eq {M Q r : ℝ} (hr : r ≠ 0) (hlam : 0 < rnLambda M Q r) :
    deriv (rnLambda M Q) r / (4 * rnLambda M Q r) + 1 / r =
      deriv (fun s ↦ (rnLambda M Q s) ^ (1 / 4 : ℝ) * s) r /
        ((rnLambda M Q r) ^ (1 / 4 : ℝ) * r) := by
  rw [(hasDerivAt_rnRadialWeight hr hlam).deriv, Real.rpow_sub hlam, Real.rpow_one]
  have hpow_ne : (rnLambda M Q r) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  field_simp [hlam.ne', hpow_ne, hr]

/-- Angular spin-connection logarithmic derivative identity from `(z5)`–`(z6)` for
$\theta \in (0, \pi)$:
$\frac{\cos\theta}{2\sin\theta} = \frac{\frac{d}{d\theta}\sqrt{\sin\theta}}{\sqrt{\sin\theta}}$. -/
theorem angular_spinConnection_logDeriv_eq {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    Real.cos θ / (2 * Real.sin θ) =
      deriv (fun α ↦ Real.sqrt (Real.sin α)) θ / Real.sqrt (Real.sin θ) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [((Real.hasDerivAt_sin θ).sqrt hsin.ne').deriv, div_div, mul_assoc,
    Real.mul_self_sqrt hsin.le]

/-- Radial rescaling cancellation from `(z5)` to `(z6)` for $\psi = f / (\lambda^{1/4} r)$. -/
theorem deriv_div_rnRadialWeight_add {M Q r : ℝ} {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' r) (hr : r ≠ 0) (hlam : 0 < rnLambda M Q r) :
    deriv (fun s ↦ f s / ((rnLambda M Q s) ^ (1 / 4 : ℝ) * s)) r +
        (1 / r + deriv (rnLambda M Q) r / (4 * rnLambda M Q r)) *
          (f r / ((rnLambda M Q r) ^ (1 / 4 : ℝ) * r)) =
      f' / ((rnLambda M Q r) ^ (1 / 4 : ℝ) * r) := by
  have hw_pos : 0 < (rnLambda M Q r) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlam _
  have hw_ne := mul_ne_zero hw_pos.ne' hr
  have hd : HasDerivAt (fun s ↦ f s / ((rnLambda M Q s) ^ (1 / 4 : ℝ) * s)) _ r :=
    hf.div (hasDerivAt_rnRadialWeight hr hlam) hw_ne
  rw [hd.deriv, Real.rpow_sub hlam, Real.rpow_one]
  field_simp [hlam.ne', hw_pos.ne', hr]; ring

end Papers.arxiv_2107_09503

end
