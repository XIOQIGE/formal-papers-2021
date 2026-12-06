module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bochkov, R. Romanov, "On zeroes and
   poles of Helson zeta functions", arXiv:2106.15949, https://arxiv.org/abs/2106.15949, DOI:
   https://doi.org/10.1016/j.jfa.2022.109398. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15949.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Logarithmic-Derivative Integration to Prescribed Zeros and Poles

This module integrates a meromorphic logarithmic derivative $g$ on $\Re s > \alpha$ whose
singularities in $\Re s > \alpha$ are simple poles in $Z \cup P \subset \{\alpha < \Re s < 1\}$
with integer residues $+m_Z(s)$ on $Z$ and $-m_P(s)$ on $P$, and which coincides with
$\zeta' / \zeta$ on $\Re s > 1$, to produce a meromorphic continuation $F$ of $\zeta$ in normal
form on $\Re s > \alpha$ with `HasPrescribedZerosAndPoles α F Z P mZ mP`.

The construction uses only standard Lean axioms. It exhausts $\Re s > \alpha$ by open horizontal
half-strips $R_n = \{w : a_n < \Re w, |\Im w| < b_n\}$, subtracts the finitely many principal
parts in $R_n$, integrates the regularized analytic function along axis-aligned segments via
Cauchy--Goursat on rectangles, exponentiates and restores the rational divisor factors, and
patches the local continuations via the identity theorem.

## Main declarations

- `Papers.arxiv_2106_15949.exists_meromorphic_primitive_of_logDeriv`

## Source correspondence

- `main.tex` (`arXiv:2106.15949`), lines 75--78:
  reduction of the zero/pole prescription problem for Helson zeta functions to constructing a
  meromorphic logarithmic derivative $\tilde{g}$ with the required simple poles and integer
  residues.

## Formalization notes

None.
-/

public section

open Filter Set Topology
open scoped Complex intervalIntegral

namespace Papers.arxiv_2106_15949

section HalfStripPrimitive

/-- Open horizontal half-strip $\{w \in \mathbb{C} : a < \Re w \text{ and } |\Im w| < b\}$. -/
private def halfStrip (a b : ℝ) : Set ℂ :=
  Ioi a ×ℂ Ioo (-b) b

private lemma mem_halfStrip_iff {a b : ℝ} {w : ℂ} :
    w ∈ halfStrip a b ↔ a < w.re ∧ |w.im| < b := by
  simp only [halfStrip, Complex.mem_reProdIm, mem_Ioi, mem_Ioo, abs_lt]

private lemma isOpen_halfStrip (a b : ℝ) : IsOpen (halfStrip a b) :=
  isOpen_Ioi.reProdIm isOpen_Ioo

private lemma convex_halfStrip (a b : ℝ) : Convex ℝ (halfStrip a b) := by
  intro x hx y hy c d hc hd hcd
  rw [mem_halfStrip_iff] at hx hy ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hc with rfl | hc'
    · have hd1 : d = 1 := by linarith
      simp [hd1, hy.1]
    · have h1 : c * a < c * x.re := mul_lt_mul_of_pos_left hx.1 hc'
      have h2 : d * a ≤ d * y.re := mul_le_mul_of_nonneg_left hy.1.le hd
      linarith [show c * a + d * a = a by linear_combination a * hcd]
  · calc
      |c * x.im + d * y.im| ≤ |c * x.im| + |d * y.im| := abs_add_le _ _
      _ = c * |x.im| + d * |y.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
      _ < b := by
        rcases eq_or_lt_of_le hc with rfl | hc'
        · have hd1 : d = 1 := by linarith
          simp [hd1, hy.2]
        · have h1 : c * |x.im| < c * b := mul_lt_mul_of_pos_left hx.2 hc'
          have h2 : d * |y.im| ≤ d * b := mul_le_mul_of_nonneg_left hy.2.le hd
          linarith [show c * b + d * b = b by linear_combination b * hcd]

private lemma two_mem_halfStrip {a b : ℝ} (ha : a < 2) (hb : 0 < b) :
    (2 : ℂ) ∈ halfStrip a b := by
  rw [mem_halfStrip_iff]; simp [ha, hb]

private lemma halfStrip_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    halfStrip a₁ b₁ ⊆ halfStrip a₂ b₂ := fun _ hw ↦ by
  rw [mem_halfStrip_iff] at hw ⊢
  exact ⟨lt_of_le_of_lt ha hw.1, lt_of_lt_of_le hw.2 hb⟩

private lemma uIcc_reProdIm_subset_halfStrip {a b : ℝ} {z w : ℂ}
    (hz : z ∈ halfStrip a b) (hw : w ∈ halfStrip a b) :
    uIcc z.re w.re ×ℂ uIcc z.im w.im ⊆ halfStrip a b := by
  rw [mem_halfStrip_iff] at hz hw
  intro u hu
  rw [Complex.mem_reProdIm] at hu
  rw [mem_halfStrip_iff, abs_lt]
  rw [abs_lt] at hz hw
  exact ⟨lt_of_lt_of_le (lt_min hz.1 hw.1) hu.1.1,
    lt_of_lt_of_le (lt_min hz.2.1 hw.2.1) hu.2.1,
    lt_of_le_of_lt hu.2.2 (max_lt hz.2.2 hw.2.2)⟩

/-- Explicit holomorphic primitive of `h` on a horizontal half-strip containing `2`, normalized
to vanish at `2`. -/
private noncomputable def halfStripPrimitive (h : ℂ → ℂ) (w : ℂ) : ℂ :=
  (∫ x : ℝ in (2 : ℝ)..w.re, h (x : ℂ)) +
    Complex.I * ∫ y : ℝ in (0 : ℝ)..w.im, h ((w.re : ℂ) + (y : ℂ) * Complex.I)

private lemma halfStripPrimitive_two (h : ℂ → ℂ) : halfStripPrimitive h 2 = 0 := by
  simp [halfStripPrimitive]

private lemma continuousOn_horiz_seg {a b : ℝ} {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (halfStrip a b)) {x₁ x₂ y : ℝ}
    (hx₁ : a < x₁) (hx₂ : a < x₂) (hy : |y| < b) :
    ContinuousOn (fun x : ℝ ↦ h ((x : ℂ) + (y : ℂ) * Complex.I)) (uIcc x₁ x₂) := by
  refine hh.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn ?_
  intro x hx
  rw [mem_halfStrip_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
    Complex.mul_im]
  exact ⟨lt_of_lt_of_le (lt_min hx₁ hx₂) hx.1, hy⟩

private lemma continuousOn_vert_seg {a b : ℝ} {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (halfStrip a b)) {x y₁ y₂ : ℝ}
    (hx : a < x) (hy₁ : |y₁| < b) (hy₂ : |y₂| < b) :
    ContinuousOn (fun y : ℝ ↦ h ((x : ℂ) + (y : ℂ) * Complex.I)) (uIcc y₁ y₂) := by
  have hmap : Continuous (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  refine hh.continuousOn.comp hmap.continuousOn fun y hy ↦ ?_
  rw [mem_halfStrip_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
    Complex.mul_im]
  rw [abs_lt] at hy₁ hy₂ ⊢
  exact ⟨hx, lt_of_lt_of_le (lt_min hy₁.1 hy₂.1) hy.1, lt_of_le_of_lt hy.2 (max_lt hy₁.2 hy₂.2)⟩

private lemma halfStripPrimitive_sub {a b : ℝ} (ha : a < 2) (hb : 0 < b) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (halfStrip a b)) {w w' : ℂ}
    (hw : w ∈ halfStrip a b) (hw' : w' ∈ halfStrip a b) :
    halfStripPrimitive h w' - halfStripPrimitive h w =
      (∫ x : ℝ in w.re..w'.re, h ((x : ℂ) + (w.im : ℂ) * Complex.I)) +
        Complex.I * ∫ y : ℝ in w.im..w'.im, h ((w'.re : ℂ) + (y : ℂ) * Complex.I) := by
  have hw_m := mem_halfStrip_iff.mp hw
  have hw'_m := mem_halfStrip_iff.mp hw'
  have h0b : |(0 : ℝ)| < b := by simpa using hb
  have hrect_sub : uIcc ((w.re : ℂ)).re ((w'.re : ℂ) + (w.im : ℂ) * Complex.I).re ×ℂ
      uIcc ((w.re : ℂ)).im ((w'.re : ℂ) + (w.im : ℂ) * Complex.I).im ⊆ halfStrip a b :=
    uIcc_reProdIm_subset_halfStrip
      (mem_halfStrip_iff.mpr (by simpa using ⟨hw_m.1, hb⟩))
      (mem_halfStrip_iff.mpr (by simpa using ⟨hw'_m.1, hw_m.2⟩))
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn h
    (w.re : ℂ) ((w'.re : ℂ) + (w.im : ℂ) * Complex.I) (hh.differentiableOn.mono hrect_sub)
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    zero_add, Complex.mul_im, Complex.ofReal_zero, zero_mul, smul_eq_mul] at hrect
  have hx1 : IntervalIntegrable (fun x : ℝ ↦ h (x : ℂ)) MeasureTheory.volume (2 : ℝ) w.re := by
    simpa using (continuousOn_horiz_seg hh ha hw_m.1 h0b).intervalIntegrable
  have hx2 : IntervalIntegrable (fun x : ℝ ↦ h (x : ℂ)) MeasureTheory.volume w.re w'.re := by
    simpa using (continuousOn_horiz_seg hh hw_m.1 hw'_m.1 h0b).intervalIntegrable
  have hx_split :
      (∫ x : ℝ in (2 : ℝ)..w'.re, h (x : ℂ)) - (∫ x : ℝ in (2 : ℝ)..w.re, h (x : ℂ)) =
        ∫ x : ℝ in w.re..w'.re, h (x : ℂ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hx1 hx2]; ring
  have hy1 := (continuousOn_vert_seg hh hw'_m.1 h0b hw_m.2).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hy2 := (continuousOn_vert_seg hh hw'_m.1 hw_m.2 hw'_m.2).intervalIntegrable
    (μ := MeasureTheory.volume)
  unfold halfStripPrimitive
  rw [← intervalIntegral.integral_add_adjacent_intervals hy1 hy2]
  linear_combination hx_split + hrect

private lemma abs_sub_le_of_mem_uIoc {x y z : ℝ} (hz : z ∈ uIoc x y) : |z - x| ≤ |y - x| := by
  rcases Set.mem_uIoc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h1.le), abs_of_nonneg (sub_nonneg.mpr (h1.le.trans h2))]
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.le.trans h2))]
    linarith

private lemma hasDerivAt_halfStripPrimitive {a b : ℝ} (ha : a < 2) (hb : 0 < b) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (halfStrip a b)) {w : ℂ} (hw : w ∈ halfStrip a b) :
    HasDerivAt (halfStripPrimitive h) (h w) w := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball_sub⟩ := Metric.isOpen_iff.mp (isOpen_halfStrip a b) w hw
  obtain ⟨δ₂, hδ₂, hball_cont⟩ := Metric.continuousAt_iff.mp (hh w hw).continuousAt
    (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds w (lt_min hδ₁ hδ₂)] with w' hw'
  have hw'_norm : ‖w' - w‖ < min δ₁ δ₂ := by simpa [Metric.mem_ball, dist_eq_norm] using hw'
  have hw'_strip : w' ∈ halfStrip a b := hball_sub (Metric.mem_ball.mpr (by
    simpa [dist_eq_norm] using lt_of_lt_of_le hw'_norm (min_le_left _ _)))
  have hw_m := mem_halfStrip_iff.mp hw
  have hw'_m := mem_halfStrip_iff.mp hw'_strip
  have hlin : (w' - w) • h w =
      (∫ _x : ℝ in w.re..w'.re, h w) + Complex.I * ∫ _y : ℝ in w.im..w'.im, h w := by
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul,
      Complex.real_smul, Complex.real_smul]
    have hdec : w' - w = ((w'.re - w.re : ℝ) : ℂ) + Complex.I * ((w'.im - w.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hdec]; ring
  have hint_x := (continuousOn_horiz_seg hh hw_m.1 hw'_m.1 hw_m.2).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hint_y := (continuousOn_vert_seg hh hw'_m.1 hw_m.2 hw'_m.2).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hdiff :
      halfStripPrimitive h w' - halfStripPrimitive h w - (w' - w) • h w =
        (∫ x : ℝ in w.re..w'.re, (h ((x : ℂ) + (w.im : ℂ) * Complex.I) - h w)) +
          Complex.I * ∫ y : ℝ in w.im..w'.im, (h ((w'.re : ℂ) + (y : ℂ) * Complex.I) - h w) := by
    rw [halfStripPrimitive_sub ha hb hh hw hw'_strip, hlin,
      intervalIntegral.integral_sub hint_x intervalIntegrable_const,
      intervalIntegral.integral_sub hint_y intervalIntegrable_const]
    ring
  have hre_le : |w'.re - w.re| ≤ ‖w' - w‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w' - w)
  have him_le : |w'.im - w.im| ≤ ‖w' - w‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w' - w)
  have hbx : ‖∫ x : ℝ in w.re..w'.re, (h ((x : ℂ) + (w.im : ℂ) * Complex.I) - h w)‖ ≤
      (ε / 2) * |w'.re - w.re| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    have hu_dist : dist ((x : ℂ) + (w.im : ℂ) * Complex.I) w < δ₂ := by
      rw [dist_eq_norm, show (x : ℂ) + (w.im : ℂ) * Complex.I - w = ((x - w.re : ℝ) : ℂ) by
        apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs]
      exact lt_of_le_of_lt ((abs_sub_le_of_mem_uIoc hx).trans hre_le)
        (lt_of_lt_of_le hw'_norm (min_le_right _ _))
    exact le_of_lt (by simpa [dist_eq_norm] using hball_cont hu_dist)
  have hby : ‖∫ y : ℝ in w.im..w'.im, (h ((w'.re : ℂ) + (y : ℂ) * Complex.I) - h w)‖ ≤
      (ε / 2) * |w'.im - w.im| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    have hv_dist : dist ((w'.re : ℂ) + (y : ℂ) * Complex.I) w < δ₂ := by
      rw [dist_eq_norm]
      have hsq : ‖(w'.re : ℂ) + (y : ℂ) * Complex.I - w‖ ^ 2 ≤ ‖w' - w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im]
        have hy_sq : (y - w.im) * (y - w.im) ≤ (w'.im - w.im) * (w'.im - w.im) := by
          simpa [sq] using sq_le_sq.mpr (abs_sub_le_of_mem_uIoc hy)
        linarith
      have hv_le : ‖(w'.re : ℂ) + (y : ℂ) * Complex.I - w‖ ≤ ‖w' - w‖ := by
        nlinarith [norm_nonneg ((w'.re : ℂ) + (y : ℂ) * Complex.I - w), norm_nonneg (w' - w)]
      exact lt_of_le_of_lt hv_le (lt_of_lt_of_le hw'_norm (min_le_right _ _))
    exact le_of_lt (by simpa [dist_eq_norm] using hball_cont hv_dist)
  calc
    ‖halfStripPrimitive h w' - halfStripPrimitive h w - (w' - w) • h w‖
      ≤ ‖∫ x : ℝ in w.re..w'.re, (h ((x : ℂ) + (w.im : ℂ) * Complex.I) - h w)‖ +
          ‖Complex.I * ∫ y : ℝ in w.im..w'.im, (h ((w'.re : ℂ) + (y : ℂ) * Complex.I) - h w)‖ :=
        hdiff ▸ norm_add_le _ _
    _ = ‖∫ x : ℝ in w.re..w'.re, (h ((x : ℂ) + (w.im : ℂ) * Complex.I) - h w)‖ +
          ‖∫ y : ℝ in w.im..w'.im, (h ((w'.re : ℂ) + (y : ℂ) * Complex.I) - h w)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ (ε / 2) * |w'.re - w.re| + (ε / 2) * |w'.im - w.im| := add_le_add hbx hby
    _ ≤ (ε / 2) * ‖w' - w‖ + (ε / 2) * ‖w' - w‖ := by gcongr
    _ = ε * ‖w' - w‖ := by ring

private lemma analyticOnNhd_halfStripPrimitive {a b : ℝ} (ha : a < 2) (hb : 0 < b) {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h (halfStrip a b)) :
    AnalyticOnNhd ℂ (halfStripPrimitive h) (halfStrip a b) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hw ↦
      (hasDerivAt_halfStripPrimitive ha hb hh hw).differentiableAt.differentiableWithinAt)
    (isOpen_halfStrip a b)

end HalfStripPrimitive

section LocalConstruction

private lemma hasDerivAt_prod_sub_zpow (s : Finset ℂ) (k : ℂ → ℤ) {w : ℂ} (hw : w ∉ s) :
    HasDerivAt (fun z ↦ ∏ p ∈ s, (z - p) ^ k p)
      ((∑ p ∈ s, (k p : ℂ) / (w - p)) * ∏ p ∈ s, (w - p) ^ k p) w := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const w (1 : ℂ)
  | @insert p s hp ih =>
    rw [Finset.mem_insert, not_or] at hw
    have hwp : w - p ≠ 0 := sub_ne_zero.mpr hw.1
    have h1 : HasDerivAt (fun z ↦ (z - p) ^ k p) (((k p : ℂ) / (w - p)) * (w - p) ^ k p) w := by
      have hd : HasDerivAt (fun z ↦ (z - p) ^ k p) ((k p : ℂ) * (w - p) ^ (k p - 1) * 1) w := by
        simpa [Function.comp_def] using
          (hasDerivAt_zpow (k p) (w - p) (Or.inl hwp)).comp w ((hasDerivAt_id w).sub_const p)
      have hval :
          (k p : ℂ) * (w - p) ^ (k p - 1) * 1 = ((k p : ℂ) / (w - p)) * (w - p) ^ k p := by
        rw [zpow_sub_one₀ hwp (k p)]; ring
      exact hval ▸ hd
    have hmul := h1.mul (ih hw.2)
    have hval :
        ((k p : ℂ) / (w - p)) * (w - p) ^ k p * (∏ q ∈ s, (w - q) ^ k q) +
          (w - p) ^ k p * ((∑ q ∈ s, (k q : ℂ) / (w - q)) * ∏ q ∈ s, (w - q) ^ k q) =
          (∑ q ∈ insert p s, (k q : ℂ) / (w - q)) * ((w - p) ^ k p * ∏ q ∈ s, (w - q) ^ k q) := by
      rw [Finset.sum_insert hp]; ring
    simp_rw [Finset.prod_insert hp]
    exact hval ▸ hmul

/-- Raw regularized logarithmic derivative obtained by subtracting principal parts in `S`. -/
private noncomputable def rawReg (g : ℂ → ℂ) (S : Finset ℂ) (m : ℂ → ℤ) (w : ℂ) : ℂ :=
  g w - ∑ p ∈ S, (m p : ℂ) / (w - p)

/-- Regularized logarithmic derivative extended across `S` by its punctured-neighborhood limit. -/
private noncomputable def regPart (g : ℂ → ℂ) (S : Finset ℂ) (m : ℂ → ℤ) (w : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  if w ∈ S then limUnder (𝓝[≠] w) (rawReg g S m) else rawReg g S m w

private lemma regPart_eq_of_not_mem {g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℤ} {w : ℂ} (hw : w ∉ S) :
    regPart g S m w = g w - ∑ p ∈ S, (m p : ℂ) / (w - p) := by
  simp [regPart, rawReg, hw]

private lemma analyticOnNhd_regPart {a b : ℝ} {g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℤ}
    (hg_diff : DifferentiableOn ℂ g (halfStrip a b \ (S : Set ℂ)))
    (hg_loc : ∀ p ∈ S, p ∈ halfStrip a b →
      ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
        ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h U ∧
          ∀ z ∈ U \ {p}, g z = (m p : ℂ) / (z - p) + h z) :
    AnalyticOnNhd ℂ (regPart g S m) (halfStrip a b) := by
  classical
  intro w hw
  by_cases hwS : w ∈ S
  · obtain ⟨U, hUopen, hwU, h, hh, hge⟩ := hg_loc w hwS hw
    set v : ℂ → ℂ := fun z ↦ h z - ∑ q ∈ S.erase w, (m q : ℂ) / (z - q)
    have hv_an : AnalyticAt ℂ v w := (hh w hwU).sub <|
      Finset.analyticAt_fun_sum (S.erase w) fun q hq ↦
        analyticAt_const.div ((analyticAt_id (𝕜 := ℂ) (z := w)).sub analyticAt_const)
          (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm)
    have hraw_eq : ∀ z ∈ U \ {w}, rawReg g S m z = v z := fun z hz ↦ by
      simp only [rawReg, v]
      rw [hge z hz, ← Finset.add_sum_erase S (fun q ↦ (m q : ℂ) / (z - q)) hwS]; ring
    have hraw_ev : rawReg g S m =ᶠ[𝓝[≠] w] v := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hUopen.mem_nhds hwU)]
        with z hz1 hz2
      exact hraw_eq z ⟨hz2, hz1⟩
    have hlim : limUnder (𝓝[≠] w) (rawReg g S m) = v w :=
      ((hv_an.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hraw_ev.symm).limUnder_eq
    have hVopen : IsOpen (U ∩ ((S.erase w : Finset ℂ) : Set ℂ)ᶜ) :=
      hUopen.inter (Finset.finite_toSet _).isClosed.isOpen_compl
    have hreg_ev : regPart g S m =ᶠ[𝓝 w] v := by
      filter_upwards [hVopen.mem_nhds ⟨hwU, by simp⟩] with z hz
      by_cases hzw : z = w
      · subst hzw; simp [regPart, hwS, hlim]
      · have hzS : z ∉ S := fun h ↦ hz.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzw, h⟩))
        simp only [regPart, hzS, ↓reduceIte]
        exact hraw_eq z ⟨hz.1, hzw⟩
    exact hv_an.congr hreg_ev.symm
  · set V : Set ℂ := halfStrip a b \ (S : Set ℂ)
    have hVopen : IsOpen V := (isOpen_halfStrip a b).sdiff (Finset.finite_toSet S).isClosed
    have hraw_diff : DifferentiableOn ℂ (rawReg g S m) V := hg_diff.sub <|
      DifferentiableOn.fun_sum fun p hp z hz ↦ by
        have hzp : z - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hz.2 (Finset.mem_coe.mpr (h ▸ hp))
        exact ((differentiableAt_const _).div
          ((differentiableAt_id).sub_const p) hzp).differentiableWithinAt
    have hreg_ev : regPart g S m =ᶠ[𝓝 w] rawReg g S m := by
      filter_upwards [hVopen.mem_nhds ⟨hw, hwS⟩] with z hz
      have hzS : z ∉ S := hz.2
      simp [regPart, hzS]
    exact (hraw_diff.analyticOnNhd hVopen w ⟨hw, hwS⟩).congr hreg_ev.symm

/-- Nonvanishing analytic unit factor of the local meromorphic primitive. -/
private noncomputable def localUnit (c₀ : ℂ) (g : ℂ → ℂ) (S : Finset ℂ) (m : ℂ → ℤ)
    (w : ℂ) : ℂ :=
  c₀ * (∏ p ∈ S, (2 - p) ^ (-m p)) * Complex.exp (halfStripPrimitive (regPart g S m) w)

/-- Local meromorphic primitive on a horizontal half-strip with finite singular set `S`. -/
private noncomputable def localMero (c₀ : ℂ) (g : ℂ → ℂ) (S : Finset ℂ) (m : ℂ → ℤ)
    (w : ℂ) : ℂ :=
  localUnit c₀ g S m w * ∏ p ∈ S, (w - p) ^ m p

private lemma localMero_two {c₀ : ℂ} {g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℤ}
    (h2 : ∀ p ∈ S, p ≠ 2) : localMero c₀ g S m 2 = c₀ := by
  simp only [localMero, localUnit, halfStripPrimitive_two, Complex.exp_zero, mul_one]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hprod : ∏ p ∈ S, (2 - p) ^ (-m p) * (2 - p) ^ m p = 1 :=
    Finset.prod_eq_one fun p hp ↦ by
      rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (sub_ne_zero.mpr (h2 p hp).symm))]
  rw [hprod, mul_one]

private lemma localUnit_ne_zero {c₀ : ℂ} {g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℤ}
    (hc₀ : c₀ ≠ 0) (h2 : ∀ p ∈ S, p ≠ 2) (w : ℂ) : localUnit c₀ g S m w ≠ 0 :=
  mul_ne_zero (mul_ne_zero hc₀ <| Finset.prod_ne_zero_iff.mpr fun p hp ↦
    zpow_ne_zero _ (sub_ne_zero.mpr (h2 p hp).symm)) (Complex.exp_ne_zero _)

private lemma localMero_ne_zero {c₀ : ℂ} {g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℤ}
    (hc₀ : c₀ ≠ 0) (h2 : ∀ p ∈ S, p ≠ 2) {w : ℂ} (hw : w ∉ S) : localMero c₀ g S m w ≠ 0 :=
  mul_ne_zero (localUnit_ne_zero hc₀ h2 w) <|
    Finset.prod_ne_zero_iff.mpr fun _ hp ↦ zpow_ne_zero _ (sub_ne_zero.mpr (fun h ↦ hw (h ▸ hp)))

private lemma analyticOnNhd_localUnit {a b : ℝ} (ha : a < 2) (hb : 0 < b)
    {c₀ : ℂ} {g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℤ}
    (hreg : AnalyticOnNhd ℂ (regPart g S m) (halfStrip a b)) :
    AnalyticOnNhd ℂ (localUnit c₀ g S m) (halfStrip a b) := fun w hw ↦
  analyticAt_const.mul (analyticOnNhd_halfStripPrimitive ha hb hreg w hw).cexp

private lemma hasDerivAt_localMero {a b : ℝ} (ha : a < 2) (hb : 0 < b)
    (c₀ : ℂ) {g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℤ}
    (hreg : AnalyticOnNhd ℂ (regPart g S m) (halfStrip a b))
    {w : ℂ} (hw : w ∈ halfStrip a b) (hwS : w ∉ S) :
    HasDerivAt (localMero c₀ g S m) (g w * localMero c₀ g S m w) w := by
  have hU : HasDerivAt (localUnit c₀ g S m) (regPart g S m w * localUnit c₀ g S m w) w := by
    have hmul := ((Complex.hasDerivAt_exp _).comp w
      (hasDerivAt_halfStripPrimitive ha hb hreg hw)).const_mul (c₀ * ∏ p ∈ S, (2 - p) ^ (-m p))
    have hval : c₀ * (∏ p ∈ S, (2 - p) ^ (-m p)) *
        (Complex.exp (halfStripPrimitive (regPart g S m) w) * regPart g S m w) =
        regPart g S m w * localUnit c₀ g S m w := by
      simp only [localUnit]; ring
    exact hval ▸ hmul
  have hP := hasDerivAt_prod_sub_zpow S m hwS
  have hval :
      regPart g S m w * localUnit c₀ g S m w * (∏ p ∈ S, (w - p) ^ m p) +
        localUnit c₀ g S m w * ((∑ p ∈ S, (m p : ℂ) / (w - p)) * ∏ p ∈ S, (w - p) ^ m p) =
        g w * localMero c₀ g S m w := by
    simp only [localMero, regPart_eq_of_not_mem hwS]; ring
  exact hval ▸ hU.mul hP

private lemma localMero_eq_zeta_on_inter {a b : ℝ} (ha : a < 1) (hb : 0 < b)
    {ζ g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℤ}
    (hS_lt : ∀ p ∈ S, p.re < 1)
    (hreg : AnalyticOnNhd ℂ (regPart g S m) (halfStrip a b))
    (hζ_an : AnalyticOnNhd ℂ ζ (rightHalfPlane 1))
    (hζ_ne : ∀ s ∈ rightHalfPlane 1, ζ s ≠ 0)
    (hg_eq : ∀ s ∈ rightHalfPlane 1, deriv ζ s / ζ s = g s) :
    EqOn (localMero (ζ 2) g S m) ζ (halfStrip a b ∩ rightHalfPlane 1) := by
  have hV_eq : halfStrip a b ∩ rightHalfPlane 1 = halfStrip 1 b := by
    ext w
    simp only [mem_inter_iff, mem_halfStrip_iff, mem_rightHalfPlane_iff]
    exact ⟨fun ⟨⟨_, hi⟩, h1⟩ ↦ ⟨h1, hi⟩, fun ⟨h1, hi⟩ ↦ ⟨⟨ha.trans h1, hi⟩, h1⟩⟩
  have h2_not_mem : ∀ p ∈ S, p ≠ 2 := fun p hp h ↦ by
    have := hS_lt p hp; rw [h] at this; norm_num at this
  have hquot_deriv : ∀ w ∈ halfStrip a b ∩ rightHalfPlane 1,
      HasDerivAt (fun z ↦ localMero (ζ 2) g S m z / ζ z) 0 w := by
    intro w ⟨hw_strip, hw_one⟩
    have hwS : w ∉ S := fun h ↦ not_lt_of_ge (mem_rightHalfPlane_iff.mp hw_one).le (hS_lt w h)
    have hF := hasDerivAt_localMero (ha.trans (by norm_num)) hb (ζ 2) hreg hw_strip hwS
    have hne := hζ_ne w hw_one
    have hdiv := hF.div (hζ_an w hw_one).differentiableAt.hasDerivAt hne
    have hgd : deriv ζ w = g w * ζ w := (div_eq_iff hne).mp (hg_eq w hw_one)
    convert hdiv using 1
    rw [hgd]; ring
  intro w hw
  have hconst := (hV_eq ▸ isOpen_halfStrip 1 b).is_const_of_deriv_eq_zero
    (hV_eq ▸ (convex_halfStrip 1 b).isPreconnected)
    (fun z hz ↦ (hquot_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hquot_deriv z hz).deriv) hw
    (hV_eq ▸ two_mem_halfStrip (by norm_num) hb)
  have hζ2_ne : ζ 2 ≠ 0 := hζ_ne 2 (by rw [mem_rightHalfPlane_iff]; norm_num)
  rw [localMero_two h2_not_mem, div_self hζ2_ne] at hconst
  exact (div_eq_one_iff_eq (hζ_ne w hw.2)).mp hconst

private lemma localMero_eqOn_of_subset {a₁ a₂ b₁ b₂ : ℝ}
    (ha : a₂ ≤ a₁) (ha₁ : a₁ < 1) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    {c₀ : ℂ} {g : ℂ → ℂ} {S₁ S₂ : Finset ℂ} {m : ℂ → ℤ}
    (hS_sub : S₁ ⊆ S₂) (hS₁_lt : ∀ p ∈ S₁, p.re < 1)
    (hS_diff : ∀ p ∈ S₂ \ S₁, p ∉ halfStrip a₁ b₁)
    (hreg₁ : AnalyticOnNhd ℂ (regPart g S₁ m) (halfStrip a₁ b₁))
    (hreg₂ : AnalyticOnNhd ℂ (regPart g S₂ m) (halfStrip a₂ b₂))
    (hagree : EqOn (localMero c₀ g S₁ m) (localMero c₀ g S₂ m)
      (halfStrip a₁ b₁ ∩ rightHalfPlane 1)) :
    EqOn (localMero c₀ g S₁ m) (localMero c₀ g S₂ m) (halfStrip a₁ b₁) := by
  classical
  set U₁ : ℂ → ℂ := localUnit c₀ g S₁ m
  set U₂ : ℂ → ℂ := fun w ↦ localUnit c₀ g S₂ m w * ∏ p ∈ S₂ \ S₁, (w - p) ^ m p
  have hU₁_an : AnalyticOnNhd ℂ U₁ (halfStrip a₁ b₁) :=
    analyticOnNhd_localUnit (ha₁.trans (by norm_num)) hb₁ hreg₁
  have hU₂_an : AnalyticOnNhd ℂ U₂ (halfStrip a₁ b₁) := fun w hw ↦
    ((analyticOnNhd_localUnit ((ha.trans_lt ha₁).trans (by norm_num))
      (hb₁.trans_le hb) hreg₂).mono (halfStrip_mono ha hb) w hw).mul <|
      Finset.analyticAt_fun_prod (S₂ \ S₁) fun p hp ↦ by
        have hwp : w - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hS_diff p hp (h ▸ hw)
        exact ((analyticAt_id (𝕜 := ℂ) (z := w)).sub analyticAt_const).zpow hwp
  have hF₂_fac : ∀ w : ℂ, localMero c₀ g S₂ m w = U₂ w * ∏ p ∈ S₁, (w - p) ^ m p := fun w ↦ by
    simp only [localMero, U₂]; rw [← Finset.prod_sdiff hS_sub, mul_assoc]
  have h2_V : (2 : ℂ) ∈ halfStrip a₁ b₁ ∩ rightHalfPlane 1 :=
    ⟨two_mem_halfStrip (ha₁.trans (by norm_num)) hb₁, by rw [mem_rightHalfPlane_iff]; norm_num⟩
  have hU_ev : U₁ =ᶠ[𝓝 (2 : ℂ)] U₂ := by
    filter_upwards [((isOpen_halfStrip a₁ b₁).inter (isOpen_rightHalfPlane 1)).mem_nhds h2_V]
      with w hw
    have hprod_ne : ∏ p ∈ S₁, (w - p) ^ m p ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ zpow_ne_zero _ fun h ↦ by
        have hre : w.re = p.re := by rw [sub_eq_zero.mp h]
        linarith [mem_rightHalfPlane_iff.mp hw.2, hS₁_lt p hp]
    have hEq := hagree hw
    rw [localMero, hF₂_fac] at hEq
    exact mul_right_cancel₀ hprod_ne hEq
  have hU_eq : EqOn U₁ U₂ (halfStrip a₁ b₁) :=
    hU₁_an.eqOn_of_preconnected_of_eventuallyEq hU₂_an (convex_halfStrip a₁ b₁).isPreconnected
      (two_mem_halfStrip (ha₁.trans (by norm_num)) hb₁) hU_ev
  intro w hw
  rw [localMero, hF₂_fac]
  exact congrArg (· * ∏ p ∈ S₁, (w - p) ^ m p) (hU_eq hw)

private lemma analyticAt_localMero_of_not_mem {a b : ℝ} (ha : a < 2) (hb : 0 < b)
    (c₀ : ℂ) {g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℤ}
    (hreg : AnalyticOnNhd ℂ (regPart g S m) (halfStrip a b))
    {w : ℂ} (hw : w ∈ halfStrip a b) (hwS : w ∉ S) :
    AnalyticAt ℂ (localMero c₀ g S m) w :=
  (analyticOnNhd_localUnit ha hb hreg w hw).mul <|
    Finset.analyticAt_fun_prod S fun p hp ↦ by
      have hwp : w - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hwS (h ▸ hp)
      exact ((analyticAt_id (𝕜 := ℂ) (z := w)).sub analyticAt_const).zpow hwp

private lemma localMero_factor_at {a b : ℝ} (ha : a < 2) (hb : 0 < b)
    {c₀ : ℂ} {g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℤ}
    (hc₀ : c₀ ≠ 0) (h2 : ∀ p ∈ S, p ≠ 2)
    (hreg : AnalyticOnNhd ℂ (regPart g S m) (halfStrip a b))
    {p : ℂ} (hp : p ∈ halfStrip a b) (hpS : p ∈ S) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u p ∧ u p ≠ 0 ∧
      ∀ z : ℂ, localMero c₀ g S m z = (z - p) ^ m p * u z := by
  classical
  refine ⟨fun z ↦ localUnit c₀ g S m z * ∏ q ∈ S.erase p, (z - q) ^ m q, ?_, ?_, ?_⟩
  · exact (analyticOnNhd_localUnit ha hb hreg p hp).mul <|
      Finset.analyticAt_fun_prod (S.erase p) fun q hq ↦
        ((analyticAt_id (𝕜 := ℂ) (z := p)).sub analyticAt_const).zpow
          (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm)
  · exact mul_ne_zero (localUnit_ne_zero hc₀ h2 p) <|
      Finset.prod_ne_zero_iff.mpr fun q hq ↦
        zpow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hq).symm)
  · intro z
    simp only [localMero]
    rw [← Finset.mul_prod_erase S (fun q ↦ (z - q) ^ m q) hpS]; ring

private lemma localMero_zero_props {a b : ℝ} (ha : a < 2) (hb : 0 < b)
    {c₀ : ℂ} {g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℤ}
    (hc₀ : c₀ ≠ 0) (h2 : ∀ p ∈ S, p ≠ 2)
    (hreg : AnalyticOnNhd ℂ (regPart g S m) (halfStrip a b))
    {p : ℂ} (hp : p ∈ halfStrip a b) (hpS : p ∈ S) {k : ℕ} (hk : 0 < k) (hm : m p = (k : ℤ)) :
    MeromorphicNFAt (localMero c₀ g S m) p ∧
    AnalyticAt ℂ (localMero c₀ g S m) p ∧
    localMero c₀ g S m p = 0 ∧
    meromorphicOrderAt (localMero c₀ g S m) p = (k : ℤ) := by
  obtain ⟨u, hu_an, hu_ne, hfac⟩ := localMero_factor_at ha hb hc₀ h2 hreg hp hpS
  have hfac_nat : localMero c₀ g S m = fun z ↦ (z - p) ^ k * u z :=
    funext fun z ↦ by rw [hfac z, hm, zpow_natCast]
  have han : AnalyticAt ℂ (localMero c₀ g S m) p := by
    rw [hfac_nat]
    exact (((analyticAt_id (𝕜 := ℂ) (z := p)).sub analyticAt_const).pow k).mul hu_an
  have hzero : localMero c₀ g S m p = 0 := by rw [hfac_nat]; simp [zero_pow hk.ne']
  have hord : meromorphicOrderAt (localMero c₀ g S m) p = (k : ℤ) :=
    (meromorphicOrderAt_eq_int_iff han.meromorphicAt).mpr
      ⟨u, hu_an, hu_ne, Filter.Eventually.of_forall fun z ↦ by rw [hfac z, hm, smul_eq_mul]⟩
  exact ⟨meromorphicNFAt_iff_analyticAt_or.mpr (Or.inl han), han, hzero, hord⟩

private lemma localMero_pole_props {a b : ℝ} (ha : a < 2) (hb : 0 < b)
    {c₀ : ℂ} {g : ℂ → ℂ} {S : Finset ℂ} {m : ℂ → ℤ}
    (hc₀ : c₀ ≠ 0) (h2 : ∀ p ∈ S, p ≠ 2)
    (hreg : AnalyticOnNhd ℂ (regPart g S m) (halfStrip a b))
    {p : ℂ} (hp : p ∈ halfStrip a b) (hpS : p ∈ S) {k : ℕ} (hk : 0 < k) (hm : m p = -(k : ℤ)) :
    MeromorphicNFAt (localMero c₀ g S m) p ∧
    Complex.IsPoleOfOrderAt (localMero c₀ g S m) p k := by
  obtain ⟨u, hu_an, hu_ne, hfac⟩ := localMero_factor_at ha hb hc₀ h2 hreg hp hpS
  have hmero : MeromorphicAt (localMero c₀ g S m) p := by
    rw [show localMero c₀ g S m = fun z ↦ (z - p) ^ m p * u z from funext hfac]
    exact (((analyticAt_id (𝕜 := ℂ) (z := p)).sub analyticAt_const).meromorphicAt.zpow (m p)).mul
      hu_an.meromorphicAt
  have hord : meromorphicOrderAt (localMero c₀ g S m) p = ((-(k : ℤ) : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff hmero).mpr
      ⟨u, hu_an, hu_ne, Filter.Eventually.of_forall fun z ↦ by rw [hfac z, hm, smul_eq_mul]⟩
  have hkne : -(k : ℤ) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hk.ne')
  have hzero : localMero c₀ g S m p = 0 := by
    rw [hfac p, hm, sub_self, zero_zpow _ hkne, zero_mul]
  have hord_neg : meromorphicOrderAt (localMero c₀ g S m) p < 0 := by
    rw [hord]
    exact WithTop.coe_lt_coe.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr hk))
  exact ⟨meromorphicNFAt_iff_analyticAt_or.mpr (Or.inr ⟨hmero, hord_neg, hzero⟩),
    Complex.isPoleOfOrderAt_iff.mpr ⟨hk, hmero, by simpa using hord⟩⟩

end LocalConstruction

section Exhaustion

private noncomputable def stripLeft (α : ℝ) (n : ℕ) : ℝ :=
  α + (1 - α) / ((n : ℝ) + 2)

private def stripHeight (n : ℕ) : ℝ :=
  (n : ℝ) + 1

private noncomputable def exhaustStrip (α : ℝ) (n : ℕ) : Set ℂ :=
  halfStrip (stripLeft α n) (stripHeight n)

private lemma stripLeft_gt {α : ℝ} (hα : α < 1) (n : ℕ) : α < stripLeft α n := by
  have : 0 < (1 - α) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hα) (by positivity)
  simp only [stripLeft]; linarith

private lemma stripLeft_lt_one {α : ℝ} (hα : α < 1) (n : ℕ) : stripLeft α n < 1 := by
  have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlt : (1 - α) / ((n : ℝ) + 2) < 1 - α :=
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  simp only [stripLeft]; linarith

private lemma stripLeft_antitone {α : ℝ} (hα : α < 1) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    stripLeft α n₂ ≤ stripLeft α n₁ := by
  have h2 : (n₁ : ℝ) + 2 ≤ (n₂ : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right h 2
  have hdiv := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ 1 - α)
    (by positivity : (0 : ℝ) < (n₁ : ℝ) + 2) h2
  simp only [stripLeft]; linarith

private lemma stripHeight_pos (n : ℕ) : 0 < stripHeight n := by
  simp only [stripHeight]; positivity

private lemma stripHeight_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) : stripHeight n₁ ≤ stripHeight n₂ := by
  simp only [stripHeight]; exact_mod_cast Nat.add_le_add_right h 1

private lemma exhaustStrip_subset_rightHalfPlane {α : ℝ} (hα : α < 1) (n : ℕ) :
    exhaustStrip α n ⊆ rightHalfPlane α := fun _ hw ↦
  mem_rightHalfPlane_iff.mpr <| (stripLeft_gt hα n).trans (mem_halfStrip_iff.mp hw).1

private lemma exhaustStrip_mono {α : ℝ} (hα : α < 1) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    exhaustStrip α n₁ ⊆ exhaustStrip α n₂ :=
  halfStrip_mono (stripLeft_antitone hα h) (stripHeight_mono h)

private lemma exists_mem_exhaustStrip {α : ℝ} {w : ℂ} (hw : w ∈ rightHalfPlane α) :
    ∃ n : ℕ, w ∈ exhaustStrip α n := by
  have hw_re : α < w.re := mem_rightHalfPlane_iff.mp hw
  obtain ⟨n, hn⟩ := exists_nat_gt (max ((1 - α) / (w.re - α)) |w.im|)
  refine ⟨n, mem_halfStrip_iff.mpr ⟨?_, ?_⟩⟩
  · have h1 : (1 - α) / (w.re - α) < (n : ℝ) + 2 :=
      lt_trans (lt_of_le_of_lt (le_max_left _ _) hn) (by linarith)
    have h2 : (1 - α) / ((n : ℝ) + 2) < w.re - α :=
      (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ (sub_pos.mpr hw_re)).mp h1])
    simp only [stripLeft]; linarith
  · have : |w.im| < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    simp only [stripHeight]; linarith

private lemma finite_inter_exhaustStrip {α : ℝ} (hα : α < 1) {S : Set ℂ}
    (hS_sub : S ⊆ verticalStrip α 1) (hS_acc : HasNoAccPtOffLine α S) (n : ℕ) :
    (S ∩ exhaustStrip α n).Finite := by
  set K : Set ℂ := Icc (stripLeft α n) 1 ×ℂ Icc (-stripHeight n) (stripHeight n)
  have hK_sub : K ⊆ rightHalfPlane α := fun _ hw ↦
    mem_rightHalfPlane_iff.mpr <|
      lt_of_lt_of_le (stripLeft_gt hα n) (Complex.mem_reProdIm.mp hw).1.1
  refine (hS_acc.inter_isCompact_finite (isCompact_Icc.reProdIm isCompact_Icc) hK_sub).subset ?_
  rintro w ⟨hwS, hwR⟩
  have hwV := mem_verticalStrip_iff.mp (hS_sub hwS)
  have hwH := mem_halfStrip_iff.mp hwR
  exact ⟨hwS, Complex.mem_reProdIm.mpr ⟨⟨hwH.1.le, hwV.2.le⟩, abs_le.mp hwH.2.le⟩⟩

end Exhaustion

section MainTheorem

/-- Integrating a meromorphic logarithmic derivative `g` on `rightHalfPlane α` with simple poles
in `Z ∪ P ⊆ verticalStrip α 1` of integer residues `+mZ` on `Z` and `-mP` on `P`, matching
`deriv ζ / ζ` on `rightHalfPlane 1`, yields a meromorphic continuation `F` of `ζ` in normal form
on `rightHalfPlane α` satisfying `HasPrescribedZerosAndPoles α F Z P mZ mP`. -/
theorem exists_meromorphic_primitive_of_logDeriv
    {α : ℝ} (hα : α < 1)
    {Z P : Set ℂ}
    (hZ_sub : Z ⊆ verticalStrip α 1) (hP_sub : P ⊆ verticalStrip α 1)
    (hZ_acc : HasNoAccPtOffLine α Z) (hP_acc : HasNoAccPtOffLine α P)
    {mZ mP : ℂ → ℕ} (hmZ : ∀ s ∈ Z, 0 < mZ s) (hmP : ∀ s ∈ P, 0 < mP s)
    {m : ℂ → ℤ} (hmZ_eq : ∀ s ∈ Z, m s = (mZ s : ℤ))
    (hmP_eq : ∀ s ∈ P, m s = -(mP s : ℤ))
    {ζ g : ℂ → ℂ}
    (hζ_an : AnalyticOnNhd ℂ ζ (rightHalfPlane 1))
    (hζ_ne : ∀ s ∈ rightHalfPlane 1, ζ s ≠ 0)
    (hg_poles : HasSimplePolesWithResidues α g (Z ∪ P) (fun s ↦ (m s : ℂ)))
    (hg_eq : ∀ s ∈ rightHalfPlane 1, deriv ζ s / ζ s = g s) :
    ∃ F : ℂ → ℂ,
      HasPrescribedZerosAndPoles α F Z P mZ mP ∧
      Set.EqOn F ζ (rightHalfPlane 1) := by
  classical
  have hS_sub : Z ∪ P ⊆ verticalStrip α 1 := union_subset hZ_sub hP_sub
  have hS_acc : HasNoAccPtOffLine α (Z ∪ P) := hZ_acc.union hP_acc
  have hg_raw := hasSimplePolesWithResidues_iff.mp hg_poles
  let Sfin : ℕ → Finset ℂ := fun n ↦ (finite_inter_exhaustStrip hα hS_sub hS_acc n).toFinset
  have hmem_Sfin : ∀ n p, p ∈ Sfin n ↔ p ∈ Z ∪ P ∧ p ∈ exhaustStrip α n := fun n p ↦ by
    simp [Sfin]
  have hSfin_lt : ∀ n, ∀ p ∈ Sfin n, p.re < 1 := fun n p hp ↦
    (mem_verticalStrip_iff.mp (hS_sub ((hmem_Sfin n p).mp hp).1)).2
  have hSfin_ne_two : ∀ n, ∀ p ∈ Sfin n, p ≠ 2 := fun n p hp h ↦ by
    have := hSfin_lt n p hp; rw [h] at this; norm_num at this
  have hSfin_mono : ∀ {n₁ n₂}, n₁ ≤ n₂ → Sfin n₁ ⊆ Sfin n₂ := fun h p hp ↦
    (hmem_Sfin _ p).mpr
      ⟨((hmem_Sfin _ p).mp hp).1, exhaustStrip_mono hα h ((hmem_Sfin _ p).mp hp).2⟩
  have hreg : ∀ n, AnalyticOnNhd ℂ (regPart g (Sfin n) m) (exhaustStrip α n) := fun n ↦
    analyticOnNhd_regPart
      (hg_raw.2.1.mono fun z ⟨hzR, hzS⟩ ↦
        ⟨exhaustStrip_subset_rightHalfPlane hα n hzR,
          fun hzU ↦ hzS (Finset.mem_coe.mpr ((hmem_Sfin n z).mpr ⟨hzU, hzR⟩))⟩)
      (fun p hpS hpR ↦ by
        obtain ⟨U, hUopen, hpU', _, h, hh, hge⟩ :=
          hg_raw.2.2 p ((hmem_Sfin n p).mp hpS).1 (exhaustStrip_subset_rightHalfPlane hα n hpR)
        exact ⟨U, hUopen, hpU', h, hh, fun z hz ↦ hge z hz⟩)
  let Floc : ℕ → ℂ → ℂ := fun n ↦ localMero (ζ 2) g (Sfin n) m
  have hFloc_zeta : ∀ n, EqOn (Floc n) ζ (exhaustStrip α n ∩ rightHalfPlane 1) := fun n ↦
    localMero_eq_zeta_on_inter (stripLeft_lt_one hα n) (stripHeight_pos n) (hSfin_lt n) (hreg n)
      hζ_an hζ_ne hg_eq
  have hFloc_compat : ∀ {n₁ n₂}, n₁ ≤ n₂ → EqOn (Floc n₁) (Floc n₂) (exhaustStrip α n₁) := by
    intro n₁ n₂ h
    refine localMero_eqOn_of_subset (stripLeft_antitone hα h) (stripLeft_lt_one hα n₁)
      (stripHeight_pos n₁) (stripHeight_mono h) (hSfin_mono h) (hSfin_lt n₁) ?_ (hreg n₁)
      (hreg n₂) ?_
    · intro p hp hpR
      rw [Finset.mem_sdiff] at hp
      exact hp.2 ((hmem_Sfin n₁ p).mpr ⟨((hmem_Sfin n₂ p).mp hp.1).1, hpR⟩)
    · intro w hw
      change Floc n₁ w = Floc n₂ w
      rw [hFloc_zeta n₁ hw, hFloc_zeta n₂ ⟨exhaustStrip_mono hα h hw.1, hw.2⟩]
  let F : ℂ → ℂ := fun w ↦
    if hw : w ∈ rightHalfPlane α then Floc (Nat.find (exists_mem_exhaustStrip hw)) w else 0
  have hF_eqOn : ∀ N, EqOn F (Floc N) (exhaustStrip α N) := by
    intro N w hw
    have hwα : w ∈ rightHalfPlane α := exhaustStrip_subset_rightHalfPlane hα N hw
    simp only [F, hwα, ↓reduceDIte]
    set k := Nat.find (exists_mem_exhaustStrip hwα)
    exact (hFloc_compat (le_max_right N k) (Nat.find_spec (exists_mem_exhaustStrip hwα))).trans
      (hFloc_compat (le_max_left N k) hw).symm
  have hF_ev : ∀ N, ∀ s ∈ exhaustStrip α N, F =ᶠ[𝓝 s] Floc N := fun N s hs ↦ by
    filter_upwards [(isOpen_halfStrip _ _).mem_nhds hs] with w hw
    exact hF_eqOn N hw
  have hζ2_ne : ζ 2 ≠ 0 := hζ_ne 2 (by rw [mem_rightHalfPlane_iff]; norm_num)
  have hZero : ∀ s ∈ rightHalfPlane α, s ∈ Z →
      MeromorphicNFAt F s ∧ AnalyticAt ℂ F s ∧ F s = 0 ∧ meromorphicOrderAt F s = (mZ s : ℤ) := by
    intro s hs hsZ
    obtain ⟨N, hsN⟩ := exists_mem_exhaustStrip hs
    have hEv := hF_ev N s hsN
    have hprops := localMero_zero_props ((stripLeft_lt_one hα N).trans (by norm_num))
      (stripHeight_pos N) hζ2_ne (hSfin_ne_two N) (hreg N) hsN
      ((hmem_Sfin N s).mpr ⟨Or.inl hsZ, hsN⟩) (hmZ s hsZ) (hmZ_eq s hsZ)
    refine ⟨(meromorphicNFAt_congr hEv).mpr hprops.1, hprops.2.1.congr hEv.symm, ?_, ?_⟩
    · exact (hF_eqOn N hsN).trans hprops.2.2.1
    · rw [meromorphicOrderAt_congr (hEv.filter_mono nhdsWithin_le_nhds), hprops.2.2.2]
  have hPole : ∀ s ∈ rightHalfPlane α, s ∈ P →
      MeromorphicNFAt F s ∧ Complex.IsPoleOfOrderAt F s (mP s) := by
    intro s hs hsP
    obtain ⟨N, hsN⟩ := exists_mem_exhaustStrip hs
    have hEv := hF_ev N s hsN
    have hprops := localMero_pole_props ((stripLeft_lt_one hα N).trans (by norm_num))
      (stripHeight_pos N) hζ2_ne (hSfin_ne_two N) (hreg N) hsN
      ((hmem_Sfin N s).mpr ⟨Or.inr hsP, hsN⟩) (hmP s hsP) (hmP_eq s hsP)
    exact ⟨(meromorphicNFAt_congr hEv).mpr hprops.1,
      (Complex.isPoleOfOrderAt_congr (hEv.filter_mono nhdsWithin_le_nhds)).mpr hprops.2⟩
  have hReg : ∀ s ∈ rightHalfPlane α, s ∉ Z → s ∉ P → AnalyticAt ℂ F s ∧ F s ≠ 0 := by
    intro s hs hsZ hsP
    obtain ⟨N, hsN⟩ := exists_mem_exhaustStrip hs
    have hEv := hF_ev N s hsN
    have hsS : s ∉ Sfin N := fun h ↦ (((hmem_Sfin N s).mp h).1).elim hsZ hsP
    have han := analyticAt_localMero_of_not_mem ((stripLeft_lt_one hα N).trans (by norm_num))
      (stripHeight_pos N) (ζ 2) (hreg N) hsN hsS
    exact ⟨han.congr hEv.symm,
      (hF_eqOn N hsN).symm ▸ localMero_ne_zero hζ2_ne (hSfin_ne_two N) hsS⟩
  refine ⟨F, hasPrescribedZerosAndPoles_iff.mpr ⟨?_, ?_, ?_, hReg⟩, ?_⟩
  · intro s hs
    by_cases hsZ : s ∈ Z
    · exact (hZero s hs hsZ).1
    · by_cases hsP : s ∈ P
      · exact (hPole s hs hsP).1
      · exact meromorphicNFAt_iff_analyticAt_or.mpr (Or.inl (hReg s hs hsZ hsP).1)
  · exact fun s hs hsZ ↦ (hZero s hs hsZ).2
  · exact fun s hs hsP ↦ (hPole s hs hsP).2
  · intro s hs1
    obtain ⟨N, hsN⟩ := exists_mem_exhaustStrip (rightHalfPlane_subset_rightHalfPlane hα.le hs1)
    exact (hF_eqOn N hsN).trans (hFloc_zeta N ⟨hsN, hs1⟩)

end MainTheorem

end Papers.arxiv_2106_15949
