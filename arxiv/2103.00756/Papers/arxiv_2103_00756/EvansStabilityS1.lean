module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00756.PointSpectrumS1
public import Papers.arxiv_2103_00756.SpectralContours

import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Contour.StarConvex

/-!
# Argument Principle Zero-Counting and Spectral Stability Theorems for Polarisation Wave S1

This module proves under standard Lean axioms the exact off-contour winding numbers of the
contours $C_1$ (`Fig. 8(A)`) and $C_2$ (`Fig. 8(B)`) together with the $C_1$ simple-root isolation
theorem and the $C_2$ point-spectrum nonexistence theorem for the S1 Evans function
`evansFunctionS1`, from Nizhum Rahman, Robert Marangell, and Dietmar Oelz,
*Classification and stability analysis of polarising and depolarising travelling wave solutions for
a model of collective cell migration* (`arXiv:2103.00756v1`), Section 5.3.

## Main declarations

- **Open and closed regions enclosed by $C_1$ and $C_2$**:
  `openHalfDiscC1`, `openHalfDiscC1_def`,
  `isOpen_openHalfDiscC1`, `convex_openHalfDiscC1`,
  `openHalfAnnulusC2`, `openHalfAnnulusC2_def`,
  `isOpen_openHalfAnnulusC2`, `closedHalfAnnulusC2Region`,
  `closedHalfAnnulusC2Region_def`.
- **Exact contour winding numbers**:
  `windingNumber_contourC1`, `windingNumber_contourC2`.
- **Argument Principle zero-counting and stability theorems**:
  `evansFunctionS1_contourC1_simple_unique_zero`,
  `evansFunctionS1_contourC2_no_eigenmode`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Section 5.3 (``, `lines 618–665`, `Fig. 8`):
  `windingNumber_contourC1`,
  `evansFunctionS1_contourC1_simple_unique_zero` (`lines 618–636`, `Fig. 8(A)`),
  `windingNumber_contourC2`,
  `evansFunctionS1_contourC2_no_eigenmode` (`lines 637–665`, `Fig. 8(B)`).

## Formalization Notes

None in Section 5.3.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Papers.arxiv_2103_00756

/-! ### 1. Exact Off-Contour Winding Number of $C_1$ -/

/-- Open half-disc `{ζ : ℂ | d_l < ζ.re ∧ ‖ζ - d_l‖ < r}` strictly inside `contourC1 d_l r`. -/
def openHalfDiscC1 (d_l r : ℝ) : Set ℂ :=
  {ζ : ℂ | d_l < ζ.re ∧ ‖ζ - (d_l : ℂ)‖ < r}

/-- Definitional unfolding of `openHalfDiscC1`. -/
theorem openHalfDiscC1_def (d_l r : ℝ) :
    openHalfDiscC1 d_l r = {ζ : ℂ | d_l < ζ.re ∧ ‖ζ - (d_l : ℂ)‖ < r} := by rfl

@[simp, grind =]
theorem mem_openHalfDiscC1_iff {d_l r : ℝ} {ζ : ℂ} :
    ζ ∈ openHalfDiscC1 d_l r ↔ d_l < ζ.re ∧ ‖ζ - (d_l : ℂ)‖ < r := Iff.rfl

/-- `openHalfDiscC1 d_l r` is open in $\mathbb{C}$. -/
theorem isOpen_openHalfDiscC1 (d_l r : ℝ) : IsOpen (openHalfDiscC1 d_l r) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

private theorem convex_halfPlane_gt (d : ℝ) : Convex ℝ {ζ : ℂ | d < ζ.re} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp [hy]
  · calc d = (a + b) * d := by rw [hab, one_mul]
      _ = a * d + b * d := by ring
      _ < a * x.re + b * y.re :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos)
            (mul_le_mul_of_nonneg_left hy.le hb)

/-- `openHalfDiscC1 d_l r` is convex over $\mathbb{R}$. -/
theorem convex_openHalfDiscC1 (d_l r : ℝ) : Convex ℝ (openHalfDiscC1 d_l r) := by
  convert (convex_halfPlane_gt d_l).inter (convex_ball (d_l : ℂ) r) using 1
  ext ζ; simp [openHalfDiscC1, Metric.mem_ball, dist_eq_norm]

private theorem disjoint_contourC1_openHalfDiscC1 (d_l r : ℝ) :
    ∀ t ∈ Set.uIcc 0 (2 * r + Real.pi), contourC1 d_l r t ∉ openHalfDiscC1 d_l r := by
  intro t _ ⟨hre, hnorm⟩
  rcases le_or_gt t (2 * r) with hle | hgt
  · rw [contourC1_of_le hle] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at hre
    exact lt_irrefl d_l hre
  · rw [contourC1_of_gt hgt, circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    linarith [le_abs_self r]

/-- Exact winding number of `contourC1 d_l r` (`d_l < 0 < r + d_l`):
1. `windingNumber (contourC1 d_l r) 0 (2 * r + π) z = 1` for every `z ∈ openHalfDiscC1 d_l r`;
2. `windingNumber (contourC1 d_l r) 0 (2 * r + π) z = 0` for every `z` with
   `z.re < d_l ∨ r < ‖z - d_l‖`. -/
theorem windingNumber_contourC1 {d_l r : ℝ} (hdl : d_l < 0) (hr : -d_l < r) :
    (∀ z ∈ openHalfDiscC1 d_l r,
      TauCeti.Contour.windingNumber (contourC1 d_l r) 0 (2 * r + Real.pi) z = 1) ∧
    (∀ z : ℂ, (z.re < d_l ∨ r < ‖z - (d_l : ℂ)‖) →
      TauCeti.Contour.windingNumber (contourC1 d_l r) 0 (2 * r + Real.pi) z = 0) := by
  have hr_pos : 0 < r := by linarith
  have hpw := isPiecewiseC1On_contourC1 (d_l := d_l) hr_pos.le
  have hcl := contourC1_closed (d_l := d_l) hr_pos.le
  let K : Set ℂ := {ζ : ℂ | d_l ≤ ζ.re ∧ ‖ζ - (d_l : ℂ)‖ ≤ r}
  have hK_conv : Convex ℝ K := by
    have h1 : Convex ℝ {ζ : ℂ | d_l ≤ ζ.re} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
      calc d_l = (a + b) * d_l := by rw [hab, one_mul]
        _ = a * d_l + b * d_l := by ring
        _ ≤ a * x.re + b * y.re :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    convert h1.inter (convex_closedBall (d_l : ℂ) r) using 1
    ext ζ; simp [K, Metric.mem_closedBall, dist_eq_norm]
  have hγK : ∀ t ∈ Set.uIcc 0 (2 * r + Real.pi), contourC1 d_l r t ∈ K := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    rcases le_or_gt t (2 * r) with hle | hgt
    · rw [contourC1_of_le hle]
      refine ⟨by simp, ?_⟩
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith [ht.1]⟩
    · rw [contourC1_of_gt hgt]
      refine ⟨?_, ?_⟩
      · rw [circleMap, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
        have hcos : 0 ≤ Real.cos (t - 2 * r - Real.pi / 2) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [ht.2]⟩
        linarith [mul_nonneg hr_pos.le hcos]
      · rw [circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have h0_mem : (0 : ℂ) ∈ openHalfDiscC1 d_l r := by
      simp only [openHalfDiscC1, Set.mem_ofPred_eq, Complex.zero_re, zero_sub, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg hdl]
      exact ⟨hdl, hr⟩
    have hsub : openHalfDiscC1 d_l r ⊆ (contourC1 d_l r '' Set.uIcc 0 (2 * r + Real.pi))ᶜ := by
      rintro w hw ⟨t, ht, rfl⟩
      exact disjoint_contourC1_openHalfDiscC1 d_l r t ht hw
    have hconn : z ∈ connectedComponentIn
        ((contourC1 d_l r '' Set.uIcc 0 (2 * r + Real.pi))ᶜ) 0 :=
      (convex_openHalfDiscC1 d_l r).isPreconnected.subset_connectedComponentIn h0_mem hsub hz
    exact (hpw.windingNumber_eq_of_mem_connectedComponentIn hcl hconn).trans
      (windingNumber_contourC1_zero hdl hr)
  · have hzK : z ∉ K := by
      rintro ⟨h1, h2⟩; rcases hz with h | h <;> linarith
    exact TauCeti.Contour.windingNumber_eq_zero_of_starConvex
      (hK_conv.starConvex (hγK 0 left_mem_uIcc)) hpw hcl hγK hzK

/-! ### 2. Exact Off-Contour Winding Number of $C_2$ -/

/-- Open right half-annulus `{ζ : ℂ | 0 < ζ.re ∧ r_i < ‖ζ‖ ∧ ‖ζ‖ < r_o}` strictly inside
`contourC2 r_i r_o`. -/
def openHalfAnnulusC2 (r_i r_o : ℝ) : Set ℂ :=
  {ζ : ℂ | 0 < ζ.re ∧ r_i < ‖ζ‖ ∧ ‖ζ‖ < r_o}

/-- Definitional unfolding of `openHalfAnnulusC2`. -/
theorem openHalfAnnulusC2_def (r_i r_o : ℝ) :
    openHalfAnnulusC2 r_i r_o = {ζ : ℂ | 0 < ζ.re ∧ r_i < ‖ζ‖ ∧ ‖ζ‖ < r_o} := by rfl

@[simp, grind =]
theorem mem_openHalfAnnulusC2_iff {r_i r_o : ℝ} {ζ : ℂ} :
    ζ ∈ openHalfAnnulusC2 r_i r_o ↔ 0 < ζ.re ∧ r_i < ‖ζ‖ ∧ ‖ζ‖ < r_o := Iff.rfl

/-- `openHalfAnnulusC2 r_i r_o` is open in $\mathbb{C}$. -/
theorem isOpen_openHalfAnnulusC2 (r_i r_o : ℝ) : IsOpen (openHalfAnnulusC2 r_i r_o) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))

/-- Closed right half-annulus `{ζ : ℂ | 0 ≤ ζ.re ∧ r_i ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r_o}` bounded by
`contourC2 r_i r_o` with public membership characterization. -/
def closedHalfAnnulusC2Region (r_i r_o : ℝ) : Set ℂ :=
  {ζ : ℂ | 0 ≤ ζ.re ∧ r_i ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r_o}

/-- Definitional unfolding of `closedHalfAnnulusC2Region`. -/
theorem closedHalfAnnulusC2Region_def (r_i r_o : ℝ) :
    closedHalfAnnulusC2Region r_i r_o = {ζ : ℂ | 0 ≤ ζ.re ∧ r_i ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r_o} := by rfl

@[simp, grind =]
theorem mem_closedHalfAnnulusC2Region_iff {r_i r_o : ℝ} {ζ : ℂ} :
    ζ ∈ closedHalfAnnulusC2Region r_i r_o ↔ 0 ≤ ζ.re ∧ r_i ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r_o := Iff.rfl

private theorem isPreconnected_openHalfAnnulusC2 {r_i r_o : ℝ} (hri : 0 ≤ r_i) :
    IsPreconnected (openHalfAnnulusC2 r_i r_o) := by
  by_cases hlt : r_i < r_o
  · let Φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
    have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
    let R_rect : Set (ℝ × ℝ) := Set.Ioo r_i r_o ×ˢ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    have hR_pre : IsPreconnected R_rect :=
      (convex_Ioo r_i r_o |>.prod (convex_Ioo (-(Real.pi / 2)) (Real.pi / 2))).isPreconnected
    have himg : Φ '' R_rect = openHalfAnnulusC2 r_i r_o := by
      ext z; constructor
      · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ1, hρ2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
        have hρ_pos : 0 < ρ := hri.trans_lt hρ1
        simp only [Φ, openHalfAnnulusC2, Set.mem_ofPred_eq]
        have hre : ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = ρ * Real.cos θ := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.exp_ofReal_mul_I_re]
        have hnorm : ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hre, hnorm]
        exact ⟨mul_pos hρ_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ2⟩), hρ1, hρ2⟩
      · rintro ⟨hre, hnorm1, hnorm2⟩
        have harg : |z.arg| < Real.pi / 2 :=
          Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hre)
        exact ⟨(‖z‖, z.arg), ⟨⟨hnorm1, hnorm2⟩, abs_lt.mp harg⟩,
          Complex.norm_mul_exp_arg_mul_I z⟩
    rw [← himg]
    exact hR_pre.image Φ hΦ_cont.continuousOn
  · have hemp : openHalfAnnulusC2 r_i r_o = ∅ := by
      ext z; simp only [openHalfAnnulusC2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro _ h1 h2; linarith
    rw [hemp]; exact isPreconnected_empty

private theorem disjoint_contourC2_openHalfAnnulusC2 {r_i r_o : ℝ} (hri : 0 ≤ r_i)
    (hio : r_i ≤ r_o) :
    ∀ t ∈ Set.uIcc 0 (2 * Real.pi + 2 * (r_o - r_i)),
      contourC2 r_i r_o t ∉ openHalfAnnulusC2 r_i r_o := by
  intro t _ ⟨hre, h1, h2⟩
  have hro : 0 ≤ r_o := hri.trans hio
  rw [contourC2_def] at hre h1 h2
  split_ifs at hre h1 h2
  · rw [norm_circleMap_zero, abs_of_nonneg hro] at h2; exact lt_irrefl r_o h2
  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_self] at hre
    exact lt_irrefl 0 hre
  · rw [norm_circleMap_zero, abs_of_nonneg hri] at h1; exact lt_irrefl r_i h1
  · simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_self] at hre
    exact lt_irrefl 0 hre

private lemma inv_I_eq : (Complex.I)⁻¹ = -Complex.I := by
  rw [inv_eq_one_div, div_eq_iff Complex.I_ne_zero]; simp

private theorem integral_semicircle_index {R m : ℝ} (hR : 0 < R) (hm_pos : 0 < m)
    (hm_ne : R ≠ m) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      (circleMap 0 R θ - (m : ℂ))⁻¹ * deriv (circleMap 0 R) θ =
        if m < R then
          2 * (Real.pi : ℂ) * Complex.I +
            (Complex.log ((m : ℂ) - (R : ℂ) * Complex.I) -
              Complex.log ((m : ℂ) + (R : ℂ) * Complex.I))
        else
          Complex.log ((m : ℂ) - (R : ℂ) * Complex.I) -
            Complex.log ((m : ℂ) + (R : ℂ) * Complex.I) := by
  have hpi := Real.pi_pos
  have hcont_fn : ContinuousOn (fun θ : ℝ ↦ (circleMap 0 R θ - (m : ℂ))⁻¹ * deriv (circleMap 0 R) θ)
      Set.univ := by
    refine Continuous.continuousOn (Continuous.mul ?_ ?_)
    · refine Continuous.inv₀ ((continuous_circleMap 0 R).sub continuous_const) fun θ h0 ↦ ?_
      have hn : ‖circleMap 0 R θ‖ = ‖(m : ℂ)‖ := congrArg norm (sub_eq_zero.mp h0)
      rw [norm_circleMap_zero, abs_of_pos hR, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hm_pos] at hn
      exact hm_ne hn
    · rw [funext (deriv_circleMap 0 R)]
      exact (continuous_circleMap 0 R).mul continuous_const
  let g_left : ℝ → ℂ := -circleMap 0 R
  have hg_diff : ∀ θ : ℝ, HasDerivAt g_left (-(circleMap 0 R θ * Complex.I)) θ := fun θ ↦ by
    simpa [g_left, deriv_circleMap] using (hasDerivAt_circleMap 0 R θ).neg
  have hlog_left := TauCeti.Contour.integral_index_eq_log_sub_log
    (γ := g_left) (h := g_left)
    (a := Real.pi / 2) (b := 3 * Real.pi / 2) (s := -(m : ℂ)) (by linarith)
    (continuous_circleMap 0 R).neg.continuousOn
    (fun θ _ ↦ (hg_diff θ).differentiableAt)
    (by
      have hd_eq : deriv g_left = fun θ ↦ -(circleMap 0 R θ * Complex.I) :=
        funext fun θ ↦ (hg_diff θ).deriv
      rw [hd_eq]; exact ((continuous_circleMap 0 R).mul continuous_const).neg.continuousOn)
    (fun θ hθ ↦ by
      rw [Complex.mem_slitPlane_iff]; left
      simp only [g_left, Pi.neg_apply, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
        circleMap, zero_add, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      have hcos_nonpos : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])
      nlinarith)
    (fun _ _ ↦ rfl) rfl rfl
  have hleft_eq :
      ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
          (circleMap 0 R θ - (m : ℂ))⁻¹ * deriv (circleMap 0 R) θ =
        Complex.log ((m : ℂ) + (R : ℂ) * Complex.I) -
          Complex.log ((m : ℂ) - (R : ℂ) * Complex.I) := by
    have hneg :
        ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
            (g_left θ - -(m : ℂ))⁻¹ * deriv g_left θ =
          ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
            (circleMap 0 R θ - (m : ℂ))⁻¹ * deriv (circleMap 0 R) θ := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [show g_left = -(circleMap 0 R) by rfl, deriv.neg]
      simp only [Pi.neg_apply, show -circleMap 0 R θ - -(m : ℂ) = -(circleMap 0 R θ - (m : ℂ)) by
        ring, inv_neg, neg_mul_neg]
    rw [← hneg, hlog_left]
    have hb_val : g_left (3 * Real.pi / 2) - -(m : ℂ) = (m : ℂ) + (R : ℂ) * Complex.I := by
      dsimp [g_left]
      rw [circleMap, zero_add, show ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
        show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) / 2 * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I_eq]
      ring
    have ha_val : g_left (Real.pi / 2) - -(m : ℂ) = (m : ℂ) - (R : ℂ) * Complex.I := by
      dsimp [g_left]
      rw [circleMap, zero_add,
        show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
      ring
    rw [hb_val, ha_val]
  have hper : Function.Periodic
      (fun θ : ℝ ↦ (circleMap 0 R θ - (m : ℂ))⁻¹ * deriv (circleMap 0 R) θ) (2 * Real.pi) := by
    intro θ
    have hp : circleMap 0 R (θ + 2 * Real.pi) = circleMap 0 R θ := periodic_circleMap 0 R θ
    have hdp : deriv (circleMap 0 R) (θ + 2 * Real.pi) = deriv (circleMap 0 R) θ := by
      rw [deriv_circleMap, deriv_circleMap, hp]
    simp only [hp, hdp]
  have hfull_shift :
      ∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2),
          (circleMap 0 R θ - (m : ℂ))⁻¹ * deriv (circleMap 0 R) θ =
        circleIntegral (fun z : ℂ ↦ (z - (m : ℂ))⁻¹) 0 R := by
    have h1 := hper.intervalIntegral_add_eq (-(Real.pi / 2)) 0
    rw [show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring, zero_add] at h1
    rw [h1, circleIntegral]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [smul_eq_mul, mul_comm]
  have hsplit_full :
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (circleMap 0 R θ - (m : ℂ))⁻¹ * deriv (circleMap 0 R) θ) +
        (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
          (circleMap 0 R θ - (m : ℂ))⁻¹ * deriv (circleMap 0 R) θ) =
        circleIntegral (fun z : ℂ ↦ (z - (m : ℂ))⁻¹) 0 R := by
    rw [← hfull_shift]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont_fn.mono (Set.subset_univ _)).intervalIntegrable
      (hcont_fn.mono (Set.subset_univ _)).intervalIntegrable
  split_ifs with hmR
  · have hcauchy : circleIntegral (fun z : ℂ ↦ (z - (m : ℂ))⁻¹) 0 R =
        2 * (Real.pi : ℂ) * Complex.I := by
      refine circleIntegral.integral_sub_inv_of_mem_ball ?_
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
      exact hmR
    rw [hcauchy, hleft_eq] at hsplit_full
    linear_combination hsplit_full
  · have hm_gt : R < m := lt_of_le_of_ne (not_lt.mp hmR) hm_ne
    have hcauchy : circleIntegral (fun z : ℂ ↦ (z - (m : ℂ))⁻¹) 0 R = 0 := by
      refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
        Set.countable_empty ?_ ?_
      · refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 ↦ ?_
        have hn : ‖z‖ = m := by
          rw [sub_eq_zero.mp h0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
        have hball : ‖z‖ ≤ R := by simpa using Metric.mem_closedBall.mp hz
        linarith
      · intro z ⟨hz, _⟩
        have hzne : z - (m : ℂ) ≠ 0 := by
          intro h0
          have hn : ‖z‖ = m := by
            rw [sub_eq_zero.mp h0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
          have hball : ‖z‖ < R := by simpa using Metric.mem_ball.mp hz
          linarith
        exact (differentiableAt_id.sub (differentiableAt_const _)).inv hzne
    rw [hcauchy, hleft_eq] at hsplit_full
    linear_combination hsplit_full

private theorem windingNumber_contourC2_midpoint {r_i r_o : ℝ} (hri : 0 < r_i) (hio : r_i < r_o) :
    let m : ℝ := (r_i + r_o) / 2
    TauCeti.Contour.windingNumber (contourC2 r_i r_o) 0
      (2 * Real.pi + 2 * (r_o - r_i)) (m : ℂ) = 1 := by
  intro m
  have hm_gt : r_i < m := by dsimp [m]; linarith
  have hm_lt : m < r_o := by dsimp [m]; linarith
  have hm_pos : 0 < m := hri.trans hm_gt
  have hro_pos : 0 < r_o := hm_pos.trans hm_lt
  have hpi := Real.pi_pos
  let t₁ := Real.pi
  let t₂ := Real.pi + (r_o - r_i)
  let t₃ := 2 * Real.pi + (r_o - r_i)
  let t₄ := 2 * Real.pi + 2 * (r_o - r_i)
  have ht1 : 0 ≤ t₁ := hpi.le
  have ht2 : t₁ ≤ t₂ := by dsimp [t₁, t₂]; linarith
  have ht3 : t₂ ≤ t₃ := by dsimp [t₂, t₃]; linarith
  have ht4 : t₃ ≤ t₄ := by dsimp [t₃, t₄]; linarith
  have hpw := isPiecewiseC1On_contourC2 hio.le
  have hcont : ContinuousOn (contourC2 r_i r_o) (Set.uIcc 0 t₄) := hpw.continuousOn
  have havoid : ∀ t ∈ Set.uIcc 0 t₄, contourC2 r_i r_o t ≠ (m : ℂ) := by
    intro t ht h_eq
    have hmem_m : (m : ℂ) ∈ openHalfAnnulusC2 r_i r_o := by
      simp only [openHalfAnnulusC2, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hm_pos]
      exact ⟨hm_pos, hm_gt, hm_lt⟩
    exact disjoint_contourC2_openHalfAnnulusC2 hri.le hio.le t ht (h_eq ▸ hmem_m)
  have hint := TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hcont havoid
    hpw.intervalIntegrable_deriv
  rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hcont havoid hint]
  have hint_sub : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t₄ →
      IntervalIntegrable (fun t ↦ (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t)
        volume a b := fun a b ha hab hb ↦
    hint.mono_set (by
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans (hab.trans hb))]
      exact Set.Icc_subset_Icc ha hb)
  have hsplit14 :
      ∫ t in (0 : ℝ)..t₄, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t =
        (∫ t in (0 : ℝ)..t₁, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t) +
        (∫ t in t₁..t₂, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t) +
        (∫ t in t₂..t₃, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t) +
        (∫ t in t₃..t₄, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t) := by
    have h12 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 t₁ le_rfl ht1 (ht2.trans (ht3.trans ht4)))
      (hint_sub t₁ t₂ ht1 ht2 (ht3.trans ht4))).symm
    have h13 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 t₂ le_rfl (ht1.trans ht2) (ht3.trans ht4))
      (hint_sub t₂ t₃ (ht1.trans ht2) ht3 ht4)).symm
    have h14 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 t₃ le_rfl (ht1.trans (ht2.trans ht3)) ht4)
      (hint_sub t₃ t₄ (ht1.trans (ht2.trans ht3)) ht4 le_rfl)).symm
    rw [h14, h13, h12]
  have hI1 :
      ∫ t in (0 : ℝ)..t₁, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t =
        2 * (Real.pi : ℂ) * Complex.I +
          (Complex.log ((m : ℂ) - (r_o : ℂ) * Complex.I) -
            Complex.log ((m : ℂ) + (r_o : ℂ) * Complex.I)) := by
    have hcongr :
        ∫ t in (0 : ℝ)..t₁, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t =
          ∫ t in (0 : ℝ)..t₁,
            (circleMap 0 r_o (t - Real.pi / 2) - (m : ℂ))⁻¹ *
              deriv (circleMap 0 r_o) (t - Real.pi / 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      have h_ae : ∀ᵐ t ∂volume, t ≠ 0 ∧ t ≠ t₁ :=
        (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
      filter_upwards [h_ae] with t ⟨_, ht_ne1⟩
      intro ht_mem
      rw [Set.uIoc_of_le ht1] at ht_mem
      have ht_lt : t < Real.pi := lt_of_le_of_ne ht_mem.2 ht_ne1
      have hev : contourC2 r_i r_o =ᶠ[𝓝 t] (circleMap 0 r_o) ∘ (fun u ↦ u - Real.pi / 2) := by
        filter_upwards [Iio_mem_nhds ht_lt] with u (hu : u < Real.pi)
        rw [contourC2_def, ite_eq_left hu.le]; rfl
      have hlin : HasDerivAt (fun u : ℝ ↦ u - Real.pi / 2) 1 t := by
        simpa using (hasDerivAt_id t).sub_const (Real.pi / 2)
      have hder : deriv (contourC2 r_i r_o) t = deriv (circleMap 0 r_o) (t - Real.pi / 2) := by
        rw [hev.deriv_eq, ((hasDerivAt_circleMap 0 r_o (t - Real.pi / 2)).scomp t hlin).deriv,
          deriv_circleMap, one_smul]
      rw [contourC2_def, ite_eq_left ht_lt.le, hder]
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun θ ↦ (circleMap 0 r_o θ - (m : ℂ))⁻¹ * deriv (circleMap 0 r_o) θ) (Real.pi / 2)
      (a := 0) (b := t₁)
    rw [show (0 : ℝ) - Real.pi / 2 = -(Real.pi / 2) by ring,
      show t₁ - Real.pi / 2 = Real.pi / 2 by dsimp [t₁]; ring] at hsub
    rw [hcongr, hsub, integral_semicircle_index hro_pos hm_pos hm_lt.ne', ite_eq_left hm_lt]
  have hI2 :
      ∫ t in t₁..t₂, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t =
        Complex.log ((m : ℂ) - (r_i : ℂ) * Complex.I) -
          Complex.log ((m : ℂ) - (r_o : ℂ) * Complex.I) := by
    let g2 : ℝ → ℂ := fun t ↦ -Complex.I * ((r_o - (t - Real.pi) : ℝ) : ℂ)
    have hg2_diff : ∀ t : ℝ, HasDerivAt g2 Complex.I t := fun t ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ ((r_o - (u - Real.pi) : ℝ) : ℂ)) (-1 : ℂ) t := by
        simpa using ((hasDerivAt_const t r_o).sub
          ((hasDerivAt_id t).sub_const Real.pi)).ofReal_comp
      convert (hd.const_mul (-Complex.I)) using 1; ring
    have hg2_cont : Continuous g2 := by dsimp [g2]; fun_prop
    have hlog := TauCeti.Contour.integral_index_eq_log_sub_log
      (γ := fun t ↦ -contourC2 r_i r_o t) (h := g2)
      (a := t₁) (b := t₂) (s := -(m : ℂ)) ht2
      hg2_cont.continuousOn (fun t _ ↦ (hg2_diff t).differentiableAt)
      (by rw [funext fun t ↦ (hg2_diff t).deriv]; exact continuousOn_const)
      (fun t _ ↦ by
        rw [Complex.mem_slitPlane_iff]; left
        simp [g2, hm_pos])
      (fun t ht ↦ by
        dsimp [g2]; rw [contourC2_def, ite_eq_right (not_le.mpr ht.1), ite_eq_left ht.2.le]; ring)
      (by
        dsimp [g2, t₁]
        rw [contourC2_def, ite_eq_left le_rfl, sub_self, sub_zero,
          show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, circleMap, zero_add,
          show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by
            push_cast; ring,
          Complex.exp_pi_div_two_mul_I]; ring)
      (by
        dsimp [g2, t₂]; rw [contourC2_def, ite_eq_right (by linarith), ite_eq_left le_rfl]; ring)
    have hneg_eq :
        ∫ t in t₁..t₂, ((-contourC2 r_i r_o t) - -(m : ℂ))⁻¹ *
            deriv (fun t ↦ -contourC2 r_i r_o t) t =
          ∫ t in t₁..t₂, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show (fun t ↦ -contourC2 r_i r_o t) = -(contourC2 r_i r_o) by rfl, deriv.neg,
        show -contourC2 r_i r_o t - -(m : ℂ) = -(contourC2 r_i r_o t - (m : ℂ)) by ring,
        inv_neg, neg_mul_neg]
    rw [← hneg_eq, hlog]
    have hb_val : -contourC2 r_i r_o t₂ - -(m : ℂ) = (m : ℂ) - (r_i : ℂ) * Complex.I := by
      dsimp [t₂]; rw [contourC2_def, ite_eq_right (by linarith), ite_eq_left le_rfl]
      push_cast; ring
    have ha_val : -contourC2 r_i r_o t₁ - -(m : ℂ) = (m : ℂ) - (r_o : ℂ) * Complex.I := by
      dsimp [t₁]
      rw [contourC2_def, ite_eq_left le_rfl, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
        circleMap, zero_add,
        show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I]; ring
    rw [hb_val, ha_val]
  have hI3 :
      ∫ t in t₂..t₃, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t =
        -(Complex.log ((m : ℂ) - (r_i : ℂ) * Complex.I) -
            Complex.log ((m : ℂ) + (r_i : ℂ) * Complex.I)) := by
    have hcongr :
        ∫ t in t₂..t₃, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t =
          -(∫ t in t₂..t₃,
              (circleMap 0 r_i ((Real.pi / 2 + t₂) - t) - (m : ℂ))⁻¹ *
                deriv (circleMap 0 r_i) ((Real.pi / 2 + t₂) - t)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      have h_ae : ∀ᵐ t ∂volume, t ≠ t₂ ∧ t ≠ t₃ :=
        (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
      filter_upwards [h_ae] with t ⟨_, ht_ne3⟩
      intro ht_mem
      rw [Set.uIoc_of_le ht3] at ht_mem
      have ht_gt2 : t₂ < t := ht_mem.1
      have ht_lt3 : t < t₃ := lt_of_le_of_ne ht_mem.2 ht_ne3
      have hu1 : ¬ (t ≤ Real.pi) := by dsimp [t₂] at ht_gt2; linarith
      have hev : contourC2 r_i r_o =ᶠ[𝓝 t]
          (circleMap 0 r_i) ∘ (fun u ↦ (Real.pi / 2 + t₂) - u) := by
        filter_upwards [Ioo_mem_nhds ht_gt2 ht_lt3] with u ⟨hu2, hu3⟩
        have hu1' : ¬ (u ≤ Real.pi) := by dsimp [t₂] at hu2; linarith
        rw [contourC2_def, ite_eq_right hu1', ite_eq_right (not_le.mpr hu2), ite_eq_left hu3.le]
        dsimp [t₂]; congr 1; ring
      have hlin : HasDerivAt (fun u : ℝ ↦ (Real.pi / 2 + t₂) - u) (-1) t := by
        convert (hasDerivAt_const t (Real.pi / 2 + t₂)).sub (hasDerivAt_id' t) using 1; ring
      have hder : deriv (contourC2 r_i r_o) t =
          -deriv (circleMap 0 r_i) ((Real.pi / 2 + t₂) - t) := by
        rw [hev.deriv_eq,
          ((hasDerivAt_circleMap 0 r_i ((Real.pi / 2 + t₂) - t)).scomp t hlin).deriv,
          deriv_circleMap, neg_one_smul]
      rw [contourC2_def, ite_eq_right hu1, ite_eq_right (not_le.mpr ht_gt2),
        ite_eq_left ht_lt3.le, hder,
        show Real.pi / 2 - (t - (Real.pi + (r_o - r_i))) = (Real.pi / 2 + t₂) - t by
          dsimp [t₂]; ring]
      ring
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ (circleMap 0 r_i θ - (m : ℂ))⁻¹ * deriv (circleMap 0 r_i) θ) (Real.pi / 2 + t₂)
      (a := t₂) (b := t₃)
    rw [show Real.pi / 2 + t₂ - t₃ = -(Real.pi / 2) by dsimp [t₂, t₃]; ring,
      show Real.pi / 2 + t₂ - t₂ = Real.pi / 2 by ring] at hsub
    rw [hcongr, hsub, integral_semicircle_index hri hm_pos hm_gt.ne,
      ite_eq_right (not_lt.mpr hm_gt.le)]
  have hI4 :
      ∫ t in t₃..t₄, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t =
        Complex.log ((m : ℂ) + (r_o : ℂ) * Complex.I) -
          Complex.log ((m : ℂ) + (r_i : ℂ) * Complex.I) := by
    let g4 : ℝ → ℂ := fun t ↦ Complex.I * ((r_i + (t - t₃) : ℝ) : ℂ)
    have hg4_diff : ∀ t : ℝ, HasDerivAt g4 Complex.I t := fun t ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ ((r_i + (u - t₃) : ℝ) : ℂ)) (1 : ℂ) t := by
        simpa using ((hasDerivAt_const t r_i).add ((hasDerivAt_id t).sub_const t₃)).ofReal_comp
      exact (hd.const_mul Complex.I).congr_deriv (mul_one _)
    have hg4_cont : Continuous g4 := by dsimp [g4]; fun_prop
    have hexp_neg_pi2 : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) / 2 * Complex.I) by
          push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I_eq]
    have ht3_val : contourC2 r_i r_o t₃ = -(r_i : ℂ) * Complex.I := by
      dsimp [t₃]
      rw [contourC2_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_left le_rfl,
        show Real.pi / 2 - (2 * Real.pi + (r_o - r_i) - (Real.pi + (r_o - r_i))) =
          -(Real.pi / 2) by ring,
        circleMap, zero_add, hexp_neg_pi2]; ring
    have hlog := TauCeti.Contour.integral_index_eq_log_sub_log
      (γ := fun t ↦ -contourC2 r_i r_o t) (h := g4)
      (a := t₃) (b := t₄) (s := -(m : ℂ)) ht4
      hg4_cont.continuousOn (fun t _ ↦ (hg4_diff t).differentiableAt)
      (by rw [funext fun t ↦ (hg4_diff t).deriv]; exact continuousOn_const)
      (fun t _ ↦ by rw [Complex.mem_slitPlane_iff]; left; simp [g4, hm_pos])
      (fun t ht ↦ by
        dsimp [g4]
        have hu1 : ¬ (t ≤ Real.pi) := by dsimp [t₃] at ht; linarith [ht.1]
        have hu2 : ¬ (t ≤ Real.pi + (r_o - r_i)) := by dsimp [t₃] at ht; linarith [ht.1]
        rw [contourC2_def, ite_eq_right hu1, ite_eq_right hu2, ite_eq_right (not_le.mpr ht.1)]
        ring)
      (by rw [ht3_val]; dsimp [g4, t₃]; push_cast; ring)
      (by
        dsimp [g4, t₃, t₄]
        rw [contourC2_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
          ite_eq_right (by linarith)]; ring)
    have hneg_eq :
        ∫ t in t₃..t₄, ((-contourC2 r_i r_o t) - -(m : ℂ))⁻¹ *
            deriv (fun t ↦ -contourC2 r_i r_o t) t =
          ∫ t in t₃..t₄, (contourC2 r_i r_o t - (m : ℂ))⁻¹ * deriv (contourC2 r_i r_o) t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show (fun t ↦ -contourC2 r_i r_o t) = -(contourC2 r_i r_o) by rfl, deriv.neg,
        show -contourC2 r_i r_o t - -(m : ℂ) = -(contourC2 r_i r_o t - (m : ℂ)) by ring,
        inv_neg, neg_mul_neg]
    rw [← hneg_eq, hlog, ht3_val]
    have hb_val : -contourC2 r_i r_o t₄ - -(m : ℂ) = (m : ℂ) + (r_o : ℂ) * Complex.I := by
      dsimp [t₄]
      rw [contourC2_def, ite_eq_right (by linarith), ite_eq_right (by linarith),
        ite_eq_right (by linarith)]
      push_cast; ring
    rw [hb_val]
    congr 2; ring
  rw [hsplit14, hI1, hI2, hI3, hI4]
  have hsum : 2 * (Real.pi : ℂ) * Complex.I +
      (Complex.log ((m : ℂ) - (r_o : ℂ) * Complex.I) -
        Complex.log ((m : ℂ) + (r_o : ℂ) * Complex.I)) +
      (Complex.log ((m : ℂ) - (r_i : ℂ) * Complex.I) -
        Complex.log ((m : ℂ) - (r_o : ℂ) * Complex.I)) +
      -(Complex.log ((m : ℂ) - (r_i : ℂ) * Complex.I) -
        Complex.log ((m : ℂ) + (r_i : ℂ) * Complex.I)) +
      (Complex.log ((m : ℂ) + (r_o : ℂ) * Complex.I) -
        Complex.log ((m : ℂ) + (r_i : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I := by ring
  rw [hsum, inv_mul_cancel₀]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hpi.ne')) Complex.I_ne_zero

private theorem contourC2_mem_closedHalfAnnulusC2Region {r_i r_o : ℝ} (hri : 0 ≤ r_i)
    (hio : r_i ≤ r_o) {t : ℝ} (ht : t ∈ Set.uIcc 0 (2 * Real.pi + 2 * (r_o - r_i))) :
    contourC2 r_i r_o t ∈ closedHalfAnnulusC2Region r_i r_o := by
  have hpi := Real.pi_pos
  have hro : 0 ≤ r_o := hri.trans hio
  rw [Set.uIcc_of_le (by linarith)] at ht
  rcases ht with ⟨ht0, ht4⟩
  rw [contourC2_def, mem_closedHalfAnnulusC2Region_iff]
  split_ifs with hc1 hc2 hc3
  · refine ⟨?_, ?_, ?_⟩
    · rw [circleMap, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.exp_ofReal_mul_I_re]
      exact mul_nonneg hro (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    · rw [norm_circleMap_zero, abs_of_nonneg hro]; exact hio
    · rw [norm_circleMap_zero, abs_of_nonneg hro]
  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_self, le_rfl, true_and, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [circleMap, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.exp_ofReal_mul_I_re]
      exact mul_nonneg hri (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    · rw [norm_circleMap_zero, abs_of_nonneg hri]
    · rw [norm_circleMap_zero, abs_of_nonneg hri]; exact hio
  · simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_self, le_rfl,
      true_and, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩

/-- Exact winding number of `contourC2 r_i r_o` (`0 < r_i < r_o`):
1. `windingNumber (contourC2 r_i r_o) 0 (2π + 2(r_o - r_i)) z = 1` on `openHalfAnnulusC2 r_i r_o`;
2. `windingNumber (contourC2 r_i r_o) 0 (2π + 2(r_o - r_i)) z = 0` outside
   `closedHalfAnnulusC2Region r_i r_o`. -/
theorem windingNumber_contourC2 {r_i r_o : ℝ} (hri : 0 < r_i) (hio : r_i < r_o) :
    (∀ z ∈ openHalfAnnulusC2 r_i r_o,
      TauCeti.Contour.windingNumber (contourC2 r_i r_o) 0
        (2 * Real.pi + 2 * (r_o - r_i)) z = 1) ∧
    (∀ z ∉ closedHalfAnnulusC2Region r_i r_o,
      TauCeti.Contour.windingNumber (contourC2 r_i r_o) 0
        (2 * Real.pi + 2 * (r_o - r_i)) z = 0) := by
  have hpw := isPiecewiseC1On_contourC2 hio.le
  have hcl := contourC2_closed hio.le
  let T := 2 * Real.pi + 2 * (r_o - r_i)
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · let m : ℝ := (r_i + r_o) / 2
    have hm_pos : 0 < m := by dsimp [m]; linarith
    have hm_mem : (m : ℂ) ∈ openHalfAnnulusC2 r_i r_o := by
      simp only [openHalfAnnulusC2, Set.mem_ofPred_eq, Complex.ofReal_re, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hm_pos]
      exact ⟨hm_pos, by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hsub : openHalfAnnulusC2 r_i r_o ⊆ (contourC2 r_i r_o '' Set.uIcc 0 T)ᶜ := by
      rintro w hw ⟨t, ht, rfl⟩
      exact disjoint_contourC2_openHalfAnnulusC2 hri.le hio.le t ht hw
    have hconn : z ∈ connectedComponentIn ((contourC2 r_i r_o '' Set.uIcc 0 T)ᶜ) (m : ℂ) :=
      (isPreconnected_openHalfAnnulusC2 hri.le).subset_connectedComponentIn hm_mem hsub hz
    exact (hpw.windingNumber_eq_of_mem_connectedComponentIn hcl hconn).trans
      (windingNumber_contourC2_midpoint hri hio)
  · simp only [mem_closedHalfAnnulusC2Region_iff, not_and_or, not_le] at hz
    rcases hz with hre_neg | hnorm_lt | hnorm_gt
    · refine hpw.windingNumber_eq_zero_of_ray hcl (v := -1) (by norm_num)
        fun c hc ⟨t, ht, heq⟩ ↦ ?_
      have hre_nonneg : 0 ≤ (contourC2 r_i r_o t).re :=
        (contourC2_mem_closedHalfAnnulusC2Region hri.le hio.le ht).1
      rw [heq] at hre_nonneg
      simp only [mul_neg, mul_one, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre_nonneg
      linarith
    · refine hpw.windingNumber_eq_zero_of_ray hcl (v := -1) (by norm_num)
        fun c hc ⟨t, ht, heq⟩ ↦ ?_
      have hmem := contourC2_mem_closedHalfAnnulusC2Region hri.le hio.le ht
      have hre_nonneg : 0 ≤ (z + (c : ℂ) * (-1)).re := by rw [← heq]; exact hmem.1
      have hnorm_ge : r_i ≤ ‖z + (c : ℂ) * (-1)‖ := by rw [← heq]; exact hmem.2.1
      simp only [mul_neg, mul_one, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hre_nonneg
      have hsq_le : ‖z + (c : ℂ) * (-1)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp only [mul_neg, mul_one, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
          Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, add_zero]
        nlinarith
      have hle : ‖z + (c : ℂ) * (-1)‖ ≤ ‖z‖ := by
        by_contra! hgt
        linarith [pow_lt_pow_left₀ hgt (norm_nonneg _) (by norm_num : 2 ≠ 0)]
      linarith
    · have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_gt; linarith
      refine hpw.windingNumber_eq_zero_of_ray hcl (v := z) hz_ne fun c hc ⟨t, ht, heq⟩ ↦ ?_
      have hmem := contourC2_mem_closedHalfAnnulusC2Region hri.le hio.le ht
      have hnorm_le : ‖z + (c : ℂ) * z‖ ≤ r_o := by rw [← heq]; exact hmem.2.2
      have h1 : z + (c : ℂ) * z = ((1 + c : ℝ) : ℂ) * z := by push_cast; ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)] at hnorm_le
      nlinarith

/-! ### 3. Argument Principle Zero-Counting and Spectral Stability Theorems ($C_1$ and $C_2$) -/

/-- **$C_1$ Argument Principle Simple-Root Theorem (`main.tex` lines 618–636, Fig. 8(A))**:
Let $\alpha \in (0, 1)$, $\kappa > 0$, $-(s_1)^2 / (4\kappa) < d_l < 0$, and $-d_l < r$. Suppose
`evansFunctionS1 α κ` is nonvanishing along `contourC1 d_l r` and its normalized
logarithmic-derivative contour integral along `contourC1 d_l r` equals $1$. Then:
1. $\zeta = 0$ is a **simple** root of `evansFunctionS1 α κ` (`deriv (evansFunctionS1 α κ) 0 ≠ 0`
   and `analyticOrderNatAt (evansFunctionS1 α κ) 0 = 1`);
2. `evansFunctionS1 α κ` has **no other zeros** anywhere in the closed half-disc
   `{ζ : ℂ | d_l ≤ ζ.re ∧ ‖ζ - d_l‖ ≤ r}` (in particular on `openHalfDiscC1 d_l r`). -/
theorem evansFunctionS1_contourC1_simple_unique_zero {α κ d_l r : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hdl_gt : -(speedS1 α κ) ^ 2 / (4 * κ) < d_l) (hdl_neg : d_l < 0) (hr : -d_l < r)
    (havoid : ∀ t ∈ Set.uIcc 0 (2 * r + Real.pi),
      evansFunctionS1 α κ (contourC1 d_l r t) ≠ 0)
    (harg : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∫ t in (0 : ℝ)..(2 * r + Real.pi),
        deriv (contourC1 d_l r) t • logDeriv (evansFunctionS1 α κ) (contourC1 d_l r t)) = 1) :
    deriv (evansFunctionS1 α κ) 0 ≠ 0 ∧
    analyticOrderNatAt (evansFunctionS1 α κ) 0 = 1 ∧
    ∀ ζ : ℂ, d_l ≤ ζ.re → ‖ζ - (d_l : ℂ)‖ ≤ r → evansFunctionS1 α κ ζ = 0 → ζ = 0 := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  have hr_pos : 0 < r := by linarith
  let d₀ : ℝ := (-s ^ 2 / (4 * κ) + d_l) / 2
  have hd₀_gt : -s ^ 2 / (4 * κ) < d₀ := by dsimp [d₀]; linarith
  have hd₀_lt : d₀ < d_l := by dsimp [d₀]; linarith
  let Ω : Set ℂ := {ζ : ℂ | d₀ < ζ.re}
  have hΩ_conv : Convex ℝ Ω := convex_halfPlane_gt d₀
  have hΩ_sub : Ω ⊆ evansDomain s κ := fun ζ (hζ : d₀ < ζ.re) ↦
    halfPlane_subset_evansDomain hs hκ (hd₀_gt.trans hζ)
  have hf_an : AnalyticOnNhd ℂ (evansFunctionS1 α κ) Ω :=
    (analyticOnNhd_evansFunctionS1 hα₀ hα₁ hκ).mono hΩ_sub
  let K : Set ℂ := {ζ : ℂ | d_l ≤ ζ.re ∧ ‖ζ - (d_l : ℂ)‖ ≤ r}
  have hK_sub_Ω : K ⊆ Ω := fun z hz ↦ hd₀_lt.trans_le hz.1
  let d_mid : ℝ := (d₀ + d_l) / 2
  let U : Set ℂ := {ζ : ℂ | d_mid < ζ.re ∧ ‖ζ - (d_l : ℂ)‖ < r + 1}
  let K_big : Set ℂ := {ζ : ℂ | d_mid ≤ ζ.re ∧ ‖ζ - (d_l : ℂ)‖ ≤ r + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hU_conv : Convex ℝ U := by
    convert (convex_halfPlane_gt d_mid).inter (convex_ball (d_l : ℂ) (r + 1)) using 1
    ext ζ; simp [U, Metric.mem_ball, dist_eq_norm]
  have hKbig_comp : IsCompact K_big :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
      ((Metric.isBounded_closedBall (x := (d_l : ℂ)) (r := r + 1)).subset fun z hz ↦ by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2)
  have hKbig_sub_Ω : K_big ⊆ Ω := fun z hz ↦
    (show d₀ < d_mid by dsimp [d_mid]; linarith).trans_le hz.1
  have hK_sub_U : K ⊆ U := fun z hz ↦
    ⟨(show d_mid < d_l by dsimp [d_mid]; linarith).trans_le hz.1, by linarith [hz.2]⟩
  have hU_sub_Kbig : U ⊆ K_big := fun z hz ↦ ⟨hz.1.le, hz.2.le⟩
  have hγK : ∀ t ∈ Set.uIcc 0 (2 * r + Real.pi), contourC1 d_l r t ∈ K := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
    rcases le_or_gt t (2 * r) with hle | hgt
    · rw [contourC1_of_le hle]
      refine ⟨by simp, ?_⟩
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith [ht.1]⟩
    · rw [contourC1_of_gt hgt]
      refine ⟨?_, ?_⟩
      · rw [circleMap, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
        have hcos : 0 ≤ Real.cos (t - 2 * r - Real.pi / 2) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [ht.2]⟩
        linarith [mul_nonneg hr_pos.le hcos]
      · rw [circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hc0_mem_Ω : contourC1 d_l r 0 ∈ Ω := hK_sub_Ω (hγK 0 left_mem_uIcc)
  have hfin_zeros : {z ∈ K_big | evansFunctionS1 α κ z = 0}.Finite :=
    hf_an.finite_setOf_mem_and_eq_zero_of_isCompact hΩ_conv.isPreconnected hc0_mem_Ω
      (havoid 0 left_mem_uIcc) hKbig_comp hKbig_sub_Ω
  classical
  let S : Finset ℂ := hfin_zeros.toFinset
  have hpw := isPiecewiseC1On_contourC1 (d_l := d_l) hr_pos.le
  have hcl := contourC1_closed (d_l := d_l) hr_pos.le
  have hγU : ∀ t ∈ Set.uIcc 0 (2 * r + Real.pi), contourC1 d_l r t ∈ U := fun t ht ↦
    hK_sub_U (hγK t ht)
  have hnull : TauCeti.Contour.IsNullHomologous (contourC1 d_l r) 0 (2 * r + Real.pi) U :=
    TauCeti.Contour.isNullHomologous_of_starConvex
      (hU_conv.starConvex (hγU 0 left_mem_uIcc)) hpw hcl hγU
  have hAP := TauCeti.Contour.argumentPrinciple_nullHomologous_of_analyticOnNhd
    hU_open (hf_an.mono (hU_sub_Kbig.trans hKbig_sub_Ω))
    (fun z hzU hz0 ↦ hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig hzU, hz0⟩)
    hpw hγU hcl havoid hnull
  have h2pi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  rw [hAP, inv_mul_cancel_left₀ h2pi_ne] at harg
  obtain ⟨hwind_in, hwind_out⟩ := windingNumber_contourC1 hdl_neg hr
  have hK_split : ∀ z ∈ K, z ∈ contourC1 d_l r '' Set.uIcc 0 (2 * r + Real.pi) ∨
      z ∈ openHalfDiscC1 d_l r := by
    intro z ⟨hre, hnorm⟩
    rcases lt_or_eq_of_le hre with hre_lt | hre_eq
    · rcases lt_or_eq_of_le hnorm with hnorm_lt | hnorm_eq
      · exact Or.inr ⟨hre_lt, hnorm_lt⟩
      · left
        let w := z - (d_l : ℂ)
        have hw_re : 0 < w.re := by simp [w, sub_pos.mpr hre_lt]
        have harg_lt : |w.arg| < Real.pi / 2 :=
          Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hw_re)
        let t := 2 * r + Real.pi / 2 + w.arg
        have ht_gt : 2 * r < t := by dsimp [t]; linarith [(abs_lt.mp harg_lt).1]
        have ht_le : t ≤ 2 * r + Real.pi := by dsimp [t]; linarith [(abs_lt.mp harg_lt).2]
        have ht_mem : t ∈ Set.uIcc 0 (2 * r + Real.pi) := by
          rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith, ht_le⟩
        refine ⟨t, ht_mem, ?_⟩
        rw [contourC1_of_gt ht_gt, show t - 2 * r - Real.pi / 2 = w.arg by dsimp [t]; ring,
          circleMap, ← hnorm_eq, Complex.norm_mul_exp_arg_mul_I]
        simp
    · left
      have him_abs : |z.im| ≤ r := by
        have heq : z - (d_l : ℂ) = (z.im : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [← hre_eq]
        rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at hnorm
        exact hnorm
      let t := r - z.im
      have ht0 : 0 ≤ t := by dsimp [t]; linarith [(abs_le.mp him_abs).2]
      have ht2r : t ≤ 2 * r := by dsimp [t]; linarith [(abs_le.mp him_abs).1]
      have ht_mem : t ∈ Set.uIcc 0 (2 * r + Real.pi) := by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
        exact ⟨ht0, by linarith [Real.pi_pos]⟩
      refine ⟨t, ht_mem, ?_⟩
      rw [contourC1_of_le ht2r]
      apply Complex.ext <;> simp [t, ← hre_eq]
  have hS_wind : ∀ z ∈ S,
      TauCeti.Contour.windingNumber (contourC1 d_l r) 0 (2 * r + Real.pi) z *
        (analyticOrderNatAt (evansFunctionS1 α κ) z : ℂ) =
      if z ∈ openHalfDiscC1 d_l r then (analyticOrderNatAt (evansFunctionS1 α κ) z : ℂ) else 0 := by
    intro z hzS
    have hz0 : evansFunctionS1 α κ z = 0 := (hfin_zeros.mem_toFinset.mp hzS).2
    by_cases hzK : z ∈ K
    · rcases hK_split z hzK with ⟨t, ht, rfl⟩ | hz_in
      · exact absurd hz0 (havoid t ht)
      · rw [ite_eq_left hz_in, hwind_in z hz_in, one_mul]
    · have hz_not_in : z ∉ openHalfDiscC1 d_l r := fun hin ↦ hzK ⟨hin.1.le, hin.2.le⟩
      have hz_out : z.re < d_l ∨ r < ‖z - (d_l : ℂ)‖ := by
        simp only [K, Set.mem_ofPred_eq, not_and_or, not_le] at hzK; exact hzK
      rw [ite_eq_right hz_not_in, hwind_out z hz_out, zero_mul]
  rw [Finset.sum_congr rfl hS_wind, ← Finset.sum_filter] at harg
  let S_in := S.filter (· ∈ openHalfDiscC1 d_l r)
  have hsum_nat : ∑ z ∈ S_in, analyticOrderNatAt (evansFunctionS1 α κ) z = 1 := by
    exact_mod_cast harg
  have h0_in : (0 : ℂ) ∈ openHalfDiscC1 d_l r := by
    simp only [openHalfDiscC1, Set.mem_ofPred_eq, Complex.zero_re, zero_sub, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg hdl_neg]
    exact ⟨hdl_neg, hr⟩
  have h0_zero : evansFunctionS1 α κ 0 = 0 := evansFunctionS1_zero hα₀ hα₁ hκ
  have h0_K : (0 : ℂ) ∈ K := ⟨hdl_neg.le, by
    simp [Complex.norm_real, abs_of_neg hdl_neg, hr.le]⟩
  have h0_Sin : (0 : ℂ) ∈ S_in :=
    Finset.mem_filter.mpr ⟨hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig (hK_sub_U h0_K), h0_zero⟩,
      h0_in⟩
  have hpos_ord : ∀ z ∈ S_in, 1 ≤ analyticOrderNatAt (evansFunctionS1 α κ) z := by
    intro z hz_Sin
    have hzS : z ∈ S := (Finset.mem_filter.mp hz_Sin).1
    have hz_in : z ∈ openHalfDiscC1 d_l r := (Finset.mem_filter.mp hz_Sin).2
    have hz0 : evansFunctionS1 α κ z = 0 := (hfin_zeros.mem_toFinset.mp hzS).2
    have hz_U : z ∈ U := hK_sub_U ⟨hz_in.1.le, hz_in.2.le⟩
    have hne_top : analyticOrderAt (evansFunctionS1 α κ) z ≠ ⊤ :=
      TauCeti.analyticOrderAt_ne_top_of_zeros_subset hU_open hz_U
        (fun w hwU hw0 ↦ hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig hwU, hw0⟩)
    have hne0 : analyticOrderAt (evansFunctionS1 α κ) z ≠ 0 := fun h0_ord ↦
      ((hf_an z (hKbig_sub_Ω (hU_sub_Kbig hz_U))).analyticOrderAt_eq_zero.mp h0_ord) hz0
    by_contra! hlt1
    have h0_ord : analyticOrderNatAt (evansFunctionS1 α κ) z = 0 := Nat.lt_one_iff.mp hlt1
    have hcast := Nat.cast_analyticOrderNatAt hne_top
    rw [h0_ord, Nat.cast_zero] at hcast
    exact hne0 hcast.symm
  have hord0_eq1 : analyticOrderNatAt (evansFunctionS1 α κ) 0 = 1 :=
    le_antisymm
      (by rw [← hsum_nat]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0_Sin)
      (hpos_ord 0 h0_Sin)
  have h0_U : (0 : ℂ) ∈ U := hK_sub_U h0_K
  have h0_an : AnalyticAt ℂ (evansFunctionS1 α κ) 0 := hf_an 0 (hKbig_sub_Ω (hU_sub_Kbig h0_U))
  have h0_ne_top : analyticOrderAt (evansFunctionS1 α κ) 0 ≠ ⊤ :=
    TauCeti.analyticOrderAt_ne_top_of_zeros_subset hU_open h0_U
      (fun w hwU hw0 ↦ hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig hwU, hw0⟩)
  have hderiv_ne : deriv (evansFunctionS1 α κ) 0 ≠ 0 := by
    rw [← h0_an.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero]
    have hsub0 : (fun z ↦ evansFunctionS1 α κ z - evansFunctionS1 α κ 0) = evansFunctionS1 α κ :=
      funext fun z ↦ by rw [h0_zero, sub_zero]
    rw [hsub0, ← Nat.cast_analyticOrderNatAt h0_ne_top, hord0_eq1, Nat.cast_one]
  refine ⟨hderiv_ne, hord0_eq1, fun ζ hζ_re hζ_norm hζ0 ↦ ?_⟩
  have hζK : ζ ∈ K := ⟨hζ_re, hζ_norm⟩
  rcases hK_split ζ hζK with ⟨t, ht, rfl⟩ | hζ_in
  · exact absurd hζ0 (havoid t ht)
  · have hζ_Sin : ζ ∈ S_in := Finset.mem_filter.mpr
      ⟨hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig (hK_sub_U hζK), hζ0⟩, hζ_in⟩
    by_contra hne
    have htwo : 2 ≤ ∑ z ∈ S_in, analyticOrderNatAt (evansFunctionS1 α κ) z := by
      have hpair : ({0, ζ} : Finset ℂ) ⊆ S_in := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact h0_Sin
        · rw [Finset.mem_singleton.mp hw']; exact hζ_Sin
      calc 2 = 1 + 1 := rfl
        _ ≤ analyticOrderNatAt (evansFunctionS1 α κ) 0 +
              analyticOrderNatAt (evansFunctionS1 α κ) ζ :=
            add_le_add (hpos_ord 0 h0_Sin) (hpos_ord ζ hζ_Sin)
        _ = ∑ z ∈ ({0, ζ} : Finset ℂ), analyticOrderNatAt (evansFunctionS1 α κ) z := by
            rw [Finset.sum_pair (Ne.symm hne)]
        _ ≤ ∑ z ∈ S_in, analyticOrderNatAt (evansFunctionS1 α κ) z :=
            Finset.sum_le_sum_of_subset hpair
    linarith

/-- **$C_2$ Argument Principle Spectral-Stability Theorem (`main.tex` lines 637–665, Fig. 8(B))**:
Let $\alpha \in (0, 1)$, $\kappa > 0$, and $0 < r_i < r_o$. Suppose `evansFunctionS1 α κ` is
nonvanishing along `contourC2 r_i r_o` and its logarithmic-derivative contour integral along
`contourC2 r_i r_o` equals $0$ (winding number $0$ of the image curve $D(C_2)$ around the origin).
Then:
1. `evansFunctionS1 α κ` has **no zeros** anywhere in `openHalfAnnulusC2 r_i r_o`;
2. For every $\zeta \in \mathrm{openHalfAnnulusC2}(r_i, r_o)$, there exists **no** nontrivial
   $L^2(\mathbb{R})$ eigenmode and **no** nontrivial bounded eigenmode satisfying
   `IsSmoothHalfLineEigenmodeS1 α κ ζ y`. -/
theorem evansFunctionS1_contourC2_no_eigenmode {α κ r_i r_o : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) (hri : 0 < r_i) (hio : r_i < r_o)
    (havoid : ∀ t ∈ Set.uIcc 0 (2 * Real.pi + 2 * (r_o - r_i)),
      evansFunctionS1 α κ (contourC2 r_i r_o t) ≠ 0)
    (harg : ∫ t in (0 : ℝ)..(2 * Real.pi + 2 * (r_o - r_i)),
      deriv (contourC2 r_i r_o) t • logDeriv (evansFunctionS1 α κ) (contourC2 r_i r_o t) = 0) :
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o, evansFunctionS1 α κ ζ ≠ 0) ∧
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o,
      ¬∃ y : ℝ → Fin 3 → ℂ,
        IsSmoothHalfLineEigenmodeS1 α κ ζ y ∧ MemLp y 2 volume ∧ ∃ z ≠ 0, y z ≠ 0) ∧
    (∀ ζ ∈ openHalfAnnulusC2 r_i r_o,
      ¬∃ y : ℝ → Fin 3 → ℂ,
        IsSmoothHalfLineEigenmodeS1 α κ ζ y ∧
          (∃ B : ℝ, ∀ z ≠ 0, ‖y z‖ ≤ B) ∧ ∃ z ≠ 0, y z ≠ 0) := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  have hbp_neg : -s ^ 2 / (4 * κ) < 0 := branchPoint_neg hs.ne hκ
  let d₀ : ℝ := (-s ^ 2 / (4 * κ)) / 2
  have hd₀_neg : d₀ < 0 := by dsimp [d₀]; linarith
  let d_outer : ℝ := (-s ^ 2 / (4 * κ)) * 3 / 4
  let Ω : Set ℂ := {ζ : ℂ | d_outer < ζ.re}
  have hΩ_conv : Convex ℝ Ω := convex_halfPlane_gt d_outer
  have hΩ_sub : Ω ⊆ evansDomain s κ := fun ζ (hζ : d_outer < ζ.re) ↦
    halfPlane_subset_evansDomain hs hκ
      ((show -s ^ 2 / (4 * κ) < d_outer by dsimp [d_outer]; linarith).trans hζ)
  have hf_an : AnalyticOnNhd ℂ (evansFunctionS1 α κ) Ω :=
    (analyticOnNhd_evansFunctionS1 hα₀ hα₁ hκ).mono hΩ_sub
  let U : Set ℂ := {ζ : ℂ | d₀ < ζ.re ∧ ‖ζ‖ < r_o + 1}
  let K_big : Set ℂ := {ζ : ℂ | d₀ ≤ ζ.re ∧ ‖ζ‖ ≤ r_o + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hU_conv : Convex ℝ U := by
    convert (convex_halfPlane_gt d₀).inter (convex_ball (0 : ℂ) (r_o + 1)) using 1
    ext ζ; simp [U, Metric.mem_ball, dist_zero_right]
  have hKbig_comp : IsCompact K_big :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_norm continuous_const))
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r_o + 1)).subset fun z hz ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz.2)
  have hKbig_sub_Ω : K_big ⊆ Ω := fun z hz ↦
    (show d_outer < d₀ by dsimp [d_outer, d₀]; linarith).trans_le hz.1
  have hU_sub_Kbig : U ⊆ K_big := fun z hz ↦ ⟨hz.1.le, hz.2.le⟩
  let K := closedHalfAnnulusC2Region r_i r_o
  have hK_sub_U : K ⊆ U := fun z hz ↦ ⟨hd₀_neg.trans_le hz.1, by linarith [hz.2.2]⟩
  let T := 2 * Real.pi + 2 * (r_o - r_i)
  have hc0_mem_Ω : contourC2 r_i r_o 0 ∈ Ω :=
    hKbig_sub_Ω (hU_sub_Kbig (hK_sub_U
      (contourC2_mem_closedHalfAnnulusC2Region hri.le hio.le left_mem_uIcc)))
  have hfin_zeros : {z ∈ K_big | evansFunctionS1 α κ z = 0}.Finite :=
    hf_an.finite_setOf_mem_and_eq_zero_of_isCompact hΩ_conv.isPreconnected hc0_mem_Ω
      (havoid 0 left_mem_uIcc) hKbig_comp hKbig_sub_Ω
  classical
  let S : Finset ℂ := hfin_zeros.toFinset
  have hpw := isPiecewiseC1On_contourC2 hio.le
  have hcl := contourC2_closed hio.le
  have hγU : ∀ t ∈ Set.uIcc 0 T, contourC2 r_i r_o t ∈ U := fun t ht ↦
    hK_sub_U (contourC2_mem_closedHalfAnnulusC2Region hri.le hio.le ht)
  have hnull : TauCeti.Contour.IsNullHomologous (contourC2 r_i r_o) 0 T U :=
    TauCeti.Contour.isNullHomologous_of_starConvex
      (hU_conv.starConvex (hγU 0 left_mem_uIcc)) hpw hcl hγU
  have hAP := TauCeti.Contour.argumentPrinciple_nullHomologous_of_analyticOnNhd
    hU_open (hf_an.mono (hU_sub_Kbig.trans hKbig_sub_Ω))
    (fun z hzU hz0 ↦ hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig hzU, hz0⟩)
    hpw hγU hcl havoid hnull
  rw [hAP] at harg
  have h2pi_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hsum_zero_c :
      ∑ z ∈ S, TauCeti.Contour.windingNumber (contourC2 r_i r_o) 0 T z *
        (analyticOrderNatAt (evansFunctionS1 α κ) z : ℂ) = 0 :=
    (mul_eq_zero.mp harg).resolve_left h2pi_ne
  obtain ⟨hwind_in, hwind_out⟩ := windingNumber_contourC2 hri hio
  have hK_split : ∀ z ∈ K, z ∈ contourC2 r_i r_o '' Set.uIcc 0 T ∨
      z ∈ openHalfAnnulusC2 r_i r_o := by
    intro z ⟨hre, hnorm_ge, hnorm_le⟩
    rcases lt_or_eq_of_le hre with hre_pos | hre_eq
    · rcases lt_or_eq_of_le hnorm_ge with hgt_i | heq_i
      · rcases lt_or_eq_of_le hnorm_le with hlt_o | heq_o
        · exact Or.inr ⟨hre_pos, hgt_i, hlt_o⟩
        · left
          have harg_lt : |z.arg| < Real.pi / 2 :=
            Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hre_pos)
          let t := z.arg + Real.pi / 2
          have ht0 : 0 ≤ t := by dsimp [t]; linarith [(abs_lt.mp harg_lt).1]
          have ht_pi : t ≤ Real.pi := by dsimp [t]; linarith [(abs_lt.mp harg_lt).2]
          have ht_mem : t ∈ Set.uIcc 0 T := by
            rw [Set.uIcc_of_le (by dsimp [T]; linarith [Real.pi_pos])]
            exact ⟨ht0, by dsimp [T]; linarith⟩
          refine ⟨t, ht_mem, ?_⟩
          rw [contourC2_def, ite_eq_left ht_pi, show t - Real.pi / 2 = z.arg by dsimp [t]; ring,
            circleMap, zero_add, ← heq_o, Complex.norm_mul_exp_arg_mul_I]
      · left
        have harg_lt : |z.arg| < Real.pi / 2 :=
          Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hre_pos)
        let t := Real.pi + (r_o - r_i) + (Real.pi / 2 - z.arg)
        have ht_gt2 : Real.pi + (r_o - r_i) < t := by dsimp [t]; linarith [(abs_lt.mp harg_lt).2]
        have ht_le3 : t ≤ 2 * Real.pi + (r_o - r_i) := by
          dsimp [t]; linarith [(abs_lt.mp harg_lt).1]
        have ht_mem : t ∈ Set.uIcc 0 T := by
          rw [Set.uIcc_of_le (by dsimp [T]; linarith [Real.pi_pos])]
          exact ⟨by linarith [Real.pi_pos], by dsimp [T]; linarith⟩
        refine ⟨t, ht_mem, ?_⟩
        rw [contourC2_def, ite_eq_right (by linarith), ite_eq_right (not_le.mpr ht_gt2),
          ite_eq_left ht_le3,
          show Real.pi / 2 - (t - (Real.pi + (r_o - r_i))) = z.arg by dsimp [t]; ring,
          circleMap, zero_add, heq_i, Complex.norm_mul_exp_arg_mul_I]
    · left
      have hz_eq_im : z = (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [← hre_eq]
      have him_abs : r_i ≤ |z.im| ∧ |z.im| ≤ r_o := by
        rw [hz_eq_im, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          at hnorm_ge hnorm_le
        exact ⟨hnorm_ge, hnorm_le⟩
      rcases le_or_gt 0 z.im with him_nn | him_neg
      · rw [abs_of_nonneg him_nn] at him_abs
        let t := Real.pi + (r_o - z.im)
        have ht_ge1 : Real.pi ≤ t := by dsimp [t]; linarith [him_abs.2]
        have ht_le2 : t ≤ Real.pi + (r_o - r_i) := by dsimp [t]; linarith [him_abs.1]
        have ht_mem : t ∈ Set.uIcc 0 T := by
          rw [Set.uIcc_of_le (by dsimp [T]; linarith [Real.pi_pos])]
          exact ⟨by linarith [Real.pi_pos], by dsimp [T]; linarith [Real.pi_pos]⟩
        refine ⟨t, ht_mem, ?_⟩
        rcases eq_or_lt_of_le ht_ge1 with ht_eq1 | ht_gt1
        · have him_ro : z.im = r_o := by dsimp [t] at ht_eq1; linarith
          rw [← ht_eq1, contourC2_def, ite_eq_left le_rfl,
            show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, circleMap, zero_add,
            show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by
              push_cast; ring,
            Complex.exp_pi_div_two_mul_I, hz_eq_im, him_ro]
        · rw [contourC2_def, ite_eq_right (not_le.mpr ht_gt1), ite_eq_left ht_le2, hz_eq_im]
          dsimp [t]; push_cast; ring
      · rw [abs_of_neg him_neg] at him_abs
        let t := 2 * Real.pi + (r_o - r_i) + (-z.im - r_i)
        have ht_ge3 : 2 * Real.pi + (r_o - r_i) ≤ t := by dsimp [t]; linarith [him_abs.1]
        have ht_le4 : t ≤ T := by dsimp [t, T]; linarith [him_abs.2]
        have ht_mem : t ∈ Set.uIcc 0 T := by
          rw [Set.uIcc_of_le (by dsimp [T]; linarith [Real.pi_pos])]
          exact ⟨by linarith [Real.pi_pos], ht_le4⟩
        refine ⟨t, ht_mem, ?_⟩
        rcases eq_or_lt_of_le ht_ge3 with ht_eq3 | ht_gt3
        · have him_ri : z.im = -r_i := by dsimp [t] at ht_eq3; linarith
          rw [← ht_eq3, contourC2_def, ite_eq_right (by linarith [Real.pi_pos]),
            ite_eq_right (by linarith [Real.pi_pos]), ite_eq_left le_rfl,
            show Real.pi / 2 - (2 * Real.pi + (r_o - r_i) - (Real.pi + (r_o - r_i))) =
              -(Real.pi / 2) by ring,
            circleMap, zero_add,
            show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -((Real.pi : ℂ) / 2 * Complex.I) by
              push_cast; ring,
            Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I_eq, hz_eq_im, him_ri]
          push_cast; ring
        · rw [contourC2_def, ite_eq_right (by linarith [Real.pi_pos]),
            ite_eq_right (by linarith [Real.pi_pos]), ite_eq_right (not_le.mpr ht_gt3), hz_eq_im]
          dsimp [t]; push_cast; ring
  have hS_wind : ∀ z ∈ S,
      TauCeti.Contour.windingNumber (contourC2 r_i r_o) 0 T z *
        (analyticOrderNatAt (evansFunctionS1 α κ) z : ℂ) =
      if z ∈ openHalfAnnulusC2 r_i r_o then
        (analyticOrderNatAt (evansFunctionS1 α κ) z : ℂ)
      else 0 := by
    intro z hzS
    have hz0 : evansFunctionS1 α κ z = 0 := (hfin_zeros.mem_toFinset.mp hzS).2
    by_cases hzK : z ∈ K
    · rcases hK_split z hzK with ⟨t, ht, rfl⟩ | hz_in
      · exact absurd hz0 (havoid t ht)
      · rw [ite_eq_left hz_in, hwind_in z hz_in, one_mul]
    · have hz_not_in : z ∉ openHalfAnnulusC2 r_i r_o := fun hin ↦
        hzK ⟨hin.1.le, hin.2.1.le, hin.2.2.le⟩
      rw [ite_eq_right hz_not_in, hwind_out z hzK, zero_mul]
  rw [Finset.sum_congr rfl hS_wind, ← Finset.sum_filter] at hsum_zero_c
  let S_in := S.filter (· ∈ openHalfAnnulusC2 r_i r_o)
  have hsum_nat : ∑ z ∈ S_in, analyticOrderNatAt (evansFunctionS1 α κ) z = 0 := by
    exact_mod_cast hsum_zero_c
  have hno_zeros : ∀ ζ ∈ openHalfAnnulusC2 r_i r_o, evansFunctionS1 α κ ζ ≠ 0 := by
    intro ζ hζ_in hζ0
    have hζ_U : ζ ∈ U := hK_sub_U ⟨hζ_in.1.le, hζ_in.2.1.le, hζ_in.2.2.le⟩
    have hζ_Sin : ζ ∈ S_in := Finset.mem_filter.mpr
      ⟨hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig hζ_U, hζ0⟩, hζ_in⟩
    have hord_zero : analyticOrderNatAt (evansFunctionS1 α κ) ζ = 0 :=
      Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hζ_Sin).trans hsum_nat.le)
    have hne_top : analyticOrderAt (evansFunctionS1 α κ) ζ ≠ ⊤ :=
      TauCeti.analyticOrderAt_ne_top_of_zeros_subset hU_open hζ_U
        (fun w hwU hw0 ↦ hfin_zeros.mem_toFinset.mpr ⟨hU_sub_Kbig hwU, hw0⟩)
    have hcast := Nat.cast_analyticOrderNatAt hne_top
    rw [hord_zero, Nat.cast_zero] at hcast
    have hne0 : evansFunctionS1 α κ ζ ≠ 0 :=
      (hf_an ζ (hKbig_sub_Ω (hU_sub_Kbig hζ_U))).analyticOrderAt_eq_zero.mp hcast.symm
    exact hne0 hζ0
  refine ⟨hno_zeros, fun ζ hζ h_ex ↦ hno_zeros ζ hζ ?_, fun ζ hζ h_ex ↦ hno_zeros ζ hζ ?_⟩
  · exact (evansFunctionS1_eq_zero_iff_exists_memLp_eigenmode hα₀ hα₁ hκ hζ.1).mpr h_ex
  · exact (evansFunctionS1_eq_zero_iff_exists_bdd_eigenmode hα₀ hα₁ hκ hζ.1).mpr h_ex

end Papers.arxiv_2103_00756

end
