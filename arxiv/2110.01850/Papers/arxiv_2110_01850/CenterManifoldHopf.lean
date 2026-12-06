module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antony R. Humphries, Bernd Krauskopf,
   Stefan Ruschel, Jan Sieber, "Nonlinear effects of instantaneous and delayed state dependence
   in a delayed feedback loop", arXiv:2110.01850 (arXiv:2110.01850v3),
   https://arxiv.org/abs/2110.01850, DOI: https://doi.org/10.3934/dcdsb.2022042. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_01850.CenterManifoldDynamics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Trajectory-Level Hopf Stability and Instability for the Truncated Center-Manifold ODE

Local Lyapunov stability ($b \ge 1 / 3$), forward-time local asymptotic stability ($b > 1 / 3$,
supercritical Hopf), and Chetaev exit instability ($b < 1 / 3$, subcritical Hopf) of the
equilibrium `(0, 0)` for the truncated center-manifold ODE
$\ddot{y} = p y + 2 y \dot{y} + (2 / 3 - 2 b) \dot{y}^2$ ($q = 0$, $p < 0$) studied by
Humphries, Krauskopf, Ruschel, and Sieber (`arXiv:2110.01850v3`), formalized under standard Lean
axioms via `cmf2HopfLyapunovFn`.

## Main declarations

* `cmf2Hopf_lyapunov_stable_of_ge_third`: local Lyapunov stability on $[t_0, T]$ for $b \ge 1 / 3$.
* `cmf2Hopf_asymptotic_stable_of_gt_third`: forward-time local asymptotic stability on
  $[t_0, \infty)$ for $b > 1 / 3$.
* `cmf2Hopf_instability_of_lt_third`: Chetaev exit instability on $[t_0, T]$ and $[t_0, \infty)$
  for $b < 1 / 3$.

## Source correspondence

- Source file: `hkrs_sdDDE_arXiv2.tex` (`arXiv:2110.01850v3`), Section 4.1, Eqs. (17)–(19).
-/

public section

namespace Papers.arxiv_2110_01850

open Filter Real Set
open scoped Topology

section HopfStabilityAndInstability

private lemma neg_log_one_sub_sub_ge_sq_div_three' {u : ℝ} (hu : |u| ≤ 1 / 2) :
    u ^ 2 / 3 ≤ -Real.log (1 - u) - u := by
  let ϕ : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - x - x ^ 2 / 3
  have hd : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt ϕ (x * (1 + 2 * x) / (3 * (1 - x))) x := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hlog := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1x).neg
    have hlin := (hlog.sub (hasDerivAt_id x)).sub (((hasDerivAt_id x).pow 2).div_const 3)
    refine hlin.congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    field_simp [h1x]
    ring
  have hcont : ContinuousOn ϕ (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  rcases le_total u 0 with hle | hge
  · have hanti : AntitoneOn ϕ (Set.Icc (-(1 / 2 : ℝ)) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcont.mono (Set.Icc_subset_Icc_right (by norm_num : (0 : ℝ) ≤ 1 / 2)))
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Icc] at hx
        exact (hd x ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        rw [(hd x ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.1])) (by linarith [hx.2])
    have h0 := hanti ⟨(abs_le.mp hu).1, hle⟩ ⟨by norm_num, le_rfl⟩ hle
    dsimp [ϕ] at h0
    simp only [sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at h0
    linarith
  · have hmono : MonotoneOn ϕ (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hcont.mono (Set.Icc_subset_Icc_left (by norm_num : -(1 / 2 : ℝ) ≤ 0)))
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Icc] at hx
        exact (hd x ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hx.1.le,
          hx.2.le⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        rw [(hd x ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hx.1.le, hx.2.le⟩).deriv]
        exact div_nonneg (mul_nonneg hx.1.le (by linarith [hx.1])) (by linarith [hx.2])
    have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hge, (abs_le.mp hu).2⟩ hge
    dsimp [ϕ] at h0
    simp only [sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at h0
    linarith

private lemma neg_log_one_sub_sub_le_sq {u : ℝ} (hu : |u| ≤ 1 / 2) :
    -Real.log (1 - u) - u ≤ u ^ 2 := by
  let ψ : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - x - x ^ 2
  have hd : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt ψ (x * (2 * x - 1) / (1 - x)) x := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hlog := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1x).neg
    have hlin := (hlog.sub (hasDerivAt_id x)).sub ((hasDerivAt_id x).pow 2)
    refine hlin.congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    field_simp [h1x]
    ring
  have hcont : ContinuousOn ψ (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  rcases le_total u 0 with hle | hge
  · have hmono : MonotoneOn ψ (Set.Icc (-(1 / 2 : ℝ)) 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hcont.mono (Set.Icc_subset_Icc_right (by norm_num : (0 : ℝ) ≤ 1 / 2)))
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Icc] at hx
        exact (hd x ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        rw [(hd x ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩).deriv]
        exact div_nonneg
          (mul_nonneg_of_nonpos_of_nonpos hx.2.le (by linarith [hx.2])) (by linarith [hx.2])
    have h0 := hmono ⟨(abs_le.mp hu).1, hle⟩ ⟨by norm_num, le_rfl⟩ hle
    dsimp [ψ] at h0
    simp only [sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h0
    linarith
  · have hanti : AntitoneOn ψ (Set.Icc 0 (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcont.mono (Set.Icc_subset_Icc_left (by norm_num : -(1 / 2 : ℝ) ≤ 0)))
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Icc] at hx
        exact (hd x ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hx.1.le,
          hx.2.le⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        rw [(hd x ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hx.1.le, hx.2.le⟩).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hx.1.le (by linarith [hx.2])) (by linarith [hx.2])
    have h0 := hanti ⟨le_rfl, by norm_num⟩ ⟨hge, (abs_le.mp hu).2⟩ hge
    dsimp [ψ] at h0
    simp only [sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h0
    linarith

private lemma hopf_cubic_quartic_poly_bound' {P S c R y w : ℝ} (hP : 0 < P) (hS : 0 < S)
    (hR : 0 < R) (hR_lt_1 : R < 1) (hy : |y| ≤ R / S) (hw : |w| ≤ R) :
    |(4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3) +
        (c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w) + (2 * c ^ 2 / P ^ 3) * w ^ 4| ≤
      ((4 * |c| / P ^ 2) * (1 / S + 2 / 3 * P / S ^ 3) +
        (|c| / P ^ 3) * (7 / S + P / S ^ 3) + 2 * c ^ 2 / P ^ 3) * R ^ 3 := by
  have hR3 : R ^ 4 ≤ R ^ 3 := by
    have hmul : R ^ 3 * R ≤ R ^ 3 * 1 := mul_le_mul_of_nonneg_left hR_lt_1.le (pow_nonneg hR.le 3)
    linarith [show R ^ 3 * R = R ^ 4 by ring]
  have hyw2 : |y * w ^ 2| ≤ (1 / S) * R ^ 3 := by
    rw [abs_mul, abs_pow]
    calc |y| * |w| ^ 2 ≤ (R / S) * R ^ 2 :=
          mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg w) hw 2) (by positivity) (by positivity)
      _ = (1 / S) * R ^ 3 := by ring
  have hy3 : |y ^ 3| ≤ (1 / S ^ 3) * R ^ 3 := by
    rw [abs_pow]
    calc |y| ^ 3 ≤ (R / S) ^ 3 := pow_le_pow_left₀ (abs_nonneg y) hy 3
      _ = (1 / S ^ 3) * R ^ 3 := by ring
  have hyw3 : |y * w ^ 3| ≤ (1 / S) * R ^ 3 := by
    rw [abs_mul, abs_pow]
    calc |y| * |w| ^ 3 ≤ (R / S) * R ^ 3 :=
          mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg w) hw 3) (by positivity) (by positivity)
      _ = (1 / S) * R ^ 4 := by ring
      _ ≤ (1 / S) * R ^ 3 := mul_le_mul_of_nonneg_left hR3 (by positivity)
  have hy3w : |y ^ 3 * w| ≤ (1 / S ^ 3) * R ^ 3 := by
    rw [abs_mul, abs_pow]
    calc |y| ^ 3 * |w| ≤ (R / S) ^ 3 * R :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy 3) hw (abs_nonneg w) (by positivity)
      _ = (1 / S ^ 3) * R ^ 4 := by ring
      _ ≤ (1 / S ^ 3) * R ^ 3 := mul_le_mul_of_nonneg_left hR3 (by positivity)
  have hw4 : |w ^ 4| ≤ R ^ 3 := by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg w) hw 4).trans hR3
  have hterm1 : |(4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3)| ≤
      (4 * |c| / P ^ 2) * (1 / S + 2 / 3 * P / S ^ 3) * R ^ 3 := by
    rw [abs_mul]
    have hcoeff : |4 * c / P ^ 2| = 4 * |c| / P ^ 2 := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hP]
    have h23 : |2 / 3 * P * y ^ 3| = (2 / 3 * P) * |y ^ 3| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / 3 * P)]
    have hsum : |y * w ^ 2 + 2 / 3 * P * y ^ 3| ≤ (1 / S + 2 / 3 * P / S ^ 3) * R ^ 3 := by
      calc |y * w ^ 2 + 2 / 3 * P * y ^ 3| ≤ |y * w ^ 2| + |2 / 3 * P * y ^ 3| := abs_add_le _ _
        _ = |y * w ^ 2| + (2 / 3 * P) * |y ^ 3| := by rw [h23]
        _ ≤ (1 / S) * R ^ 3 + (2 / 3 * P) * ((1 / S ^ 3) * R ^ 3) := by gcongr
        _ = (1 / S + 2 / 3 * P / S ^ 3) * R ^ 3 := by ring
    rw [hcoeff]
    calc (4 * |c| / P ^ 2) * |y * w ^ 2 + 2 / 3 * P * y ^ 3|
        ≤ (4 * |c| / P ^ 2) * ((1 / S + 2 / 3 * P / S ^ 3) * R ^ 3) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (4 * |c| / P ^ 2) * (1 / S + 2 / 3 * P / S ^ 3) * R ^ 3 := by ring
  have hterm2 : |(c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w)| ≤
      (|c| / P ^ 3) * (7 / S + P / S ^ 3) * R ^ 3 := by
    rw [abs_mul]
    have hcoeff : |c / P ^ 3| = |c| / P ^ 3 := by
      rw [abs_div, abs_pow, abs_of_pos hP]
    have hp1 : |7 * y * w ^ 3| = 7 * |y * w ^ 3| := by
      rw [show 7 * y * w ^ 3 = 7 * (y * w ^ 3) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 7)]
    have hp2 : |P * y ^ 3 * w| = P * |y ^ 3 * w| := by
      rw [show P * y ^ 3 * w = P * (y ^ 3 * w) by ring, abs_mul, abs_of_pos hP]
    have hsum : |7 * y * w ^ 3 + P * y ^ 3 * w| ≤ (7 / S + P / S ^ 3) * R ^ 3 := by
      calc |7 * y * w ^ 3 + P * y ^ 3 * w|
          ≤ |7 * y * w ^ 3| + |P * y ^ 3 * w| := abs_add_le _ _
        _ = 7 * |y * w ^ 3| + P * |y ^ 3 * w| := by rw [hp1, hp2]
        _ ≤ 7 * ((1 / S) * R ^ 3) + P * ((1 / S ^ 3) * R ^ 3) := by gcongr
        _ = (7 / S + P / S ^ 3) * R ^ 3 := by ring
    rw [hcoeff]
    calc (|c| / P ^ 3) * |7 * y * w ^ 3 + P * y ^ 3 * w|
        ≤ (|c| / P ^ 3) * ((7 / S + P / S ^ 3) * R ^ 3) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (|c| / P ^ 3) * (7 / S + P / S ^ 3) * R ^ 3 := by ring
  have hterm3 : |(2 * c ^ 2 / P ^ 3) * w ^ 4| ≤ (2 * c ^ 2 / P ^ 3) * R ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c ^ 2 / P ^ 3)]
    exact mul_le_mul_of_nonneg_left hw4 (by positivity)
  have hadd : |(4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3) +
        (c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w) + (2 * c ^ 2 / P ^ 3) * w ^ 4| ≤
      |(4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3)| +
        |(c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w)| + |(2 * c ^ 2 / P ^ 3) * w ^ 4| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc |(4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3) +
        (c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w) + (2 * c ^ 2 / P ^ 3) * w ^ 4|
      ≤ |(4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3)| +
          |(c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w)| + |(2 * c ^ 2 / P ^ 3) * w ^ 4| := hadd
    _ ≤ (4 * |c| / P ^ 2) * (1 / S + 2 / 3 * P / S ^ 3) * R ^ 3 +
          (|c| / P ^ 3) * (7 / S + P / S ^ 3) * R ^ 3 + (2 * c ^ 2 / P ^ 3) * R ^ 3 :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ((4 * |c| / P ^ 2) * (1 / S + 2 / 3 * P / S ^ 3) +
          (|c| / P ^ 3) * (7 / S + P / S ^ 3) + 2 * c ^ 2 / P ^ 3) * R ^ 3 := by ring

private lemma hopf_deriv_rem_bound' {P S c R y w : ℝ} (hP : 0 < P) (hS : 0 < S)
    (hden_ge : P / 2 ≤ P - 2 * w) (hy : |y| ≤ R / S) (hw : |w| ≤ R) :
    |16 * w ^ 5 / (P - 2 * w) - 42 * y ^ 2 * w ^ 3 - 2 * P * y ^ 4 * w -
        c * P * y ^ 3 * w ^ 2 - 37 * c * y * w ^ 4 - 8 * c ^ 2 * w ^ 5| ≤
      (32 / P + 42 / S ^ 2 + 2 * P / S ^ 4 + |c| * P / S ^ 3 + 37 * |c| / S + 8 * c ^ 2) *
        R ^ 5 := by
  have hR_nonneg : 0 ≤ R := (abs_nonneg w).trans hw
  have hw5 : |w ^ 5| ≤ R ^ 5 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hw 5
  have hq1 : |16 * w ^ 5 / (P - 2 * w)| ≤ (32 / P) * R ^ 5 := by
    rw [abs_div, abs_mul, show |(16 : ℝ)| = 16 by norm_num,
      abs_of_pos (by linarith : 0 < P - 2 * w)]
    calc 16 * |w ^ 5| / (P - 2 * w) ≤ 16 * R ^ 5 / (P / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw5 (by norm_num))
            (by linarith) hden_ge
      _ = (32 / P) * R ^ 5 := by ring
  have hy2w3 : |y ^ 2 * w ^ 3| ≤ (1 / S ^ 2) * R ^ 5 := by
    rw [abs_mul, abs_pow, abs_pow]
    calc |y| ^ 2 * |w| ^ 3 ≤ (R / S) ^ 2 * R ^ 3 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy 2)
            (pow_le_pow_left₀ (abs_nonneg _) hw 3) (by positivity) (by positivity)
      _ = (1 / S ^ 2) * R ^ 5 := by ring
  have hy4w : |y ^ 4 * w| ≤ (1 / S ^ 4) * R ^ 5 := by
    rw [abs_mul, abs_pow]
    calc |y| ^ 4 * |w| ≤ (R / S) ^ 4 * R :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy 4) hw (abs_nonneg _) (by positivity)
      _ = (1 / S ^ 4) * R ^ 5 := by ring
  have hy3w2 : |y ^ 3 * w ^ 2| ≤ (1 / S ^ 3) * R ^ 5 := by
    rw [abs_mul, abs_pow, abs_pow]
    calc |y| ^ 3 * |w| ^ 2 ≤ (R / S) ^ 3 * R ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy 3)
            (pow_le_pow_left₀ (abs_nonneg _) hw 2) (by positivity) (by positivity)
      _ = (1 / S ^ 3) * R ^ 5 := by ring
  have hyw4 : |y * w ^ 4| ≤ (1 / S) * R ^ 5 := by
    rw [abs_mul, abs_pow]
    calc |y| * |w| ^ 4 ≤ (R / S) * R ^ 4 :=
          mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg _) hw 4) (by positivity) (by positivity)
      _ = (1 / S) * R ^ 5 := by ring
  have ht2 : |42 * y ^ 2 * w ^ 3| ≤ 42 * ((1 / S ^ 2) * R ^ 5) := by
    rw [show 42 * y ^ 2 * w ^ 3 = 42 * (y ^ 2 * w ^ 3) by ring, abs_mul,
      show |(42 : ℝ)| = 42 by norm_num]
    gcongr
  have ht3 : |2 * P * y ^ 4 * w| ≤ 2 * P * ((1 / S ^ 4) * R ^ 5) := by
    rw [show 2 * P * y ^ 4 * w = (2 * P) * (y ^ 4 * w) by ring, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * P)]
    gcongr
  have ht4 : |c * P * y ^ 3 * w ^ 2| ≤ |c| * P * ((1 / S ^ 3) * R ^ 5) := by
    rw [show c * P * y ^ 3 * w ^ 2 = (c * P) * (y ^ 3 * w ^ 2) by ring, abs_mul, abs_mul,
      abs_of_pos hP]
    gcongr
  have ht5 : |37 * c * y * w ^ 4| ≤ 37 * |c| * ((1 / S) * R ^ 5) := by
    rw [show 37 * c * y * w ^ 4 = (37 * c) * (y * w ^ 4) by ring, abs_mul, abs_mul,
      show |(37 : ℝ)| = 37 by norm_num]
    gcongr
  have ht6 : |8 * c ^ 2 * w ^ 5| ≤ 8 * c ^ 2 * R ^ 5 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * c ^ 2)]
    gcongr
  let t1 := 16 * w ^ 5 / (P - 2 * w)
  let t2 := 42 * y ^ 2 * w ^ 3
  let t3 := 2 * P * y ^ 4 * w
  let t4 := c * P * y ^ 3 * w ^ 2
  let t5 := 37 * c * y * w ^ 4
  let t6 := 8 * c ^ 2 * w ^ 5
  have hsub : |t1 - t2 - t3 - t4 - t5 - t6| ≤
      |t1| + |t2| + |t3| + |t4| + |t5| + |t6| := by
    have h1 := abs_sub (t1 - t2 - t3 - t4 - t5) t6
    have h2 := abs_sub (t1 - t2 - t3 - t4) t5
    have h3 := abs_sub (t1 - t2 - t3) t4
    have h4 := abs_sub (t1 - t2) t3
    have h5 := abs_sub t1 t2
    linarith
  calc |t1 - t2 - t3 - t4 - t5 - t6|
      ≤ |t1| + |t2| + |t3| + |t4| + |t5| + |t6| := hsub
    _ ≤ (32 / P) * R ^ 5 + 42 * ((1 / S ^ 2) * R ^ 5) +
          2 * P * ((1 / S ^ 4) * R ^ 5) + |c| * P * ((1 / S ^ 3) * R ^ 5) +
          37 * |c| * ((1 / S) * R ^ 5) + 8 * c ^ 2 * R ^ 5 := by linarith
    _ = (32 / P + 42 / S ^ 2 + 2 * P / S ^ 4 + |c| * P / S ^ 3 + 37 * |c| / S + 8 * c ^ 2) *
          R ^ 5 := by ring

private lemma cmf2HopfLyapunovFn_quadratic_bounds {p : ℝ} (hp : p < 0) (b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y w : ℝ, w ^ 2 + (-p) * y ^ 2 < δ ^ 2 →
      (2 / (3 * (-p) ^ 2)) * (w ^ 2 + (-p) * y ^ 2) ≤
        cmf2HopfLyapunovFn p b y w - cmf2HopfLyapunovFn p b 0 0 ∧
      cmf2HopfLyapunovFn p b y w - cmf2HopfLyapunovFn p b 0 0 ≤
        (14 / (3 * (-p) ^ 2)) * (w ^ 2 + (-p) * y ^ 2) := by
  let P : ℝ := -p
  have hP : 0 < P := neg_pos.mpr hp
  let S : ℝ := Real.sqrt P
  have hS : 0 < S := Real.sqrt_pos.mpr hP
  have hS_sq : S ^ 2 = P := Real.sq_sqrt hP.le
  let c : ℝ := 2 / 3 - 2 * b
  let K : ℝ := (4 * |c| / P ^ 2) * (1 / S + 2 / 3 * P / S ^ 3) +
    (|c| / P ^ 3) * (7 / S + P / S ^ 3) + 2 * c ^ 2 / P ^ 3
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  let δ : ℝ := min (min (P / 4) 1) (2 / (3 * P ^ 2 * (K + 1)))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun y w hR ↦ ?_⟩
  by_cases h0 : y = 0 ∧ w = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp
  have hne : y ≠ 0 ∨ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h0 hcon
  let R : ℝ := Real.sqrt (w ^ 2 + P * y ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by
    rcases hne with hy | hw
    · nlinarith [sq_nonneg w, sq_pos_of_ne_zero hy]
    · nlinarith [sq_nonneg y, sq_pos_of_ne_zero hw])
  have hR_sq : R ^ 2 = w ^ 2 + P * y ^ 2 := Real.sq_sqrt (by positivity)
  have hR_lt_δ : R < δ := by rw [Real.sqrt_lt' hδ]; exact hR
  have hR_lt_1 : R < 1 := hR_lt_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hw_le_R : |w| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have hy_le_R : |y| ≤ R / S := by
    rw [le_div_iff₀ hS, ← abs_of_pos hS, ← abs_mul, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, hS_sq]; nlinarith [sq_nonneg w])
  have hw_quarter : |w| ≤ P / 4 :=
    hw_le_R.trans (hR_lt_δ.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hu_le : |2 * w / P| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hP, div_le_iff₀ hP]
    linarith
  have hlog_split : Real.log (p * (w / P) - p / 2) =
      Real.log (P / 2) + Real.log (1 - 2 * w / P) := by
    have h1 : p * (w / P) - p / 2 = (P / 2) * (1 - 2 * w / P) := by
      dsimp [P]; field_simp [hp.ne, hP.ne']; ring
    rw [h1, Real.log_mul (by linarith) (by linarith [(abs_le.mp hu_le).2])]
  have hdiff : cmf2ConservedV p y (w / P) - cmf2ConservedV p 0 0 =
      (-Real.log (1 - 2 * w / P) - 2 * w / P) + 2 * y ^ 2 / P := by
    rw [cmf2ConservedV_zero_zero hp, cmf2ConservedV_apply, hlog_split]
    dsimp [P]; field_simp [hp.ne, hP.ne']; ring
  have hV_lb : 4 / (3 * P ^ 2) * R ^ 2 ≤
      cmf2ConservedV p y (w / P) - cmf2ConservedV p 0 0 := by
    have hlog_bd := neg_log_one_sub_sub_ge_sq_div_three' hu_le
    have hsq1 : (2 * w / P) ^ 2 / 3 = 4 * w ^ 2 / (3 * P ^ 2) := by ring
    have hsq2 : 4 * P * y ^ 2 / (3 * P ^ 2) ≤ 2 * y ^ 2 / P := by
      rw [div_le_div_iff₀ (by positivity) hP]; nlinarith [sq_nonneg y]
    have hdist : 4 / (3 * P ^ 2) * (w ^ 2 + P * y ^ 2) =
        4 * w ^ 2 / (3 * P ^ 2) + 4 * P * y ^ 2 / (3 * P ^ 2) := by ring
    rw [hdiff, hR_sq, hdist]
    linarith
  have hV_ub : cmf2ConservedV p y (w / P) - cmf2ConservedV p 0 0 ≤
      4 / P ^ 2 * R ^ 2 := by
    have hlog_bd := neg_log_one_sub_sub_le_sq hu_le
    have hsq1 : (2 * w / P) ^ 2 = 4 * w ^ 2 / P ^ 2 := by ring
    have hsq2 : 2 * y ^ 2 / P ≤ 4 * P * y ^ 2 / P ^ 2 := by
      rw [div_le_div_iff₀ hP (by positivity)]; nlinarith [sq_nonneg y]
    have hdist : 4 / P ^ 2 * (w ^ 2 + P * y ^ 2) =
        4 * w ^ 2 / P ^ 2 + 4 * P * y ^ 2 / P ^ 2 := by ring
    rw [hdiff, hR_sq, hdist]
    linarith
  have hpoly_ub :
      |cmf2HopfLyapunovFn p b y w - cmf2ConservedV p y (w / P)| ≤ K * R ^ 3 := by
    have hdiff_p : cmf2HopfLyapunovFn p b y w - cmf2ConservedV p y (w / P) =
        -((4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3) +
          (c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w) + (2 * c ^ 2 / P ^ 3) * w ^ 4) := by
      simp only [cmf2HopfLyapunovFn_apply, c, P]; ring
    rw [hdiff_p, abs_neg]
    exact hopf_cubic_quartic_poly_bound' hP hS hR_pos hR_lt_1 hy_le_R hw_le_R
  have hKR : K * R < 2 / (3 * P ^ 2) := by
    have hlt : R < 2 / (3 * P ^ 2 * (K + 1)) := hR_lt_δ.trans_le (min_le_right _ _)
    have hpos : 0 < 3 * P ^ 2 * (K + 1) := by positivity
    rw [lt_div_iff₀ hpos] at hlt
    have hmul : (K + 1) * R < 2 / (3 * P ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    nlinarith [hR_pos]
  have hKR_sq : K * R ^ 3 ≤ 2 / (3 * P ^ 2) * R ^ 2 := by
    have hpow : K * R ^ 3 = (K * R) * R ^ 2 := by ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hKR.le (sq_nonneg R)
  have h00 : cmf2HopfLyapunovFn p b 0 0 = cmf2ConservedV p 0 0 :=
    cmf2HopfLyapunovFn_zero_zero p b
  have h1 := (abs_le.mp hpoly_ub).1
  have h2 := (abs_le.mp hpoly_ub).2
  have hsplit1 :
      4 / (3 * P ^ 2) * R ^ 2 - 2 / (3 * P ^ 2) * R ^ 2 = (2 / (3 * P ^ 2)) * R ^ 2 := by ring
  have hsplit2 :
      4 / P ^ 2 * R ^ 2 + 2 / (3 * P ^ 2) * R ^ 2 = (14 / (3 * P ^ 2)) * R ^ 2 := by ring
  have hcomb : (2 / (3 * P ^ 2)) * R ^ 2 ≤
      cmf2HopfLyapunovFn p b y w - cmf2HopfLyapunovFn p b 0 0 ∧
      cmf2HopfLyapunovFn p b y w - cmf2HopfLyapunovFn p b 0 0 ≤
      (14 / (3 * P ^ 2)) * R ^ 2 := by
    rw [h00]
    constructor <;> linarith
  have hR_eq : R ^ 2 = w ^ 2 + (-p) * y ^ 2 := hR_sq
  dsimp [P] at hcomb
  rw [← hR_eq]
  exact hcomb

private lemma cmf2HopfLyapunovFn_deriv_bounds_near_zero {p : ℝ} (hp : p < 0) (b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {y w : ℝ → ℝ} {t : ℝ},
      HasDerivAt y (w t) t → HasDerivAt w (cmf2Accel p 0 b (y t) (w t)) t →
      w t ^ 2 + (-p) * y t ^ 2 < δ ^ 2 →
      ∃ dW : ℝ, HasDerivAt (fun s ↦ cmf2HopfLyapunovFn p b (y s) (w s)) dW t ∧
        (1 / 3 ≤ b → dW ≤ (2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) *
          (w t ^ 2 + (-p) * y t ^ 2) ^ 2) ∧
        (b ≤ 1 / 3 → (2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) *
          (w t ^ 2 + (-p) * y t ^ 2) ^ 2 ≤ dW) := by
  let P : ℝ := -p
  have hP : 0 < P := neg_pos.mpr hp
  let S : ℝ := Real.sqrt P
  have hS : 0 < S := Real.sqrt_pos.mpr hP
  have hS_sq : S ^ 2 = P := Real.sq_sqrt hP.le
  let c : ℝ := 2 / 3 - 2 * b
  let M : ℝ := 32 / P + 42 / S ^ 2 + 2 * P / S ^ 4 + |c| * P / S ^ 3 + 37 * |c| / S + 8 * c ^ 2
  let δ : ℝ := min (P / 4) (1 / (2 * (M + 1)))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun {y w t} hy hdw hR ↦ ?_⟩
  let R : ℝ := Real.sqrt (w t ^ 2 + P * y t ^ 2)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = w t ^ 2 + P * y t ^ 2 := Real.sq_sqrt (by positivity)
  have hR_lt_δ : R < δ := by rw [Real.sqrt_lt' hδ]; exact hR
  have hw_le_R : |w t| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y t)])
  have hy_le_R : |y t| ≤ R / S := by
    rw [le_div_iff₀ hS, ← abs_of_pos hS, ← abs_mul, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, hS_sq]; nlinarith [sq_nonneg (w t)])
  have hw_quarter : |w t| ≤ P / 4 := hw_le_R.trans (hR_lt_δ.le.trans (min_le_left _ _))
  have hw_lt : w t < P / 2 := lt_of_le_of_lt ((le_abs_self (w t)).trans hw_quarter) (by linarith)
  have hden_ge : P / 2 ≤ P - 2 * w t := by linarith [(abs_le.mp hw_quarter).2]
  refine ⟨_, hasDerivAt_cmf2HopfLyapunovFn_of_sol hp hy hdw hw_lt, ?_⟩
  let rem : ℝ := 16 * w t ^ 5 / (-p - 2 * w t) - 42 * y t ^ 2 * w t ^ 3 -
    2 * (-p) * y t ^ 4 * w t - c * (-p) * y t ^ 3 * w t ^ 2 -
    37 * c * y t * w t ^ 4 - 8 * c ^ 2 * w t ^ 5
  have hrem_bd : |rem| ≤ M * R ^ 5 := by
    simpa only [rem, M, P] using hopf_deriv_rem_bound' hP hS hden_ge hy_le_R hw_le_R
  have hMR : M * R ≤ 1 / 2 := by
    have hlt : R < 1 / (2 * (M + 1)) := hR_lt_δ.trans_le (min_le_right _ _)
    have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
    rw [lt_div_iff₀ (by positivity)] at hlt
    nlinarith
  have hbr_lb : (1 / 2) * (w t ^ 2 + (-p) * y t ^ 2) ^ 2 ≤
      (w t ^ 2 + (-p) * y t ^ 2) ^ 2 + rem := by
    have hsq4 : (w t ^ 2 + (-p) * y t ^ 2) ^ 2 = R ^ 4 := by
      dsimp [P] at hR_sq; rw [← hR_sq]; ring
    have h1 := (abs_le.mp hrem_bd).1
    have h2 : M * R ^ 5 = (M * R) * R ^ 4 := by ring
    have h3 : (M * R) * R ^ 4 ≤ (1 / 2) * R ^ 4 :=
      mul_le_mul_of_nonneg_right hMR (pow_nonneg hR_nonneg 4)
    rw [hsq4]
    linarith
  have hbr_eq : (w t ^ 2 + (-p) * y t ^ 2) ^ 2 + 16 * w t ^ 5 / (-p - 2 * w t) -
      42 * y t ^ 2 * w t ^ 3 - 2 * (-p) * y t ^ 4 * w t -
      (2 / 3 - 2 * b) * (-p) * y t ^ 3 * w t ^ 2 -
      37 * (2 / 3 - 2 * b) * y t * w t ^ 4 - 8 * (2 / 3 - 2 * b) ^ 2 * w t ^ 5 =
      (w t ^ 2 + (-p) * y t ^ 2) ^ 2 + rem := by
    dsimp [rem, c]; ring
  rw [hbr_eq]
  constructor
  · intro hb
    have hL : cmf2HopfFirstLyapunov p b ≤ 0 := by
      rw [cmf2HopfFirstLyapunov_eq hp]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have hfac : 4 * cmf2HopfFirstLyapunov p b / (-p) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hL)
        (sq_nonneg _)
    calc (4 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * ((w t ^ 2 + (-p) * y t ^ 2) ^ 2 + rem)
        ≤ (4 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) *
            ((1 / 2) * (w t ^ 2 + (-p) * y t ^ 2) ^ 2) :=
          mul_le_mul_of_nonpos_left hbr_lb hfac
      _ = (2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * (w t ^ 2 + (-p) * y t ^ 2) ^ 2 := by ring
  · intro hb
    have hL : 0 ≤ cmf2HopfFirstLyapunov p b := by
      rw [cmf2HopfFirstLyapunov_eq hp]
      exact div_nonneg (by linarith) (by positivity)
    have hfac : 0 ≤ 4 * cmf2HopfFirstLyapunov p b / (-p) ^ 2 := by positivity
    calc (2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * (w t ^ 2 + (-p) * y t ^ 2) ^ 2
        = (4 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) *
            ((1 / 2) * (w t ^ 2 + (-p) * y t ^ 2) ^ 2) := by ring
      _ ≤ (4 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) *
            ((w t ^ 2 + (-p) * y t ^ 2) ^ 2 + rem) :=
          mul_le_mul_of_nonneg_left hbr_lb hfac

/-- Local Lyapunov stability of `(0, 0)` for `cmf2Accel p 0 b` when $p < 0$ and $b \ge 1 / 3$:
for any $\varepsilon > 0$, there exists $\delta > 0$ such that any solution $(y, w)$ on a closed
interval $[t_0, T]$ starting with $w(t_0)^2 + (-p) y(t_0)^2 < \delta^2$ satisfies
$w(t)^2 + (-p) y(t)^2 < \varepsilon^2$ for all $t \in [t_0, T]$. -/
theorem cmf2Hopf_lyapunov_stable_of_ge_third {p b : ℝ} (hp : p < 0) (hb : 1 / 3 ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {t₀ T : ℝ} {y w : ℝ → ℝ},
      (∀ t ∈ Set.Icc t₀ T, HasDerivAt y (w t) t ∧
        HasDerivAt w (cmf2Accel p 0 b (y t) (w t)) t) →
      t₀ ≤ T → w t₀ ^ 2 + (-p) * y t₀ ^ 2 < δ ^ 2 →
      ∀ t ∈ Set.Icc t₀ T, w t ^ 2 + (-p) * y t ^ 2 < ε ^ 2 := by
  have hP : 0 < -p := neg_pos.mpr hp
  obtain ⟨δ₁, hδ₁, hquad⟩ := cmf2HopfLyapunovFn_quadratic_bounds hp b
  obtain ⟨δ₂, hδ₂, hderiv⟩ := cmf2HopfLyapunovFn_deriv_bounds_near_zero hp b
  let ε' : ℝ := min ε ((min δ₁ δ₂) / 2)
  have hε' : 0 < ε' := by positivity
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_lt_1 : ε' < δ₁ := (min_le_right _ _).trans_lt (by linarith [min_le_left δ₁ δ₂])
  have hε'_lt_2 : ε' < δ₂ := (min_le_right _ _).trans_lt (by linarith [min_le_right δ₁ δ₂])
  let δ : ℝ := ε' / 3
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun {t₀ T y w} hsol _ hinit t ht ↦ ?_⟩
  let Φ : ℝ → ℝ := fun s ↦ w s ^ 2 + (-p) * y s ^ 2
  have hΦ_cont : ContinuousOn Φ (Set.Icc t₀ T) := by
    intro s hs
    have hyc : ContinuousWithinAt y (Set.Icc t₀ T) s :=
      (hsol s hs).1.continuousAt.continuousWithinAt
    have hwc : ContinuousWithinAt w (Set.Icc t₀ T) s :=
      (hsol s hs).2.continuousAt.continuousWithinAt
    exact (hwc.pow 2).add (continuousWithinAt_const.mul (hyc.pow 2))
  have hlt_ε' : Φ t < ε' ^ 2 := by
    by_contra hge
    have hle : ε' ^ 2 ≤ Φ t := not_lt.mp hge
    let S : Set ℝ := Set.Icc t₀ t ∩ Φ ⁻¹' Set.Ici (ε' ^ 2)
    have hS_closed : IsClosed S :=
      (hΦ_cont.mono (Set.Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed Set.inter_subset_left
    have hS_ne : S.Nonempty := ⟨t, ⟨⟨ht.1, le_rfl⟩, hle⟩⟩
    obtain ⟨ts, hts_mem, hts_least⟩ := hS_comp.exists_isLeast hS_ne
    have hts_gt : t₀ < ts := by
      rcases lt_or_eq_of_le hts_mem.1.1 with hlt | rfl
      · exact hlt
      · have h1 : Φ t₀ < (ε' / 3) ^ 2 := hinit
        have h2 : (ε' / 3) ^ 2 < ε' ^ 2 := by nlinarith
        have hts_ge : ε' ^ 2 ≤ Φ t₀ := hts_mem.2
        linarith
    have hΦ_lt_Ico : ∀ s ∈ Set.Ico t₀ ts, Φ s < ε' ^ 2 := by
      intro s hs
      by_contra hs_ge
      have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hts_mem.1.2⟩, not_lt.mp hs_ge⟩
      exact not_lt_of_ge (hts_least hs_mem) hs.2
    have hΦ_le_Icc : ∀ s ∈ Set.Icc t₀ ts, Φ s ≤ ε' ^ 2 := by
      intro s hs
      rcases lt_or_eq_of_le hs.2 with hlt | h_eq
      · exact (hΦ_lt_Ico s ⟨hs.1, hlt⟩).le
      · rw [h_eq]
        have hts_in : ts ∈ Set.Icc t₀ T := ⟨hts_mem.1.1, hts_mem.1.2.trans ht.2⟩
        have hΦ_at : ContinuousAt Φ ts :=
          ((hsol ts hts_in).2.continuousAt.pow 2).add
            (continuousAt_const.mul ((hsol ts hts_in).1.continuousAt.pow 2))
        have htend := hΦ_at.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio ts))
        have hev : ∀ᶠ u in 𝓝[<] ts, Φ u ≤ ε' ^ 2 := by
          filter_upwards [Ico_mem_nhdsLT hts_gt] with u hu using (hΦ_lt_Ico u hu).le
        exact le_of_tendsto htend hev
    let W : ℝ → ℝ := fun s ↦ cmf2HopfLyapunovFn p b (y s) (w s)
    have hW_anti : AntitoneOn W (Set.Icc t₀ ts) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ ts) (fun s hs ↦ ?_)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · have hs_in : s ∈ Set.Icc t₀ T := ⟨hs.1, hs.2.trans (hts_mem.1.2.trans ht.2)⟩
        have hs_lt : Φ s < δ₂ ^ 2 := (hΦ_le_Icc s hs).trans_lt (sq_lt_sq' (by linarith) hε'_lt_2)
        obtain ⟨_, hdW, _⟩ := hderiv (hsol s hs_in).1 (hsol s hs_in).2 hs_lt
        exact hdW.continuousAt.continuousWithinAt
      · rw [interior_Icc] at hs
        have hs_in : s ∈ Set.Icc t₀ T :=
          ⟨hs.1.le, hs.2.le.trans (hts_mem.1.2.trans ht.2)⟩
        have hs_lt : Φ s < δ₂ ^ 2 :=
          (hΦ_le_Icc s ⟨hs.1.le, hs.2.le⟩).trans_lt (sq_lt_sq' (by linarith) hε'_lt_2)
        obtain ⟨_, hdW, _⟩ := hderiv (hsol s hs_in).1 (hsol s hs_in).2 hs_lt
        exact hdW.differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        have hs_in : s ∈ Set.Icc t₀ T :=
          ⟨hs.1.le, hs.2.le.trans (hts_mem.1.2.trans ht.2)⟩
        have hs_lt : Φ s < δ₂ ^ 2 :=
          (hΦ_le_Icc s ⟨hs.1.le, hs.2.le⟩).trans_lt (sq_lt_sq' (by linarith) hε'_lt_2)
        obtain ⟨dW, hdW, hdW_le, _⟩ := hderiv (hsol s hs_in).1 (hsol s hs_in).2 hs_lt
        rw [hdW.deriv]
        have hL : cmf2HopfFirstLyapunov p b ≤ 0 := by
          rw [cmf2HopfFirstLyapunov_eq hp]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        have hfac : 2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2 * Φ s ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hL)
              (sq_nonneg _))
            (sq_nonneg _)
        exact (hdW_le hb).trans hfac
    have hW_dec : W ts ≤ W t₀ := hW_anti ⟨le_rfl, hts_gt.le⟩ ⟨hts_gt.le, le_rfl⟩ hts_gt.le
    have hts_lt1 : Φ ts < δ₁ ^ 2 :=
      (hΦ_le_Icc ts ⟨hts_gt.le, le_rfl⟩).trans_lt (sq_lt_sq' (by linarith) hε'_lt_1)
    have ht0_lt1 : Φ t₀ < δ₁ ^ 2 :=
      hinit.trans (sq_lt_sq' (by linarith) (by dsimp [δ]; linarith))
    have hq_ts := (hquad (y ts) (w ts) hts_lt1).1
    have hq_t0 := (hquad (y t₀) (w t₀) ht0_lt1).2
    have h1 : 2 / (3 * (-p) ^ 2) * ε' ^ 2 ≤ 2 / (3 * (-p) ^ 2) * Φ ts :=
      mul_le_mul_of_nonneg_left hts_mem.2 (by positivity)
    have h2 : 14 / (3 * (-p) ^ 2) * Φ t₀ < 14 / (3 * (-p) ^ 2) * (ε' / 3) ^ 2 :=
      mul_lt_mul_of_pos_left hinit (by positivity)
    have h3 : 14 / (3 * (-p) ^ 2) * (ε' / 3) ^ 2 < 2 / (3 * (-p) ^ 2) * ε' ^ 2 := by
      have hp2 : 0 < (-p) ^ 2 := sq_pos_of_ne_zero hP.ne'
      have hdiff : 2 / (3 * (-p) ^ 2) * ε' ^ 2 - 14 / (3 * (-p) ^ 2) * (ε' / 3) ^ 2 =
          4 * ε' ^ 2 / (27 * (-p) ^ 2) := by ring
      have hpos : 0 < 4 * ε' ^ 2 / (27 * (-p) ^ 2) := by positivity
      linarith
    dsimp [W] at hW_dec
    linarith
  exact hlt_ε'.trans_le (sq_le_sq' (by linarith) hε'_le)

/-- Forward-time local asymptotic stability of `(0, 0)` for `cmf2Accel p 0 b` when $p < 0$ and
$b > 1 / 3$: for any $\varepsilon > 0$, there exists $\delta > 0$ such that every forward solution
$(y, w)$ on $[t_0, \infty)$ starting with $w(t_0)^2 + (-p) y(t_0)^2 < \delta^2$ stays inside
$w(t)^2 + (-p) y(t)^2 < \varepsilon^2$ for all $t \ge t_0$ and converges to `(0, 0)` as
$t \to +\infty$. -/
theorem cmf2Hopf_asymptotic_stable_of_gt_third {p b : ℝ} (hp : p < 0) (hb : 1 / 3 < b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {t₀ : ℝ} {y w : ℝ → ℝ},
      (∀ t ∈ Set.Ici t₀, HasDerivAt y (w t) t ∧
        HasDerivAt w (cmf2Accel p 0 b (y t) (w t)) t) →
      w t₀ ^ 2 + (-p) * y t₀ ^ 2 < δ ^ 2 →
      (∀ t ≥ t₀, w t ^ 2 + (-p) * y t ^ 2 < ε ^ 2) ∧
        Tendsto (fun t ↦ (y t, w t)) atTop (𝓝 (0, 0)) := by
  have hP : 0 < -p := neg_pos.mpr hp
  have hP2 : 0 < (-p) ^ 2 := sq_pos_of_ne_zero hP.ne'
  obtain ⟨δ₁, hδ₁, hquad⟩ := cmf2HopfLyapunovFn_quadratic_bounds hp b
  obtain ⟨δ₂, hδ₂, hderiv⟩ := cmf2HopfLyapunovFn_deriv_bounds_near_zero hp b
  let ε' : ℝ := min ε ((min δ₁ δ₂) / 2)
  have hε' : 0 < ε' := by positivity
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_lt_1 : ε' < δ₁ := (min_le_right _ _).trans_lt (by linarith [min_le_left δ₁ δ₂])
  have hε'_lt_2 : ε' < δ₂ := (min_le_right _ _).trans_lt (by linarith [min_le_right δ₁ δ₂])
  obtain ⟨δ, hδ, hstab⟩ := cmf2Hopf_lyapunov_stable_of_ge_third hp hb.le hε'
  refine ⟨δ, hδ, fun {t₀ y w} hsol hinit ↦ ?_⟩
  have hbound' : ∀ t ≥ t₀, w t ^ 2 + (-p) * y t ^ 2 < ε' ^ 2 := fun t ht ↦
    hstab (fun s hs ↦ hsol s hs.1) ht hinit t ⟨ht, le_rfl⟩
  have hbound : ∀ t ≥ t₀, w t ^ 2 + (-p) * y t ^ 2 < ε ^ 2 := fun t ht ↦
    (hbound' t ht).trans_le (sq_le_sq' (by linarith) hε'_le)
  refine ⟨hbound, ?_⟩
  let Φ : ℝ → ℝ := fun t ↦ w t ^ 2 + (-p) * y t ^ 2
  let u : ℝ → ℝ := fun t ↦ cmf2HopfLyapunovFn p b (y t) (w t) - cmf2HopfLyapunovFn p b 0 0
  let cLo : ℝ := 2 / (3 * (-p) ^ 2)
  let cHi : ℝ := 14 / (3 * (-p) ^ 2)
  have hcLo : 0 < cLo := by positivity
  have hcHi : 0 < cHi := by positivity
  have ha_neg : cmf2HopfFirstLyapunov p b < 0 := (cmf2HopfFirstLyapunov_neg_iff hp).mpr hb
  have hneg2a : 0 < -2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2 := div_pos (by nlinarith) hP2
  let κ : ℝ := (-2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) / cHi ^ 2
  have hκ : 0 < κ := div_pos hneg2a (sq_pos_of_ne_zero hcHi.ne')
  have hu_nonneg : ∀ t ≥ t₀, 0 ≤ u t := fun t ht ↦ by
    have hlt1 : Φ t < δ₁ ^ 2 := (hbound' t ht).trans (sq_lt_sq' (by linarith) hε'_lt_1)
    have h0 : 0 ≤ cLo * Φ t := mul_nonneg hcLo.le (by dsimp [Φ]; positivity)
    exact h0.trans (hquad (y t) (w t) hlt1).1
  have hu_deriv : ∀ t ≥ t₀, ∃ du : ℝ, HasDerivAt u du t ∧ du ≤ -(κ * (u t) ^ 2) := by
    intro t ht
    have hlt1 : Φ t < δ₁ ^ 2 := (hbound' t ht).trans (sq_lt_sq' (by linarith) hε'_lt_1)
    have hlt2 : Φ t < δ₂ ^ 2 := (hbound' t ht).trans (sq_lt_sq' (by linarith) hε'_lt_2)
    obtain ⟨dW, hdW, hdW_le, _⟩ := hderiv (hsol t ht).1 (hsol t ht).2 hlt2
    refine ⟨dW, hdW.sub_const _, ?_⟩
    have hu_le : u t ≤ cHi * Φ t := (hquad (y t) (w t) hlt1).2
    have hsq_le : (u t) ^ 2 ≤ cHi ^ 2 * Φ t ^ 2 := by
      have hmul : (u t) ^ 2 ≤ (cHi * Φ t) ^ 2 :=
        pow_le_pow_left₀ (hu_nonneg t ht) hu_le 2
      linarith [show (cHi * Φ t) ^ 2 = cHi ^ 2 * Φ t ^ 2 by ring]
    have hκ_eq : κ * (u t) ^ 2 ≤ (-2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * Φ t ^ 2 := by
      have hdiv : κ = (-2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) / cHi ^ 2 := rfl
      rw [hdiv, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_ne_zero hcHi.ne')]
      calc (-2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * (u t) ^ 2
          ≤ (-2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * (cHi ^ 2 * Φ t ^ 2) :=
            mul_le_mul_of_nonneg_left hsq_le hneg2a.le
        _ = (-2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * Φ t ^ 2 * cHi ^ 2 := by ring
    have h1 := hdW_le hb.le
    have h2 : (2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * Φ t ^ 2 =
        -((-2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * Φ t ^ 2) := by ring
    linarith
  have hu_anti : ∀ a b₁ : ℝ, t₀ ≤ a → a ≤ b₁ → u b₁ ≤ u a := by
    intro a b₁ ha hab
    have hanti : AntitoneOn u (Set.Icc a b₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b₁) (fun s hs ↦ ?_)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · obtain ⟨_, hdu, _⟩ := hu_deriv s (ha.trans hs.1)
        exact hdu.continuousAt.continuousWithinAt
      · rw [interior_Icc] at hs
        obtain ⟨_, hdu, _⟩ := hu_deriv s (ha.trans hs.1.le)
        exact hdu.differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        obtain ⟨du, hdu, hdu_le⟩ := hu_deriv s (ha.trans hs.1.le)
        rw [hdu.deriv]
        have hns : 0 ≤ κ * u s ^ 2 := by positivity
        linarith
    exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    by_cases hex : ∃ t₁ ≥ t₀, u t₁ < η
    · obtain ⟨t₁, ht₁, hu₁⟩ := hex
      refine ⟨t₁, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nonneg t (ht₁.trans ht))]
      exact (hu_anti t₁ t ht₁ ht).trans_lt hu₁
    · exfalso
      push Not at hex
      let T : ℝ := t₀ + (u t₀ + 1) / (κ * η ^ 2)
      have hT_ge : t₀ ≤ T := by
        have hnum : 0 ≤ u t₀ + 1 := by linarith [hu_nonneg t₀ le_rfl]
        have hden : 0 < κ * η ^ 2 := by positivity
        linarith [div_nonneg hnum hden.le]
      let g : ℝ → ℝ := u + fun s ↦ (κ * η ^ 2) * s
      have hg_anti : AntitoneOn g (Set.Icc t₀ T) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ T) (fun s hs ↦ ?_)
          (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · obtain ⟨_, hdu, _⟩ := hu_deriv s hs.1
          have hdg := hdu.add ((hasDerivAt_id s).const_mul (κ * η ^ 2))
          exact hdg.continuousAt.continuousWithinAt
        · rw [interior_Icc] at hs
          obtain ⟨_, hdu, _⟩ := hu_deriv s hs.1.le
          have hdg := hdu.add ((hasDerivAt_id s).const_mul (κ * η ^ 2))
          exact hdg.differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hs
          obtain ⟨du, hdu, hdu_le⟩ := hu_deriv s hs.1.le
          have hdg : HasDerivAt g (du + κ * η ^ 2) s :=
            (hdu.add ((hasDerivAt_id s).const_mul (κ * η ^ 2))).congr_deriv (by ring)
          rw [hdg.deriv]
          have hsq : η ^ 2 ≤ (u s) ^ 2 :=
            pow_le_pow_left₀ hη.le (hex s hs.1.le) 2
          nlinarith
      have hle := hg_anti ⟨le_rfl, hT_ge⟩ ⟨hT_ge, le_rfl⟩ hT_ge
      have hcancel : (κ * η ^ 2) * ((u t₀ + 1) / (κ * η ^ 2)) = u t₀ + 1 :=
        mul_div_cancel₀ _ (by positivity)
      have huT_le : u T ≤ -1 := by
        change u T + (κ * η ^ 2) * T ≤ u t₀ + (κ * η ^ 2) * t₀ at hle
        have hring : (κ * η ^ 2) * T - (κ * η ^ 2) * t₀ =
            (κ * η ^ 2) * ((u t₀ + 1) / (κ * η ^ 2)) := by dsimp [T]; ring
        linarith
      linarith [hex T hT_ge]
  have hΦ_tendsto : Tendsto Φ atTop (𝓝 0) := by
    have h0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have hdiv : Tendsto (fun t ↦ u t / cLo) atTop (𝓝 (0 / cLo)) :=
      hu_tendsto.div_const cLo
    rw [zero_div] at hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 hdiv
      (Eventually.of_forall fun _ ↦ by dsimp [Φ]; positivity) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hlt1 : Φ t < δ₁ ^ 2 := (hbound' t ht).trans (sq_lt_sq' (by linarith) hε'_lt_1)
    rw [le_div_iff₀ hcLo, mul_comm]
    exact (hquad (y t) (w t) hlt1).1
  have hw2_tendsto : Tendsto (fun t ↦ w t ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΦ_tendsto
      (fun _ ↦ sq_nonneg _) (fun t ↦ by dsimp [Φ]; nlinarith [sq_nonneg (y t)])
  have hy2_tendsto : Tendsto (fun t ↦ y t ^ 2) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t ↦ Φ t / (-p)) atTop (𝓝 (0 / (-p))) :=
      hΦ_tendsto.div_const (-p)
    rw [zero_div] at hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
    rw [le_div_iff₀ hP]
    dsimp [Φ]
    nlinarith [sq_nonneg (w t)]
  have hw_tendsto : Tendsto w atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hsq : Tendsto (fun t ↦ Real.sqrt (w t ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hw2_tendsto
    rw [Real.sqrt_zero] at hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsq
  have hy_tendsto : Tendsto y atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hsq : Tendsto (fun t ↦ Real.sqrt (y t ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hy2_tendsto
    rw [Real.sqrt_zero] at hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsq
  exact hy_tendsto.prodMk_nhds hw_tendsto

/-- Chetaev exit instability of `(0, 0)` for `cmf2Accel p 0 b` when $p < 0$ and $b < 1 / 3$:
there exists a neighborhood radius $\varepsilon_0 > 0$ such that for every
$\varepsilon \in (0, \varepsilon_0]$, every trajectory $(y, w)$ starting at a nonzero point
$(y(t_0), w(t_0)) \ne (0, 0)$ must exit the $\varepsilon$-ellipsoid
$\{w^2 + (-p) y^2 < \varepsilon^2\}$ within an explicit finite time
$t_0 + C / (w(t_0)^2 + (-p) y(t_0)^2)^2$ (and in particular every forward solution on
$[t_0, \infty)$ starting at $(y(t_0), w(t_0)) \ne (0, 0)$ exits
$\{w^2 + (-p) y^2 < \varepsilon^2\}$ at some finite time $t \ge t_0$). -/
theorem cmf2Hopf_instability_of_lt_third {p b : ℝ} (hp : p < 0) (hb : b < 1 / 3) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      (∃ C : ℝ, 0 < C ∧ ∀ {t₀ T : ℝ} {y w : ℝ → ℝ},
        (∀ t ∈ Set.Icc t₀ T, HasDerivAt y (w t) t ∧
          HasDerivAt w (cmf2Accel p 0 b (y t) (w t)) t) →
        y t₀ ≠ 0 ∨ w t₀ ≠ 0 →
        t₀ + C / (w t₀ ^ 2 + (-p) * y t₀ ^ 2) ^ 2 < T →
        ∃ t ∈ Set.Icc t₀ T, ε ^ 2 ≤ w t ^ 2 + (-p) * y t ^ 2) ∧
      (∀ {t₀ : ℝ} {y w : ℝ → ℝ},
        (∀ t ∈ Set.Ici t₀, HasDerivAt y (w t) t ∧
          HasDerivAt w (cmf2Accel p 0 b (y t) (w t)) t) →
        y t₀ ≠ 0 ∨ w t₀ ≠ 0 →
        ∃ t ≥ t₀, ε ^ 2 ≤ w t ^ 2 + (-p) * y t ^ 2) := by
  have hP : 0 < -p := neg_pos.mpr hp
  have hP2 : 0 < (-p) ^ 2 := sq_pos_of_ne_zero hP.ne'
  obtain ⟨δ₁, hδ₁, hquad⟩ := cmf2HopfLyapunovFn_quadratic_bounds hp b
  obtain ⟨δ₂, hδ₂, hderiv⟩ := cmf2HopfLyapunovFn_deriv_bounds_near_zero hp b
  let ε₀ : ℝ := (min δ₁ δ₂) / 2
  have hε₀ : 0 < ε₀ := by positivity
  refine ⟨ε₀, hε₀, fun {ε} hε hε_le ↦ ?_⟩
  have hε_lt_1 : ε < δ₁ := hε_le.trans_lt (by dsimp [ε₀]; linarith [min_le_left δ₁ δ₂])
  have hε_lt_2 : ε < δ₂ := hε_le.trans_lt (by dsimp [ε₀]; linarith [min_le_right δ₁ δ₂])
  let cLo : ℝ := 2 / (3 * (-p) ^ 2)
  let cHi : ℝ := 14 / (3 * (-p) ^ 2)
  have hcLo : 0 < cLo := by positivity
  have hcHi : 0 < cHi := by positivity
  have ha_pos : 0 < cmf2HopfFirstLyapunov p b := (cmf2HopfFirstLyapunov_pos_iff hp).mpr hb
  have h2a : 0 < 2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2 := by positivity
  let κ : ℝ := (2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) / cHi ^ 2
  have hκ : 0 < κ := div_pos h2a (sq_pos_of_ne_zero hcHi.ne')
  let C : ℝ := cHi * ε ^ 2 / (κ * cLo ^ 2)
  have hC : 0 < C := by positivity
  have hfin : ∀ {t₀ T : ℝ} {y w : ℝ → ℝ},
      (∀ t ∈ Set.Icc t₀ T, HasDerivAt y (w t) t ∧
        HasDerivAt w (cmf2Accel p 0 b (y t) (w t)) t) →
      y t₀ ≠ 0 ∨ w t₀ ≠ 0 →
      t₀ + C / (w t₀ ^ 2 + (-p) * y t₀ ^ 2) ^ 2 < T →
      ∃ t ∈ Set.Icc t₀ T, ε ^ 2 ≤ w t ^ 2 + (-p) * y t ^ 2 := by
    intro t₀ T y w hsol hne hT
    by_contra hstay
    push Not at hstay
    let Φ : ℝ → ℝ := fun t ↦ w t ^ 2 + (-p) * y t ^ 2
    let u : ℝ → ℝ := fun t ↦ cmf2HopfLyapunovFn p b (y t) (w t) - cmf2HopfLyapunovFn p b 0 0
    have hΦ₀_pos : 0 < Φ t₀ := by
      rcases hne with hy | hw
      · nlinarith [sq_nonneg (w t₀), sq_pos_of_ne_zero hy]
      · nlinarith [sq_nonneg (y t₀), sq_pos_of_ne_zero hw]
    have ht₀T : t₀ ≤ T := by
      have hdiv_nonneg : 0 ≤ C / (Φ t₀) ^ 2 := by positivity
      linarith
    have hstay_Icc : ∀ t ∈ Set.Icc t₀ T, Φ t < ε ^ 2 := hstay
    have hlt1 : ∀ t ∈ Set.Icc t₀ T, Φ t < δ₁ ^ 2 := fun t ht ↦
      (hstay_Icc t ht).trans (sq_lt_sq' (by linarith) hε_lt_1)
    have hlt2 : ∀ t ∈ Set.Icc t₀ T, Φ t < δ₂ ^ 2 := fun t ht ↦
      (hstay_Icc t ht).trans (sq_lt_sq' (by linarith) hε_lt_2)
    have hu_deriv : ∀ t ∈ Set.Icc t₀ T, ∃ du : ℝ, HasDerivAt u du t ∧ κ * (u t) ^ 2 ≤ du := by
      intro t ht
      obtain ⟨dW, hdW, _, hdW_ge⟩ := hderiv (hsol t ht).1 (hsol t ht).2 (hlt2 t ht)
      refine ⟨dW, hdW.sub_const _, ?_⟩
      have hΦ_nonneg : 0 ≤ Φ t := by
        dsimp only [Φ]
        nlinarith [sq_nonneg (w t), sq_nonneg (y t)]
      have hu_nonneg : 0 ≤ u t :=
        (mul_nonneg hcLo.le hΦ_nonneg).trans (hquad (y t) (w t) (hlt1 t ht)).1
      have hu_le : u t ≤ cHi * Φ t := (hquad (y t) (w t) (hlt1 t ht)).2
      have hsq_le : (u t) ^ 2 ≤ cHi ^ 2 * Φ t ^ 2 := by
        have hmul : (u t) ^ 2 ≤ (cHi * Φ t) ^ 2 :=
          pow_le_pow_left₀ hu_nonneg hu_le 2
        linarith [show (cHi * Φ t) ^ 2 = cHi ^ 2 * Φ t ^ 2 by ring]
      have hκ_eq : κ * (u t) ^ 2 ≤ (2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * Φ t ^ 2 := by
        have hdiv : κ = (2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) / cHi ^ 2 := rfl
        rw [hdiv, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_ne_zero hcHi.ne')]
        calc (2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * (u t) ^ 2
            ≤ (2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * (cHi ^ 2 * Φ t ^ 2) :=
              mul_le_mul_of_nonneg_left hsq_le h2a.le
          _ = (2 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) * Φ t ^ 2 * cHi ^ 2 := by ring
      exact hκ_eq.trans (hdW_ge hb.le)
    have hu_mono : MonotoneOn u (Set.Icc t₀ T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ T) (fun s hs ↦ ?_)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · obtain ⟨_, hdu, _⟩ := hu_deriv s hs
        exact hdu.continuousAt.continuousWithinAt
      · rw [interior_Icc] at hs
        obtain ⟨_, hdu, _⟩ := hu_deriv s ⟨hs.1.le, hs.2.le⟩
        exact hdu.differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        obtain ⟨du, hdu, hdu_ge⟩ := hu_deriv s ⟨hs.1.le, hs.2.le⟩
        rw [hdu.deriv]
        exact le_trans (by positivity) hdu_ge
    have hu₀_lb : cLo * Φ t₀ ≤ u t₀ := (hquad (y t₀) (w t₀) (hlt1 t₀ ⟨le_rfl, ht₀T⟩)).1
    have hu₀_pos : 0 < u t₀ := lt_of_lt_of_le (mul_pos hcLo hΦ₀_pos) hu₀_lb
    let slope : ℝ := κ * cLo ^ 2 * (Φ t₀) ^ 2
    have hslope_pos : 0 < slope := by positivity
    let g : ℝ → ℝ := u - fun s ↦ slope * s
    have hg_mono : MonotoneOn g (Set.Icc t₀ T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ T) (fun s hs ↦ ?_)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · obtain ⟨_, hdu, _⟩ := hu_deriv s hs
        have hdg := hdu.sub ((hasDerivAt_id s).const_mul slope)
        exact hdg.continuousAt.continuousWithinAt
      · rw [interior_Icc] at hs
        obtain ⟨_, hdu, _⟩ := hu_deriv s ⟨hs.1.le, hs.2.le⟩
        have hdg := hdu.sub ((hasDerivAt_id s).const_mul slope)
        exact hdg.differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        obtain ⟨du, hdu, hdu_ge⟩ := hu_deriv s ⟨hs.1.le, hs.2.le⟩
        have hdg : HasDerivAt g (du - slope) s :=
          (hdu.sub ((hasDerivAt_id s).const_mul slope)).congr_deriv (by ring)
        rw [hdg.deriv]
        have hu_ge : cLo * Φ t₀ ≤ u s :=
          hu₀_lb.trans (hu_mono ⟨le_rfl, ht₀T⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le)
        have hsq_ge : cLo ^ 2 * (Φ t₀) ^ 2 ≤ (u s) ^ 2 := by
          have hmul : (cLo * Φ t₀) ^ 2 ≤ (u s) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hcLo.le hΦ₀_pos.le) hu_ge 2
          linarith [show (cLo * Φ t₀) ^ 2 = cLo ^ 2 * (Φ t₀) ^ 2 by ring]
        have hmul_κ : slope ≤ κ * (u s) ^ 2 := by
          have h1 : κ * (cLo ^ 2 * (Φ t₀) ^ 2) ≤ κ * (u s) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ge hκ.le
          linarith [show slope = κ * (cLo ^ 2 * (Φ t₀) ^ 2) by dsimp [slope]; ring]
        linarith
    have hle := hg_mono ⟨le_rfl, ht₀T⟩ ⟨ht₀T, le_rfl⟩ ht₀T
    have huT_gt : cHi * ε ^ 2 < u T := by
      have hsub : C / (Φ t₀) ^ 2 < T - t₀ := by linarith
      have hmul : slope * (C / (Φ t₀) ^ 2) < slope * (T - t₀) :=
        mul_lt_mul_of_pos_left hsub hslope_pos
      have hcancel : slope * (C / (Φ t₀) ^ 2) = cHi * ε ^ 2 := by
        dsimp [slope, C]
        have hΦ2 : (Φ t₀) ^ 2 ≠ 0 := pow_ne_zero 2 hΦ₀_pos.ne'
        field_simp [hκ.ne', hcLo.ne', hΦ2]
      change u t₀ - slope * t₀ ≤ u T - slope * T at hle
      linarith
    have huT_lt : u T < cHi * ε ^ 2 := by
      have h1 := (hquad (y T) (w T) (hlt1 T ⟨ht₀T, le_rfl⟩)).2
      have h2 : cHi * Φ T < cHi * ε ^ 2 := mul_lt_mul_of_pos_left (hstay_Icc T ⟨ht₀T, le_rfl⟩) hcHi
      linarith
    linarith
  refine ⟨⟨C, hC, hfin⟩, fun {t₀ y w} hsol hne ↦ ?_⟩
  have hΦ₀_pos : 0 < w t₀ ^ 2 + (-p) * y t₀ ^ 2 := by
    rcases hne with hy | hw
    · nlinarith [sq_nonneg (w t₀), sq_pos_of_ne_zero hy]
    · nlinarith [sq_nonneg (y t₀), sq_pos_of_ne_zero hw]
  let T : ℝ := t₀ + C / (w t₀ ^ 2 + (-p) * y t₀ ^ 2) ^ 2 + 1
  have hT : t₀ + C / (w t₀ ^ 2 + (-p) * y t₀ ^ 2) ^ 2 < T := by dsimp [T]; linarith
  obtain ⟨t, ht, hexit⟩ := hfin (fun s hs ↦ hsol s hs.1) hne hT
  exact ⟨t, ht.1, hexit⟩

end HopfStabilityAndInstability

end Papers.arxiv_2110_01850
