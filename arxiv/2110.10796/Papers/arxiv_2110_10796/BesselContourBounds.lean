module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import Papers.arxiv_2110_10796.BesselMellin

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Truncated Mellin–Barnes Bessel Contour Estimates (`eq:2.10`–`eq:2.24`)

Establishes the horizontal contour-shift estimates, Stirling phase expansions, and Van der Corput
oscillatory integral bounds for the truncated Mellin–Barnes Bessel contour integral
`besselContourIntegral (3 / 2) (π ^ 2 * m * Y) (-δ) T` (`T = π * √(M * Y)`) from Section 2.1
of `arXiv:2110.10796v1`:

* **Case $m > M$** (``–``): shifting from
  $\mathrm{Re}(s) = -\delta$ to $\mathrm{Re}(s) = -1/4$ and applying Stirling's formula with an
  $O(t^{-2})$ phase derivative bound and first-derivative Van der Corput integration by parts.
* **Case $1 \le m \le M$** (``–``): shifting from
  $\mathrm{Re}(s) = -\delta$ to $\mathrm{Re}(s) = 1 - \delta$, bounding the oscillatory
  tail $[T, \infty)$ via monotone-weight Van der Corput amplitude lifting, and evaluating the
  complete vertical integral via `besselMellin_residue_shift` and `Real.besselJ_three_halves`.

## Main declarations

* `Papers.arxiv_2110_10796.norm_besselContourIntegral_gt_uncond`,
  `Papers.arxiv_2110_10796.norm_besselContourIntegral_gt`: upper bounds for `m > M`
  (``).
* `Papers.arxiv_2110_10796.norm_besselContourIntegral_sub_cos_le_uncond`,
  `Papers.arxiv_2110_10796.norm_besselContourIntegral_sub_cos_le`: cosine asymptotic estimates
  for `1 ≤ m ≤ M` (``).
* `Papers.arxiv_2110_10796.rpow_inv_log_le_of_le_mul`: bound on $M^\delta$ in the paper's
  regime $\delta = 1 / \log Y$, $M \le c_2 Y$.

## Source correspondence

Formalizes ``–`` and ``–`` from
`main.tex` (`arXiv:2110.10796v1`, lines 436–568).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2110_10796

/-! ### Elementary analytic, Stirling phase, and horizontal edge helpers -/

private lemma one_sub_cos_pi_div_four_pos : 0 < 1 - Real.cos (Real.pi / 4) := by
  rw [Real.cos_pi_div_four]
  have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  linarith

private lemma norm_cexp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp (max 0 z.re) := by
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * z)) (z * Complex.exp ((τ : ℂ) * z)) τ :=
    fun τ _ ↦ ((Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const z).cexp.congr_deriv
      (by simp [mul_comm])
  have hcont : Continuous (fun τ : ℝ ↦ z * Complex.exp ((τ : ℂ) * z)) := by fun_prop
  have hftc : ∫ τ in (0 : ℝ)..1, z * Complex.exp ((τ : ℂ) * z) = Complex.exp z - 1 := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [← hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖z‖ * Real.exp (max 0 z.re))
    (a := (0 : ℝ)) (b := 1) (f := fun τ : ℝ ↦ z * Complex.exp ((τ : ℂ) * z)) fun τ hτ ↦ by
      rw [uIoc_of_le zero_le_one] at hτ
      rw [norm_mul, Complex.norm_exp, show ((τ : ℂ) * z).re = τ * z.re by simp]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      rcases le_total 0 z.re with hz | hz
      · rw [max_eq_right hz]; nlinarith [hτ.2]
      · rw [max_eq_left hz]; nlinarith [hτ.1.le]

private lemma abs_arctan_le_abs (u : ℝ) : |Real.arctan u| ≤ |u| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.arctan) (f' := fun t ↦ 1 / (1 + t ^ 2)) (C := 1)
    (fun t _ ↦ (Real.hasDerivAt_arctan t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, one_div, abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg t]))
    (convex_Icc (-|u|) |u|) ⟨by linarith [abs_nonneg u], abs_nonneg u⟩ ⟨neg_abs_le u, le_abs_self u⟩
  simpa [Real.arctan_zero, Real.norm_eq_abs] using hmv

private lemma abs_arctan_sub_le (u : ℝ) : |Real.arctan u - u| ≤ |u| ^ 3 := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ t - Real.arctan t) (f' := fun t ↦ 1 - (1 + t ^ 2)⁻¹) (C := u ^ 2)
    (fun t _ ↦ ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan' t)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, show 1 - (1 + t ^ 2)⁻¹ = t ^ 2 / (1 + t ^ 2) by field_simp; ring,
        abs_of_nonneg (by positivity)]
      have htsq : t ^ 2 ≤ u ^ 2 := by
        rw [← sq_abs t, ← sq_abs u]; have htu : |t| ≤ |u| := abs_le.mpr ⟨ht.1, ht.2⟩
        nlinarith [abs_nonneg t]
      exact (div_le_self (sq_nonneg t) (by linarith [sq_nonneg t])).trans htsq)
    (convex_Icc (-|u|) |u|) ⟨by linarith [abs_nonneg u], abs_nonneg u⟩ ⟨neg_abs_le u, le_abs_self u⟩
  rw [sub_zero, Real.arctan_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  rw [abs_sub_comm]; exact hmv.trans_eq (by rw [← sq_abs u]; ring)

private lemma abs_log_norm_add_mul_I_sub_le {a t : ℝ} (ht : 0 < t) :
    |Real.log ‖(a : ℂ) + (t : ℂ) * Complex.I‖ - Real.log t| ≤ a ^ 2 / (2 * t ^ 2) := by
  have hdiff : Real.log ‖(a : ℂ) + (t : ℂ) * Complex.I‖ - Real.log t =
      Real.log (1 + a ^ 2 / t ^ 2) / 2 := by
    rw [Complex.norm_add_mul_I, Real.log_sqrt (by positivity),
      show Real.log t = Real.log (t ^ 2) / 2 by rw [Real.log_pow]; ring,
      ← sub_div, ← Real.log_div (by positivity) (by positivity)]
    congr 2; field_simp; ring
  have hnn : 0 ≤ Real.log (1 + a ^ 2 / t ^ 2) :=
    Real.log_nonneg (by linarith [div_nonneg (sq_nonneg a) (sq_nonneg t)])
  rw [hdiff, abs_of_nonneg (div_nonneg hnn zero_le_two)]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a ^ 2 / t ^ 2),
    show a ^ 2 / (2 * t ^ 2) = (a ^ 2 / t ^ 2) / 2 by ring]

private lemma mem_slitPlane_and_arg_le_of_re_pos {a t : ℝ} (ha : 0 < a) :
    let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
    z ∈ Complex.slitPlane ∧ z ≠ 0 ∧ |z.arg| ≤ Real.pi - Real.pi / 4 := by
  intro z
  have hz_re : 0 < z.re := by simpa [z] using ha
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz_re)
  exact ⟨hslit, Complex.slitPlane_ne_zero hslit,
    (Complex.abs_arg_le_pi_div_two_iff.mpr hz_re.le).trans (by linarith [Real.pi_pos])⟩

private lemma pi_sqrt_ge_one {M Y : ℝ} (hM : 1 ≤ M) (hY : 4 ≤ Y) :
    1 ≤ Real.pi * Real.sqrt (M * Y) := by
  have hsq : 2 ≤ Real.sqrt (M * Y) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; nlinarith)
  nlinarith [Real.two_le_pi]

private lemma pi_sqrt_sq {M Y : ℝ} (hM : 0 ≤ M) (hY : 0 ≤ Y) :
    (Real.pi * Real.sqrt (M * Y)) ^ 2 = Real.pi ^ 2 * M * Y := by
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hM hY)]; ring

private lemma rpow_neg_half_pi_sqrt_le {c₁ M Y : ℝ} (hc₁ : 0 < c₁) (hY : 0 < Y)
    (hcM : c₁ * Y ≤ M) :
    (Real.pi * Real.sqrt (M * Y)) ^ (-(1 / 2 : ℝ)) ≤
      Real.pi ^ (-(1 / 2 : ℝ)) * c₁ ^ (-(1 / 4 : ℝ)) * Y ^ (-(1 / 2 : ℝ)) := by
  have hM : 0 < M := lt_of_lt_of_le (mul_pos hc₁ hY) hcM
  have hT_eq : (Real.pi * Real.sqrt (M * Y)) ^ (-(1 / 2 : ℝ)) =
      Real.pi ^ (-(1 / 2 : ℝ)) * (M * Y) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.mul_rpow Real.pi_pos.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity)]
    congr 2; norm_num
  have hMY_le : (M * Y) ^ (-(1 / 4 : ℝ)) ≤ c₁ ^ (-(1 / 4 : ℝ)) * Y ^ (-(1 / 2 : ℝ)) :=
    calc (M * Y) ^ (-(1 / 4 : ℝ)) ≤ (c₁ * Y ^ 2) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
      _ = c₁ ^ (-(1 / 4 : ℝ)) * Y ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow hc₁.le (sq_nonneg _), ← Real.rpow_natCast Y 2, ← Real.rpow_mul hY.le]
          congr 2; push_cast; norm_num
  rw [hT_eq]
  exact (mul_le_mul_of_nonneg_left hMY_le (Real.rpow_nonneg Real.pi_pos.le _)).trans_eq (by ring)

private lemma div_rpow_eq_inv_rpow_neg {a b δ : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / b) ^ δ = (b / a) ^ (-δ) := by
  rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]

private lemma add_mul_le_max_mul_add {a b x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a * x + b * y ≤ max a b * (x + y) := by
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left a b) hx)
    (mul_le_mul_of_nonneg_right (le_max_right a b) hy)

private lemma ofReal_cpow_add_mul_I {u : ℝ} (hu : 0 < u) (x t : ℝ) :
    (u : ℂ) ^ ((x : ℂ) + (t : ℂ) * Complex.I) =
      ((u ^ x : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * Real.log u : ℝ) : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu.ne'), ← Complex.ofReal_log hu.le,
    show (Real.log u : ℂ) * ((x : ℂ) + (t : ℂ) * Complex.I) =
      ((x * Real.log u : ℝ) : ℂ) + Complex.I * ((t * Real.log u : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_add, Real.rpow_def_of_pos hu, Complex.ofReal_exp]
  congr 2; push_cast; ring

private noncomputable def stirlingSecConst : ℝ := 2 / (1 - Real.cos (Real.pi / 4)) ^ 3

private lemma stirlingSecConst_pos : 0 < stirlingSecConst := by
  have hcos := one_sub_cos_pi_div_four_pos
  dsimp only [stirlingSecConst]; positivity

private noncomputable def stirlingMain (z : ℂ) : ℂ :=
  (z - 1 / 2) * Complex.log z - z + (Real.log (2 * Real.pi) / 2 : ℝ)

private lemma stirlingMain_eq (x t : ℝ) :
    stirlingMain ((x : ℂ) + (t : ℂ) * Complex.I) =
      (((x - 1 / 2) * Real.log ‖(x : ℂ) + (t : ℂ) * Complex.I‖ -
          t * ((x : ℂ) + (t : ℂ) * Complex.I).arg - x + Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) +
      (((x - 1 / 2) * ((x : ℂ) + (t : ℂ) * Complex.I).arg +
          t * Real.log ‖(x : ℂ) + (t : ℂ) * Complex.I‖ - t : ℝ) : ℂ) * Complex.I := by
  have hlog : Complex.log ((x : ℂ) + (t : ℂ) * Complex.I) =
      (Real.log ‖(x : ℂ) + (t : ℂ) * Complex.I‖ : ℂ) +
      (((x : ℂ) + (t : ℂ) * Complex.I).arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  dsimp only [stirlingMain]; rw [hlog]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma stirlingMain_re (x t : ℝ) :
    (stirlingMain ((x : ℂ) + (t : ℂ) * Complex.I)).re =
      (x - 1 / 2) * Real.log ‖(x : ℂ) + (t : ℂ) * Complex.I‖ -
        t * ((x : ℂ) + (t : ℂ) * Complex.I).arg - x + Real.log (2 * Real.pi) / 2 := by
  rw [stirlingMain_eq]; simp

private lemma stirlingMain_im (x t : ℝ) :
    (stirlingMain ((x : ℂ) + (t : ℂ) * Complex.I)).im =
      (x - 1 / 2) * ((x : ℂ) + (t : ℂ) * Complex.I).arg +
        t * Real.log ‖(x : ℂ) + (t : ℂ) * Complex.I‖ - t := by
  rw [stirlingMain_eq]; simp

private lemma norm_logGamma_sub_stirlingMain_le {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    let z : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
    ‖TauCeti.logGamma z - stirlingMain z‖ ≤ stirlingSecConst / t := by
  intro z
  obtain ⟨_, hz_ne, hz_arg⟩ := mem_slitPlane_and_arg_le_of_re_pos (t := t) hx
  have hz_norm : t ≤ ‖z‖ := by simpa [z, abs_of_pos ht] using Complex.abs_im_le_norm z
  have hcos := one_sub_cos_pi_div_four_pos
  have h := TauCeti.norm_logGamma_sub_stirling_le (by positivity)
    (by linarith [Real.pi_pos]) hz_arg hz_ne
  refine h.trans ((div_le_div_of_nonneg_left zero_le_two (mul_pos (pow_pos hcos 3) ht)
    (mul_le_mul_of_nonneg_left hz_norm (pow_pos hcos 3).le)).trans_eq ?_)
  dsimp only [stirlingSecConst]; exact (div_div _ _ _).symm

private lemma stirling_coord_bounds {x t : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) (ht1 : 1 ≤ t) :
    let z : ℂ := (x : ℂ) + (t : ℂ) * Complex.I
    |(x - 1 / 2) * (Real.log ‖z‖ - Real.log t)| ≤ 12 / t ∧
    |t * Real.arctan (x / t) - x| ≤ 27 / t ∧
    |t * (Real.log ‖z‖ - Real.log t)| ≤ 5 / t ∧
    |(x - 1 / 2) * Real.arctan (x / t)| ≤ 8 / t := by
  intro z
  have ht0 : 0 < t := by linarith
  have htsq : t ≤ t ^ 2 := by nlinarith
  have hx2 : x ^ 2 ≤ 9 := (pow_le_pow_left₀ hx0.le hx3 2).trans (by norm_num)
  have hx3' : x ^ 3 ≤ 27 := (pow_le_pow_left₀ hx0.le hx3 3).trans (by norm_num)
  have h1 := abs_log_norm_add_mul_I_sub_le (a := x) ht0
  have hlog_bd : |Real.log ‖z‖ - Real.log t| ≤ 9 / (2 * t) := h1.trans <|
    div_le_div₀ (by norm_num) hx2 (by positivity) (mul_le_mul_of_nonneg_left htsq zero_le_two)
  have hx12 : |x - 1 / 2| ≤ 5 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have harc_le : |Real.arctan (x / t)| ≤ 3 / t := (abs_arctan_le_abs (x / t)).trans <| by
    rw [abs_div, abs_of_pos hx0, abs_of_pos ht0]; exact div_le_div_of_nonneg_right hx3 ht0.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_mul]
    calc |x - 1 / 2| * |Real.log ‖z‖ - Real.log t|
        ≤ (5 / 2) * (9 / (2 * t)) := mul_le_mul hx12 hlog_bd (abs_nonneg _) (by positivity)
      _ = (45 / 4 : ℝ) / t := by ring
      _ ≤ 12 / t := div_le_div_of_nonneg_right (by norm_num) ht0.le
  · rw [show t * Real.arctan (x / t) - x = t * (Real.arctan (x / t) - x / t) by field_simp,
      abs_mul, abs_of_pos ht0]
    calc t * |Real.arctan (x / t) - x / t|
        ≤ t * |x / t| ^ 3 := mul_le_mul_of_nonneg_left (abs_arctan_sub_le (x / t)) ht0.le
      _ = x ^ 3 / t ^ 2 := by rw [abs_div, abs_of_pos hx0, abs_of_pos ht0, div_pow]; field_simp
      _ ≤ 27 / t := div_le_div₀ (by norm_num) hx3' ht0 htsq
  · rw [abs_mul, abs_of_pos ht0]
    calc t * |Real.log ‖z‖ - Real.log t|
        ≤ t * (x ^ 2 / (2 * t ^ 2)) := mul_le_mul_of_nonneg_left h1 ht0.le
      _ = (x ^ 2 / 2) / t := by field_simp
      _ ≤ 5 / t := div_le_div_of_nonneg_right (by linarith) ht0.le
  · rw [abs_mul]
    calc |x - 1 / 2| * |Real.arctan (x / t)|
        ≤ (5 / 2) * (3 / t) := mul_le_mul hx12 harc_le (abs_nonneg _) (by positivity)
      _ = (15 / 2 : ℝ) / t := by ring
      _ ≤ 8 / t := div_le_div_of_nonneg_right (by norm_num) ht0.le

private lemma exists_stirling_gamma_ratio_bound :
    ∃ C > 0, ∀ {a b t : ℝ}, 0 < a → a ≤ 2 → 1 ≤ b → b ≤ 3 → a + b = 5 / 2 → 1 ≤ t →
      ‖Complex.Gamma ((a : ℂ) - (t : ℂ) * Complex.I) /
          Complex.Gamma ((b : ℂ) + (t : ℂ) * Complex.I) -
        ((t : ℂ) ^ ((a - b : ℝ) : ℂ) *
          Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (Complex.I * ((-2 * t * Real.log t + 2 * t : ℝ) : ℂ)))‖ ≤
      C * t ^ (a - b - 1) := by
  have hKs := stirlingSecConst_pos
  set C₀ : ℝ := 2 * stirlingSecConst + 104
  refine ⟨C₀ * Real.exp C₀, by positivity, fun {a b t} ha ha2 _ hb3 hab ht1 ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < b := by linarith
  let z₁ : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  let z₂ : ℂ := (b : ℂ) + (t : ℂ) * Complex.I
  obtain ⟨hz₁_slit, _, _⟩ := mem_slitPlane_and_arg_le_of_re_pos (t := t) ha
  obtain ⟨hz₂_slit, _, _⟩ := mem_slitPlane_and_arg_le_of_re_pos (t := t) hb0
  have hgam_eq : Complex.Gamma ((a : ℂ) - (t : ℂ) * Complex.I) / Complex.Gamma z₂ =
      Complex.exp (conj (TauCeti.logGamma z₁) - TauCeti.logGamma z₂) := by
    have hconj : (a : ℂ) - (t : ℂ) * Complex.I = conj z₁ := by apply Complex.ext <;> simp [z₁]
    rw [hconj, Complex.Gamma_conj, ← TauCeti.exp_logGamma hz₁_slit,
      ← TauCeti.exp_logGamma hz₂_slit, ← Complex.exp_conj, Complex.exp_sub]
  have hst₁ : ‖conj (TauCeti.logGamma z₁) - conj (stirlingMain z₁)‖ ≤ stirlingSecConst / t := by
    rw [← map_sub, Complex.norm_conj]; exact norm_logGamma_sub_stirlingMain_le ha ht0
  have hst₂ : ‖TauCeti.logGamma z₂ - stirlingMain z₂‖ ≤ stirlingSecConst / t :=
    norm_logGamma_sub_stirlingMain_le hb0 ht0
  let L : ℂ := (((a - b) * Real.log t : ℝ) : ℂ) +
    (((-2 * t * Real.log t + 2 * t - 3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I)
  have harg₁ : z₁.arg = Real.pi / 2 - Real.arctan (a / t) := Complex.arg_add_mul_I_of_pos ht0
  have harg₂ : z₂.arg = Real.pi / 2 - Real.arctan (b / t) := Complex.arg_add_mul_I_of_pos ht0
  obtain ⟨ha1, ha2', ha3, ha4⟩ := stirling_coord_bounds ha (by linarith) ht1
  obtain ⟨hb1, hb2', hb3', hb4⟩ := stirling_coord_bounds hb0 hb3 ht1
  change |(a - 1 / 2) * (Real.log ‖z₁‖ - Real.log t)| ≤ 12 / t at ha1
  change |t * (Real.log ‖z₁‖ - Real.log t)| ≤ 5 / t at ha3
  change |(b - 1 / 2) * (Real.log ‖z₂‖ - Real.log t)| ≤ 12 / t at hb1
  change |t * (Real.log ‖z₂‖ - Real.log t)| ≤ 5 / t at hb3'
  have hsub_abs : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y ↦ by
    rw [sub_eq_add_neg, ← abs_neg y]; exact abs_add_le x (-y)
  have hdiff_re : |(conj (stirlingMain z₁) - stirlingMain z₂ - L).re| ≤ 78 / t := by
    rw [show (conj (stirlingMain z₁) - stirlingMain z₂ - L).re =
        (a - 1 / 2) * (Real.log ‖z₁‖ - Real.log t) - (b - 1 / 2) * (Real.log ‖z₂‖ - Real.log t) +
          (t * Real.arctan (a / t) - a) - (t * Real.arctan (b / t) - b) by
      simp only [Complex.sub_re, Complex.conj_re]
      rw [stirlingMain_re a t, stirlingMain_re b t,
        show L.re = (a - b) * Real.log t by simp [L], harg₁, harg₂]; ring,
      show (78 : ℝ) / t = 12 / t + 12 / t + 27 / t + 27 / t by ring]
    linarith [hsub_abs ((a - 1 / 2) * (Real.log ‖z₁‖ - Real.log t) -
        (b - 1 / 2) * (Real.log ‖z₂‖ - Real.log t) + (t * Real.arctan (a / t) - a))
      (t * Real.arctan (b / t) - b), abs_add_le ((a - 1 / 2) * (Real.log ‖z₁‖ - Real.log t) -
        (b - 1 / 2) * (Real.log ‖z₂‖ - Real.log t)) (t * Real.arctan (a / t) - a),
      hsub_abs ((a - 1 / 2) * (Real.log ‖z₁‖ - Real.log t))
        ((b - 1 / 2) * (Real.log ‖z₂‖ - Real.log t)), ha1, hb1, ha2', hb2']
  have hdiff_im : |(conj (stirlingMain z₁) - stirlingMain z₂ - L).im| ≤ 26 / t := by
    rw [show (conj (stirlingMain z₁) - stirlingMain z₂ - L).im =
        -t * (Real.log ‖z₁‖ - Real.log t) - t * (Real.log ‖z₂‖ - Real.log t) +
          (a - 1 / 2) * Real.arctan (a / t) + (b - 1 / 2) * Real.arctan (b / t) by
      simp only [Complex.sub_im, Complex.conj_im]
      rw [stirlingMain_im a t, stirlingMain_im b t,
        show L.im = -2 * t * Real.log t + 2 * t - 3 * Real.pi / 4 by simp [L], harg₁, harg₂]
      linear_combination -(Real.pi / 2) * hab,
      show (26 : ℝ) / t = 5 / t + 5 / t + 8 / t + 8 / t by ring]
    have ha3' : |-t * (Real.log ‖z₁‖ - Real.log t)| ≤ 5 / t := by
      simpa [neg_mul, abs_neg] using ha3
    linarith [abs_add_le (-t * (Real.log ‖z₁‖ - Real.log t) -
        t * (Real.log ‖z₂‖ - Real.log t) + (a - 1 / 2) * Real.arctan (a / t))
      ((b - 1 / 2) * Real.arctan (b / t)), abs_add_le (-t * (Real.log ‖z₁‖ - Real.log t) -
        t * (Real.log ‖z₂‖ - Real.log t)) ((a - 1 / 2) * Real.arctan (a / t)),
      hsub_abs (-t * (Real.log ‖z₁‖ - Real.log t)) (t * (Real.log ‖z₂‖ - Real.log t)),
      ha3', hb3', ha4, hb4]
  set R : ℂ := conj (TauCeti.logGamma z₁) - TauCeti.logGamma z₂ - L
  have hR_le : ‖R‖ ≤ C₀ / t := by
    have hS_norm : ‖conj (stirlingMain z₁) - stirlingMain z₂ - L‖ ≤ 104 / t :=
      (Complex.norm_le_abs_re_add_abs_im _).trans
        ((add_le_add hdiff_re hdiff_im).trans_eq (by ring))
    rw [show R = (conj (TauCeti.logGamma z₁) - conj (stirlingMain z₁)) -
        (TauCeti.logGamma z₂ - stirlingMain z₂) +
        (conj (stirlingMain z₁) - stirlingMain z₂ - L) by dsimp only [R]; ring]
    exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add hst₁ hst₂) hS_norm).trans_eq (by dsimp only [C₀]; ring))
  have hR_re_le : R.re ≤ C₀ :=
    (Complex.re_le_norm R).trans (hR_le.trans (div_le_self (by positivity) ht1))
  have hL_exp : Complex.exp L = (t : ℂ) ^ ((a - b : ℝ) : ℂ) *
      Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (Complex.I * ((-2 * t * Real.log t + 2 * t : ℝ) : ℂ)) := by
    have hpow : (t : ℂ) ^ ((a - b : ℝ) : ℂ) = Complex.exp ((((a - b) * Real.log t : ℝ) : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
        ← Complex.ofReal_log ht0.le, ← Complex.ofReal_mul, mul_comm]
    rw [hpow, ← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [L]; push_cast; ring
  have hexp_diff : Complex.exp (conj (TauCeti.logGamma z₁) - TauCeti.logGamma z₂) - Complex.exp L =
      Complex.exp L * (Complex.exp R - 1) := by
    rw [show conj (TauCeti.logGamma z₁) - TauCeti.logGamma z₂ = L + R by dsimp only [R]; ring,
      Complex.exp_add]; ring
  rw [hgam_eq, ← hL_exp, hexp_diff, norm_mul]
  have hnorm_L : ‖Complex.exp L‖ = t ^ (a - b) := by
    rw [hL_exp, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.ofReal_re,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      show Complex.I * ((-2 * t * Real.log t + 2 * t : ℝ) : ℂ) =
        ((-2 * t * Real.log t + 2 * t : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hnorm_R : ‖Complex.exp R - 1‖ ≤ (C₀ * Real.exp C₀) / t :=
    (norm_cexp_sub_one_le R).trans <|
      (mul_le_mul hR_le (Real.exp_le_exp.mpr (max_le (by positivity) hR_re_le))
        (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  rw [hnorm_L, show a - b - 1 = (a - b) + (-1) by ring, Real.rpow_add ht0, Real.rpow_neg ht0.le,
    Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hnorm_R (Real.rpow_nonneg ht0.le _)).trans_eq (by ring)

private lemma norm_horiz_besselMellinKernel_le (a₀ a₁ : ℝ) (_ : a₀ ≤ a₁) :
    ∃ C > 0, ∀ {Y M δ m σ₁ σ₂ : ℝ}, 4 ≤ Y → 1 ≤ M → 0 < m → 0 < δ →
      a₀ ≤ σ₁ → σ₁ ≤ σ₂ → σ₂ ≤ a₁ →
      (∀ x ∈ Icc σ₁ σ₂, (m / M) ^ x ≤ (M / m) ^ δ) →
      let T := Real.pi * Real.sqrt (M * Y)
      ‖(2 * Real.pi * Complex.I)⁻¹ *
          ((∫ x in σ₁..σ₂,
              besselMellinKernel (3 / 2) (Real.pi ^ 2 * m * Y)
                ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) -
            (∫ x in σ₁..σ₂,
              besselMellinKernel (3 / 2) (Real.pi ^ 2 * m * Y)
                ((x : ℂ) + (T : ℂ) * Complex.I)))‖ ≤
        C * (σ₂ - σ₁) * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ := by
  obtain ⟨_, c₂, _, hc₂, hup⟩ := Complex.exists_vertical_strip_Gamma_bounds (1 - a₁) (1 - a₀)
  obtain ⟨c₁, _, hc₁, _, hlo⟩ :=
    Complex.exists_vertical_strip_Gamma_bounds (a₀ + 3 / 2) (a₁ + 3 / 2)
  refine ⟨(2 * Real.pi)⁻¹ * 2 * (c₂ / c₁), by positivity, ?_⟩
  intro Y M δ m σ₁ σ₂ hY hM hm hδ hσ₁a hσ₁₂ hσ₂a hmM T
  have hT_ge : 1 ≤ T := pi_sqrt_ge_one hM hY
  have hT_pos : 0 < T := by linarith
  have hT_sq : T ^ 2 = Real.pi ^ 2 * M * Y := pi_sqrt_sq (by linarith) (by linarith)
  have hpt : ∀ (sgn : ℝ), |sgn| = 1 →
      ‖∫ x in σ₁..σ₂,
          besselMellinKernel (3 / 2) (Real.pi ^ 2 * m * Y)
            ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
        (σ₂ - σ₁) * (c₂ / c₁) * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ := fun sgn hsgn ↦ by
    have hT_abs : 1 ≤ |sgn * T| := by rw [abs_mul, hsgn, one_mul, abs_of_pos hT_pos]; exact hT_ge
    have hbound : ∀ x ∈ uIoc σ₁ σ₂,
        ‖besselMellinKernel (3 / 2) (Real.pi ^ 2 * m * Y)
          ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
          (c₂ / c₁) * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ := fun x hx ↦ by
      rw [uIoc_of_le hσ₁₂] at hx
      have hx_Icc : x ∈ Icc σ₁ σ₂ := Ioc_subset_Icc_self hx
      have hx_a : x ∈ Icc a₀ a₁ := ⟨hσ₁a.trans hx_Icc.1, hx_Icc.2.trans hσ₂a⟩
      have hnum : ‖Complex.Gamma (1 - ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I))‖ ≤
          c₂ * T ^ ((1 - x) - 1 / 2) * Real.exp (-Real.pi * T / 2) := by
        rw [show (1 : ℂ) - ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) =
            ((1 - x : ℝ) : ℂ) - (sgn * T : ℝ) * Complex.I by push_cast; ring,
          Complex.norm_Gamma_sub_mul_I]
        have h := (hup (1 - x) ⟨by linarith [hx_a.2], by linarith [hx_a.1]⟩ (sgn * T) hT_abs).2
        rwa [abs_mul, hsgn, one_mul, abs_of_pos hT_pos] at h
      have hden : c₁ * T ^ ((x + 3 / 2) - 1 / 2) * Real.exp (-Real.pi * T / 2) ≤
          ‖Complex.Gamma (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) + (3 / 2 : ℝ))‖ := by
        rw [show ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) + ((3 / 2 : ℝ) : ℂ) =
            ((x + 3 / 2 : ℝ) : ℂ) + (sgn * T : ℝ) * Complex.I by push_cast; ring]
        have h := (hlo (x + 3 / 2) ⟨by linarith [hx_a.1], by linarith [hx_a.2]⟩ (sgn * T) hT_abs).1
        rwa [abs_mul, hsgn, one_mul, abs_of_pos hT_pos] at h
      have hquo : ‖Complex.Gamma (1 - ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) /
          Complex.Gamma (((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I) + (3 / 2 : ℝ))‖ ≤
          (c₂ / c₁) * T ^ (-1 / 2 - 2 * x) := by
        rw [norm_div]
        refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
        have hexp : Real.exp (-Real.pi * T / 2) ≠ 0 := (Real.exp_pos _).ne'
        have hr : T ^ ((1 - x) - 1 / 2) / T ^ ((x + 3 / 2) - 1 / 2) = T ^ (-1 / 2 - 2 * x) := by
          rw [← Real.rpow_sub hT_pos]; congr 1; ring
        rw [← hr]; field_simp
      have hu_pos : 0 < Real.pi ^ 2 * m * Y := by positivity
      have hpow : ‖((Real.pi ^ 2 * m * Y : ℝ) : ℂ) ^
          ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ = (Real.pi ^ 2 * m * Y) ^ x := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]; simp
      have hcombine : T ^ (-1 / 2 - 2 * x) * (Real.pi ^ 2 * m * Y) ^ x =
          T ^ (-(1 / 2 : ℝ)) * (m / M) ^ x := by
        have h1 : T ^ (-1 / 2 - 2 * x) = T ^ (-(1 / 2 : ℝ)) * (T ^ 2) ^ (-x) := by
          rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT_pos.le, ← Real.rpow_add hT_pos]
          congr 1; push_cast; ring
        have hmY : (Real.pi ^ 2 * m * Y) ^ x = (Real.pi ^ 2 * M * Y) ^ x * (m / M) ^ x := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; field_simp [show M ≠ 0 by linarith]
        rw [h1, hT_sq, hmY, mul_assoc, ← mul_assoc ((Real.pi ^ 2 * M * Y) ^ (-x)),
          ← Real.rpow_add (by positivity : 0 < Real.pi ^ 2 * M * Y), neg_add_cancel,
          Real.rpow_zero, one_mul]
      rw [besselMellinKernel_def, show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by push_cast; ring] at *
      rw [norm_mul, hpow]
      calc ‖_‖ * (Real.pi ^ 2 * m * Y) ^ x
          ≤ ((c₂ / c₁) * T ^ (-1 / 2 - 2 * x)) * (Real.pi ^ 2 * m * Y) ^ x :=
            mul_le_mul_of_nonneg_right hquo (Real.rpow_nonneg hu_pos.le _)
        _ = (c₂ / c₁) * T ^ (-(1 / 2 : ℝ)) * (m / M) ^ x := by rw [mul_assoc, hcombine]; ring
        _ ≤ (c₂ / c₁) * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ :=
            mul_le_mul_of_nonneg_left (hmM x hx_Icc) (by positivity)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [abs_of_nonneg (sub_nonneg.mpr hσ₁₂)] at hle; exact hle.trans_eq (by ring)
  have hbot := hpt (-1) (by simp)
  have htop := hpt 1 (by simp)
  simp only [neg_one_mul, one_mul] at hbot htop
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc (2 * Real.pi)⁻¹ * ‖(∫ x in σ₁..σ₂, _) - (∫ x in σ₁..σ₂, _)‖
      ≤ (2 * Real.pi)⁻¹ * (‖∫ x in σ₁..σ₂, _‖ + ‖∫ x in σ₁..σ₂, _‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ((σ₂ - σ₁) * (c₂ / c₁) * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ +
          (σ₂ - σ₁) * (c₂ / c₁) * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ) := by gcongr
    _ = (2 * Real.pi)⁻¹ * 2 * (c₂ / c₁) * (σ₂ - σ₁) * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ := by ring

/-! ### Oscillatory phase $f_m(t)$ and Van der Corput estimates -/

private noncomputable def besselPhase (m Y t : ℝ) : ℝ :=
  -2 * t * Real.log t + 2 * t + t * Real.log (Real.pi ^ 2 * m * Y)

private noncomputable def besselPhaseDeriv (m Y t : ℝ) : ℝ :=
  -2 * Real.log t + Real.log (Real.pi ^ 2 * m * Y)

private lemma hasDerivAt_besselPhase {m Y t : ℝ} (ht : 0 < t) :
    HasDerivAt (besselPhase m Y) (besselPhaseDeriv m Y t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -2 * x * Real.log x)
      ((-2) * (1 * Real.log t + t * t⁻¹)) t := by
    simpa [mul_assoc] using ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).const_mul (-2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h3 : HasDerivAt (fun x : ℝ ↦ x * Real.log (Real.pi ^ 2 * m * Y))
      (Real.log (Real.pi ^ 2 * m * Y)) t := by
    simpa using (hasDerivAt_id t).mul_const (Real.log (Real.pi ^ 2 * m * Y))
  refine ((h1.add h2).add h3).congr_deriv ?_
  dsimp only [besselPhaseDeriv]; field_simp [ht.ne']; ring

private lemma antitoneOn_besselPhaseDeriv (m Y : ℝ) :
    AntitoneOn (besselPhaseDeriv m Y) (Ioi 0) := fun _ hx _ _ hxy ↦ by
  dsimp only [besselPhaseDeriv]; linarith [Real.log_le_log hx hxy]

private lemma besselPhaseDeriv_at_T {M Y m : ℝ} (hM : 0 < M) (hY : 0 < Y) (hm : 0 < m) :
    besselPhaseDeriv m Y (Real.pi * Real.sqrt (M * Y)) = Real.log (m / M) := by
  dsimp only [besselPhaseDeriv]
  have hT : 0 < Real.pi * Real.sqrt (M * Y) := by positivity
  rw [show -2 * Real.log (Real.pi * Real.sqrt (M * Y)) =
      -(Real.log ((Real.pi * Real.sqrt (M * Y)) ^ 2)) by rw [Real.log_pow]; ring,
    pi_sqrt_sq hM.le hY.le, neg_add_eq_sub, ← Real.log_div (by positivity) (by positivity)]
  congr 1; field_simp [hM.ne', hY.ne', Real.pi_ne_zero]

private lemma norm_integral_exp_besselPhase_le {M Y m a b : ℝ}
    (hM : 0 < M) (hY : 0 < Y) (hMm : M < m) (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi * Real.sqrt (M * Y)) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (besselPhase m Y t : ℂ))‖ ≤
      4 * min (Real.pi * Real.sqrt (M * Y)) (Real.log (m / M))⁻¹ := by
  set T : ℝ := Real.pi * Real.sqrt (M * Y)
  have hm : 0 < m := hM.trans hMm
  have hlog : 0 < Real.log (m / M) := Real.log_pos ((one_lt_div hM).mpr hMm)
  have htriv : ‖∫ t in a..b, Complex.exp (Complex.I * (besselPhase m Y t : ℂ))‖ ≤ T := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) (a := a) (b := b)
      (f := fun t : ℝ ↦ Complex.exp (Complex.I * (besselPhase m Y t : ℂ))) fun t _ ↦ by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at h; linarith
  have hvdc : ‖∫ t in a..b, Complex.exp (Complex.I * (besselPhase m Y t : ℂ))‖ ≤
      4 * (Real.log (m / M))⁻¹ := by
    have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le zero_lt_one (ha.trans hx.1)
    have hpos_ge : ∀ x ∈ Icc a b, Real.log (m / M) ≤ besselPhaseDeriv m Y x := fun x hx ↦ by
      rw [← besselPhaseDeriv_at_T hM hY hm]
      exact antitoneOn_besselPhaseDeriv m Y (hsub hx) (show (0 : ℝ) < T by positivity)
        (hx.2.trans hb)
    have hcont : ContinuousOn (besselPhaseDeriv m Y) (Icc a b) :=
      ContinuousOn.add (continuousOn_const.mul
        (Real.continuousOn_log.mono fun x hx h0 ↦ (hsub hx).ne' h0)) continuousOn_const
    have hbound := MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv hab
      (fun x hx ↦ hasDerivAt_besselPhase (hsub hx)) hcont
      (Or.inr ((antitoneOn_besselPhaseDeriv m Y).mono hsub))
      (fun x hx ↦ (lt_of_lt_of_le hlog (hpos_ge x hx)).ne')
    refine hbound.trans ?_
    have ha_le := hpos_ge a ⟨le_rfl, hab⟩
    have hb_le := hpos_ge b ⟨hab, le_rfl⟩
    rw [abs_of_pos (lt_of_lt_of_le hlog ha_le), abs_of_pos (lt_of_lt_of_le hlog hb_le)]
    exact (add_le_add (div_le_div_of_nonneg_left zero_le_two hlog ha_le)
      (div_le_div_of_nonneg_left zero_le_two hlog hb_le)).trans_eq (by ring)
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min (htriv.trans (by linarith [show 0 < T by positivity])) hvdc

private lemma norm_integral_exp_besselPhase_tail_le {M Y m a b : ℝ}
    (hM : 0 < M) (hY : 0 < Y) (hm : 0 < m) (hmM : m < M)
    (ha : Real.pi * Real.sqrt (M * Y) ≤ a) (hab : a ≤ b) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (besselPhase m Y t : ℂ))‖ ≤
      4 * (Real.log (M / m))⁻¹ := by
  set T : ℝ := Real.pi * Real.sqrt (M * Y)
  have hT : 0 < T := by positivity
  have hlog_pos : 0 < Real.log (M / m) := Real.log_pos ((one_lt_div hm).mpr hmM)
  have hsub : Icc a b ⊆ Ioi 0 := fun x hx ↦ hT.trans_le (ha.trans hx.1)
  have hneg_le : ∀ x ∈ Icc a b, besselPhaseDeriv m Y x ≤ -Real.log (M / m) := fun x hx ↦ by
    have h1 : besselPhaseDeriv m Y x ≤ besselPhaseDeriv m Y T :=
      antitoneOn_besselPhaseDeriv m Y hT (hsub hx) (ha.trans hx.1)
    rw [besselPhaseDeriv_at_T hM hY hm] at h1; rwa [← Real.log_inv, inv_div]
  have hcont : ContinuousOn (besselPhaseDeriv m Y) (Icc a b) :=
    ContinuousOn.add (continuousOn_const.mul
      (Real.continuousOn_log.mono fun x hx h0 ↦ (hsub hx).ne' h0)) continuousOn_const
  have hbd := MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv hab
    (fun x hx ↦ hasDerivAt_besselPhase (hsub hx)) hcont
    (Or.inr ((antitoneOn_besselPhaseDeriv m Y).mono hsub))
    (fun x hx ↦ (lt_of_le_of_lt (hneg_le x hx) (neg_lt_zero.mpr hlog_pos)).ne)
  refine hbd.trans ?_
  have hpt : ∀ x ∈ Icc a b, 2 / |besselPhaseDeriv m Y x| ≤ 2 / Real.log (M / m) := fun x hx ↦ by
    have hx_neg : besselPhaseDeriv m Y x < 0 :=
      lt_of_le_of_lt (hneg_le x hx) (neg_lt_zero.mpr hlog_pos)
    exact div_le_div_of_nonneg_left zero_le_two hlog_pos
      (by rw [abs_of_neg hx_neg]; linarith [hneg_le x hx])
  exact (add_le_add (hpt a ⟨le_rfl, hab⟩) (hpt b ⟨hab, le_rfl⟩)).trans_eq (by ring)

/-! ### Case $m > M$: vertical line $\mathrm{Re}(s) = -1/4$ and derivative of Stirling error -/

private noncomputable def stirlingImagRem (u : ℝ) : ℝ :=
  -2 * (TauCeti.logGamma (((5 / 4 : ℝ) : ℂ) + (u : ℂ) * Complex.I)).im -
    (-2 * u * Real.log u + 2 * u - 3 * Real.pi / 4)

private noncomputable def stirlingImagRemDeriv (u : ℝ) : ℝ :=
  -2 * (Complex.digamma (((5 / 4 : ℝ) : ℂ) + (u : ℂ) * Complex.I)).re + 2 * Real.log u

private lemma exists_stirling_imag_deriv_bound :
    ∃ C > 0, ∀ {t : ℝ}, 1 ≤ t →
      |stirlingImagRem t| ≤ C / t ∧
      HasDerivAt stirlingImagRem (stirlingImagRemDeriv t) t ∧
      |stirlingImagRemDeriv t| ≤ C / t ^ 2 ∧
      ContinuousOn stirlingImagRemDeriv (Ici 1) := by
  have hKs := stirlingSecConst_pos
  set C_rem : ℝ := 2 * stirlingSecConst + 16
  refine ⟨C_rem, by positivity, fun {t} ht1 ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  let z : ℂ := ((5 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  obtain ⟨hz_slit, _, hz_arg⟩ := mem_slitPlane_and_arg_le_of_re_pos (a := 5 / 4) (t := t)
    (by norm_num)
  have hz_norm : t ≤ ‖z‖ := by simpa [z, abs_of_pos ht0] using Complex.abs_im_le_norm z
  have hphi_le : |stirlingImagRem t| ≤ C_rem / t := by
    have him_st : |(TauCeti.logGamma z - stirlingMain z).im| ≤ stirlingSecConst / t :=
      (Complex.abs_im_le_norm _).trans (norm_logGamma_sub_stirlingMain_le (by norm_num) ht0)
    have hSz_im : (stirlingMain z).im = (3 / 4 : ℝ) * z.arg + t * Real.log ‖z‖ - t := by
      have h1 := stirlingMain_im (5 / 4) t; dsimp only [z] at *; linarith
    have harg : z.arg = Real.pi / 2 - Real.arctan ((5 / 4 : ℝ) / t) :=
      Complex.arg_add_mul_I_of_pos ht0
    have hSz_diff : |-2 * (stirlingMain z).im -
        (-2 * t * Real.log t + 2 * t - 3 * Real.pi / 4)| ≤ 16 / t := by
      rw [show -2 * (stirlingMain z).im - (-2 * t * Real.log t + 2 * t - 3 * Real.pi / 4) =
          -2 * t * (Real.log ‖z‖ - Real.log t) + (3 / 2 : ℝ) * Real.arctan ((5 / 4 : ℝ) / t) by
        rw [hSz_im, harg]; ring]
      have h1_le : |-2 * t * (Real.log ‖z‖ - Real.log t)| ≤ 4 / t := by
        rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos ht0]
        calc 2 * t * |Real.log ‖z‖ - Real.log t| ≤ 2 * t * ((5 / 4 : ℝ) ^ 2 / (2 * t ^ 2)) :=
              mul_le_mul_of_nonneg_left (abs_log_norm_add_mul_I_sub_le (a := 5 / 4) ht0)
                (by positivity)
          _ = (25 / 16 : ℝ) / t := by field_simp; ring
          _ ≤ 4 / t := div_le_div_of_nonneg_right (by norm_num) ht0.le
      have h2_le : |(3 / 2 : ℝ) * Real.arctan ((5 / 4 : ℝ) / t)| ≤ 4 / t := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        have harc := (abs_arctan_le_abs ((5 / 4 : ℝ) / t)).trans <| by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4), abs_of_pos ht0]
        calc (3 / 2 : ℝ) * |Real.arctan ((5 / 4 : ℝ) / t)| ≤ (3 / 2) * ((5 / 4) / t) :=
              mul_le_mul_of_nonneg_left harc (by positivity)
          _ = (15 / 8 : ℝ) / t := by ring
          _ ≤ 4 / t := div_le_div_of_nonneg_right (by norm_num) ht0.le
      refine (abs_add_le _ _).trans ((add_le_add h1_le h2_le).trans ?_)
      rw [show 4 / t + 4 / t = (8 : ℝ) / t by ring]
      exact div_le_div_of_nonneg_right (by norm_num) ht0.le
    rw [show stirlingImagRem t = -2 * (TauCeti.logGamma z - stirlingMain z).im +
        (-2 * (stirlingMain z).im - (-2 * t * Real.log t + 2 * t - 3 * Real.pi / 4)) by
      dsimp only [stirlingImagRem, z]; simp only [Complex.sub_im]; ring]
    calc |_| ≤ |-2 * (TauCeti.logGamma z - stirlingMain z).im| +
            |-2 * (stirlingMain z).im - (-2 * t * Real.log t + 2 * t - 3 * Real.pi / 4)| :=
          abs_add_le _ _
      _ ≤ 2 * (stirlingSecConst / t) + 16 / t := by rw [abs_mul, abs_neg, abs_two]; gcongr
      _ = C_rem / t := by dsimp only [C_rem]; ring
  have hderiv : HasDerivAt stirlingImagRem (stirlingImagRemDeriv t) t := by
    have hline : HasDerivAt (fun u : ℝ ↦ ((5 / 4 : ℝ) : ℂ) + (u : ℂ) * Complex.I) Complex.I t := by
      simpa using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add ((5 / 4 : ℝ) : ℂ)
    have hlg : HasDerivAt (fun u : ℝ ↦ TauCeti.logGamma (((5 / 4 : ℝ) : ℂ) + (u : ℂ) * Complex.I))
        (Complex.digamma z * Complex.I) t := by
      have hda : HasDerivAt TauCeti.logGamma (Complex.digamma z) z := by
        rw [← TauCeti.deriv_logGamma hz_slit]
        exact (TauCeti.differentiableOn_logGamma.differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds hz_slit)).hasDerivAt
      exact hda.comp t hline
    have him : HasDerivAt
        (fun u : ℝ ↦ (TauCeti.logGamma (((5 / 4 : ℝ) : ℂ) + (u : ℂ) * Complex.I)).im)
        (Complex.digamma z).re t :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlg).congr_deriv (by simp)
    have hbase : HasDerivAt (fun u : ℝ ↦ -2 * u * Real.log u + 2 * u - 3 * Real.pi / 4)
        (-2 * Real.log t) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -2 * u * Real.log u)
          (-2 * (1 * Real.log t + t * t⁻¹)) t := by
        simpa [mul_assoc] using
          ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).const_mul (-2 : ℝ)
      have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      refine ((h1.add h2).sub_const (3 * Real.pi / 4)).congr_deriv ?_
      field_simp [ht0.ne']; ring
    refine ((him.const_mul (-2 : ℝ)).sub hbase).congr_deriv ?_
    dsimp only [stirlingImagRemDeriv, z]; ring
  have hderiv_le : |stirlingImagRemDeriv t| ≤ C_rem / t ^ 2 := by
    have hcos := one_sub_cos_pi_div_four_pos
    have hd_dig := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
      (by positivity) (by linarith [Real.pi_pos]) hz_arg
    have hd_re : |(Complex.digamma z - Complex.log z + (2 * z)⁻¹).re| ≤
        stirlingSecConst / t ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans (hd_dig.trans ?_)
      rw [show stirlingSecConst = 2 / (1 - Real.cos (Real.pi / 4)) ^ 3 by rfl, div_div]
      exact div_le_div_of_nonneg_left zero_le_two (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hz_norm 2) (by positivity))
    have hlog_re : |(Complex.log z).re - Real.log t| ≤ 2 / t ^ 2 := by
      rw [Complex.log_re]
      refine (abs_log_norm_add_mul_I_sub_le (a := 5 / 4) ht0).trans ?_
      rw [show (5 / 4 : ℝ) ^ 2 / (2 * t ^ 2) = (25 / 32 : ℝ) / t ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg t)
    have hinv_re : |((2 * z)⁻¹).re| ≤ 1 / t ^ 2 := by
      have hz2_re : (2 * z).re = 5 / 2 := by simp [z]; norm_num
      have hz2_im : (2 * z).im = 2 * t := by simp [z]
      have hnormSq : Complex.normSq (2 * z) = 25 / 4 + 4 * t ^ 2 := by
        rw [Complex.normSq_apply, hz2_re, hz2_im]; ring
      rw [Complex.inv_re, hnormSq, hz2_re, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2),
        abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [sq_nonneg t]
    rw [show stirlingImagRemDeriv t = -2 * ((Complex.digamma z - Complex.log z + (2 * z)⁻¹).re +
        ((Complex.log z).re - Real.log t) - ((2 * z)⁻¹).re) by
      dsimp only [stirlingImagRemDeriv, z]; simp only [Complex.add_re, Complex.sub_re]; ring,
      abs_mul, abs_neg, abs_two]
    have htri := (abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hd_re hlog_re)) hinv_re)
    calc 2 * |_| ≤ 2 * (stirlingSecConst / t ^ 2 + 2 / t ^ 2 + 1 / t ^ 2) :=
          mul_le_mul_of_nonneg_left htri zero_le_two
      _ = (2 * stirlingSecConst + 6) / t ^ 2 := by ring
      _ ≤ C_rem / t ^ 2 :=
          div_le_div_of_nonneg_right (by dsimp only [C_rem]; linarith) (sq_nonneg t)
  have hcont : ContinuousOn stirlingImagRemDeriv (Ici 1) := by
    have hdig_cont : ContinuousOn
        (fun u : ℝ ↦ Complex.digamma (((5 / 4 : ℝ) : ℂ) + (u : ℂ) * Complex.I)) (Ici 1) := by
      intro u _
      have hw : ((5 / 4 : ℝ) : ℂ) + (u : ℂ) * Complex.I ∈ Complex.slitPlane :=
        (mem_slitPlane_and_arg_le_of_re_pos (a := 5 / 4) (t := u) (by norm_num)).1
      have hana : AnalyticAt ℂ (deriv TauCeti.logGamma)
          (((5 / 4 : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
        (TauCeti.analyticOnNhd_logGamma _ hw).deriv
      have hev : deriv TauCeti.logGamma =ᶠ[𝓝 (((5 / 4 : ℝ) : ℂ) + (u : ℂ) * Complex.I)]
          Complex.digamma := by
        filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with w hw'
        exact TauCeti.deriv_logGamma hw'
      have hlin : Continuous (fun v : ℝ ↦ ((5 / 4 : ℝ) : ℂ) + (v : ℂ) * Complex.I) := by fun_prop
      exact (ContinuousAt.comp (g := Complex.digamma)
        (f := fun v : ℝ ↦ ((5 / 4 : ℝ) : ℂ) + (v : ℂ) * Complex.I)
        (hana.continuousAt.congr hev) hlin.continuousAt).continuousWithinAt
    refine ContinuousOn.add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hdig_cont)) ?_
    exact continuousOn_const.mul
      (Real.continuousOn_log.mono fun u hu h0 ↦ by have : u = 0 := h0; linarith [Set.mem_Ici.mp hu])
  exact ⟨hphi_le, hderiv, hderiv_le, hcont⟩

private lemma besselContourIntegral_neg_quarter_tail_le (C_rem : ℝ) (hC_rem : 0 < C_rem)
    (hrem : ∀ {t : ℝ}, 1 ≤ t →
      |stirlingImagRem t| ≤ C_rem / t ∧
      HasDerivAt stirlingImagRem (stirlingImagRemDeriv t) t ∧
      |stirlingImagRemDeriv t| ≤ C_rem / t ^ 2 ∧
      ContinuousOn stirlingImagRemDeriv (Ici 1))
    {Y M m : ℝ} (hY : 4 ≤ Y) (hM : 1 ≤ M) (hMm : M < m) :
    let T := Real.pi * Real.sqrt (M * Y)
    let u := Real.pi ^ 2 * m * Y
    ‖∫ t in (1 : ℝ)..T, besselMellinKernel (3 / 2) u (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      u ^ (-(1 / 4 : ℝ)) * ((4 + 4 * 2 * C_rem) * min T (Real.log (m / M))⁻¹) := by
  intro T u
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := hM0.trans hMm
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hT_ge : 1 ≤ T := pi_sqrt_ge_one hM hY
  have hT_pos : 0 < T := by linarith
  let f : ℝ → ℂ := fun t ↦ besselMellinKernel (3 / 2) u (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  let ψ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (stirlingImagRem x : ℂ)) - 1
  let ψ' : ℝ → ℂ := fun x ↦
    Complex.I * (stirlingImagRemDeriv x : ℂ) * Complex.exp (Complex.I * (stirlingImagRem x : ℂ))
  have hf_eq : ∀ t ∈ Icc 1 T,
      f t = ((u ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * (besselPhase m Y t : ℂ)) +
          ψ t * Complex.exp (Complex.I * (besselPhase m Y t : ℂ))) := fun t _ ↦ by
    have hgam_eq : Complex.Gamma (1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) /
        Complex.Gamma ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + ((3 / 2 : ℝ) : ℂ)) =
        Complex.exp (-2 * Complex.I *
          (TauCeti.logGamma (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).im) := by
      let z : ℂ := ((5 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [z]))
      have h1 : 1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = conj z := by
        rw [show conj z = ((5 / 4 : ℝ) : ℂ) - (t : ℂ) * Complex.I by
          simp only [z, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring]
        push_cast; ring
      have h2 : (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + ((3 / 2 : ℝ) : ℂ) = z := by
        dsimp only [z]; push_cast; ring
      rw [h1, h2, Complex.Gamma_conj, ← TauCeti.exp_logGamma hz_slit, ← Complex.exp_conj,
        ← Complex.exp_sub]
      congr 1; apply Complex.ext; · simp [z]
      · simp [z]; ring
    have hpow_eq : (u : ℂ) ^ (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ((u ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * Real.log u : ℝ) : ℂ)) := by
      simpa [neg_div] using ofReal_cpow_add_mul_I hu_pos (-(1 / 4)) t
    have hphase_eq : Complex.exp (-2 * Complex.I *
          (TauCeti.logGamma (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).im) *
          Complex.exp (Complex.I * ((t * Real.log u : ℝ) : ℂ)) =
        Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (Complex.I * (besselPhase m Y t : ℂ)) * (1 + ψ t) := by
      dsimp only [ψ, stirlingImagRem, besselPhase, u]
      rw [show 1 + (Complex.exp (Complex.I * _) - 1) = Complex.exp (Complex.I * _) by ring,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only [f]
    rw [besselMellinKernel_def, hgam_eq, hpow_eq, mul_left_comm, hphase_eq]; ring
  let e : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (besselPhase m Y t : ℂ))
  let H : ℝ → ℂ := fun t ↦ ∫ x in (1 : ℝ)..t, e x
  have he_cont : ContinuousOn e (Icc 1 T) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn fun t ht ↦
        (hasDerivAt_besselPhase (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt))
  have hH_bd : ∀ t ∈ Icc 1 T, ‖H t‖ ≤ 4 * min T (Real.log (m / M))⁻¹ := fun t ht ↦
    norm_integral_exp_besselPhase_le hM0 hY0 hMm le_rfl ht.1 ht.2
  have hψ_deriv : ∀ t ∈ Icc 1 T, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have ⟨_, hd, _, _⟩ := hrem ht.1
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (stirlingImagRem x : ℂ))
        (Complex.I * (stirlingImagRemDeriv t : ℂ)) t := hd.ofReal_comp.const_mul Complex.I
    simpa [ψ, ψ', mul_comm] using (h1.cexp.sub_const 1).congr_deriv (by ring)
  have hψ'_cont : ContinuousOn ψ' (Icc 1 T) := by
    have ⟨_, _, _, hc⟩ := hrem le_rfl
    have hφ_cont : ContinuousOn stirlingImagRem (Icc 1 T) := fun t ht ↦
      (hrem ht.1).2.1.continuousAt.continuousWithinAt
    exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (hc.mono Icc_subset_Ici_self))).mul
      (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont)))
  have hH_deriv : ∀ t ∈ Icc 1 T, HasDerivWithinAt H (e t) (Icc 1 T) t := fun t ht ↦ by
    have : Fact (t ∈ Icc 1 T) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((he_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (he_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (he_cont t ht)
  have hH_cont_u : ContinuousOn H (uIcc 1 T) := by
    rw [uIcc_of_le hT_ge]; exact fun t ht ↦ (hH_deriv t ht).continuousWithinAt
  have hψ_cont_u : ContinuousOn ψ (uIcc 1 T) := by
    rw [uIcc_of_le hT_ge]; exact fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
  have he_int : IntervalIntegrable e volume 1 T := he_cont.intervalIntegrable_of_Icc hT_ge
  have hψ'_int : IntervalIntegrable ψ' volume 1 T := hψ'_cont.intervalIntegrable_of_Icc hT_ge
  have h1_int : IntervalIntegrable (fun t ↦ e t * ψ t) volume 1 T :=
    he_int.mul_continuousOn hψ_cont_u
  have h2_int : IntervalIntegrable (fun t ↦ H t * ψ' t) volume 1 T :=
    hψ'_int.continuousOn_mul hH_cont_u
  have htot := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right hH_cont_u hψ_cont_u
    (fun t ht ↦ by
      rw [min_eq_left hT_ge, max_eq_right hT_ge] at ht
      exact ((hH_deriv t (mem_Icc_of_Ioo ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [min_eq_left hT_ge, max_eq_right hT_ge] at ht
      exact (hψ_deriv t (mem_Icc_of_Ioo ht)).hasDerivWithinAt)
    he_int hψ'_int
  rw [intervalIntegral.integral_add h1_int h2_int] at htot
  have hibp : ∫ t in (1 : ℝ)..T, ψ t * e t = ψ T * H T - ∫ t in (1 : ℝ)..T, H t * ψ' t := by
    have hcomm : ∫ t in (1 : ℝ)..T, ψ t * e t = ∫ t in (1 : ℝ)..T, e t * ψ t :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    have hHa : H 1 = 0 := intervalIntegral.integral_same
    rw [hcomm, eq_sub_of_add_eq htot, hHa, zero_mul, sub_zero, mul_comm (ψ T)]
  have hψT_bd : ‖ψ T‖ ≤ C_rem / T := by
    have ⟨hphiT, _, _, _⟩ := hrem hT_ge
    have h := norm_cexp_sub_one_le (Complex.I * (stirlingImagRem T : ℂ))
    simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, max_self, Real.exp_zero, mul_one, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans hphiT
  have hψ'_int_bd : ∫ t in (1 : ℝ)..T, ‖ψ' t‖ ≤ C_rem := by
    have hle : ∫ t in (1 : ℝ)..T, ‖ψ' t‖ ≤ ∫ t in (1 : ℝ)..T, C_rem * t ^ (-2 : ℝ) := by
      refine intervalIntegral.integral_mono_on hT_ge hψ'_int.norm
        ((intervalIntegral.intervalIntegrable_rpow (r := (-2 : ℝ)) (Or.inr (by
          rw [uIcc_of_le hT_ge]; intro h; linarith [h.1]))).const_mul C_rem) fun t ht ↦ ?_
      have ⟨_, _, hdt, _⟩ := hrem ht.1
      dsimp only [ψ']
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        show Complex.I * (stirlingImagRem t : ℂ) = (stirlingImagRem t : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.rpow_neg (by linarith [ht.1]),
        show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv]
      exact hdt
    have hval : ∫ t in (1 : ℝ)..T, C_rem * t ^ (-2 : ℝ) = C_rem * (1 - T⁻¹) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, by
        rw [uIcc_of_le hT_ge]; intro h; linarith [h.1]⟩),
        show (-2 : ℝ) + 1 = -1 by norm_num, Real.one_rpow, Real.rpow_neg_one, div_neg, div_one]
      ring
    rw [hval] at hle
    exact hle.trans (mul_le_of_le_one_right hC_rem.le (by linarith [inv_nonneg.mpr hT_pos.le]))
  have hB_nn : 0 ≤ 4 * min T (Real.log (m / M))⁻¹ :=
    mul_nonneg (by norm_num) (le_min hT_pos.le
      (inv_nonneg.mpr (Real.log_nonneg ((one_le_div hM0).mpr hMm.le))))
  have hrem_int_bd : ‖∫ t in (1 : ℝ)..T, ψ t * e t‖ ≤
      (2 * C_rem) * (4 * min T (Real.log (m / M))⁻¹) := by
    rw [hibp]
    calc ‖ψ T * H T - ∫ t in (1 : ℝ)..T, H t * ψ' t‖
        ≤ ‖ψ T‖ * ‖H T‖ + ‖∫ t in (1 : ℝ)..T, H t * ψ' t‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_mul _ _).le le_rfl)
      _ ≤ (C_rem / T) * (4 * min T (Real.log (m / M))⁻¹) +
            ∫ t in (1 : ℝ)..T, ‖ψ' t‖ * (4 * min T (Real.log (m / M))⁻¹) := by
          gcongr
          · exact hH_bd T ⟨hT_ge, le_rfl⟩
          · refine intervalIntegral.norm_integral_le_of_norm_le hT_ge ?_
              (hψ'_int.norm.mul_const _)
            filter_upwards with t ht
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left (hH_bd t (Ioc_subset_Icc_self ht)) (norm_nonneg _)
      _ ≤ C_rem * (4 * min T (Real.log (m / M))⁻¹) +
            C_rem * (4 * min T (Real.log (m / M))⁻¹) := by
          rw [intervalIntegral.integral_mul_const]; gcongr; exact div_le_self hC_rem.le hT_ge
      _ = (2 * C_rem) * (4 * min T (Real.log (m / M))⁻¹) := by ring
  have he_bd : ‖∫ t in (1 : ℝ)..T, e t‖ ≤ 4 * min T (Real.log (m / M))⁻¹ :=
    norm_integral_exp_besselPhase_le hM0 hY0 hMm le_rfl hT_ge le_rfl
  have hcongr_int : ∫ t in (1 : ℝ)..T, f t =
      ((u ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
        ((∫ t in (1 : ℝ)..T, e t) + ∫ t in (1 : ℝ)..T, ψ t * e t) := by
    rw [← intervalIntegral.integral_add he_int (h1_int.congr fun t _ ↦ mul_comm _ _),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t ht ↦ hf_eq t (by rwa [uIcc_of_le hT_ge] at ht)
  change ‖∫ t in (1 : ℝ)..T, f t‖ ≤ _
  rw [hcongr_int, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add he_bd hrem_int_bd))
    (by positivity)).trans_eq (by ring)

/-- General bound on `besselContourIntegral (3 / 2) (π ^ 2 * m * Y) (-δ) T` for `m > M`,
`Y ≥ 4`, `M ≥ 1`, `δ ∈ (0, 1 / 8]`, `T = π * √(M * Y)` (``–``). -/
theorem norm_besselContourIntegral_gt_uncond :
    ∃ C > 0, ∀ {Y M δ m : ℝ}, 4 ≤ Y → 1 ≤ M → 0 < δ → δ ≤ 1 / 8 → M < m →
      let T := Real.pi * Real.sqrt (M * Y)
      ‖besselContourIntegral (3 / 2) (Real.pi ^ 2 * m * Y) (-δ) T‖ ≤
        C * ((m * Y) ^ (-(1 / 4 : ℝ)) * (1 + min T (Real.log (m / M))⁻¹) +
          T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ) := by
  obtain ⟨C_horiz, _, hhoriz⟩ := norm_horiz_besselMellinKernel_le (-1 / 4) 0 (by norm_num)
  obtain ⟨C_rem, hC_rem, hrem⟩ := exists_stirling_imag_deriv_bound
  set C_main : ℝ := Real.pi ^ (-(3 / 2 : ℝ)) * (5 + 8 * C_rem)
  refine ⟨max C_main C_horiz, lt_max_of_lt_left (by positivity), ?_⟩
  intro Y M δ m hY hM hδ hδ8 hMm T
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := hM0.trans hMm
  have hu_pos : 0 < Real.pi ^ 2 * m * Y := by positivity
  have hT_ge : 1 ≤ T := pi_sqrt_ge_one hM hY
  have hT_pos : 0 < T := by linarith
  have hshift := besselContourIntegral_sub_eq (w := 3 / 2) (u := Real.pi ^ 2 * m * Y)
    (σ₁ := -1 / 4) (σ₂ := -δ) (T := T) hu_pos (by norm_num) (by linarith) (by linarith) hT_pos.le
  have hhoriz_bd : ‖besselContourIntegral (3 / 2) (Real.pi ^ 2 * m * Y) (-1 / 4) T -
      besselContourIntegral (3 / 2) (Real.pi ^ 2 * m * Y) (-δ) T‖ ≤
      C_horiz * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ := by
    rw [hshift]
    have hbd := hhoriz (σ₁ := -1 / 4) (σ₂ := -δ) hY hM hm0 hδ le_rfl (by linarith) (by linarith)
      fun x hx ↦ by
        rw [div_rpow_eq_inv_rpow_neg hM0 hm0]
        exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hM0).mpr hMm.le) hx.2
    have hlen : -δ - (-1 / 4 : ℝ) ≤ 1 := by linarith
    refine hbd.trans ?_
    calc C_horiz * (-δ - (-1 / 4 : ℝ)) * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ
        ≤ C_horiz * 1 * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ := by gcongr
      _ = C_horiz * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ := by ring
  set u : ℝ := Real.pi ^ 2 * m * Y
  let f : ℝ → ℂ := fun t ↦ besselMellinKernel (3 / 2) u (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hf_cont : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    let s : ℂ := ((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 - z)) s :=
      (Complex.differentiableAt_Gamma _ fun k hk ↦ by
        have hre := congrArg Complex.re hk; simp [s] at hre; linarith).comp _
        ((differentiableAt_const _).sub differentiableAt_id)
    have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + ((3 / 2 : ℝ) : ℂ))) s :=
      (Complex.differentiableAt_Gamma _ fun k hk ↦ by
        have hre := congrArg Complex.re hk; simp [s] at hre; linarith).comp _
        (differentiableAt_id.add (differentiableAt_const _))
    have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ (u : ℂ) ^ z) s :=
      ((differentiableAt_const ((Real.log u : ℝ) : ℂ)).mul
        differentiableAt_id).cexp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by
          change (u : ℂ) ^ z = Complex.exp (((Real.log u : ℝ) : ℂ) * z)
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hu_pos.ne'),
            ← Complex.ofReal_log hu_pos.le])
    have hne : Complex.Gamma (s + ((3 / 2 : ℝ) : ℂ)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [s]; norm_num)
    have hg : ContinuousAt (besselMellinKernel (3 / 2) u) s :=
      ((h1.div h2 hne).mul h3).continuousAt.congr
        (Filter.Eventually.of_forall fun z ↦ (besselMellinKernel_def _ _ z).symm)
    exact hg.comp (f := fun x : ℝ ↦ ((-1 / 4 : ℝ) : ℂ) + (x : ℂ) * Complex.I) (by fun_prop)
  have hsplit_int : ∫ t in (-T)..T, f t =
      (∫ t in (-T)..(-1), f t) + (∫ t in (-1 : ℝ)..1, f t) + (∫ t in (1 : ℝ)..T, f t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-T) (-1))
      (hf_cont.intervalIntegrable (μ := volume) (-1) 1)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (-T) 1)
      (hf_cont.intervalIntegrable (μ := volume) 1 T)
    rw [← h1] at h2; exact h2.symm
  have hneg_norm : ‖∫ t in (-T)..(-1), f t‖ = ‖∫ t in (1 : ℝ)..T, f t‖ := by
    have heq : ∫ t in (-T)..(-1), f t = conj (∫ t in (1 : ℝ)..T, f t) := by
      rw [show (∫ t in (-T)..(-1), f t) = ∫ t in (1 : ℝ)..T, f (-t) by
        simp [intervalIntegral.integral_comp_neg], intervalIntegral.integral_of_le hT_ge,
        intervalIntegral.integral_of_le hT_ge, ← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      dsimp only [f]; rw [show ((-1 / 4 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I =
          conj (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) by
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring]
      exact besselMellinKernel_conj (3 / 2) hu_pos _
    rw [heq, Complex.norm_conj]
  have hpow_u : u ^ (-(1 / 4 : ℝ)) = Real.pi ^ (-(1 / 2 : ℝ)) * (m * Y) ^ (-(1 / 4 : ℝ)) := by
    dsimp only [u]; rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast Real.pi 2, ← Real.rpow_mul Real.pi_pos.le]; congr 2; push_cast; ring
  have hmid_bd : ‖∫ t in (-1 : ℝ)..1, f t‖ ≤ 2 * u ^ (-(1 / 4 : ℝ)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := u ^ (-(1 / 4 : ℝ)))
      (a := (-1 : ℝ)) (b := 1) (f := f) fun t _ ↦ ?_).trans_eq
      (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - (-1 : ℝ))]; ring)
    dsimp only [f]; rw [besselMellinKernel_def, norm_mul, norm_div]
    have hconj : 1 - (((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        conj ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + ((3 / 2 : ℝ) : ℂ)) := by
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    have hne := Complex.Gamma_ne_zero_of_re_pos (by simp; norm_num :
      0 < ((((-1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + ((3 / 2 : ℝ) : ℂ)).re)
    rw [hconj, Complex.Gamma_conj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne),
      one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu_pos]; simp [neg_div]
  have htail_bd := besselContourIntegral_neg_quarter_tail_le C_rem hC_rem hrem hY hM hMm
  have hmin_nn : 0 ≤ min T (Real.log (m / M))⁻¹ :=
    le_min hT_pos.le (inv_nonneg.mpr (Real.log_nonneg ((one_le_div hM0).mpr hMm.le)))
  have hv_bd : ‖besselContourIntegral (3 / 2) u (-1 / 4) T‖ ≤
      C_main * ((m * Y) ^ (-(1 / 4 : ℝ)) * (1 + min T (Real.log (m / M))⁻¹)) := by
    rw [besselContourIntegral_def, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_two,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      intervalIntegral.integral_mul_const, norm_mul, Complex.norm_I, mul_one]
    change (2 * Real.pi)⁻¹ * ‖∫ t in (-T)..T, f t‖ ≤ _; rw [hsplit_int]
    have h2pi_eq : (2 * Real.pi)⁻¹ * (Real.pi ^ (-(1 / 2 : ℝ)) * (2 + 2 * (4 + 4 * 2 * C_rem))) =
        C_main := by
      have hpow_pi : Real.pi⁻¹ * Real.pi ^ (-(1 / 2 : ℝ)) = Real.pi ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add Real.pi_pos]; congr 1; norm_num
      dsimp only [C_main]; rw [← hpow_pi]; ring
    calc (2 * Real.pi)⁻¹ * ‖(∫ t in (-T)..(-1), f t) + (∫ t in (-1 : ℝ)..1, f t) + _‖
        ≤ (2 * Real.pi)⁻¹ * (‖∫ t in (-1 : ℝ)..1, f t‖ + 2 * ‖∫ t in (1 : ℝ)..T, f t‖) := by
          gcongr
          exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_eq
            (by rw [hneg_norm]; ring)
      _ ≤ (2 * Real.pi)⁻¹ * (Real.pi ^ (-(1 / 2 : ℝ)) * (m * Y) ^ (-(1 / 4 : ℝ)) *
            (2 + 2 * (4 + 4 * 2 * C_rem) * min T (Real.log (m / M))⁻¹)) := by
          gcongr
          rw [← hpow_u]
          exact (add_le_add hmid_bd (mul_le_mul_of_nonneg_left htail_bd zero_le_two)).trans_eq
            (by ring)
      _ ≤ (2 * Real.pi)⁻¹ * (Real.pi ^ (-(1 / 2 : ℝ)) * (m * Y) ^ (-(1 / 4 : ℝ)) *
            ((2 + 2 * (4 + 4 * 2 * C_rem)) * (1 + min T (Real.log (m / M))⁻¹))) := by
          gcongr; linarith
      _ = C_main * ((m * Y) ^ (-(1 / 4 : ℝ)) * (1 + min T (Real.log (m / M))⁻¹)) := by
          rw [← h2pi_eq]; ring
  calc ‖besselContourIntegral (3 / 2) u (-δ) T‖
      ≤ ‖besselContourIntegral (3 / 2) u (-1 / 4) T‖ +
          ‖besselContourIntegral (3 / 2) u (-1 / 4) T -
            besselContourIntegral (3 / 2) u (-δ) T‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (besselContourIntegral (3 / 2) u (-1 / 4) T)
          (besselContourIntegral (3 / 2) u (-1 / 4) T - besselContourIntegral (3 / 2) u (-δ) T)
    _ ≤ C_main * ((m * Y) ^ (-(1 / 4 : ℝ)) * (1 + min T (Real.log (m / M))⁻¹)) +
          C_horiz * (T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ) := by linarith [hv_bd, hhoriz_bd]
    _ ≤ max C_main C_horiz * ((m * Y) ^ (-(1 / 4 : ℝ)) * (1 + min T (Real.log (m / M))⁻¹) +
          T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ) :=
        add_mul_le_max_mul_add (by positivity) (by positivity)

/-! ### Case $1 \le m \le M$: shift to $\mathrm{Re}(s) = 1 - \delta$ and tail estimate -/

private lemma norm_integral_Ioi_le_of_rpow_bound {h : ℝ → ℂ} {T C p : ℝ}
    (hT : 0 < T) (hp : p < -1) (hbd : ∀ t, T < t → ‖h t‖ ≤ C * t ^ p) :
    ‖∫ t in Ioi T, h t‖ ≤ C * T ^ (p + 1) / (-(p + 1)) := by
  refine (norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt hp hT).const_mul C) ?_).trans_eq
    (by rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hT, neg_div, mul_neg, div_neg,
      mul_div_assoc'])
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hbd t ht

private lemma bessel_tail_weight_nonneg {M m T : ℝ} (hT : 0 ≤ T) (hm : 0 < m) (hmM : m ≤ M) :
    0 ≤ if m = M then T else min T (Real.log (M / m))⁻¹ := by
  split_ifs
  · exact hT
  · exact le_min hT (inv_nonneg.mpr (Real.log_nonneg ((one_le_div hm).mpr hmM)))

private lemma norm_bessel_three_halves_sub_cos_le {m Y : ℝ} (hm : 0 < m) (hY : 0 < Y) :
    ‖(((Real.pi ^ 2 * m * Y) ^ (1 - (3 / 2 : ℝ) / 2) *
          Real.besselJ (3 / 2) (2 * Real.sqrt (Real.pi ^ 2 * m * Y)) : ℝ) : ℂ) -
        (-(Real.pi : ℂ) ^ (-(1 / 2 : ℝ) : ℂ) *
          Complex.cos (2 * Real.pi * Real.sqrt (m * Y)))‖ ≤
      (2 * Real.pi ^ (3 / 2 : ℝ))⁻¹ * (m * Y) ^ (-(1 / 2 : ℝ)) := by
  have hsqrt_u : Real.sqrt (Real.pi ^ 2 * m * Y) = Real.pi * Real.sqrt (m * Y) := by
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
  have hx : 0 < 2 * Real.pi * Real.sqrt (m * Y) := by positivity
  have hbes := Real.besselJ_three_halves hx
  have hpow : (Real.pi ^ 2 * m * Y) ^ (1 - (3 / 2 : ℝ) / 2) *
      Real.sqrt (2 / (Real.pi * (2 * Real.pi * Real.sqrt (m * Y)))) =
      Real.pi ^ (-(1 / 2 : ℝ)) := by
    rw [show (1 - (3 / 2 : ℝ) / 2 : ℝ) = 1 / 4 by norm_num,
      show 2 / (Real.pi * (2 * Real.pi * Real.sqrt (m * Y))) =
        (Real.pi ^ 2 * Real.sqrt (m * Y))⁻¹ by field_simp [Real.pi_ne_zero],
      Real.sqrt_inv, Real.sqrt_mul (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le,
      Real.sqrt_eq_rpow (Real.sqrt (m * Y)), Real.sqrt_eq_rpow (m * Y),
      ← Real.rpow_mul (by positivity), mul_assoc, Real.mul_rpow (sq_nonneg Real.pi) (by positivity),
      ← Real.rpow_natCast Real.pi 2, ← Real.rpow_mul Real.pi_pos.le,
      show ((2 : ℕ) : ℝ) * (1 / 4) = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, mul_inv, ← Real.rpow_neg (by positivity)]
    have hcancel : (m * Y) ^ (1 / 4 : ℝ) * (m * Y) ^ (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
    calc Real.pi ^ (1 / 2 : ℝ) * (m * Y) ^ (1 / 4 : ℝ) * (Real.pi⁻¹ * (m * Y) ^ (-(1 / 4 : ℝ)))
        = (Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (-1 : ℝ)) *
            ((m * Y) ^ (1 / 4 : ℝ) * (m * Y) ^ (-(1 / 4 : ℝ))) := by rw [Real.rpow_neg_one]; ring
      _ = Real.pi ^ (-(1 / 2 : ℝ)) := by
          rw [hcancel, mul_one, ← Real.rpow_add Real.pi_pos]; congr 1; norm_num
  have hcos_eq : (-(Real.pi : ℂ) ^ (-(1 / 2 : ℝ) : ℂ) *
      Complex.cos (2 * Real.pi * Real.sqrt (m * Y))) =
      ((-(Real.pi ^ (-(1 / 2 : ℝ)) * Real.cos (2 * Real.pi * Real.sqrt (m * Y))) : ℝ) : ℂ) := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) * (Real.sqrt (m * Y) : ℂ) =
        ((2 * Real.pi * Real.sqrt (m * Y) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, show (-(1 / 2 : ℝ) : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow Real.pi_pos.le]
    push_cast; ring
  rw [hsqrt_u, ← mul_assoc 2 Real.pi, hbes, ← mul_assoc, hpow, hcos_eq, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs,
    show Real.pi ^ (-(1 / 2 : ℝ)) *
        (Real.sin (2 * Real.pi * Real.sqrt (m * Y)) / (2 * Real.pi * Real.sqrt (m * Y)) -
          Real.cos (2 * Real.pi * Real.sqrt (m * Y))) -
        -(Real.pi ^ (-(1 / 2 : ℝ)) * Real.cos (2 * Real.pi * Real.sqrt (m * Y))) =
      Real.pi ^ (-(1 / 2 : ℝ)) *
        (Real.sin (2 * Real.pi * Real.sqrt (m * Y)) / (2 * Real.pi * Real.sqrt (m * Y))) by ring,
    abs_mul, abs_div, abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _), abs_of_pos hx]
  calc Real.pi ^ (-(1 / 2 : ℝ)) *
        (|Real.sin (2 * Real.pi * Real.sqrt (m * Y))| / (2 * Real.pi * Real.sqrt (m * Y)))
      ≤ Real.pi ^ (-(1 / 2 : ℝ)) * (1 / (2 * Real.pi * Real.sqrt (m * Y))) := by
        gcongr; exact Real.abs_sin_le_one _
    _ = (2 * Real.pi ^ (3 / 2 : ℝ))⁻¹ * (m * Y) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
          Real.rpow_one, Real.rpow_neg Real.pi_pos.le, Real.rpow_neg (by positivity)]
        have hsqrt_ne : (m * Y) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        have hpi_ne : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := by positivity
        field_simp [Real.pi_ne_zero]

private lemma besselContourIntegral_one_sub_delta_tail_le (C_stirl : ℝ) (hC_stirl : 0 < C_stirl)
    (hstirl : ∀ {a b t : ℝ}, 0 < a → a ≤ 2 → 1 ≤ b → b ≤ 3 → a + b = 5 / 2 → 1 ≤ t →
      ‖Complex.Gamma ((a : ℂ) - (t : ℂ) * Complex.I) /
          Complex.Gamma ((b : ℂ) + (t : ℂ) * Complex.I) -
        ((t : ℂ) ^ ((a - b : ℝ) : ℂ) *
          Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (Complex.I * ((-2 * t * Real.log t + 2 * t : ℝ) : ℂ)))‖ ≤
      C_stirl * t ^ (a - b - 1))
    {Y M δ m : ℝ} (hY : 4 ≤ Y) (hM : 1 ≤ M) (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    let T := Real.pi * Real.sqrt (M * Y)
    let u := Real.pi ^ 2 * m * Y
    ‖∫ t in Ioi T, besselMellinKernel (3 / 2) u ((1 - δ : ℝ) + (t : ℂ) * Complex.I) *
        Complex.I‖ ≤
      (4 + (4 / 9) * C_stirl) * T ^ (-(1 / 2 : ℝ)) *
        (1 + if m = M then T else min T (Real.log (M / m))⁻¹) := by
  intro T u
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := by linarith
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hT_ge : 1 ≤ T := pi_sqrt_ge_one hM hY
  have hT_pos : 0 < T := by linarith
  let g : ℝ → ℂ := fun t ↦
    besselMellinKernel (3 / 2) u ((1 - δ : ℝ) + (t : ℂ) * Complex.I) * Complex.I
  have hg_int : Integrable g :=
    besselMellinKernel_verticalIntegrable_of_lt_one (by norm_num) hu_pos (by linarith) (by linarith)
  let main : ℝ → ℂ := fun t ↦
    ((u ^ (1 - δ) : ℝ) : ℂ) * Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
      ((t ^ (-5 / 2 + 2 * δ : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (besselPhase m Y t : ℂ)) * Complex.I
  let err : ℝ → ℂ := fun t ↦ g t - main t
  have hmain_eq : ∀ t : ℝ, 1 ≤ t →
      main t = ((u ^ (1 - δ) : ℝ) : ℂ) *
        (Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
          ((t : ℂ) ^ ((-5 / 2 + 2 * δ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((-2 * t * Real.log t + 2 * t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t * Real.log u : ℝ) : ℂ)) * Complex.I) := fun t ht ↦ by
    have ht0 : 0 < t := by linarith
    have hexp_mul :
        Complex.exp (Complex.I * ((-2 * t * Real.log t + 2 * t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t * Real.log u : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (besselPhase m Y t : ℂ)) := by
      rw [← Complex.exp_add]; dsimp only [besselPhase, u]; congr 1; push_cast; ring
    dsimp only [main]; rw [← Complex.ofReal_cpow ht0.le, ← hexp_mul]; ring
  have herr_bd : ∀ t, T < t →
      ‖err t‖ ≤ C_stirl * u ^ (1 - δ) * t ^ (-7 / 2 + 2 * δ : ℝ) := fun t ht ↦ by
    have ht1 : 1 ≤ t := hT_ge.trans ht.le
    have hg_split : g t = ((u ^ (1 - δ) : ℝ) : ℂ) *
        (Complex.Gamma ((δ : ℂ) - (t : ℂ) * Complex.I) /
          Complex.Gamma (((5 / 2 - δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp (Complex.I * ((t * Real.log u : ℝ) : ℂ)) * Complex.I) := by
      have h1 : 1 - (((1 - δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) = (δ : ℂ) - (t : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : (((1 - δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) + ((3 / 2 : ℝ) : ℂ) =
          ((5 / 2 - δ : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
      dsimp only [g]
      rw [besselMellinKernel_def, h1, h2, ofReal_cpow_add_mul_I hu_pos (1 - δ) t]; ring
    dsimp only [err]
    rw [hg_split, hmain_eq t ht1, ← mul_sub]
    rw [show Complex.Gamma ((δ : ℂ) - (t : ℂ) * Complex.I) /
            Complex.Gamma (((5 / 2 - δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            Complex.exp (Complex.I * ((t * Real.log u : ℝ) : ℂ)) * Complex.I -
          (Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
            (t : ℂ) ^ ((-5 / 2 + 2 * δ : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((-2 * t * Real.log t + 2 * t : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((t * Real.log u : ℝ) : ℂ)) * Complex.I) =
        (Complex.Gamma ((δ : ℂ) - (t : ℂ) * Complex.I) /
            Complex.Gamma (((5 / 2 - δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) -
          (t : ℂ) ^ ((δ - (5 / 2 - δ) : ℝ) : ℂ) *
            Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (Complex.I * ((-2 * t * Real.log t + 2 * t : ℝ) : ℂ))) *
          (Complex.exp (Complex.I * ((t * Real.log u : ℝ) : ℂ)) * Complex.I) by
        rw [show (-5 / 2 + 2 * δ : ℝ) = δ - (5 / 2 - δ) by ring]; ring]
    rw [norm_mul, norm_mul, norm_mul,
      show Complex.I * ((t * Real.log u : ℝ) : ℂ) = ((t * Real.log u : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    have hst := hstirl (a := δ) (b := 5 / 2 - δ) (t := t) hδ (by linarith) (by linarith)
      (by linarith) (by ring) ht1
    refine (mul_le_mul_of_nonneg_left hst (Real.rpow_nonneg hu_pos.le _)).trans_eq ?_
    rw [show δ - (5 / 2 - δ) - 1 = -7 / 2 + 2 * δ by ring]; ring
  have hmain_cont : ContinuousOn main (Ioi T) :=
    ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.rpow continuousOn_id continuousOn_const
        fun t ht ↦ Or.inl (hT_pos.trans ht).ne'))).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn fun t ht ↦
          (hasDerivAt_besselPhase (hT_pos.trans ht)).continuousAt.continuousWithinAt)))).mul
      continuousOn_const
  have hmain_norm : ∀ t : ℝ, T < t → ‖main t‖ = u ^ (1 - δ) * t ^ (-5 / 2 + 2 * δ : ℝ) :=
    fun t ht ↦ by
      have ht0 : 0 < t := hT_pos.trans ht
      dsimp only [main]; rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _),
        Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _),
        show Complex.I * (besselPhase m Y t : ℂ) = (besselPhase m Y t : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
  have hmain_int : IntegrableOn main (Ioi T) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : (-5 / 2 + 2 * δ : ℝ) < -1)
      hT_pos).const_mul (u ^ (1 - δ))).mono' (hmain_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact (hmain_norm t ht).le
  have herr_int : IntegrableOn err (Ioi T) := hg_int.integrableOn.sub hmain_int
  have hg_split_int : ∫ t in Ioi T, g t = (∫ t in Ioi T, main t) + ∫ t in Ioi T, err t :=
    (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [err]; ring).trans
      (integral_add hmain_int herr_int)
  have hu_le_T : u ^ (1 - δ) ≤ T ^ (2 - 2 * δ) :=
    (Real.rpow_le_rpow hu_pos.le
      (show u ≤ T ^ 2 by rw [pi_sqrt_sq hM0.le hY0.le]; dsimp only [u]; gcongr)
      (by linarith)).trans_eq <| by
        rw [← Real.rpow_natCast T 2, ← Real.rpow_mul hT_pos.le]; congr 1; push_cast; ring
  have herr_int_bd : ‖∫ t in Ioi T, err t‖ ≤ (4 / 9) * C_stirl * T ^ (-(1 / 2 : ℝ)) := by
    have hbd := norm_integral_Ioi_le_of_rpow_bound hT_pos (by linarith : (-7 / 2 + 2 * δ : ℝ) < -1)
      herr_bd
    have hfrac : (5 / 2 - 2 * δ)⁻¹ ≤ 4 / 9 := by rw [← one_div, div_le_iff₀ (by linarith)]; linarith
    have hT_comb : u ^ (1 - δ) * T ^ (-5 / 2 + 2 * δ : ℝ) ≤ T ^ (-(1 / 2 : ℝ)) :=
      (mul_le_mul_of_nonneg_right hu_le_T (Real.rpow_nonneg hT_pos.le _)).trans_eq <| by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
    refine hbd.trans ?_
    calc C_stirl * u ^ (1 - δ) * T ^ (-7 / 2 + 2 * δ + 1 : ℝ) / (-(-7 / 2 + 2 * δ + 1))
        = C_stirl * (5 / 2 - 2 * δ)⁻¹ * (u ^ (1 - δ) * T ^ (-5 / 2 + 2 * δ : ℝ)) := by
          rw [show (-7 / 2 + 2 * δ + 1 : ℝ) = -5 / 2 + 2 * δ by ring,
            show -(-5 / 2 + 2 * δ) = 5 / 2 - 2 * δ by ring]; ring
      _ ≤ C_stirl * (4 / 9) * T ^ (-(1 / 2 : ℝ)) := by gcongr
      _ = (4 / 9) * C_stirl * T ^ (-(1 / 2 : ℝ)) := by ring
  have hmain_triv : ‖∫ t in Ioi T, main t‖ ≤ 4 * T ^ (-(1 / 2 : ℝ)) * T := by
    have hbd := norm_integral_Ioi_le_of_rpow_bound hT_pos (by linarith : (-5 / 2 + 2 * δ : ℝ) < -1)
      (fun t ht ↦ (hmain_norm t ht).le)
    have hfrac : (3 / 2 - 2 * δ)⁻¹ ≤ 4 := by rw [← one_div, div_le_iff₀ (by linarith)]; linarith
    have hT_comb : u ^ (1 - δ) * T ^ (-3 / 2 + 2 * δ : ℝ) ≤ T ^ (-(1 / 2 : ℝ)) * T :=
      (mul_le_mul_of_nonneg_right hu_le_T (Real.rpow_nonneg hT_pos.le _)).trans_eq <| by
        rw [← Real.rpow_add hT_pos, show T ^ (-(1 / 2 : ℝ)) * T =
            T ^ (-(1 / 2 : ℝ)) * T ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hT_pos]; congr 1; ring
    refine hbd.trans ?_
    calc u ^ (1 - δ) * T ^ (-5 / 2 + 2 * δ + 1 : ℝ) / (-(-5 / 2 + 2 * δ + 1))
        = (3 / 2 - 2 * δ)⁻¹ * (u ^ (1 - δ) * T ^ (-3 / 2 + 2 * δ : ℝ)) := by
          rw [show (-5 / 2 + 2 * δ + 1 : ℝ) = -3 / 2 + 2 * δ by ring,
            show -(-3 / 2 + 2 * δ) = 3 / 2 - 2 * δ by ring]; ring
      _ ≤ 4 * (T ^ (-(1 / 2 : ℝ)) * T) := by gcongr
      _ = 4 * T ^ (-(1 / 2 : ℝ)) * T := by ring
  have hmain_vdc : m < M →
      ‖∫ t in Ioi T, main t‖ ≤ 4 * T ^ (-(1 / 2 : ℝ)) * (Real.log (M / m))⁻¹ := fun hmM' ↦ by
    have hlog_pos : 0 < Real.log (M / m) := Real.log_pos ((one_lt_div hm0).mpr hmM')
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi T hmain_int tendsto_id).norm ?_
    filter_upwards [eventually_ge_atTop T] with R (hTR : T ≤ R); dsimp only [id_eq]
    have hfac : ∫ t in T..R, main t =
        (((u ^ (1 - δ) : ℝ) : ℂ) *
          Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) * Complex.I) *
          ∫ t in T..R, ((t ^ (-5 / 2 + 2 * δ : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (besselPhase m Y t : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [main]; ring
    rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _),
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_I, mul_one]
    have hvdc := MeasureTheory.norm_integral_mul_exp_I_le_of_bound_monotoneOn
      (F := besselPhase m Y) (G := fun t : ℝ ↦ t ^ (-5 / 2 + 2 * δ : ℝ))
      (B := 4 * (Real.log (M / m))⁻¹) (M := T ^ (-5 / 2 + 2 * δ : ℝ)) hTR
      (by positivity) (Real.rpow_nonneg hT_pos.le _)
      (fun t ht ↦ (hasDerivAt_besselPhase (hT_pos.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ norm_integral_exp_besselPhase_tail_le hM0 hY0 hm0 hmM' le_rfl hx.1)
      (fun x hx ↦ norm_integral_exp_besselPhase_tail_le hM0 hY0 hm0 hmM' hx.1 hx.2)
      (fun x hx ↦ Real.rpow_nonneg (hT_pos.trans_le hx.1).le _)
      (fun x hx ↦ Real.rpow_le_rpow_of_nonpos hT_pos hx.1 (by linarith))
      (Or.inr fun x hx _ _ hxy ↦
        Real.rpow_le_rpow_of_nonpos (hT_pos.trans_le hx.1) hxy (by linarith))
    calc u ^ (1 - δ) * ‖∫ t in T..R, _‖
        ≤ u ^ (1 - δ) * (4 * (Real.log (M / m))⁻¹ * T ^ (-5 / 2 + 2 * δ : ℝ)) :=
          mul_le_mul_of_nonneg_left hvdc (Real.rpow_nonneg hu_pos.le _)
      _ = 4 * (Real.log (M / m))⁻¹ * (u ^ (1 - δ) * T ^ (-5 / 2 + 2 * δ : ℝ)) := by ring
      _ ≤ 4 * (Real.log (M / m))⁻¹ * (T ^ (2 - 2 * δ) * T ^ (-5 / 2 + 2 * δ : ℝ)) := by gcongr
      _ = 4 * T ^ (-(1 / 2 : ℝ)) * (Real.log (M / m))⁻¹ := by
          rw [← Real.rpow_add hT_pos, show 2 - 2 * δ + (-5 / 2 + 2 * δ) = -(1 / 2 : ℝ) by ring]
          ring
  set W : ℝ := if m = M then T else min T (Real.log (M / m))⁻¹
  have hmain_bd : ‖∫ t in Ioi T, main t‖ ≤ 4 * T ^ (-(1 / 2 : ℝ)) * W := by
    dsimp only [W]; by_cases hm_eq : m = M
    · simp only [hm_eq, ↓reduceIte]; exact hmain_triv
    · simp only [hm_eq, ↓reduceIte]; rw [mul_min_of_nonneg _ _ (by positivity)]
      exact le_min hmain_triv (hmain_vdc (lt_of_le_of_ne hmM hm_eq))
  have hW_nn : 0 ≤ W := bessel_tail_weight_nonneg hT_pos.le hm0 hmM
  change ‖∫ t in Ioi T, g t‖ ≤ _; rw [hg_split_int]
  have h1 := mul_le_mul_of_nonneg_left (by linarith : W ≤ 1 + W)
    (by positivity : 0 ≤ 4 * T ^ (-(1 / 2 : ℝ)))
  have h2 := le_mul_of_one_le_right
    (by positivity : 0 ≤ (4 / 9) * C_stirl * T ^ (-(1 / 2 : ℝ))) (by linarith : 1 ≤ 1 + W)
  exact ((norm_add_le _ _).trans (add_le_add hmain_bd herr_int_bd)).trans
    ((add_le_add h1 h2).trans_eq (by ring))

/-- General cosine asymptotic estimate for `1 ≤ m ≤ M`, `Y ≥ 4`, `M ≥ 1`, `δ ∈ (0, 1 / 8]`,
`T = π * √(M * Y)` (``–``). -/
theorem norm_besselContourIntegral_sub_cos_le_uncond :
    ∃ C > 0, ∀ {Y M δ m : ℝ}, 4 ≤ Y → 1 ≤ M → 0 < δ → δ ≤ 1 / 8 → 1 ≤ m → m ≤ M →
      let T := Real.pi * Real.sqrt (M * Y)
      ‖besselContourIntegral (3 / 2) (Real.pi ^ 2 * m * Y) (-δ) T -
          (-(Real.pi : ℂ) ^ (-(1 / 2 : ℝ) : ℂ) *
            Complex.cos (2 * Real.pi * Real.sqrt (m * Y)))‖ ≤
        C * (T ^ (-(1 / 2 : ℝ)) *
            ((M / m) ^ δ + (if m = M then T else min T (Real.log (M / m))⁻¹)) +
          (m * Y) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C_horiz, hC_horiz, hhoriz⟩ := norm_horiz_besselMellinKernel_le (-1 / 8) 1 (by norm_num)
  obtain ⟨C_stirl, hC_stirl, hstirl⟩ := exists_stirling_gamma_ratio_bound
  set C_tail : ℝ := (2 * Real.pi)⁻¹ * 2 * (4 + (4 / 9) * C_stirl)
  set C_bes : ℝ := (2 * Real.pi ^ (3 / 2 : ℝ))⁻¹
  refine ⟨max (C_horiz + C_tail) C_bes, lt_max_of_lt_left (add_pos hC_horiz (by positivity)), ?_⟩
  intro Y M δ m hY hM hδ hδ8 hm1 hmM T
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := by linarith
  have hu_pos : 0 < Real.pi ^ 2 * m * Y := by positivity
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hshift := besselContourIntegral_sub_eq (w := 3 / 2) (u := Real.pi ^ 2 * m * Y)
    (σ₁ := -δ) (σ₂ := 1 - δ) (T := T) hu_pos (by linarith) (by linarith) (by linarith) hT_pos.le
  have hhoriz_bd : ‖besselContourIntegral (3 / 2) (Real.pi ^ 2 * m * Y) (-δ) T -
      besselContourIntegral (3 / 2) (Real.pi ^ 2 * m * Y) (1 - δ) T‖ ≤
      C_horiz * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ := by
    rw [hshift]; exact (hhoriz (σ₁ := -δ) (σ₂ := 1 - δ) hY hM hm0 hδ (by linarith) (by linarith)
      (by linarith) fun x hx ↦ by
        rw [div_rpow_eq_inv_rpow_neg hM0 hm0]
        exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hM0).mpr hmM) hx.1
      ).trans_eq (by rw [show (1 - δ) - (-δ) = 1 by ring]; ring)
  set u : ℝ := Real.pi ^ 2 * m * Y
  let g : ℝ → ℂ := fun t ↦
    besselMellinKernel (3 / 2) u ((1 - δ : ℝ) + (t : ℂ) * Complex.I) * Complex.I
  have hg_int : Integrable g :=
    besselMellinKernel_verticalIntegrable_of_lt_one (by norm_num) hu_pos (by linarith) (by linarith)
  have hres := besselMellin_residue_shift (w := 3 / 2) (u := u) (σ := 1 - δ)
    (by norm_num) hu_pos (by linarith) (by linarith)
  have htail_split : besselContourIntegral (3 / 2) u (1 - δ) T -
      ((u ^ (1 - (3 / 2 : ℝ) / 2) * Real.besselJ (3 / 2) (2 * Real.sqrt u) : ℝ) : ℂ) =
      -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((∫ t in Ioi T, g t) + ∫ t in Iic (-T), g t)) := by
    have h1 :=
      intervalIntegral.integral_Iic_add_Ioi (b := T) hg_int.integrableOn hg_int.integrableOn
    have h2 := intervalIntegral.integral_Iic_sub_Iic (a := -T) (b := T)
      hg_int.integrableOn hg_int.integrableOn
    rw [besselContourIntegral_def, ← hres, ← mul_sub,
      show (∫ t in (-T)..T, g t) - ∫ t : ℝ, g t = -((∫ t in Ioi T, g t) + ∫ t in Iic (-T), g t)
        by rw [← h1, ← h2]; ring, mul_neg]
  have hIic_norm : ‖∫ t in Iic (-T), g t‖ = ‖∫ t in Ioi T, g t‖ := by
    have heq : ∫ t in Iic (-T), g t = -conj (∫ t in Ioi T, g t) := by
      rw [← integral_comp_neg_Ioi, ← integral_conj, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hconj := besselMellinKernel_conj (3 / 2) hu_pos (((1 - δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)
      have hsc : conj (((1 - δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
          ((1 - δ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
      dsimp only [g]; rw [← hsc, hconj]; simp
    rw [heq, norm_neg, Complex.norm_conj]
  have htail_bd : ‖besselContourIntegral (3 / 2) u (1 - δ) T -
      ((u ^ (1 - (3 / 2 : ℝ) / 2) * Real.besselJ (3 / 2) (2 * Real.sqrt u) : ℝ) : ℂ)‖ ≤
      C_tail * T ^ (-(1 / 2 : ℝ)) *
        (1 + if m = M then T else min T (Real.log (M / m))⁻¹) := by
    rw [htail_split, norm_neg, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_two,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hsum : ‖(∫ t in Ioi T, g t) + ∫ t in Iic (-T), g t‖ ≤ 2 * ‖∫ t in Ioi T, g t‖ :=
      (norm_add_le _ _).trans_eq (by rw [hIic_norm]; ring)
    exact (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left
      (besselContourIntegral_one_sub_delta_tail_le C_stirl hC_stirl hstirl hY hM hδ hδ8 hm1 hmM)
      zero_le_two)) (by positivity)).trans_eq (by dsimp only [C_tail]; ring)
  set W : ℝ := if m = M then T else min T (Real.log (M / m))⁻¹
  have hW_nn := bessel_tail_weight_nonneg hT_pos.le hm0 hmM
  have hMm_ge : 1 ≤ (M / m) ^ δ := Real.one_le_rpow ((one_le_div hm0).mpr hmM) hδ.le
  set B : ℂ := ((u ^ (1 - (3 / 2 : ℝ) / 2) * Real.besselJ (3 / 2) (2 * Real.sqrt u) : ℝ) : ℂ)
  set Cval : ℂ := -(Real.pi : ℂ) ^ (-(1 / 2 : ℝ) : ℂ) *
    Complex.cos (2 * Real.pi * Real.sqrt (m * Y))
  calc ‖besselContourIntegral (3 / 2) u (-δ) T - Cval‖
      ≤ ‖besselContourIntegral (3 / 2) u (-δ) T - besselContourIntegral (3 / 2) u (1 - δ) T‖ +
          ‖besselContourIntegral (3 / 2) u (1 - δ) T - B‖ + ‖B - Cval‖ := by
        rw [show besselContourIntegral (3 / 2) u (-δ) T - Cval =
            (besselContourIntegral (3 / 2) u (-δ) T - besselContourIntegral (3 / 2) u (1 - δ) T) +
              (besselContourIntegral (3 / 2) u (1 - δ) T - B) + (B - Cval) by ring]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C_horiz * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ +
          C_tail * T ^ (-(1 / 2 : ℝ)) * (1 + W) + C_bes * (m * Y) ^ (-(1 / 2 : ℝ)) :=
        add_le_add (add_le_add hhoriz_bd htail_bd) (norm_bessel_three_halves_sub_cos_le hm0 hY0)
    _ ≤ (C_horiz + C_tail) * (T ^ (-(1 / 2 : ℝ)) * ((M / m) ^ δ + W)) +
          C_bes * (m * Y) ^ (-(1 / 2 : ℝ)) := by
        have h1 : C_horiz * T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ ≤
            C_horiz * (T ^ (-(1 / 2 : ℝ)) * ((M / m) ^ δ + W)) := by
          rw [mul_assoc C_horiz]; gcongr; linarith
        have h2 : C_tail * T ^ (-(1 / 2 : ℝ)) * (1 + W) ≤
            C_tail * (T ^ (-(1 / 2 : ℝ)) * ((M / m) ^ δ + W)) := by
          rw [mul_assoc C_tail]; gcongr
        linarith
    _ ≤ max (C_horiz + C_tail) C_bes *
          (T ^ (-(1 / 2 : ℝ)) * ((M / m) ^ δ + W) + (m * Y) ^ (-(1 / 2 : ℝ))) :=
        add_mul_le_max_mul_add (by positivity) (by positivity)

/-- Bound on $M^{1 / \log Y}$ when $M \le c_2 Y$ and $Y \ge 4$, $M \ge 1$. -/
theorem rpow_inv_log_le_of_le_mul {c₂ Y M : ℝ}
    (hc₂ : 0 < c₂) (hY : 4 ≤ Y) (hM : 1 ≤ M) (hMc : M ≤ c₂ * Y) :
    M ^ (1 / Real.log Y) ≤ Real.exp (1 + max 0 (Real.log c₂) / Real.log 4) := by
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogY : Real.log 4 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hlogY0 : 0 < Real.log Y := hlog4.trans_le hlogY
  rw [Real.rpow_def_of_pos hM0]; refine Real.exp_le_exp.mpr ?_
  have hlogM : Real.log M ≤ max 0 (Real.log c₂) + Real.log Y :=
    (Real.log_le_log hM0 hMc).trans
      ((Real.log_mul hc₂.ne' hY0.ne').trans_le (add_le_add (le_max_right _ _) le_rfl))
  have hdiv := div_le_div_of_nonneg_right hlogM hlogY0.le
  rw [add_div, div_self hlogY0.ne'] at hdiv
  have hratio := div_le_div_of_nonneg_left (le_max_left 0 (Real.log c₂)) hlog4 hlogY
  rw [← div_eq_mul_one_div]; exact hdiv.trans (by linarith)

/-- Paper-regime bound for `m > M` (``): when $c_1 Y \le M$ and $M^\delta \le K$,
$\|\text{\Large J}_m\| \ll_{c_1, K} (mY)^{-1/4}(1 + \min\{T, (\log(m/M))^{-1}\}) +
Y^{-1/2} m^{-\delta}$. -/
theorem norm_besselContourIntegral_gt {c₁ K : ℝ} (hc₁ : 0 < c₁) (hK : 0 < K) :
    ∃ C > 0, ∀ {Y M δ m : ℝ}, 4 ≤ Y → 1 ≤ M → c₁ * Y ≤ M → 0 < δ → δ ≤ 1 / 8 →
      M ^ δ ≤ K → M < m →
      let T := Real.pi * Real.sqrt (M * Y)
      ‖besselContourIntegral (3 / 2) (Real.pi ^ 2 * m * Y) (-δ) T‖ ≤
        C * ((m * Y) ^ (-(1 / 4 : ℝ)) * (1 + min T (Real.log (m / M))⁻¹) +
          Y ^ (-(1 / 2 : ℝ)) * m ^ (-δ)) := by
  obtain ⟨C₀, hC₀, hbase⟩ := norm_besselContourIntegral_gt_uncond
  set C₁ : ℝ := Real.pi ^ (-(1 / 2 : ℝ)) * c₁ ^ (-(1 / 4 : ℝ)) * K
  refine ⟨max C₀ (C₀ * C₁), lt_max_of_lt_right (by dsimp only [C₁]; positivity), ?_⟩
  intro Y M δ m hY hM hcM hδ hδ8 hMK hMm T
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := hM0.trans hMm
  have hT_bd := rpow_neg_half_pi_sqrt_le hc₁ hY0 hcM
  have hMm_bd : (M / m) ^ δ ≤ K * m ^ (-δ) := by
    rw [div_eq_mul_inv, Real.mul_rpow hM0.le (inv_nonneg.mpr hm0.le), Real.inv_rpow hm0.le,
      ← Real.rpow_neg hm0.le]; exact mul_le_mul_of_nonneg_right hMK (Real.rpow_nonneg hm0.le _)
  have hmin_nn : 0 ≤ min T (Real.log (m / M))⁻¹ :=
    le_min (show 0 ≤ T by dsimp only [T]; positivity)
      (inv_nonneg.mpr (Real.log_nonneg ((one_le_div hM0).mpr hMm.le)))
  calc ‖besselContourIntegral (3 / 2) (Real.pi ^ 2 * m * Y) (-δ) T‖
      ≤ C₀ * ((m * Y) ^ (-(1 / 4 : ℝ)) * (1 + min T (Real.log (m / M))⁻¹) +
          T ^ (-(1 / 2 : ℝ)) * (M / m) ^ δ) := hbase hY hM hδ hδ8 hMm
    _ ≤ C₀ * ((m * Y) ^ (-(1 / 4 : ℝ)) * (1 + min T (Real.log (m / M))⁻¹) +
          (Real.pi ^ (-(1 / 2 : ℝ)) * c₁ ^ (-(1 / 4 : ℝ)) * Y ^ (-(1 / 2 : ℝ))) *
            (K * m ^ (-δ))) := by gcongr
    _ = C₀ * ((m * Y) ^ (-(1 / 4 : ℝ)) * (1 + min T (Real.log (m / M))⁻¹)) +
          (C₀ * C₁) * (Y ^ (-(1 / 2 : ℝ)) * m ^ (-δ)) := by dsimp only [C₁]; ring
    _ ≤ max C₀ (C₀ * C₁) * ((m * Y) ^ (-(1 / 4 : ℝ)) * (1 + min T (Real.log (m / M))⁻¹) +
          Y ^ (-(1 / 2 : ℝ)) * m ^ (-δ)) := add_mul_le_max_mul_add (by positivity) (by positivity)

/-- Paper-regime cosine asymptotic estimate for `1 ≤ m ≤ M` (``): when
$c_1 Y \le M$ and $M^\delta \le K$,
$\|\text{\Large J}_m + \pi^{-1/2}\cos(2\pi\sqrt{mY})\| \ll_{c_1, K} Y^{-1/2}(1 + \dots)$. -/
theorem norm_besselContourIntegral_sub_cos_le {c₁ K : ℝ} (hc₁ : 0 < c₁) (hK : 0 < K) :
    ∃ C > 0, ∀ {Y M δ m : ℝ}, 4 ≤ Y → 1 ≤ M → c₁ * Y ≤ M → 0 < δ → δ ≤ 1 / 8 →
      M ^ δ ≤ K → 1 ≤ m → m ≤ M →
      let T := Real.pi * Real.sqrt (M * Y)
      ‖besselContourIntegral (3 / 2) (Real.pi ^ 2 * m * Y) (-δ) T -
          (-(Real.pi : ℂ) ^ (-(1 / 2 : ℝ) : ℂ) *
            Complex.cos (2 * Real.pi * Real.sqrt (m * Y)))‖ ≤
        C * Y ^ (-(1 / 2 : ℝ)) *
          (1 + if m = M then T else min T (Real.log (M / m))⁻¹) := by
  obtain ⟨C₀, hC₀, hbase⟩ := norm_besselContourIntegral_sub_cos_le_uncond
  set C₁ : ℝ := Real.pi ^ (-(1 / 2 : ℝ)) * c₁ ^ (-(1 / 4 : ℝ))
  refine ⟨C₀ * (C₁ * max K 1 + 1), by positivity, ?_⟩
  intro Y M δ m hY hM hcM hδ hδ8 hMK hm1 hmM T
  have hY0 : 0 < Y := by linarith
  have hM0 : 0 < M := by linarith
  have hm0 : 0 < m := by linarith
  set W : ℝ := if m = M then T else min T (Real.log (M / m))⁻¹
  have hW_nn := bessel_tail_weight_nonneg (show 0 ≤ T by dsimp only [T]; positivity) hm0 hmM
  have hT_bd := rpow_neg_half_pi_sqrt_le hc₁ hY0 hcM
  have hm_delta : m ^ (-δ) ≤ 1 :=
    (Real.rpow_neg hm0.le δ).trans_le (inv_le_one_of_one_le₀ (Real.one_le_rpow hm1 hδ.le))
  have hMm_bd : (M / m) ^ δ ≤ K := by
    rw [div_eq_mul_inv, Real.mul_rpow hM0.le (inv_nonneg.mpr hm0.le), Real.inv_rpow hm0.le,
      ← Real.rpow_neg hm0.le]
    exact (mul_le_mul hMK hm_delta (by positivity) hK.le).trans_eq (mul_one K)
  have hmY_bd : (m * Y) ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow hm0.le hY0.le]; exact mul_le_of_le_one_left (Real.rpow_nonneg hY0.le _)
      ((Real.rpow_neg hm0.le (1 / 2)).trans_le
        (inv_le_one_of_one_le₀ (Real.one_le_rpow hm1 (by norm_num))))
  refine (hbase hY hM hδ hδ8 hm1 hmM).trans ?_
  calc C₀ * (T ^ (-(1 / 2 : ℝ)) * ((M / m) ^ δ + W) + (m * Y) ^ (-(1 / 2 : ℝ)))
      ≤ C₀ * ((C₁ * Y ^ (-(1 / 2 : ℝ))) * (K + W) + Y ^ (-(1 / 2 : ℝ))) := by gcongr
    _ ≤ C₀ * ((C₁ * Y ^ (-(1 / 2 : ℝ))) * (max K 1 * (1 + W)) +
          Y ^ (-(1 / 2 : ℝ)) * (1 + W)) := by
        have hKW : K + W ≤ max K 1 * (1 + W) := (add_le_add (le_max_left K 1)
          (le_mul_of_one_le_left hW_nn (le_max_right K 1))).trans_eq (by ring)
        have hY1 : Y ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-(1 / 2 : ℝ)) * (1 + W) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hY0.le _) (by linarith)
        gcongr
    _ = C₀ * (C₁ * max K 1 + 1) * Y ^ (-(1 / 2 : ℝ)) * (1 + W) := by ring

end Papers.arxiv_2110_10796
