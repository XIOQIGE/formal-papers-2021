module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song-Liang Qiu, Qi Bao, Xiao-Yan Ma,
   Hong-Biao Jiang, "On a Conjecture Concerning the Approximates of Complete Elliptic Integral
   of the First Kind by Inverse Hyperbolic Tangent", arXiv:2103.04072,
   https://arxiv.org/abs/2103.04072. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04072.Background
public import Papers.arxiv_2103_04072.Defs
public import Papers.arxiv_2103_04072.EllipticInequalitiesA
public import Papers.arxiv_2103_04072.EllipticInequalitiesB
public import Papers.arxiv_2103_04072.PreliminariesA
public import Papers.arxiv_2103_04072.PreliminariesA2
public import Papers.arxiv_2103_04072.PreliminariesB
public import Papers.arxiv_2103_04072.PreliminariesC

import PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Monotonicity

/-!
# Main Theorems 1.1 and 1.2: Monotonicity, Convexity, and Sharp Approximations

This module formalizes Theorems 1.1 and 1.2 (`\label{Th1}`, `\label{Th2}`, `\label{Ineq1}`,
`\label{Ineq2}`), Conjecture 1.4 (`\label{QConj}`), the monotonicity and range of $G$ in
Conjecture 1.2 (`\label{AQConj}`), and Question 1.3 (`\label{QJM}`, `\label{QJMIneq}`) of
Qiu, Bao, Ma, and Jiang (`arXiv:2103.04072`).

## Main declarations

* `funH1Aux`, `strictMonoOn_funH1Aux`, `image_funH1Aux_Ioo`, `hasDerivAt_funGParam`:
  auxiliary ratio $H_1$ and derivative identity `\eqref{1g'}`.
* `strictMonoOn_funGParam_iff`, `strictAntiOn_funGParam_iff`, `tendsto_funGParam_nhdsGT_zero`,
  `tendsto_funGParam_nhdsLT_one_eq`, `tendsto_funGParam_nhdsLT_one_gt`,
  `tendsto_funGParam_nhdsLT_one_lt`, `convexOn_funGParam`, `concaveOn_funGParam`: Theorem 1.1.
* `strictMonoOn_funG1Sec1`–`image_funG4Sec1_Ioo`, `strictMonoOn_funF`–`image_funF_Ioo`,
  `strictMonoOn_funG`, `image_funG_Ioo`, `legendreK_artanh_pow_bounds_iff`,
  `legendreK_artanh_pow_bounds_exp`: Theorem 1.2(1)–(3), Conjecture 1.4, and Question 1.3.

## Source correspondence

* `main.tex` (`arXiv:2103.04072`):
  - Theorem `\ref{Th1}` and Section 3.1 (`\label{1g'}`, `\label{H3'}`, `\label{H9'}`,
    `\label{-g'}`), lines 175–188 and 750–815.
  - Theorem `\ref{Th2}`, Conjecture `\ref{AQConj}`, Question `\ref{QJM}`, Conjecture `\ref{QConj}`,
    and Section 3.2 (`\label{Ineq1}`, `\label{Ineq2}`, `\label{H8}`, `\label{H3'/H9'}`,
    `\label{H10'H9'}`), lines 122–154, 190–214, and 818–865.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2103_04072

open Filter Set TauCeti.Real
open scoped Topology Nat

/-! ### Auxiliary Function $H_1$ and Derivative Formula `\eqref{1g'}` -/

/-- Auxiliary ratio $H_1(r) = f_{24}(r) / (2 f_8(r) + 1)$ in Section 3.1 of `arXiv:2103.04072`. -/
def funH1Aux (r : ℝ) : ℝ := funf24 r / (2 * funf8 r + 1)

lemma funH1Aux_def (r : ℝ) : funH1Aux r = funf24 r / (2 * funf8 r + 1) := rfl

private lemma funf24_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : funf24 r ∈ Ioo (1 / 40) 1 := by
  rw [← image_funf24_Ioo]; exact ⟨r, hr, rfl⟩

private lemma funf8_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : funf8 r ∈ Ioo 0 (1 / 2) := by
  rw [← image_funf8_Ioo]; exact ⟨r, hr, rfl⟩

private lemma funf2_gt_two_thirds {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 2 / 3 < funf2 r := by
  have hm : funf2 r ∈ funf2 '' Ioo 0 1 := ⟨r, hr, rfl⟩
  rw [image_funf2_Ioo] at hm
  exact hm

private lemma funf7_gt_one_third {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 1 / 3 < funf7 r := by
  have hm : funf7 r ∈ funf7 '' Ioo 0 1 := ⟨r, hr, rfl⟩
  rw [image_funf7_Ioo] at hm
  exact hm

private lemma funf2_add_two_mul_funf7_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < funf2 r + 2 * funf7 r := by
  linarith [funf2_gt_two_thirds hr, funf7_gt_one_third hr]

private lemma continuousAt_funf24_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt funf24 r := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hK_cont : ContinuousAt legendreK r :=
    (continuousOn_legendreK r hr2).continuousAt
      ((isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hr2)
  have hE_cont : ContinuousAt legendreEc r := continuous_legendreEc.continuousAt
  have hart_cont := (Real.hasDerivAt_artanh hr').continuousAt
  have hsub_ne : r - (1 - r ^ 2) * Real.artanh r ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)).ne'
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos hr2).ne'
  change ContinuousAt (fun t : ℝ ↦ funf24 t) r
  simp only [funf24_def]
  fun_prop (disch := first | exact pow_ne_zero 2 hr.1.ne' | exact mul_ne_zero hsub_ne hk_ne)

private lemma continuousAt_funf8_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt funf8 r := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hsub_ne : r - (1 - r ^ 2) * Real.artanh r ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)).ne'
  have hart_cont := (Real.hasDerivAt_artanh hr').continuousAt
  exact (((((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2)).mul hart_cont).div
    (continuousAt_id.sub (((continuousAt_const (y := (1 : ℝ))).sub (continuousAt_id.pow 2)).mul
      hart_cont)) hsub_ne).mul ((hart_cont.div continuousAt_id hr.1.ne').log
    (div_pos (Real.artanh_pos hr) hr.1).ne'))

/-- Section 3.1: $H_1(r) = f_{24}(r) / (2 f_8(r) + 1)$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funH1Aux : StrictMonoOn funH1Aux (Ioo 0 1) := by
  intro r hr s hs hrs
  have h24_s : 0 < funf24 s := lt_trans (by norm_num) (funf24_mem_Ioo hs).1
  have h8_s : 0 < 2 * funf8 s + 1 := by linarith [(funf8_mem_Ioo hs).1]
  rw [funH1Aux_def, funH1Aux_def]
  exact div_lt_div₀ (strictMonoOn_funf24 hr hs hrs)
    (by linarith [strictAntiOn_funf8 hr hs hrs]) h24_s.le h8_s

/-- Section 3.1: $H_1(0^+) = 1 / 80$. -/
theorem tendsto_funH1Aux_nhdsGT_zero : Tendsto funH1Aux (𝓝[>] 0) (𝓝 (1 / 80)) := by
  have hd := tendsto_funf24_nhdsGT_zero.div
    ((tendsto_funf8_nhdsGT_zero.const_mul 2).add tendsto_const_nhds)
    (by norm_num : (2 : ℝ) * (1 / 2) + 1 ≠ 0)
  norm_num at hd
  exact hd

/-- Section 3.1: $H_1(1^-) = 1$. -/
theorem tendsto_funH1Aux_nhdsLT_one : Tendsto funH1Aux (𝓝[<] 1) (𝓝 1) := by
  have hd := tendsto_funf24_nhdsLT_one.div
    ((tendsto_funf8_nhdsLT_one.const_mul 2).add tendsto_const_nhds)
    (by norm_num : (2 : ℝ) * 0 + 1 ≠ 0)
  norm_num at hd
  exact hd

/-- Section 3.1: $H_1$ maps $(0, 1)$ strictly increasingly onto $(1 / 80, 1)$. -/
theorem image_funH1Aux_Ioo : funH1Aux '' Ioo 0 1 = Set.Ioo (1 / 80) 1 := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funH1Aux ?_
    tendsto_funH1Aux_nhdsGT_zero tendsto_funH1Aux_nhdsLT_one
  intro r hr
  have hden : 2 * funf8 r + 1 ≠ 0 := by linarith [(funf8_mem_Ioo hr).1]
  exact ((continuousAt_funf24_Ioo hr).div
    ((continuousAt_const.mul (continuousAt_funf8_Ioo hr)).add continuousAt_const)
    hden).continuousWithinAt

private lemma hasDerivAt_log_artanh_div {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.artanh t / t))
      ((r - (1 - r ^ 2) * Real.artanh r) / (r * (1 - r ^ 2) * Real.artanh r)) r := by
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hd_art : HasDerivAt Real.artanh (1 / (1 - r ^ 2)) r := by
    simpa only [one_div] using Real.hasDerivAt_artanh hr'
  have hq : HasDerivAt (fun t : ℝ ↦ Real.artanh t / t)
      ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * (1 - r ^ 2))) r := by
    have hd := hd_art.div (hasDerivAt_id' r) hr.1.ne'
    refine hd.congr_deriv ?_
    field_simp [hr.1.ne', h1r]
  have hlog := hq.log (div_pos (Real.artanh_pos hr) hr.1).ne'
  refine hlog.congr_deriv ?_
  field_simp [hr.1.ne', h1r, (Real.artanh_pos hr).ne']

private lemma hasDerivAt_log_two_div_pi_mul_legendreK {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log (2 * legendreK t / Real.pi))
      ((legendreEc r - (1 - r ^ 2) * legendreK r) / (r * (1 - r ^ 2) * legendreK r)) r := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1r : 1 - r ^ 2 ≠ 0 := by linarith
  have hk_pos : 0 < legendreK r := legendreK_pos hr2
  have hk_der := ((hasDerivAt_legendreK hr2).const_mul (2 : ℝ)).div_const Real.pi
  have hlog := hk_der.log (div_pos (mul_pos two_pos hk_pos) Real.pi_pos).ne'
  refine hlog.congr_deriv ?_
  field_simp [hr.1.ne', h1r, hk_pos.ne', Real.pi_ne_zero]

private lemma funH1Aux_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funH1Aux r =
      (4 * (legendreEc r - (1 - r ^ 2) * legendreK r) * Real.artanh r -
        3 * (r - (1 - r ^ 2) * Real.artanh r) * legendreK r) /
        (r ^ 2 * legendreK r *
          (2 * (1 - r ^ 2) * Real.artanh r * Real.log (Real.artanh r / r) +
            (r - (1 - r ^ 2) * Real.artanh r))) := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos hr2).ne'
  have hsub_ne : r - (1 - r ^ 2) * Real.artanh r ≠ 0 :=
    (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)).ne'
  have hden8 : 2 * funf8 r + 1 ≠ 0 := by linarith [(funf8_mem_Ioo hr).1]
  rw [funH1Aux_def, funf24_def, funf8_def]
  field_simp [hr.1.ne', hk_ne, hsub_ne, hden8]

/-- Derivative identity `\eqref{1g'}` for $g(r)$ on $(0, 1)$:
$g'(r) = r^3 (f_2(r) + 2 f_7(r)) (c - \frac{1}{4} H_1(r))$. -/
theorem hasDerivAt_funGParam (c : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (funGParam c)
      (r ^ 3 * (funf2 r + 2 * funf7 r) * (c - 1 / 4 * funH1Aux r)) r := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1r : 0 < 1 - r ^ 2 := by linarith
  have hart_pos : 0 < Real.artanh r := Real.artanh_pos hr
  have hk_ne : legendreK r ≠ 0 := (legendreK_pos hr2).ne'
  have hsub_pos : 0 < r - (1 - r ^ 2) * Real.artanh r :=
    sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr)
  have hlog_pos : 0 < Real.log (Real.artanh r / r) := log_artanh_div_pos hr
  let D : ℝ := 2 * (1 - r ^ 2) * Real.artanh r * Real.log (Real.artanh r / r) +
    (r - (1 - r ^ 2) * Real.artanh r)
  have hden_pos : 0 < D := by dsimp only [D]; positivity
  have hd_poly : HasDerivAt (fun t : ℝ ↦ 3 / 4 + c * t ^ 2) (2 * c * r) r := by
    have h := (hasDerivAt_const r (3 / 4 : ℝ)).add (((hasDerivAt_id' r).pow 2).const_mul c)
    refine h.congr_deriv ?_; ring
  have hd_tot := (hd_poly.mul (hasDerivAt_log_artanh_div hr)).sub
    (hasDerivAt_log_two_div_pi_mul_legendreK hr)
  refine hd_tot.congr_deriv ?_
  rw [funH1Aux_eq hr, funf2_def, funf7_def]
  change 2 * c * r * Real.log (Real.artanh r / r) +
      (3 / 4 + c * r ^ 2) *
        ((r - (1 - r ^ 2) * Real.artanh r) / (r * (1 - r ^ 2) * Real.artanh r)) -
      (legendreEc r - (1 - r ^ 2) * legendreK r) / (r * (1 - r ^ 2) * legendreK r) =
    r ^ 3 * ((r - (1 - r ^ 2) * Real.artanh r) / (r ^ 2 * (1 - r ^ 2) * Real.artanh r) +
      2 * (Real.log (Real.artanh r / r) / r ^ 2)) *
      (c - 1 / 4 * ((4 * (legendreEc r - (1 - r ^ 2) * legendreK r) * Real.artanh r -
        3 * (r - (1 - r ^ 2) * Real.artanh r) * legendreK r) / (r ^ 2 * legendreK r * D)))
  field_simp [hr.1.ne', h1r.ne', hart_pos.ne', hk_ne, hden_pos.ne']
  dsimp only [D]; ring

/-! ### Theorem 1.1 (`\label{Th1}`): Monotonicity, Limits, and Convexity/Concavity of $g$ -/

private lemma continuousOn_funGParam (c : ℝ) : ContinuousOn (funGParam c) (Ioo 0 1) :=
  fun _ hr ↦ (hasDerivAt_funGParam c hr).continuousAt.continuousWithinAt

private lemma deriv_nonneg_of_strictMonoOn_Ioo {g : ℝ → ℝ} (hg : StrictMonoOn g (Ioo 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hd : DifferentiableAt ℝ g r) : 0 ≤ deriv g r := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hnonneg : ∀ᶠ t in 𝓝[≠] r, 0 ≤ slope g r t := by
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[≠] r := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hr)
    filter_upwards [hmem] with t ht
    rw [slope_def_field]
    rcases lt_trichotomy t r with hlt | rfl | hgt
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hg ht hr hlt).le) (sub_nonpos.mpr hlt.le)
    · simp
    · exact div_nonneg (sub_nonneg.mpr (hg hr ht hgt).le) (sub_nonneg.mpr hgt.le)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hslope hnonneg

private lemma deriv_nonpos_of_strictAntiOn_Ioo {g : ℝ → ℝ} (hg : StrictAntiOn g (Ioo 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hd : DifferentiableAt ℝ g r) : deriv g r ≤ 0 := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
  have hnonpos : ∀ᶠ t in 𝓝[≠] r, slope g r t ≤ 0 := by
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[≠] r := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hr)
    filter_upwards [hmem] with t ht
    rw [slope_def_field]
    rcases lt_trichotomy t r with hlt | rfl | hgt
    · exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hg ht hr hlt).le)
        (sub_nonpos.mpr hlt.le)
    · simp
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hg hr ht hgt).le)
        (sub_nonneg.mpr hgt.le)
  exact le_of_tendsto_of_tendsto hslope tendsto_const_nhds hnonpos

/-- Theorem 1.1 (`\label{Th1}`): $g$ is strictly increasing on $(0, 1)$ if and only if
$c \geq 1 / 4$. -/
theorem strictMonoOn_funGParam_iff {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (funGParam c) (Ioo 0 1) ↔ 1 / 4 ≤ c := by
  constructor
  · intro hmono
    have hle : ∀ r ∈ Ioo (0 : ℝ) 1, 1 / 4 * funH1Aux r ≤ c := by
      intro r hr
      have hd := hasDerivAt_funGParam c hr
      have hdn := deriv_nonneg_of_strictMonoOn_Ioo hmono hr hd.differentiableAt
      rw [hd.deriv] at hdn
      have hpref : 0 < r ^ 3 * (funf2 r + 2 * funf7 r) :=
        mul_pos (pow_pos hr.1 3) (funf2_add_two_mul_funf7_pos hr)
      have hfac := nonneg_of_mul_nonneg_right hdn hpref
      linarith
    have hlim : Tendsto (fun r : ℝ ↦ 1 / 4 * funH1Aux r) (𝓝[<] 1) (𝓝 (1 / 4)) := by
      have ht := tendsto_funH1Aux_nhdsLT_one.const_mul (1 / 4 : ℝ)
      norm_num at ht
      exact ht
    have hmem : c ∈ Set.Ioi (0 : ℝ) ∩ Set.Ici (1 / 4) := ⟨hc, le_of_tendsto hlim <| by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact hle r hr⟩
    exact hmem.2
  · intro hc4
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (continuousOn_funGParam c) fun r hr0 ↦ ?_
    rw [interior_Ioo] at hr0
    rw [(hasDerivAt_funGParam c hr0).deriv]
    have hH1 : funH1Aux r ∈ Set.Ioo (1 / 80) 1 := by
      rw [← image_funH1Aux_Ioo]; exact ⟨r, hr0, rfl⟩
    have hpref : 0 < r ^ 3 * (funf2 r + 2 * funf7 r) :=
      mul_pos (pow_pos hr0.1 3) (funf2_add_two_mul_funf7_pos hr0)
    exact mul_pos hpref (by linarith [hH1.2, hc4])

/-- Theorem 1.1 (`\label{Th1}`): $g$ is strictly decreasing on $(0, 1)$ if and only if
$c \leq 1 / 320$. -/
theorem strictAntiOn_funGParam_iff {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (funGParam c) (Ioo 0 1) ↔ c ≤ 1 / 320 := by
  constructor
  · intro hanti
    have hle : ∀ r ∈ Ioo (0 : ℝ) 1, c ≤ 1 / 4 * funH1Aux r := by
      intro r hr
      have hd := hasDerivAt_funGParam c hr
      have hdn := deriv_nonpos_of_strictAntiOn_Ioo hanti hr hd.differentiableAt
      rw [hd.deriv] at hdn
      have hpref : 0 < r ^ 3 * (funf2 r + 2 * funf7 r) :=
        mul_pos (pow_pos hr.1 3) (funf2_add_two_mul_funf7_pos hr)
      have hfac := nonpos_of_mul_nonpos_right hdn hpref
      linarith
    have hlim : Tendsto (fun r : ℝ ↦ 1 / 4 * funH1Aux r) (𝓝[>] 0) (𝓝 (1 / 320)) := by
      have ht := tendsto_funH1Aux_nhdsGT_zero.const_mul (1 / 4 : ℝ)
      norm_num at ht
      exact ht
    have hmem : c ∈ Set.Ioc (0 : ℝ) (1 / 320) := ⟨hc, ge_of_tendsto hlim <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      exact hle r hr⟩
    exact hmem.2
  · intro hc320
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) (continuousOn_funGParam c) fun r hr0 ↦ ?_
    rw [interior_Ioo] at hr0
    rw [(hasDerivAt_funGParam c hr0).deriv]
    have hH1 : funH1Aux r ∈ Set.Ioo (1 / 80) 1 := by
      rw [← image_funH1Aux_Ioo]; exact ⟨r, hr0, rfl⟩
    have hpref : 0 < r ^ 3 * (funf2 r + 2 * funf7 r) :=
      mul_pos (pow_pos hr0.1 3) (funf2_add_two_mul_funf7_pos hr0)
    exact mul_neg_of_pos_of_neg hpref (by linarith [hH1.1, hc320])

/-- Theorem 1.1 (`\label{Th1}`): $g(0^+) = 0$. -/
theorem tendsto_funGParam_nhdsGT_zero (c : ℝ) : Tendsto (funGParam c) (𝓝[>] 0) (𝓝 0) := by
  have hpoly : Tendsto (fun r : ℝ ↦ 3 / 4 + c * r ^ 2) (𝓝[>] 0) (𝓝 (3 / 4)) := by
    have hc : Continuous (fun r : ℝ ↦ (3 : ℝ) / 4 + c * r ^ 2) := by fun_prop
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  have hart : Tendsto (fun r : ℝ ↦ Real.artanh r / r) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_artanh_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono 0 fun _ hu ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp hu).ne')
  have hlog1 : Tendsto (fun r : ℝ ↦ Real.log (Real.artanh r / r)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hart
  have hK0 : Tendsto legendreK (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    simpa [legendreK_zero] using
      hasDerivAt_legendreK_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hKrat : Tendsto (fun r : ℝ ↦ 2 * legendreK r / Real.pi) (𝓝[>] 0) (𝓝 1) := by
    have ht := (hK0.const_mul (2 : ℝ)).div_const Real.pi
    have hval : 2 * (Real.pi / 2) / Real.pi = 1 := by field_simp [Real.pi_ne_zero]
    rwa [hval] at ht
  have hlog2 : Tendsto (fun r : ℝ ↦ Real.log (2 * legendreK r / Real.pi)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hKrat
  have htot := (hpoly.mul hlog1).sub hlog2
  norm_num at htot
  refine htot.congr' ?_
  filter_upwards with r
  rw [funGParam_def]

private lemma funGParam_eq_sub_log_funH1 (c : ℝ) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funGParam c r = Real.log (Real.pi / 2) - Real.log (funH1 r) +
      (c * r ^ 2 - 1 / 4) * Real.log (Real.artanh r / r) := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hk_pos : 0 < legendreK r := legendreK_pos hr2
  have hart_pos : 0 < Real.artanh r := Real.artanh_pos hr
  have hlogK : Real.log (2 * legendreK r / Real.pi) =
      Real.log (legendreK r) - Real.log (Real.pi / 2) := by
    have heq : 2 * legendreK r / Real.pi = legendreK r / (Real.pi / 2) := by
      field_simp [Real.pi_ne_zero]
    rw [heq, Real.log_div hk_pos.ne' Real.pi_div_two_pos.ne']
  have hlogH1 : Real.log (funH1 r) =
      Real.log (legendreK r) - Real.log (Real.artanh r / r) := by
    have heq : funH1 r = legendreK r / (Real.artanh r / r) := by
      rw [funH1_def]; field_simp [hr.1.ne', hart_pos.ne']
    rw [heq, Real.log_div hk_pos.ne' (div_pos hart_pos hr.1).ne']
  rw [funGParam_def, hlogK, hlogH1]
  ring

private lemma tendsto_log_artanh_div_nhdsLT_one :
    Tendsto (fun r : ℝ ↦ Real.log (Real.artanh r / r)) (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hart : Tendsto Real.artanh (𝓝[<] 1) atTop := by
    have hcont1 : Continuous (fun r : ℝ ↦ 1 + r) := by fun_prop
    have hcont2 : Continuous (fun r : ℝ ↦ 1 - r) := by fun_prop
    have hnum : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
      simpa [one_add_one_eq_two] using (hcont1.tendsto 1).mono_left nhdsWithin_le_nhds
    have hden_lim : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using (hcont2.tendsto 1).mono_left nhdsWithin_le_nhds,
          Filter.eventually_of_mem hmem fun r hr ↦ Set.mem_Ioi.mpr (by linarith [hr.2])⟩
    have hden : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden_lim
    have hinf : Tendsto (fun r : ℝ ↦ (1 + r) / (1 - r)) (𝓝[<] 1) atTop := by
      simpa only [div_eq_mul_inv] using hnum.pos_mul_atTop zero_lt_two hden
    refine ((Real.tendsto_log_atTop.comp hinf).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
    filter_upwards [hmem] with r hr
    exact (Real.artanh_eq_half_log ⟨by linarith [hr.1], by linarith [hr.2]⟩).symm
  have hinv : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[<] 1) (𝓝 1) := by
    have ht : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝 1) (𝓝 ((1 : ℝ)⁻¹)) :=
      tendsto_id.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hquot : Tendsto (fun r : ℝ ↦ Real.artanh r / r) (𝓝[<] 1) atTop := by
    simpa only [div_eq_mul_inv, mul_comm] using hinv.pos_mul_atTop zero_lt_one hart
  exact Real.tendsto_log_atTop.comp hquot

/-- Theorem 1.1 (`\label{Th1}`): $g(1^-) = \log(\pi / 2)$ when $c = 1 / 4$. -/
theorem tendsto_funGParam_nhdsLT_one_eq :
    Tendsto (funGParam (1 / 4)) (𝓝[<] 1) (𝓝 (Real.log (Real.pi / 2))) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hlogH1 : Tendsto (fun r : ℝ ↦ Real.log (funH1 r)) (𝓝[<] 1) (𝓝 0) := by
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_funH1_nhdsLT_one
  have hrem : Tendsto (fun r : ℝ ↦ (1 - r ^ 2) * Real.log (Real.artanh r / r)) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_sub_sq_mul_artanh_div_nhdsLT_one ?_ ?_
    · filter_upwards [hmem] with r hr
      exact mul_nonneg (by nlinarith [hr.1, hr.2]) (log_artanh_div_pos hr).le
    · filter_upwards [hmem] with r hr
      have hq : 0 < Real.artanh r / r := div_pos (Real.artanh_pos hr) hr.1
      have hlog_le : Real.log (Real.artanh r / r) ≤ Real.artanh r / r := by
        linarith [Real.log_le_sub_one_of_pos hq]
      calc
        (1 - r ^ 2) * Real.log (Real.artanh r / r)
          ≤ (1 - r ^ 2) * (Real.artanh r / r) :=
            mul_le_mul_of_nonneg_left hlog_le (by nlinarith [hr.1, hr.2])
        _ = (1 - r ^ 2) * Real.artanh r / r := by ring
  have htot := (tendsto_const_nhds (x := Real.log (Real.pi / 2)).sub hlogH1).sub
    (hrem.div_const 4)
  norm_num at htot
  refine htot.congr' ?_
  filter_upwards [hmem] with r hr
  rw [funGParam_eq_sub_log_funH1 (1 / 4) hr]
  ring

/-- Theorem 1.1 (`\label{Th1}`): $g(1^-) = \infty$ when $c > 1 / 4$. -/
theorem tendsto_funGParam_nhdsLT_one_gt {c : ℝ} (hc : 1 / 4 < c) :
    Tendsto (funGParam c) (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hlogH1 : Tendsto (fun r : ℝ ↦ Real.log (Real.pi / 2) - Real.log (funH1 r))
      (𝓝[<] 1) (𝓝 (Real.log (Real.pi / 2))) := by
    have h1 : Tendsto (fun r : ℝ ↦ Real.log (funH1 r)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_funH1_nhdsLT_one
    simpa using tendsto_const_nhds.sub h1
  have hcoeff : Tendsto (fun r : ℝ ↦ c * r ^ 2 - 1 / 4) (𝓝[<] 1) (𝓝 (c - 1 / 4)) := by
    have hc' : Continuous (fun r : ℝ ↦ c * r ^ 2 - 1 / 4) := by fun_prop
    convert hc'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; ring
  have hterm2 := hcoeff.pos_mul_atTop (sub_pos.mpr hc) tendsto_log_artanh_div_nhdsLT_one
  have htot := hlogH1.add_atTop hterm2
  refine htot.congr' ?_
  filter_upwards [hmem] with r hr
  exact (funGParam_eq_sub_log_funH1 c hr).symm

/-- Theorem 1.1 (`\label{Th1}`): $g(1^-) = -\infty$ when $c < 1 / 4$. -/
theorem tendsto_funGParam_nhdsLT_one_lt {c : ℝ} (hc : c < 1 / 4) :
    Tendsto (funGParam c) (𝓝[<] 1) atBot := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hlogH1 : Tendsto (fun r : ℝ ↦ Real.log (Real.pi / 2) - Real.log (funH1 r))
      (𝓝[<] 1) (𝓝 (Real.log (Real.pi / 2))) := by
    have h1 : Tendsto (fun r : ℝ ↦ Real.log (funH1 r)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_funH1_nhdsLT_one
    simpa using tendsto_const_nhds.sub h1
  have hcoeff : Tendsto (fun r : ℝ ↦ 1 / 4 - c * r ^ 2) (𝓝[<] 1) (𝓝 (1 / 4 - c)) := by
    have hc' : Continuous (fun r : ℝ ↦ 1 / 4 - c * r ^ 2) := by fun_prop
    convert hc'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; ring
  have hpos_top := hcoeff.pos_mul_atTop (sub_pos.mpr hc) tendsto_log_artanh_div_nhdsLT_one
  have hterm2 : Tendsto (fun r : ℝ ↦ (c * r ^ 2 - 1 / 4) * Real.log (Real.artanh r / r))
      (𝓝[<] 1) atBot := by
    refine Filter.tendsto_atBot.mpr fun b ↦ ?_
    filter_upwards [tendsto_atTop.mp hpos_top (-b)] with r hr
    nlinarith
  have htot := hlogH1.add_atBot hterm2
  refine htot.congr' ?_
  filter_upwards [hmem] with r hr
  exact (funGParam_eq_sub_log_funH1 c hr).symm

/-! ### Convexity and Concavity in Theorem 1.1 (`\label{H3'}`, `\label{H9'}`, `\label{-g'}`) -/

private def funH4Aux (x : ℝ) : ℝ := (3 + x) / 4 * Real.log (funF1 x) - Real.log (funF0 x)

private def funH5Aux (x : ℝ) : ℝ := (1 - x) ^ (1 / 4 : ℝ) * funF0 x

private def funH6Aux (x : ℝ) : ℝ := (1 - x) ^ (1 / 3 : ℝ) * funF1 x

private def funH7Aux (x : ℝ) : ℝ := (1 - x) * funF0 x

private def funH8Aux (x : ℝ) : ℝ :=
  Real.log (funF1 x) +
    funG1 x * (4 * funf17 x - funH7Aux x) /
      (3 * (1 - x) ^ (5 / 12 : ℝ) * funH5Aux x * funH6Aux x)

private lemma funF0_gt_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 1 < funF0 x := by
  have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hx.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
  have hpos : Real.pi / 2 < Real.pi / 2 * funF0 (√x ^ 2) := by
    rw [← legendreK_eq_pi_div_two_mul_funF0 (by nlinarith [hrx.1, hrx.2])]
    exact legendreK_gt_pi_div_two hrx
  have h1 : 1 < funF0 (√x ^ 2) := by nlinarith [Real.pi_pos]
  rwa [Real.sq_sqrt hx.1.le] at h1

private lemma funF1_gt_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 1 < funF1 x := by
  have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hx.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
  have h1 : 1 < funF1 (√x ^ 2) := by
    rw [funF1_sq_eq_artanh_div ⟨by linarith [hrx.1], hrx.2⟩ hrx.1.ne']
    exact artanh_div_gt_one hrx
  rwa [Real.sq_sqrt hx.1.le] at h1

private lemma funG1_pos_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < funG1 x := by
  have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hx.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
  have h1 : 0 < funG1 (√x ^ 2) := by
    rw [funG1_sq_eq hrx]
    exact mul_pos (by norm_num) (funf1_pos hrx)
  rwa [Real.sq_sqrt hx.1.le] at h1

private lemma strictMonoOn_funF1_Ioo : StrictMonoOn funF1 (Ioo 0 1) := by
  intro x hx y hy hxy
  have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hy1 : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  have hsx := hasSum_funF1 hx1
  have hsy := hasSum_funF1 hy1
  rw [← hsx.tsum_eq, ← hsy.tsum_eq]
  refine hsx.summable.tsum_lt_tsum (i := 1) ?_ ?_ hsy.summable
  · intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1.le hxy.le n) (by positivity)
  · norm_num; linarith

private lemma strictMonoOn_funG1_Ioo : StrictMonoOn funG1 (Ioo 0 1) := by
  intro x hx y hy hxy
  have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hy1 : |y| < 1 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
  have hsx := hasSum_funG1 hx1
  have hsy := hasSum_funG1 hy1
  rw [← hsx.tsum_eq, ← hsy.tsum_eq]
  refine hsx.summable.tsum_lt_tsum (i := 1) ?_ ?_ hsy.summable
  · intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy.le n) (by positivity)
  · norm_num; linarith

private lemma tendsto_funH7Aux_nhdsGT_zero : Tendsto funH7Aux (𝓝[>] 0) (𝓝 1) := by
  have hf0 : ContinuousAt funF0 0 :=
    (hasDerivAt_funF0 (by norm_num : |(0 : ℝ)| < 1)).continuousAt
  have hc : ContinuousAt funH7Aux 0 := (continuousAt_const.sub continuousAt_id).mul hf0
  have h0 : funH7Aux 0 = 1 := by simp [funH7Aux, funF0_def, ordinaryHypergeometric_zero]
  have ht := hc.tendsto
  rw [h0] at ht
  exact ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

private lemma funH7Aux_lt_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : funH7Aux x < 1 := by
  have hlt_half : funH7Aux x < funH7Aux (x / 2) :=
    strictAntiOn_funH7 ⟨half_pos hx.1, by linarith [hx.2]⟩ hx (half_lt_self hx.1)
  refine hlt_half.trans_le ?_
  refine ge_of_tendsto tendsto_funH7Aux_nhdsGT_zero ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hx.1)] with t ht
  exact (strictAntiOn_funH7 ⟨ht.1, ht.2.trans (by linarith [hx.2])⟩
    ⟨half_pos hx.1, by linarith [hx.2]⟩ ht.2).le

private lemma funH8Aux_pos_and_strictMonoOn :
    (∀ x ∈ Ioo (0 : ℝ) 1, 0 < funH8Aux x) ∧ StrictMonoOn funH8Aux (Ioo 0 1) := by
  have hnum_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < funG1 x * (4 * funf17 x - funH7Aux x) := by
    intro x hx
    have hf17 : funf17 x ∈ Set.Ioo (1 / 4) (Real.log 4 / Real.pi) := by
      rw [← image_funf17_Ioo]; exact ⟨x, hx, rfl⟩
    have hdiff : 0 < 4 * funf17 x - funH7Aux x := by linarith [hf17.1, funH7Aux_lt_one hx]
    exact mul_pos (funG1_pos_Ioo hx) hdiff
  have hden_pos : ∀ x ∈ Ioo (0 : ℝ) 1,
      0 < 3 * (1 - x) ^ (5 / 12 : ℝ) * funH5Aux x * funH6Aux x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have h5 : 0 < funH5Aux x :=
      mul_pos (Real.rpow_pos_of_pos h1x _) (lt_trans zero_lt_one (funF0_gt_one hx))
    have h6 : 0 < funH6Aux x :=
      mul_pos (Real.rpow_pos_of_pos h1x _) (lt_trans zero_lt_one (funF1_gt_one hx))
    exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos h1x _)) h5) h6
  have hnum_mono : StrictMonoOn (fun x : ℝ ↦ funG1 x * (4 * funf17 x - funH7Aux x)) (Ioo 0 1) := by
    intro x hx y hy hxy
    have hf17_x : funf17 x ∈ Set.Ioo (1 / 4) (Real.log 4 / Real.pi) := by
      rw [← image_funf17_Ioo]; exact ⟨x, hx, rfl⟩
    have hdiff_x : 0 < 4 * funf17 x - funH7Aux x := by linarith [hf17_x.1, funH7Aux_lt_one hx]
    have h7_lt : funH7Aux y < funH7Aux x := strictAntiOn_funH7 hx hy hxy
    have hdiff_lt : 4 * funf17 x - funH7Aux x < 4 * funf17 y - funH7Aux y := by
      linarith [strictMonoOn_funf17 hx hy hxy, h7_lt]
    exact mul_lt_mul'' (strictMonoOn_funG1_Ioo hx hy hxy) hdiff_lt
      (funG1_pos_Ioo hx).le hdiff_x.le
  have hden_anti : StrictAntiOn
      (fun x : ℝ ↦ 3 * (1 - x) ^ (5 / 12 : ℝ) * funH5Aux x * funH6Aux x) (Ioo 0 1) := by
    intro x hx y hy hxy
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have h1y : 0 < 1 - y := by linarith [hy.2]
    have hpow : (1 - y) ^ (5 / 12 : ℝ) < (1 - x) ^ (5 / 12 : ℝ) :=
      Real.rpow_lt_rpow h1y.le (by linarith) (by norm_num)
    have h5_y : 0 < funH5Aux y :=
      mul_pos (Real.rpow_pos_of_pos h1y _) (lt_trans zero_lt_one (funF0_gt_one hy))
    have h6_y : 0 < funH6Aux y :=
      mul_pos (Real.rpow_pos_of_pos h1y _) (lt_trans zero_lt_one (funF1_gt_one hy))
    have h12 : 3 * (1 - y) ^ (5 / 12 : ℝ) * funH5Aux y <
        3 * (1 - x) ^ (5 / 12 : ℝ) * funH5Aux x :=
      mul_lt_mul'' (mul_lt_mul_of_pos_left hpow (by norm_num))
        (strictAntiOn_funH5 hx hy hxy) (by positivity) h5_y.le
    exact mul_lt_mul'' h12 (strictAntiOn_funH6 hx hy hxy) (by positivity) h6_y.le
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [funH8Aux]
    exact add_pos (Real.log_pos (funF1_gt_one hx)) (div_pos (hnum_pos x hx) (hden_pos x hx))
  · rw [funH8Aux, funH8Aux]
    have hlog : Real.log (funF1 x) < Real.log (funF1 y) :=
      Real.log_lt_log (lt_trans zero_lt_one (funF1_gt_one hx)) (strictMonoOn_funF1_Ioo hx hy hxy)
    have hquot := div_lt_div₀ (hnum_mono hx hy hxy) (hden_anti hx hy hxy).le
      (hnum_pos y hy).le (hden_pos y hy)
    linarith

private lemma hasDerivAt_funH4Aux {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt funH4Aux ((1 / 4) * funH8Aux x) x := by
  have hx1 : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hf0_pos : 0 < funF0 x := lt_trans zero_lt_one (funF0_gt_one hx)
  have hf1_pos : 0 < funF1 x := lt_trans zero_lt_one (funF1_gt_one hx)
  have hg1_pos : 0 < funG1 x := funG1_pos_Ioo hx
  have hd_poly : HasDerivAt (fun t : ℝ ↦ (3 + t) / 4) (1 / 4) x := by
    have h := ((hasDerivAt_const x (3 : ℝ)).add (hasDerivAt_id' x)).div_const 4
    refine h.congr_deriv ?_; ring
  have hd_log1 : HasDerivAt (fun t : ℝ ↦ Real.log (funF1 t))
      (funG1 x / (3 * (1 - x)) / funF1 x) x :=
    (hasDerivAt_funF1 hx1).log hf1_pos.ne'
  have hd_log0 : HasDerivAt (fun t : ℝ ↦ Real.log (funF0 t))
      (funG0 x / (4 * (1 - x)) / funF0 x) x :=
    (hasDerivAt_funF0 hx1).log hf0_pos.ne'
  have hd := (hd_poly.mul hd_log1).sub hd_log0
  refine hd.congr_deriv ?_
  have hrpow : (1 - x) ^ (5 / 12 : ℝ) * (1 - x) ^ (1 / 4 : ℝ) * (1 - x) ^ (1 / 3 : ℝ) =
      1 - x := by
    rw [← Real.rpow_add h1x, ← Real.rpow_add h1x]
    norm_num
  have hden_eq : 3 * (1 - x) ^ (5 / 12 : ℝ) * funH5Aux x * funH6Aux x =
      3 * (1 - x) * funF0 x * funF1 x := by
    rw [funH5Aux, funH6Aux]
    calc
      3 * (1 - x) ^ (5 / 12 : ℝ) * ((1 - x) ^ (1 / 4 : ℝ) * funF0 x) *
          ((1 - x) ^ (1 / 3 : ℝ) * funF1 x)
        = 3 * ((1 - x) ^ (5 / 12 : ℝ) * (1 - x) ^ (1 / 4 : ℝ) * (1 - x) ^ (1 / 3 : ℝ)) *
            funF0 x * funF1 x := by ring
      _ = 3 * (1 - x) * funF0 x * funF1 x := by rw [hrpow]
  rw [funH8Aux, hden_eq, funH7Aux, funf17_def, deriv_funF0 hx1, deriv_funF1 hx1]
  field_simp [h1x.ne', hf0_pos.ne', hf1_pos.ne', hg1_pos.ne']; ring

private lemma hasDerivAt_funGParam_quarter {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (funGParam (1 / 4)) ((r / 2) * funH8Aux (r ^ 2)) r := by
  have hr2_mem : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
    convert (hasDerivAt_id' r).pow 2 using 1; ring
  have hcomp : HasDerivAt (fun t : ℝ ↦ funH4Aux (t ^ 2))
      ((1 / 4) * funH8Aux (r ^ 2) * (2 * r)) r :=
    HasDerivAt.comp (h := fun t : ℝ ↦ t ^ 2) (h₂ := funH4Aux) r
      (hasDerivAt_funH4Aux hr2_mem) hsq
  have heq : (fun t : ℝ ↦ funH4Aux (t ^ 2)) =ᶠ[𝓝 r] funGParam (1 / 4) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    rw [funH4Aux, funGParam_def, funF1_sq_eq_artanh_div ht' ht.1.ne',
      legendreK_eq_pi_div_two_mul_funF0 ht2]
    have hf0_eq : 2 * (Real.pi / 2 * funF0 (t ^ 2)) / Real.pi = funF0 (t ^ 2) := by
      field_simp [Real.pi_ne_zero]
    rw [hf0_eq]; ring
  refine (hcomp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  ring

/-- Theorem 1.1 (`\label{Th1}`, `\label{H3'}`): $g$ is convex on $(0, 1)$ when $c = 1 / 4$. -/
theorem convexOn_funGParam_quarter : ConvexOn ℝ (Ioo 0 1) (funGParam (1 / 4)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1) (continuousOn_funGParam (1 / 4)) ?_
    |>.convexOn
  rw [interior_Ioo]
  intro r hr s hs hrs
  rw [(hasDerivAt_funGParam_quarter hr).deriv, (hasDerivAt_funGParam_quarter hs).deriv]
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hs2 : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
  have hrs2 : r ^ 2 < s ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs)
  exact mul_lt_mul'' (by linarith) (funH8Aux_pos_and_strictMonoOn.2 hr2 hs2 hrs2)
    (by linarith [hr.1]) (funH8Aux_pos_and_strictMonoOn.1 _ hr2).le

private lemma hasDerivAt_funH9 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.log (Real.artanh t / t))
      (r ^ 3 * (funf2 r + 2 * funf7 r)) r := by
  have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
  have hart_ne : Real.artanh r ≠ 0 := (Real.artanh_pos hr).ne'
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
    convert (hasDerivAt_id' r).pow 2 using 1; ring
  have hd := hsq.mul (hasDerivAt_log_artanh_div hr)
  refine hd.congr_deriv ?_
  rw [funf2_def, funf7_def]
  field_simp [hr.1.ne', h1r, hart_ne]; ring

private lemma convexOn_funH9 :
    ConvexOn ℝ (Ioo 0 1) (fun r : ℝ ↦ r ^ 2 * Real.log (Real.artanh r / r)) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ 2 * Real.log (Real.artanh r / r)) (Ioo 0 1) :=
    fun _ hr ↦ (hasDerivAt_funH9 hr).continuousAt.continuousWithinAt
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1) hcont ?_ |>.convexOn
  rw [interior_Ioo]
  intro r hr s hs hrs
  rw [(hasDerivAt_funH9 hr).deriv, (hasDerivAt_funH9 hs).deriv]
  have hr3 : r ^ 3 < s ^ 3 := pow_lt_pow_left₀ hrs hr.1.le (by decide)
  have hsum_lt : funf2 r + 2 * funf7 r < funf2 s + 2 * funf7 s := by
    linarith [strictMonoOn_funf2 hr hs hrs, strictMonoOn_funf7 hr hs hrs]
  exact mul_lt_mul'' hr3 hsum_lt (pow_nonneg hr.1.le 3) (funf2_add_two_mul_funf7_pos hr).le

/-- Theorem 1.1 (`\label{Th1}`, `\label{H9'}`): $g$ is convex on $(0, 1)$ whenever
$c \geq 1 / 4$. -/
theorem convexOn_funGParam {c : ℝ} (hc : 1 / 4 ≤ c) : ConvexOn ℝ (Ioo 0 1) (funGParam c) := by
  have heq : funGParam c =
      fun r : ℝ ↦ funGParam (1 / 4) r + (c - 1 / 4) * (r ^ 2 * Real.log (Real.artanh r / r)) := by
    ext r; rw [funGParam_def, funGParam_def]; ring
  rw [heq]
  exact convexOn_funGParam_quarter.add (convexOn_funH9.smul (sub_nonneg.mpr hc))

/-- Theorem 1.1 (`\label{Th1}`, `\label{-g'}`): $g$ is concave on $(0, 1)$ whenever
$c \leq 1 / 320$. -/
theorem concaveOn_funGParam {c : ℝ} (hc : c ≤ 1 / 320) : ConcaveOn ℝ (Ioo 0 1) (funGParam c) := by
  have hanti : StrictAntiOn (deriv (funGParam c)) (interior (Ioo 0 1)) := by
    rw [interior_Ioo]
    intro r hr s hs hrs
    rw [(hasDerivAt_funGParam c hr).deriv, (hasDerivAt_funGParam c hs).deriv]
    have hH1_r : funH1Aux r ∈ Set.Ioo (1 / 80) 1 := by
      rw [← image_funH1Aux_Ioo]; exact ⟨r, hr, rfl⟩
    have hH1_s : funH1Aux s ∈ Set.Ioo (1 / 80) 1 := by
      rw [← image_funH1Aux_Ioo]; exact ⟨s, hs, rfl⟩
    have hpos_r : 0 < 1 / 4 * funH1Aux r - c := by linarith [hH1_r.1, hc]
    have hfac_lt : 1 / 4 * funH1Aux r - c < 1 / 4 * funH1Aux s - c := by
      linarith [strictMonoOn_funH1Aux hr hs hrs]
    have hr3 : r ^ 3 < s ^ 3 := pow_lt_pow_left₀ hrs hr.1.le (by decide)
    have hsum_lt : funf2 r + 2 * funf7 r < funf2 s + 2 * funf7 s := by
      linarith [strictMonoOn_funf2 hr hs hrs, strictMonoOn_funf7 hr hs hrs]
    have h12 : r ^ 3 * (funf2 r + 2 * funf7 r) < s ^ 3 * (funf2 s + 2 * funf7 s) :=
      mul_lt_mul'' hr3 hsum_lt (pow_nonneg hr.1.le 3) (funf2_add_two_mul_funf7_pos hr).le
    have hprod : s ^ 3 * (funf2 s + 2 * funf7 s) * (1 / 4 * funH1Aux r - c) <
        s ^ 3 * (funf2 s + 2 * funf7 s) * (1 / 4 * funH1Aux s - c) :=
      mul_lt_mul_of_pos_left hfac_lt (mul_pos (pow_pos hs.1 3) (funf2_add_two_mul_funf7_pos hs))
    have hprod2 : r ^ 3 * (funf2 r + 2 * funf7 r) * (1 / 4 * funH1Aux r - c) <
        s ^ 3 * (funf2 s + 2 * funf7 s) * (1 / 4 * funH1Aux r - c) :=
      mul_lt_mul_of_pos_right h12 hpos_r
    linarith
  exact (StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1)
    (continuousOn_funGParam c) hanti).concaveOn

/-! ### Theorem 1.2(1): Monotonicity and Ranges of $g_1$ and $g_2$ -/

private lemma funG1Sec1_eq_div (r : ℝ) : funG1Sec1 r = funGParam (1 / 4) r / r ^ 2 := by
  rw [funG1Sec1_def, funGParam_def]
  ring

private lemma continuousOn_funG1Sec1 : ContinuousOn funG1Sec1 (Ioo 0 1) := by
  intro r hr
  have hc : ContinuousAt (fun t : ℝ ↦ funGParam (1 / 4) t / t ^ 2) r :=
    (hasDerivAt_funGParam (1 / 4) hr).continuousAt.div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hr.1.ne')
  exact (hc.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun t _ ↦
    (funG1Sec1_eq_div t).symm)).continuousWithinAt

/-- Theorem 1.2(1) (`\label{Th2}`, `\label{H8}`): $g_1(r) = H_3(r) / r^2$ is strictly increasing on
$(0, 1)$. -/
theorem strictMonoOn_funG1Sec1 : StrictMonoOn funG1Sec1 (Ioo 0 1) := by
  have hd_sq : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := fun r _ ↦ by
    convert (hasDerivAt_id' r).pow 2 using 1; ring
  have hquot := strictMonoOn_div_of_tendsto_zero_left
    (f := funGParam (1 / 4)) (g := fun t : ℝ ↦ t ^ 2)
    (fun r hr ↦ (hasDerivAt_funGParam_quarter hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hd_sq r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by rw [(hd_sq r hr).deriv]; exact (mul_pos two_pos hr.1).ne')
    (tendsto_funGParam_nhdsGT_zero (1 / 4))
    (by
      have hc : Continuous (fun t : ℝ ↦ t ^ 2) := by fun_prop
      convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num)
    (fun r hr s hs hrs ↦ by
      dsimp only
      rw [(hasDerivAt_funGParam_quarter hr).deriv, (hd_sq r hr).deriv,
        (hasDerivAt_funGParam_quarter hs).deriv, (hd_sq s hs).deriv]
      have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
      have hs2 : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
      have hrs2 : r ^ 2 < s ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs)
      have heq_r : (r / 2 * funH8Aux (r ^ 2)) / (2 * r) = (1 / 4) * funH8Aux (r ^ 2) := by
        field_simp [hr.1.ne']; ring
      have heq_s : (s / 2 * funH8Aux (s ^ 2)) / (2 * s) = (1 / 4) * funH8Aux (s ^ 2) := by
        field_simp [hs.1.ne']; ring
      rw [heq_r, heq_s]
      exact mul_lt_mul_of_pos_left (funH8Aux_pos_and_strictMonoOn.2 hr2 hs2 hrs2) (by norm_num))
  refine hquot.congr fun r _ ↦ ?_
  exact (funG1Sec1_eq_div r).symm

private lemma tendsto_one_sub_rpow_mul_nhdsGT_zero {p : ℝ} {g : ℝ → ℝ}
    (hg : Tendsto g (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun x : ℝ ↦ (1 - x) ^ p * g x) (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ p) 0 :=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
  have ht := hc.tendsto
  norm_num at ht
  simpa using (ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul hg

private lemma tendsto_funH8Aux_nhdsGT_zero : Tendsto funH8Aux (𝓝[>] 0) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hf0_lim : Tendsto funF0 (𝓝[>] 0) (𝓝 1) := by
    have ht := (hasDerivAt_funF0 (by norm_num : |(0 : ℝ)| < 1)).continuousAt.tendsto
    rw [funF0_def, ordinaryHypergeometric_zero] at ht
    exact ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hf1_lim : Tendsto funF1 (𝓝[>] 0) (𝓝 1) := by
    have ht := (hasDerivAt_funF1 (by norm_num : |(0 : ℝ)| < 1)).continuousAt.tendsto
    rw [funF1_def, ordinaryHypergeometric_zero] at ht
    exact ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hlog1 : Tendsto (fun x : ℝ ↦ Real.log (funF1 x)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hf1_lim
  have hg1_lim : Tendsto funG1 (𝓝[>] 0) (𝓝 1) := by
    have hsqrt : Tendsto (fun x : ℝ ↦ √x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have ht : Tendsto (fun x : ℝ ↦ √x) (𝓝 0) (𝓝 √0) := Real.continuous_sqrt.continuousAt.tendsto
        rw [Real.sqrt_zero] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [hmem] with x hx
        exact Real.sqrt_pos.mpr hx.1
    have hcomp := (tendsto_funf1_nhdsGT_zero.const_mul (3 / 2 : ℝ)).comp hsqrt
    norm_num at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hmem] with x hx
    have hrx : √x ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.sqrt_pos.mpr hx.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2⟩
    calc
      ((fun r : ℝ ↦ 3 / 2 * funf1 r) ∘ fun t : ℝ ↦ √t) x
        = 3 / 2 * funf1 √x := rfl
      _ = funG1 (√x ^ 2) := (funG1_sq_eq hrx).symm
      _ = funG1 x := by rw [Real.sq_sqrt hx.1.le]
  have h5_lim : Tendsto funH5Aux (𝓝[>] 0) (𝓝 1) := tendsto_one_sub_rpow_mul_nhdsGT_zero hf0_lim
  have h6_lim : Tendsto funH6Aux (𝓝[>] 0) (𝓝 1) := tendsto_one_sub_rpow_mul_nhdsGT_zero hf1_lim
  have hpow_lim : Tendsto (fun x : ℝ ↦ 3 * (1 - x) ^ (5 / 12 : ℝ)) (𝓝[>] 0) (𝓝 3) := by
    simpa using (tendsto_one_sub_rpow_mul_nhdsGT_zero tendsto_const_nhds).const_mul (3 : ℝ)
  have hnum := hg1_lim.mul
    ((tendsto_funf17_nhdsGT_zero.const_mul (4 : ℝ)).sub tendsto_funH7Aux_nhdsGT_zero)
  have hden := (hpow_lim.mul h5_lim).mul h6_lim
  norm_num at hnum hden
  have htot := hlog1.add (hnum.div hden (by norm_num))
  norm_num at htot
  exact htot

private lemma continuousOn_zero_extend {f : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hf_cont : ContinuousOn f (Ioo 0 1)) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ContinuousOn (fun t : ℝ ↦ if t = 0 then 0 else f t) (Icc 0 r) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp only [ContinuousWithinAt, ↓reduceIte]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf0 ε hε
    refine ⟨δ, hδ, fun u hu hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simpa using hε
    · simpa [hu0.ne'] using hlim hu0 hdist
  · have ht1 : t ∈ Ioo 0 1 := ⟨ht0, ht.2.trans_lt hr.2⟩
    have hc : ContinuousAt (fun u : ℝ ↦ if u = 0 then 0 else f u) t :=
      (hf_cont.continuousAt (isOpen_Ioo.mem_nhds ht1)).congr
        (Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun u (hu : u ∈ Set.Ioi 0) ↦ by
          simp [hu.ne'])
    exact hc.continuousWithinAt

/-- Theorem 1.2(1) (`\label{Th2}`): $g_1(0^+) = 0$. -/
theorem tendsto_funG1Sec1_nhdsGT_zero : Tendsto funG1Sec1 (𝓝[>] 0) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun r : ℝ ↦ r ^ 2) := continuous_pow 2
      convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
    · filter_upwards [hmem] with r hr
      exact sq_pos_of_pos hr.1
  have hH8_lim : Tendsto (fun r : ℝ ↦ (1 / 4) * funH8Aux (r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_funH8Aux_nhdsGT_zero.comp hsq).const_mul (1 / 4 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH8_lim ?_ ?_
  · filter_upwards [hmem] with r hr
    have hgt : funGParam (1 / 4) (r / 2) < funGParam (1 / 4) r :=
      (strictMonoOn_funGParam_iff (by norm_num)).mpr le_rfl
        ⟨half_pos hr.1, by linarith [hr.2]⟩ hr (half_lt_self hr.1)
    have hge : 0 ≤ funGParam (1 / 4) r := by
      refine le_of_lt (lt_of_le_of_lt ?_ hgt)
      refine le_of_tendsto (tendsto_funGParam_nhdsGT_zero (1 / 4)) ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr.1)] with t ht
      exact ((strictMonoOn_funGParam_iff (by norm_num)).mpr le_rfl
        ⟨ht.1, ht.2.trans (by linarith [hr.2])⟩
        ⟨half_pos hr.1, by linarith [hr.2]⟩ ht.2).le
    rw [funG1Sec1_eq_div]
    exact div_nonneg hge (sq_nonneg r)
  · filter_upwards [hmem] with r hr
    let f₀ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else funGParam (1 / 4) t
    let g₀ : ℝ → ℝ := fun t ↦ t ^ 2
    have hsub : Ioo 0 r ⊆ Ioo 0 1 := fun t ht ↦ ⟨ht.1, ht.2.trans hr.2⟩
    have hfc : ContinuousOn f₀ (Icc 0 r) :=
      continuousOn_zero_extend hr (continuousOn_funGParam (1 / 4))
        (tendsto_funGParam_nhdsGT_zero (1 / 4))
    have hgc : ContinuousOn g₀ (Icc 0 r) := (continuous_pow 2).continuousOn
    obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f₀ _ hr.1 hfc
      (fun t ht ↦ (hasDerivAt_funGParam_quarter (hsub ht)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun u (hu : u ∈ Set.Ioi 0) ↦ by
          simp [f₀, hu.ne']))
      g₀ _ hgc
      (fun t _ ↦ by simpa [g₀, mul_one] using hasDerivAt_pow 2 t)
    have hξ1 : ξ ∈ Ioo 0 1 := hsub hξ
    have h0 : f₀ 0 = 0 ∧ g₀ 0 = 0 := ⟨by simp [f₀], by simp [g₀]⟩
    have hr' : f₀ r = funGParam (1 / 4) r ∧ g₀ r = r ^ 2 := ⟨by simp [f₀, hr.1.ne'], rfl⟩
    rw [hr'.1, hr'.2, h0.1, h0.2, sub_zero, sub_zero] at heq
    have hξ_ne : 2 * ξ ≠ 0 := (mul_pos two_pos hξ.1).ne'
    have hquot_eq : funG1Sec1 r = (1 / 4) * funH8Aux (ξ ^ 2) := by
      rw [funG1Sec1_eq_div, div_eq_iff (pow_ne_zero 2 hr.1.ne')]
      apply mul_left_cancel₀ hξ_ne
      linarith
    rw [hquot_eq]
    have hξ2 : ξ ^ 2 ∈ Ioo 0 1 := ⟨sq_pos_of_pos hξ1.1, by nlinarith [hξ1.1, hξ1.2]⟩
    have hr2 : r ^ 2 ∈ Ioo 0 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
    have hξr2 : ξ ^ 2 < r ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hξ.1, abs_of_pos hr.1]; exact hξ.2)
    exact mul_le_mul_of_nonneg_left (funH8Aux_pos_and_strictMonoOn.2 hξ2 hr2 hξr2).le
      (by norm_num)

/-- Theorem 1.2(1) (`\label{Th2}`): $g_1(1^-) = \log(\pi / 2)$. -/
theorem tendsto_funG1Sec1_nhdsLT_one :
    Tendsto funG1Sec1 (𝓝[<] 1) (𝓝 (Real.log (Real.pi / 2))) := by
  have hden : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝 1) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ 2) := continuous_pow 2
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  have hdiv := tendsto_funGParam_nhdsLT_one_eq.div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards with r
  exact (funG1Sec1_eq_div r).symm

/-- Theorem 1.2(1) (`\label{Th2}`): $g_1$ maps $(0, 1)$ strictly increasingly onto
$(0, \log(\pi / 2))$. -/
theorem image_funG1Sec1_Ioo : funG1Sec1 '' Ioo 0 1 = Set.Ioo 0 (Real.log (Real.pi / 2)) :=
  image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funG1Sec1 continuousOn_funG1Sec1
    tendsto_funG1Sec1_nhdsGT_zero tendsto_funG1Sec1_nhdsLT_one

/-! ### Theorem 1.2(1)–(2): Monotonicity and Ranges of $g_2, g_3, g_4$ -/

private lemma funG2Sec1_eq_div (r : ℝ) :
    funG2Sec1 r = funGParam (1 / 4) r / (r ^ 2 * Real.log (Real.artanh r / r)) := by
  rw [funG2Sec1_def, funG1Sec1_eq_div, div_div]

private lemma continuousOn_funG2Sec1 : ContinuousOn funG2Sec1 (Ioo 0 1) := by
  intro r hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hart_cont := (Real.hasDerivAt_artanh hr').continuousAt
  have hlog_ne : Real.log (Real.artanh r / r) ≠ 0 := (log_artanh_div_pos hr).ne'
  have hc : ContinuousAt (fun t : ℝ ↦ funG1Sec1 t / Real.log (Real.artanh t / t)) r :=
    (continuousOn_funG1Sec1.continuousAt (isOpen_Ioo.mem_nhds hr)).div
      ((hart_cont.div continuousAt_id hr.1.ne').log (div_pos (Real.artanh_pos hr) hr.1).ne')
      hlog_ne
  exact (hc.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun t _ ↦
    (funG2Sec1_def t).symm)).continuousWithinAt

private lemma tendsto_funH9_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦ r ^ 2 * Real.log (Real.artanh r / r)) (𝓝[>] 0) (𝓝 0) := by
  have hr2 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ r ^ 2) := continuous_pow 2
    convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2; norm_num
  have hart : Tendsto (fun r : ℝ ↦ Real.artanh r / r) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_artanh_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono 0 fun _ hu ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp hu).ne')
  have hlog : Tendsto (fun r : ℝ ↦ Real.log (Real.artanh r / r)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hart
  simpa using hr2.mul hlog

/-- Theorem 1.2(1) (`\label{Th2}`, `\label{H3'/H9'}`):
$g_2(r) = g_1(r) / \log(\mathrm{arth}\,r / r)$ is strictly decreasing on $(0, 1)$. -/
theorem strictAntiOn_funG2Sec1 : StrictAntiOn funG2Sec1 (Ioo 0 1) := by
  have hquot := strictAntiOn_div_of_tendsto_zero_left
    (f := funGParam (1 / 4)) (g := fun r : ℝ ↦ r ^ 2 * Real.log (Real.artanh r / r))
    (fun r hr ↦ (hasDerivAt_funGParam (1 / 4) hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hasDerivAt_funH9 hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [(hasDerivAt_funH9 hr).deriv]
      exact (mul_pos (pow_pos hr.1 3) (funf2_add_two_mul_funf7_pos hr)).ne')
    (tendsto_funGParam_nhdsGT_zero (1 / 4)) tendsto_funH9_nhdsGT_zero
    (fun r hr s hs hrs ↦ by
      dsimp only
      rw [(hasDerivAt_funGParam (1 / 4) hr).deriv, (hasDerivAt_funH9 hr).deriv,
        (hasDerivAt_funGParam (1 / 4) hs).deriv, (hasDerivAt_funH9 hs).deriv]
      have hpr : r ^ 3 * (funf2 r + 2 * funf7 r) ≠ 0 :=
        (mul_pos (pow_pos hr.1 3) (funf2_add_two_mul_funf7_pos hr)).ne'
      have hps : s ^ 3 * (funf2 s + 2 * funf7 s) ≠ 0 :=
        (mul_pos (pow_pos hs.1 3) (funf2_add_two_mul_funf7_pos hs)).ne'
      rw [mul_div_cancel_left₀ _ hpr, mul_div_cancel_left₀ _ hps]
      linarith [strictMonoOn_funH1Aux hr hs hrs])
  refine hquot.congr fun r _ ↦ ?_
  exact (funG2Sec1_eq_div r).symm

private lemma exists_funG2Sec1_eq_ratio {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ ξ ∈ Ioo (0 : ℝ) r, funG2Sec1 r = (1 - funH1Aux ξ) / 4 := by
  let f₀ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else funGParam (1 / 4) t
  let g₀ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else t ^ 2 * Real.log (Real.artanh t / t)
  have hsub : Ioo 0 r ⊆ Ioo 0 1 := fun t ht ↦ ⟨ht.1, ht.2.trans hr.2⟩
  have hfc : ContinuousOn f₀ (Icc 0 r) :=
    continuousOn_zero_extend hr (continuousOn_funGParam (1 / 4))
      (tendsto_funGParam_nhdsGT_zero (1 / 4))
  have hgc : ContinuousOn g₀ (Icc 0 r) :=
    continuousOn_zero_extend hr (fun _ ht ↦ (hasDerivAt_funH9 ht).continuousAt.continuousWithinAt)
      tendsto_funH9_nhdsGT_zero
  obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f₀ _ hr.1 hfc
    (fun t ht ↦ (hasDerivAt_funGParam (1 / 4) (hsub ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun u (hu : u ∈ Set.Ioi 0) ↦ by
        simp [f₀, hu.ne']))
    g₀ _ hgc
    (fun t ht ↦ (hasDerivAt_funH9 (hsub ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht.1) fun u (hu : u ∈ Set.Ioi 0) ↦ by
        simp [g₀, hu.ne']))
  have hξ1 : ξ ∈ Ioo 0 1 := hsub hξ
  have h0 : f₀ 0 = 0 ∧ g₀ 0 = 0 := ⟨by simp [f₀], by simp [g₀]⟩
  have hr' : f₀ r = funGParam (1 / 4) r ∧ g₀ r = r ^ 2 * Real.log (Real.artanh r / r) :=
    ⟨by simp [f₀, hr.1.ne'], by simp [g₀, hr.1.ne']⟩
  rw [hr'.1, hr'.2, h0.1, h0.2, sub_zero, sub_zero] at heq
  have hpξ : ξ ^ 3 * (funf2 ξ + 2 * funf7 ξ) ≠ 0 :=
    (mul_pos (pow_pos hξ1.1 3) (funf2_add_two_mul_funf7_pos hξ1)).ne'
  have hden_r : r ^ 2 * Real.log (Real.artanh r / r) ≠ 0 :=
    (mul_pos (sq_pos_of_pos hr.1) (log_artanh_div_pos hr)).ne'
  refine ⟨ξ, hξ, ?_⟩
  rw [funG2Sec1_eq_div, div_eq_iff hden_r]
  apply mul_left_cancel₀ hpξ
  calc
    ξ ^ 3 * (funf2 ξ + 2 * funf7 ξ) * funGParam (1 / 4) r
      = r ^ 2 * Real.log (Real.artanh r / r) *
          (ξ ^ 3 * (funf2 ξ + 2 * funf7 ξ) * (1 / 4 - 1 / 4 * funH1Aux ξ)) := by
        linarith
    _ = ξ ^ 3 * (funf2 ξ + 2 * funf7 ξ) *
          ((1 - funH1Aux ξ) / 4 * (r ^ 2 * Real.log (Real.artanh r / r))) := by ring

/-- Theorem 1.2(1) (`\label{Th2}`): $g_2(0^+) = 79 / 320$. -/
theorem tendsto_funG2Sec1_nhdsGT_zero : Tendsto funG2Sec1 (𝓝[>] 0) (𝓝 (79 / 320)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hlow_lim : Tendsto (fun r : ℝ ↦ (1 - funH1Aux r) / 4) (𝓝[>] 0) (𝓝 (79 / 320)) := by
    have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_funH1Aux_nhdsGT_zero).div_const 4
    norm_num at ht
    exact ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hmem] with r hr
    obtain ⟨ξ, hξ, hquot⟩ := exists_funG2Sec1_eq_ratio hr
    rw [hquot]
    linarith [strictMonoOn_funH1Aux ⟨hξ.1, hξ.2.trans hr.2⟩ hr hξ.2]
  · filter_upwards [hmem] with r hr
    obtain ⟨ξ, hξ, hquot⟩ := exists_funG2Sec1_eq_ratio hr
    have hH1_ξ : funH1Aux ξ ∈ Set.Ioo (1 / 80) 1 := by
      rw [← image_funH1Aux_Ioo]; exact ⟨ξ, ⟨hξ.1, hξ.2.trans hr.2⟩, rfl⟩
    rw [hquot]
    linarith [hH1_ξ.1]

/-- Theorem 1.2(1) (`\label{Th2}`): $g_2(1^-) = 0$. -/
theorem tendsto_funG2Sec1_nhdsLT_one : Tendsto funG2Sec1 (𝓝[<] 1) (𝓝 0) := by
  have hdiv := tendsto_funG1Sec1_nhdsLT_one.div_atTop tendsto_log_artanh_div_nhdsLT_one
  refine hdiv.congr' ?_
  filter_upwards with r
  exact (funG2Sec1_def r).symm

/-- Theorem 1.2(1) (`\label{Th2}`): $g_2$ maps $(0, 1)$ strictly decreasingly onto
$(0, 79 / 320)$. -/
theorem image_funG2Sec1_Ioo : funG2Sec1 '' Ioo 0 1 = Set.Ioo 0 (79 / 320) :=
  image_Ioo_of_strictAntiOn_of_tendsto zero_lt_one strictAntiOn_funG2Sec1 continuousOn_funG2Sec1
    tendsto_funG2Sec1_nhdsGT_zero tendsto_funG2Sec1_nhdsLT_one

private lemma funG3Sec1_eq_sub_funG2Sec1 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funG3Sec1 r = 79 / 320 - funG2Sec1 r := by
  have hlog_ne : Real.log (Real.artanh r / r) ≠ 0 := (log_artanh_div_pos hr).ne'
  rw [funG3Sec1_def, funG2Sec1_eq_div, funGParam_def]
  field_simp [hr.1.ne', hlog_ne]; ring

/-- Theorem 1.2(2) (`\label{Th2}`, `\label{H10'H9'}`): $g_3$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funG3Sec1 : StrictMonoOn funG3Sec1 (Ioo 0 1) := by
  intro r hr s hs hrs
  rw [funG3Sec1_eq_sub_funG2Sec1 hr, funG3Sec1_eq_sub_funG2Sec1 hs]
  linarith [strictAntiOn_funG2Sec1 hr hs hrs]

/-- Theorem 1.2(2) (`\label{Th2}`): $g_3(0^+) = 0$. -/
theorem tendsto_funG3Sec1_nhdsGT_zero : Tendsto funG3Sec1 (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := (79 / 320 : ℝ))).sub tendsto_funG2Sec1_nhdsGT_zero
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (funG3Sec1_eq_sub_funG2Sec1 hr).symm

/-- Theorem 1.2(2) (`\label{Th2}`): $g_3(1^-) = 79 / 320$. -/
theorem tendsto_funG3Sec1_nhdsLT_one : Tendsto funG3Sec1 (𝓝[<] 1) (𝓝 (79 / 320)) := by
  have ht := (tendsto_const_nhds (x := (79 / 320 : ℝ))).sub tendsto_funG2Sec1_nhdsLT_one
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (funG3Sec1_eq_sub_funG2Sec1 hr).symm

/-- Theorem 1.2(2) (`\label{Th2}`): $g_3$ maps $(0, 1)$ strictly increasingly onto
$(0, 79 / 320)$. -/
theorem image_funG3Sec1_Ioo : funG3Sec1 '' Ioo 0 1 = Set.Ioo 0 (79 / 320) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funG3Sec1 ?_
    tendsto_funG3Sec1_nhdsGT_zero tendsto_funG3Sec1_nhdsLT_one
  intro r hr
  have hc : ContinuousAt (fun t : ℝ ↦ 79 / 320 - funG2Sec1 t) r :=
    continuousAt_const.sub (continuousOn_funG2Sec1.continuousAt (isOpen_Ioo.mem_nhds hr))
  exact (hc.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun t ht ↦
    (funG3Sec1_eq_sub_funG2Sec1 ht).symm)).continuousWithinAt

private lemma funG4Sec1_eq_mul {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funG4Sec1 r = funf7 r * funG3Sec1 r := by
  have hlog_ne : Real.log (Real.artanh r / r) ≠ 0 := (log_artanh_div_pos hr).ne'
  rw [funG4Sec1_def, funf7_def, funG3Sec1_def]
  field_simp [hr.1.ne', hlog_ne]

/-- Theorem 1.2(2) (`\label{Th2}`): $g_4$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funG4Sec1 : StrictMonoOn funG4Sec1 (Ioo 0 1) := by
  intro r hr s hs hrs
  rw [funG4Sec1_eq_mul hr, funG4Sec1_eq_mul hs]
  have hf7_pos : 0 < funf7 r := lt_trans (by norm_num) (funf7_gt_one_third hr)
  have hg3_mem : funG3Sec1 r ∈ Set.Ioo 0 (79 / 320) := by
    rw [← image_funG3Sec1_Ioo]; exact ⟨r, hr, rfl⟩
  exact mul_lt_mul'' (strictMonoOn_funf7 hr hs hrs) (strictMonoOn_funG3Sec1 hr hs hrs)
    hf7_pos.le hg3_mem.1.le

/-- Theorem 1.2(2) (`\label{Th2}`): $g_4(0^+) = 0$. -/
theorem tendsto_funG4Sec1_nhdsGT_zero : Tendsto funG4Sec1 (𝓝[>] 0) (𝓝 0) := by
  have hp := tendsto_funf7_nhdsGT_zero.mul tendsto_funG3Sec1_nhdsGT_zero
  norm_num at hp
  refine hp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (funG4Sec1_eq_mul hr).symm

/-- Theorem 1.2(2) (`\label{Th2}`): $g_4(1^-) = \infty$. -/
theorem tendsto_funG4Sec1_nhdsLT_one : Tendsto funG4Sec1 (𝓝[<] 1) atTop := by
  have hp := tendsto_funf7_nhdsLT_one.atTop_mul_pos (by norm_num : (0 : ℝ) < 79 / 320)
    tendsto_funG3Sec1_nhdsLT_one
  refine hp.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (funG4Sec1_eq_mul hr).symm

/-- Theorem 1.2(2) (`\label{Th2}`): $g_4$ maps $(0, 1)$ strictly increasingly onto
$(0, \infty)$. -/
theorem image_funG4Sec1_Ioo : funG4Sec1 '' Ioo 0 1 = Set.Ioi 0 := by
  refine image_Ioo_of_strictMonoOn_of_tendsto_atTop zero_lt_one strictMonoOn_funG4Sec1 ?_
    tendsto_funG4Sec1_nhdsGT_zero tendsto_funG4Sec1_nhdsLT_one
  intro r hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hart_cont := (Real.hasDerivAt_artanh hr').continuousAt
  have hf7_cont : ContinuousAt funf7 r :=
    ((hart_cont.div continuousAt_id hr.1.ne').log
      (div_pos (Real.artanh_pos hr) hr.1).ne').div
      (continuousAt_id.pow 2) (pow_ne_zero 2 hr.1.ne')
  have hg3_cont : ContinuousAt funG3Sec1 r := by
    have hc : ContinuousAt (fun t : ℝ ↦ 79 / 320 - funG2Sec1 t) r :=
      continuousAt_const.sub (continuousOn_funG2Sec1.continuousAt (isOpen_Ioo.mem_nhds hr))
    exact hc.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun t ht ↦
      (funG3Sec1_eq_sub_funG2Sec1 ht).symm)
  exact ((hf7_cont.mul hg3_cont).congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr)
    fun t ht ↦ (funG4Sec1_eq_mul ht).symm)).continuousWithinAt

/-! ### Theorem 1.2(3), Conjectures 1.2 & 1.4, and Question 1.3 (`\label{Ineq1}`) -/

private lemma funF_eq_quarter_sub_funG2Sec1 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funF r = 1 / 4 - funG2Sec1 r := by
  have hlog_ne : Real.log (Real.artanh r / r) ≠ 0 := (log_artanh_div_pos hr).ne'
  rw [funF_def, funG_def, funG2Sec1_eq_div, funGParam_def]
  field_simp [hr.1.ne', hlog_ne]; ring

private lemma continuousOn_funF : ContinuousOn funF (Ioo 0 1) := by
  intro r hr
  have hc : ContinuousAt (fun t : ℝ ↦ 1 / 4 - funG2Sec1 t) r :=
    continuousAt_const.sub (continuousOn_funG2Sec1.continuousAt (isOpen_Ioo.mem_nhds hr))
  exact (hc.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun t ht ↦
    (funF_eq_quarter_sub_funG2Sec1 ht).symm)).continuousWithinAt

/-- Theorem 1.2(3) & Conjecture 1.4 (`\label{Th2}`, `\label{QConj}`):
$f(r) = r^{-2}[G(r) - 3 / 4]$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funF : StrictMonoOn funF (Ioo 0 1) := by
  intro r hr s hs hrs
  rw [funF_eq_quarter_sub_funG2Sec1 hr, funF_eq_quarter_sub_funG2Sec1 hs]
  linarith [strictAntiOn_funG2Sec1 hr hs hrs]

/-- Theorem 1.2(3) & Conjecture 1.4 (`\label{Th2}`, `\label{QConj}`): $f(0^+) = 1 / 320$. -/
theorem tendsto_funF_nhdsGT_zero : Tendsto funF (𝓝[>] 0) (𝓝 (1 / 320)) := by
  have ht := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub tendsto_funG2Sec1_nhdsGT_zero
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (funF_eq_quarter_sub_funG2Sec1 hr).symm

/-- Theorem 1.2(3) & Conjecture 1.4 (`\label{Th2}`, `\label{QConj}`): $f(1^-) = 1 / 4$. -/
theorem tendsto_funF_nhdsLT_one : Tendsto funF (𝓝[<] 1) (𝓝 (1 / 4)) := by
  have ht := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub tendsto_funG2Sec1_nhdsLT_one
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (funF_eq_quarter_sub_funG2Sec1 hr).symm

/-- Theorem 1.2(3) & Conjecture 1.4 (`\label{Th2}`, `\label{QConj}`): $f$ maps $(0, 1)$
strictly increasingly onto $(1 / 320, 1 / 4)$. -/
theorem image_funF_Ioo : funF '' Ioo 0 1 = Set.Ioo (1 / 320) (1 / 4) :=
  image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funF continuousOn_funF
    tendsto_funF_nhdsGT_zero tendsto_funF_nhdsLT_one

private lemma funG_eq_sq_mul_funF_add {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funG r = r ^ 2 * funF r + 3 / 4 := by
  rw [funF_def]
  field_simp [hr.1.ne']; ring

/-- Theorem 1.2(3) & Conjecture 1.2 (`\label{Th2}`, `\label{AQConj}`):
$G(r) = \frac{\log(2\mathscr{K}(r)/\pi)}{\log(\mathrm{arth}\,r / r)}$ is strictly increasing on
$(0, 1)$. -/
theorem strictMonoOn_funG : StrictMonoOn funG (Ioo 0 1) := by
  intro r hr s hs hrs
  rw [funG_eq_sq_mul_funF_add hr, funG_eq_sq_mul_funF_add hs]
  have hf_mem : funF r ∈ Set.Ioo (1 / 320) (1 / 4) := by
    rw [← image_funF_Ioo]; exact ⟨r, hr, rfl⟩
  have hsq : r ^ 2 < s ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs)
  have hmul := mul_lt_mul'' hsq (strictMonoOn_funF hr hs hrs) (sq_nonneg r)
    (lt_trans (by norm_num) hf_mem.1).le
  linarith

/-- Theorem 1.2(3) & Conjecture 1.2 (`\label{Th2}`, `\label{AQConj}`): $G(0^+) = 3 / 4$. -/
theorem tendsto_funG_nhdsGT_zero : Tendsto funG (𝓝[>] 0) (𝓝 (3 / 4)) := by
  have hid0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr2 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa [sq] using hid0.mul hid0
  have ht := (hr2.mul tendsto_funF_nhdsGT_zero).add (tendsto_const_nhds (x := (3 / 4 : ℝ)))
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (funG_eq_sq_mul_funF_add hr).symm

/-- Theorem 1.2(3) & Conjecture 1.2 (`\label{Th2}`, `\label{AQConj}`): $G(1^-) = 1$. -/
theorem tendsto_funG_nhdsLT_one : Tendsto funG (𝓝[<] 1) (𝓝 1) := by
  have hid1 : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr2 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝 1) := by
    simpa [sq] using hid1.mul hid1
  have ht := (hr2.mul tendsto_funF_nhdsLT_one).add (tendsto_const_nhds (x := (3 / 4 : ℝ)))
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (funG_eq_sq_mul_funF_add hr).symm

/-- Theorem 1.2(3) & Conjecture 1.2 (`\label{Th2}`, `\label{AQConj}`):
$G$ maps $(0, 1)$ strictly increasingly onto $(3 / 4, 1)$. -/
theorem image_funG_Ioo : funG '' Ioo 0 1 = Set.Ioo (3 / 4) 1 := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funG ?_
    tendsto_funG_nhdsGT_zero tendsto_funG_nhdsLT_one
  intro r hr
  have hc : ContinuousAt (fun t : ℝ ↦ t ^ 2 * funF t + 3 / 4) r :=
    ((continuousAt_id.pow 2).mul (continuousOn_funF.continuousAt
      (isOpen_Ioo.mem_nhds hr))).add continuousAt_const
  exact (hc.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun t ht ↦
    (funG_eq_sq_mul_funF_add ht).symm)).continuousWithinAt

private lemma pow_bounds_iff_funF {α β : ℝ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + α * r ^ 2) < legendreK r ∧
      legendreK r < Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + β * r ^ 2)) ↔
    α < funF r ∧ funF r < β := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hq : 0 < Real.artanh r / r := div_pos (Real.artanh_pos hr) hr.1
  have hlog_q : 0 < Real.log (Real.artanh r / r) := log_artanh_div_pos hr
  have h2k_pos : 0 < 2 * legendreK r / Real.pi :=
    div_pos (mul_pos two_pos (legendreK_pos hr2)) Real.pi_pos
  have hlow_iff :
      Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + α * r ^ 2) < legendreK r ↔ α < funF r := by
    have h1 : Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + α * r ^ 2) < legendreK r ↔
        (Real.artanh r / r) ^ (3 / 4 + α * r ^ 2) < 2 * legendreK r / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; constructor <;> intro h <;> linarith
    rw [h1, ← Real.log_lt_log_iff (Real.rpow_pos_of_pos hq _) h2k_pos, Real.log_rpow hq,
      funF_def, funG_def, lt_div_iff₀ (sq_pos_of_pos hr.1), lt_sub_iff_add_lt',
      lt_div_iff₀ hlog_q]
  have hup_iff :
      legendreK r < Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + β * r ^ 2) ↔ funF r < β := by
    have h1 : legendreK r < Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + β * r ^ 2) ↔
        2 * legendreK r / Real.pi < (Real.artanh r / r) ^ (3 / 4 + β * r ^ 2) := by
      rw [div_lt_iff₀ Real.pi_pos]; constructor <;> intro h <;> linarith
    rw [h1, ← Real.log_lt_log_iff h2k_pos (Real.rpow_pos_of_pos hq _), Real.log_rpow hq,
      funF_def, funG_def, div_lt_iff₀ (sq_pos_of_pos hr.1), sub_lt_iff_lt_add',
      div_lt_iff₀ hlog_q]
  exact and_congr hlow_iff hup_iff

/-- Theorem 1.2(3) & Question 1.3 (`\label{Th2}`, `\label{QJM}`, `\label{Ineq1}`):
The double inequality
$\frac{\pi}{2}\left(\frac{\mathrm{arth}\,r}{r}\right)^{3/4+\alpha r^2} < \mathscr{K}(r) <
\frac{\pi}{2}\left(\frac{\mathrm{arth}\,r}{r}\right)^{3/4+\beta r^2}$
holds for all $r \in (0, 1)$ if and only if $\alpha \leq 1 / 320$ and $\beta \geq 1 / 4$. -/
theorem legendreK_artanh_pow_bounds_iff {α β : ℝ} :
    (∀ r ∈ Ioo (0 : ℝ) 1,
      Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + α * r ^ 2) < legendreK r ∧
        legendreK r < Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + β * r ^ 2)) ↔
    α ≤ 1 / 320 ∧ 1 / 4 ≤ β := by
  have heq :
      (∀ r ∈ Ioo (0 : ℝ) 1,
        Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + α * r ^ 2) < legendreK r ∧
          legendreK r < Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + β * r ^ 2)) ↔
      (∀ r ∈ Ioo (0 : ℝ) 1, α < funF r ∧ funF r < β) :=
    ⟨fun h r hr ↦ (pow_bounds_iff_funF hr).mp (h r hr),
      fun h r hr ↦ (pow_bounds_iff_funF hr).mpr (h r hr)⟩
  rw [heq]
  constructor
  · intro hall
    refine ⟨ge_of_tendsto tendsto_funF_nhdsGT_zero ?_, le_of_tendsto tendsto_funF_nhdsLT_one ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      exact (hall r hr).1.le
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact (hall r hr).2.le
  · rintro ⟨hα, hβ⟩ r hr
    have hf : funF r ∈ Set.Ioo (1 / 320) (1 / 4) := by
      rw [← image_funF_Ioo]; exact ⟨r, hr, rfl⟩
    exact ⟨lt_of_le_of_lt hα hf.1, lt_of_lt_of_le hf.2 hβ⟩

/-- Theorem 1.2(3), equation `\eqref{Ineq2}`: for all $r \in (0, 1)$,
$\left(\frac{\pi}{2}\right)^{1-r^2}\left(\frac{\mathrm{arth}\,r}{r}\right)^{3/4+r^2/4} <
\mathscr{K}(r) < \frac{\pi}{2}\left(\frac{\mathrm{arth}\,r}{r}\right)^{3/4+r^2/4}$. -/
theorem legendreK_artanh_pow_bounds_exp {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (Real.pi / 2) ^ (1 - r ^ 2) * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 4) < legendreK r ∧
      legendreK r < Real.pi / 2 * (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 4) := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hq : 0 < Real.artanh r / r := div_pos (Real.artanh_pos hr) hr.1
  have hk_pos : 0 < legendreK r := legendreK_pos hr2
  have h2k_pos : 0 < 2 * legendreK r / Real.pi := div_pos (mul_pos two_pos hk_pos) Real.pi_pos
  have hg1 : funG1Sec1 r ∈ Set.Ioo 0 (Real.log (Real.pi / 2)) := by
    rw [← image_funG1Sec1_Ioo]; exact ⟨r, hr, rfl⟩
  have hlow_g1 := hg1.1
  have hup_g1 := hg1.2
  rw [funG1Sec1_def, div_pos_iff_of_pos_right (sq_pos_of_pos hr.1)] at hlow_g1
  rw [funG1Sec1_def, div_lt_iff₀ (sq_pos_of_pos hr.1)] at hup_g1
  constructor
  · have hlhs_pos : 0 < (Real.pi / 2) ^ (1 - r ^ 2) *
        (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 4) :=
      mul_pos (Real.rpow_pos_of_pos hpi2 _) (Real.rpow_pos_of_pos hq _)
    rw [← Real.log_lt_log_iff hlhs_pos hk_pos,
      Real.log_mul (Real.rpow_pos_of_pos hpi2 _).ne' (Real.rpow_pos_of_pos hq _).ne',
      Real.log_rpow hpi2, Real.log_rpow hq]
    have hlogK : Real.log (2 * legendreK r / Real.pi) =
        Real.log (legendreK r) - Real.log (Real.pi / 2) := by
      have heq : 2 * legendreK r / Real.pi = legendreK r / (Real.pi / 2) := by
        field_simp [Real.pi_ne_zero]
      rw [heq, Real.log_div hk_pos.ne' hpi2.ne']
    rw [hlogK] at hup_g1
    linarith
  · have h1 : 2 * legendreK r / Real.pi < (Real.artanh r / r) ^ (3 / 4 + r ^ 2 / 4) := by
      rw [← Real.log_lt_log_iff h2k_pos (Real.rpow_pos_of_pos hq _), Real.log_rpow hq]
      linarith
    rw [div_lt_iff₀ Real.pi_pos] at h1
    linarith

end Papers.arxiv_2103_04072
