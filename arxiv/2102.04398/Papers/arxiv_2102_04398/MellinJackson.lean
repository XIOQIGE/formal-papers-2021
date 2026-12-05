module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sathish Kumar, Prashant Kumar, P.
   Devaraj, "Approximation of discontinuous functions by Kantorovich exponential sampling
   series", arXiv:2102.04398 (v1), https://arxiv.org/abs/2102.04398. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04398.Defs
public import Papers.arxiv_2102_04398.JumpDiscontinuity
public import Papers.arxiv_2102_04398.SplineAndKernels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc

/-!
# Mellin–Jackson Kernels, Band-Limitedness, and Exponential Sampling Properties

This module formalizes the Mellin–Jackson kernels, their Haar–Mellin $X_c$ norms, Mellin
band-limitedness via B-spline Fourier inversion, exponential partition of unity via Poisson
summation, uniform absolute moments, integer-log Kantorovich jump convergence, and counterexamples
documenting two discrepancies in the source preprint under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2102_04398.mellinJacksonInvConst`,
  `Papers.arxiv_2102_04398.mellinJacksonConst`,
  `Papers.arxiv_2102_04398.mellinJacksonKernel`,
  `Papers.arxiv_2102_04398.mellinJacksonWeighted`: normalization constants $d_{\gamma,\beta}^{-1}$
  and $d_{\gamma,\beta}$, unweighted ($c = 0$) Mellin–Jackson kernel, and $y^{-c}$-weighted
  Mellin–Jackson kernel.
* `Papers.arxiv_2102_04398.mellinJacksonInvConst_eq_integral_real`,
  `Papers.arxiv_2102_04398.mellinJacksonConst_pos`,
  `Papers.arxiv_2102_04398.memMellinSpace_mellinJacksonWeighted`,
  `Papers.arxiv_2102_04398.mellinSpaceNorm_mellinJacksonWeighted`,
  `Papers.arxiv_2102_04398.isMellinBandLimited_mellinJacksonWeighted`: positivity, boundedness,
  membership in $X_c$ with unit norm, and Mellin band-limitedness on
  $[-1/(\gamma\pi), 1/(\gamma\pi)]$.
* `Papers.arxiv_2102_04398.hasSum_mellinJacksonKernel`,
  `Papers.arxiv_2102_04398.hasSum_rpow_mul_mellinJacksonWeighted`,
  `Papers.arxiv_2102_04398.expAbsMoment_mellinJacksonKernel_lt_top`,
  `Papers.arxiv_2102_04398.exists_expAbsMoment_mellinJacksonKernel_lt_top`: exponential partition
  of unity $\sum_{k \in \mathbb{Z}} J_{\gamma,\beta}(e^{-k} u) = 1$ and finiteness of uniform
  absolute moments $M_\nu$ for $0 \le \nu < 2\beta - 1$.
* `Papers.arxiv_2102_04398.mellinJacksonKernel_pos_of_mem_Ioo`,
  `Papers.arxiv_2102_04398.psiMinus_mellinJacksonKernel_one`,
  `Papers.arxiv_2102_04398.tendsto_kantorovichExpSeries_mellinJacksonKernel_intLogFilter`,
  `Papers.arxiv_2102_04398.tendsto_intLogFilter_mellinJacksonKernel_iff_psiMinus_one_eq`:
  strict positivity on $(1, e)$, evaluation of $\psi^\pm(1) = (1 - d_{\gamma,\beta})/2$, pointwise
  continuity convergence, and jump convergence along $w \log t \in \mathbb{Z}$.
* `Papers.arxiv_2102_04398.not_forall_hasSum_mellinJacksonWeighted_of_ne_zero`,
  `Papers.arxiv_2102_04398.not_integrableOn_mellinJacksonKernel`,
  `Papers.arxiv_2102_04398.not_isExpSamplingKernel_mellinJacksonWeighted`: disproofs of the
  unweighted partition of unity when $c \ne 0$, of unweighted Lebesgue integrability on
  $(0, \infty)$ at $c = 0$, and of `IsExpSamplingKernel` for all $c \in \mathbb{R}$.

## Source correspondence

* Section 5.2 (`Kantorovich_Sampling.tex`, lines 476–481):
  definition of Mellin–Jackson kernels, kernel conditions (i)–(iii), strict non-vanishing on
  $(1, e)$, and applicability of the integer-log jump-convergence theorem ``.

## Formalization Notes

* Section 5.2 (lines 478–480, `arXiv:2102.04398v1`): the formula on line 478 carries the
  $X_c$-weight $y^{-c}$ from $X_c$-approximation theory (`mellinJacksonWeighted`), while line 480
  writes $d_{\gamma,\beta}^{-1} := \int_0^\infty \mathrm{sinc}^{2\beta}(\frac{\log y}{2\gamma\beta
  \pi})\,\frac{du}{u}$ (mixing dummy variables $y$ and $u$) and asserts conditions (i)–(iii) of
  Section 1.1. When $c \ne 0$, the unweighted sum $\sum_{k \in \mathbb{Z}} \chi(e^{-k} u) = 1$ of
  condition (ii) fails (`not_forall_hasSum_mellinJacksonWeighted_of_ne_zero`), whereas the
  $X_c$-weighted sum $\sum_{k \in \mathbb{Z}} (e^{-k} u)^c \chi(e^{-k} u) = 1$ holds
  (`hasSum_rpow_mul_mellinJacksonWeighted`). At $c = 0$ (`mellinJacksonKernel`), conditions (ii)
  and (iii), boundedness on $[e^{-1}, e]$, and Haar–Mellin integrability in $X_0$
  ($\int_0^\infty \chi(u)\,\frac{du}{u} = 1$) all hold, and all continuity and integer-log jump
  convergence results of `` and `` remain valid without $L^1(\mathbb{R}^+, dy)$
  integrability; however, unweighted Lebesgue integrability $\int_0^\infty \chi(y)\,dy < \infty$ in
  condition (i) fails because exponential interval lengths outgrow $(\log y)^{-2\beta}$
  (`not_integrableOn_mellinJacksonKernel`), so `IsExpSamplingKernel` fails for every
  $c \in \mathbb{R}$ (`not_isExpSamplingKernel_mellinJacksonWeighted`).
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal FourierTransform

namespace Papers.arxiv_2102_04398

/-! ### Normalization constants and Mellin–Jackson kernel definitions -/

/-- Inverse normalization constant
$d_{\gamma,\beta}^{-1} = \int_0^\infty \mathrm{sinc}^{2\beta}\!\left(\frac{\log u}{2\gamma\beta\pi}
\right)\frac{du}{u}$ for the Mellin–Jackson kernel. -/
noncomputable def mellinJacksonInvConst (γ : ℝ) (β : ℕ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), (Real.sinc (Real.log u / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β) / u

/-- Unfolding lemma for `mellinJacksonInvConst`. -/
theorem mellinJacksonInvConst_def (γ : ℝ) (β : ℕ) :
    mellinJacksonInvConst γ β =
      ∫ u in Ioi (0 : ℝ),
        (Real.sinc (Real.log u / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β) / u := by rfl

/-- Normalization constant $d_{\gamma,\beta} = (d_{\gamma,\beta}^{-1})^{-1}$ for the
Mellin–Jackson kernel. -/
noncomputable def mellinJacksonConst (γ : ℝ) (β : ℕ) : ℝ :=
  (mellinJacksonInvConst γ β)⁻¹

/-- Unfolding lemma for `mellinJacksonConst`. -/
theorem mellinJacksonConst_def (γ : ℝ) (β : ℕ) :
    mellinJacksonConst γ β = (mellinJacksonInvConst γ β)⁻¹ := by rfl

/-- The unweighted ($c = 0$) Mellin–Jackson kernel on $\mathbb{R}$, equal to
$d_{\gamma,\beta}\,\mathrm{sinc}^{2\beta}\!\left(\frac{\log y}{2\gamma\beta\pi}\right)$ for $y > 0$
and $0$ for $y \le 0$. -/
noncomputable def mellinJacksonKernel (γ : ℝ) (β : ℕ) (y : ℝ) : ℝ :=
  if 0 < y then
    mellinJacksonConst γ β * (Real.sinc (Real.log y / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β)
  else 0

/-- Unfolding lemma for `mellinJacksonKernel`. -/
theorem mellinJacksonKernel_def (γ : ℝ) (β : ℕ) (y : ℝ) :
    mellinJacksonKernel γ β y =
      if 0 < y then
        mellinJacksonConst γ β * (Real.sinc (Real.log y / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β)
      else 0 := by rfl

/-- Evaluation of `mellinJacksonKernel` on $(0, \infty)$. -/
@[simp, grind =]
theorem mellinJacksonKernel_of_pos (γ : ℝ) (β : ℕ) {y : ℝ} (hy : 0 < y) :
    mellinJacksonKernel γ β y =
      mellinJacksonConst γ β *
        (Real.sinc (Real.log y / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β) := by
  simp [mellinJacksonKernel_def, hy]

/-- Vanishing of `mellinJacksonKernel` on $(-\infty, 0]$. -/
@[simp, grind =]
theorem mellinJacksonKernel_of_nonpos (γ : ℝ) (β : ℕ) {y : ℝ} (hy : y ≤ 0) :
    mellinJacksonKernel γ β y = 0 := by
  simp [mellinJacksonKernel_def, hy.not_gt]

/-- Evaluation of `mellinJacksonKernel` at `Real.exp s`. -/
@[simp, grind =]
theorem mellinJacksonKernel_exp (γ : ℝ) (β : ℕ) (s : ℝ) :
    mellinJacksonKernel γ β (Real.exp s) =
      mellinJacksonConst γ β * (Real.sinc (s / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β) := by
  rw [mellinJacksonKernel_of_pos γ β (Real.exp_pos s), Real.log_exp]

/-- At $y = 1$, `mellinJacksonKernel γ β 1` equals `mellinJacksonConst γ β`. -/
@[grind =]
theorem mellinJacksonKernel_one (γ : ℝ) (β : ℕ) :
    mellinJacksonKernel γ β 1 = mellinJacksonConst γ β := by
  rw [mellinJacksonKernel_of_pos γ β zero_lt_one, Real.log_one, zero_div, Real.sinc_zero, one_pow,
    mul_one]

/-- Multiplicative inversion symmetry `mellinJacksonKernel γ β y⁻¹ = mellinJacksonKernel γ β y`. -/
theorem mellinJacksonKernel_inv (γ : ℝ) (β : ℕ) (y : ℝ) :
    mellinJacksonKernel γ β y⁻¹ = mellinJacksonKernel γ β y := by
  rcases le_or_gt y 0 with hy | hy
  · rw [mellinJacksonKernel_of_nonpos γ β (inv_nonpos.mpr hy), mellinJacksonKernel_of_nonpos γ β hy]
  · rw [mellinJacksonKernel_of_pos γ β (inv_pos.mpr hy), mellinJacksonKernel_of_pos γ β hy,
      Real.log_inv, neg_div, Real.sinc_neg]

/-- The $y^{-c}$-weighted Mellin–Jackson kernel on $\mathbb{R}$, equal to
$d_{\gamma,\beta}\,y^{-c}\,\mathrm{sinc}^{2\beta}\!\left(\frac{\log y}{2\gamma\beta\pi}\right)$ for
$y > 0$ and $0$ for $y \le 0$. -/
noncomputable def mellinJacksonWeighted (c γ : ℝ) (β : ℕ) (y : ℝ) : ℝ :=
  if 0 < y then
    mellinJacksonConst γ β * y ^ (-c) *
      (Real.sinc (Real.log y / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β)
  else 0

/-- Unfolding lemma for `mellinJacksonWeighted`. -/
theorem mellinJacksonWeighted_def (c γ : ℝ) (β : ℕ) (y : ℝ) :
    mellinJacksonWeighted c γ β y =
      if 0 < y then
        mellinJacksonConst γ β * y ^ (-c) *
          (Real.sinc (Real.log y / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β)
      else 0 := by rfl

/-- Evaluation of `mellinJacksonWeighted` on $(0, \infty)$. -/
@[simp, grind =]
theorem mellinJacksonWeighted_of_pos (c γ : ℝ) (β : ℕ) {y : ℝ} (hy : 0 < y) :
    mellinJacksonWeighted c γ β y =
      mellinJacksonConst γ β * y ^ (-c) *
        (Real.sinc (Real.log y / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β) := by
  simp [mellinJacksonWeighted_def, hy]

/-- Vanishing of `mellinJacksonWeighted` on $(-\infty, 0]$. -/
@[simp, grind =]
theorem mellinJacksonWeighted_of_nonpos (c γ : ℝ) (β : ℕ) {y : ℝ} (hy : y ≤ 0) :
    mellinJacksonWeighted c γ β y = 0 := by
  simp [mellinJacksonWeighted_def, hy.not_gt]

/-- Relation between `mellinJacksonWeighted` and `mellinJacksonKernel` for $y > 0$. -/
theorem mellinJacksonWeighted_eq_rpow_mul_mellinJacksonKernel
    (c γ : ℝ) (β : ℕ) {y : ℝ} (hy : 0 < y) :
    mellinJacksonWeighted c γ β y = y ^ (-c) * mellinJacksonKernel γ β y := by
  rw [mellinJacksonWeighted_of_pos c γ β hy, mellinJacksonKernel_of_pos γ β hy]; ring

/-- At $c = 0$, `mellinJacksonWeighted 0 γ β` coincides with `mellinJacksonKernel γ β`. -/
@[simp]
theorem mellinJacksonWeighted_zero (γ : ℝ) (β : ℕ) :
    mellinJacksonWeighted 0 γ β = mellinJacksonKernel γ β := by
  ext y; rw [mellinJacksonWeighted_def, mellinJacksonKernel_def]; split_ifs <;> simp

/-! ### Positivity, boundedness, and Haar–Mellin $X_c$ integrability -/

private noncomputable def jacksonScale (γ : ℝ) (β : ℕ) : ℝ :=
  2 * γ * (β : ℝ) * Real.pi

private theorem jacksonScale_pos {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    0 < jacksonScale γ β := by
  have hβ' : (0 : ℝ) < β := Nat.cast_pos.mpr (by omega)
  have hγ' : 0 < γ := zero_lt_one.trans_le hγ
  dsimp [jacksonScale]; positivity

private theorem sinc_even_pow_nonneg (β : ℕ) (x : ℝ) : 0 ≤ (Real.sinc x) ^ (2 * β) :=
  Even.pow_nonneg (even_two_mul β) _

private theorem sinc_even_pow_le_one (β : ℕ) (x : ℝ) : (Real.sinc x) ^ (2 * β) ≤ 1 := by
  rw [← abs_of_nonneg (sinc_even_pow_nonneg β x), abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one x)

private theorem abs_sinc_le_inv_abs {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| ≤ |x|⁻¹ := by
  rw [Real.sinc_of_ne_zero hx, abs_div]
  have hpos : 0 < |x| := abs_pos.mpr hx
  rw [div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
  exact Real.abs_sin_le_one x

private theorem sinc_even_pow_le_two_mul_inv_one_add_sq {β : ℕ} (hβ : 1 ≤ β) (x : ℝ) :
    (Real.sinc x) ^ (2 * β) ≤ 2 * (1 + x ^ 2)⁻¹ := by
  rcases le_or_gt |x| 1 with hx | hx
  · obtain ⟨h1, h2⟩ := abs_le.mp hx
    have hsq : x ^ 2 ≤ 1 := by nlinarith
    have hdom : 1 ≤ 2 * (1 + x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith
    exact (sinc_even_pow_le_one β x).trans hdom
  · have hx0 : x ≠ 0 := fun h ↦ by rw [h, abs_zero] at hx; linarith
    have hsq : 1 ≤ x ^ 2 := by nlinarith [sq_abs x]
    have hpow2 : |Real.sinc x| ^ (2 * β) ≤ |Real.sinc x| ^ 2 :=
      pow_le_pow_of_le_one (abs_nonneg _) (Real.abs_sinc_le_one x) (by omega)
    have hinv : |Real.sinc x| ^ 2 ≤ (x ^ 2)⁻¹ := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_inv_abs hx0) 2
      rwa [inv_pow, sq_abs x] at h1
    have hdom : (x ^ 2)⁻¹ ≤ 2 * (1 + x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [← abs_of_nonneg (sinc_even_pow_nonneg β x), abs_pow]
    exact (hpow2.trans hinv).trans hdom

private theorem integrable_sinc_div_even_pow {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    Integrable (fun s : ℝ ↦ (Real.sinc (s / jacksonScale γ β)) ^ (2 * β)) volume := by
  have ha : jacksonScale γ β ≠ 0 := (jacksonScale_pos hβ hγ).ne'
  have hdom : Integrable (fun s : ℝ ↦ 2 * (1 + (s / jacksonScale γ β) ^ 2)⁻¹) volume :=
    ((integrable_comp_div_iff (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) ha).mpr
      integrable_inv_one_add_sq).const_mul 2
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sinc_even_pow_nonneg β _)]
  exact sinc_even_pow_le_two_mul_inv_one_add_sq hβ (s / jacksonScale γ β)

/-- Logarithmic change-of-variables formula expressing `mellinJacksonInvConst γ β` as an integral
over $\mathbb{R}$. -/
theorem mellinJacksonInvConst_eq_integral_real (γ : ℝ) (β : ℕ) :
    mellinJacksonInvConst γ β =
      ∫ s : ℝ, (Real.sinc (s / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β) := by
  rw [mellinJacksonInvConst_def, ← MeasureTheory.integral_comp_exp]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [Real.log_exp, smul_eq_mul, mul_div_cancel₀ _ (Real.exp_pos s).ne']

/-- Nonnegativity of `mellinJacksonInvConst`. -/
theorem mellinJacksonInvConst_nonneg (γ : ℝ) (β : ℕ) : 0 ≤ mellinJacksonInvConst γ β := by
  rw [mellinJacksonInvConst_eq_integral_real]
  exact integral_nonneg fun _ ↦ sinc_even_pow_nonneg β _

/-- Nonnegativity of `mellinJacksonConst`. -/
theorem mellinJacksonConst_nonneg (γ : ℝ) (β : ℕ) : 0 ≤ mellinJacksonConst γ β :=
  inv_nonneg.mpr (mellinJacksonInvConst_nonneg γ β)

/-- Strict positivity $d_{\gamma,\beta}^{-1} > 0$ for $\beta \ge 1$ and $\gamma \ge 1$. -/
theorem mellinJacksonInvConst_pos {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    0 < mellinJacksonInvConst γ β := by
  rw [mellinJacksonInvConst_eq_integral_real]
  change 0 < ∫ s : ℝ, (Real.sinc (s / jacksonScale γ β)) ^ (2 * β)
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) (by fun_prop)
    (integrable_sinc_div_even_pow hβ hγ) (fun _ ↦ sinc_even_pow_nonneg β _) (by simp)

/-- Strict positivity $d_{\gamma,\beta} > 0$ for $\beta \ge 1$ and $\gamma \ge 1$. -/
theorem mellinJacksonConst_pos {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    0 < mellinJacksonConst γ β :=
  inv_pos.mpr (mellinJacksonInvConst_pos hβ hγ)

/-- Pointwise nonnegativity of `mellinJacksonKernel` across $\mathbb{R}$. -/
theorem mellinJacksonKernel_nonneg (γ : ℝ) (β : ℕ) (y : ℝ) :
    0 ≤ mellinJacksonKernel γ β y := by
  rw [mellinJacksonKernel_def]
  split_ifs; exacts [mul_nonneg (mellinJacksonConst_nonneg γ β) (sinc_even_pow_nonneg β _), le_rfl]

/-- Pointwise nonnegativity of `mellinJacksonWeighted` across $\mathbb{R}$. -/
theorem mellinJacksonWeighted_nonneg (c γ : ℝ) (β : ℕ) (y : ℝ) :
    0 ≤ mellinJacksonWeighted c γ β y := by
  rw [mellinJacksonWeighted_def]; split_ifs with hy
  · exact mul_nonneg (mul_nonneg (mellinJacksonConst_nonneg γ β) (Real.rpow_nonneg hy.le _))
      (sinc_even_pow_nonneg β _)
  · exact le_rfl

/-- Uniform upper bound `|mellinJacksonKernel γ β y| ≤ mellinJacksonConst γ β` across
$\mathbb{R}$. -/
theorem abs_mellinJacksonKernel_le (γ : ℝ) (β : ℕ) (y : ℝ) :
    |mellinJacksonKernel γ β y| ≤ mellinJacksonConst γ β := by
  rw [abs_of_nonneg (mellinJacksonKernel_nonneg γ β y), mellinJacksonKernel_def]
  split_ifs
  · simpa using mul_le_mul_of_nonneg_left (sinc_even_pow_le_one β _)
      (mellinJacksonConst_nonneg γ β)
  · exact mellinJacksonConst_nonneg γ β

/-- Boundedness of `mellinJacksonKernel γ β` on the fundamental interval $[e^{-1}, e]$. -/
theorem bddOn_Icc_mellinJacksonKernel (γ : ℝ) (β : ℕ) :
    ∃ B : ℝ, ∀ u ∈ Icc (Real.exp (-1)) (Real.exp 1), |mellinJacksonKernel γ β u| ≤ B :=
  ⟨mellinJacksonConst γ β, fun u _ ↦ abs_mellinJacksonKernel_le γ β u⟩

/-- Continuity of `mellinJacksonKernel γ β` on $(0, \infty)$. -/
theorem continuousOn_mellinJacksonKernel (γ : ℝ) (β : ℕ) :
    ContinuousOn (mellinJacksonKernel γ β) (Ioi 0) := by
  have hlog : ContinuousOn Real.log (Ioi 0) := Real.continuousOn_log.mono fun _ hx ↦ hx.ne'
  exact (continuousOn_const.mul <|
    (Real.continuous_sinc.comp_continuousOn (hlog.div_const _)).pow (2 * β)).congr
    fun y hy ↦ mellinJacksonKernel_of_pos γ β hy

/-- Continuity of `mellinJacksonWeighted c γ β` on $(0, \infty)$. -/
theorem continuousOn_mellinJacksonWeighted (c γ : ℝ) (β : ℕ) :
    ContinuousOn (mellinJacksonWeighted c γ β) (Ioi 0) := by
  have hrpow : ContinuousOn (fun y : ℝ ↦ y ^ (-c)) (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun y hy ↦
      Real.continuousAt_rpow_const y (-c) (Or.inl hy.ne')
  exact (hrpow.mul (continuousOn_mellinJacksonKernel γ β)).congr fun y hy ↦
    mellinJacksonWeighted_eq_rpow_mul_mellinJacksonKernel c γ β hy

private theorem integrableOn_sinc_log_div_u {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    IntegrableOn
      (fun v : ℝ ↦ (Real.sinc (Real.log v / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β) / v)
      (Ioi 0) volume := by
  rw [← MeasureTheory.integrable_comp_exp]
  refine (integrable_sinc_div_even_pow hβ hγ).congr (Eventually.of_forall fun s ↦ ?_)
  dsimp [jacksonScale]; rw [Real.log_exp, mul_div_cancel₀ _ (Real.exp_pos s).ne']

private theorem weighted_norm_mul_rpow_eq (c γ : ℝ) (β : ℕ) {v : ℝ} (hv : 0 < v) :
    ‖(mellinJacksonWeighted c γ β v : ℂ)‖ * v ^ (c - 1) =
      mellinJacksonConst γ β *
        ((Real.sinc (Real.log v / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β) / v) := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mellinJacksonWeighted_nonneg c γ β v),
    mellinJacksonWeighted_of_pos c γ β hv]
  have hrpow : v ^ (-c) * v ^ (c - 1) = v⁻¹ := by
    rw [← Real.rpow_add hv, show -c + (c - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  calc
    mellinJacksonConst γ β * v ^ (-c) *
        (Real.sinc (Real.log v / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β) * v ^ (c - 1)
      = mellinJacksonConst γ β *
          (Real.sinc (Real.log v / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β) *
          (v ^ (-c) * v ^ (c - 1)) := by ring
    _ = mellinJacksonConst γ β *
          ((Real.sinc (Real.log v / (2 * γ * (β : ℝ) * Real.pi))) ^ (2 * β) / v) := by
        rw [hrpow, mul_assoc, ← div_eq_mul_inv]

/-- For $\beta \ge 1$, $\gamma \ge 1$, and any $c \in \mathbb{R}$, the weighted Mellin–Jackson
kernel belongs to the Mellin–Lebesgue space $X_c$. -/
theorem memMellinSpace_mellinJacksonWeighted (c : ℝ) {γ : ℝ} {β : ℕ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    MemMellinSpace c (fun y : ℝ ↦ (mellinJacksonWeighted c γ β y : ℂ)) := by
  rw [memMellinSpace_iff_aestronglyMeasurable_and_integrableOn_norm_mul_rpow]
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ (mellinJacksonWeighted c γ β y : ℂ))
      (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_mellinJacksonWeighted c γ β)).aestronglyMeasurable measurableSet_Ioi
  exact ⟨hmeas, IntegrableOn.congr_fun
    ((integrableOn_sinc_log_div_u hβ hγ).const_mul (mellinJacksonConst γ β))
    (fun v hv ↦ (weighted_norm_mul_rpow_eq c γ β (mem_Ioi.mp hv)).symm) measurableSet_Ioi⟩

/-- The weighted Mellin–Jackson kernel has unit norm in $X_c$ for $\beta \ge 1$ and $\gamma \ge 1$.
-/
theorem mellinSpaceNorm_mellinJacksonWeighted (c : ℝ) {γ : ℝ} {β : ℕ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    mellinSpaceNorm c (fun y : ℝ ↦ (mellinJacksonWeighted c γ β y : ℂ)) = 1 := by
  rw [mellinSpaceNorm_def,
    setIntegral_congr_fun measurableSet_Ioi fun v hv ↦
      weighted_norm_mul_rpow_eq c γ β (mem_Ioi.mp hv),
    integral_const_mul, ← mellinJacksonInvConst_def, mellinJacksonConst_def,
    inv_mul_cancel₀ (mellinJacksonInvConst_pos hβ hγ).ne']

/-- The unweighted Mellin–Jackson kernel belongs to the Haar–Mellin space $X_0$ for $\beta \ge 1$
and $\gamma \ge 1$. -/
theorem memMellinSpace_zero_mellinJacksonKernel {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    MemMellinSpace 0 (fun y : ℝ ↦ (mellinJacksonKernel γ β y : ℂ)) := by
  simpa [mellinJacksonWeighted_zero] using memMellinSpace_mellinJacksonWeighted 0 hβ hγ

/-- The unweighted Mellin–Jackson kernel has unit norm in $X_0$ for $\beta \ge 1$ and
$\gamma \ge 1$. -/
theorem mellinSpaceNorm_zero_mellinJacksonKernel {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    mellinSpaceNorm 0 (fun y : ℝ ↦ (mellinJacksonKernel γ β y : ℂ)) = 1 := by
  simpa [mellinJacksonWeighted_zero] using mellinSpaceNorm_mellinJacksonWeighted 0 hβ hγ

/-! ### Uniform absolute moments -/

/-- Finiteness of the uniform absolute moment $M_\nu(J_{\gamma,\beta}) < \infty$ whenever
$\beta \ge 1$, $\gamma \ge 1$, and $0 \le \nu < 2\beta - 1$. -/
theorem expAbsMoment_mellinJacksonKernel_lt_top {γ ν : ℝ} {β : ℕ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) (hν0 : 0 ≤ ν) (hν : ν < (2 * β : ℝ) - 1) :
    expAbsMoment ν (mellinJacksonKernel γ β) < ⊤ := by
  let a : ℝ := jacksonScale γ β
  have ha_pos : 0 < a := jacksonScale_pos hβ hγ
  let d : ℝ := mellinJacksonConst γ β
  have hd_nonneg : 0 ≤ d := mellinJacksonConst_nonneg γ β
  let C : ℝ := d * a ^ (2 * β)
  let q : ℝ := (2 * β : ℝ) - ν
  have hq : 1 < q := by dsimp [q]; linarith
  let S₀ : Finset ℤ := {0, 1}
  let g₀ : ℤ → ℝ := fun k ↦ if k ∈ S₀ then d else 0
  let g₁ : ℤ → ℝ := fun k ↦ C * |(k : ℝ)| ^ (-q)
  let g₂ : ℤ → ℝ := fun k ↦ C * |((k - 1 : ℤ) : ℝ)| ^ (-q)
  have hg₀_nonneg : ∀ k : ℤ, 0 ≤ g₀ k := fun k ↦ by dsimp [g₀]; split_ifs <;> positivity
  have hg₀_sum : Summable g₀ := summable_of_ne_finset_zero (s := S₀) fun k hk ↦ by simp [g₀, hk]
  have hg₁_sum : Summable g₁ := (Real.summable_abs_int_rpow hq).mul_left C
  have hg₂_sum : Summable g₂ :=
    ((Real.summable_abs_int_rpow hq).comp_injective
      (Equiv.subRight (1 : ℤ)).injective).mul_left C
  let G : ℤ → ℝ := fun k ↦ g₀ k + g₁ k + g₂ k
  have hG_sum : Summable G := (hg₀_sum.add hg₁_sum).add hg₂_sum
  have hG_nonneg : ∀ k : ℤ, 0 ≤ G k := fun k ↦ by
    have := hg₀_nonneg k; dsimp [G, g₁, g₂, C]; positivity
  rw [expAbsMoment_eq_iSup_Ico]
  refine lt_of_le_of_lt (iSup₂_le fun u hu ↦ ?_) (ENNReal.ofReal_lt_top (r := ∑' k : ℤ, G k))
  have hu_pos : 0 < u := zero_lt_one.trans_le hu.1
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu.1
  have hlog1 : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
  rw [expAbsMomentAt_def, ENNReal.ofReal_tsum_of_nonneg hG_nonneg hG_sum]
  refine tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_
  by_cases hkS : k ∈ S₀
  · have hle1 : |(k : ℝ) - Real.log u| ≤ 1 := by
      rcases Finset.mem_insert.mp hkS with rfl | hk1
      · simp only [Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg hlog0]; exact hlog1.le
      · rw [Finset.mem_singleton.mp hk1, Int.cast_one, abs_of_pos (by linarith)]; linarith
    have hrpow1 : |(k : ℝ) - Real.log u| ^ ν ≤ 1 := Real.rpow_le_one (abs_nonneg _) hle1 hν0
    have hprod : |mellinJacksonKernel γ β (Real.exp (-k) * u)| *
        |(k : ℝ) - Real.log u| ^ ν ≤ d :=
      (mul_le_mul (abs_mellinJacksonKernel_le γ β _) hrpow1 (by positivity) hd_nonneg).trans_eq
        (mul_one d)
    have h12 : 0 ≤ g₁ k + g₂ k := by dsimp [g₁, g₂, C]; positivity
    dsimp [G, g₀]; simp only [hkS, ↓reduceIte]; linarith
  · have hk01 : k ≠ 0 ∧ k ≠ 1 := by simpa [S₀] using hkS
    have harg_pos : 0 < Real.exp (-k) * u := mul_pos (Real.exp_pos _) hu_pos
    have hlog_arg : Real.log (Real.exp (-k) * u) = Real.log u - (k : ℝ) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hu_pos.ne', Real.log_exp]; ring
    have hdist_ge1 : 1 ≤ |(k : ℝ) - Real.log u| := by
      rcases (show k ≤ -1 ∨ 2 ≤ k by omega) with hneg | hge2
      · have hk_cast : (k : ℝ) ≤ -1 := by exact_mod_cast hneg
        rw [abs_of_neg (by linarith)]; linarith
      · have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge2
        rw [abs_of_pos (by linarith)]; linarith
    have hdist_pos : 0 < |(k : ℝ) - Real.log u| := zero_lt_one.trans_le hdist_ge1
    have hquot_ne : (Real.log u - (k : ℝ)) / a ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr fun h ↦ by rw [h, sub_self, abs_zero] at hdist_pos; linarith)
        ha_pos.ne'
    have hsinc_pow :
        (Real.sinc ((Real.log u - (k : ℝ)) / a)) ^ (2 * β) ≤
          a ^ (2 * β) * |(k : ℝ) - Real.log u| ^ (-(2 * β : ℝ)) := by
      rw [← abs_of_nonneg (sinc_even_pow_nonneg β _), abs_pow]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_inv_abs hquot_ne) (2 * β)
      have h2 : (|(Real.log u - (k : ℝ)) / a|⁻¹) ^ (2 * β) =
          a ^ (2 * β) * |(k : ℝ) - Real.log u| ^ (-(2 * β : ℝ)) := by
        rw [abs_div, abs_of_pos ha_pos, abs_sub_comm, inv_div, div_pow, div_eq_mul_inv,
          ← Real.rpow_natCast |(k : ℝ) - Real.log u| (2 * β),
          ← Real.rpow_neg (abs_nonneg _), Nat.cast_mul, Nat.cast_ofNat]
      exact h1.trans_eq h2
    have hterm_tail :
        |mellinJacksonKernel γ β (Real.exp (-k) * u)| * |(k : ℝ) - Real.log u| ^ ν ≤
          C * |(k : ℝ) - Real.log u| ^ (-q) := by
      rw [abs_of_nonneg (mellinJacksonKernel_nonneg γ β _),
        mellinJacksonKernel_of_pos γ β harg_pos, hlog_arg]
      change d * (Real.sinc ((Real.log u - (k : ℝ)) / a)) ^ (2 * β) *
        |(k : ℝ) - Real.log u| ^ ν ≤ _
      calc
        d * (Real.sinc ((Real.log u - (k : ℝ)) / a)) ^ (2 * β) * |(k : ℝ) - Real.log u| ^ ν
            ≤ d * (a ^ (2 * β) * |(k : ℝ) - Real.log u| ^ (-(2 * β : ℝ))) *
                |(k : ℝ) - Real.log u| ^ ν :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsinc_pow hd_nonneg) (by positivity)
        _ = C * (|(k : ℝ) - Real.log u| ^ (-(2 * β : ℝ)) * |(k : ℝ) - Real.log u| ^ ν) := by
          dsimp [C]; ring
        _ = C * |(k : ℝ) - Real.log u| ^ (-q) := by
          rw [← Real.rpow_add hdist_pos]; congr 2; dsimp [q]; ring
    rcases (show k ≤ -1 ∨ 2 ≤ k by omega) with hneg | hge2
    · have hk_cast : (k : ℝ) ≤ -1 := by exact_mod_cast hneg
      have hpos_k : 0 < |(k : ℝ)| := by rw [abs_of_neg (by linarith)]; linarith
      have hdom : |(k : ℝ)| ≤ |(k : ℝ) - Real.log u| := by
        rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      have hrpow_le := Real.rpow_le_rpow_of_nonpos hpos_k hdom (by linarith : -q ≤ 0)
      have hC_le : C * |(k : ℝ) - Real.log u| ^ (-q) ≤ g₁ k :=
        mul_le_mul_of_nonneg_left hrpow_le (by dsimp [C]; positivity)
      have h2 : 0 ≤ g₂ k := by dsimp [g₂, C]; positivity
      dsimp [G]; linarith [hg₀_nonneg k]
    · have hk_cast : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge2
      have hpos_k1 : 0 < |((k - 1 : ℤ) : ℝ)| := by
        push_cast; rw [abs_of_pos (by linarith)]; linarith
      have hdom : |((k - 1 : ℤ) : ℝ)| ≤ |(k : ℝ) - Real.log u| := by
        push_cast; rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
      have hrpow_le := Real.rpow_le_rpow_of_nonpos hpos_k1 hdom (by linarith : -q ≤ 0)
      have hC_le : C * |(k : ℝ) - Real.log u| ^ (-q) ≤ g₂ k :=
        mul_le_mul_of_nonneg_left hrpow_le (by dsimp [C]; positivity)
      have h1 : 0 ≤ g₁ k := by dsimp [g₁, C]; positivity
      dsimp [G]; linarith [hg₀_nonneg k]

/-- Existence of a positive order $\nu > 0$ with finite uniform absolute moment
$M_\nu(J_{\gamma,\beta}) < \infty$ for $\beta \ge 1$ and $\gamma \ge 1$. -/
theorem exists_expAbsMoment_mellinJacksonKernel_lt_top {γ : ℝ} {β : ℕ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    ∃ ν > (0 : ℝ), expAbsMoment ν (mellinJacksonKernel γ β) < ⊤ := by
  have hβ_cast : (1 : ℝ) ≤ (β : ℝ) := Nat.one_le_cast.mpr hβ
  exact ⟨1 / 2, by norm_num,
    expAbsMoment_mellinJacksonKernel_lt_top hβ hγ (by norm_num) (by linarith)⟩

/-! ### B-spline Fourier transform, Mellin band-limitedness, and partition of unity -/

private noncomputable def jacksonSplineScale (γ : ℝ) (β : ℕ) : ℝ :=
  jacksonScale γ β * Real.pi

private theorem jacksonSplineScale_pos {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    0 < jacksonSplineScale γ β :=
  mul_pos (jacksonScale_pos hβ hγ) Real.pi_pos

private theorem mellin_mellinBSpline_eq_integral_real (n : ℕ) (t : ℝ) :
    mellin (fun x : ℝ ↦ (mellinBSpline n x : ℂ)) ((t : ℂ) * Complex.I) =
      ∫ u : ℝ, (centralBSpline n u : ℂ) * Complex.exp ((t : ℂ) * Complex.I * (u : ℂ)) := by
  let s : ℂ := (t : ℂ) * Complex.I
  rw [mellin, ← MeasureTheory.integral_comp_exp]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hlog : Complex.log (Real.exp u : ℂ) = (u : ℂ) := by
    rw [← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
  rw [mellinBSpline_exp,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'), hlog,
    Complex.real_smul, Complex.ofReal_exp, smul_eq_mul, ← mul_assoc, ← Complex.exp_add,
    show (u : ℂ) + (u : ℂ) * (s - 1) = s * (u : ℂ) by ring, mul_comm]

private theorem integrable_centralBSpline_complex {n : ℕ} (hn : 2 ≤ n) :
    Integrable (fun u : ℝ ↦ (centralBSpline n u : ℂ)) volume := by
  let K : Set ℝ := Icc (-(n : ℝ) / 2) ((n : ℝ) / 2)
  have hcont : Continuous (fun u : ℝ ↦ (centralBSpline n u : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_centralBSpline hn)
  have hsupp : Function.support (fun u : ℝ ↦ (centralBSpline n u : ℂ)) ⊆ K := by
    intro u hu
    have hu' : centralBSpline n u ≠ 0 := fun h ↦ hu (by simp [h])
    have habs : |u| ≤ (n : ℝ) / 2 := by
      by_contra! hgt; exact hu' (centralBSpline_eq_zero_of_abs_gt (by omega) hgt)
    obtain ⟨h1, h2⟩ := abs_le.mp habs
    exact ⟨by linarith, h2⟩
  exact hcont.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      (closure_minimal hsupp isClosed_Icc))

private theorem fourierInv_rescaled_centralBSpline {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    𝓕⁻ (fun y : ℝ ↦ (jacksonSplineScale γ β : ℂ) *
        (centralBSpline (2 * β) (jacksonSplineScale γ β * y) : ℂ)) =
      fun s : ℝ ↦ ((Real.sinc (s / jacksonScale γ β)) ^ (2 * β) : ℂ) := by
  let a : ℝ := jacksonScale γ β
  let L : ℝ := jacksonSplineScale γ β
  have ha_pos : 0 < a := jacksonScale_pos hβ hγ
  have hL_pos : 0 < L := jacksonSplineScale_pos hβ hγ
  let ψ : ℝ → ℂ := fun y ↦ (L : ℂ) * (centralBSpline (2 * β) (L * y) : ℂ)
  let φ : ℝ → ℂ := fun s ↦ ((Real.sinc (s / a)) ^ (2 * β) : ℂ)
  have hψ_int : Integrable ψ volume :=
    ((integrable_centralBSpline_complex (by omega : 2 ≤ 2 * β)).comp_mul_left' hL_pos.ne').const_mul
      (L : ℂ)
  have hcont_lhs : Continuous (𝓕⁻ ψ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (Continuous.neg (innerSL ℝ).continuous₂) hψ_int
  have hcont_rhs : Continuous φ := by dsimp [φ]; fun_prop
  refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hcont_lhs hcont_rhs fun s hs ↦ ?_
  have hs_ne : s ≠ 0 := mem_compl_singleton_iff.mp hs
  let t : ℝ := 2 * s / a
  have ht_ne : t ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hs_ne) ha_pos.ne'
  rw [Real.fourierInv_eq']
  have hrew : (fun y : ℝ ↦ Complex.exp (↑(2 * Real.pi * inner ℝ y s) * Complex.I) • ψ y) =
      fun y : ℝ ↦ (L : ℂ) *
        ((centralBSpline (2 * β) (L * y) : ℂ) *
          Complex.exp ((t : ℂ) * Complex.I * ((L * y : ℝ) : ℂ))) := by
    ext y; dsimp [ψ]; simp only [conj_trivial]
    have hreal : 2 * Real.pi * (s * y) = t * (L * y) := by
      dsimp [t, L, jacksonSplineScale]; field_simp [ha_pos.ne']; rfl
    have hexp_arg : (↑(2 * Real.pi * (s * y)) : ℂ) * Complex.I =
        (t : ℂ) * Complex.I * ((L * y : ℝ) : ℂ) := by rw [hreal]; push_cast; ring
    rw [hexp_arg]; ring
  rw [integral_congr_ae (Eventually.of_forall (congrFun hrew)), integral_const_mul,
    Measure.integral_comp_mul_left
      (fun u : ℝ ↦ (centralBSpline (2 * β) u : ℂ) * Complex.exp ((t : ℂ) * Complex.I * (u : ℂ))) L,
    abs_of_pos (inv_pos.mpr hL_pos), Complex.real_smul, Complex.ofReal_inv,
    ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL_pos.ne'), one_mul,
    ← mellin_mellinBSpline_eq_integral_real (2 * β) t,
    mellin_mellinBSpline (by omega : 1 ≤ 2 * β) ht_ne]
  have ht_half : (t : ℂ) / 2 = ((s / a : ℝ) : ℂ) := by dsimp [t]; push_cast; ring
  have hsa_ne : s / a ≠ 0 := div_ne_zero hs_ne ha_pos.ne'
  rw [ht_half, ← Complex.ofReal_sin, ← Complex.ofReal_div, ← Real.sinc_of_ne_zero hsa_ne,
    ← Complex.ofReal_pow]

private theorem fourier_sinc_div_even_pow {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) (y : ℝ) :
    𝓕 (fun s : ℝ ↦ ((Real.sinc (s / jacksonScale γ β)) ^ (2 * β) : ℂ)) y =
      (jacksonSplineScale γ β : ℂ) *
        (centralBSpline (2 * β) (jacksonSplineScale γ β * y) : ℂ) := by
  let a : ℝ := jacksonScale γ β
  let L : ℝ := jacksonSplineScale γ β
  have hL_pos : 0 < L := jacksonSplineScale_pos hβ hγ
  let ψ : ℝ → ℂ := fun z ↦ (L : ℂ) * (centralBSpline (2 * β) (L * z) : ℂ)
  let φ : ℝ → ℂ := fun s ↦ ((Real.sinc (s / a)) ^ (2 * β) : ℂ)
  have hψ_cont : Continuous ψ :=
    continuous_const.mul <| Complex.continuous_ofReal.comp <|
      (continuous_centralBSpline (by omega : 2 ≤ 2 * β)).comp (continuous_const.mul continuous_id)
  have hψ_int : Integrable ψ volume :=
    ((integrable_centralBSpline_complex (by omega : 2 ≤ 2 * β)).comp_mul_left' hL_pos.ne').const_mul
      (L : ℂ)
  have hφ_int : Integrable φ volume :=
    (integrable_sinc_div_even_pow hβ hγ).ofReal.congr (Eventually.of_forall fun s ↦ by simp [φ, a])
  have hinv_eq : 𝓕⁻ ψ = φ := fourierInv_rescaled_centralBSpline hβ hγ
  have h𝓕ψ_eq : 𝓕 ψ = φ := by
    ext s
    have hn := Real.fourierInv_eq_fourier_neg ψ (-s)
    rw [neg_neg, hinv_eq] at hn; rw [← hn]; dsimp [φ]; rw [neg_div, Real.sinc_neg]
  have hmain := hψ_cont.fourier_fourierInv_eq hψ_int (h𝓕ψ_eq ▸ hφ_int)
  rw [hinv_eq] at hmain
  exact congrFun hmain y

private theorem mellin_mellinJacksonWeighted_eq (c : ℝ) {γ : ℝ} {β : ℕ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) (t : ℝ) :
    mellin (fun y : ℝ ↦ (mellinJacksonWeighted c γ β y : ℂ)) ((c : ℂ) + (t : ℂ) * Complex.I) =
      (mellinJacksonConst γ β : ℂ) * (jacksonSplineScale γ β : ℂ) *
        (centralBSpline (2 * β) (-(γ * (β : ℝ) * Real.pi * t)) : ℂ) := by
  let a : ℝ := jacksonScale γ β
  let φ : ℝ → ℂ := fun s ↦ ((Real.sinc (s / a)) ^ (2 * β) : ℂ)
  let z : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  rw [mellin, ← MeasureTheory.integral_comp_exp]
  have hrew : (fun u : ℝ ↦ Real.exp u •
      ((Real.exp u : ℂ) ^ (z - 1) • (mellinJacksonWeighted c γ β (Real.exp u) : ℂ))) =
      fun u : ℝ ↦ (mellinJacksonConst γ β : ℂ) *
        (Complex.exp (↑(-2 * Real.pi * u * (-t / (2 * Real.pi))) * Complex.I) • φ u) := by
    ext u
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hlog : Complex.log (Real.exp u : ℂ) = (u : ℂ) := by
      rw [← Complex.ofReal_log hexp_pos.le, Real.log_exp]
    have hrpow : (Real.exp u) ^ (-c) = Real.exp (-c * u) := by
      rw [Real.rpow_def_of_pos hexp_pos, Real.log_exp, mul_comm]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'), hlog,
      mellinJacksonWeighted_of_pos c γ β hexp_pos, Real.log_exp, hrpow,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_pow]
    dsimp only [φ, a, jacksonScale]
    simp only [Complex.real_smul, Complex.ofReal_exp, smul_eq_mul]
    have harg : (u : ℂ) + (u : ℂ) * (z - 1) + ((-c * u : ℝ) : ℂ) =
        (↑(-2 * Real.pi * u * (-t / (2 * Real.pi))) : ℂ) * Complex.I := by
      dsimp [z]; push_cast; field_simp [Real.pi_ne_zero]; ring
    have hexp_prod :
        Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (z - 1)) * Complex.exp ((-c * u : ℝ) : ℂ) =
          Complex.exp ((↑(-2 * Real.pi * u * (-t / (2 * Real.pi))) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, harg]
    calc
      Complex.exp (u : ℂ) *
          (Complex.exp ((u : ℂ) * (z - 1)) *
            ((mellinJacksonConst γ β : ℂ) * Complex.exp ((-c * u : ℝ) : ℂ) *
              ((Real.sinc (u / (2 * γ * (β : ℝ) * Real.pi)) : ℂ) ^ (2 * β))))
        = (mellinJacksonConst γ β : ℂ) *
            ((Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (z - 1)) *
              Complex.exp ((-c * u : ℝ) : ℂ)) *
              ((Real.sinc (u / (2 * γ * (β : ℝ) * Real.pi)) : ℂ) ^ (2 * β))) := by ring
      _ = _ := by rw [hexp_prod]
  rw [integral_congr_ae (Eventually.of_forall (congrFun hrew)), integral_const_mul,
    ← Real.fourier_real_eq_integral_exp_smul φ (-t / (2 * Real.pi)),
    fourier_sinc_div_even_pow hβ hγ (-t / (2 * Real.pi))]
  have hscale : jacksonSplineScale γ β * (-t / (2 * Real.pi)) = -(γ * (β : ℝ) * Real.pi * t) := by
    dsimp [jacksonSplineScale, jacksonScale]; field_simp [Real.pi_ne_zero]
  rw [hscale, ← mul_assoc]

/-- At $s = c$, the Mellin transform of `mellinJacksonWeighted c γ β` equals $1$ (showing in
particular that `mellinJacksonWeighted c γ β` is nonzero). -/
theorem mellin_mellinJacksonWeighted_at_c (c : ℝ) {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    mellin (fun y : ℝ ↦ (mellinJacksonWeighted c γ β y : ℂ)) (c : ℂ) = 1 := by
  let a : ℝ := jacksonScale γ β
  let φ : ℝ → ℂ := fun s ↦ ((Real.sinc (s / a)) ^ (2 * β) : ℂ)
  have hf0 : 𝓕 φ 0 = (mellinJacksonInvConst γ β : ℂ) := by
    rw [Real.fourier_real_eq_integral_exp_smul, mellinJacksonInvConst_eq_integral_real,
      ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp [φ, a, jacksonScale])
  have hf0' := fourier_sinc_div_even_pow hβ hγ 0; rw [mul_zero] at hf0'
  have hm := mellin_mellinJacksonWeighted_eq c hβ hγ 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_zero, neg_zero] at hm
  rw [hm, mul_assoc, hf0'.symm.trans hf0, mellinJacksonConst_def, Complex.ofReal_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (mellinJacksonInvConst_pos hβ hγ).ne')]

/-- For $\beta \ge 1$, $\gamma \ge 1$, and any $c \in \mathbb{R}$, the weighted Mellin–Jackson
kernel is Mellin band-limited on $[-1/(\gamma\pi), 1/(\gamma\pi)]$ in $X_c$. -/
theorem isMellinBandLimited_mellinJacksonWeighted (c : ℝ) {γ : ℝ} {β : ℕ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    IsMellinBandLimited c (1 / (γ * Real.pi))
      (fun y : ℝ ↦ (mellinJacksonWeighted c γ β y : ℂ)) := by
  rw [isMellinBandLimited_iff]
  refine ⟨memMellinSpace_mellinJacksonWeighted c hβ hγ, fun t ht ↦ ?_⟩
  rw [mellin_mellinJacksonWeighted_eq c hβ hγ t]
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hβ_pos : (0 : ℝ) < β := Nat.cast_pos.mpr (by omega)
  have hgt1 : 1 < γ * Real.pi * |t| := by rwa [div_lt_iff₀' (mul_pos hγ_pos Real.pi_pos)] at ht
  have habs : ((2 * β : ℕ) : ℝ) / 2 < |-(γ * (β : ℝ) * Real.pi * t)| := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hγ_pos, abs_of_pos hβ_pos,
      abs_of_pos Real.pi_pos, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
    linarith [mul_lt_mul_of_pos_left hgt1 hβ_pos]
  rw [centralBSpline_eq_zero_of_abs_gt (by omega : 1 ≤ 2 * β) habs]; simp

/-- The unweighted Mellin–Jackson kernel is Mellin band-limited on
$[-1/(\gamma\pi), 1/(\gamma\pi)]$ in $X_0$. -/
theorem isMellinBandLimited_zero_mellinJacksonKernel {γ : ℝ} {β : ℕ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    IsMellinBandLimited 0 (1 / (γ * Real.pi)) (fun y : ℝ ↦ (mellinJacksonKernel γ β y : ℂ)) := by
  simpa [mellinJacksonWeighted_zero] using isMellinBandLimited_mellinJacksonWeighted 0 hβ hγ

/-- Exponential partition of unity for `mellinJacksonKernel`: for $\beta \ge 1$, $\gamma \ge 1$, and
every $u > 0$, $\sum_{k \in \mathbb{Z}} J_{\gamma,\beta}(e^{-k} u) = 1$. -/
theorem hasSum_mellinJacksonKernel {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    ∀ u > 0, HasSum (fun k : ℤ ↦ mellinJacksonKernel γ β (Real.exp (-k) * u)) 1 := by
  intro u hu
  let a : ℝ := jacksonScale γ β
  let L : ℝ := jacksonSplineScale γ β
  have ha_pos : 0 < a := jacksonScale_pos hβ hγ
  let φ : ℝ → ℂ := fun z ↦ ((Real.sinc (z / a)) ^ (2 * β) : ℂ)
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hβ_cast : (1 : ℝ) ≤ (β : ℝ) := Nat.one_le_cast.mpr hβ
  have hb : 1 < (2 * (β : ℝ)) := by linarith
  have hφ_bigO : φ =O[cocompact ℝ] fun z : ℝ ↦ |z| ^ (-(2 * (β : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (a ^ (2 * β)) ?_
    filter_upwards [(isCompact_Icc (a := (-1 : ℝ)) (b := 1)).compl_mem_cocompact] with z hz
    have hz_gt1 : 1 < |z| := by by_contra! hle; exact hz (abs_le.mp hle)
    have hz_ne : z ≠ 0 := fun h ↦ by rw [h, abs_zero] at hz_gt1; linarith
    have hza_ne : z / a ≠ 0 := div_ne_zero hz_ne ha_pos.ne'
    dsimp [φ]
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hz_gt1) _)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_inv_abs hza_ne) (2 * β)
    have h2 : (|z / a|⁻¹) ^ (2 * β) = a ^ (2 * β) * |z| ^ (-(2 * (β : ℝ))) := by
      rw [abs_div, abs_of_pos ha_pos, inv_div, div_pow, div_eq_mul_inv,
        ← Real.rpow_natCast |z| (2 * β), ← Real.rpow_neg (abs_nonneg z),
        Nat.cast_mul, Nat.cast_ofNat]
    exact h1.trans_eq h2
  have h𝓕φ_zero : ∀ m : ℤ, m ≠ 0 → 𝓕 φ m = 0 := by
    intro m hm
    rw [fourier_sinc_div_even_pow hβ hγ m]
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hβ_pos : (0 : ℝ) < β := Nat.cast_pos.mpr (by omega)
    have hL_gt : ((2 * β : ℕ) : ℝ) / 2 < |L * (m : ℝ)| := by
      dsimp [L, jacksonSplineScale, a, jacksonScale]
      have hL_pos : 0 < 2 * γ * (β : ℝ) * Real.pi * Real.pi := by positivity
      rw [abs_mul, abs_of_pos hL_pos, Nat.cast_mul, Nat.cast_ofNat,
        mul_div_cancel_left₀ _ two_ne_zero]
      have hπ2 : 4 ≤ Real.pi * Real.pi := by nlinarith
      have hγπ : 4 ≤ γ * (Real.pi * Real.pi) := by nlinarith
      have hm_prod : 4 ≤ (γ * (Real.pi * Real.pi)) * |(m : ℝ)| := by nlinarith
      nlinarith
    rw [centralBSpline_eq_zero_of_abs_gt (by omega : 1 ≤ 2 * β) hL_gt]; simp
  have h𝓕φ_sum : Summable (fun m : ℤ ↦ 𝓕 φ m) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ h𝓕φ_zero m (by simpa using hm)
  let x : ℝ := Real.log u
  have hpoisson := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hφ_cont hb hφ_bigO
    h𝓕φ_sum x
  have hrhs : (∑' m : ℤ, 𝓕 φ m * fourier m (x : UnitAddCircle)) =
      (mellinJacksonInvConst γ β : ℂ) := by
    rw [tsum_eq_single 0 (fun m hm ↦ by rw [h𝓕φ_zero m hm, zero_mul]), fourier_zero, mul_one,
      Real.fourier_real_eq_integral_exp_smul, mellinJacksonInvConst_eq_integral_real,
      ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp [φ, a, jacksonScale])
  rw [hrhs] at hpoisson
  have hM0 : expAbsMoment 0 (mellinJacksonKernel γ β) < ⊤ :=
    expAbsMoment_mellinJacksonKernel_lt_top hβ hγ le_rfl (by linarith)
  have hsum_real : Summable (fun k : ℤ ↦ mellinJacksonKernel γ β (Real.exp (-k) * u)) := by
    refine (summable_abs_mul_rpow_of_expAbsMoment_lt_top hM0 hu).congr fun k ↦ ?_
    rw [Real.rpow_zero, mul_one, abs_of_nonneg (mellinJacksonKernel_nonneg γ β _)]
  rw [hsum_real.hasSum_iff]
  have hterm : ∀ k : ℤ,
      (mellinJacksonKernel γ β (Real.exp (-k) * u) : ℂ) =
        (mellinJacksonConst γ β : ℂ) * φ (x + ↑((Equiv.neg ℤ) k)) := by
    intro k
    simp only [Equiv.neg_apply]
    have hexp : Real.exp (-k) * u = Real.exp (x + (-k : ℤ)) := by
      conv_lhs => rw [← Real.exp_log hu]
      rw [← Real.exp_add, Int.cast_neg]
      dsimp [x]; ring_nf
    rw [hexp, mellinJacksonKernel_exp, Complex.ofReal_mul, Complex.ofReal_pow]; rfl
  have htsum_complex :
      ((∑' k : ℤ, mellinJacksonKernel γ β (Real.exp (-k) * u) : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_tsum]
    simp_rw [hterm]
    rw [tsum_mul_left, (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ φ (x + (n : ℝ))), hpoisson,
      mellinJacksonConst_def, Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (mellinJacksonInvConst_pos hβ hγ).ne')]
  exact Complex.ofReal_injective htsum_complex

/-- Weighted $X_c$ partition of unity for `mellinJacksonWeighted`: for $\beta \ge 1$,
$\gamma \ge 1$, $c \in \mathbb{R}$, and every $u > 0$,
$\sum_{k \in \mathbb{Z}} (e^{-k} u)^c\, J_{c,\gamma,\beta}(e^{-k} u) = 1$. -/
theorem hasSum_rpow_mul_mellinJacksonWeighted (c : ℝ) {γ : ℝ} {β : ℕ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    ∀ u > 0, HasSum
      (fun k : ℤ ↦ (Real.exp (-k) * u) ^ c * mellinJacksonWeighted c γ β (Real.exp (-k) * u))
      1 := by
  intro u hu
  have heq :
      (fun k : ℤ ↦ (Real.exp (-k) * u) ^ c * mellinJacksonWeighted c γ β (Real.exp (-k) * u)) =
        fun k : ℤ ↦ mellinJacksonKernel γ β (Real.exp (-k) * u) := by
    ext k
    have hpos : 0 < Real.exp (-k) * u := mul_pos (Real.exp_pos _) hu
    rw [mellinJacksonWeighted_eq_rpow_mul_mellinJacksonKernel c γ β hpos, ← mul_assoc,
      ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [heq]
  exact hasSum_mellinJacksonKernel hβ hγ u hu

/-! ### Non-vanishing on $(1, e)$, evaluation of $\psi^\pm(1)$, and jump convergence -/

/-- Strict positivity of `mellinJacksonKernel γ β` on $(1, e)$ for $\beta \ge 1$ and $\gamma \ge 1$.
-/
theorem mellinJacksonKernel_pos_of_mem_Ioo {γ u : ℝ} {β : ℕ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) (hu : u ∈ Ioo (1 : ℝ) (Real.exp 1)) :
    0 < mellinJacksonKernel γ β u := by
  have hu_pos : 0 < u := zero_lt_one.trans hu.1
  have hlog_pos : 0 < Real.log u := Real.log_pos hu.1
  have hlog_lt1 : Real.log u < 1 := (Real.log_lt_iff_lt_exp hu_pos).mpr hu.2
  have ha_pos : 0 < jacksonScale γ β := jacksonScale_pos hβ hγ
  have hβ_ge1 : (1 : ℝ) ≤ β := Nat.one_le_cast.mpr hβ
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have habs_lt : |Real.log u / (2 * γ * (β : ℝ) * Real.pi)| < Real.pi := by
    change |Real.log u / jacksonScale γ β| < Real.pi
    rw [abs_of_pos (div_pos hlog_pos ha_pos), div_lt_iff₀ ha_pos]
    dsimp [jacksonScale]
    have hγβ : 1 ≤ γ * (β : ℝ) := by nlinarith
    have hπ2 : 4 ≤ Real.pi * Real.pi := by nlinarith
    nlinarith
  rw [mellinJacksonKernel_of_pos γ β hu_pos]
  exact mul_pos (mellinJacksonConst_pos hβ hγ) (pow_pos (Real.sinc_pos habs_lt) (2 * β))

/-- Non-vanishing of `mellinJacksonKernel γ β` at every point of $(1, e)$ for $\beta \ge 1$ and
$\gamma \ge 1$. -/
theorem mellinJacksonKernel_ne_zero_of_mem_Ioo {γ u : ℝ} {β : ℕ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) (hu : u ∈ Ioo (1 : ℝ) (Real.exp 1)) :
    mellinJacksonKernel γ β u ≠ 0 :=
  (mellinJacksonKernel_pos_of_mem_Ioo hβ hγ hu).ne'

private theorem summable_mellinJacksonKernel_mul_exp {γ : ℝ} {β : ℕ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) {u : ℝ} (hu : 0 < u) :
    Summable (fun k : ℤ ↦ mellinJacksonKernel γ β (Real.exp (-k) * u)) :=
  (hasSum_mellinJacksonKernel hβ hγ u hu).summable

private theorem summable_ite_mellinJacksonKernel {γ : ℝ} {β : ℕ}
    (hβ : 1 ≤ β) (hγ : 1 ≤ γ) {u : ℝ} (hu : 0 < u) (P : ℤ → Prop) [DecidablePred P] :
    Summable (fun k : ℤ ↦ if P k then mellinJacksonKernel γ β (u * Real.exp (-k)) else 0) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ by split_ifs; exacts [mellinJacksonKernel_nonneg γ β _, le_rfl])
    (fun k ↦ ?_) (summable_mellinJacksonKernel_mul_exp hβ hγ hu)
  rw [mul_comm u]; split_ifs; exacts [le_rfl, mellinJacksonKernel_nonneg γ β _]

private theorem psiPlus_one_add_const_add_psiMinus_one_mellinJacksonKernel
    {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    psiPlus (mellinJacksonKernel γ β) 1 + mellinJacksonConst γ β +
      psiMinus (mellinJacksonKernel γ β) 1 = 1 := by
  let χ := mellinJacksonKernel γ β
  have hs_lt := summable_ite_mellinJacksonKernel hβ hγ zero_lt_one
    (fun k : ℤ ↦ (k : ℝ) < Real.log 1)
  have hs_eq := summable_ite_mellinJacksonKernel hβ hγ zero_lt_one (fun k : ℤ ↦ k = 0)
  have hs_gt := summable_ite_mellinJacksonKernel hβ hγ zero_lt_one
    (fun k : ℤ ↦ Real.log 1 < (k : ℝ))
  have hchi1 : mellinJacksonConst γ β =
      ∑' k : ℤ, if k = 0 then χ (1 * Real.exp (-k)) else 0 := by rw [tsum_ite_eq]; simp [χ]
  rw [psiPlus_eq_tsum_ite, psiMinus_eq_tsum_ite, hchi1, ← hs_lt.tsum_add hs_eq,
    ← (hs_lt.add hs_eq).tsum_add hs_gt]
  have htsum : (∑' k : ℤ,
      ((if (k : ℝ) < Real.log 1 then χ (1 * Real.exp (-k)) else 0) +
        (if k = 0 then χ (1 * Real.exp (-k)) else 0) +
        (if Real.log 1 < (k : ℝ) then χ (1 * Real.exp (-k)) else 0))) =
      ∑' k : ℤ, χ (Real.exp (-k) * 1) := by
    congr 1; ext k; rw [Real.log_one, one_mul, mul_one]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hk' : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hk
      simp [hk', hk'.not_gt, hk.ne]
    · simp
    · have hk' : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr hk
      simp [hk', hk'.not_gt, hk.ne']
  rw [htsum]; exact (hasSum_mellinJacksonKernel hβ hγ 1 zero_lt_one).tsum_eq

private theorem psiPlus_mellinJacksonKernel_one_eq_psiMinus (γ : ℝ) (β : ℕ) :
    psiPlus (mellinJacksonKernel γ β) 1 = psiMinus (mellinJacksonKernel γ β) 1 := by
  rw [psiPlus_eq_tsum_ite, psiMinus_eq_tsum_ite, ← (Equiv.neg ℤ).tsum_eq]
  congr 1; ext k
  simp only [Equiv.neg_apply, Real.log_one, one_mul, Int.cast_neg, neg_neg]
  have hiff : -(k : ℝ) < 0 ↔ 0 < (k : ℝ) := neg_lt_zero
  have hinv : mellinJacksonKernel γ β (Real.exp (k : ℝ)) =
      mellinJacksonKernel γ β (Real.exp (-(k : ℝ))) := by
    rw [← mellinJacksonKernel_inv γ β (Real.exp (k : ℝ)), ← Real.exp_neg]
  by_cases hk : 0 < (k : ℝ)
  · simp [hk, hiff.mpr hk, hinv]
  · simp [hk, mt hiff.mp hk]

/-- Explicit value $\psi_{J_{\gamma,\beta}}^-(1) = (1 - d_{\gamma,\beta}) / 2$ for $\beta \ge 1$
and $\gamma \ge 1$. -/
theorem psiMinus_mellinJacksonKernel_one {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    psiMinus (mellinJacksonKernel γ β) 1 = (1 - mellinJacksonConst γ β) / 2 := by
  have hsum := psiPlus_one_add_const_add_psiMinus_one_mellinJacksonKernel hβ hγ
  have heq := psiPlus_mellinJacksonKernel_one_eq_psiMinus γ β
  linarith

/-- Explicit value $\psi_{J_{\gamma,\beta}}^+(1) = (1 - d_{\gamma,\beta}) / 2$ for $\beta \ge 1$
and $\gamma \ge 1$. -/
theorem psiPlus_mellinJacksonKernel_one {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    psiPlus (mellinJacksonKernel γ β) 1 = (1 - mellinJacksonConst γ β) / 2 := by
  rw [psiPlus_mellinJacksonKernel_one_eq_psiMinus, psiMinus_mellinJacksonKernel_one hβ hγ]

private theorem summable_kantorovich_mellinJacksonKernel_term
    {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) {f : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
    Summable (fun k : ℤ ↦ mellinJacksonKernel γ β (Real.exp (-k) * x ^ w) *
      (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), f (Real.exp u))) := by
  refine Summable.of_norm_bounded
    ((summable_mellinJacksonKernel_mul_exp hβ hγ (Real.rpow_pos_of_pos hx w)).mul_right
      (supNormPos f)) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mellinJacksonKernel_nonneg γ β _)]
  exact mul_le_mul_of_nonneg_left (abs_mul_intervalIntegral_comp_exp_le hf hw k)
    (mellinJacksonKernel_nonneg γ β _)

private theorem kantorovichExpSeries_mellinJacksonKernel_sub_const
    {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) {f : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) (c : ℝ) {w x : ℝ} (hw : 0 < w) (hx : 0 < x) :
    kantorovichExpSeries (mellinJacksonKernel γ β) w f x - c =
      kantorovichExpSeries (mellinJacksonKernel γ β) w (f - fun _ ↦ c) x := by
  have hxw : 0 < x ^ w := Real.rpow_pos_of_pos hx w
  have hc_int : ∀ k : ℤ, w * (∫ _ in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), c) = c := fun k ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ by rw [add_div, add_sub_cancel_left, one_div],
      ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  have hc_sum : Summable (fun k : ℤ ↦ mellinJacksonKernel γ β (Real.exp (-k) * x ^ w) * c) :=
    (summable_mellinJacksonKernel_mul_exp hβ hγ hxw).mul_right c
  have hc_tsum :
      (∑' k : ℤ, mellinJacksonKernel γ β (Real.exp (-k) * x ^ w) * c) = c := by
    rw [tsum_mul_right, (hasSum_mellinJacksonKernel hβ hγ (x ^ w) hxw).tsum_eq, one_mul]
  rw [kantorovichExpSeries_def, kantorovichExpSeries_def]
  conv_lhs => rw [← hc_tsum]
  rw [← (summable_kantorovich_mellinJacksonKernel_term hβ hγ hf hw hx).tsum_sub hc_sum]
  congr 1; ext k; simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (intervalIntegrable_comp_exp hf _ _)
    (intervalIntegrable_comp_exp (isBoundedMeasurableSignal_const c) _ _),
    mul_sub, mul_sub, hc_int k]

/-- Pointwise convergence $(I_w^{J_{\gamma,\beta}} f)(t) \to f(t)$ as $w \to \infty$ at any point
$t > 0$ where a bounded measurable signal $f$ is continuous within $(0, \infty)$. -/
theorem tendsto_kantorovichExpSeries_mellinJacksonKernel_of_continuousWithinAt
    {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) {f : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousWithinAt f (Ioi 0) t) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries (mellinJacksonKernel γ β) w f t) atTop
      (𝓝 (f t)) := by
  let χ := mellinJacksonKernel γ β
  have hβ_cast : (1 : ℝ) ≤ (β : ℝ) := Nat.one_le_cast.mpr hβ
  have hν_lt : expAbsMoment (1 / 2 : ℝ) χ < ⊤ :=
    expAbsMoment_mellinJacksonKernel_lt_top hβ hγ (by norm_num) (by linarith)
  let Mν : ℝ := (expAbsMoment (1 / 2 : ℝ) χ).toReal
  let Fsup : ℝ := supNormPos f
  have hMν_nonneg : 0 ≤ Mν := ENNReal.toReal_nonneg
  have hF_nonneg : 0 ≤ Fsup := supNormPos_nonneg (isBoundedMeasurableSignal_iff.mp hf).2
  have hcomp_cont : ContinuousAt (fun u : ℝ ↦ f (Real.exp u)) (Real.log t) := by
    rw [← continuousWithinAt_univ]
    have h1 : ContinuousWithinAt f (Ioi 0) (Real.exp (Real.log t)) := by rwa [Real.exp_log ht]
    exact h1.comp Real.continuous_exp.continuousWithinAt (fun u _ ↦ Real.exp_pos u)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε₁ : ℝ := ε / 4
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcomp_cont ε₁ hε₁_pos
  have h_decay :
      Tendsto (fun w : ℝ ↦ (2 * Fsup * Mν) * ((w * (δ / 2)) ^ (1 / 2 : ℝ))⁻¹) atTop (𝓝 0) := by
    have hlin : Tendsto (fun w : ℝ ↦ w * (δ / 2)) atTop atTop :=
      Filter.Tendsto.atTop_mul_const (half_pos hδ_pos) tendsto_id
    have hrpow : Tendsto (fun w : ℝ ↦ (w * (δ / 2)) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlin
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hrpow)
  obtain ⟨W₁, hW₁⟩ := Metric.tendsto_atTop.mp h_decay (ε / 2) (half_pos hε)
  refine ⟨max (2 / δ + 1) W₁, fun w hw ↦ ?_⟩
  have hw_gt : 2 / δ < w := by linarith [le_max_left (2 / δ + 1) W₁]
  have hw_pos : 0 < w := lt_trans (div_pos zero_lt_two hδ_pos) hw_gt
  have htw_pos : 0 < t ^ w := Real.rpow_pos_of_pos ht w
  have hinv_w : w⁻¹ < δ / 2 := by
    rw [inv_lt_comm₀ hw_pos (half_pos hδ_pos)]
    linarith [show 2 / δ = (δ / 2)⁻¹ by field_simp]
  rw [Real.dist_eq, kantorovichExpSeries_mellinJacksonKernel_sub_const hβ hγ hf (f t) hw_pos ht]
  let g : ℝ → ℝ := f - fun _ ↦ f t
  have hg : IsBoundedMeasurableSignal g := hf.sub (isBoundedMeasurableSignal_const (f t))
  have hg_sum := summable_kantorovich_mellinJacksonKernel_term hβ hγ hg hw_pos ht
  let c_tail : ℝ := (2 * Fsup) * ((w * (δ / 2)) ^ (1 / 2 : ℝ))⁻¹
  have hc_tail_nonneg : 0 ≤ c_tail := by dsimp [c_tail]; positivity
  have hdom_near : Summable (fun k : ℤ ↦ ε₁ * χ (Real.exp (-k) * t ^ w)) :=
    (summable_mellinJacksonKernel_mul_exp hβ hγ htw_pos).mul_left ε₁
  have hdom_far : Summable (fun k : ℤ ↦
      c_tail * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ (1 / 2 : ℝ))) :=
    (summable_abs_mul_rpow_of_expAbsMoment_lt_top hν_lt htw_pos).mul_left c_tail
  have hterm : ∀ k : ℤ,
      ‖χ (Real.exp (-k) * t ^ w) *
        (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u))‖ ≤
      ε₁ * χ (Real.exp (-k) * t ^ w) +
        c_tail * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ (1 / 2 : ℝ)) := by
    intro k
    have hχ_nonneg : 0 ≤ χ (Real.exp (-k) * t ^ w) := mellinJacksonKernel_nonneg γ β _
    have hfar_nonneg : 0 ≤
        c_tail * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ (1 / 2 : ℝ)) :=
      mul_nonneg hc_tail_nonneg (by positivity)
    have hnear_nonneg : 0 ≤ ε₁ * χ (Real.exp (-k) * t ^ w) := mul_nonneg hε₁_pos.le hχ_nonneg
    conv_lhs => rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ_nonneg]
    by_cases hk : |(k : ℝ) - w * Real.log t| < w * (δ / 2)
    · have hk_div : |(k : ℝ) / w - Real.log t| < δ / 2 := by
        have hdiv : (k : ℝ) / w - Real.log t = ((k : ℝ) - w * Real.log t) / w := by
          field_simp [hw_pos.ne']
        rw [hdiv, abs_div, abs_of_pos hw_pos, div_lt_iff₀ hw_pos]
        simpa [mul_comm] using hk
      have hint_le : |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)| ≤ ε₁ := by
        have hlen : |((k : ℝ) + 1) / w - (k : ℝ) / w| = w⁻¹ := by
          rw [show ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ by
            rw [add_div, add_sub_cancel_left, one_div], abs_of_pos (inv_pos.mpr hw_pos)]
        rw [abs_mul, abs_of_pos hw_pos]
        calc
          w * |∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)|
              ≤ w * (ε₁ * |((k : ℝ) + 1) / w - (k : ℝ) / w|) := by
            refine mul_le_mul_of_nonneg_left ?_ hw_pos.le
            rw [← Real.norm_eq_abs]
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
            have hle : (k : ℝ) / w ≤ ((k : ℝ) + 1) / w :=
              div_le_div_of_nonneg_right (by linarith) hw_pos.le
            rw [uIoc_of_le hle] at hu
            have hu_dist : |u - (k : ℝ) / w| ≤ w⁻¹ := by
              rw [abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
              have : ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ := by
                rw [add_div, add_sub_cancel_left, one_div]
              linarith [hu.2]
            have hu_log : |u - Real.log t| < δ := by
              calc
                |u - Real.log t| = |(u - (k : ℝ) / w) + ((k : ℝ) / w - Real.log t)| := by ring_nf
                _ ≤ |u - (k : ℝ) / w| + |(k : ℝ) / w - Real.log t| := abs_add_le _ _
                _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt (hu_dist.trans hinv_w.le) hk_div
                _ = δ := add_halves δ
            have hfu := hδ hu_log
            rw [Real.dist_eq, Real.exp_log ht] at hfu; simpa [g] using hfu.le
          _ = ε₁ := by rw [hlen, mul_comm ε₁, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
      have hnear : χ (Real.exp (-k) * t ^ w) *
          |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)| ≤
          ε₁ * χ (Real.exp (-k) * t ^ w) := by
        rw [mul_comm ε₁]; exact mul_le_mul_of_nonneg_left hint_le hχ_nonneg
      exact hnear.trans (le_add_of_nonneg_right hfar_nonneg)
    · push Not at hk
      have hfb : IsBoundedOnPos f := (isBoundedMeasurableSignal_iff.mp hf).2
      have hg_sup : supNormPos g ≤ 2 * Fsup := by
        have h1 := supNormPos_sub_le hfb (isBoundedOnPos_const (f t))
        simp only [supNormPos_const] at h1; linarith [abs_le_supNormPos hfb ht]
      have hint_le :
          |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)| ≤ 2 * Fsup :=
        (abs_mul_intervalIntegral_comp_exp_le hg hw_pos k).trans hg_sup
      have hrpow_le : (w * (δ / 2)) ^ (1 / 2 : ℝ) ≤
          |(k : ℝ) - Real.log (t ^ w)| ^ (1 / 2 : ℝ) := by
        rw [Real.log_rpow ht]; exact Real.rpow_le_rpow (by positivity) hk (by norm_num)
      have hwδ_pos : 0 < (w * (δ / 2)) ^ (1 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (by positivity) (1 / 2 : ℝ)
      have h1_le : 1 ≤ ((w * (δ / 2)) ^ (1 / 2 : ℝ))⁻¹ *
          |(k : ℝ) - Real.log (t ^ w)| ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [← inv_mul_cancel₀ hwδ_pos.ne']
        exact mul_le_mul_of_nonneg_left hrpow_le (inv_nonneg.mpr hwδ_pos.le)
      have hbound_far :
          χ (Real.exp (-k) * t ^ w) *
            |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)| ≤
          c_tail * (|χ (Real.exp (-k) * t ^ w)| * |(k : ℝ) - Real.log (t ^ w)| ^ (1 / 2 : ℝ)) := by
        rw [abs_of_nonneg hχ_nonneg]
        calc
          χ (Real.exp (-k) * t ^ w) *
              |w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u)|
              ≤ (2 * Fsup * χ (Real.exp (-k) * t ^ w)) * 1 := by
            linarith [mul_le_mul_of_nonneg_left hint_le hχ_nonneg]
          _ ≤ (2 * Fsup * χ (Real.exp (-k) * t ^ w)) *
                (((w * (δ / 2)) ^ (1 / 2 : ℝ))⁻¹ * |(k : ℝ) - Real.log (t ^ w)| ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = c_tail * (χ (Real.exp (-k) * t ^ w) *
                |(k : ℝ) - Real.log (t ^ w)| ^ (1 / 2 : ℝ)) := by dsimp [c_tail]; ring
      exact hbound_far.trans (le_add_of_nonneg_left hnear_nonneg)
  have hsum_bound :
      |kantorovichExpSeries χ w g t| ≤
        ε₁ + (2 * Fsup * Mν) * ((w * (δ / 2)) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [kantorovichExpSeries_def]
    calc
      |∑' k : ℤ, χ (Real.exp (-k) * t ^ w) *
          (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u))|
          ≤ ∑' k : ℤ, ‖χ (Real.exp (-k) * t ^ w) *
              (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), g (Real.exp u))‖ :=
        norm_tsum_le_tsum_norm hg_sum.norm
      _ ≤ ∑' k : ℤ, (ε₁ * χ (Real.exp (-k) * t ^ w) +
            c_tail * (|χ (Real.exp (-k) * t ^ w)| *
              |(k : ℝ) - Real.log (t ^ w)| ^ (1 / 2 : ℝ))) :=
        hg_sum.norm.tsum_le_tsum hterm (hdom_near.add hdom_far)
      _ = ε₁ * (∑' k : ℤ, χ (Real.exp (-k) * t ^ w)) +
            c_tail * (∑' k : ℤ, |χ (Real.exp (-k) * t ^ w)| *
              |(k : ℝ) - Real.log (t ^ w)| ^ (1 / 2 : ℝ)) := by
        rw [hdom_near.tsum_add hdom_far, tsum_mul_left, tsum_mul_left]
      _ ≤ ε₁ * 1 + c_tail * Mν := by
        rw [(hasSum_mellinJacksonKernel hβ hγ (t ^ w) htw_pos).tsum_eq]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (tsum_abs_mul_rpow_le_toReal hν_lt htw_pos) hc_tail_nonneg)
      _ = ε₁ + (2 * Fsup * Mν) * ((w * (δ / 2)) ^ (1 / 2 : ℝ))⁻¹ := by dsimp [c_tail]; ring
  have hsecond_lt : (2 * Fsup * Mν) * ((w * (δ / 2)) ^ (1 / 2 : ℝ))⁻¹ < ε / 2 := by
    have hw1 := hW₁ w (le_trans (le_max_right _ _) hw)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hw1
  dsimp [ε₁] at hsum_bound; linarith

/-- Integer-log representation formula for $(I_w^{J_{\gamma,\beta}} f)(t)$ when
$w \log t \in \mathbb{Z}$ and $w > 0$. -/
theorem kantorovichExpSeries_mellinJacksonKernel_eq_of_int
    {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) {f : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) {t : ℝ} (ht : 0 < t)
    (hlim : HasOneSidedLimitsAt f t) {w : ℝ} (hw : 0 < w)
    (hint : ∃ m : ℤ, w * Real.log t = m) :
    kantorovichExpSeries (mellinJacksonKernel γ β) w f t =
      kantorovichExpSeries (mellinJacksonKernel γ β) w (jumpRemainder f t) t + leftLim f t +
        (mellinJacksonKernel γ β 1 + psiMinus (mellinJacksonKernel γ β) (t ^ w)) *
          (rightLim f t - leftLim f t) := by
  let χ := mellinJacksonKernel γ β
  obtain ⟨m, hm⟩ := hint
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := hasOneSidedLimitsAt_iff.mp hlim
  have hl_eq : leftLim f t = l := leftLim_eq_of_tendsto hl
  have hr_eq : rightLim f t = r := rightLim_eq_of_tendsto hr
  have hh : IsBoundedMeasurableSignal (jumpRemainder f t) :=
    isBoundedMeasurableSignal_jumpRemainder hf t
  have htw_pos : 0 < t ^ w := Real.rpow_pos_of_pos ht w
  have hlog_tw : Real.log (t ^ w) = (m : ℝ) := by rw [Real.log_rpow ht w, hm]
  have hsum_f := summable_kantorovich_mellinJacksonKernel_term hβ hγ hf hw ht
  have hsum_h := summable_kantorovich_mellinJacksonKernel_term hβ hγ hh hw ht
  have hright_int : ∀ k : ℤ, m ≤ k →
      w * (∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w),
          (f (Real.exp u) - jumpRemainder f t (Real.exp u))) = r := fun k hmk ↦ by
    have hkle : (k : ℝ) / w ≤ ((k : ℝ) + 1) / w := div_le_div_of_nonneg_right (by linarith) hw.le
    have ha : Real.log t ≤ (k : ℝ) / w := by rw [le_div_iff₀ hw, mul_comm, hm]; exact_mod_cast hmk
    have hcongr : (∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w),
          (f (Real.exp u) - jumpRemainder f t (Real.exp u))) =
        ∫ _ in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), r :=
      intervalIntegral.integral_congr_Ioo_of_le hkle fun u hu ↦ by
        rw [jumpRemainder_of_gt ((Real.exp_log ht).symm ▸ Real.exp_lt_exp.mpr (ha.trans_lt hu.1)),
          hr_eq]; ring
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul,
      show ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ by rw [add_div, add_sub_cancel_left, one_div]]
    field_simp [hw.ne']
  have hterm : ∀ k : ℤ,
      w * (∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w),
          (f (Real.exp u) - jumpRemainder f t (Real.exp u))) =
        l + (if k = m then r - l else 0) +
          (if Real.log (t ^ w) < (k : ℝ) then r - l else 0) := fun k ↦ by
    rcases lt_trichotomy k m with hkm | rfl | hmk
    · have hkle : (k : ℝ) / w ≤ ((k : ℝ) + 1) / w := div_le_div_of_nonneg_right (by linarith) hw.le
      have hb : ((k : ℝ) + 1) / w ≤ Real.log t := by
        rw [div_le_iff₀ hw, mul_comm, hm]; exact_mod_cast Int.add_one_le_iff.mpr hkm
      have hcongr : (∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w),
            (f (Real.exp u) - jumpRemainder f t (Real.exp u))) =
          ∫ _ in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), l :=
        intervalIntegral.integral_congr_Ioo_of_le hkle fun u hu ↦ by
          rw [jumpRemainder_of_lt ((Real.exp_log ht).symm ▸ Real.exp_lt_exp.mpr (hu.2.trans_le hb)),
            hl_eq]; ring
      have hng : ¬ Real.log (t ^ w) < (k : ℝ) := by rw [hlog_tw]; exact (Int.cast_lt.mpr hkm).not_gt
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul,
        show ((k : ℝ) + 1) / w - (k : ℝ) / w = w⁻¹ by rw [add_div, add_sub_cancel_left, one_div]]
      simp only [hkm.ne, ↓reduceIte, hng, add_zero]; field_simp [hw.ne']
    · rw [hright_int k le_rfl]; simp [hlog_tw]
    · rw [hright_int k hmk.le]; simp [hmk.ne', hlog_tw, Int.cast_lt.mpr hmk]
  have hdiff : kantorovichExpSeries χ w f t - kantorovichExpSeries χ w (jumpRemainder f t) t =
      l + χ (Real.exp (-m) * t ^ w) * (r - l) + psiMinus χ (t ^ w) * (r - l) := by
    rw [kantorovichExpSeries_def, kantorovichExpSeries_def, ← hsum_f.tsum_sub hsum_h]
    have hrew : (fun k : ℤ ↦ χ (Real.exp (-k) * t ^ w) *
          (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), f (Real.exp u)) -
        χ (Real.exp (-k) * t ^ w) *
          (w * ∫ u in ((k : ℝ) / w)..(((k : ℝ) + 1) / w), jumpRemainder f t (Real.exp u))) =
        fun k : ℤ ↦ χ (Real.exp (-k) * t ^ w) * l +
          (if k = m then χ (Real.exp (-k) * t ^ w) * (r - l) else 0) +
          (if Real.log (t ^ w) < (k : ℝ) then χ (t ^ w * Real.exp (-k)) else 0) * (r - l) := by
      ext k
      rw [← mul_sub, ← mul_sub, ← intervalIntegral.integral_sub
        (intervalIntegrable_comp_exp hf _ _) (intervalIntegrable_comp_exp hh _ _), hterm k,
        mul_comm (t ^ w)]
      split_ifs <;> ring
    have hs1 : Summable (fun k : ℤ ↦ χ (Real.exp (-k) * t ^ w) * l) :=
      (summable_mellinJacksonKernel_mul_exp hβ hγ htw_pos).mul_right l
    have hs2 : Summable (fun k : ℤ ↦ if k = m then χ (Real.exp (-k) * t ^ w) * (r - l) else 0) :=
      summable_of_ne_finset_zero (s := {m}) fun k hk ↦ by simp at hk; simp [hk]
    have hs3 : Summable (fun k : ℤ ↦
        (if Real.log (t ^ w) < (k : ℝ) then χ (t ^ w * Real.exp (-k)) else 0) * (r - l)) :=
      (summable_ite_mellinJacksonKernel hβ hγ htw_pos
        (fun k : ℤ ↦ Real.log (t ^ w) < (k : ℝ))).mul_right (r - l)
    rw [hrew, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_right,
      (hasSum_mellinJacksonKernel hβ hγ (t ^ w) htw_pos).tsum_eq, one_mul, tsum_ite_eq,
      tsum_mul_right, ← psiMinus_eq_tsum_ite]
  have hexp_m : Real.exp (-(m : ℝ)) * t ^ w = 1 := by
    rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t) w, hm, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero]
  rw [hexp_m] at hdiff; rw [hl_eq, hr_eq]; linarith

/-- Unconditional jump limit of $(I_w^{J_{\gamma,\beta}} f)(t)$ along `intLogFilter t` for any
$t > 0$ when both finite one-sided limits exist. -/
theorem tendsto_kantorovichExpSeries_mellinJacksonKernel_intLogFilter
    {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) {f : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) {t : ℝ} (ht : 0 < t)
    (hlim : HasOneSidedLimitsAt f t) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries (mellinJacksonKernel γ β) w f t) (intLogFilter t)
      (𝓝 ((mellinJacksonKernel γ β 1 + psiMinus (mellinJacksonKernel γ β) 1) * rightLim f t +
        (1 - psiMinus (mellinJacksonKernel γ β) 1 - mellinJacksonKernel γ β 1) * leftLim f t)) := by
  let χ := mellinJacksonKernel γ β
  have hle : intLogFilter t ≤ atTop := by rw [intLogFilter_def]; exact inf_le_left
  have hrem_zero : Tendsto (fun w : ℝ ↦ kantorovichExpSeries χ w (jumpRemainder f t) t)
      (intLogFilter t) (𝓝 0) := by
    have h0 := tendsto_kantorovichExpSeries_mellinJacksonKernel_of_continuousWithinAt hβ hγ
      (isBoundedMeasurableSignal_jumpRemainder hf t) ht
      (continuousAt_jumpRemainder hlim).continuousWithinAt
    rw [jumpRemainder_self] at h0
    exact h0.mono_left hle
  have hconst :
      (χ 1 + psiMinus χ 1) * rightLim f t + (1 - psiMinus χ 1 - χ 1) * leftLim f t =
        0 + (leftLim f t + (χ 1 + psiMinus χ 1) * (rightLim f t - leftLim f t)) := by ring
  rw [hconst]
  refine (hrem_zero.add_const _).congr' ?_
  have hw_pos : ∀ᶠ w in intLogFilter t, 0 < w :=
    Filter.Eventually.filter_mono hle (eventually_gt_atTop 0)
  have hw_int : ∀ᶠ w in intLogFilter t, ∃ m : ℤ, w * Real.log t = m := by
    rw [intLogFilter_def]; exact mem_inf_of_right (mem_principal_self _)
  filter_upwards [hw_pos, hw_int] with w hw ⟨m, hm⟩
  have htw : t ^ w = Real.exp m * 1 := by
    rw [Real.rpow_def_of_pos ht, mul_comm (Real.log t) w, hm, mul_one]
  rw [kantorovichExpSeries_mellinJacksonKernel_eq_of_int hβ hγ hf ht hlim hw ⟨m, hm⟩, htw,
    psiMinus_mul_exp_zpow χ zero_lt_one m, add_assoc]

/-- Explicit closed-form limit of $(I_w^{J_{\gamma,\beta}} f)(t)$ along `intLogFilter t`:
$\frac{1 + d_{\gamma,\beta}}{2} f(t+0) + \frac{1 - d_{\gamma,\beta}}{2} f(t-0)$. -/
theorem tendsto_kantorovichExpSeries_mellinJacksonKernel_intLogFilter_const
    {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) {f : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) {t : ℝ} (ht : 0 < t)
    (hlim : HasOneSidedLimitsAt f t) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries (mellinJacksonKernel γ β) w f t) (intLogFilter t)
      (𝓝 (((1 + mellinJacksonConst γ β) / 2) * rightLim f t +
        ((1 - mellinJacksonConst γ β) / 2) * leftLim f t)) := by
  have h := tendsto_kantorovichExpSeries_mellinJacksonKernel_intLogFilter hβ hγ hf ht hlim
  rwa [mellinJacksonKernel_one, psiMinus_mellinJacksonKernel_one hβ hγ,
    show (mellinJacksonConst γ β + (1 - mellinJacksonConst γ β) / 2) * rightLim f t +
        (1 - (1 - mellinJacksonConst γ β) / 2 - mellinJacksonConst γ β) * leftLim f t =
      ((1 + mellinJacksonConst γ β) / 2) * rightLim f t +
        ((1 - mellinJacksonConst γ β) / 2) * leftLim f t by ring] at h

/-- Jump-convergence equivalence along $w \log t \in \mathbb{Z}$ for `mellinJacksonKernel γ β`
at any non-removable jump discontinuity $t > 0$. -/
theorem tendsto_intLogFilter_mellinJacksonKernel_iff_psiMinus_one_eq
    {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) {f : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) {t : ℝ} (ht : 0 < t)
    (hjump : HasNonRemovableJumpAt f t) (α : ℝ) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries (mellinJacksonKernel γ β) w f t) (intLogFilter t)
        (𝓝 ((mellinJacksonKernel γ β 1 + α) * rightLim f t +
          (1 - α - mellinJacksonKernel γ β 1) * leftLim f t)) ↔
      psiMinus (mellinJacksonKernel γ β) 1 = α := by
  obtain ⟨hlim, hne⟩ := hasNonRemovableJumpAt_iff.mp hjump
  have hbase := tendsto_kantorovichExpSeries_mellinJacksonKernel_intLogFilter hβ hγ hf ht hlim
  have : (intLogFilter t).NeBot := intLogFilter_neBot ht
  constructor
  · intro h
    have heq := tendsto_nhds_unique h hbase
    have hdiff : rightLim f t - leftLim f t ≠ 0 := sub_ne_zero.mpr hne
    have hmul : (α - psiMinus (mellinJacksonKernel γ β) 1) *
        (rightLim f t - leftLim f t) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · linarith
    · exact False.elim (hdiff h0)
  · rintro rfl; exact hbase

/-- Dual jump-convergence equivalence along $w \log t \in \mathbb{Z}$ for `mellinJacksonKernel γ β`
in terms of $\psi_{J_{\gamma,\beta}}^+(1)$. -/
theorem tendsto_intLogFilter_mellinJacksonKernel_iff_psiPlus_one_eq
    {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) {f : ℝ → ℝ}
    (hf : IsBoundedMeasurableSignal f) {t : ℝ} (ht : 0 < t)
    (hjump : HasNonRemovableJumpAt f t) (α : ℝ) :
    Tendsto (fun w : ℝ ↦ kantorovichExpSeries (mellinJacksonKernel γ β) w f t) (intLogFilter t)
        (𝓝 ((mellinJacksonKernel γ β 1 + α) * rightLim f t +
          (1 - α - mellinJacksonKernel γ β 1) * leftLim f t)) ↔
      psiPlus (mellinJacksonKernel γ β) 1 = 1 - α - mellinJacksonKernel γ β 1 := by
  rw [tendsto_intLogFilter_mellinJacksonKernel_iff_psiMinus_one_eq hβ hγ hf ht hjump α]
  have hpart := psiPlus_one_add_const_add_psiMinus_one_mellinJacksonKernel hβ hγ
  rw [mellinJacksonKernel_one]
  constructor <;> intro h <;> linarith

/-! ### Disproofs of unweighted partition of unity ($c \ne 0$) and $L^1(\mathbb{R}^+, dy)$ ($c = 0$)
-/

private theorem linear_le_exp_div_pow {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (k : ℕ) :
    (r ^ (k + 1) / ((Nat.factorial (k + 1) : ℝ))) * x ≤ Real.exp (r * x) / x ^ k := by
  have hpow := Real.pow_div_factorial_le_exp (r * x) (mul_nonneg hr.le hx.le) (k + 1)
  rw [le_div_iff₀ (pow_pos hx k)]
  calc
    (r ^ (k + 1) / ((Nat.factorial (k + 1) : ℝ))) * x * x ^ k
        = (r * x) ^ (k + 1) / ((Nat.factorial (k + 1) : ℝ)) := by rw [mul_pow, pow_succ]; ring
    _ ≤ Real.exp (r * x) := hpow

/-- Whenever $c \ne 0$, $\beta \ge 1$, and $\gamma \ge 1$, the unweighted exponential partition of
unity $\forall u > 0,\ \sum_{k \in \mathbb{Z}} J_{c,\gamma,\beta}(e^{-k} u) = 1$ fails. -/
theorem not_forall_hasSum_mellinJacksonWeighted_of_ne_zero
    {c γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) (hc : c ≠ 0) :
    ¬ ∀ u > 0, HasSum (fun k : ℤ ↦ mellinJacksonWeighted c γ β (Real.exp (-k) * u)) 1 := by
  intro hall
  have ha_pos : 0 < jacksonScale γ β := jacksonScale_pos hβ hγ
  have hd_pos : 0 < mellinJacksonConst γ β := mellinJacksonConst_pos hβ hγ
  let r : ℝ := |c| * jacksonScale γ β
  have hr_pos : 0 < r := mul_pos (abs_pos.mpr hc) ha_pos
  have hK_ex : ∃ K : ℝ, 0 < K ∧
      K = mellinJacksonConst γ β * (r ^ (2 * β + 1) / ((Nat.factorial (2 * β + 1) : ℝ))) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K, hK_pos, hK_def⟩ := hK_ex
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / K)
  let x : ℝ := (2 * (m : ℝ) + 1 / 2) * Real.pi
  have hx_gt_m : (m : ℝ) < x := by
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    dsimp [x]; nlinarith
  have hx_pos : 0 < x := (div_pos zero_lt_one hK_pos).trans (hm_gt.trans hx_gt_m)
  have hsinc_x : Real.sinc x = x⁻¹ := by
    have hsin : Real.sin x = 1 := by
      rw [show x = Real.pi / 2 + (m : ℝ) * (2 * Real.pi) by dsimp [x]; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [Real.sinc_of_ne_zero hx_pos.ne', hsin, one_div]
  let s : ℝ := if 0 < c then -(jacksonScale γ β * x) else jacksonScale γ β * x
  let u : ℝ := Real.exp s
  have hu_pos : 0 < u := Real.exp_pos s
  have hle1 : mellinJacksonWeighted c γ β u ≤ 1 := by
    have h0 : mellinJacksonWeighted c γ β (Real.exp (-(0 : ℤ)) * u) ≤ 1 :=
      ((hall u hu_pos).summable.le_tsum 0 fun _ _ ↦ mellinJacksonWeighted_nonneg c γ β _).trans_eq
        (hall u hu_pos).tsum_eq
    simpa using h0
  have hrpow_u : u ^ (-c) = Real.exp (r * x) := by
    dsimp [u]; rw [Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp]; congr 1; dsimp [s, r]
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc_neg.not_gt, abs_of_neg hc_neg]; ring
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc_pos h, abs_of_pos hc_pos]; ring
  have hsinc_s : (Real.sinc (s / jacksonScale γ β)) ^ (2 * β) = (x ^ (2 * β))⁻¹ := by
    dsimp [s]; split_ifs
    · rw [neg_div, mul_div_cancel_left₀ x ha_pos.ne', Real.sinc_neg, hsinc_x, inv_pow]
    · rw [mul_div_cancel_left₀ x ha_pos.ne', hsinc_x, inv_pow]
  have hval : mellinJacksonWeighted c γ β u =
      mellinJacksonConst γ β * (Real.exp (r * x) / x ^ (2 * β)) := by
    rw [mellinJacksonWeighted_of_pos c γ β hu_pos, Real.log_exp]
    change mellinJacksonConst γ β * u ^ (-c) * (Real.sinc (s / jacksonScale γ β)) ^ (2 * β) = _
    rw [hrpow_u, hsinc_s, div_eq_mul_inv, mul_assoc]
  have hlin := mul_le_mul_of_nonneg_left (linear_le_exp_div_pow hr_pos hx_pos (2 * β)) hd_pos.le
  rw [← mul_assoc, ← hK_def, ← hval] at hlin
  have h1_lt_Km : 1 < K * (m : ℝ) := (div_lt_iff₀' hK_pos).mp hm_gt
  have hKm_lt_Kx : K * (m : ℝ) < K * x := mul_lt_mul_of_pos_left hx_gt_m hK_pos
  linarith

/-- For $\beta \ge 1$ and $\gamma \ge 1$, the unweighted Mellin–Jackson kernel is not integrable on
$(0, \infty)$ with respect to Lebesgue measure $dy$. -/
theorem not_integrableOn_mellinJacksonKernel
    {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    ¬ IntegrableOn (mellinJacksonKernel γ β) (Ioi 0) volume := by
  intro hint
  have ha_pos : 0 < jacksonScale γ β := jacksonScale_pos hβ hγ
  have hd_pos : 0 < mellinJacksonConst γ β := mellinJacksonConst_pos hβ hγ
  have hI_ex : ∃ I : ℝ, I = ∫ y in Ioi (0 : ℝ), mellinJacksonKernel γ β y := ⟨_, rfl⟩
  obtain ⟨I, hI_def⟩ := hI_ex
  have hK_ex : ∃ K : ℝ, 0 < K ∧ K = mellinJacksonConst γ β * (6 ^ (2 * β) : ℝ)⁻¹ *
      ((jacksonScale γ β) ^ (2 * β + 1) / ((Nat.factorial (2 * β + 1) : ℝ))) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K, hK_pos, hK_def⟩ := hK_ex
  let target : ℝ := max I 0 + 1
  have htarget_pos : 0 < target := by dsimp [target]; positivity
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (target / K)
  let x : ℝ := 2 * (m : ℝ) * Real.pi + Real.pi / 6
  let y₁ : ℝ := 2 * (m : ℝ) * Real.pi + Real.pi / 2
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx_gt_m : (m : ℝ) < x := by dsimp [x]; nlinarith
  have hx_pos : 0 < x := (div_pos htarget_pos hK_pos).trans (hm_gt.trans hx_gt_m)
  have hy₁_pos : 0 < y₁ := by dsimp [y₁]; nlinarith
  have hy₁_le : 2 * y₁ ≤ 6 * x := by
    have : 0 ≤ (m : ℝ) * Real.pi := mul_nonneg hm_nonneg Real.pi_nonneg
    dsimp [x, y₁]; linarith
  have hAB_ex : ∃ A B : ℝ, A = Real.exp (jacksonScale γ β * x) ∧
      B = Real.exp (jacksonScale γ β * y₁) := ⟨_, _, rfl, rfl⟩
  obtain ⟨A, B, hA_def, hB_def⟩ := hAB_ex
  have hAB : A ≤ B := by
    rw [hA_def, hB_def]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp [x, y₁]; linarith) ha_pos.le)
  have hc₀_ex : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ = mellinJacksonConst γ β * ((6 * x) ^ (2 * β))⁻¹ :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨c₀, hc₀_pos, hc₀_def⟩ := hc₀_ex
  have hlow_on_Icc : ∀ y ∈ Icc A B, c₀ ≤ mellinJacksonKernel γ β y := by
    intro y hy
    have hyA : Real.exp (jacksonScale γ β * x) ≤ y := hA_def ▸ hy.1
    have hyB : y ≤ Real.exp (jacksonScale γ β * y₁) := hB_def ▸ hy.2
    have hy_pos : 0 < y := (Real.exp_pos _).trans_le hyA
    let z : ℝ := Real.log y / jacksonScale γ β
    have hz_ge : x ≤ z := (le_div_iff₀' ha_pos).mpr ((Real.le_log_iff_exp_le hy_pos).mpr hyA)
    have hz_le : z ≤ y₁ := (div_le_iff₀' ha_pos).mpr ((Real.log_le_iff_le_exp hy_pos).mpr hyB)
    have hz_pos : 0 < z := hx_pos.trans_le hz_ge
    let θ : ℝ := z - 2 * (m : ℝ) * Real.pi
    have hθ_low : Real.pi / 6 ≤ θ := by dsimp [θ, x] at hz_ge ⊢; linarith
    have hθ_high : θ ≤ Real.pi / 2 := by dsimp [θ, y₁] at hz_le ⊢; linarith
    have hsin_ge : 1 / 2 ≤ Real.sin z := by
      rw [show z = θ + (m : ℝ) * (2 * Real.pi) by dsimp [θ]; ring,
        Real.sin_add_nat_mul_two_pi, ← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ_high hθ_low
    have hsinc_ge : (6 * x)⁻¹ ≤ Real.sinc z := by
      rw [Real.sinc_of_ne_zero hz_pos.ne']
      calc
        (6 * x)⁻¹ ≤ (2 * y₁)⁻¹ := inv_anti₀ (by positivity) hy₁_le
        _ = (1 / 2) / y₁ := by field_simp
        _ ≤ Real.sin z / y₁ := div_le_div_of_nonneg_right hsin_ge hy₁_pos.le
        _ ≤ Real.sin z / z := div_le_div_of_nonneg_left (by linarith) hz_pos hz_le
    rw [mellinJacksonKernel_of_pos γ β hy_pos, hc₀_def, ← inv_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hsinc_ge (2 * β)) hd_pos.le
  have hsub_Ioi : Icc A B ⊆ Ioi 0 := fun y hy ↦ (Real.exp_pos _).trans_le (hA_def ▸ hy.1)
  have hI_ge_Icc : (∫ y in Icc A B, mellinJacksonKernel γ β y) ≤ I := by
    rw [hI_def]
    exact setIntegral_mono_set hint
      (Eventually.of_forall fun y ↦ mellinJacksonKernel_nonneg γ β y)
      (Eventually.of_forall hsub_Ioi)
  have hIcc_ge : c₀ * (B - A) ≤ ∫ y in Icc A B, mellinJacksonKernel γ β y := by
    have hmono := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
      (hint.mono_set hsub_Ioi) measurableSet_Icc hlow_on_Icc
    rw [setIntegral_const, Real.volume_real_Icc_of_le hAB, smul_eq_mul, mul_comm] at hmono
    exact hmono
  have hBA_ge_A : A ≤ B - A := by
    have hdiff : B = A * Real.exp (jacksonScale γ β * (Real.pi / 3)) := by
      rw [hA_def, hB_def, ← Real.exp_add]; congr 1; dsimp [x, y₁]; ring
    have hexp_ge2 : 2 ≤ Real.exp (jacksonScale γ β * (Real.pi / 3)) := by
      have ha_ge4 : 4 ≤ jacksonScale γ β := by
        have hβ1 : (1 : ℝ) ≤ β := Nat.one_le_cast.mpr hβ
        have hγβ : 1 ≤ γ * (β : ℝ) := by nlinarith
        dsimp [jacksonScale]; nlinarith
      have harg_ge1 : 1 ≤ jacksonScale γ β * (Real.pi / 3) := by nlinarith
      linarith [Real.add_one_le_exp (jacksonScale γ β * (Real.pi / 3))]
    have hA_pos : 0 < A := by rw [hA_def]; exact Real.exp_pos _
    rw [hdiff]; nlinarith
  have hKx_le : K * x ≤ c₀ * (B - A) := by
    have h1 := mul_le_mul_of_nonneg_left
      (linear_le_exp_div_pow ha_pos hx_pos (2 * β))
      (mul_nonneg hd_pos.le (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (2 * β))))
    have hleft : mellinJacksonConst γ β * (6 ^ (2 * β) : ℝ)⁻¹ *
        (((jacksonScale γ β) ^ (2 * β + 1) / ((Nat.factorial (2 * β + 1) : ℝ))) * x) = K * x := by
      rw [hK_def]; ring
    have hright : mellinJacksonConst γ β * (6 ^ (2 * β) : ℝ)⁻¹ *
        (Real.exp (jacksonScale γ β * x) / x ^ (2 * β)) = c₀ * A := by
      rw [hc₀_def, hA_def, mul_pow, mul_inv, div_eq_mul_inv]; ring
    rw [hleft, hright] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hBA_ge_A hc₀_pos.le)
  have h1_lt_Km : target < K * (m : ℝ) := (div_lt_iff₀' hK_pos).mp hm_gt
  have hKm_lt_Kx : K * (m : ℝ) < K * x := mul_lt_mul_of_pos_left hx_gt_m hK_pos
  have htarget_gt_I : I < target := by dsimp [target]; linarith [le_max_left I 0]
  linarith

/-- For $\beta \ge 1$ and $\gamma \ge 1$, the unweighted Mellin–Jackson kernel does not satisfy
`IsExpSamplingKernel` (solely because unweighted $L^1(\mathbb{R}^+, dy)$ integrability fails). -/
theorem not_isExpSamplingKernel_mellinJacksonKernel
    {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    ¬ IsExpSamplingKernel (mellinJacksonKernel γ β) := by
  intro h
  rw [isExpSamplingKernel_iff] at h
  exact not_integrableOn_mellinJacksonKernel hβ hγ h.1

/-- For every $c \in \mathbb{R}$, $\beta \ge 1$, and $\gamma \ge 1$, the weighted Mellin–Jackson
kernel `mellinJacksonWeighted c γ β` does not satisfy `IsExpSamplingKernel`. -/
theorem not_isExpSamplingKernel_mellinJacksonWeighted
    (c : ℝ) {γ : ℝ} {β : ℕ} (hβ : 1 ≤ β) (hγ : 1 ≤ γ) :
    ¬ IsExpSamplingKernel (mellinJacksonWeighted c γ β) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [mellinJacksonWeighted_zero]
    exact not_isExpSamplingKernel_mellinJacksonKernel hβ hγ
  · intro h
    rw [isExpSamplingKernel_iff] at h
    exact not_forall_hasSum_mellinJacksonWeighted_of_ne_zero hβ hγ hc h.2.2.1

end Papers.arxiv_2102_04398
