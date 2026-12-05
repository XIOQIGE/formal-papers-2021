module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tareq Y. Al-Naffouri, Muhammad Moinuddin,
   Anum Ali, "Mean-square Analysis of the NLMS Algorithm", arXiv:2108.03721 (v1),
   https://arxiv.org/abs/2108.03721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03721.Defs
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2108_03721.ExponentialIntegrals
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Hypoexponential.PDF

/-!
# Conditional Law and Second Moment of $z_k$

This module formalizes the conditional density and conditional second moment of the auxiliary
whitened ratio random variable $z_k$ given $a_k = \sum_{m \neq k} |u_m|^2$, the marginal
hypoexponential density of $a_k$, and the closed-form unconditional second moment
$\mathbb{E}[z_k^2]$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_03721.condPdfZk`, `Papers.arxiv_2108_03721.condPdfZk_nonneg`,
  `Papers.arxiv_2108_03721.map_mobius_zk_eq_withDensity`: conditional PDF of $z_k$ given $a_k$
  and identification of the pushforward law of a unit-rate exponential under the Möbius map.
* `Papers.arxiv_2108_03721.condMomZkSq`, `Papers.arxiv_2108_03721.integrable_mobius_zk_sq`,
  `Papers.arxiv_2108_03721.integral_mobius_zk_sq`,
  `Papers.arxiv_2108_03721.integral_sq_condPdfZk`,
  `Papers.arxiv_2108_03721.intervalIntegral_sq_condPdfZk`: conditional second moment formula
  $\mathbb{E}[z_k^2 \mid a_k]$ via incomplete Gamma functions, proved both directly for all
  positive parameters and by integration against `condPdfZk`.
* `Papers.arxiv_2108_03721.pdfAk`, `Papers.arxiv_2108_03721.pdfAk_nonneg`,
  `Papers.arxiv_2108_03721.map_rvAk_diagComplexGaussian_eq_withDensity`: marginal
  hypoexponential PDF of $a_k = \sum_{m \neq k} |u_m|^2$ under $\mathcal{CN}(0, \Lambda)$.
* `Papers.arxiv_2108_03721.integrable_rvZk_sq`, `Papers.arxiv_2108_03721.expect_rvZk_sq`:
  integrability and closed-form Gauss hypergeometric formula for $\mathbb{E}[z_k^2]$ when
  $M \ge 3$ and the diagonal covariance entries $\lambda_j > 0$ are pairwise distinct.

## Source correspondence

* `Report_v2.tex` (`arXiv:2108.03721v1`, Section IV-E):
  - Eq. (41): `condPdfZk`, `map_mobius_zk_eq_withDensity`.
  - Eq. (43): `condMomZkSq`, `integral_sq_condPdfZk`,
    `intervalIntegral_sq_condPdfZk`, `integral_mobius_zk_sq`.
  - Eq. (44): `pdfAk`, `map_rvAk_diagComplexGaussian_eq_withDensity`.
  - Eq. (45): `integrable_rvZk_sq`, `expect_rvZk_sq`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2108_03721

/-! ### 1. Conditional PDF and conditional second moment of `z_k` given `a_k` -/

/-- Conditional probability density function of $z_k$ given $a_k = a$ with eigenvalue $\lambda_k =
\mathrm{lk}$. -/
def condPdfZk (lk a x : ℝ) : ℝ :=
  (a / (lk * x - 1) + lk * (1 - a * x) / (lk * x - 1) ^ 2) *
    Real.exp (-(1 - a * x) / (lk * x - 1)) *
    (unitStep (x - 1 / lk) - unitStep (x - 1 / a))

/-- Unfolding lemma for `condPdfZk`. -/
theorem condPdfZk_def (lk a x : ℝ) :
    condPdfZk lk a x =
      (a / (lk * x - 1) + lk * (1 - a * x) / (lk * x - 1) ^ 2) *
        Real.exp (-(1 - a * x) / (lk * x - 1)) *
        (unitStep (x - 1 / lk) - unitStep (x - 1 / a)) := by rfl

private lemma measurable_unitStep : Measurable unitStep := by
  rw [show unitStep = fun t : ℝ ↦ if 0 < t then (1 : ℝ) else 0 from funext unitStep_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

/-- Measurability of `condPdfZk lk a`. -/
@[fun_prop]
theorem measurable_condPdfZk (lk a : ℝ) : Measurable (condPdfZk lk a) := by
  rw [show condPdfZk lk a = fun x : ℝ ↦
      (a / (lk * x - 1) + lk * (1 - a * x) / (lk * x - 1) ^ 2) *
        Real.exp (-(1 - a * x) / (lk * x - 1)) *
        (unitStep (x - 1 / lk) - unitStep (x - 1 / a)) from funext (condPdfZk_def lk a)]
  have h1 : Measurable (fun x : ℝ ↦ unitStep (x - 1 / lk)) :=
    measurable_unitStep.comp (measurable_id.sub_const _)
  have h2 : Measurable (fun x : ℝ ↦ unitStep (x - 1 / a)) :=
    measurable_unitStep.comp (measurable_id.sub_const _)
  fun_prop

/-- Simplified quotient representation of `condPdfZk`. -/
theorem condPdfZk_eq_div_sq (lk a x : ℝ) :
    condPdfZk lk a x =
      ((lk - a) / (lk * x - 1) ^ 2) * Real.exp (-(1 - a * x) / (lk * x - 1)) *
        (unitStep (x - 1 / lk) - unitStep (x - 1 / a)) := by
  rw [condPdfZk_def]
  by_cases hd : lk * x - 1 = 0
  · simp [hd]
  · congr 2; field_simp [hd]; ring

/-- When $a = \mathrm{lk}$, the step-function difference vanishes so `condPdfZk` is identically
zero. -/
@[simp]
theorem condPdfZk_self (lk x : ℝ) : condPdfZk lk lk x = 0 := by
  rw [condPdfZk_def, sub_self, mul_zero]

/-- Vanishing of `condPdfZk` at and below the lower support endpoint $\min(\mathrm{lk}^{-1},
a^{-1})$. -/
theorem condPdfZk_eq_zero_of_le_min {lk a x : ℝ} (hx : x ≤ min (1 / lk) (1 / a)) :
    condPdfZk lk a x = 0 := by
  rw [le_min_iff] at hx
  rw [condPdfZk_def, unitStep_of_nonpos (sub_nonpos.mpr hx.1),
    unitStep_of_nonpos (sub_nonpos.mpr hx.2), sub_self, mul_zero]

/-- Vanishing of `condPdfZk` strictly above the upper support endpoint $\max(\mathrm{lk}^{-1},
a^{-1})$. -/
theorem condPdfZk_eq_zero_of_max_lt {lk a x : ℝ} (hx : max (1 / lk) (1 / a) < x) :
    condPdfZk lk a x = 0 := by
  rw [max_lt_iff] at hx
  rw [condPdfZk_def, unitStep_of_pos (sub_pos.mpr hx.1),
    unitStep_of_pos (sub_pos.mpr hx.2), sub_self, mul_zero]

/-- Vanishing of `condPdfZk` on $(-\infty, 0]$ when $\mathrm{lk} > 0$ and $a > 0$. -/
theorem condPdfZk_eq_zero_of_nonpos {lk a x : ℝ} (hlk : 0 < lk) (ha : 0 < a) (hx : x ≤ 0) :
    condPdfZk lk a x = 0 :=
  condPdfZk_eq_zero_of_le_min (hx.trans (le_min (one_div_pos.mpr hlk).le (one_div_pos.mpr ha).le))

private lemma unitStep_sub_unitStep_nonneg {u v : ℝ} (huv : u ≤ v) (x : ℝ) :
    0 ≤ unitStep (x - u) - unitStep (x - v) := by
  by_cases h1 : x ≤ u
  · rw [unitStep_of_nonpos (sub_nonpos.mpr h1),
      unitStep_of_nonpos (sub_nonpos.mpr (h1.trans huv)), sub_self]
  · by_cases h2 : x ≤ v
    · rw [unitStep_of_pos (sub_pos.mpr (lt_of_not_ge h1)),
        unitStep_of_nonpos (sub_nonpos.mpr h2), sub_zero]; exact zero_le_one
    · rw [unitStep_of_pos (sub_pos.mpr (lt_of_le_of_lt huv (lt_of_not_ge h2))),
        unitStep_of_pos (sub_pos.mpr (lt_of_not_ge h2)), sub_self]

/-- Pointwise nonnegativity of `condPdfZk` for positive parameters $\mathrm{lk}, a > 0$. -/
theorem condPdfZk_nonneg {lk a : ℝ} (hlk : 0 < lk) (ha : 0 < a) (x : ℝ) :
    0 ≤ condPdfZk lk a x := by
  rw [condPdfZk_eq_div_sq]
  rcases lt_trichotomy a lk with hlt | rfl | hgt
  · exact mul_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hlt.le) (sq_nonneg _))
      (Real.exp_nonneg _)) (unitStep_sub_unitStep_nonneg (one_div_lt_one_div_of_lt ha hlt).le x)
  · simp
  · have hstep := neg_nonpos.mpr
      (unitStep_sub_unitStep_nonneg (one_div_lt_one_div_of_lt hlk hgt).le x)
    rw [neg_sub] at hstep
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt.le) (sq_nonneg _))
      (Real.exp_nonneg _)) hstep

private lemma condPdfZk_eq_on_Ioo_of_lt {lk a x : ℝ} (hx : x ∈ Ioo (1 / lk) (1 / a)) :
    condPdfZk lk a x = ((lk - a) / (lk * x - 1) ^ 2) * Real.exp (-(1 - a * x) / (lk * x - 1)) := by
  rw [condPdfZk_eq_div_sq, unitStep_of_pos (sub_pos.mpr hx.1),
    unitStep_of_nonpos (sub_nonpos.mpr hx.2.le), sub_zero, mul_one]

private lemma condPdfZk_eq_on_Ioo_of_gt {lk a x : ℝ} (hx : x ∈ Ioo (1 / a) (1 / lk)) :
    condPdfZk lk a x = ((a - lk) / (lk * x - 1) ^ 2) * Real.exp (-(1 - a * x) / (lk * x - 1)) := by
  rw [condPdfZk_eq_div_sq, unitStep_of_nonpos (sub_nonpos.mpr hx.2.le),
    unitStep_of_pos (sub_pos.mpr hx.1), zero_sub]; ring

private lemma mobiusZk_mem_Ioo {lk a w : ℝ} (hlk : 0 < lk) (ha : 0 < a) (hne : a ≠ lk)
    (hw : 0 < w) :
    (w + 1) / (lk * w + a) ∈ Ioo (min (1 / lk) (1 / a)) (max (1 / lk) (1 / a)) := by
  have hden : 0 < lk * w + a := add_pos (mul_pos hlk hw) ha
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hinv := (one_div_lt_one_div_of_lt ha hlt).le
    rw [min_eq_left hinv, max_eq_right hinv]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hden, one_div, inv_mul_eq_div, div_lt_iff₀ hlk]; linarith
    · rw [div_lt_iff₀ hden, one_div, ← div_eq_inv_mul, lt_div_iff₀ ha]; nlinarith
  · have hinv := (one_div_lt_one_div_of_lt hlk hgt).le
    rw [min_eq_right hinv, max_eq_left hinv]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hden, one_div, inv_mul_eq_div, div_lt_iff₀ ha]; nlinarith
    · rw [div_lt_iff₀ hden, one_div, ← div_eq_inv_mul, lt_div_iff₀ hlk]; linarith

private lemma one_lt_mul_of_one_div_lt {c x : ℝ} (hc : 0 < c) (hx : 1 / c < x) : 1 < c * x := by
  have h := mul_lt_mul_of_pos_left hx hc; rwa [mul_one_div_cancel hc.ne'] at h

private lemma mul_lt_one_of_lt_one_div {c x : ℝ} (hc : 0 < c) (hx : x < 1 / c) : c * x < 1 := by
  have h := mul_lt_mul_of_pos_left hx hc; rwa [mul_one_div_cancel hc.ne'] at h

private lemma mobiusZk_le_iff_of_lt {lk a x w : ℝ} (hlk : 0 < lk) (ha : 0 < a)
    (hx : x ∈ Ioo (1 / lk) (1 / a)) (hw : 0 < w) :
    (w + 1) / (lk * w + a) ≤ x ↔ (1 - a * x) / (lk * x - 1) ≤ w := by
  have hden : 0 < lk * w + a := add_pos (mul_pos hlk hw) ha
  have hkx : 0 < lk * x - 1 := sub_pos.mpr (one_lt_mul_of_one_div_lt hlk hx.1)
  rw [div_le_iff₀ hden, div_le_iff₀ hkx]; constructor <;> intro h <;> nlinarith

private lemma mobiusZk_le_iff_of_gt {lk a x w : ℝ} (hlk : 0 < lk) (ha : 0 < a)
    (hx : x ∈ Ioo (1 / a) (1 / lk)) (hw : 0 < w) :
    (w + 1) / (lk * w + a) ≤ x ↔ w ≤ (1 - a * x) / (lk * x - 1) := by
  have hden : 0 < lk * w + a := add_pos (mul_pos hlk hw) ha
  have hkx : lk * x - 1 < 0 := sub_neg.mpr (mul_lt_one_of_lt_one_div hlk hx.2)
  rw [div_le_iff₀ hden, le_div_iff_of_neg hkx]; constructor <;> intro h <;> nlinarith

private lemma mobiusInv_pos_on_Ioo {lk a x : ℝ} (hlk : 0 < lk) (ha : 0 < a) (hne : a ≠ lk)
    (hx : x ∈ Ioo (min (1 / lk) (1 / a)) (max (1 / lk) (1 / a))) :
    0 < (1 - a * x) / (lk * x - 1) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hinv := (one_div_lt_one_div_of_lt ha hlt).le
    rw [min_eq_left hinv, max_eq_right hinv] at hx
    exact div_pos (sub_pos.mpr (mul_lt_one_of_lt_one_div ha hx.2))
      (sub_pos.mpr (one_lt_mul_of_one_div_lt hlk hx.1))
  · have hinv := (one_div_lt_one_div_of_lt hlk hgt).le
    rw [min_eq_right hinv, max_eq_left hinv] at hx
    exact div_pos_of_neg_of_neg (sub_neg.mpr (one_lt_mul_of_one_div_lt ha hx.1))
      (sub_neg.mpr (mul_lt_one_of_lt_one_div hlk hx.2))

private lemma condPdfZk_bounded_on_Ioo {lk a : ℝ} (hlk : 0 < lk) (ha : 0 < a) (hne : a ≠ lk) :
    ∃ C : ℝ, ∀ x ∈ Ioo (min (1 / lk) (1 / a)) (max (1 / lk) (1 / a)),
      ‖condPdfZk lk a x‖ ≤ C := by
  let M₀ := max (2 * lk) a
  refine ⟨M₀ ^ 2 / |lk - a|, fun x hx ↦ ?_⟩
  rw [Real.norm_of_nonneg (condPdfZk_nonneg hlk ha x)]
  let w : ℝ := (1 - a * x) / (lk * x - 1)
  have hw : 0 < w := mobiusInv_pos_on_Ioo hlk ha hne hx
  have hkx_ne : lk * x - 1 ≠ 0 := by
    intro h0
    have hx1 : x = 1 / lk := sub_eq_zero.mp (by
      rw [show x - 1 / lk = (lk * x - 1) / lk by field_simp [hlk.ne'], h0, zero_div])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(min_eq_left (one_div_lt_one_div_of_lt ha hlt).le ▸ hx.1 : 1 / lk < x)]
    · linarith [(max_eq_left (one_div_lt_one_div_of_lt hlk hgt).le ▸ hx.2 : x < 1 / lk)]
  have hrel : lk * w + a = (lk - a) / (lk * x - 1) := by dsimp only [w]; field_simp [hkx_ne]; ring
  have hsub : |lk - a| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
  have hsq : |lk - a| / (lk * x - 1) ^ 2 = (lk * w + a) ^ 2 / |lk - a| := by
    rw [hrel, div_pow, div_div, ← sq_abs (lk - a)]; field_simp [hkx_ne, hsub]
  have hcond : condPdfZk lk a x = (|lk - a| / (lk * x - 1) ^ 2) * Real.exp (-w) := by
    have hexp_w : -(1 - a * x) / (lk * x - 1) = -w := by dsimp only [w]; ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hinv := (one_div_lt_one_div_of_lt ha hlt).le
      rw [condPdfZk_eq_on_Ioo_of_lt ⟨min_eq_left hinv ▸ hx.1, max_eq_right hinv ▸ hx.2⟩,
        abs_of_pos (sub_pos.mpr hlt), hexp_w]
    · have hinv := (one_div_lt_one_div_of_lt hlk hgt).le
      rw [condPdfZk_eq_on_Ioo_of_gt ⟨min_eq_right hinv ▸ hx.1, max_eq_left hinv ▸ hx.2⟩,
        abs_of_neg (sub_neg.mpr hgt), hexp_w]; ring
  have hlin : lk * w + a ≤ M₀ * (1 + w / 2) := by
    have h1 : 2 * lk ≤ M₀ := le_max_left _ _; have h2 : a ≤ M₀ := le_max_right _ _; nlinarith
  have hexp_bound : (1 + w / 2) ^ 2 ≤ Real.exp w := by
    calc (1 + w / 2) ^ 2 ≤ Real.exp (w / 2) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (w / 2)]) 2
      _ = Real.exp (2 * (w / 2)) := (Real.exp_nat_mul (w / 2) 2).symm
      _ = Real.exp w := by ring_nf
  have hmain : (lk * w + a) ^ 2 * Real.exp (-w) ≤ M₀ ^ 2 := by
    calc (lk * w + a) ^ 2 * Real.exp (-w)
        ≤ (M₀ * (1 + w / 2)) ^ 2 * Real.exp (-w) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (mul_nonneg hlk.le hw.le)
            ha.le) hlin 2) (Real.exp_nonneg _)
      _ = M₀ ^ 2 * ((1 + w / 2) ^ 2 * Real.exp (-w)) := by ring
      _ ≤ M₀ ^ 2 * (Real.exp w * Real.exp (-w)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_bound (Real.exp_nonneg _))
            (sq_nonneg _)
      _ = M₀ ^ 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hcond, hsq, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hmain (abs_nonneg _)

/-- Integrability of `condPdfZk lk a` on `ℝ` for positive parameters $\mathrm{lk}, a > 0$. -/
theorem integrable_condPdfZk {lk a : ℝ} (hlk : 0 < lk) (ha : 0 < a) :
    Integrable (condPdfZk lk a) := by
  rcases eq_or_ne lk a with rfl | hne
  · rw [show condPdfZk lk lk = 0 from funext (condPdfZk_self lk)]; exact integrable_zero _ _ _
  let L := min (1 / lk) (1 / a); let U := max (1 / lk) (1 / a)
  obtain ⟨C, hC⟩ := condPdfZk_bounded_on_Ioo hlk ha hne.symm
  have hind : (Ioc L U).indicator (condPdfZk lk a) = condPdfZk lk a := by
    ext x
    by_cases hx : x ∈ Ioc L U
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]; symm
      rcases le_or_gt x L with hle | hlt
      · exact condPdfZk_eq_zero_of_le_min hle
      · exact condPdfZk_eq_zero_of_max_lt (lt_of_not_ge fun hle' ↦ hx ⟨hlt, hle'⟩)
  rw [← hind, integrable_indicator_iff measurableSet_Ioc]
  refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
    ((measurable_condPdfZk lk a).aestronglyMeasurable.restrict) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hnull : volume {x : ℝ | ¬(x ∈ Ioc L U → x ∈ Ioo L U)} = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton U)
    simp only [Set.mem_ofPred_eq, not_imp, Set.mem_Ioc, Set.mem_Ioo, not_and, not_lt] at hx
    exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 (hx.2 hx.1.1))
  filter_upwards [ae_iff.mpr hnull] with x hx hmem; exact hC x (hx hmem)

private lemma hasDerivAt_exp_neg_mobiusInv {lk a x : ℝ} (hne : lk * x - 1 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 - a * t) / (lk * t - 1)))
      (((lk - a) / (lk * x - 1) ^ 2) * Real.exp (-(1 - a * x) / (lk * x - 1))) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ 1 - a * t) (-a) x := by
    simpa using ((hasDerivAt_id x).const_mul a).const_sub (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ lk * t - 1) lk x := by
    simpa using ((hasDerivAt_id x).const_mul lk).sub_const (1 : ℝ)
  have hq : HasDerivAt (fun t : ℝ ↦ (1 - a * t) / (lk * t - 1))
      ((a - lk) / (lk * x - 1) ^ 2) x := by convert hnum.div hden hne using 1; ring
  have hexp := (hq.neg).exp
  rw [show (fun x_1 : ℝ ↦ Real.exp ((-fun t ↦ (1 - a * t) / (lk * t - 1)) x_1)) =
      fun t : ℝ ↦ Real.exp (-(1 - a * t) / (lk * t - 1)) from
        funext fun t ↦ by dsimp; rw [neg_div] ] at hexp
  convert hexp using 1; dsimp; rw [neg_div]; ring

private lemma tendsto_exp_neg_mobiusInv_right_of_lt {lk a : ℝ} (hlk : 0 < lk) (hlt : a < lk) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(1 - a * t) / (lk * t - 1))) (𝓝[>] (1 / lk)) (𝓝 0) := by
  have hev : ∀ᶠ t in 𝓝[>] (1 / lk), 1 / lk < t := self_mem_nhdsWithin
  have hden : Tendsto (fun t : ℝ ↦ lk * t - 1) (𝓝[>] (1 / lk)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨((by field_simp [hlk.ne']; ring : lk * (1 / lk) - 1 = 0) ▸
      (by fun_prop : ContinuousAt (fun t ↦ lk * t - 1) (1 / lk)).tendsto).mono_left
      nhdsWithin_le_nhds, hev.mono fun _ ht ↦ mem_Ioi.mpr (sub_pos.mpr
        (one_lt_mul_of_one_div_lt hlk ht))⟩
  have hnum : Tendsto (fun t : ℝ ↦ 1 - a * t) (𝓝[>] (1 / lk)) (𝓝 (1 - a / lk)) :=
    ((by ring : 1 - a * (1 / lk) = 1 - a / lk) ▸
      (by fun_prop : ContinuousAt (fun t ↦ 1 - a * t) (1 / lk)).tendsto).mono_left
      nhdsWithin_le_nhds
  have hmul := hnum.pos_mul_atTop (sub_pos.mpr ((div_lt_one hlk).mpr hlt))
    (tendsto_inv_nhdsGT_zero.comp hden)
  exact Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp hmul).congr
    fun _ ↦ by dsimp; ring)

private lemma tendsto_exp_neg_mobiusInv_left_of_gt {lk a : ℝ} (hlk : 0 < lk) (hgt : lk < a) :
    Tendsto (fun t : ℝ ↦ Real.exp (-(1 - a * t) / (lk * t - 1))) (𝓝[<] (1 / lk)) (𝓝 0) := by
  have hev : ∀ᶠ t in 𝓝[<] (1 / lk), t < 1 / lk := self_mem_nhdsWithin
  have hden : Tendsto (fun t : ℝ ↦ 1 - lk * t) (𝓝[<] (1 / lk)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨((by field_simp [hlk.ne']; ring : 1 - lk * (1 / lk) = 0) ▸
      (by fun_prop : ContinuousAt (fun t ↦ 1 - lk * t) (1 / lk)).tendsto).mono_left
      nhdsWithin_le_nhds, hev.mono fun _ ht ↦ mem_Ioi.mpr (sub_pos.mpr
        (mul_lt_one_of_lt_one_div hlk ht))⟩
  have hnum : Tendsto (fun t : ℝ ↦ a * t - 1) (𝓝[<] (1 / lk)) (𝓝 (a / lk - 1)) :=
    ((by ring : a * (1 / lk) - 1 = a / lk - 1) ▸
      (by fun_prop : ContinuousAt (fun t ↦ a * t - 1) (1 / lk)).tendsto).mono_left
      nhdsWithin_le_nhds
  have hmul := hnum.pos_mul_atTop (sub_pos.mpr ((one_lt_div hlk).mpr hgt))
    (tendsto_inv_nhdsGT_zero.comp hden)
  exact Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp hmul).congr fun t ↦ by
    dsimp
    rw [show (1 - lk * t)⁻¹ = -((lk * t - 1)⁻¹) by rw [show 1 - lk * t = -(lk * t - 1) by ring,
      neg_inv] ]; ring)

private lemma setIntegral_Iic_eq_Ioc_of_support {f : ℝ → ℝ} {L U : ℝ} (hLU : L < U)
    (hzero : ∀ t ∉ Ioc L U, f t = 0) (x : ℝ) :
    ∫ t in Iic x, f t =
      if x ≤ L then 0 else if x < U then ∫ t in L..x, f t else ∫ t in L..U, f t := by
  split_ifs with h1 h2
  · exact setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ≤ x) ↦
      hzero t fun hmem ↦ (ht.trans h1).not_gt hmem.1
  · have hx_gt : L < x := lt_of_not_ge h1
    rw [intervalIntegral.integral_of_le hx_gt.le, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht1 : t ∈ Iic x
    · by_cases ht2 : t ∈ Ioc L x
      · rw [indicator_of_mem ht1, indicator_of_mem ht2]
      · rw [indicator_of_mem ht1, indicator_of_notMem ht2]
        exact hzero t fun hmem ↦ ht2 ⟨hmem.1, ht1⟩
    · rw [indicator_of_notMem ht1, indicator_of_notMem]; exact fun hmem ↦ ht1 hmem.2
  · have hx_ge : U ≤ x := le_of_not_gt h2
    rw [intervalIntegral.integral_of_le hLU.le, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases ht1 : t ∈ Iic x
    · by_cases ht2 : t ∈ Ioc L U
      · rw [indicator_of_mem ht1, indicator_of_mem ht2]
      · rw [indicator_of_mem ht1, indicator_of_notMem ht2]; exact hzero t ht2
    · rw [indicator_of_notMem ht1, indicator_of_notMem]; exact fun hmem ↦ ht1 (hmem.2.trans hx_ge)

private lemma condPdfZk_eq_zero_outside_Ioc {lk a t : ℝ}
    (ht : t ∉ Ioc (min (1 / lk) (1 / a)) (max (1 / lk) (1 / a))) : condPdfZk lk a t = 0 := by
  rcases le_or_gt t (min (1 / lk) (1 / a)) with hle | hgt
  · exact condPdfZk_eq_zero_of_le_min hle
  · exact condPdfZk_eq_zero_of_max_lt (lt_of_not_ge fun hle' ↦ ht ⟨hgt, hle'⟩)

private lemma continuousAt_exp_neg_mobiusInv_at_inv {lk a : ℝ} (ha : 0 < a) (hne : a ≠ lk) :
    ContinuousAt (fun t : ℝ ↦ Real.exp (-(1 - a * t) / (lk * t - 1))) (1 / a) ∧
      Real.exp (-(1 - a * (1 / a)) / (lk * (1 / a) - 1)) = 1 := by
  have hden_ne : lk * (1 / a) - 1 ≠ 0 := fun h0 ↦
    hne ((div_eq_one_iff_eq ha.ne').mp (by linarith [show lk * (1 / a) = lk / a by ring])).symm
  refine ⟨(((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).neg.div
    ((continuousAt_const.mul continuousAt_id).sub continuousAt_const) hden_ne)).rexp, ?_⟩
  have hzero : 1 - a * (1 / a) = 0 := by field_simp [ha.ne']; ring
  rw [hzero, neg_zero, zero_div, Real.exp_zero]

private lemma integral_Iic_condPdfZk_eq {lk a : ℝ} (hlk : 0 < lk) (ha : 0 < a) (hne : a ≠ lk) :
    ∀ x : ℝ, ∫ t in Iic x, condPdfZk lk a t =
      if x ≤ min (1 / lk) (1 / a) then 0
      else if x < max (1 / lk) (1 / a) then
        if a < lk then Real.exp (-(1 - a * x) / (lk * x - 1))
        else 1 - Real.exp (-(1 - a * x) / (lk * x - 1))
      else 1 := by
  have hint := integrable_condPdfZk hlk ha
  obtain ⟨hcont_a, hval_a⟩ := continuousAt_exp_neg_mobiusInv_at_inv ha hne
  intro x
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hinv := one_div_lt_one_div_of_lt ha hlt
    rw [min_eq_left hinv.le, max_eq_right hinv.le, ite_eq_left hlt,
      setIntegral_Iic_eq_Ioc_of_support hinv fun t ht ↦ condPdfZk_eq_zero_outside_Ioc
        (by rwa [min_eq_left hinv.le, max_eq_right hinv.le])]
    let F : ℝ → ℝ := fun t ↦ Real.exp (-(1 - a * t) / (lk * t - 1))
    have hFd : ∀ t ∈ Ioo (1 / lk) (1 / a), HasDerivAt F (condPdfZk lk a t) t := fun t ht ↦ by
      rw [condPdfZk_eq_on_Ioo_of_lt ht]
      exact hasDerivAt_exp_neg_mobiusInv (sub_pos.mpr (one_lt_mul_of_one_div_lt hlk ht.1)).ne'
    have hFa := tendsto_exp_neg_mobiusInv_right_of_lt hlk hlt
    have hFb : Tendsto F (𝓝[<] (1 / a)) (𝓝 1) :=
      (hval_a ▸ hcont_a.tendsto).mono_left nhdsWithin_le_nhds
    split_ifs with h1 h2
    · rfl
    · have hx_gt : 1 / lk < x := lt_of_not_ge h1
      simpa [F] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx_gt
        (fun t ht ↦ hFd t ⟨ht.1, ht.2.trans h2⟩) hint.integrableOn.intervalIntegrable hFa
        ((hFd x ⟨hx_gt, h2⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hinv hFd
        hint.integrableOn.intervalIntegrable hFa hFb
  · have hinv := one_div_lt_one_div_of_lt hlk hgt
    rw [min_eq_right hinv.le, max_eq_left hinv.le, ite_eq_right hgt.not_gt,
      setIntegral_Iic_eq_Ioc_of_support hinv fun t ht ↦ condPdfZk_eq_zero_outside_Ioc
        (by rwa [min_eq_right hinv.le, max_eq_left hinv.le])]
    let G : ℝ → ℝ := fun t ↦ 1 - Real.exp (-(1 - a * t) / (lk * t - 1))
    have hGd : ∀ t ∈ Ioo (1 / a) (1 / lk), HasDerivAt G (condPdfZk lk a t) t := fun t ht ↦ by
      rw [condPdfZk_eq_on_Ioo_of_gt ht]
      convert (@hasDerivAt_exp_neg_mobiusInv lk a t
        (sub_neg.mpr (mul_lt_one_of_lt_one_div hlk ht.2)).ne).const_sub 1 using 1; ring
    have hGa : Tendsto G (𝓝[>] (1 / a)) (𝓝 0) := by
      have hlim := ((continuousAt_const (y := (1 : ℝ))).fun_sub hcont_a).tendsto
      rw [hval_a, sub_self] at hlim; exact hlim.mono_left nhdsWithin_le_nhds
    have hGb : Tendsto G (𝓝[<] (1 / lk)) (𝓝 1) := by
      simpa [G] using tendsto_const_nhds.sub (tendsto_exp_neg_mobiusInv_left_of_gt hlk hgt)
    split_ifs with h1 h2
    · rfl
    · have hx_gt : 1 / a < x := lt_of_not_ge h1
      simpa [G] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx_gt
        (fun t ht ↦ hGd t ⟨ht.1, ht.2.trans h2⟩) hint.integrableOn.intervalIntegrable hGa
        ((hGd x ⟨hx_gt, h2⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hinv hGd
        hint.integrableOn.intervalIntegrable hGa hGb

/-- For positive distinct parameters $\mathrm{lk}, a > 0$ with $a \neq \mathrm{lk}$, the pushforward
of the unit-rate exponential measure under $w \mapsto (w + 1) / (\mathrm{lk}\,w + a)$ has
Lebesgue density `condPdfZk lk a`. -/
theorem map_mobius_zk_eq_withDensity {lk a : ℝ} (hlk : 0 < lk) (ha : 0 < a) (hne : a ≠ lk) :
    (expMeasure 1).map (fun w ↦ (w + 1) / (lk * w + a)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (condPdfZk lk a x)) := by
  let φ : ℝ → ℝ := fun w ↦ (w + 1) / (lk * w + a)
  have hφ : Measurable φ := by dsimp only [φ]; fun_prop
  let μ : Measure ℝ := (expMeasure 1).map φ
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hint := integrable_condPdfZk hlk ha
  refine Measure.ext_of_Iic μ _ fun x ↦ ?_
  rw [(ENNReal.ofReal_toReal (measure_ne_top μ _)).symm, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun t ↦ condPdfZk_nonneg hlk ha t)]
  congr 1
  rw [← measureReal_def, show μ = (expMeasure 1).map φ by rfl,
    map_measureReal_apply hφ measurableSet_Iic, integral_Iic_condPdfZk_eq hlk ha hne x]
  have hae_pos : ∀ᵐ w ∂expMeasure 1, 0 < w := TauCeti.Probability.ae_pos_expMeasure 1
  split_ifs with h1 h2 hlt
  · rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr ?_, ENNReal.toReal_zero]
    exact hae_pos.mono fun w hw hmem ↦
      h1.not_gt (lt_of_lt_of_le (mobiusZk_mem_Ioo hlk ha hne hw).1 hmem)
  · have hinv := (one_div_lt_one_div_of_lt ha hlt).le
    have hx_mem : x ∈ Ioo (1 / lk) (1 / a) :=
      ⟨min_eq_left hinv ▸ lt_of_not_ge h1, max_eq_right hinv ▸ h2⟩
    let u : ℝ := (1 - a * x) / (lk * x - 1)
    have hset_ici : (φ ⁻¹' Iic x : Set ℝ) =ᵐ[expMeasure 1] Ici u :=
      hae_pos.mono fun _ hw ↦ mobiusZk_le_iff_of_lt hlk ha hx_mem hw
    have hset : (φ ⁻¹' Iic x : Set ℝ) =ᵐ[expMeasure 1] Ioi u :=
      hset_ici.trans Ioi_ae_eq_Ici.symm
    rw [measureReal_congr hset, TauCeti.Probability.measureReal_Ioi_expMeasure one_pos,
      ite_eq_left (mobiusInv_pos_on_Ioo hlk ha hne ⟨lt_of_not_ge h1, h2⟩).le, one_mul, neg_div]
  · have hinv := (one_div_lt_one_div_of_lt hlk (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).le
    have hx_mem : x ∈ Ioo (1 / a) (1 / lk) :=
      ⟨min_eq_right hinv ▸ lt_of_not_ge h1, max_eq_left hinv ▸ h2⟩
    let u : ℝ := (1 - a * x) / (lk * x - 1)
    have hset : (φ ⁻¹' Iic x : Set ℝ) =ᵐ[expMeasure 1] Iic u :=
      hae_pos.mono fun _ hw ↦ mobiusZk_le_iff_of_gt hlk ha hx_mem hw
    rw [measureReal_congr hset, ← cdf_eq_real, cdf_expMeasure_eq one_pos,
      ite_eq_left (mobiusInv_pos_on_Ioo hlk ha hne ⟨lt_of_not_ge h1, h2⟩).le, one_mul, neg_div]
  · have hsub : (φ ⁻¹' Iic x : Set ℝ) =ᵐ[expMeasure 1] univ :=
      hae_pos.mono fun _ hw ↦
        ⟨fun _ ↦ trivial, fun _ ↦ (mobiusZk_mem_Ioo hlk ha hne hw).2.le.trans (le_of_not_gt h2)⟩
    rw [measureReal_congr hsub, probReal_univ]

/-- Closed-form conditional second moment $\mathbb{E}[z_k^2 \mid a_k]$ as a function of
$\mathrm{lk} = \lambda_k$ and $a = a_k$. -/
def condMomZkSq (lk a : ℝ) : ℝ :=
  1 / lk ^ 2 +
    (2 * (lk - a) / lk ^ 3) * Real.exp (a / lk) * Real.upperIncompleteGamma 0 (a / lk) +
    ((lk - a) ^ 2 / lk ^ 4) * Real.exp (a / lk) * Real.upperIncompleteGamma (-1) (a / lk)

/-- Unfolding lemma for `condMomZkSq`. -/
theorem condMomZkSq_def (lk a : ℝ) :
    condMomZkSq lk a =
      1 / lk ^ 2 +
        (2 * (lk - a) / lk ^ 3) * Real.exp (a / lk) * Real.upperIncompleteGamma 0 (a / lk) +
        ((lk - a) ^ 2 / lk ^ 4) * Real.exp (a / lk) *
          Real.upperIncompleteGamma (-1) (a / lk) := by rfl

private lemma condMomZkSq_eq_upperZero {lk a : ℝ} (hlk : 0 < lk) (ha : 0 < a) :
    condMomZkSq lk a =
      1 / (lk * a) - 1 / lk ^ 2 + a / lk ^ 3 +
        ((lk ^ 2 - a ^ 2) / lk ^ 4) * Real.exp (a / lk) *
          Real.upperIncompleteGamma 0 (a / lk) := by
  have hrec := Real.upperIncompleteGamma_add_one_of_pos_right (-1) (div_pos ha hlk)
  simp only [neg_add_cancel, Real.rpow_neg_one, inv_div] at hrec
  have hneg1 : Real.exp (a / lk) * Real.upperIncompleteGamma (-1) (a / lk) =
      lk / a - Real.exp (a / lk) * Real.upperIncompleteGamma 0 (a / lk) := by
    have hmul : Real.exp (a / lk) * (lk / a * Real.exp (-(a / lk))) = lk / a := by
      rw [← mul_assoc, mul_comm (Real.exp (a / lk)), mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one]
    have hmul2 := congrArg (fun t ↦ Real.exp (a / lk) * t) hrec
    rw [mul_add, neg_one_mul, mul_neg, hmul] at hmul2; linarith
  rw [condMomZkSq_def, mul_assoc _ (Real.exp (a / lk)) (Real.upperIncompleteGamma (-1) (a / lk)),
    hneg1]
  field_simp [hlk.ne', ha.ne']; ring

/-- Integrability of $((w + 1) / (\mathrm{lk}\,w + a))^2$ under the unit-rate exponential law for
all positive $\mathrm{lk}, a > 0$. -/
theorem integrable_mobius_zk_sq {lk a : ℝ} (hlk : 0 < lk) (ha : 0 < a) :
    Integrable (fun w ↦ ((w + 1) / (lk * w + a)) ^ 2) (expMeasure 1) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine Integrable.of_mem_Icc 0 ((1 / lk + 1 / a) ^ 2) (by fun_prop) ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with w hw
  have hden : 0 < lk * w + a := add_pos (mul_pos hlk hw) ha
  have hbound : (w + 1) / (lk * w + a) ≤ 1 / lk + 1 / a := by
    have hw1 : w / (lk * w + a) ≤ 1 / lk := by rw [div_le_div_iff₀ hden hlk]; nlinarith
    have hw2 : 1 / (lk * w + a) ≤ 1 / a :=
      one_div_le_one_div_of_le ha (by linarith [mul_pos hlk hw])
    simpa [add_div] using add_le_add hw1 hw2
  exact ⟨sq_nonneg _, pow_le_pow_left₀ (div_nonneg (by linarith) hden.le) hbound 2⟩

/-- Closed-form second moment of the Möbius transform of a unit-rate exponential variable, valid
for all positive $\mathrm{lk}, a > 0$ (including $a = \mathrm{lk}$). -/
theorem integral_mobius_zk_sq {lk a : ℝ} (hlk : 0 < lk) (ha : 0 < a) :
    ∫ w, ((w + 1) / (lk * w + a)) ^ 2 ∂(expMeasure 1) = condMomZkSq lk a := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
  have h1 := integral_exp_neg_mul_linear_div_linear (a := 1) (b := lk) (c := a)
    zero_le_one hlk.le ha
  have h2 := integral_exp_neg_mul_linear_div_linear_sq (a := 1) (b := lk) (c := a) hlk.le ha
  have hint_exp : IntegrableOn (fun w : ℝ ↦ Real.exp (-w)) (Ioi 0) :=
    (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi one_pos
      (fun _ ↦ (1 : ℝ))).mp (integrable_const (1 : ℝ))
      |>.congr_fun (fun w _ ↦ by simp) measurableSet_Ioi
  have hint_exp_val : ∫ w in Ioi (0 : ℝ), Real.exp (-w) = 1 := by
    have hconst : ∫ w, (1 : ℝ) ∂expMeasure 1 = 1 := by simp
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos] at hconst
    simpa only [one_mul, smul_eq_mul, mul_one] using hconst
  have hsplit : ∀ w ∈ Ioi (0 : ℝ),
      ((1 : ℝ) * Real.exp (-(1 * w))) • ((w + 1) / (lk * w + a)) ^ 2 =
        (1 / a ^ 2) * Real.exp (-w) +
          (2 * (a - lk) / a ^ 2) * (Real.exp (-w) * (1 * w / (lk * w + a))) +
          ((a - lk) / a) ^ 2 * (Real.exp (-w) * (1 * w / (lk * w + a)) ^ 2) := by
    intro w (hw : 0 < w)
    have hden : lk * w + a ≠ 0 := (add_pos (mul_pos hlk hw) ha).ne'
    simp only [one_mul, smul_eq_mul]; field_simp [ha.ne', hden]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit]
  have h12 : IntegrableOn (fun w : ℝ ↦ (1 / a ^ 2) * Real.exp (-w) +
      (2 * (a - lk) / a ^ 2) * (Real.exp (-w) * (1 * w / (lk * w + a)))) (Ioi 0) :=
    (hint_exp.const_mul _).add (h1.1.const_mul _)
  rw [integral_add h12 (h2.1.const_mul _), integral_add (hint_exp.const_mul _) (h1.1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, hint_exp_val, h1.2, h2.2,
    ite_eq_right hlk.ne', ite_eq_right hlk.ne', condMomZkSq_eq_upperZero hlk ha]
  field_simp [hlk.ne', ha.ne']; ring

/-- Evaluating the second moment directly by integrating $x^2$ against `condPdfZk lk a` on
$(0, \infty)$ when $a \neq \mathrm{lk}$. -/
theorem integral_sq_condPdfZk {lk a : ℝ} (hlk : 0 < lk) (ha : 0 < a) (hne : a ≠ lk) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * condPdfZk lk a x = condMomZkSq lk a := by
  let φ : ℝ → ℝ := fun w ↦ (w + 1) / (lk * w + a)
  have hφ : Measurable φ := by dsimp only [φ]; fun_prop
  have hcomp : ∫ x, x ^ 2 ∂((expMeasure 1).map φ) = ∫ w, (φ w) ^ 2 ∂expMeasure 1 :=
    integral_map hφ.aemeasurable (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aestronglyMeasurable
  rw [map_mobius_zk_eq_withDensity hlk ha hne, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_condPdfZk lk a).aemeasurable (ae_of_all _ (condPdfZk_nonneg hlk ha)),
    integral_mobius_zk_sq hlk ha] at hcomp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    (by rw [condPdfZk_eq_zero_of_nonpos hlk ha (not_lt.mp hx), mul_zero] ) ]
  rw [← hcomp]; congr 1; ext x; rw [smul_eq_mul, mul_comm]

/-- Oriented interval-integral form of the conditional second moment of $z_k$ given $a_k$. -/
theorem intervalIntegral_sq_condPdfZk {lk a : ℝ} (hlk : 0 < lk) (ha : 0 < a) (hne : a ≠ lk) :
    ∫ x in (1 / lk)..(1 / a),
        x ^ 2 * ((lk - a) / (lk * x - 1) ^ 2) * Real.exp (-(1 - a * x) / (lk * x - 1)) =
      condMomZkSq lk a := by
  let q : ℝ → ℝ := fun x ↦
    x ^ 2 * ((lk - a) / (lk * x - 1) ^ 2) * Real.exp (-(1 - a * x) / (lk * x - 1))
  change ∫ x in (1 / lk)..(1 / a), q x = condMomZkSq lk a
  rw [← integral_sq_condPdfZk hlk ha hne]
  have hzero : ∀ x ∉ Ioc (min (1 / lk) (1 / a)) (max (1 / lk) (1 / a)),
      x ^ 2 * condPdfZk lk a x = 0 := fun x hx ↦ by
    rw [condPdfZk_eq_zero_outside_Ioc hx, mul_zero]
  have hIoc_sub : Ioc (min (1 / lk) (1 / a)) (max (1 / lk) (1 / a)) ⊆ Ioi 0 :=
    fun _ hx ↦ (lt_min (one_div_pos.mpr hlk) (one_div_pos.mpr ha)).trans hx.1
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hzero x fun h ↦ hx (hIoc_sub h)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_Ioc_eq_integral_Ioo]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hinv := one_div_lt_one_div_of_lt ha hlt
    rw [min_eq_left hinv.le, max_eq_right hinv.le, intervalIntegral.integral_of_le hinv.le,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [condPdfZk_eq_on_Ioo_of_lt hx]; dsimp only [q]; ring
  · have hinv := one_div_lt_one_div_of_lt hlk hgt
    rw [min_eq_right hinv.le, max_eq_left hinv.le, intervalIntegral.integral_symm,
      intervalIntegral.integral_of_le hinv.le, integral_Ioc_eq_integral_Ioo, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [condPdfZk_eq_on_Ioo_of_gt hx]; dsimp only [q]; ring

/-! ### 2. Marginal PDF of `a_k = ∑_{m ≠ k} |u_m|^2` -/

/-- Marginal probability density function of $a_k = \sum_{m \neq k} |u_m|^2$ under
$\mathcal{CN}(0, \Lambda)$. -/
def pdfAk {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) (a : ℝ) : ℝ :=
  if 0 < a then (lam k / ∏ j, lam j) * ∑ m ∈ Finset.univ.erase k,
    Real.exp (-a / lam m) / ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m) else 0

/-- Unfolding lemma for `pdfAk`. -/
theorem pdfAk_def {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) (a : ℝ) :
    pdfAk lam k a = if 0 < a then (lam k / ∏ j, lam j) * ∑ m ∈ Finset.univ.erase k,
      Real.exp (-a / lam m) / ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m)
      else 0 := by rfl

/-- Simplification of `pdfAk` for $a > 0$. -/
@[simp]
theorem pdfAk_of_pos {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) {a : ℝ} (ha : 0 < a) :
    pdfAk lam k a = (lam k / ∏ j, lam j) * ∑ m ∈ Finset.univ.erase k,
      Real.exp (-a / lam m) / ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m) := by
  rw [pdfAk_def, ite_eq_left ha]

/-- Simplification of `pdfAk` for $a \le 0$. -/
@[simp]
theorem pdfAk_of_nonpos {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) {a : ℝ} (ha : a ≤ 0) :
    pdfAk lam k a = 0 := by rw [pdfAk_def, ite_eq_right (not_lt.mpr ha)]

/-- Measurability of `pdfAk lam k`. -/
@[fun_prop]
theorem measurable_pdfAk {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) : Measurable (pdfAk lam k) := by
  rw [show pdfAk lam k = fun a : ℝ ↦ if 0 < a then (lam k / ∏ j, lam j) *
      ∑ m ∈ Finset.univ.erase k, Real.exp (-a / lam m) /
        ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m)
      else 0 from funext (pdfAk_def lam k)]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
      ((Real.continuous_exp.measurable.comp (measurable_id.neg.div_const _)).div_const _)))
    measurable_const

private lemma pdfAk_eq_hypoexponentialPDFReal {M : ℕ} {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ j, 0 < lam j) (k : Fin M) (a : ℝ) :
    pdfAk lam k a =
      TauCeti.Probability.hypoexponentialPDFReal
        (fun m : {m : Fin M // m ≠ k} ↦ (lam m.1)⁻¹) a := by
  let r : {m : Fin M // m ≠ k} → ℝ := fun m ↦ (lam m.1)⁻¹
  have hr_pos : ∀ m, 0 < r m := fun m ↦ inv_pos.mpr (hlam m.1)
  have hr_inj : Function.Injective r := fun _ _ h ↦ Subtype.ext (hinj (inv_injective h))
  rcases le_or_gt a 0 with ha | ha
  · rw [pdfAk_of_nonpos lam k ha, TauCeti.Probability.hypoexponentialPDFReal_of_nonpos r ha]
  · rw [pdfAk_of_pos lam k ha,
      TauCeti.Probability.hypoexponentialPDFReal_of_injective hr_pos hr_inj ha, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun m _ ↦ m.1)
      (fun m _ ↦ Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun m hm ↦ ⟨⟨m, (Finset.mem_erase.mp hm).1⟩, Finset.mem_univ _, rfl⟩) fun m _ ↦ ?_
    have hprod_erase : ∏ j ∈ Finset.univ.erase m, r j / (r j - r m) =
        ∏ l ∈ (Finset.univ.erase k).erase m.1, (1 / lam l) / (1 / lam l - 1 / lam m.1) := by
      refine Finset.prod_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun l hl ↦ ?_) (fun j _ ↦ by simp [r, one_div])
      · rw [Finset.mem_erase] at hj ⊢
        exact ⟨fun h ↦ hj.1 (Subtype.ext h), Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
      · rw [Finset.mem_erase] at hl
        exact ⟨⟨l, (Finset.mem_erase.mp hl.2).1⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ hl.1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
    rw [hprod_erase, Finset.prod_div_distrib]
    have hnum_prod : (1 / lam m.1) * ∏ l ∈ (Finset.univ.erase k).erase m.1, (1 / lam l) =
        lam k / ∏ j, lam j := by
      have hinv_prod : ∏ l ∈ Finset.univ.erase k, (1 / lam l) =
          (∏ l ∈ Finset.univ.erase k, lam l)⁻¹ := by
        simp_rw [one_div]; exact Finset.prod_inv_distrib (f := lam)
      rw [Finset.mul_prod_erase (Finset.univ.erase k) (fun l ↦ 1 / lam l)
          (Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩), hinv_prod,
        (Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ k)).symm]
      have hrest_ne : ∏ l ∈ Finset.univ.erase k, lam l ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ ↦ (hlam l).ne'
      field_simp [(hlam k).ne', hrest_ne]
    rw [show Real.exp (-(r m * a)) = Real.exp (-a / lam m.1) by congr 1; simp [r]; ring]
    calc r m * Real.exp (-a / lam m.1) *
          ((∏ l ∈ (Finset.univ.erase k).erase m.1, 1 / lam l) /
            ∏ l ∈ (Finset.univ.erase k).erase m.1, (1 / lam l - 1 / lam m.1))
        = ((1 / lam m.1) * ∏ l ∈ (Finset.univ.erase k).erase m.1, 1 / lam l) *
            Real.exp (-a / lam m.1) /
              ∏ l ∈ (Finset.univ.erase k).erase m.1, (1 / lam l - 1 / lam m.1) := by
            simp only [r, one_div]; ring
      _ = (lam k / ∏ j, lam j) * (Real.exp (-a / lam m.1) /
            ∏ l ∈ (Finset.univ.erase k).erase m.1, (1 / lam l - 1 / lam m.1)) := by
            rw [hnum_prod]; ring

/-- Nonnegativity of `pdfAk lam k` everywhere on `ℝ` for distinct positive eigenvalues. -/
theorem pdfAk_nonneg {M : ℕ} {lam : Fin M → ℝ} (hinj : Function.Injective lam)
    (hlam : ∀ j, 0 < lam j) (k : Fin M) (a : ℝ) : 0 ≤ pdfAk lam k a := by
  rw [pdfAk_eq_hypoexponentialPDFReal hinj hlam k a]
  exact TauCeti.Probability.hypoexponentialPDFReal_nonneg _ a

private lemma map_sum_expMeasure_eq_withDensity_pdfAk {n : ℕ} (hn : 1 ≤ n)
    {lam : Fin (n + 1) → ℝ} (hinj : Function.Injective lam) (hlam : ∀ j, 0 < lam j)
    (k : Fin (n + 1)) :
    (Measure.pi fun i : Fin n ↦ expMeasure (lam (k.succAbove i))⁻¹).map
        (fun y : Fin n → ℝ ↦ ∑ i, y i) =
      volume.withDensity (fun a ↦ ENNReal.ofReal (pdfAk lam k a)) := by
  rw [← TauCeti.Probability.hypoexponentialMeasure_eq_map
    fun i : Fin n ↦ inv_pos.mpr (hlam (k.succAbove i))]
  let e : Fin n ≃ {m : Fin (n + 1) // m ≠ k} :=
    Equiv.ofBijective (fun i ↦ ⟨k.succAbove i, k.succAbove_ne i⟩)
      ⟨fun _ _ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
        fun ⟨_, hm⟩ ↦ (Fin.exists_succAbove_eq hm).imp fun _ hi ↦ Subtype.ext hi⟩
  have _ : Nonempty {m : Fin (n + 1) // m ≠ k} :=
    ⟨⟨k.succAbove ⟨0, by omega⟩, k.succAbove_ne ⟨0, by omega⟩⟩⟩
  have hwith := TauCeti.Probability.hypoexponentialMeasure_eq_withDensity
    (r := fun m : {m : Fin (n + 1) // m ≠ k} ↦ (lam m.1)⁻¹)
  rw [show (fun i : Fin n ↦ (lam (k.succAbove i))⁻¹) =
      (fun m : {m : Fin (n + 1) // m ≠ k} ↦ (lam m.1)⁻¹) ∘ e from rfl,
    TauCeti.Probability.hypoexponentialMeasure_reindex _ e, hwith]
  congr 1; ext a
  rw [TauCeti.Probability.hypoexponentialPDF_eq_ofReal,
    pdfAk_eq_hypoexponentialPDFReal hinj hlam k a]

/-- Under $\mathcal{CN}(0, \Lambda)$ with $M \ge 2$ and distinct positive diagonal entries
$\lambda_j > 0$, the complementary sum $a_k(u) = \sum_{m \neq k} |u_m|^2$ has Lebesgue density
`pdfAk lam k`. -/
theorem map_rvAk_diagComplexGaussian_eq_withDensity {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ j, 0 < lam j) (k : Fin M) :
    (diagComplexGaussian lam).map (rvAk k) =
      volume.withDensity (fun a ↦ ENNReal.ofReal (pdfAk lam k a)) := by
  revert lam hinj hlam k
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ M)
  intro lam hinj hlam k
  have hcomp : rvAk k = (fun x : Fin (n + 1) → ℝ ↦ ∑ m ∈ Finset.univ.erase k, x m) ∘
      (fun u j ↦ ‖u j‖ ^ 2) := by ext u; dsimp only [Function.comp_apply]; rw [rvAk_def]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_normSq_diagComplexGaussian hlam]
  let ν := Measure.pi (fun j : Fin (n + 1) ↦ expMeasure (lam j)⁻¹)
  have _ : ∀ j : Fin (n + 1), IsProbabilityMeasure (expMeasure (lam j)⁻¹) := fun j ↦
    isProbabilityMeasure_expMeasure (inv_pos.mpr (hlam j))
  let proj : (Fin (n + 1) → ℝ) → (Fin n → ℝ) := fun x i ↦ x (k.succAbove i)
  have hproj_mp : MeasurePreserving proj ν
      (Measure.pi (fun i : Fin n ↦ expMeasure (lam (k.succAbove i))⁻¹)) :=
    MeasurePreserving.comp measurePreserving_snd
      (measurePreserving_piFinSuccAbove (fun j : Fin (n + 1) ↦ expMeasure (lam j)⁻¹) k)
  have hsum_eq : (fun x : Fin (n + 1) → ℝ ↦ ∑ m ∈ Finset.univ.erase k, x m) =
      (fun y : Fin n → ℝ ↦ ∑ i, y i) ∘ proj := by
    ext x
    have h1 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ k)
    have h2 := Fin.sum_univ_succAbove x k; dsimp only [Function.comp_apply, proj]; linarith
  rw [hsum_eq, ← Measure.map_map (by fun_prop) hproj_mp.measurable, hproj_mp.map_eq,
    map_sum_expMeasure_eq_withDensity_pdfAk (by omega) hinj hlam k]

/-! ### 3. Hypergeometric identities, Gamma-Laplace integrals, and `𝔼[z_k²]` -/

private lemma one_sub_mul_one_sub_pos {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < 1 - t * (1 - r) := by
  have : 1 - t * (1 - r) = (1 - t) + t * r := by ring
  nlinarith [mul_nonneg ht0 hr.le]

private lemma hasDerivAt_log_one_sub_mul {r z t : ℝ} (hr : 0 < r) (hz : z = 1 - r)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 - z * s)) (-z / (1 - t * z)) t := by
  have hpos : 0 < 1 - z * t := by
    rw [hz]; simpa [mul_comm t (1 - r)] using one_sub_mul_one_sub_pos hr ht0 ht1
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 - z * s) (-z) t := by
    simpa using ((hasDerivAt_id t).const_mul z).const_sub (1 : ℝ)
  convert hlin.log hpos.ne' using 1; rw [mul_comm t z]

private lemma intervalIntegrable_poly_div_one_sub {r : ℝ} (hr : 0 < r) {p : ℝ → ℝ}
    (hp : Continuous p) :
    IntervalIntegrable (fun t : ℝ ↦ p t * (1 - t * (1 - r))⁻¹) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht ↦ by
    have hinv : ContinuousAt (fun s : ℝ ↦ (1 - s * (1 - r))⁻¹) t :=
      ContinuousAt.inv₀ (by fun_prop) (one_sub_mul_one_sub_pos hr ht.1 ht.2).ne'
    exact (hp.continuousAt.mul hinv).continuousWithinAt

private lemma rpow_neg_one_eq_inv (r : ℝ) (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t * (1 - t * (1 - r)) ^ (-1 : ℝ) =
      ∫ t in (0 : ℝ)..1, f t * (1 - t * (1 - r))⁻¹ :=
  intervalIntegral.integral_congr fun t _ ↦ (by simp only [Real.rpow_neg_one])

private lemma eulerHypergeom_one_one_two {r : ℝ} (hr : 0 < r) :
    eulerHypergeom 1 1 2 (1 - r) = if r = 1 then 1 else -Real.log r / (1 - r) := by
  rw [eulerHypergeom_def]; norm_num
  rw [show ∫ t in (0 : ℝ)..1, (1 - t * (1 - r)) ^ (-1 : ℝ) =
      ∫ t in (0 : ℝ)..1, (1 - t * (1 - r))⁻¹ by
    simpa only [one_mul] using rpow_neg_one_eq_inv r (fun _ ↦ 1)]
  split_ifs with hr1
  · subst hr1; simp
  · have hz : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -Real.log (1 - (1 - r) * s) / (1 - r))
          (1 - t * (1 - r))⁻¹ t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      convert ((hasDerivAt_log_one_sub_mul hr rfl ht.1 ht.2).neg).div_const (1 - r) using 1
      field_simp [hz, (one_sub_mul_one_sub_pos hr ht.1 ht.2).ne']
    have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t * (1 - r))⁻¹) volume 0 1 := by
      simpa using intervalIntegrable_poly_div_one_sub hr
        (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [mul_one, mul_zero, sub_zero, Real.log_one, zero_div, neg_zero,
      show 1 - (1 - r) = r by ring]

private lemma eulerHypergeom_one_one_three {r : ℝ} (hr : 0 < r) :
    eulerHypergeom 1 1 3 (1 - r) =
      if r = 1 then 1 else 2 * (r * Real.log r + (1 - r)) / (1 - r) ^ 2 := by
  rw [eulerHypergeom_def]; norm_num; rw [rpow_neg_one_eq_inv r (fun t ↦ 1 - t)]
  split_ifs with hr1
  · subst hr1; simp only [sub_self, mul_zero, sub_zero, inv_one, mul_one]
    have hi : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 := continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, integral_id]; norm_num
  · let z : ℝ := 1 - r; have hz : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    have hz_def : z = 1 - r := rfl
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s / z + ((1 - z) / z ^ 2) * Real.log (1 - z * s))
          ((1 - t) * (1 - t * z)⁻¹) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
      convert (hid.div_const z).fun_add
        ((hasDerivAt_log_one_sub_mul hr hz_def ht.1 ht.2).const_mul ((1 - z) / z ^ 2)) using 1
      dsimp only [z]; field_simp [sub_ne_zero.mpr (Ne.symm hr1),
        (one_sub_mul_one_sub_pos hr ht.1 ht.2).ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_poly_div_one_sub hr (continuous_const.sub continuous_id))]
    simp only [mul_one, mul_zero, sub_zero, Real.log_one, zero_div, add_zero,
      show 1 - (1 - r) = r by ring, z]; field_simp [hz]; ring

private lemma eulerHypergeom_one_two_three {r : ℝ} (hr : 0 < r) :
    eulerHypergeom 1 2 3 (1 - r) =
      if r = 1 then 1 else 2 * (-Real.log r - (1 - r)) / (1 - r) ^ 2 := by
  rw [eulerHypergeom_def]; norm_num; rw [rpow_neg_one_eq_inv r (fun t ↦ t)]
  split_ifs with hr1
  · subst hr1; simp only [sub_self, mul_zero, sub_zero, inv_one, mul_one, integral_id]; norm_num
  · let z : ℝ := 1 - r; have hz : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    have hz_def : z = 1 - r := rfl
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -s / z - (1 / z ^ 2) * Real.log (1 - z * s))
          (t * (1 - t * z)⁻¹) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
      convert ((hid.neg).div_const z).fun_sub
        ((hasDerivAt_log_one_sub_mul hr hz_def ht.1 ht.2).const_mul (1 / z ^ 2)) using 1
      dsimp only [z]; field_simp [sub_ne_zero.mpr (Ne.symm hr1),
        (one_sub_mul_one_sub_pos hr ht.1 ht.2).ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_poly_div_one_sub hr continuous_id)]
    simp only [mul_one, mul_zero, sub_zero, Real.log_one, neg_zero, zero_div,
      show 1 - (1 - r) = r by ring, z]; field_simp [hz]; ring

private lemma eulerHypergeom_one_two_four {r : ℝ} (hr : 0 < r) :
    eulerHypergeom 1 2 4 (1 - r) = if r = 1 then 1
      else 6 * ((1 - r) ^ 2 / 2 + r * (1 - r) + r * Real.log r) / (1 - r) ^ 3 := by
  rw [eulerHypergeom_def]; norm_num; rw [rpow_neg_one_eq_inv r (fun t ↦ t * (1 - t))]
  split_ifs with hr1
  · subst hr1; simp only [sub_self, mul_zero, sub_zero, inv_one, mul_one]
    have hi : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 := continuous_id.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2) volume 0 1 :=
      (continuous_id.pow 2).intervalIntegrable 0 1
    rw [show (fun t : ℝ ↦ t * (1 - t)) = fun t : ℝ ↦ t - t ^ 2 by ext t; ring,
      intervalIntegral.integral_sub hi hi2, integral_id, integral_pow]; norm_num
  · let z : ℝ := 1 - r; have hz : z ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    have hz_def : z = 1 - r := rfl
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * z) + ((1 - z) / z ^ 2) * s +
            ((1 - z) / z ^ 3) * Real.log (1 - z * s))
          (t * (1 - t) * (1 - t * z)⁻¹) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * z)) (t / z) t := by
        convert (hasDerivAt_pow 2 t).div_const (2 * z) using 1; field_simp [hz]; ring
      have h2 : HasDerivAt (fun s : ℝ ↦ ((1 - z) / z ^ 2) * s) ((1 - z) / z ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul ((1 - z) / z ^ 2)
      convert (h1.fun_add h2).fun_add
        ((hasDerivAt_log_one_sub_mul hr hz_def ht.1 ht.2).const_mul ((1 - z) / z ^ 3)) using 1
      dsimp only [z]; field_simp [sub_ne_zero.mpr (Ne.symm hr1),
        (one_sub_mul_one_sub_pos hr ht.1 ht.2).ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_poly_div_one_sub hr (continuous_id.mul (continuous_const.sub
        continuous_id)))]
    simp only [one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      mul_zero, add_zero, sub_zero, Real.log_one, show 1 - (1 - r) = r by ring, z]
    field_simp [hz]

private lemma hypergeom_combo_eq {r : ℝ} (hr : 0 < r) :
    r * (1 + eulerHypergeom 1 1 2 (1 - r) - eulerHypergeom 1 1 3 (1 - r)) +
      r ^ 2 * ((1 / 3) * eulerHypergeom 1 2 4 (1 - r) - eulerHypergeom 1 2 3 (1 - r)) =
      if r = 1 then 1 / 3
      else r * ((1 - r) * (2 - 3 * (1 - r)) +
        ((1 - r) ^ 2 - 4 * (1 - r) + 2) * Real.log r) / (1 - r) ^ 3 := by
  rw [eulerHypergeom_one_one_two hr, eulerHypergeom_one_one_three hr,
    eulerHypergeom_one_two_three hr, eulerHypergeom_one_two_four hr]
  split_ifs with hr1
  · subst hr1; norm_num
  · field_simp [sub_ne_zero.mpr (Ne.symm hr1)]; ring

private lemma integrableOn_and_integral_pow_exp_neg_div (n : ℕ) {lm : ℝ} (hlm : 0 < lm) :
    IntegrableOn (fun a : ℝ ↦ a ^ n * Real.exp (-a / lm)) (Ioi 0) ∧
      ∫ a in Ioi (0 : ℝ), a ^ n * Real.exp (-a / lm) = (n.factorial : ℝ) * lm ^ (n + 1) := by
  have h0 := Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (n : ℝ) + 1) (c := 1 / lm)
    (a := 0) (by positivity) (one_div_pos.mpr hlm) le_rfl
  have hcongr : ∀ a : ℝ, a ^ n * Real.exp (-a / lm) =
      a ^ ((n : ℝ) + 1 - 1) * Real.exp (-((1 / lm) * a)) := fun a ↦ by
    rw [add_sub_cancel_right, Real.rpow_natCast, neg_div, div_eq_mul_inv, mul_comm a lm⁻¹,
      one_div]
  refine ⟨h0.congr_fun (fun a _ ↦ (hcongr a).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ hcongr a,
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by positivity) (one_div_pos.mpr hlm),
    Real.Gamma_nat_eq_factorial, Real.rpow_neg (one_div_pos.mpr hlm).le,
    show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    one_div_pow, one_div, inv_inv, mul_comm]

private lemma integrableOn_and_integral_pow_exp_upperGammaZero (n : ℕ) {lk lm : ℝ}
    (hlk : 0 < lk) (hlm : 0 < lm) :
    IntegrableOn (fun a : ℝ ↦
        a ^ n * Real.exp (-a / lm) * Real.exp (a / lk) * Real.upperIncompleteGamma 0 (a / lk))
      (Ioi 0) ∧
      IntegrableOn (fun u : ℝ ↦ u⁻¹ * ((n.factorial : ℝ) / (1 / lm + (u - 1) / lk) ^ (n + 1)))
        (Ioi 1) ∧
      ∫ a in Ioi (0 : ℝ),
          a ^ n * Real.exp (-a / lm) * Real.exp (a / lk) *
            Real.upperIncompleteGamma 0 (a / lk) =
        ∫ u in Ioi (1 : ℝ), u⁻¹ * ((n.factorial : ℝ) / (1 / lm + (u - 1) / lk) ^ (n + 1)) := by
  let F : ℝ × ℝ → ℝ := fun z ↦
    z.1 ^ n * Real.exp (-z.1 / lm) * (z.2⁻¹ * Real.exp (-((z.1 / lk) * (z.2 - 1))))
  have hF_meas : AEStronglyMeasurable F
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ)))) :=
    (((measurable_fst.pow_const n).mul
      (Real.continuous_exp.measurable.comp (measurable_fst.neg.div_const lm))).mul
      (measurable_snd.inv.mul (Real.continuous_exp.measurable.comp
        (((measurable_fst.div_const lk).mul
          (measurable_snd.sub_const 1)).neg)))).aestronglyMeasurable
  have hF_eq : ∀ u a : ℝ, F (a, u) =
      u⁻¹ * (a ^ ((n : ℝ) + 1 - 1) * Real.exp (-((1 / lm + (u - 1) / lk) * a))) := fun u a ↦ by
    dsimp only [F]; rw [add_sub_cancel_right, Real.rpow_natCast]
    have hexp : Real.exp (-a / lm) * Real.exp (-((a / lk) * (u - 1))) =
        Real.exp (-((1 / lm + (u - 1) / lk) * a)) := by rw [← Real.exp_add]; congr 1; ring
    calc a ^ n * Real.exp (-a / lm) * (u⁻¹ * Real.exp (-((a / lk) * (u - 1))))
        = u⁻¹ * (a ^ n * (Real.exp (-a / lm) * Real.exp (-((a / lk) * (u - 1))))) := by ring
      _ = u⁻¹ * (a ^ n * Real.exp (-((1 / lm + (u - 1) / lk) * a))) := by rw [hexp]
  have hslice_int : ∀ u ∈ Ioi (1 : ℝ), IntegrableOn (fun a : ℝ ↦ F (a, u)) (Ioi 0) :=
    fun u (hu : 1 < u) ↦ IntegrableOn.congr_fun
      ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := (n : ℝ) + 1)
        (c := 1 / lm + (u - 1) / lk) (a := 0) (by positivity)
        (add_pos (one_div_pos.mpr hlm) (div_pos (sub_pos.mpr hu) hlk)) le_rfl).const_mul u⁻¹)
      (fun a _ ↦ (hF_eq u a).symm) measurableSet_Ioi
  have hslice_u : ∀ u ∈ Ioi (1 : ℝ), ∫ a in Ioi (0 : ℝ), F (a, u) =
      u⁻¹ * ((n.factorial : ℝ) / (1 / lm + (u - 1) / lk) ^ (n + 1)) := fun u (hu : 1 < u) ↦ by
    let c : ℝ := 1 / lm + (u - 1) / lk
    have hc : 0 < c := add_pos (one_div_pos.mpr hlm) (div_pos (sub_pos.mpr hu) hlk)
    rw [setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ hF_eq u a, integral_const_mul,
      Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by positivity) hc,
      Real.Gamma_nat_eq_factorial, Real.rpow_neg hc.le,
      show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]; ring
  have hF_prod : IntegrableOn F (Ioi (0 : ℝ) ×ˢ Ioi (1 : ℝ)) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, integrable_prod_iff' hF_meas]
    refine ⟨(ae_restrict_mem measurableSet_Ioi).mono hslice_int, ?_⟩
    let c₀ : ℝ := min (1 / lm) (1 / lk)
    have hc₀ : 0 < c₀ := lt_min (one_div_pos.mpr hlm) (one_div_pos.mpr hlk)
    have hdom : IntegrableOn (fun u : ℝ ↦ ((n.factorial : ℝ) / c₀ ^ (n + 1)) * u ^ (-(n + 2 : ℝ)))
        (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(n + 2 : ℝ) < -1) zero_lt_one).const_mul _
    refine hdom.mono' (AEStronglyMeasurable.integral_prod_right' hF_meas.norm.prod_swap) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hcongr_norm : ∫ a in Ioi (0 : ℝ), ‖F (a, u)‖ = ∫ a in Ioi (0 : ℝ), F (a, u) :=
      setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) ↦ Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg ha.le _) (Real.exp_nonneg _))
          (mul_nonneg (inv_nonneg.mpr hu0.le) (Real.exp_nonneg _)))
    rw [hcongr_norm, hslice_u u hu]
    have hden_ge : c₀ * u ≤ 1 / lm + (u - 1) / lk := by
      have h1 : c₀ ≤ 1 / lm := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / lm) (1 / lk)) (sub_nonneg.mpr hu.le)
      change min (1 / lm) (1 / lk) * (u - 1) ≤ (1 / lk) * (u - 1) at h2
      linarith [show (1 / lk) * (u - 1) = (u - 1) / lk by ring]
    have hden_pow : (c₀ * u) ^ (n + 1) ≤ (1 / lm + (u - 1) / lk) ^ (n + 1) :=
      pow_le_pow_left₀ (mul_pos hc₀ hu0).le hden_ge (n + 1)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hu0.le) (div_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (add_pos (one_div_pos.mpr hlm) (div_pos (sub_pos.mpr hu) hlk)).le _)))]
    have hrpow_eq : u⁻¹ / (c₀ * u) ^ (n + 1) = (1 / c₀ ^ (n + 1)) * u ^ (-(n + 2 : ℝ)) := by
      rw [mul_pow, Real.rpow_neg hu0.le, show (n + 2 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_succ]; field_simp [hu0.ne', hc₀.ne']; ring
    calc u⁻¹ * ((n.factorial : ℝ) / (1 / lm + (u - 1) / lk) ^ (n + 1))
        = (n.factorial : ℝ) * (u⁻¹ / (1 / lm + (u - 1) / lk) ^ (n + 1)) := by ring
      _ ≤ (n.factorial : ℝ) * (u⁻¹ / (c₀ * u) ^ (n + 1)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (inv_nonneg.mpr hu0.le) (pow_pos (mul_pos hc₀ hu0) _)
            hden_pow) (Nat.cast_nonneg _)
      _ = ((n.factorial : ℝ) / c₀ ^ (n + 1)) * u ^ (-(n + 2 : ℝ)) := by rw [hrpow_eq]; ring
  have hF_prod' : Integrable F
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hF_prod
  have hslice_a : ∀ a ∈ Ioi (0 : ℝ), ∫ u in Ioi (1 : ℝ), F (a, u) =
      a ^ n * Real.exp (-a / lm) * Real.exp (a / lk) * Real.upperIncompleteGamma 0 (a / lk) := by
    intro a (ha : 0 < a)
    have h0 := Real.integral_Ioi_one_rpow_mul_exp_neg_mul 0 (div_pos ha hlk)
    rw [Real.scaledUpperGamma_def, neg_zero, Real.rpow_zero, one_mul] at h0
    have hcongr : ∫ u in Ioi (1 : ℝ), F (a, u) =
        (a ^ n * Real.exp (-a / lm) * Real.exp (a / lk)) *
          ∫ u in Ioi (1 : ℝ), u ^ ((0 : ℝ) - 1) * Real.exp (-((a / lk) * u)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [zero_sub, Real.rpow_neg_one]
      have hexp : Real.exp (a / lk) * Real.exp (-((a / lk) * u)) =
          Real.exp (-((a / lk) * (u - 1))) := by rw [← Real.exp_add]; congr 1; ring
      dsimp only [F]; rw [← hexp]; ring
    rw [hcongr, h0]
  refine ⟨IntegrableOn.congr_fun hF_prod'.integral_prod_left hslice_a measurableSet_Ioi,
    IntegrableOn.congr_fun hF_prod'.integral_prod_right hslice_u measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hslice_a,
    ← setIntegral_congr_fun measurableSet_Ioi hslice_u,
    ← setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) F hF_prod,
    ← setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (Ioi (0 : ℝ)) (Ioi (1 : ℝ)) F,
    setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun z : ℝ × ℝ ↦ F z.swap) hF_prod.swap]
  simp only [Prod.swap_prod_mk]

private lemma hasDerivAt_log_inv_linear {A B u : ℝ} (hu0 : 0 < u) (harg : 0 < B + A / u)
    (hk_ne : A ≠ 0) (c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * Real.log (B + A / t) / A) (-c / (u * (A + B * u))) u := by
  have harg_d : HasDerivAt (fun t : ℝ ↦ B + A / t) (-A / u ^ 2) u := by
    rw [show (fun t : ℝ ↦ B + A / t) = fun t ↦ B + A * t⁻¹ from rfl]
    convert ((hasDerivAt_inv hu0.ne').const_mul A).const_add B using 1; ring
  convert ((harg_d.log harg.ne').const_mul c).div_const A using 1
  rw [show B + A / u = (A + B * u) / u by field_simp [hu0.ne']; ring]
  field_simp [hu0.ne', hk_ne]

private lemma tendsto_log_inv_linear {A B : ℝ} (hB : 0 < B) (c : ℝ) :
    Tendsto (fun u : ℝ ↦ c * Real.log (B + A / u)) atTop (𝓝 (c * Real.log B)) := by
  have hlim : Tendsto (fun u : ℝ ↦ B + A / u) atTop (𝓝 (B + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at hlim
  exact ((Real.continuousAt_log hB.ne').tendsto.comp hlim).const_mul c

private lemma log_one_div_sub_log_one_div {lk lm : ℝ} (hlk : 0 < lk) (hlm : 0 < lm) :
    Real.log (1 / lm) - Real.log (1 / lk) = -Real.log (lm / lk) := by
  rw [← Real.log_div (one_div_pos.mpr hlm).ne' (one_div_pos.mpr hlk).ne',
    show (1 / lm) / (1 / lk) = (lm / lk)⁻¹ by field_simp [hlm.ne', hlk.ne'], Real.log_inv]

private lemma integral_Ioi_one_inv_mul_linear_inv {lk lm : ℝ} (hlk : 0 < lk) (hlm : 0 < lm)
    (hint_u : IntegrableOn (fun u : ℝ ↦ u⁻¹ * ((1 : ℝ) / (1 / lm + (u - 1) / lk) ^ 1))
      (Ioi 1)) :
    ∫ u in Ioi (1 : ℝ), u⁻¹ * ((1 : ℝ) / (1 / lm + (u - 1) / lk) ^ 1) =
      if lm = lk then lk else -lm * Real.log (lm / lk) / (1 - lm / lk) := by
  let A : ℝ := 1 / lm - 1 / lk; let B : ℝ := 1 / lk
  have hB : 0 < B := one_div_pos.mpr hlk
  have hlin : ∀ u : ℝ, 1 / lm + (u - 1) / lk = A + B * u := fun u ↦ by dsimp only [A, B]; ring
  have hAB_pos : ∀ u ∈ Ici (1 : ℝ), 0 < A + B * u := fun u hu ↦ by
    rw [← hlin u]
    exact add_pos_of_pos_of_nonneg (one_div_pos.mpr hlm) (div_nonneg (sub_nonneg.mpr hu) hlk.le)
  split_ifs with hmk
  · subst hmk
    have hcongr : ∀ u ∈ Ioi (1 : ℝ), u⁻¹ * ((1 : ℝ) / (1 / lm + (u - 1) / lm) ^ 1) =
        lm * u ^ (-2 : ℝ) := fun u (hu : 1 < u) ↦ by
      have hu0 : 0 < u := zero_lt_one.trans hu
      rw [show (1 : ℝ) / lm + (u - 1) / lm = u / lm by ring, pow_one, one_div_div,
        show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      field_simp [hu0.ne', hlm.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) zero_lt_one]; norm_num
  · have hA : A ≠ 0 := fun h0 ↦ hmk (inv_injective
      (by simpa only [one_div] using sub_eq_zero.mp h0))
    let H : ℝ → ℝ := fun u ↦ -Real.log (B + A / u) / A
    have hderiv : ∀ u ∈ Ici (1 : ℝ),
        HasDerivAt H (u⁻¹ * ((1 : ℝ) / (1 / lm + (u - 1) / lk) ^ 1)) u := fun u hu ↦ by
      have hu0 : 0 < u := zero_lt_one.trans_le hu
      have harg : 0 < B + A / u := by
        rw [show B + A / u = (A + B * u) / u by field_simp [hu0.ne']; ring]
        exact div_pos (hAB_pos u hu) hu0
      convert hasDerivAt_log_inv_linear hu0 harg hA (-1) using 1
      · ext t; ring
      · rw [hlin u, pow_one]; field_simp [hu0.ne', hA, (hAB_pos u hu).ne']
    have htend : Tendsto H atTop (𝓝 (-Real.log B / A)) := by
      simpa [H, neg_mul, one_mul] using (tendsto_log_inv_linear (A := A) hB (-1)).div_const A
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_u htend]; dsimp only [H]
    rw [show B + A / 1 = 1 / lm by dsimp only [A, B]; ring,
      show -Real.log B / A - -Real.log (1 / lm) / A =
        (Real.log (1 / lm) - Real.log B) / A by ring, log_one_div_sub_log_one_div hlk hlm]
    dsimp only [A]; field_simp [hlm.ne', hlk.ne', sub_ne_zero.mpr hmk]

private lemma integral_Ioi_one_inv_mul_linear_inv_cube {lk lm : ℝ} (hlk : 0 < lk) (hlm : 0 < lm)
    (hint_u : IntegrableOn (fun u : ℝ ↦ u⁻¹ * ((2 : ℝ) / (1 / lm + (u - 1) / lk) ^ 3))
      (Ioi 1)) :
    ∫ u in Ioi (1 : ℝ), u⁻¹ * ((2 : ℝ) / (1 / lm + (u - 1) / lk) ^ 3) =
      if lm = lk then (2 / 3) * lk ^ 3
      else lm ^ 3 * (-2 * Real.log (lm / lk) - 2 * (1 - lm / lk) - (1 - lm / lk) ^ 2) /
        (1 - lm / lk) ^ 3 := by
  let A : ℝ := 1 / lm - 1 / lk; let B : ℝ := 1 / lk
  have hB : 0 < B := one_div_pos.mpr hlk
  have hlin : ∀ u : ℝ, 1 / lm + (u - 1) / lk = A + B * u := fun u ↦ by dsimp only [A, B]; ring
  have hAB_pos : ∀ u ∈ Ici (1 : ℝ), 0 < A + B * u := fun u hu ↦ by
    rw [← hlin u]
    exact add_pos_of_pos_of_nonneg (one_div_pos.mpr hlm) (div_nonneg (sub_nonneg.mpr hu) hlk.le)
  split_ifs with hmk
  · subst hmk
    have hcongr : ∀ u ∈ Ioi (1 : ℝ), u⁻¹ * ((2 : ℝ) / (1 / lm + (u - 1) / lm) ^ 3) =
        (2 * lm ^ 3) * u ^ (-4 : ℝ) := fun u (hu : 1 < u) ↦ by
      have hu0 : 0 < u := zero_lt_one.trans hu
      rw [show (1 : ℝ) / lm + (u - 1) / lm = u / lm by ring,
        show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      field_simp [hu0.ne', hlm.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_rpow_of_lt (a := (-4 : ℝ)) (c := 1) (by norm_num) zero_lt_one]; norm_num; ring
  · have hA : A ≠ 0 := fun h0 ↦ hmk (inv_injective
      (by simpa only [one_div] using sub_eq_zero.mp h0))
    let H : ℝ → ℝ := fun u ↦
      -2 * Real.log (B + A / u) / A ^ 3 + 2 / (A ^ 2 * (A + B * u)) + 1 / (A * (A + B * u) ^ 2)
    have hderiv : ∀ u ∈ Ici (1 : ℝ),
        HasDerivAt H (u⁻¹ * ((2 : ℝ) / (1 / lm + (u - 1) / lk) ^ 3)) u := fun u hu ↦ by
      have hu0 : 0 < u := zero_lt_one.trans_le hu
      have hAB0 : A + B * u ≠ 0 := (hAB_pos u hu).ne'
      have harg : 0 < B + A / u := by
        rw [show B + A / u = (A + B * u) / u by field_simp [hu0.ne']; ring]
        exact div_pos (hAB_pos u hu) hu0
      have h1 : HasDerivAt (fun t : ℝ ↦ -2 * Real.log (B + A / t) / A ^ 3)
          ((2 / (u * (A + B * u))) / A ^ 2) u := by
        convert (hasDerivAt_log_inv_linear hu0 harg hA (-2)).div_const (A ^ 2) using 1
        · ext t; rw [div_div, ← pow_succ']
        · ring
      have hlin' : HasDerivAt (fun t : ℝ ↦ A + B * t) B u := by
        simpa using ((hasDerivAt_id u).const_mul B).const_add A
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 / (A ^ 2 * (A + B * t)))
          (-2 * B / (A ^ 2 * (A + B * u) ^ 2)) u := by
        rw [show (fun t : ℝ ↦ 2 / (A ^ 2 * (A + B * t))) =
          fun t ↦ (2 / A ^ 2) * (A + B * t)⁻¹ from funext fun t ↦ (by field_simp [hA])]
        convert (hlin'.inv hAB0).const_mul (2 / A ^ 2) using 1; field_simp [hA, hAB0]
      have h3 : HasDerivAt (fun t : ℝ ↦ 1 / (A * (A + B * t) ^ 2))
          (-2 * B / (A * (A + B * u) ^ 3)) u := by
        rw [show (fun t : ℝ ↦ 1 / (A * (A + B * t) ^ 2)) =
          fun t ↦ (1 / A) * ((A + B * t) ^ 2)⁻¹ from funext fun t ↦ (by field_simp [hA])]
        convert ((hlin'.fun_pow 2).inv (pow_ne_zero 2 hAB0)).const_mul (1 / A) using 1
        field_simp [hA, hAB0]; ring
      convert (h1.add h2).add h3 using 1; rw [hlin u]; field_simp [hu0.ne', hA, hAB0]; ring
    have htend : Tendsto H atTop (𝓝 (-2 * Real.log B / A ^ 3)) := by
      have hlog := (tendsto_log_inv_linear (A := A) hB (-2)).div_const (A ^ 3)
      have hAB_top : Tendsto (fun u : ℝ ↦ A + B * u) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hB)
      have hterm2 : Tendsto (fun u : ℝ ↦ 2 / (A ^ 2 * (A + B * u))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_const_nhds.pos_mul_atTop (sq_pos_of_ne_zero hA) hAB_top)
      have hterm3 : Tendsto (fun u : ℝ ↦ 1 / (A * (A + B * u) ^ 2)) atTop (𝓝 0) := by
        have hsq := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hAB_top
        rcases lt_or_gt_of_ne hA with hAn | hAp
        · exact tendsto_const_nhds.div_atBot (tendsto_const_nhds.neg_mul_atTop hAn hsq)
        · exact tendsto_const_nhds.div_atTop (tendsto_const_nhds.pos_mul_atTop hAp hsq)
      simpa only [add_zero, H] using (hlog.add hterm2).add hterm3
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_u htend]; dsimp only [H]
    rw [show B + A / 1 = 1 / lm by dsimp only [A, B]; ring,
      show A + B * 1 = 1 / lm by dsimp only [A, B]; ring,
      show -2 * Real.log B / A ^ 3 - (-2 * Real.log (1 / lm) / A ^ 3 +
          2 / (A ^ 2 * (1 / lm)) + 1 / (A * (1 / lm) ^ 2)) =
        2 * (Real.log (1 / lm) - Real.log B) / A ^ 3 - 2 * lm / A ^ 2 - lm ^ 2 / A by
        field_simp [hlm.ne', hA]; ring, log_one_div_sub_log_one_div hlk hlm]
    dsimp only [A]; field_simp [hlm.ne', hlk.ne', sub_ne_zero.mpr hmk]

private def condMomRem (lk a : ℝ) : ℝ :=
  -1 / lk ^ 2 + a / lk ^ 3 +
    ((lk ^ 2 - a ^ 2) / lk ^ 4) * Real.exp (a / lk) * Real.upperIncompleteGamma 0 (a / lk)

private lemma condMomRem_integrable_and_integral {lk lm : ℝ} (hlk : 0 < lk) (hlm : 0 < lm) :
    IntegrableOn (fun a : ℝ ↦ Real.exp (-a / lm) * condMomRem lk a) (Ioi 0) ∧
      lk * ∫ a in Ioi (0 : ℝ), Real.exp (-a / lm) * condMomRem lk a =
        (lm / lk) * (1 + eulerHypergeom 1 1 2 (1 - lm / lk) -
            eulerHypergeom 1 1 3 (1 - lm / lk)) +
          (lm / lk) ^ 2 * ((1 / 3) * eulerHypergeom 1 2 4 (1 - lm / lk) -
            eulerHypergeom 1 2 3 (1 - lm / lk)) := by
  have he0 := integrableOn_and_integral_pow_exp_neg_div 0 hlm
  have he1 := integrableOn_and_integral_pow_exp_neg_div 1 hlm
  have hg0 := integrableOn_and_integral_pow_exp_upperGammaZero 0 hlk hlm
  have hg2 := integrableOn_and_integral_pow_exp_upperGammaZero 2 hlk hlm
  let f₀ : ℝ → ℝ := fun a ↦ (-1 / lk ^ 2) * (a ^ 0 * Real.exp (-a / lm))
  let f₁ : ℝ → ℝ := fun a ↦ (1 / lk ^ 3) * (a ^ 1 * Real.exp (-a / lm))
  let f₂ : ℝ → ℝ := fun a ↦ (1 / lk ^ 2) *
    (a ^ 0 * Real.exp (-a / lm) * Real.exp (a / lk) * Real.upperIncompleteGamma 0 (a / lk))
  let f₃ : ℝ → ℝ := fun a ↦ (1 / lk ^ 4) *
    (a ^ 2 * Real.exp (-a / lm) * Real.exp (a / lk) * Real.upperIncompleteGamma 0 (a / lk))
  have hf₀ : IntegrableOn f₀ (Ioi 0) := he0.1.const_mul _
  have hf₁ : IntegrableOn f₁ (Ioi 0) := he1.1.const_mul _
  have hf₂ : IntegrableOn f₂ (Ioi 0) := hg0.1.const_mul _
  have hf₃ : IntegrableOn f₃ (Ioi 0) := hg2.1.const_mul _
  have hf₀₁ : IntegrableOn (fun a ↦ f₀ a + f₁ a) (Ioi 0) := Integrable.add hf₀ hf₁
  have hf₂₃ : IntegrableOn (fun a ↦ f₂ a - f₃ a) (Ioi 0) := Integrable.sub hf₂ hf₃
  have hsplit : ∀ a : ℝ, Real.exp (-a / lm) * condMomRem lk a =
      (f₀ a + f₁ a) + (f₂ a - f₃ a) := fun a ↦ by
    dsimp only [condMomRem, f₀, f₁, f₂, f₃]; simp only [pow_zero, pow_one, one_mul]
    field_simp [hlk.ne']
  refine ⟨(hf₀₁.add hf₂₃).congr_fun (fun a _ ↦ (hsplit a).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ hsplit a,
    integral_add hf₀₁ hf₂₃, integral_add hf₀ hf₁, integral_sub hf₂ hf₃]
  dsimp only [f₀, f₁, f₂, f₃]
  have hg0_val : ∫ u in Ioi (1 : ℝ),
      u⁻¹ * (((0 : ℕ).factorial : ℝ) / (1 / lm + (u - 1) / lk) ^ (0 + 1)) =
      if lm = lk then lk else -lm * Real.log (lm / lk) / (1 - lm / lk) := by
    simpa only [Nat.factorial_zero, Nat.cast_one, zero_add] using
      integral_Ioi_one_inv_mul_linear_inv hlk hlm
        (by simpa only [Nat.factorial_zero, Nat.cast_one, zero_add] using hg0.2.1)
  have hg2_val : ∫ u in Ioi (1 : ℝ),
      u⁻¹ * (((2 : ℕ).factorial : ℝ) / (1 / lm + (u - 1) / lk) ^ (2 + 1)) =
      if lm = lk then (2 / 3) * lk ^ 3
      else lm ^ 3 * (-2 * Real.log (lm / lk) - 2 * (1 - lm / lk) - (1 - lm / lk) ^ 2) /
        (1 - lm / lk) ^ 3 := by
    simpa only [Nat.factorial_two, Nat.cast_ofNat] using
      integral_Ioi_one_inv_mul_linear_inv_cube hlk hlm
        (by simpa only [Nat.factorial_two, Nat.cast_ofNat] using hg2.2.1)
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    he0.2, he1.2, hg0.2.2, hg2.2.2, hg0_val, hg2_val, hypergeom_combo_eq (div_pos hlm hlk)]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, zero_add, pow_one, one_mul]
  by_cases hmk : lm = lk
  · subst hmk; rw [div_self hlm.ne', ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    field_simp [hlm.ne']; ring
  · have hdiv_ne : lm / lk ≠ 1 := fun h ↦ hmk ((div_eq_one_iff_eq hlk.ne').mp h)
    rw [ite_eq_right hmk, ite_eq_right hmk, ite_eq_right hdiv_ne]
    field_simp [hlk.ne', hlm.ne', sub_ne_zero.mpr hdiv_ne.symm]; ring

private lemma sum_inv_prod_erase_eq_zero {M : ℕ} (hM : 3 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (k : Fin M) :
    ∑ m ∈ Finset.univ.erase k,
        (1 : ℝ) / ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m) = 0 := by
  revert lam hinj k
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ M)
  intro lam hinj k
  have hn : 2 ≤ n := by omega
  let c : Fin n → ℝ := fun i ↦ 1 / lam (k.succAbove i)
  have hc : Function.Injective c := fun i j h ↦
    Fin.succAbove_right_injective (hinj (inv_injective (by simpa [c, one_div] using h)))
  have hlag := sum_pow_div_prod_sub hc (by omega : 0 < n)
  rw [ite_eq_right (by omega)] at hlag
  have hflip : ∑ i : Fin n, (1 : ℝ) / ∏ j ∈ Finset.univ.erase i, (c j - c i) = 0 := by
    have hterm : ∀ i : Fin n, (1 : ℝ) / ∏ j ∈ Finset.univ.erase i, (c j - c i) =
        (-1 : ℝ) ^ (n - 1) * (c i ^ 0 / ∏ j ∈ Finset.univ.erase i, (c i - c j)) := fun i ↦ by
      have hcard : #(Finset.univ.erase i) = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hprod_neg : ∏ j ∈ Finset.univ.erase i, (c j - c i) =
          (-1 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, (c i - c j) := by
        rw [← hcard, ← Finset.prod_neg]; exact Finset.prod_congr rfl fun j _ ↦ by ring
      have hsign : ((-1 : ℝ) ^ (n - 1))⁻¹ = (-1 : ℝ) ^ (n - 1) := by
        rcases neg_one_pow_eq_or ℝ (n - 1) with h1 | h1 <;> rw [h1] <;> norm_num
      rw [hprod_neg, pow_zero, one_div, mul_inv, hsign, one_div]
    simp_rw [hterm, ← Finset.mul_sum, hlag, mul_zero]
  rw [← hflip]; symm
  refine Finset.sum_bij (fun i _ ↦ k.succAbove i)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨k.succAbove_ne i, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
    (fun m hm ↦ (Fin.exists_succAbove_eq (Finset.mem_erase.mp hm).1).imp fun i hi ↦
      ⟨Finset.mem_univ _, hi⟩) fun i _ ↦ ?_
  congr 1
  refine Finset.prod_bij (fun j _ ↦ k.succAbove j) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) (fun l hl ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_erase] at hj ⊢
    exact ⟨fun h ↦ hj.1 (Fin.succAbove_right_injective h),
      Finset.mem_erase.mpr ⟨k.succAbove_ne j, Finset.mem_univ _⟩⟩
  · rw [Finset.mem_erase] at hl
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hl.2).1
    exact ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ hl.1 (by rw [← hj, h]), Finset.mem_univ _⟩, hj⟩

private lemma integrableOn_and_integral_pdfAk_mul_condMomZkSq {M : ℕ} (hM : 3 ≤ M)
    {lam : Fin M → ℝ} (hinj : Function.Injective lam) (hlam : ∀ j, 0 < lam j) (k : Fin M) :
    IntegrableOn (fun a : ℝ ↦ pdfAk lam k a * condMomZkSq (lam k) a) (Ioi 0) ∧
      ∫ a in Ioi (0 : ℝ), pdfAk lam k a * condMomZkSq (lam k) a =
        (∑ m ∈ Finset.univ.erase k, Real.log (lam m) / ((∏ j, lam j) *
            ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) +
        (∑ m ∈ Finset.univ.erase k, (lam m * (1 + eulerHypergeom 1 1 2 (1 - eigRatio lam m k) -
            eulerHypergeom 1 1 3 (1 - eigRatio lam m k))) / (lam k * (∏ j, lam j) *
            ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) +
        (∑ m ∈ Finset.univ.erase k, (lam m ^ 2 / (lam k ^ 2 * (∏ j, lam j) *
            ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) *
          ((1 / 3) * eulerHypergeom 1 2 4 (1 - eigRatio lam m k) -
            eulerHypergeom 1 2 3 (1 - eigRatio lam m k))) := by
  let s := Finset.univ.erase k; let lk : ℝ := lam k; let P : ℝ := ∏ j, lam j
  let d : Fin M → ℝ := fun m ↦ 1 / ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m)
  have hlk : 0 < lk := hlam k; have hP : 0 < P := Finset.prod_pos fun j _ ↦ hlam j
  have hd_sum : ∑ m ∈ s, d m = 0 := sum_inv_prod_erase_eq_zero hM hinj k
  have hsing_int : IntegrableOn (fun a : ℝ ↦
      (1 / P) * ((∑ m ∈ s, d m * Real.exp (-a / lam m)) / a)) (Ioi 0) :=
    (integrableOn_sum_exp_div_self s d lam (fun m _ ↦ hlam m) hd_sum).const_mul (1 / P)
  have hsing_val : ∫ a in Ioi (0 : ℝ),
      (1 / P) * ((∑ m ∈ s, d m * Real.exp (-a / lam m)) / a) =
      ∑ m ∈ s, Real.log (lam m) /
        (P * ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m)) := by
    rw [integral_const_mul, integral_Ioi_sum_exp_div_self s d lam (fun m _ ↦ hlam m) hd_sum,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [d]; ring
  have hrem_int : IntegrableOn (fun a : ℝ ↦
      (lk / P) * ∑ m ∈ s, d m * (Real.exp (-a / lam m) * condMomRem lk a)) (Ioi 0) :=
    Integrable.const_mul (integrable_finsetSum s fun m _ ↦
      (condMomRem_integrable_and_integral hlk (hlam m)).1.const_mul (d m)) (lk / P)
  have hrem_val : ∫ a in Ioi (0 : ℝ),
      (lk / P) * ∑ m ∈ s, d m * (Real.exp (-a / lam m) * condMomRem lk a) =
      (∑ m ∈ s, (lam m * (1 + eulerHypergeom 1 1 2 (1 - eigRatio lam m k) -
          eulerHypergeom 1 1 3 (1 - eigRatio lam m k))) /
          (lk * P * ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) +
      (∑ m ∈ s, (lam m ^ 2 /
          (lk ^ 2 * P * ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) *
          ((1 / 3) * eulerHypergeom 1 2 4 (1 - eigRatio lam m k) -
            eulerHypergeom 1 2 3 (1 - eigRatio lam m k))) := by
    rw [integral_const_mul, integral_finsetSum s fun m _ ↦
        (condMomRem_integrable_and_integral hlk (hlam m)).1.const_mul (d m),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : lk * ∫ a in Ioi (0 : ℝ), Real.exp (-a / lam m) * condMomRem lk a =
        (lam m / lk) * (1 + eulerHypergeom 1 1 2 (1 - eigRatio lam m k) -
            eulerHypergeom 1 1 3 (1 - eigRatio lam m k)) +
          (lam m / lk) ^ 2 * ((1 / 3) * eulerHypergeom 1 2 4 (1 - eigRatio lam m k) -
            eulerHypergeom 1 2 3 (1 - eigRatio lam m k)) := by
      simpa only [eigRatio_def] using (condMomRem_integrable_and_integral hlk (hlam m)).2
    rw [integral_const_mul, show (lk / P) * (d m * ∫ a in Ioi (0 : ℝ),
        Real.exp (-a / lam m) * condMomRem lk a) = (d m / P) * (lk * ∫ a in Ioi (0 : ℝ),
        Real.exp (-a / lam m) * condMomRem lk a) by ring, hm]
    dsimp only [d]; generalize ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m) = D
    ring
  have hsplit : ∀ a ∈ Ioi (0 : ℝ), pdfAk lam k a * condMomZkSq lk a =
      (1 / P) * ((∑ m ∈ s, d m * Real.exp (-a / lam m)) / a) +
        (lk / P) * ∑ m ∈ s, d m * (Real.exp (-a / lam m) * condMomRem lk a) := by
    intro a (ha : 0 < a)
    rw [pdfAk_of_pos lam k ha, condMomZkSq_eq_upperZero hlk ha]
    have hrem : 1 / (lk * a) - 1 / lk ^ 2 + a / lk ^ 3 +
        ((lk ^ 2 - a ^ 2) / lk ^ 4) * Real.exp (a / lk) *
          Real.upperIncompleteGamma 0 (a / lk) = 1 / (lk * a) + condMomRem lk a := by
      dsimp only [condMomRem]; ring
    have hsum_eq : ∑ m ∈ s, Real.exp (-a / lam m) /
        ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m) =
        ∑ m ∈ s, d m * Real.exp (-a / lam m) :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp only [d]; ring
    rw [hrem, hsum_eq, mul_add]
    congr 1
    · dsimp only [lk, P]; field_simp [(hlam k).ne', hP.ne', ha.ne']
    · rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
  refine ⟨(hsing_int.add hrem_int).congr_fun (fun a ha ↦ (hsplit a ha).symm) measurableSet_Ioi,
    ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add hsing_int hrem_int,
    hsing_val, hrem_val, add_assoc]

private lemma integrable_and_integral_rvZk_sq_aux {n : ℕ} (hn : 2 ≤ n)
    {lam : Fin (n + 1) → ℝ} (hinj : Function.Injective lam) (hlam : ∀ j, 0 < lam j)
    (k : Fin (n + 1)) :
    Integrable (fun ubar ↦ rvZk lam k ubar ^ 2) (stdComplexGaussian (n + 1)) ∧
      ∫ ubar, rvZk lam k ubar ^ 2 ∂stdComplexGaussian (n + 1) =
        ∫ a in Ioi (0 : ℝ), pdfAk lam k a * condMomZkSq (lam k) a := by
  let w_map : (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℝ) := fun ubar j ↦ ‖ubar j‖ ^ 2
  have hw_map_meas : Measurable w_map := by dsimp only [w_map]; fun_prop
  let f_w : (Fin (n + 1) → ℝ) → ℝ := fun w ↦
    ((w k + 1) / (lam k * w k + ∑ m ∈ Finset.univ.erase k, lam m * w m)) ^ 2
  have hf_w_meas : Measurable f_w := by dsimp only [f_w]; fun_prop
  have hcomp_rv : (fun ubar : Fin (n + 1) → ℂ ↦ rvZk lam k ubar ^ 2) = f_w ∘ w_map := by
    ext ubar; dsimp only [Function.comp_apply, f_w, w_map]
    rw [rvZk_def, diagQuadForm_def,
      ← Finset.add_sum_erase Finset.univ (fun j ↦ lam j * ‖ubar j‖ ^ 2) (Finset.mem_univ k)]
  let ν := Measure.pi (fun _ : Fin (n + 1) ↦ expMeasure 1)
  have hmap_w : (stdComplexGaussian (n + 1)).map w_map = ν := map_normSq_stdComplexGaussian (n + 1)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) k
  let μ₁ : Measure ℝ := expMeasure 1
  let μ₂ := Measure.pi (fun _ : Fin n ↦ expMeasure 1)
  have _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure μ₂ := by dsimp [μ₂]; infer_instance
  have he_mp : MeasurePreserving e ν (μ₁.prod μ₂) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ expMeasure 1) k
  let g : (Fin n → ℝ) → ℝ := fun w' ↦ ∑ i : Fin n, lam (k.succAbove i) * w' i
  have hg_meas : Measurable g := by dsimp only [g]; fun_prop
  let μ_a : Measure ℝ := volume.withDensity (fun a ↦ ENNReal.ofReal (pdfAk lam k a))
  have hμ_a_law : μ₂.map g = μ_a := by
    let scale : (Fin n → ℝ) → (Fin n → ℝ) := fun w' i ↦ lam (k.succAbove i) * w' i
    rw [show g = (fun y : Fin n → ℝ ↦ ∑ i, y i) ∘ scale by ext; rfl,
      ← Measure.map_map (by fun_prop) (by dsimp only [scale]; fun_prop)]
    have hmap_scale : μ₂.map scale =
        Measure.pi (fun i : Fin n ↦ (expMeasure 1).map (lam (k.succAbove i) * ·)) :=
      Measure.pi_map_pi fun i ↦ by fun_prop
    have hmap_exp : ∀ i : Fin n, (expMeasure 1).map (lam (k.succAbove i) * ·) =
        expMeasure (lam (k.succAbove i))⁻¹ := fun i ↦ by
      rw [TauCeti.Probability.expMeasure_map_const_mul (hlam (k.succAbove i)), one_div]
    simp_rw [hmap_exp] at hmap_scale
    rw [hmap_scale, map_sum_expMeasure_eq_withDensity_pdfAk (by omega) hinj hlam k]
  have _ : IsProbabilityMeasure μ_a := by rw [← hμ_a_law]; infer_instance
  have hae_pos_a : ∀ᵐ a ∂μ_a, 0 < a := by
    rw [← hμ_a_law, ae_map_iff hg_meas.aemeasurable measurableSet_Ioi]
    have hae_pos_w : ∀ᵐ w' ∂μ₂, ∀ i : Fin n, 0 < w' i := ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) i).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_pos_expMeasure 1)
    filter_upwards [hae_pos_w] with w' hw'
    have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact Finset.sum_pos (fun i _ ↦ mul_pos (hlam (k.succAbove i)) (hw' i)) Finset.univ_nonempty
  let H : ℝ × ℝ → ℝ := fun q ↦ ((q.1 + 1) / (lam k * q.1 + q.2)) ^ 2
  have hH_meas : Measurable H := by dsimp only [H]; fun_prop
  have hfg : ∀ p : ℝ × (Fin n → ℝ), f_w (e.symm p) = H (Prod.map id g p) := fun ⟨w_k, w'⟩ ↦ by
    dsimp only [f_w, H, Prod.map_apply, id_eq, g]
    have he1 : e.symm (w_k, w') k = w_k := by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have he_sum : ∑ m ∈ Finset.univ.erase k, lam m * e.symm (w_k, w') m =
        ∑ i : Fin n, lam (k.succAbove i) * w' i := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun j ↦ lam j * e.symm (w_k, w') j) (Finset.mem_univ k)
      have h2 := Fin.sum_univ_succAbove (fun j ↦ lam j * e.symm (w_k, w') j) k
      have he_succ : ∀ i : Fin n, e.symm (w_k, w') (k.succAbove i) = w' i := fun i ↦ by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      simp_rw [he1, he_succ] at h1 h2; linarith
    rw [he1, he_sum]
  have hprod_mp : MeasurePreserving (Prod.map id g) (μ₁.prod μ₂) (μ₁.prod μ_a) :=
    (MeasurePreserving.id μ₁).prod ⟨hg_meas, hμ_a_law⟩
  have hstep1 : Integrable (fun ubar ↦ rvZk lam k ubar ^ 2) (stdComplexGaussian (n + 1)) ↔
      Integrable H (μ₁.prod μ_a) := by
    rw [hcomp_rv, ← integrable_map_measure hf_w_meas.aestronglyMeasurable hw_map_meas.aemeasurable,
      hmap_w, ← he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding]
    simp_rw [Function.comp_def, hfg]
    rw [show (fun x ↦ H (Prod.map id g x)) = H ∘ Prod.map id g from rfl,
      ← integrable_map_measure hH_meas.aestronglyMeasurable
        (measurable_id.prodMap hg_meas).aemeasurable, hprod_mp.map_eq]
  have hstep2 : ∫ ubar, rvZk lam k ubar ^ 2 ∂stdComplexGaussian (n + 1) =
      ∫ q, H q ∂(μ₁.prod μ_a) := by
    rw [hcomp_rv, show f_w ∘ w_map = fun x ↦ f_w (w_map x) from rfl,
      ← integral_map hw_map_meas.aemeasurable hf_w_meas.aestronglyMeasurable, hmap_w,
      ← he_mp.symm.integral_comp' f_w]
    simp_rw [hfg]
    rw [← integral_map (measurable_id.prodMap hg_meas).aemeasurable hH_meas.aestronglyMeasurable,
      hprod_mp.map_eq]
  have hpdf_int := (integrableOn_and_integral_pdfAk_mul_condMomZkSq (by omega : 3 ≤ n + 1)
    hinj hlam k).1
  have hprod_int : Integrable H (μ₁.prod μ_a) := by
    rw [integrable_prod_iff' hH_meas.aestronglyMeasurable]
    refine ⟨hae_pos_a.mono fun a ha ↦ integrable_mobius_zk_sq (hlam k) ha, ?_⟩
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_pdfAk lam k).aemeasurable (ae_of_all _ (pdfAk_nonneg hinj hlam k))]
    have hcomp_eq : (Ioi (0 : ℝ)).indicator (fun a : ℝ ↦ pdfAk lam k a * condMomZkSq (lam k) a) =
        fun a : ℝ ↦ pdfAk lam k a • ∫ w, ‖H (w, a)‖ ∂μ₁ := by
      ext a
      by_cases ha : 0 < a
      · rw [indicator_of_mem (Set.mem_Ioi.mpr ha), smul_eq_mul]
        congr 1
        rw [show (fun w : ℝ ↦ ‖H (w, a)‖) = fun w : ℝ ↦ H (w, a) from
          funext fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)]
        exact (integral_mobius_zk_sq (hlam k) ha).symm
      · rw [indicator_of_notMem (Set.mem_Ioi.not.mpr ha), pdfAk_of_nonpos lam k (not_lt.mp ha),
          zero_smul]
    rwa [← hcomp_eq, integrable_indicator_iff measurableSet_Ioi]
  refine ⟨hstep1.mpr hprod_int, ?_⟩
  rw [hstep2, integral_prod_symm H hprod_int,
    TauCeti.Probability.integral_withDensity_ofReal (measurable_pdfAk lam k).aemeasurable
      (ae_of_all _ (pdfAk_nonneg hinj hlam k)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ)) fun a ha ↦
      (by rw [pdfAk_of_nonpos lam k (not_lt.mp (Set.mem_Ioi.not.mp ha)), zero_smul] ) ]
  refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) ↦ ?_
  rw [smul_eq_mul, integral_mobius_zk_sq (hlam k) ha]

/-- Square-integrability of $z_k$ under $\mathcal{CN}(0, I_M)$ when $M \ge 3$ and the diagonal
covariance entries $\lambda_j > 0$ are pairwise distinct. -/
theorem integrable_rvZk_sq {M : ℕ} (hM : 3 ≤ M) {lam : Fin M → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ j, 0 < lam j) (k : Fin M) :
    Integrable (fun ubar ↦ rvZk lam k ubar ^ 2) (stdComplexGaussian M) := by
  revert lam hinj hlam k; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ M)
  intro lam hinj hlam k; exact (integrable_and_integral_rvZk_sq_aux (by omega) hinj hlam k).1

/-- Closed-form unconditional second moment $\mathbb{E}[z_k^2]$ under $\mathcal{CN}(0, I_M)$
when $M \ge 3$ and the diagonal covariance entries $\lambda_j > 0$ are pairwise distinct. -/
theorem expect_rvZk_sq {M : ℕ} (hM : 3 ≤ M) {lam : Fin M → ℝ} (hinj : Function.Injective lam)
    (hlam : ∀ j, 0 < lam j) (k : Fin M) :
    ∫ ubar, rvZk lam k ubar ^ 2 ∂stdComplexGaussian M =
      (∑ m ∈ Finset.univ.erase k, Real.log (lam m) / ((∏ j, lam j) *
          ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) +
      (∑ m ∈ Finset.univ.erase k, (lam m * (1 + eulerHypergeom 1 1 2 (1 - eigRatio lam m k) -
          eulerHypergeom 1 1 3 (1 - eigRatio lam m k))) / (lam k * (∏ j, lam j) *
          ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) +
      (∑ m ∈ Finset.univ.erase k, (lam m ^ 2 / (lam k ^ 2 * (∏ j, lam j) *
          ∏ l ∈ (Finset.univ.erase k).erase m, (1 / lam l - 1 / lam m))) *
        ((1 / 3) * eulerHypergeom 1 2 4 (1 - eigRatio lam m k) -
          eulerHypergeom 1 2 3 (1 - eigRatio lam m k))) := by
  revert lam hinj hlam k; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ M)
  intro lam hinj hlam k
  rw [(integrable_and_integral_rvZk_sq_aux (by omega) hinj hlam k).2]
  exact (integrableOn_and_integral_pdfAk_mul_condMomZkSq hM hinj hlam k).2

end Papers.arxiv_2108_03721

end
