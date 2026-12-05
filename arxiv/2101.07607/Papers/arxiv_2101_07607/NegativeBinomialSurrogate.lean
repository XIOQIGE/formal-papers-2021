module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierpaolo De Blasi, Ramsés H. Mena, Igor Prünster, "Asymptotic behavior of the number of distinct
values in a sample from the geometric stick-breaking process", arXiv:2101.07607 (2021-01-19),
https://arxiv.org/abs/2101.07607. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_07607.KernelFunction
public import Papers.arxiv_2101_07607.NegativeBinomialWeights
public import Papers.arxiv_2101_07607.Occupancy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Negative Binomial ($s = 3$) Surrogate Integral and Slice Estimates

This module formalizes the uniform mixing prior on $(0, 1)$, the continuous inverse surrogate
$m(x) = \int_{\tilde{x}}^1 m(x, p)\,\mathrm{d}p$ for the negative binomial ($s = 3$) stick-breaking
model, its floor-sandwich bounds $m(x) \le \vec{\nu}(x) \le m(x) + 1$, the threshold-slice
bound (Equation `\eqref{eq:pier2}`), and the logarithmic kernel integral expansion
$r(X) = \int_0^X \log(1 + (X - t) f(t)) f(t)\,\mathrm{d}t = X \log X - X + O(\log X)$
(Equation `\eqref{eq:pier4}`) from Section 4 of De Blasi, Mena, and Prünster
(`arXiv:2101.07607v1`).

## Main declarations

- `Papers.«arxiv-2101.07607».uniformUnitMeasure`: Lebesgue probability measure restricted to
  $(0, 1)$.
- `Papers.«arxiv-2101.07607».nb3Surrogate`: continuous inverse surrogate
  $m(x) = \int_{\tilde{x}}^1 m(x, p)\,\mathrm{d}p$.
- `Papers.«arxiv-2101.07607».meanTailCount_nb3_eq_integral`,
  `Papers.«arxiv-2101.07607».nb3Surrogate_le_meanTailCount`,
  `Papers.«arxiv-2101.07607».meanTailCount_le_nb3Surrogate_add_one`:
  integral representation and floor-sandwich bounds $m(x) \le \vec{\nu}(x) \le m(x) + 1$.
- `Papers.«arxiv-2101.07607».isBigO_nb3_threshold_slice`:
  threshold-slice bound $\int_x^{\tilde{x}} \frac{\log(x/p)}{\log(1-p)}\,\mathrm{d}p = O(1)$
  as $x \to 0^+$ (Eq. `\eqref{eq:pier2}`).
- `Papers.«arxiv-2101.07607».nb3LogIntegral` and
  `Papers.«arxiv-2101.07607».isBigO_nb3LogIntegral_sub`:
  logarithmic kernel integral $r(X) = \int_0^X \log(1 + (X - t) f(t)) f(t)\,\mathrm{d}t =
  X \log X - X + O(\log X)$ as $X \to \infty$ (Eq. `\eqref{eq:pier4}`).

## Source correspondence

* `knasymptotics-210119.tex` (`arXiv:2101.07607v1`):
  - Uniform prior and surrogate sandwich (Section 4, lines 743–755, 789–808):
    `uniformUnitMeasure`, `uniformUnitMeasure_def`, `nb3Surrogate`, `nb3Surrogate_def`,
    `meanTailCount_nb3_eq_integral`, `nb3Surrogate_le_meanTailCount`,
    `meanTailCount_le_nb3Surrogate_add_one`, `nb3Surrogate_eq_split`,
    `integral_log_div_log_one_sub_eq_gsbFracIntegral`,
    `isBigO_integral_log_div_log_one_sub`.
  - Equation `\label{eq:pier2}` (Section 4, lines 810–833): `isBigO_nb3_threshold_slice`.
  - Equation `\label{eq:pier4}` (Section 4, lines 876–933): `nb3LogIntegral`,
    `nb3LogIntegral_def`, `isBigO_nb3LogIntegral_sub`.

## Formalization notes

None.
-/

public section

open Asymptotics Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2101_07607

/-! ### 1. Uniform Prior on `(0, 1)`, Surrogate Sandwich, and Integral Decomposition -/

/-- Lebesgue probability measure on $(0, 1)$, modeling $p \sim \mathrm{Uniform}(0, 1)$. -/
@[expose] noncomputable def uniformUnitMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

/-- Definitional unfolding of `uniformUnitMeasure`. -/
lemma uniformUnitMeasure_def : uniformUnitMeasure = volume.restrict (Ioo (0 : ℝ) 1) := rfl

instance instIsProbabilityMeasureUniformUnitMeasure : IsProbabilityMeasure uniformUnitMeasure :=
  ⟨by simp [uniformUnitMeasure_def, Real.volume_Ioo]⟩

/-- Continuous surrogate $m(x) = \int_{\tilde{x}}^1 m(x, p)\,\mathrm{d}p$ for the mean counting
tail of the negative binomial ($s = 3$) stick-breaking model under $p \sim \mathrm{Uniform}(0, 1)$.
-/
@[expose] noncomputable def nb3Surrogate (x : ℝ) : ℝ :=
  ∫ p in Ioo (nb3Threshold x) 1, nb3Inv x p

/-- Definitional unfolding of `nb3Surrogate`. -/
lemma nb3Surrogate_def (x : ℝ) :
    nb3Surrogate x = ∫ p in Ioo (nb3Threshold x) 1, nb3Inv x p := rfl

/-- Measurability of the $j$-th negative binomial ($s = 3$) weight in $p \in \mathbb{R}$. -/
lemma measurable_nb3Weight (j : ℕ) : Measurable (fun p : ℝ ↦ nb3Weight p j) := by
  have heq : (fun p : ℝ ↦ nb3Weight p j) =
      fun p : ℝ ↦ p * (1 - p) ^ j * (1 + ((j : ℝ) + 1) * p) / 2 :=
    funext fun p ↦ nb3Weight_def p j
  rw [heq]
  fun_prop

/-- Almost surely under `uniformUnitMeasure`, the negative binomial ($s = 3$) weights are
nonnegative and sum to $1$. -/
lemma ae_nb3Weight_nonneg_hasSum :
    ∀ᵐ p ∂uniformUnitMeasure, (∀ j, 0 ≤ nb3Weight p j) ∧ HasSum (nb3Weight p) 1 := by
  rw [uniformUnitMeasure_def, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun p hp ↦
    ⟨fun j ↦ nb3Weight_nonneg (Ioo_subset_Icc_self hp) j, hasSum_nb3Weight hp⟩

private lemma neg_log_one_sub_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < -log (1 - p) :=
  neg_pos.mpr (log_neg (sub_pos.mpr hp1) (sub_lt_self 1 hp0))

private lemma le_neg_log_one_sub {p : ℝ} (hp1 : p < 1) : p ≤ -log (1 - p) := by
  linarith [log_le_sub_one_of_pos (sub_pos.mpr hp1)]

private lemma log_div_log_one_sub_nonneg {x p : ℝ} (hx0 : 0 < x) (hxp : x ≤ p) (hp1 : p < 1) :
    0 ≤ log (x / p) / log (1 - p) := by
  have hp0 : 0 < p := hx0.trans_le hxp
  have hnum : log (x / p) = -log (p / x) := by rw [← inv_div, log_inv]
  rw [hnum, neg_div, ← div_neg]
  exact div_nonneg (log_nonneg ((one_le_div hx0).mpr hxp)) (neg_log_one_sub_pos hp0 hp1).le

private lemma volume_Ioo_lt_top (a b : ℝ) : volume (Ioo a b) < ⊤ := by
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top

private lemma nb3Inv_le_neg_log_of_ge {x p : ℝ} (hx0 : 0 < x) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hle : x ≤ p * (1 + p) / 2) (hp_ge : 1 - exp (-2) ≤ p) :
    nb3Inv x p ≤ -log x := by
  set m : ℝ := nb3Inv x p
  have hm_nn : 0 ≤ m := nb3Inv_nonneg hx0 hp hle
  have hspec := nb3Inv_eq_spec hx0 hp hle
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hle_exp : 1 - p ≤ exp (-2) := by linarith
  have hpow : (1 - p) ^ m ≤ exp (-2 * m) :=
    (rpow_le_rpow h1p_pos.le hle_exp hm_nn).trans_eq (by rw [← exp_mul])
  have hpoly : (1 + p + p * m) / 2 ≤ exp m := by
    have : p * m ≤ 1 * m := mul_le_mul_of_nonneg_right hp.2.le hm_nn
    linarith [hp.2, add_one_le_exp m]
  have hpoly_nn : 0 ≤ (1 + p + p * m) / 2 := by
    have : 0 ≤ p * m := mul_nonneg hp.1.le hm_nn
    linarith [hp.1]
  have hprod : x ≤ exp (-m) := by
    calc
      x = p * ((1 - p) ^ m * ((1 + p + p * m) / 2)) := by linarith [hspec]
      _ ≤ 1 * (exp (-2 * m) * exp m) :=
        mul_le_mul hp.2.le (mul_le_mul hpow hpoly hpoly_nn (exp_pos _).le)
          (mul_nonneg (rpow_nonneg h1p_pos.le m) hpoly_nn) zero_le_one
      _ = exp (-m) := by rw [one_mul, ← exp_add]; congr 1; ring
  have hlog := log_le_log hx0 hprod
  rw [log_exp] at hlog; linarith

/-- Integrability of $p \mapsto m(x, p)$ on $(\tilde{x}, 1)$ for $x \in (0, 1)$. -/
lemma integrableOn_nb3Inv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (nb3Inv x) (Ioo (nb3Threshold x) 1) volume := by
  set b : ℝ := max (nb3Threshold x) (1 - exp (-2))
  have hb_lt_one : b < 1 := max_lt (nb3Threshold_lt_one hx.2) (by linarith [exp_pos (-2)])
  have hcont_Icc : ContinuousOn (nb3Inv x) (Icc (nb3Threshold x) b) :=
    (continuousOn_nb3Inv hx).mono fun p hp ↦ ⟨hp.1, hp.2.trans_lt hb_lt_one⟩
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Icc
  refine IntegrableOn.of_bound (volume_Ioo_lt_top _ _) (measurable_nb3Inv x).aestronglyMeasurable
    (max M₁ (max (-log x) 0)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨(nb3Threshold_pos hx.1).trans hp.1, hp.2⟩
  have hle : x ≤ p * (1 + p) / 2 := (nb3Threshold_le_iff hp_Ioo.1.le).mp hp.1.le
  rw [Real.norm_eq_abs, abs_of_nonneg (nb3Inv_nonneg hx.1 hp_Ioo hle)]
  by_cases hpb : p ≤ b
  · have hnorm := hM₁ p ⟨hp.1.le, hpb⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (nb3Inv_nonneg hx.1 hp_Ioo hle)] at hnorm
    exact hnorm.trans (le_max_left _ _)
  · push Not at hpb
    exact (nb3Inv_le_neg_log_of_ge hx.1 hp_Ioo hle ((le_max_right _ _).trans hpb.le)).trans
      ((le_max_left _ _).trans (le_max_right _ _))

private lemma integrableOn_tailCountFixed_nb3 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun p : ℝ ↦ tailCountFixed (nb3Weight p) x)
      (Ioo (nb3Threshold x) 1) volume := by
  refine ((integrableOn_nb3Inv hx).add
    (integrableOn_const (hs := (volume_Ioo_lt_top _ _).ne) (C := (1 : ℝ)))).mono' ?_ ?_
  · have hint := (integrable_tailCountFixed measurable_nb3Weight
      ae_nb3Weight_nonneg_hasSum hx.1).aestronglyMeasurable
    rw [uniformUnitMeasure_def] at hint
    exact hint.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left (nb3Threshold_pos hx.1).le)
      le_rfl)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
    have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨(nb3Threshold_pos hx.1).trans hp.1, hp.2⟩
    rw [tailCountFixed_def, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (nb3Inv_le_card_and_card_le hx.1 hp_Ioo
      ((nb3Threshold_le_iff hp_Ioo.1.le).mp hp.1.le)).2

/-- Integral representation of the mean counting tail on $(0, 1)$:
$\vec{\nu}(x) = \int_{\tilde{x}}^1 \vec{\nu}(x, p)\,\mathrm{d}p$ for $x \in (0, 1)$. -/
theorem meanTailCount_nb3_eq_integral {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    meanTailCount uniformUnitMeasure nb3Weight x =
      ∫ p in Ioo (nb3Threshold x) 1, tailCountFixed (nb3Weight p) x := by
  rw [meanTailCount_def, uniformUnitMeasure_def]
  have hae : (fun p : ℝ ↦ tailCountFixed (nb3Weight p) x) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (Ioo (nb3Threshold x) 1).indicator (fun p : ℝ ↦ tailCountFixed (nb3Weight p) x) := by
    change ∀ᵐ p ∂volume.restrict (Ioo (0 : ℝ) 1), _
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hne : ∀ᵐ p ∂volume, p ≠ nb3Threshold x := ae_iff.mpr (by simp)
    refine hne.mono fun p hp_ne hp_Ioo ↦ ?_
    by_cases hp_gt : nb3Threshold x < p
    · simp [Set.indicator_of_mem (show p ∈ Ioo (nb3Threshold x) 1 from ⟨hp_gt, hp_Ioo.2⟩)]
    · push Not at hp_gt
      have hlt : p * (1 + p) / 2 < x :=
        (lt_nb3Threshold_iff hp_Ioo.1.le).mp (lt_of_le_of_ne hp_gt hp_ne)
      simp [Set.indicator_of_notMem
        (show p ∉ Ioo (nb3Threshold x) 1 from fun h ↦ not_lt.mpr hp_gt h.1),
        tailCountFixed_def, nb3Weight_ge_eq_empty hp_Ioo hlt]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left (nb3Threshold_pos hx.1).le)]

/-- Lower surrogate bound $m(x) \le \vec{\nu}(x)$ for $x \in (0, 1)$. -/
theorem nb3Surrogate_le_meanTailCount {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    nb3Surrogate x ≤ meanTailCount uniformUnitMeasure nb3Weight x := by
  rw [nb3Surrogate_def, meanTailCount_nb3_eq_integral hx]
  refine setIntegral_mono_on (integrableOn_nb3Inv hx) (integrableOn_tailCountFixed_nb3 hx)
    measurableSet_Ioo fun p hp ↦ ?_
  have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨(nb3Threshold_pos hx.1).trans hp.1, hp.2⟩
  rw [tailCountFixed_def]
  exact (nb3Inv_le_card_and_card_le hx.1 hp_Ioo
    ((nb3Threshold_le_iff hp_Ioo.1.le).mp hp.1.le)).1

/-- Upper surrogate bound $\vec{\nu}(x) \le m(x) + 1$ for $x \in (0, 1)$. -/
theorem meanTailCount_le_nb3Surrogate_add_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    meanTailCount uniformUnitMeasure nb3Weight x ≤ nb3Surrogate x + 1 := by
  rw [nb3Surrogate_def, meanTailCount_nb3_eq_integral hx]
  have hfin := volume_Ioo_lt_top (nb3Threshold x) 1
  have hmono : (∫ p in Ioo (nb3Threshold x) 1, tailCountFixed (nb3Weight p) x) ≤
      ∫ p in Ioo (nb3Threshold x) 1, (nb3Inv x p + 1) := by
    refine setIntegral_mono_on (integrableOn_tailCountFixed_nb3 hx)
      ((integrableOn_nb3Inv hx).add (integrableOn_const hfin.ne)) measurableSet_Ioo fun p hp ↦ ?_
    have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨(nb3Threshold_pos hx.1).trans hp.1, hp.2⟩
    rw [tailCountFixed_def]
    exact (nb3Inv_le_card_and_card_le hx.1 hp_Ioo
      ((nb3Threshold_le_iff hp_Ioo.1.le).mp hp.1.le)).2
  rw [integral_add (integrableOn_nb3Inv hx) (integrableOn_const hfin.ne), integral_const,
    Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (nb3Threshold_lt_one hx.2).le),
    smul_eq_mul, mul_one] at hmono
  linarith [nb3Threshold_nonneg hx.1.le]

/-- Change of variables $p = e^{-t}$ on an open interval $(a, b) \subseteq (0, \infty)$. -/
lemma integral_Ioo_eq_integral_exp_neg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (g : ℝ → ℝ) :
    ∫ p in Ioo a b, g p = ∫ t in (-log b)..(-log a), exp (-t) * g (exp (-t)) := by
  set A : ℝ := -log b; set B : ℝ := -log a
  have hAB : A ≤ B := neg_le_neg (log_le_log ha hab)
  let φ : ℝ → ℝ := fun t ↦ exp (-t)
  have hφ_deriv : ∀ t ∈ Ioo A B, HasDerivWithinAt φ (-exp (-t)) (Ioo A B) t := by
    intro t _
    convert ((hasDerivAt_id' t).neg.exp).hasDerivWithinAt (s := Ioo A B) using 1
    change -exp (-t) = exp (-t) * -1; ring
  have hφ_img : φ '' Ioo A B = Ioo a b := by
    ext p; simp only [mem_image, mem_Ioo, φ]; constructor
    · rintro ⟨t, ⟨htA, htB⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have h1 : exp (-B) < exp (-t) := exp_lt_exp.mpr (by linarith)
        have hB : exp (-B) = a := by dsimp [B]; rw [neg_neg, exp_log ha]
        rwa [hB] at h1
      · have h1 : exp (-t) < exp (-A) := exp_lt_exp.mpr (by linarith)
        have hA : exp (-A) = b := by dsimp [A]; rw [neg_neg, exp_log (ha.trans_le hab)]
        rwa [hA] at h1
    · rintro ⟨hpa, hpb⟩
      exact ⟨-log p, ⟨neg_lt_neg (log_lt_log (ha.trans hpa) hpb),
        neg_lt_neg (log_lt_log ha hpa)⟩, by rw [neg_neg, exp_log (ha.trans hpa)]⟩
  have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv
    (fun _ _ _ _ h ↦ neg_injective (exp_injective h)) g
  rw [hφ_img] at hjac
  rw [hjac, intervalIntegral.integral_of_le hAB, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [abs_neg, abs_of_pos (exp_pos _), smul_eq_mul]

/-- Integrability of $p \mapsto \frac{\log(x/p)}{\log(1-p)}$ on $(x, 1)$ for $x \in (0, 1)$. -/
lemma integrableOn_log_div_log_one_sub {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun p : ℝ ↦ log (x / p) / log (1 - p)) (Ioo x 1) volume := by
  have hcont : ContinuousOn (fun p : ℝ ↦ log (x / p) / log (1 - p)) (Ioo x 1) := by
    refine ContinuousOn.div ?_ ?_ fun p (hp : p ∈ Ioo x 1) ↦
      (log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 (hx.1.trans hp.1))).ne
    · exact (continuousOn_const.div continuousOn_id
        fun p (hp : p ∈ Ioo x 1) ↦ (hx.1.trans hp.1).ne').log
        fun p (hp : p ∈ Ioo x 1) ↦ (div_pos hx.1 (hx.1.trans hp.1)).ne'
    · exact (continuousOn_const.sub continuousOn_id).log
        fun p (hp : p ∈ Ioo x 1) ↦ (sub_pos.mpr hp.2).ne'
  refine IntegrableOn.of_bound (volume_Ioo_lt_top _ _)
    (hcont.aestronglyMeasurable measurableSet_Ioo) (max (log (1 / x) / x) 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  have hp_pos : 0 < p := hx.1.trans hp.1
  have hnum_eq : log (x / p) = -log (p / x) := by rw [← inv_div, log_inv]
  have hlog_px_le : log (p / x) ≤ log (1 / x) :=
    log_le_log (div_pos hp_pos hx.1) (div_le_div_of_nonneg_right hp.2.le hx.1.le)
  have hden_ge : x ≤ -log (1 - p) := hp.1.le.trans (le_neg_log_one_sub hp.2)
  have hquot_le : log (x / p) / log (1 - p) ≤ log (1 / x) / x := by
    rw [hnum_eq, neg_div, ← div_neg]
    exact div_le_div₀ (log_nonneg ((one_le_div hx.1).mpr hx.2.le)) hlog_px_le hx.1 hden_ge
  rw [Real.norm_eq_abs, abs_of_nonneg (log_div_log_one_sub_nonneg hx.1 hp.1.le hp.2)]
  exact hquot_le.trans (le_max_left _ _)

/-- Exact decomposition of the surrogate integral `nb3Surrogate x` (lines 797–802):
$m(x) = \int_x^1 \frac{\log(x/p)}{\log(1-p)}\,\mathrm{d}p -
\int_x^{\tilde{x}} \frac{\log(x/p)}{\log(1-p)}\,\mathrm{d}p +
\int_{\tilde{x}}^1 \left(m(x, p) - \frac{\log(x/p)}{\log(1-p)}\right)\mathrm{d}p$. -/
theorem nb3Surrogate_eq_split {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    nb3Surrogate x =
      (∫ p in Ioo x 1, log (x / p) / log (1 - p)) -
        (∫ p in Ioo x (nb3Threshold x), log (x / p) / log (1 - p)) +
        ∫ p in Ioo (nb3Threshold x) 1, (nb3Inv x p - log (x / p) / log (1 - p)) := by
  have hxt : x ≤ nb3Threshold x := le_nb3Threshold hx.1.le hx.2.le
  have ht1 : nb3Threshold x < 1 := nb3Threshold_lt_one hx.2
  have hint_all : IntegrableOn (fun p : ℝ ↦ log (x / p) / log (1 - p)) (Ioc x 1) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr (integrableOn_log_div_log_one_sub hx)
  have hint_left := hint_all.mono_set (Ioc_subset_Ioc_right ht1.le)
  have hint_right_Ioc := hint_all.mono_set (Ioc_subset_Ioc_left hxt)
  have hint_right : IntegrableOn (fun p : ℝ ↦ log (x / p) / log (1 - p))
      (Ioo (nb3Threshold x) 1) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mp hint_right_Ioc
  have hsplit_log : (∫ p in Ioo x 1, log (x / p) / log (1 - p)) =
      (∫ p in Ioo x (nb3Threshold x), log (x / p) / log (1 - p)) +
        ∫ p in Ioo (nb3Threshold x) 1, log (x / p) / log (1 - p) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hxt ht1.le,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_left hint_right_Ioc]
  rw [nb3Surrogate_def, hsplit_log, integral_sub (integrableOn_nb3Inv hx) hint_right]; ring

/-- Identity connecting the geometric main integral to ${}_1 F(\log(1/x))$ for $x \in (0, 1)$:
$\int_x^1 \frac{\log(x/p)}{\log(1-p)}\,\mathrm{d}p = {}_1 F(\log(1/x))$. -/
theorem integral_log_div_log_one_sub_eq_gsbFracIntegral {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∫ p in Ioo x 1, log (x / p) / log (1 - p)) = gsbFracIntegral 1 (log (1 / x)) := by
  have hX_pos : 0 < log (1 / x) := log_pos ((one_lt_div hx.1).mpr hx.2)
  rw [integral_Ioo_eq_integral_exp_neg hx.1 hx.2.le, gsbFracIntegral_def]
  have hgamma2 : Gamma ((1 : ℝ) + 1) = 1 := by norm_num [Gamma_two]
  have hlogx : -log x = log (1 / x) := by rw [one_div, log_inv]
  rw [hgamma2, inv_one, one_mul, log_one, neg_zero, hlogx,
    intervalIntegral.integral_of_le hX_pos.le, intervalIntegral.integral_of_le hX_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [gsbKernel_of_pos ht.1, rpow_one]
  have hlog_quot : log (x / exp (-t)) = -(log (1 / x) - t) := by
    rw [log_div hx.1.ne' (exp_pos _).ne', log_exp, one_div, log_inv]; ring
  rw [hlog_quot]; ring

/-- Two-term expansion of the geometric main integral as $x \to 0^+$ (lines 803–807):
$\int_x^1 \frac{\log(x/p)}{\log(1-p)}\,\mathrm{d}p =
\frac{1}{2}\left(\log\frac{1}{x}\right)^2 - \gamma \log\frac{1}{x} + O(1)$. -/
theorem isBigO_integral_log_div_log_one_sub :
    (fun x : ℝ ↦ (∫ p in Ioo x 1, log (x / p) / log (1 - p)) -
      ((1 / 2) * (log (1 / x)) ^ 2 - eulerMascheroniConstant * log (1 / x))) =O[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  have ht_tendsto : Tendsto (fun x : ℝ ↦ log (1 / x)) (𝓝[>] (0 : ℝ)) atTop := by
    simp_rw [one_div]; exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hcomb := (isBigO_gsbFracIntegral_one_sub_sq.comp_tendsto ht_tendsto).add
    (isBigO_const_const (eulerMascheroniConstant ^ 2 / 2) one_ne_zero _)
  refine hcomb.congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  dsimp only [Function.comp_apply]
  rw [integral_log_div_log_one_sub_eq_gsbFracIntegral hx]; ring

/-! ### 2. Threshold Slice Estimate (Equation `(15)`, `\label{eq:pier2}`) -/

/-- Equation `(15)` (`\label{eq:pier2}`, lines 810–833):
$\int_x^{\tilde{x}} \frac{\log(x/p)}{\log(1-p)}\,\mathrm{d}p = O(1)$ as $x \to 0^+$. -/
theorem isBigO_nb3_threshold_slice :
    (fun x : ℝ ↦ ∫ p in Ioo x (nb3Threshold x), log (x / p) / log (1 - p)) =O[𝓝[>] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (log 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hxt : x ≤ nb3Threshold x := le_nb3Threshold hx.1.le hx1.2.le
  have ht2x : nb3Threshold x ≤ 2 * x := nb3Threshold_le_two_mul hx.1.le
  have ht1 : nb3Threshold x < 1 := nb3Threshold_lt_one hx1.2
  have hint : IntegrableOn (fun p : ℝ ↦ log (x / p) / log (1 - p))
      (Ioo x (nb3Threshold x)) volume :=
    (integrableOn_log_div_log_one_sub hx1).mono_set (Ioo_subset_Ioo_right ht1.le)
  have hfin := volume_Ioo_lt_top x (nb3Threshold x)
  have hnonneg : 0 ≤ ∫ p in Ioo x (nb3Threshold x), log (x / p) / log (1 - p) :=
    setIntegral_nonneg measurableSet_Ioo fun p hp ↦
      log_div_log_one_sub_nonneg hx.1 hp.1.le (hp.2.trans ht1)
  have hle_const : (∫ p in Ioo x (nb3Threshold x), log (x / p) / log (1 - p)) ≤
      ∫ _ in Ioo x (nb3Threshold x), (log 2 / x) := by
    refine setIntegral_mono_on hint (integrableOn_const hfin.ne) measurableSet_Ioo fun p hp ↦ ?_
    have hp1 : p < 1 := hp.2.trans ht1
    have hnum_eq : log (x / p) = -log (p / x) := by rw [← inv_div, log_inv]
    have hlog_px : log (p / x) ≤ log 2 :=
      log_le_log (div_pos (hx.1.trans hp.1) hx.1) ((div_le_iff₀ hx.1).mpr (by linarith [hp.2]))
    rw [hnum_eq, neg_div, ← div_neg]
    exact div_le_div₀ (log_nonneg one_le_two) hlog_px hx.1
      (hp.1.le.trans (le_neg_log_one_sub hp1))
  rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hxt), smul_eq_mul] at hle_const
  have hprod_le : (nb3Threshold x - x) * (log 2 / x) ≤ log 2 :=
    (mul_le_mul_of_nonneg_right (by linarith)
      (div_nonneg (log_nonneg one_le_two) hx.1.le)).trans_eq (mul_div_cancel₀ _ hx.1.ne')
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs, abs_one, mul_one]
  exact hle_const.trans hprod_le

/-! ### 3. Logarithmic Kernel Integral (Equation `(17)`, `\label{eq:pier4}`) -/

/-- Logarithmic kernel integral $r(X) = \int_0^X \log(1 + (X - t) f(t)) f(t)\,\mathrm{d}t$
appearing in Eq. `\eqref{eq:pier4}`. -/
@[expose] noncomputable def nb3LogIntegral (X : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..X, log (1 + (X - t) * gsbKernel t) * gsbKernel t

/-- Definitional unfolding of `nb3LogIntegral`. -/
lemma nb3LogIntegral_def (X : ℝ) :
    nb3LogIntegral X = ∫ t in (0 : ℝ)..X, log (1 + (X - t) * gsbKernel t) * gsbKernel t := rfl

private lemma integral_exp_neg_Icc (a b : ℝ) :
    (∫ t in a..b, exp (-t)) = exp (-a) - exp (-b) := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ -exp (-s)) (exp (-t)) t := fun t _ ↦ by
    convert ((hasDerivAt_id' t).neg.exp).neg using 1; change exp (-t) = -(exp (-t) * -1); ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_exp.comp continuous_neg).intervalIntegrable a b)]; ring

private lemma abs_gsbKernel_mul_log_le_exp_neg {t : ℝ} (ht : 0 < t) :
    |gsbKernel t * log (gsbKernel t)| ≤ exp (-t) := by
  have hf_pos := gsbKernel_pos ht
  have habs : |gsbKernel t * log (gsbKernel t)| = gsbKernel t * log ((gsbKernel t)⁻¹) := by
    rw [abs_mul, abs_of_pos hf_pos, abs_of_neg (log_neg hf_pos (gsbKernel_lt_one ht)), log_inv]
  calc
    |gsbKernel t * log (gsbKernel t)| = gsbKernel t * log ((gsbKernel t)⁻¹) := habs
    _ ≤ gsbKernel t * ((gsbKernel t)⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hf_pos)) hf_pos.le
    _ = 1 - gsbKernel t := by rw [mul_sub, mul_inv_cancel₀ hf_pos.ne', mul_one]
    _ ≤ exp (-t) := one_sub_gsbKernel_le_exp_neg ht.le

private lemma intervalIntegrable_gsbKernel_mul_log (X : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ gsbKernel t * log (gsbKernel t)) volume 0 X := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ gsbKernel t * log (gsbKernel t))
      (volume.restrict (uIcc 0 X)) :=
    (continuous_gsbKernel.measurable.mul
      (measurable_log.comp continuous_gsbKernel.measurable)).aestronglyMeasurable
  refine (IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hmeas 1 ?_).intervalIntegrable
  filter_upwards [ae_restrict_mem measurableSet_uIcc] with t _
  rw [Real.norm_eq_abs]
  by_cases ht0 : t ≤ 0
  · simp [gsbKernel_of_nonpos ht0]
  · push Not at ht0
    exact (abs_gsbKernel_mul_log_le_exp_neg ht0).trans (exp_le_one_iff.mpr (by linarith))

private lemma abs_integral_gsbKernel_mul_log_le {X : ℝ} (hX : 0 ≤ X) :
    |∫ t in (0 : ℝ)..X, gsbKernel t * log (gsbKernel t)| ≤ 1 := by
  calc
    |∫ t in (0 : ℝ)..X, gsbKernel t * log (gsbKernel t)|
      ≤ ∫ t in (0 : ℝ)..X, |gsbKernel t * log (gsbKernel t)| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm
            (f := fun t : ℝ ↦ gsbKernel t * log (gsbKernel t)) hX
    _ ≤ ∫ t in (0 : ℝ)..X, exp (-t) := by
        rw [intervalIntegral.integral_of_le hX, intervalIntegral.integral_of_le hX]
        exact setIntegral_mono_on (intervalIntegrable_gsbKernel_mul_log X).1.norm
          ((continuous_exp.comp continuous_neg).integrableOn_Ioc) measurableSet_Ioc
          fun _ ht ↦ abs_gsbKernel_mul_log_le_exp_neg ht.1
    _ = 1 - exp (-X) := by rw [integral_exp_neg_Icc 0 X, neg_zero, exp_zero]
    _ ≤ 1 := by linarith [exp_pos (-X)]

private lemma integral_log_one_add_sub_div {X : ℝ} (hX : 1 ≤ X) :
    (∫ t in (1 : ℝ)..X, log (1 + (1 - t) / X)) = -X + log X + 1 := by
  have hX_pos : 0 < X := zero_lt_one.trans_le hX
  let G : ℝ → ℝ := fun t ↦ -(X + 1 - t) * log ((X + 1 - t) / X) - t
  have hderiv : ∀ t ∈ uIcc (1 : ℝ) X, HasDerivAt G (log (1 + (1 - t) / X)) t := by
    intro t ht; rw [uIcc_of_le hX] at ht
    have hnum_pos : 0 < X + 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ -(X + 1 - s)) 1 t := by
      convert ((hasDerivAt_const t (X + 1)).sub (hasDerivAt_id' t)).neg using 1; ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ (X + 1 - s) / X) (-1 / X) t := by
      convert ((hasDerivAt_const t (X + 1)).sub (hasDerivAt_id' t)).div_const X using 1; ring
    have hd3 := (hd1.mul (hd2.log (div_pos hnum_pos hX_pos).ne')).sub (hasDerivAt_id' t)
    have hval : 1 * log ((X + 1 - t) / X) +
        -(X + 1 - t) * (-1 / X / ((X + 1 - t) / X)) - 1 = log (1 + (1 - t) / X) := by
      have h1 : 1 * log ((X + 1 - t) / X) +
          -(X + 1 - t) * (-1 / X / ((X + 1 - t) / X)) - 1 = log ((X + 1 - t) / X) := by
        field_simp [hnum_pos.ne', hX_pos.ne']; ring
      have h2 : (X + 1 - t) / X = 1 + (1 - t) / X := by field_simp [hX_pos.ne']; ring
      rw [h1, h2]
    rwa [hval] at hd3
  have hint : IntervalIntegrable (fun t : ℝ ↦ log (1 + (1 - t) / X)) volume 1 X := by
    refine ContinuousOn.intervalIntegrable_of_Icc hX
      (ContinuousOn.log (continuousOn_const.add
        ((continuousOn_const.sub continuousOn_id).div_const X)) fun t ht ↦ ?_)
    have h2 : 1 + (1 - t) / X = (X + 1 - t) / X := by field_simp [hX_pos.ne']; ring
    rw [h2]; exact (div_pos (by linarith [ht.2]) hX_pos).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  have h1 : (X + 1 - X) / X = 1 / X := by ring
  have h2 : (X + 1 - 1) / X = 1 := by field_simp [hX_pos.ne']; ring
  rw [h1, h2, log_one, one_div, log_inv]; ring

/-- Equation `(17)` (`\label{eq:pier4}`, lines 876–933):
$r(X) = \int_0^X \log(1 + (X - t) f(t)) f(t)\,\mathrm{d}t = X \log X - X + O(\log X)$
as $X \to \infty$. -/
theorem isBigO_nb3LogIntegral_sub :
    (fun X : ℝ ↦ nb3LogIntegral X - (X * log X - X)) =O[atTop] log := by
  have hprim_bigO := isBigO_gsbPrimitive_sub
  rw [isBigO_iff] at hprim_bigO
  obtain ⟨C_F, hC_F⟩ := hprim_bigO
  rw [eventually_atTop] at hC_F
  obtain ⟨M_F, hM_F⟩ := hC_F
  let c₀ : ℝ := gsbKernel 1
  have hc₀_pos : 0 < c₀ := gsbKernel_pos zero_lt_one
  refine IsBigO.of_bound (2 * |C_F| + eulerMascheroniConstant + 8 + 2 / c₀) ?_
  filter_upwards [eventually_ge_atTop (max 2 M_F)] with X hX
  have hX2 : 2 ≤ X := (le_max_left 2 M_F).trans hX
  have hX1 : 1 ≤ X := one_le_two.trans hX2
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  have hX_pos : 0 < X := zero_lt_one.trans_le hX1
  have hlogX_pos : 0 < log X := log_pos (by linarith)
  have h1_mem : (1 : ℝ) ∈ uIcc 0 X := Set.mem_uIcc.mpr (Or.inl ⟨zero_le_one, hX1⟩)
  let h_main : ℝ → ℝ := fun t ↦ log (1 + (X - t) * gsbKernel t) * gsbKernel t
  let h_rem : ℝ → ℝ := fun t ↦ log (1 + (1 - t * gsbKernel t) / (X * gsbKernel t)) * gsbKernel t
  have hint_main : IntervalIntegrable h_main volume 0 X := by
    refine ContinuousOn.intervalIntegrable_of_Icc hX0 ?_
    refine ContinuousOn.mul ?_ continuous_gsbKernel.continuousOn
    refine ContinuousOn.log ?_ ?_
    · exact continuousOn_const.add
        ((continuousOn_const.sub continuousOn_id).mul continuous_gsbKernel.continuousOn)
    · intro t ht
      have hnn : 0 ≤ (X - t) * gsbKernel t :=
        mul_nonneg (sub_nonneg.mpr ht.2) (gsbKernel_nonneg t)
      linarith
  have hint_logX : IntervalIntegrable (fun t : ℝ ↦ log X * gsbKernel t) volume 0 X :=
    (continuous_const.mul continuous_gsbKernel).intervalIntegrable 0 X
  have hint_flogf : IntervalIntegrable (fun t : ℝ ↦ gsbKernel t * log (gsbKernel t)) volume 0 X :=
    intervalIntegrable_gsbKernel_mul_log X
  have hpt_eq : ∀ t ∈ uIoc 0 X,
      h_main t - log X * gsbKernel t - gsbKernel t * log (gsbKernel t) = h_rem t := by
    intro t ht
    rw [uIoc_of_le hX0] at ht
    have hf_pos : 0 < gsbKernel t := gsbKernel_pos ht.1
    have hXf_pos : 0 < X * gsbKernel t := mul_pos hX_pos hf_pos
    have h1_pos : 0 < 1 + (X - t) * gsbKernel t := by
      have : 0 ≤ (X - t) * gsbKernel t := mul_nonneg (sub_nonneg.mpr ht.2) hf_pos.le
      linarith
    have hq_pos : 0 < 1 + (1 - t * gsbKernel t) / (X * gsbKernel t) := by
      have heq : 1 + (1 - t * gsbKernel t) / (X * gsbKernel t) =
          (1 + (X - t) * gsbKernel t) / (X * gsbKernel t) := by
        field_simp [hXf_pos.ne']
        ring
      rw [heq]
      exact div_pos h1_pos hXf_pos
    have hprod : 1 + (X - t) * gsbKernel t =
        (X * gsbKernel t) * (1 + (1 - t * gsbKernel t) / (X * gsbKernel t)) := by
      field_simp [hXf_pos.ne']
      ring
    dsimp only [h_main, h_rem]
    rw [hprod, log_mul hXf_pos.ne' hq_pos.ne', log_mul hX_pos.ne' hf_pos.ne']
    ring
  have hint_rem : IntervalIntegrable h_rem volume 0 X :=
    ((hint_main.sub hint_logX).sub hint_flogf).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc hpt_eq)
  have hdecomp : nb3LogIntegral X =
      log X * gsbPrimitive X + (∫ t in (0 : ℝ)..X, gsbKernel t * log (gsbKernel t)) +
        ∫ t in (0 : ℝ)..X, h_rem t := by
    have hsum_eq : (∫ t in (0 : ℝ)..X, h_rem t) =
        nb3LogIntegral X - log X * gsbPrimitive X -
          ∫ t in (0 : ℝ)..X, gsbKernel t * log (gsbKernel t) := by
      rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall hpt_eq),
        intervalIntegral.integral_sub (hint_main.sub hint_logX) hint_flogf,
        intervalIntegral.integral_sub hint_main hint_logX,
        intervalIntegral.integral_const_mul, ← gsbPrimitive_def, ← nb3LogIntegral_def]
    linarith
  have hsplit_rem : (∫ t in (0 : ℝ)..X, h_rem t) =
      (∫ t in (0 : ℝ)..1, h_rem t) + ∫ t in (1 : ℝ)..X, h_rem t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_rem.mono_set (uIcc_subset_uIcc_left h1_mem))
      (hint_rem.mono_set (uIcc_subset_uIcc_right h1_mem))).symm
  have hrem01_abs : |∫ t in (0 : ℝ)..1, h_rem t| ≤ 1 := by
    have h01 : IntervalIntegrable h_rem volume 0 1 :=
      hint_rem.mono_set (uIcc_subset_uIcc_left h1_mem)
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, h_rem t := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
      have hf_pos : 0 < gsbKernel t := gsbKernel_pos ht.1
      have hf_le1 : gsbKernel t ≤ 1 := gsbKernel_le_one t
      have hnum_nn : 0 ≤ 1 - t * gsbKernel t := by nlinarith [ht.1, ht.2]
      have hq_ge : 1 ≤ 1 + (1 - t * gsbKernel t) / (X * gsbKernel t) := by
        have := div_nonneg hnum_nn (mul_pos hX_pos hf_pos).le
        linarith
      exact mul_nonneg (log_nonneg hq_ge) hf_pos.le
    have hle1 : (∫ t in (0 : ℝ)..1, h_rem t) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on (h01.1.mono_set Ioo_subset_Ioc_self)
        (integrableOn_const (by simp)) measurableSet_Ioo fun t ht ↦ ?_
      have hf_pos : 0 < gsbKernel t := gsbKernel_pos ht.1
      have hf_le1 : gsbKernel t ≤ 1 := gsbKernel_le_one t
      have hnum_nn : 0 ≤ 1 - t * gsbKernel t := by nlinarith [ht.1, ht.2]
      have hq_pos : 0 < 1 + (1 - t * gsbKernel t) / (X * gsbKernel t) := by
        have := div_nonneg hnum_nn (mul_pos hX_pos hf_pos).le
        linarith
      have hlog_le : log (1 + (1 - t * gsbKernel t) / (X * gsbKernel t)) ≤
          (1 - t * gsbKernel t) / (X * gsbKernel t) := by
        linarith [log_le_sub_one_of_pos hq_pos]
      calc
        h_rem t ≤ ((1 - t * gsbKernel t) / (X * gsbKernel t)) * gsbKernel t :=
          mul_le_mul_of_nonneg_right hlog_le hf_pos.le
        _ = (1 - t * gsbKernel t) / X := by field_simp [hX_pos.ne', hf_pos.ne']
        _ ≤ 1 / 1 := div_le_div₀ zero_le_one (by linarith [mul_nonneg ht.1.le hf_pos.le])
          zero_lt_one hX1
        _ = 1 := div_one 1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle1
    rw [abs_of_nonneg hnonneg]
    exact hle1
  have h1X : IntervalIntegrable h_rem volume 1 X :=
    hint_rem.mono_set (uIcc_subset_uIcc_right h1_mem)
  have hint_model : IntervalIntegrable (fun t : ℝ ↦ log (1 + (1 - t) / X)) volume 1 X := by
    refine ContinuousOn.intervalIntegrable_of_Icc hX1 ?_
    refine ContinuousOn.log ?_ ?_
    · exact continuousOn_const.add ((continuousOn_const.sub continuousOn_id).div_const X)
    · intro t ht
      have hnum_pos : 0 < X + 1 - t := by linarith [ht.2]
      have h2 : 1 + (1 - t) / X = (X + 1 - t) / X := by field_simp [hX_pos.ne']; ring
      rw [h2]
      exact (div_pos hnum_pos hX_pos).ne'
  have hrem1X_diff : |(∫ t in (1 : ℝ)..X, h_rem t) - (-X + log X + 1)| ≤
      1 / c₀ + log X := by
    rw [← integral_log_one_add_sub_div hX1,
      ← intervalIntegral.integral_sub h1X hint_model]
    have hbound_fn : ContinuousOn (fun t : ℝ ↦ (1 / c₀ + log X) * exp (-t)) (Icc 1 X) :=
      (continuous_const.mul (continuous_exp.comp continuous_neg)).continuousOn
    calc
      |∫ t in (1 : ℝ)..X, (h_rem t - log (1 + (1 - t) / X))|
        ≤ ∫ t in (1 : ℝ)..X, |h_rem t - log (1 + (1 - t) / X)| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm
              (f := fun t : ℝ ↦ h_rem t - log (1 + (1 - t) / X)) hX1
      _ ≤ ∫ t in (1 : ℝ)..X, (1 / c₀ + log X) * exp (-t) := by
          refine intervalIntegral.integral_mono_on hX1 (h1X.sub hint_model).norm
            (hbound_fn.intervalIntegrable_of_Icc hX1) fun t ht ↦ ?_
          have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
          have hf_ge : c₀ ≤ gsbKernel t :=
            monotoneOn_gsbKernel zero_le_one (zero_le_one.trans ht.1) ht.1
          have hf_pos : 0 < gsbKernel t := hc₀_pos.trans_le hf_ge
          have hf_le1 : gsbKernel t ≤ 1 := gsbKernel_le_one t
          have h1mf_nn : 0 ≤ 1 - gsbKernel t := sub_nonneg.mpr hf_le1
          have h1mf_le : 1 - gsbKernel t ≤ exp (-t) := one_sub_gsbKernel_le_exp_neg ht_pos.le
          have hX1t_ge : 1 ≤ X + 1 - t := by linarith [ht.2]
          have hq1_pos : 0 < 1 + (1 - t * gsbKernel t) / (X * gsbKernel t) := by
            have heq : 1 + (1 - t * gsbKernel t) / (X * gsbKernel t) =
                (1 + (X - t) * gsbKernel t) / (X * gsbKernel t) := by
              field_simp [(mul_pos hX_pos hf_pos).ne']; ring
            rw [heq]
            have hnum : 0 < 1 + (X - t) * gsbKernel t := by
              have := mul_nonneg (sub_nonneg.mpr ht.2) hf_pos.le
              linarith
            exact div_pos hnum (mul_pos hX_pos hf_pos)
          have hq2_pos : 0 < 1 + (1 - t) / X := by
            have heq : 1 + (1 - t) / X = (X + 1 - t) / X := by field_simp [hX_pos.ne']; ring
            rw [heq]
            exact div_pos (by linarith) hX_pos
          have hq2_le1 : 1 + (1 - t) / X ≤ 1 := by
            have := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1] : 1 - t ≤ 0) hX0
            linarith
          have hq2_ge_inv : 1 / X ≤ 1 + (1 - t) / X := by
            have heq : 1 + (1 - t) / X = (X + 1 - t) / X := by field_simp [hX_pos.ne']; ring
            rw [heq]
            exact div_le_div_of_nonneg_right hX1t_ge hX0
          have habs_log2 : |log (1 + (1 - t) / X)| ≤ log X := by
            rw [abs_of_nonpos (log_nonpos hq2_pos.le hq2_le1)]
            have hinv_le : log (1 / X) ≤ log (1 + (1 - t) / X) :=
              log_le_log (one_div_pos.mpr hX_pos) hq2_ge_inv
            rw [one_div, log_inv] at hinv_le
            linarith
          have hratio : (1 + (1 - t * gsbKernel t) / (X * gsbKernel t)) / (1 + (1 - t) / X) =
              1 + (1 - gsbKernel t) / (gsbKernel t * (X + 1 - t)) := by
            have h1 : 1 + (1 - t * gsbKernel t) / (X * gsbKernel t) =
                (1 + (X - t) * gsbKernel t) / (X * gsbKernel t) := by
              field_simp [(mul_pos hX_pos hf_pos).ne']; ring
            have h2 : 1 + (1 - t) / X = (X + 1 - t) / X := by field_simp [hX_pos.ne']; ring
            rw [h1, h2]
            field_simp [hX_pos.ne', hf_pos.ne', (by linarith : X + 1 - t ≠ 0)]
            ring
          have hlog_diff_nn : 0 ≤ log (1 + (1 - t * gsbKernel t) / (X * gsbKernel t)) -
              log (1 + (1 - t) / X) := by
            rw [← log_div hq1_pos.ne' hq2_pos.ne', hratio]
            exact log_nonneg
              (by linarith [div_nonneg h1mf_nn (mul_pos hf_pos (zero_lt_one.trans_le hX1t_ge)).le])
          have hlog_diff_le : log (1 + (1 - t * gsbKernel t) / (X * gsbKernel t)) -
              log (1 + (1 - t) / X) ≤ (1 / c₀) * exp (-t) := by
            rw [← log_div hq1_pos.ne' hq2_pos.ne', hratio]
            have hr_pos : 0 < 1 + (1 - gsbKernel t) / (gsbKernel t * (X + 1 - t)) := by
              linarith [div_nonneg h1mf_nn (mul_pos hf_pos (zero_lt_one.trans_le hX1t_ge)).le]
            calc
              log (1 + (1 - gsbKernel t) / (gsbKernel t * (X + 1 - t)))
                ≤ (1 - gsbKernel t) / (gsbKernel t * (X + 1 - t)) := by
                  linarith [log_le_sub_one_of_pos hr_pos]
              _ ≤ exp (-t) / (c₀ * 1) :=
                  div_le_div₀ (exp_pos _).le h1mf_le (mul_pos hc₀_pos zero_lt_one)
                    (mul_le_mul hf_ge hX1t_ge zero_le_one hf_pos.le)
              _ = (1 / c₀) * exp (-t) := by ring
          have hsplit_pt : h_rem t - log (1 + (1 - t) / X) =
              (log (1 + (1 - t * gsbKernel t) / (X * gsbKernel t)) -
                log (1 + (1 - t) / X)) * gsbKernel t -
                (1 - gsbKernel t) * log (1 + (1 - t) / X) := by
            dsimp only [h_rem]; ring
          rw [hsplit_pt]
          calc
            |(log (1 + (1 - t * gsbKernel t) / (X * gsbKernel t)) -
                log (1 + (1 - t) / X)) * gsbKernel t -
                (1 - gsbKernel t) * log (1 + (1 - t) / X)|
              ≤ |(log (1 + (1 - t * gsbKernel t) / (X * gsbKernel t)) -
                  log (1 + (1 - t) / X)) * gsbKernel t| +
                  |(1 - gsbKernel t) * log (1 + (1 - t) / X)| := abs_sub _ _
            _ = (log (1 + (1 - t * gsbKernel t) / (X * gsbKernel t)) -
                  log (1 + (1 - t) / X)) * gsbKernel t +
                  (1 - gsbKernel t) * |log (1 + (1 - t) / X)| := by
                rw [abs_mul, abs_of_nonneg hlog_diff_nn, abs_of_pos hf_pos,
                  abs_mul, abs_of_nonneg h1mf_nn]
            _ ≤ ((1 / c₀) * exp (-t)) * 1 + exp (-t) * log X :=
                add_le_add (mul_le_mul hlog_diff_le hf_le1 hf_pos.le (by positivity))
                  (mul_le_mul h1mf_le habs_log2 (abs_nonneg _) (exp_pos _).le)
            _ = (1 / c₀ + log X) * exp (-t) := by ring
      _ = (1 / c₀ + log X) * (exp (-1) - exp (-X)) := by
          rw [intervalIntegral.integral_const_mul, integral_exp_neg_Icc 1 X]
      _ ≤ (1 / c₀ + log X) * 1 := by
          have hsub_le : exp (-1) - exp (-X) ≤ 1 := by
            linarith [exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0), exp_pos (-X)]
          exact mul_le_mul_of_nonneg_left hsub_le (by positivity)
      _ = 1 / c₀ + log X := mul_one _
  have hprim_err : |log X * (gsbPrimitive X - (X - eulerMascheroniConstant))| ≤ |C_F| := by
    have hCF := hM_F X ((le_max_right 2 M_F).trans hX)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hCF
    have hlog_le_X : log X ≤ X := by linarith [log_le_sub_one_of_pos hX_pos]
    have hexp_ge : X ≤ exp X := by linarith [add_one_le_exp X]
    have hprod_le : log X * exp (-X) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos X)]
      exact hlog_le_X.trans hexp_ge
    rw [abs_mul, abs_of_pos hlogX_pos]
    calc
      log X * |gsbPrimitive X - (X - eulerMascheroniConstant)|
        ≤ log X * (C_F * exp (-X)) := mul_le_mul_of_nonneg_left hCF hlogX_pos.le
      _ ≤ log X * (|C_F| * exp (-X)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C_F) (exp_pos _).le)
            hlogX_pos.le
      _ = |C_F| * (log X * exp (-X)) := by ring
      _ ≤ |C_F| * 1 := mul_le_mul_of_nonneg_left hprod_le (abs_nonneg C_F)
      _ = |C_F| := mul_one _
  have htotal_eq : nb3LogIntegral X - (X * log X - X) =
      log X * (gsbPrimitive X - (X - eulerMascheroniConstant)) +
        (-eulerMascheroniConstant + 1) * log X +
        (∫ t in (0 : ℝ)..X, gsbKernel t * log (gsbKernel t)) +
        (∫ t in (0 : ℝ)..1, h_rem t) +
        ((∫ t in (1 : ℝ)..X, h_rem t) - (-X + log X + 1)) + 1 := by
    rw [hdecomp, hsplit_rem]
    ring
  have hlogX_ge : (1 / 2 : ℝ) ≤ log X := by
    have h2 : log 2 ≤ log X := log_le_log zero_lt_two hX2
    have hhalf : (1 / 2 : ℝ) ≤ log 2 := by
      have h1 : (1 - (2 : ℝ)⁻¹) ≤ log 2 := one_sub_inv_le_log_of_pos zero_lt_two
      linarith
    linarith
  have h1_le_2log : (1 : ℝ) ≤ 2 * log X := by linarith
  have hgamma_nn : 0 ≤ eulerMascheroniConstant := by
    rw [← integral_one_sub_gsbKernel_Ioi]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ sub_nonneg.mpr (gsbKernel_le_one t)
  rw [htotal_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogX_pos]
  have htri1 := abs_add_le
    (log X * (gsbPrimitive X - (X - eulerMascheroniConstant)) +
      (-eulerMascheroniConstant + 1) * log X +
      (∫ t in (0 : ℝ)..X, gsbKernel t * log (gsbKernel t)) +
      (∫ t in (0 : ℝ)..1, h_rem t) +
      ((∫ t in (1 : ℝ)..X, h_rem t) - (-X + log X + 1)))
    (1 : ℝ)
  have htri2 := abs_add_le
    (log X * (gsbPrimitive X - (X - eulerMascheroniConstant)) +
      (-eulerMascheroniConstant + 1) * log X +
      (∫ t in (0 : ℝ)..X, gsbKernel t * log (gsbKernel t)) +
      (∫ t in (0 : ℝ)..1, h_rem t))
    ((∫ t in (1 : ℝ)..X, h_rem t) - (-X + log X + 1))
  have htri3 := abs_add_le
    (log X * (gsbPrimitive X - (X - eulerMascheroniConstant)) +
      (-eulerMascheroniConstant + 1) * log X +
      (∫ t in (0 : ℝ)..X, gsbKernel t * log (gsbKernel t)))
    (∫ t in (0 : ℝ)..1, h_rem t)
  have htri4 := abs_add_le
    (log X * (gsbPrimitive X - (X - eulerMascheroniConstant)) +
      (-eulerMascheroniConstant + 1) * log X)
    (∫ t in (0 : ℝ)..X, gsbKernel t * log (gsbKernel t))
  have htri5 := abs_add_le
    (log X * (gsbPrimitive X - (X - eulerMascheroniConstant)))
    ((-eulerMascheroniConstant + 1) * log X)
  have hmid_abs : |(-eulerMascheroniConstant + 1) * log X| ≤
      (eulerMascheroniConstant + 1) * log X := by
    rw [abs_mul, abs_of_pos hlogX_pos]
    have : |-eulerMascheroniConstant + 1| ≤ eulerMascheroniConstant + 1 := by
      linarith [abs_add_le (-eulerMascheroniConstant) 1, abs_neg eulerMascheroniConstant,
        abs_of_nonneg hgamma_nn, (abs_one : |(1 : ℝ)| = 1)]
    exact mul_le_mul_of_nonneg_right this hlogX_pos.le
  have hCF_part : |C_F| ≤ 2 * |C_F| * log X := by
    have h1 := mul_le_mul_of_nonneg_left h1_le_2log (abs_nonneg C_F)
    linarith
  have hconst_part : 3 + 1 / c₀ ≤ (6 + 2 / c₀) * log X := by
    have h3c_nn : (0 : ℝ) ≤ 3 + 1 / c₀ := by have := one_div_pos.mpr hc₀_pos; linarith
    have h1 := mul_le_mul_of_nonneg_left h1_le_2log h3c_nn
    linarith [show (3 + 1 / c₀) * (2 * log X) = (6 + 2 / c₀) * log X by ring]
  have h1_abs : |(1 : ℝ)| = 1 := abs_one
  linarith [abs_integral_gsbKernel_mul_log_le hX0]

end Papers.arxiv_2101_07607
