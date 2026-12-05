module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachid Bellaama, Benharrat Belaïdi, "Lower
   Bound Estimates of the Order of Meromorphic Solutions to Non-Homogeneous Linear
   Differential-Difference Equations", arXiv:2106.00101, https://arxiv.org/abs/2106.00101.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Nevanlinna.Counting
public import PaperLib.Analysis.Nevanlinna.Defs
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.MeromorphicDifference.CharacteristicShift
import PaperLib.Analysis.MeromorphicDifference.GrowthOrder
import PaperLib.Analysis.Nevanlinna.ChiangFengBound
import PaperLib.Analysis.Nevanlinna.GundersenBound
import PaperLib.Analysis.Nevanlinna.LowerOrderSet
import PaperLib.Analysis.Nevanlinna.PointwiseModulus
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Preliminary Value-Distribution and Growth Lemmas (Section 2)

Formalization of Lemmas `2.1` through `2.10` from Section 2 of Bellaama and Belaïdi
(`main.tex`, `arXiv:2106.00101v1`) under standard Lean axioms on
canonical `Mathlib` and `PaperLib` carriers (`Meromorphic`,
`ValueDistribution.characteristic`, `ValueDistribution.proximity`,
`ValueDistribution.nevanlinnaOrder`, `ValueDistribution.lowerOrder`,
`ValueDistribution.nevanlinnaType`, `ValueDistribution.lowerType`, `Complex.maxMod`,
`Complex.maxModLowerType`, and `MeasureTheory.HasFiniteLogMeasure`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2106_00101`:

* `lemma_2_1`, `lemma_2_1_meromorphic`: Gundersen's higher logarithmic derivative bound outside a
  radial set of finite logarithmic measure.
* `lemma_2_2`: Chiang–Feng two-sided pointwise shift-quotient sandwich outside a radial set of
  finite logarithmic measure.
* `lemma_2_3_upper`, `lemma_2_3_lower`, `lemma_2_3_nevanlinnaOrder`, `lemma_2_3_lowerOrder`:
  Goldberg–Ostrovskii asymptotic shift sandwich `(1 + o(1)) T(r - ‖c‖, f) ≤ T(r, f(· + c)) ≤
  (1 + o(1)) T(r + ‖c‖, f)` and invariance of order and lower order under argument shift.
* `lemma_2_4`: Chen's two-sided pointwise modulus sandwich outside a radial set of finite
  Lebesgue and finite logarithmic measure.
* `lemma_2_5`: Hu–Zheng lower-order maximum-modulus limit and exponential upper bound on a radial
  set of infinite logarithmic measure.
* `lemma_2_6_repaired`, `lemma_2_6_repaired_toReal`, `not_lemma_2_6_unrepaired`: Wu–Zheng
  lower-type maximum-modulus limit and exponential upper bound on a radial set of infinite
  logarithmic measure (repaired with denominator `r ^ μ(f)`), together with the `Complex.exp`
  disproof of the printed `log r` denominator.
* `lemma_2_7`: Chiang–Feng proximity bound `m(r, f(· + c₁) / f(· + c₂)) = O(r ^ (ρ(f) - 1 + ε))`.
* `lemma_2_8_general`, `lemma_2_8_finite_order`: Hayman's logarithmic derivative lemma outside a
  set of finite linear measure in general, and unconditionally `O(log r)` for finite order.
* `lemma_2_9`: Zheng–Tu lower-order characteristic witness on a radial set of infinite
  logarithmic measure.
* `lemma_2_10`, `lemma_2_10_toReal`: Luo–Zheng lower-type characteristic witness on a radial set
  of infinite logarithmic measure.

## Source correspondence

* `main.tex`:
  - Lemma `2.1` (lines 315–325): `lemma_2_1`, `lemma_2_1_meromorphic`
  - Lemma `2.2` (lines 326–336): `lemma_2_2`
  - Lemma `2.3` (lines 337–346): `lemma_2_3_upper`, `lemma_2_3_lower`,
    `lemma_2_3_nevanlinnaOrder`, `lemma_2_3_lowerOrder`
  - Lemma `2.4` (lines 347–357): `lemma_2_4`
  - Lemma `2.5` (lines 358–370): `lemma_2_5`
  - Lemma `2.6` (lines 371–383): `lemma_2_6_repaired`, `lemma_2_6_repaired_toReal`,
    `not_lemma_2_6_unrepaired`
  - Lemma `2.7` (lines 384–391): `lemma_2_7`
  - Lemma `2.8` (lines 392–403): `lemma_2_8_general`, `lemma_2_8_finite_order`
  - Lemma `2.9` (lines 404–411): `lemma_2_9`
  - Lemma `2.10` (lines 412–419): `lemma_2_10`, `lemma_2_10_toReal`

## Formalization Notes

* In Lemma `2.6` (`main.tex`, line 378), the display formula for
  `τ̲_M(f)` writes `\log M(r,f) / \log r` instead of `\log M(r,f) / r^{\mu(f)}`.
  `not_lemma_2_6_unrepaired` disproves the printed statement on `Complex.exp` (`0 < μ(exp) = 1 < ∞`,
  `τ̲_M(exp) = 1`), and `lemma_2_6_repaired` proves the repaired `r ^ (lowerOrder f).toReal`
  statement for all `0 < lowerOrder f < ⊤`.
-/

public section

namespace Papers.arxiv_2106_00101

open Asymptotics Bornology Complex Filter MeasureTheory MeromorphicOn Metric Real Set Topology
  ValueDistribution
open scoped ENNReal

/-! ### Lemma 2.1: Higher Logarithmic Derivative Bound -/

/-- For any meromorphic function `f : ℂ → ℂ` of finite order `nevanlinnaOrder f < ⊤`, natural
numbers `j < k`, and `ε > 0`, there exists a measurable subset `E₁ ⊆ Set.Ioi 1` of finite
logarithmic measure such that for all `z : ℂ` with `‖z‖ ∉ Set.Icc 0 1 ∪ E₁`,
`‖iteratedDeriv k f z / iteratedDeriv j f z‖ ≤`
`‖z‖ ^ ((k - j) * ((nevanlinnaOrder f).toReal - 1 + ε))`. -/
theorem lemma_2_1_meromorphic {f : ℂ → ℂ} (hf : Meromorphic f) (hfin : nevanlinnaOrder f < ⊤)
    {j k : ℕ} (hjk : j < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ E₁ : Set ℝ, E₁ ⊆ Set.Ioi 1 ∧ MeasurableSet E₁ ∧ HasFiniteLogMeasure E₁ ∧
      ∀ z : ℂ, ‖z‖ ∉ Set.Icc 0 1 ∪ E₁ →
        ‖iteratedDeriv k f z / iteratedDeriv j f z‖ ≤
          ‖z‖ ^ (((k - j : ℕ) : ℝ) * ((nevanlinnaOrder f).toReal - 1 + ε)) := by
  obtain ⟨E₁, hE₁_sub, hE₁_meas, hE₁_log, hE₁_bd⟩ :=
    exists_hasFiniteLogMeasure_norm_iteratedDeriv_div_le hf hfin hjk hε
  refine ⟨E₁, hE₁_sub, hE₁_meas, hE₁_log, fun z hz ↦ ?_⟩
  have hz1 : 1 < ‖z‖ := by
    by_contra! hle
    exact hz (Or.inl ⟨norm_nonneg z, hle⟩)
  have hzE : ‖z‖ ∉ E₁ := fun hmem ↦ hz (Or.inr hmem)
  exact (hE₁_bd z hz1 hzE).2

/-- For any transcendental meromorphic function `f : ℂ → ℂ` of finite order
`nevanlinnaOrder f < ⊤`, natural numbers `j < k`, and `ε > 0`, there exists a measurable subset
`E₁ ⊆ Set.Ioi 1` of finite logarithmic measure such that for all `z : ℂ` with
`‖z‖ ∉ Set.Icc 0 1 ∪ E₁`,
`‖iteratedDeriv k f z / iteratedDeriv j f z‖ ≤`
`‖z‖ ^ ((k - j) * ((nevanlinnaOrder f).toReal - 1 + ε))`. -/
theorem lemma_2_1 {f : ℂ → ℂ} (hf : IsTranscendental f) (hfin : nevanlinnaOrder f < ⊤)
    {j k : ℕ} (hjk : j < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ E₁ : Set ℝ, E₁ ⊆ Set.Ioi 1 ∧ MeasurableSet E₁ ∧ HasFiniteLogMeasure E₁ ∧
      ∀ z : ℂ, ‖z‖ ∉ Set.Icc 0 1 ∪ E₁ →
        ‖iteratedDeriv k f z / iteratedDeriv j f z‖ ≤
          ‖z‖ ^ (((k - j : ℕ) : ℝ) * ((nevanlinnaOrder f).toReal - 1 + ε)) :=
  lemma_2_1_meromorphic hf.meromorphic hfin hjk hε

/-! ### Lemma 2.2: Two-Sided Pointwise Shift-Quotient Sandwich -/

private lemma eventually_codiscrete_comp_add_aux {P : ℂ → Prop} (w : ℂ)
    (h : ∀ᶠ u in codiscrete ℂ, P u) : ∀ᶠ z in codiscrete ℂ, P (z + w) := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  intro z
  have hmem : ∀ᶠ u in 𝓝[≠] (z + w), P u := h (z + w)
  change ∀ᶠ u in 𝓝[≠] z, P (u + w)
  rw [eventually_nhdsWithin_iff] at hmem ⊢
  filter_upwards [(continuousAt_id.add continuousAt_const).preimage_mem_nhds hmem] with u hu hne
  exact hu (by simpa using hne)

/-- For any meromorphic function `f : ℂ → ℂ` not codiscretely zero of finite order
`nevanlinnaOrder f < ⊤`, distinct complex numbers `c₁ ≠ c₂`, and `ε > 0`, there exists a
measurable subset `E₂ ⊆ Set.Ioi 1` of finite logarithmic measure such that for all `z : ℂ` with
`‖z‖ ∉ Set.Icc 0 1 ∪ E₂`,
`Real.exp (-‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)) ≤ ‖f (z + c₁) / f (z + c₂)‖` and
`‖f (z + c₁) / f (z + c₂)‖ ≤ Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε))`. -/
theorem lemma_2_2 {f : ℂ → ℂ} (hf : Meromorphic f) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0))
    (hfin : nevanlinnaOrder f < ⊤) {c₁ c₂ : ℂ} (hc : c₁ ≠ c₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ E₂ : Set ℝ, E₂ ⊆ Set.Ioi 1 ∧ MeasurableSet E₂ ∧ HasFiniteLogMeasure E₂ ∧
      ∀ z : ℂ, ‖z‖ ∉ Set.Icc 0 1 ∪ E₂ →
        Real.exp (-‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)) ≤
          ‖f (z + c₁) / f (z + c₂)‖ ∧
        ‖f (z + c₁) / f (z + c₂)‖ ≤
          Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)) := by
  let g : ℂ → ℂ := fun z ↦ f (z + c₂)
  have hg : Meromorphic g := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hgne : ¬ (g =ᶠ[codiscrete ℂ] 0) := fun hg0 ↦ hne
    ((eventually_codiscrete_comp_add_aux (-c₂) hg0).mono fun z hz ↦ by
      simpa [g, sub_add_cancel] using hz)
  have hord : nevanlinnaOrder g = nevanlinnaOrder f := nevanlinnaOrder_shift hf c₂
  have hfin_g : nevanlinnaOrder g < ⊤ := hord ▸ hfin
  have hdiff_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
  obtain ⟨E₂, hE₂_sub, hE₂_meas, hE₂_log, hE₂_bd⟩ :=
    exists_hasFiniteLogMeasure_norm_shift_div_le hg hgne hfin_g (c₁ - c₂) hε
  refine ⟨E₂, hE₂_sub, hE₂_meas, hE₂_log, fun z hz ↦ ?_⟩
  have hz1 : 1 < ‖z‖ := by
    by_contra! hle
    exact hz (Or.inl ⟨norm_nonneg z, hle⟩)
  have hzE : ‖z‖ ∉ E₂ := fun hmem ↦ hz (Or.inr hmem)
  obtain ⟨_, _, _, _, hlo, hhi⟩ := hE₂_bd z hz1 hzE
  have hshift_eq : g (z + (c₁ - c₂)) / g z = f (z + c₁) / f (z + c₂) := by
    have harg : z + (c₁ - c₂) + c₂ = z + c₁ := by ring
    simp only [g, harg]
  rw [hshift_eq, hord] at hlo hhi
  exact ⟨hlo, hhi⟩

/-! ### Lemma 2.3: Asymptotic Characteristic Shift Sandwich and Order Invariance -/

private lemma logCounting_top_shift_le_mul_add (f : ℂ → ℂ) (c : ℂ) {r₀ r : ℝ}
    (hr₀ : 1 ≤ r₀) (hr : r₀ ≤ r) :
    logCounting (fun z ↦ f (z + c)) ⊤ r ≤
      (1 + ‖c‖ / r₀) * logCounting f ⊤ (r + ‖c‖) +
        logCounting (fun z ↦ f (z + c)) ⊤ r₀ := by
  let g : ℂ → ℂ := fun z ↦ f (z + c)
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀
  have hc_nn : 0 ≤ ‖c‖ := norm_nonneg c
  have hr₀c_pos : 0 < r₀ + ‖c‖ := by linarith
  have hrc_ge : r₀ + ‖c‖ ≤ r + ‖c‖ := by linarith
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting g t / t) volume r₀ r := by
    simp_rw [div_eq_mul_inv]
    refine ((unintegratedCounting_mono g).monotoneOn (uIcc r₀ r)).intervalIntegrable
      |>.mul_continuousOn fun x hx ↦ (continuousAt_inv₀ ?_).continuousWithinAt
    rw [uIcc_of_le hr] at hx
    exact (hr₀_pos.trans_le hx.1).ne'
  have hint_f_shift : IntervalIntegrable
      (fun t : ℝ ↦ (1 + ‖c‖ / r₀) * (unintegratedCounting f (t + ‖c‖) / (t + ‖c‖)))
      volume r₀ r := by
    simp_rw [div_eq_mul_inv]
    have hmono_shift : MonotoneOn (fun t : ℝ ↦ unintegratedCounting f (t + ‖c‖)) (uIcc r₀ r) :=
      fun _ _ _ _ ht ↦ unintegratedCounting_mono f (by linarith)
    refine (hmono_shift.intervalIntegrable (μ := volume)).mul_continuousOn
      (fun x hx ↦ ?_) |>.const_mul _
    refine ((continuousAt_id.add continuousAt_const).inv₀ ?_).continuousWithinAt
    rw [uIcc_of_le hr] at hx
    dsimp at *
    linarith [hx.1]
  have hpt : ∀ t ∈ uIoc r₀ r,
      unintegratedCounting g t / t ≤
        (1 + ‖c‖ / r₀) * (unintegratedCounting f (t + ‖c‖) / (t + ‖c‖)) := by
    intro t ht
    rw [uIoc_of_le hr] at ht
    have ht_pos : 0 < t := hr₀_pos.trans ht.1
    have htc_pos : 0 < t + ‖c‖ := by linarith
    have hcoeff : 1 / t ≤ (1 + ‖c‖ / r₀) / (t + ‖c‖) := by
      rw [div_le_div_iff₀ ht_pos htc_pos, one_mul]
      have hmul_c : ‖c‖ ≤ (‖c‖ / r₀) * t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr₀_pos]
        nlinarith [ht.1]
      linarith
    calc unintegratedCounting g t / t
        ≤ unintegratedCounting f (t + ‖c‖) / t :=
          div_le_div_of_nonneg_right (unintegratedCounting_shift_le f c t) ht_pos.le
      _ = unintegratedCounting f (t + ‖c‖) * (1 / t) := by ring
      _ ≤ unintegratedCounting f (t + ‖c‖) * ((1 + ‖c‖ / r₀) / (t + ‖c‖)) :=
          mul_le_mul_of_nonneg_left hcoeff (unintegratedCounting_nonneg f _)
      _ = (1 + ‖c‖ / r₀) * (unintegratedCounting f (t + ‖c‖) / (t + ‖c‖)) := by ring
  have hint_le : ∫ t in r₀..r, unintegratedCounting g t / t ≤
      (1 + ‖c‖ / r₀) * ∫ t in r₀..r, unintegratedCounting f (t + ‖c‖) / (t + ‖c‖) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hr hint_g hint_f_shift fun t ht ↦
      hpt t (by rw [uIoc_of_le hr]; exact ⟨ht.1, ht.2.le⟩)
  have hcomp : ∫ t in r₀..r, unintegratedCounting f (t + ‖c‖) / (t + ‖c‖) =
      ∫ u in (r₀ + ‖c‖)..(r + ‖c‖), unintegratedCounting f u / u :=
    intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ unintegratedCounting f u / u) ‖c‖
  rw [integral_unintegratedCounting_div_eq_logCounting_sub g hr₀_pos hr, hcomp,
    integral_unintegratedCounting_div_eq_logCounting_sub f hr₀c_pos hrc_ge] at hint_le
  have hN_nonneg : 0 ≤ logCounting f ⊤ (r₀ + ‖c‖) := logCounting_nonneg (by linarith)
  have hfac_nonneg : 0 ≤ 1 + ‖c‖ / r₀ := by positivity
  nlinarith

private lemma logCounting_shift_le_mul_add (f : ℂ → ℂ) (a : WithTop ℂ) (c : ℂ) {r₀ r : ℝ}
    (hr₀ : 1 ≤ r₀) (hr : r₀ ≤ r) :
    logCounting (fun z ↦ f (z + c)) a r ≤
      (1 + ‖c‖ / r₀) * logCounting f a (r + ‖c‖) +
        logCounting (fun z ↦ f (z + c)) a r₀ := by
  cases a with
  | top => exact logCounting_top_shift_le_mul_add f c hr₀ hr
  | coe a₀ =>
    simp only [logCounting_coe_eq_logCounting_sub_const_zero, ← logCounting_inv]
    exact logCounting_top_shift_le_mul_add (fun z ↦ (f z - a₀)⁻¹) c hr₀ hr

private lemma characteristic_shift_top_le_mul_add {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ)
    {r₀ r : ℝ} (hr₀ : 1 ≤ r₀) (hr : r₀ ≤ r) :
    characteristic (fun z ↦ f (z + c)) ⊤ r ≤
      (1 + ‖c‖ / r₀) * characteristic f ⊤ (r + ‖c‖) +
        characteristic (fun z ↦ f (z + c)) ⊤ r₀ -
        (1 + ‖c‖ / r₀) * cartanConstant f := by
  let g : ℂ → ℂ := fun z ↦ f (z + c)
  have hg : Meromorphic g := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀
  have hr_pos : 0 < r := hr₀_pos.trans_le hr
  have hrc_pos : 0 < r + ‖c‖ := by linarith [norm_nonneg c]
  rw [characteristic_top_eq_circleAverage_add_cartanConstant hg hr_pos.ne',
    characteristic_top_eq_circleAverage_add_cartanConstant hf hrc_pos.ne',
    characteristic_top_eq_circleAverage_add_cartanConstant hg hr₀_pos.ne']
  have hi₁ : CircleIntegrable (fun a : ℂ ↦ logCounting g a r) 0 1 := circleIntegrable_logCounting hg
  have hi₂ : CircleIntegrable (fun a : ℂ ↦ logCounting f a (r + ‖c‖)) 0 1 :=
    circleIntegrable_logCounting hf
  have hi₃ : CircleIntegrable (fun a : ℂ ↦ logCounting g a r₀) 0 1 :=
    circleIntegrable_logCounting hg
  have havg : circleAverage (fun a : ℂ ↦ logCounting g a r) 0 1 ≤
      (1 + ‖c‖ / r₀) * circleAverage (fun a : ℂ ↦ logCounting f a (r + ‖c‖)) 0 1 +
        circleAverage (fun a : ℂ ↦ logCounting g a r₀) 0 1 := by
    have hsmul : CircleIntegrable
        ((1 + ‖c‖ / r₀) • fun a : ℂ ↦ logCounting f a (r + ‖c‖)) 0 1 :=
      hi₂.const_smul (a := 1 + ‖c‖ / r₀)
    have hsmul_eq :
        circleAverage ((1 + ‖c‖ / r₀) • fun a : ℂ ↦ logCounting f a (r + ‖c‖)) 0 1 =
        (1 + ‖c‖ / r₀) * circleAverage (fun a : ℂ ↦ logCounting f a (r + ‖c‖)) 0 1 := by
      rw [circleAverage_smul, smul_eq_mul]
    rw [← hsmul_eq, ← circleAverage_add hsmul hi₃]
    exact circleAverage_mono hi₁ (hsmul.add hi₃) fun a _ ↦
      logCounting_shift_le_mul_add f a c hr₀ hr
  linarith

private lemma divisor_id_sub_const_univ_aux [DecidableEq ℂ] (z₀ : ℂ) :
    divisor (fun z : ℂ ↦ z - z₀) univ = Function.locallyFinsuppWithin.single z₀ 1 := by
  ext z
  rw [Function.locallyFinsuppWithin.single_apply]
  split_ifs with hz
  · subst hz; exact divisor_sub_const_self (mem_univ z)
  · exact divisor_sub_const_of_ne hz

private lemma logCounting_inv_sub_complex_sub {z₀ : ℂ} {r₁ R : ℝ}
    (hzr₁ : ‖z₀‖ ≤ r₁) (hr₁R : r₁ ≤ R) :
    logCounting (fun z : ℂ ↦ (z - z₀)⁻¹) ⊤ R -
      logCounting (fun z : ℂ ↦ (z - z₀)⁻¹) ⊤ r₁ = Real.log R - Real.log r₁ := by
  classical
  have h1 : divisor (fun z : ℂ ↦ (z - z₀)⁻¹) univ =
      -Function.locallyFinsuppWithin.single z₀ 1 := by
    rw [divisor_fun_inv, divisor_id_sub_const_univ_aux]
  have h2 : (divisor (fun z : ℂ ↦ (z - z₀)⁻¹) univ)⁻ =
      Function.locallyFinsuppWithin.single z₀ 1 := by
    rw [h1, negPart_neg]
    ext z
    simp only [Function.locallyFinsuppWithin.posPart_apply,
      Function.locallyFinsuppWithin.single_apply]
    split_ifs <;> simp
  rw [logCounting_top, h2,
    Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const (hzr₁.trans hr₁R),
    Function.locallyFinsuppWithin.logCounting_single_eq_log_sub_const hzr₁]
  by_cases hz0 : z₀ = 0 <;> simp

private lemma tendsto_characteristic_top_atTop_of_not_eventuallyEq_const {f : ℂ → ℂ}
    (hf : Meromorphic f) (hnc : ¬ ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w) :
    Tendsto (characteristic f ⊤) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  by_contra! hbdd
  have hle_M : ∀ r : ℝ, 0 < r → characteristic f ⊤ r ≤ max M 1 := fun r hr ↦ by
    obtain ⟨R, hRr, hRM⟩ := hbdd (max r 1)
    have hR_pos : 0 < R := (zero_lt_one.trans_le (le_max_right r 1)).trans_le hRr
    have hmono := characteristic_monotoneOn hf hr hR_pos ((le_max_left r 1).trans hRr)
    exact hmono.trans (hRM.le.trans (le_max_left M 1))
  have hno_pole : ∀ z : ℂ, poleMultiplicity f z = 0 := by
    intro z
    by_contra hpos
    let f₀ : ℂ → ℂ := fun w ↦ (w - z)⁻¹
    have hpm_le : ∀ w : ℂ, poleMultiplicity f₀ w ≤ poleMultiplicity f w := by
      intro w
      by_cases hwz : w = z
      · subst hwz
        have hpm_f₀ : poleMultiplicity f₀ w = 1 := by
          classical
          rw [poleMultiplicity_def, divisor_fun_inv, divisor_id_sub_const_univ_aux]
          simp
        have hpm_f : 1 ≤ poleMultiplicity f w := Nat.pos_of_ne_zero hpos
        omega
      · have hpm_f₀ : poleMultiplicity f₀ w = 0 := by
          classical
          rw [poleMultiplicity_def, divisor_fun_inv, divisor_id_sub_const_univ_aux]
          simp [hwz]
        omega
    set r₁ := max ‖z‖ 1
    have hr₁_ge1 : 1 ≤ r₁ := le_max_right ‖z‖ 1
    have hr₁_pos : 0 < r₁ := zero_lt_one.trans_le hr₁_ge1
    set R := r₁ * Real.exp (max M 1 + 1)
    have hr₁R : r₁ ≤ R := le_mul_of_one_le_right hr₁_pos.le (Real.one_le_exp (by positivity))
    have hR_pos : 0 < R := hr₁_pos.trans_le hr₁R
    have hint_le : ∫ t in r₁..R, unintegratedCounting f₀ t / t ≤
        ∫ t in r₁..R, unintegratedCounting f t / t := by
      have hi₀ : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting f₀ t / t) volume r₁ R := by
        simp_rw [div_eq_mul_inv]
        refine ((unintegratedCounting_mono f₀).monotoneOn (uIcc r₁ R)).intervalIntegrable
          |>.mul_continuousOn fun x hx ↦ (continuousAt_inv₀ ?_).continuousWithinAt
        rw [uIcc_of_le hr₁R] at hx
        exact (hr₁_pos.trans_le hx.1).ne'
      have hi₁ : IntervalIntegrable (fun t : ℝ ↦ unintegratedCounting f t / t) volume r₁ R := by
        simp_rw [div_eq_mul_inv]
        refine ((unintegratedCounting_mono f).monotoneOn (uIcc r₁ R)).intervalIntegrable
          |>.mul_continuousOn fun x hx ↦ (continuousAt_inv₀ ?_).continuousWithinAt
        rw [uIcc_of_le hr₁R] at hx
        exact (hr₁_pos.trans_le hx.1).ne'
      exact intervalIntegral.integral_mono_on hr₁R hi₀ hi₁ fun t ht ↦
        div_le_div_of_nonneg_right
          (unintegratedCounting_mono_of_pointwise fun w _ ↦ hpm_le w) (hr₁_pos.trans_le ht.1).le
    rw [integral_unintegratedCounting_div_eq_logCounting_sub f₀ hr₁_pos hr₁R,
      integral_unintegratedCounting_div_eq_logCounting_sub f hr₁_pos hr₁R,
      logCounting_inv_sub_complex_sub (le_max_left ‖z‖ 1) hr₁R] at hint_le
    have hlog_diff : Real.log R - Real.log r₁ = max M 1 + 1 := by
      rw [← Real.log_div hR_pos.ne' hr₁_pos.ne',
        show R / r₁ = Real.exp (max M 1 + 1) by dsimp [R]; field_simp [hr₁_pos.ne'],
        Real.log_exp]
    have hN₀ : 0 ≤ logCounting f ⊤ r₁ := logCounting_nonneg hr₁_ge1
    have hN_ge : max M 1 + 1 ≤ logCounting f ⊤ R := by linarith
    have hT_ge : logCounting f ⊤ R ≤ characteristic f ⊤ R := by
      have hm : 0 ≤ proximity f ⊤ R := proximity_nonneg (f := f) (a := ⊤) R
      change logCounting f ⊤ R ≤ proximity f ⊤ R + logCounting f ⊤ R
      linarith
    linarith [hle_M R hR_pos]
  have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := fun u htop ↦
    hnc ⟨0, hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨u, htop⟩⟩
  let fnf : ℂ → ℂ := fun z ↦ toMeromorphicNFAt f z z
  have hfnf_diff : Differentiable ℂ fnf := by
    intro z
    have hord_nn : 0 ≤ meromorphicOrderAt f z := by
      have hpm := hno_pole z
      rw [poleMultiplicity_def, divisor_apply hf.meromorphicOn (mem_univ z)] at hpm
      lift meromorphicOrderAt f z to ℤ using hntop z with k hk
      have hk_nn : 0 ≤ k := by
        change (-(WithTop.untop₀ (↑k : WithTop ℤ))).toNat = 0 at hpm
        simp only [WithTop.untop₀_coe] at hpm
        omega
      exact_mod_cast hk_nn
    have han_loc : AnalyticAt ℂ (toMeromorphicNFAt f z) z :=
      (hf z).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hord_nn
    have hev_eq : fnf =ᶠ[𝓝 z] toMeromorphicNFAt f z := by
      have hne_z : ∀ᶠ w in 𝓝 z, w ≠ z → f w = toMeromorphicNFAt f z w :=
        eventually_nhdsWithin_iff.mp (hf z).eq_nhdsNE_toMeromorphicNFAt
      filter_upwards [han_loc.eventually_analyticAt, eventually_eventually_nhds.mpr hne_z]
        with w hwan hw_nhds
      by_cases hwz : w = z
      · subst hwz; rfl
      · have hfg_nhds : f =ᶠ[𝓝 w] toMeromorphicNFAt f z := by
          filter_upwards [hw_nhds, isOpen_ne.mem_nhds hwz] with u hu huz
          exact hu huz
        have hself : toMeromorphicNFAt f w w = toMeromorphicNFAt (toMeromorphicNFAt f z) w w :=
          (toMeromorphicNFAt_eventuallyEq_nhds_congr
            (hfg_nhds.filter_mono nhdsWithin_le_nhds)).eq_of_nhds
        rw [toMeromorphicNFAt_eq_self.mpr hwan.meromorphicNFAt] at hself
        exact hself
    exact (han_loc.congr hev_eq.symm).differentiableAt
  have hfnf_codiscrete : fnf =ᶠ[codiscrete ℂ] f := by
    filter_upwards [hf.meromorphicOn.analyticAt_mem_codiscreteWithin] with z hzan
    dsimp [fnf]
    rw [toMeromorphicNFAt_eq_self.mpr hzan.meromorphicNFAt]
  have hbound_all : ∀ z : ℂ, ‖fnf z‖ ≤ Real.exp (3 * max M 1) := by
    intro z
    set R := 2 * (‖z‖ + 1)
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg z]
    have hzR : ‖z‖ < R := by dsimp [R]; linarith [norm_nonneg z]
    have hpos := posLog_norm_le_characteristic_of_differentiable hfnf_diff z hzR
    rw [characteristic_congr_codiscrete hfnf_codiscrete hR_pos.ne'] at hpos
    have hratio : (R + ‖z‖) / (R - ‖z‖) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      dsimp [R]; linarith [norm_nonneg z]
    have hpl : Real.posLog ‖fnf z‖ ≤ 3 * max M 1 := by
      have hTR : characteristic f ⊤ R ≤ max M 1 := hle_M R hR_pos
      have hTR_nn : 0 ≤ characteristic f ⊤ R := characteristic_nonneg hR_ge1
      nlinarith
    rcases le_or_gt ‖fnf z‖ 1 with hle1 | hgt1
    · exact hle1.trans (Real.one_le_exp (by positivity))
    · rw [Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact hgt1.le)] at hpl
      exact (Real.exp_log (zero_lt_one.trans hgt1)).symm.trans_le (Real.exp_le_exp.mpr hpl)
  have hfnf_const : ∀ z : ℂ, fnf z = fnf 0 := fun z ↦
    hfnf_diff.apply_eq_apply_of_bounded
      (isBounded_iff_forall_norm_le.mpr
        ⟨Real.exp (3 * max M 1), by rintro _ ⟨w, rfl⟩; exact hbound_all w⟩)
      z 0
  exact hnc ⟨fnf 0, hfnf_codiscrete.symm.trans (Eventually.of_forall hfnf_const)⟩

/-- For any meromorphic function `f : ℂ → ℂ`, nonzero constant `c ≠ 0`, and `ε > 0`, eventually
`characteristic (fun z ↦ f (z + c)) ⊤ r ≤ (1 + ε) * characteristic f ⊤ (r + ‖c‖)` as `r → +∞`. -/
theorem lemma_2_3_upper {f : ℂ → ℂ} (hf : Meromorphic f) {c : ℂ} (hc : c ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop,
      characteristic (fun z ↦ f (z + c)) ⊤ r ≤ (1 + ε) * characteristic f ⊤ (r + ‖c‖) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  by_cases hconst : ∃ w : ℂ, f =ᶠ[codiscrete ℂ] fun _ ↦ w
  · obtain ⟨w, hw⟩ := hconst
    have hgw : (fun z ↦ f (z + c)) =ᶠ[codiscrete ℂ] fun _ ↦ w :=
      (eventually_codiscrete_comp_add_aux c hw).mono fun z hz ↦ hz
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hrc_pos : 0 < r + ‖c‖ := by linarith
    rw [characteristic_congr_codiscrete hgw hr_pos.ne',
      characteristic_congr_codiscrete hw hrc_pos.ne', characteristic_const]
    nlinarith [Real.posLog_nonneg (x := ‖w‖)]
  · have htend : Tendsto (characteristic f ⊤) atTop atTop :=
      tendsto_characteristic_top_atTop_of_not_eventuallyEq_const hf hconst
    set r₀ := max 1 (2 * ‖c‖ / ε)
    have hr₀_ge1 : 1 ≤ r₀ := le_max_left 1 _
    have hr₀_pos : 0 < r₀ := zero_lt_one.trans_le hr₀_ge1
    have hc_div : ‖c‖ / r₀ ≤ ε / 2 := by
      rw [div_le_iff₀ hr₀_pos]
      have h1 : 2 * ‖c‖ / ε ≤ r₀ := le_max_right 1 _
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    let K := characteristic (fun z ↦ f (z + c)) ⊤ r₀ - (1 + ‖c‖ / r₀) * cartanConstant f
    have htend_shift : Tendsto (fun r : ℝ ↦ characteristic f ⊤ (r + ‖c‖)) atTop atTop :=
      htend.comp (tendsto_id.atTop_add tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop r₀,
      htend_shift.eventually_ge_atTop (max (2 * K / ε) 0)] with r hr hTK
    have hstep := characteristic_shift_top_le_mul_add hf c hr₀_ge1 hr
    have hT_nn : 0 ≤ characteristic f ⊤ (r + ‖c‖) := characteristic_nonneg (by linarith)
    have hK_le : K ≤ (ε / 2) * characteristic f ⊤ (r + ‖c‖) := by
      have h1 : 2 * K / ε ≤ characteristic f ⊤ (r + ‖c‖) := (le_max_left _ _).trans hTK
      have h2 := (div_le_iff₀ hε).mp h1
      linarith
    nlinarith

/-- For any meromorphic function `f : ℂ → ℂ`, nonzero constant `c ≠ 0`, and `ε > 0`, eventually
`(1 - ε) * characteristic f ⊤ (r - ‖c‖) ≤ characteristic (fun z ↦ f (z + c)) ⊤ r` as `r → +∞`. -/
theorem lemma_2_3_lower {f : ℂ → ℂ} (hf : Meromorphic f) {c : ℂ} (hc : c ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop,
      (1 - ε) * characteristic f ⊤ (r - ‖c‖) ≤ characteristic (fun z ↦ f (z + c)) ⊤ r := by
  let g : ℂ → ℂ := fun z ↦ f (z + c)
  have hg : Meromorphic g := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hnegc : -c ≠ 0 := neg_ne_zero.mpr hc
  rcases le_or_gt 1 ε with hε1 | hε1
  · filter_upwards [eventually_ge_atTop (‖c‖ + 1)] with r hr
    have hTg_nn : 0 ≤ characteristic g ⊤ r := characteristic_nonneg (by linarith [norm_nonneg c])
    have hTf_nn : 0 ≤ characteristic f ⊤ (r - ‖c‖) := characteristic_nonneg (by linarith)
    nlinarith
  · have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hε'_pos : 0 < ε / (1 - ε) := div_pos hε h1m_pos
    have hup := lemma_2_3_upper hg hnegc hε'_pos
    have htend : Tendsto (fun r : ℝ ↦ r - ‖c‖) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (‖c‖ + 1), htend.eventually hup] with r hr hstep
    have hge_id : (fun z ↦ g (z + -c)) = f := by
      ext z; simp [g]
    rw [norm_neg, sub_add_cancel, hge_id] at hstep
    have hfac : (1 - ε) * (1 + ε / (1 - ε)) = 1 := by
      field_simp [h1m_pos.ne']; ring
    have hmul := mul_le_mul_of_nonneg_left hstep h1m_pos.le
    rw [← mul_assoc, hfac, one_mul] at hmul
    exact hmul

/-- For any meromorphic function `f : ℂ → ℂ` and `c : ℂ`,
`nevanlinnaOrder (fun z ↦ f (z + c)) = nevanlinnaOrder f`. -/
theorem lemma_2_3_nevanlinnaOrder {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    nevanlinnaOrder (fun z ↦ f (z + c)) = nevanlinnaOrder f :=
  nevanlinnaOrder_shift hf c

/-- For any meromorphic function `f : ℂ → ℂ` and `c : ℂ`,
`lowerOrder (fun z ↦ f (z + c)) = lowerOrder f`. -/
theorem lemma_2_3_lowerOrder {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    lowerOrder (fun z ↦ f (z + c)) = lowerOrder f :=
  lowerOrder_shift hf c

/-! ### Lemma 2.4: Two-Sided Pointwise Modulus Sandwich -/

/-- For any meromorphic function `f : ℂ → ℂ` not codiscretely zero of finite order
`nevanlinnaOrder f < ⊤` and any `ε > 0`, there exists a measurable subset `E₃ ⊆ Set.Ioi 1` of
finite Lebesgue measure (`volume E₃ < ⊤`) and finite logarithmic measure (`HasFiniteLogMeasure E₃`)
such that for all `z : ℂ` with `‖z‖ ∉ Set.Icc 0 1 ∪ E₃`,
`Real.exp (-‖z‖ ^ ((nevanlinnaOrder f).toReal + ε)) ≤ ‖f z‖` and
`‖f z‖ ≤ Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal + ε))`. -/
theorem lemma_2_4 {f : ℂ → ℂ} (hf : Meromorphic f) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0))
    (hfin : nevanlinnaOrder f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ E₃ : Set ℝ, E₃ ⊆ Set.Ioi 1 ∧ MeasurableSet E₃ ∧ volume E₃ < ⊤ ∧
      HasFiniteLogMeasure E₃ ∧
      ∀ z : ℂ, ‖z‖ ∉ Set.Icc 0 1 ∪ E₃ →
        Real.exp (-‖z‖ ^ ((nevanlinnaOrder f).toReal + ε)) ≤ ‖f z‖ ∧
        ‖f z‖ ≤ Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal + ε)) := by
  obtain ⟨E₃, hE₃_sub, hE₃_meas, hE₃_vol, hE₃_log, hE₃_bd⟩ :=
    exists_hasFiniteLogMeasure_norm_le_exp hf hne hfin hε
  refine ⟨E₃, hE₃_sub, hE₃_meas, hE₃_vol, hE₃_log, fun z hz ↦ ?_⟩
  have hz1 : 1 < ‖z‖ := by
    by_contra! hle
    exact hz (Or.inl ⟨norm_nonneg z, hle⟩)
  have hzE : ‖z‖ ∉ E₃ := fun hmem ↦ hz (Or.inr hmem)
  obtain ⟨_, _, hlo, hhi⟩ := hE₃_bd z hz1 hzE
  exact ⟨hlo, hhi⟩

/-! ### Lemma 2.5: Lower-Order Maximum-Modulus Witness Set -/

/-- For any entire function `f : ℂ → ℂ` with `lowerOrder f < ⊤` and any `ε > 0`, there exists a
subset `E₄ ⊆ Set.Ioi 1` of infinite logarithmic measure (`¬ HasFiniteLogMeasure E₄`) along which
`Real.posLog (Real.posLog (maxMod f r)) / Real.log r → (lowerOrder f).toReal` and
`maxMod f r < Real.exp (r ^ ((lowerOrder f).toReal + ε))` for all `r ∈ E₄`. -/
theorem lemma_2_5 {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hfin : lowerOrder f < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E₄ : Set ℝ, E₄ ⊆ Set.Ioi 1 ∧ ¬ HasFiniteLogMeasure E₄ ∧
      Filter.Tendsto (fun r : ℝ ↦ Real.posLog (Real.posLog (maxMod f r)) / Real.log r)
        (Filter.atTop ⊓ Filter.principal E₄) (𝓝 (lowerOrder f).toReal) ∧
      ∀ r ∈ E₄, maxMod f r < Real.exp (r ^ ((lowerOrder f).toReal + ε)) := by
  obtain ⟨E₄, hE₄_sub, hE₄_inf, hE₄_bd, hE₄_lim⟩ :=
    exists_not_hasFiniteLogMeasure_maxMod_lt_exp hf hfin hε
  exact ⟨E₄, hE₄_sub, hE₄_inf, hE₄_lim, hE₄_bd⟩

/-! ### Lemma 2.6: Lower-Type Maximum-Modulus Witness Set (Repaired + Counterexample) -/

/-- Finite-lower-type specialization of the lower-type maximum-modulus radial-set theorem for an
entire function `f : ℂ → ℂ` with `0 < lowerOrder f < ⊤` and `maxModLowerType f < ⊤`. -/
theorem lemma_2_6_repaired_toReal {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hpos : 0 < lowerOrder f) (hfin : lowerOrder f < ⊤) (htau : maxModLowerType f < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E₅ : Set ℝ, E₅ ⊆ Set.Ioi 1 ∧ ¬ HasFiniteLogMeasure E₅ ∧
      Filter.Tendsto
        (fun r : ℝ ↦ Real.log (maxMod f r) / r ^ (lowerOrder f).toReal)
        (Filter.atTop ⊓ Filter.principal E₅) (𝓝 (maxModLowerType f).toReal) ∧
      ∀ r ∈ E₅,
        maxMod f r < Real.exp (((maxModLowerType f).toReal + ε) * r ^ (lowerOrder f).toReal) := by
  obtain ⟨E₅, hE₅_sub, hE₅_inf, hE₅_bd, hE₅_lim⟩ :=
    exists_not_hasFiniteLogMeasure_maxMod_lt_exp_type hf hpos hfin htau hε
  exact ⟨E₅, hE₅_sub, hE₅_inf, hE₅_lim, hE₅_bd⟩

/-- For any entire function `f : ℂ → ℂ` with `0 < lowerOrder f < ⊤` and any `ε > 0`, there exists
a subset `E₅ ⊆ Set.Ioi 1` of infinite logarithmic measure (`¬ HasFiniteLogMeasure E₅`) along which
`ENNReal.ofReal (Real.log (maxMod f r) / r ^ (lowerOrder f).toReal) → maxModLowerType f` and
`ENNReal.ofReal (Real.posLog (maxMod f r)) < (maxModLowerType f + ENNReal.ofReal ε) *
ENNReal.ofReal (r ^ (lowerOrder f).toReal)` for all `r ∈ E₅`. -/
theorem lemma_2_6_repaired {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hpos : 0 < lowerOrder f) (hfin : lowerOrder f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ E₅ : Set ℝ, E₅ ⊆ Set.Ioi 1 ∧ ¬ HasFiniteLogMeasure E₅ ∧
      Filter.Tendsto
        (fun r : ℝ ↦ ENNReal.ofReal (Real.log (maxMod f r) / r ^ (lowerOrder f).toReal))
        (Filter.atTop ⊓ Filter.principal E₅) (𝓝 (maxModLowerType f)) ∧
      ∀ r ∈ E₅,
        ENNReal.ofReal (Real.posLog (maxMod f r)) <
          (maxModLowerType f + ENNReal.ofReal ε) *
            ENNReal.ofReal (r ^ (lowerOrder f).toReal) := by
  rcases lt_or_eq_of_le (le_top : maxModLowerType f ≤ ⊤) with htau | htop
  · obtain ⟨E₅, hsub, hinf, hlim, hbd⟩ := lemma_2_6_repaired_toReal hf hpos hfin htau hε
    refine ⟨E₅, hsub, hinf, ?_, fun r hr ↦ ?_⟩
    · have hcont := (ENNReal.continuous_ofReal.tendsto (maxModLowerType f).toReal).comp hlim
      rwa [ENNReal.ofReal_toReal htau.ne] at hcont
    · have hr_pos : 0 < r := zero_lt_one.trans (hsub hr)
      have hrpow_pos : 0 < r ^ (lowerOrder f).toReal := Real.rpow_pos_of_pos hr_pos _
      set B : ℝ := ((maxModLowerType f).toReal + ε) * r ^ (lowerOrder f).toReal
      have hB_pos : 0 < B :=
        mul_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε) hrpow_pos
      have hpl_lt : Real.posLog (maxMod f r) < B := by
        rcases le_or_gt (maxMod f r) 1 with hle1 | hgt1
        · rw [(Real.posLog_eq_zero_iff _).mpr
            (by rw [abs_of_nonneg (maxMod_nonneg f r)]; exact hle1)]
          exact hB_pos
        · rw [Real.posLog_eq_log (hgt1.le.trans (le_abs_self _))]
          have hlog := Real.log_lt_log (zero_lt_one.trans hgt1) (hbd r hr)
          rwa [Real.log_exp] at hlog
      have hof : ENNReal.ofReal (Real.posLog (maxMod f r)) < ENNReal.ofReal B :=
        (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr hpl_lt
      have hB_eq : ENNReal.ofReal B =
          (maxModLowerType f + ENNReal.ofReal ε) * ENNReal.ofReal (r ^ (lowerOrder f).toReal) := by
        dsimp [B]
        rw [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal htau.ne]
      exact hB_eq ▸ hof
  · obtain ⟨E₅, hsub, hinf, _, _⟩ :=
      exists_not_hasFiniteLogMeasure_maxMod_lt_exp hf hfin zero_lt_one
    refine ⟨E₅, hsub, hinf, ?_, fun r hr ↦ ?_⟩
    · rw [htop]
      refine (ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun a ↦ ?_).mono_left inf_le_left
      set c : ℝ := (a : ℝ) + 1
      have hc_pos : 0 < c := by positivity
      have hc_lt : ENNReal.ofReal c < maxModLowerType f := htop ▸ ENNReal.ofReal_lt_top
      have hev := eventually_exp_mul_le_maxMod_of_lt_lowerType hc_pos hc_lt
      rw [maxModLowerOrder_eq_lowerOrder hf] at hev
      filter_upwards [eventually_gt_atTop (1 : ℝ), hev] with r hr1 hmax
      have hrpow_pos : 0 < r ^ (lowerOrder f).toReal :=
        Real.rpow_pos_of_pos (zero_lt_one.trans hr1) _
      have hexp_pos : 0 < Real.exp (c * r ^ (lowerOrder f).toReal) := Real.exp_pos _
      have hlog_le : c * r ^ (lowerOrder f).toReal ≤ Real.log (maxMod f r) := by
        simpa [Real.log_exp] using Real.log_le_log hexp_pos hmax
      have hdiv_ge : c ≤ Real.log (maxMod f r) / r ^ (lowerOrder f).toReal :=
        (le_div_iff₀ hrpow_pos).mpr hlog_le
      have ha_lt_c : (a : ℝ≥0∞) < ENNReal.ofReal c := by
        have h1 : (a : ℝ) < c := by dsimp [c]; linarith
        exact (ENNReal.ofReal_coe_nnreal (p := a)) ▸ (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr h1
      exact ha_lt_c.trans_le (ENNReal.ofReal_le_ofReal hdiv_ge)
    · have hr_pos : 0 < r := zero_lt_one.trans (hsub hr)
      have hrpow_ne : ENNReal.ofReal (r ^ (lowerOrder f).toReal) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr_pos _)).ne'
      rw [htop, top_add, ENNReal.top_mul hrpow_ne]
      exact ENNReal.ofReal_lt_top

/-- Counterexample to the unrepaired `Real.log r` denominator in the lower-type radial-limit
formula: `Complex.exp` is entire with `0 < lowerOrder Complex.exp = 1 < ⊤` and
`maxModLowerType Complex.exp = 1 < ⊤`, yet no subset `E₅ ⊆ Set.Ioi 1` of infinite logarithmic
measure satisfies
`Real.log (maxMod Complex.exp r) / Real.log r → (maxModLowerType Complex.exp).toReal`. -/
theorem not_lemma_2_6_unrepaired :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ 0 < lowerOrder f ∧ lowerOrder f < ⊤ ∧
      maxModLowerType f < ⊤ ∧
      ¬ ∃ E₅ : Set ℝ, E₅ ⊆ Set.Ioi 1 ∧ ¬ HasFiniteLogMeasure E₅ ∧
        Filter.Tendsto (fun r : ℝ ↦ Real.log (maxMod f r) / Real.log r)
          (Filter.atTop ⊓ Filter.principal E₅) (𝓝 (maxModLowerType f).toReal) := by
  refine ⟨Complex.exp, Complex.differentiable_exp, ?_, ?_, ?_, ?_⟩
  · rw [← maxModLowerOrder_eq_lowerOrder Complex.differentiable_exp, maxModLowerOrder_cexp]
    exact zero_lt_one
  · rw [← maxModLowerOrder_eq_lowerOrder Complex.differentiable_exp, maxModLowerOrder_cexp]
    exact ENNReal.one_lt_top
  · rw [maxModLowerType_cexp]
    exact ENNReal.one_lt_top
  · rintro ⟨E₅, _, hE₅_inf, hlim⟩
    have hE₅_unb : ∀ R : ℝ, ∃ r ∈ E₅, R < r := by
      intro R
      have hfreq := frequently_notMem_atTop_of_not_hasFiniteLogMeasure hE₅_inf
        hasFiniteLogMeasure_empty
      rw [Filter.frequently_atTop] at hfreq
      obtain ⟨r, hrR, hrE₅, _⟩ := hfreq (R + 1)
      exact ⟨r, hrE₅, by linarith⟩
    exact not_exists_unbounded_tendsto_log_maxMod_cexp_div_log_eq ⟨E₅, hE₅_unb, hlim⟩

/-! ### Lemma 2.7: Chiang–Feng Proximity Difference Estimate -/

/-- For any meromorphic function `f : ℂ → ℂ` of finite order `nevanlinnaOrder f < ⊤`, any
`c₁, c₂ : ℂ`, and any `ε > 0`,
`proximity (fun z ↦ f (z + c₁) / f (z + c₂)) ⊤ =O[atTop]`
`fun r ↦ r ^ ((nevanlinnaOrder f).toReal - 1 + ε)`. -/
theorem lemma_2_7 {f : ℂ → ℂ} (hf : Meromorphic f) (hfin : nevanlinnaOrder f < ⊤)
    (c₁ c₂ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    proximity (fun z ↦ f (z + c₁) / f (z + c₂)) ⊤ =O[atTop]
      fun r : ℝ ↦ r ^ ((nevanlinnaOrder f).toReal - 1 + ε) :=
  isBigO_proximity_shift_div_shift_rpow hf hfin c₁ c₂ hε

/-! ### Lemma 2.8: Logarithmic Derivative Lemma -/

/-- For any meromorphic function `f : ℂ → ℂ` and `k : ℕ`, there exists a measurable subset
`E₆ : Set ℝ` of finite Lebesgue measure (`volume E₆ < ⊤`) and a constant `C ≥ 1` such that for all
`r ≥ 1` with `r ∉ E₆`,
`proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r ≤`
`C * (posLog (characteristic f ⊤ r) + Real.log r + 1)`. -/
theorem lemma_2_8_general {f : ℂ → ℂ} (hf : Meromorphic f) (k : ℕ) :
    ∃ E₆ : Set ℝ, MeasurableSet E₆ ∧ volume E₆ < ⊤ ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ ⦃r : ℝ⦄, 1 ≤ r → r ∉ E₆ →
        proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ r ≤
          C * (posLog (characteristic f ⊤ r) + Real.log r + 1) := by
  obtain ⟨E₆, hE₆_meas, _, hE₆_vol, C, hC1, hbd⟩ :=
    exists_measurableSet_volume_lt_top_proximity_iteratedDeriv_div_le hf k
  exact ⟨E₆, hE₆_meas, hE₆_vol, C, hC1, fun r hr1 hrE ↦ (hbd hr1 hrE).1⟩

/-- For any meromorphic function `f : ℂ → ℂ` of finite order `nevanlinnaOrder f < ⊤` and `k : ℕ`,
`proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ =O[atTop] Real.log`. -/
theorem lemma_2_8_finite_order {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : nevanlinnaOrder f < ⊤) (k : ℕ) :
    proximity (fun z ↦ iteratedDeriv k f z / f z) ⊤ =O[atTop] Real.log :=
  isBigO_proximity_iteratedDeriv_div_log hf (nevanlinnaOrder_lt_top_iff.mp hfin) k

/-! ### Lemma 2.9: Lower-Order Characteristic Witness Set -/

/-- For any meromorphic function `f : ℂ → ℂ` with `lowerOrder f < ⊤` and any `ε > 0`, there exists
a subset `E₇ ⊆ Set.Ioi 1` of infinite logarithmic measure (`¬ HasFiniteLogMeasure E₇`) such that
for all `r ∈ E₇`, `characteristic f ⊤ r < r ^ ((lowerOrder f).toReal + ε)`. -/
theorem lemma_2_9 {f : ℂ → ℂ} (hf : Meromorphic f) (hfin : lowerOrder f < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E₇ : Set ℝ, E₇ ⊆ Set.Ioi 1 ∧ ¬ HasFiniteLogMeasure E₇ ∧
      ∀ r ∈ E₇, characteristic f ⊤ r < r ^ ((lowerOrder f).toReal + ε) := by
  obtain ⟨E₇, hE₇_sub, hE₇_inf, hE₇_bd, _⟩ :=
    exists_not_hasFiniteLogMeasure_characteristic_lt_rpow hf hfin hε
  exact ⟨E₇, hE₇_sub, hE₇_inf, hE₇_bd⟩

/-! ### Lemma 2.10: Lower-Type Characteristic Witness Set -/

/-- Finite-lower-type specialization of the lower-type characteristic radial-set theorem for a
meromorphic function `f : ℂ → ℂ` with `0 < lowerOrder f < ⊤` and `lowerType f < ⊤`. -/
theorem lemma_2_10_toReal {f : ℂ → ℂ} (hf : Meromorphic f)
    (hpos : 0 < lowerOrder f) (hfin : lowerOrder f < ⊤) (htau : lowerType f < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E₈ : Set ℝ, E₈ ⊆ Set.Ioi 1 ∧ ¬ HasFiniteLogMeasure E₈ ∧
      ∀ r ∈ E₈,
        characteristic f ⊤ r < ((lowerType f).toReal + ε) * r ^ (lowerOrder f).toReal := by
  obtain ⟨E₈, hE₈_sub, hE₈_inf, hE₈_bd, _⟩ :=
    exists_not_hasFiniteLogMeasure_characteristic_lt_type_mul hf hpos hfin htau hε
  exact ⟨E₈, hE₈_sub, hE₈_inf, hE₈_bd⟩

/-- For any meromorphic function `f : ℂ → ℂ` with `0 < lowerOrder f < ⊤` and any `ε > 0`, there
exists a subset `E₈ ⊆ Set.Ioi 1` of infinite logarithmic measure (`¬ HasFiniteLogMeasure E₈`) such
that for all `r ∈ E₈`,
`ENNReal.ofReal (characteristic f ⊤ r) < (lowerType f + ENNReal.ofReal ε) *
ENNReal.ofReal (r ^ (lowerOrder f).toReal)`. -/
theorem lemma_2_10 {f : ℂ → ℂ} (hf : Meromorphic f)
    (hpos : 0 < lowerOrder f) (hfin : lowerOrder f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ E₈ : Set ℝ, E₈ ⊆ Set.Ioi 1 ∧ ¬ HasFiniteLogMeasure E₈ ∧
      ∀ r ∈ E₈,
        ENNReal.ofReal (characteristic f ⊤ r) <
          (lowerType f + ENNReal.ofReal ε) *
            ENNReal.ofReal (r ^ (lowerOrder f).toReal) := by
  rcases lt_or_eq_of_le (le_top : lowerType f ≤ ⊤) with htau | htop
  · obtain ⟨E₈, hsub, hinf, hbd⟩ := lemma_2_10_toReal hf hpos hfin htau hε
    refine ⟨E₈, hsub, hinf, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := zero_lt_one.trans (hsub hr)
    have hrpow_pos : 0 < r ^ (lowerOrder f).toReal := Real.rpow_pos_of_pos hr_pos _
    set B : ℝ := ((lowerType f).toReal + ε) * r ^ (lowerOrder f).toReal
    have hB_pos : 0 < B :=
      mul_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε) hrpow_pos
    have hof : ENNReal.ofReal (characteristic f ⊤ r) < ENNReal.ofReal B :=
      (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr (hbd r hr)
    have hB_eq : ENNReal.ofReal B =
        (lowerType f + ENNReal.ofReal ε) * ENNReal.ofReal (r ^ (lowerOrder f).toReal) := by
      dsimp [B]
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal htau.ne]
    exact hB_eq ▸ hof
  · obtain ⟨E₈, hsub, hinf, _⟩ := lemma_2_9 hf hfin zero_lt_one
    refine ⟨E₈, hsub, hinf, fun r hr ↦ ?_⟩
    have hr_pos : 0 < r := zero_lt_one.trans (hsub hr)
    have hrpow_ne : ENNReal.ofReal (r ^ (lowerOrder f).toReal) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr_pos _)).ne'
    rw [htop, top_add, ENNReal.top_mul hrpow_ne]
    exact ENNReal.ofReal_lt_top

end Papers.arxiv_2106_00101
