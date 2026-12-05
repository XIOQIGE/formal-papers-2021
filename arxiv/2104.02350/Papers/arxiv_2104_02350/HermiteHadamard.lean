module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Saeid Hashemi Karouei,
Mohammad Sadegh Asgari, and Mohsen Shah Hosseini, "On Reversing Operator
Choi-Davis-Jensen inequality", arXiv:2104.02350 (v1), https://arxiv.org/abs/2104.02350.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Kantorovich
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Scalar Hermite–Hadamard and Power-Chord Refinements

This module formalizes the scalar convex-analytic results in Sections 1 and 2 of Seyyed Saeid
Hashemi Karouei, Mohammad Sadegh Asgari, and Mohsen Shah Hosseini, *On Reversing Operator
Choi-Davis-Jensen inequality* (arXiv:2104.02350v1):

1. Automatic Lebesgue interval integrability of real-valued convex functions on arbitrary subsets
   of $\mathbb{R}$ (`Papers.arxiv_2104_02350.convexOn_intervalIntegrable_of_mem`) without
   auxiliary continuity hypotheses, and the classical two-sided Hermite–Hadamard inequality
   (`Papers.arxiv_2104_02350.hermite_hadamard_bounds`).
2. Lebesgue interval integrability of the $t$-power chord interpolant
   (`Papers.arxiv_2104_02350.intervalIntegrable_rpow_chord`) and the repaired power-chord
   refinement of the upper Hermite–Hadamard inequality, both under the paper's universal exponent
   hypothesis (`Papers.arxiv_2104_02350.hermite_hadamard_rpow_refinement`) and under convexity at
   a single exponent $t \in (0, 1)$ without assuming continuity of $f$
   (`Papers.arxiv_2104_02350.hermite_hadamard_rpow_refinement_of_single`), together with a
   concrete exponential counterexample to the unnormalized printed formula
   (`Papers.arxiv_2104_02350.not_hermite_hadamard_rpow_unnormalized`).
3. The pointwise Mercer-type two-chord refinement for reflected points $z$ and $a + b - z$ on
   $[a, b]$ (`Papers.arxiv_2104_02350.mercer_rpow_refinement`).

## Main declarations

- `Papers.arxiv_2104_02350.convexOn_intervalIntegrable_of_mem`: any function convex on
  $J \subseteq \mathbb{R}$ is interval integrable with respect to Lebesgue measure between any two
  points $a, b \in J$.
- `Papers.arxiv_2104_02350.hermite_hadamard_bounds`: classical Hermite–Hadamard midpoint and
  trapezoid bounds for $f$ convex on $J \subseteq \mathbb{R}$ with $a, b \in J$ and $a < b$.
- `Papers.arxiv_2104_02350.intervalIntegrable_rpow_chord`: interval integrability of the
  $t$-power chord integrand
  $z \mapsto \bigl(\frac{z - a}{b - a} f(a)^t + \frac{b - z}{b - a} f(b)^t\bigr)^{1/t}$.
- `Papers.arxiv_2104_02350.hermite_hadamard_rpow_refinement_of_single`: sharp single-exponent
  power-chord refinement of the upper Hermite–Hadamard bound for positive $f$ with $f^t$ convex on
  $J$.
- `Papers.arxiv_2104_02350.hermite_hadamard_rpow_refinement`: power-chord refinement of the upper
  Hermite–Hadamard bound under the paper's universal hypothesis $\forall s \in (0, 1)$, $f^s$ is
  convex on $J$.
- `Papers.arxiv_2104_02350.not_hermite_hadamard_rpow_unnormalized`: unconditional counterexample
  showing that the unnormalized middle-right integral in the printed statement fails for $f = \exp$
  on $[0, 3]$ at $t = 1/2$ while satisfying all hypotheses.
- `Papers.arxiv_2104_02350.mercer_rpow_refinement`: pointwise two-sided bound on $f(a + b - z)$
  via symmetric $t$-power chords on $[a, b]$.

## Source correspondence

Read against `main.tex` (arXiv:2104.02350v1):

- Section 1, Theorem A (``, lines 85–86):
  `Papers.arxiv_2104_02350.convexOn_intervalIntegrable_of_mem`,
  `Papers.arxiv_2104_02350.hermite_hadamard_bounds`.
- Section 2, Theorem 2.1 (``, lines 142–198):
  `Papers.arxiv_2104_02350.intervalIntegrable_rpow_chord`,
  `Papers.arxiv_2104_02350.hermite_hadamard_rpow_refinement`,
  `Papers.arxiv_2104_02350.hermite_hadamard_rpow_refinement_of_single`,
  `Papers.arxiv_2104_02350.not_hermite_hadamard_rpow_unnormalized`.
- Section 2, Remark 2.2 (lines 200–209):
  `Papers.arxiv_2104_02350.mercer_rpow_refinement`.

## Formalization Notes

- **Statement discrepancy in Section 2, Theorem 2.1 (``, lines 142–148)**: When
  integrating inequality `(2.5)` (lines 189–196) over $z \in [a, b]$ at line 197, the displayed
  statement omits the interval-length factor $\frac{1}{b - a}$ in front of the middle-right
  integral $\int_a^b \bigl(\frac{z - a}{b - a} f^t(a) + \frac{b - z}{b - a} f^t(b)\bigr)^{1/t}\,dz$
  and omits the ordering condition $a < b$ used in the proof at line 167 (`z \in [a, b]` and
  division by `b - a`, matching Theorem A). Without $\frac{1}{b - a}$, the right-hand inequality
  fails even for $a < b$ on smooth strictly positive data satisfying every hypothesis, as proved in
  `Papers.arxiv_2104_02350.not_hermite_hadamard_rpow_unnormalized` ($J = [0, 3]$, $f = \exp$,
  $a = 0$, $b = 3$, $t = 1/2$). Both `Papers.arxiv_2104_02350.hermite_hadamard_rpow_refinement`
  and `Papers.arxiv_2104_02350.hermite_hadamard_rpow_refinement_of_single` restore
  $\frac{1}{b - a}$ and $a < b$.
- **Hypothesis note on Section 2, Theorem 2.1 and Remark 2.2**: The proof of Theorem 2.1 (lines
  150–198) uses convexity of $f^t$ only at the single exponent $t \in (0, 1)$, which already
  implies convexity of $f = (f^t)^{1/t}$ and hence Lebesgue interval integrability of $f$ via
  `Papers.arxiv_2104_02350.convexOn_intervalIntegrable_of_mem`. We formalize both the paper's
  universal statement (`Papers.arxiv_2104_02350.hermite_hadamard_rpow_refinement`) and the
  single-exponent refinement
  (`Papers.arxiv_2104_02350.hermite_hadamard_rpow_refinement_of_single`), as well as
  `Papers.arxiv_2104_02350.mercer_rpow_refinement` under single-exponent convexity.
-/

public section

namespace Papers.arxiv_2104_02350

open PaperLib
open MeasureTheory Set

section PrivateHelpers

private lemma refl_mem_Icc {a b z : ℝ} (hz : z ∈ Icc a b) : a + b - z ∈ Icc a b :=
  ⟨by linarith [hz.2], by linarith [hz.1]⟩

private lemma convexOn_Icc_le_max {f : ℝ → ℝ} {a b x : ℝ} (hf : ConvexOn ℝ (Icc a b) f)
    (hx : x ∈ Icc a b) : f x ≤ max (f a) (f b) := by
  have hab : a ≤ b := hx.1.trans hx.2
  rcases hab.eq_or_lt with rfl | hlt
  · have hxa : x = a := le_antisymm hx.2 hx.1
    rw [hxa]
    exact le_max_left _ _
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    have hu : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hpos.le
    have hv : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
    have huv : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
      field_simp [hpos.ne']
      ring
    have hx_eq : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
      simp only [smul_eq_mul]
      field_simp [hpos.ne']
      ring
    have hconv := hf.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hu hv huv
    rw [hx_eq, smul_eq_mul, smul_eq_mul] at hconv
    calc f x ≤ ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b := hconv
      _ ≤ ((b - x) / (b - a)) * max (f a) (f b) +
            ((x - a) / (b - a)) * max (f a) (f b) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (((b - x) / (b - a)) + ((x - a) / (b - a))) * max (f a) (f b) := by ring
      _ = max (f a) (f b) := by rw [huv, one_mul]

private lemma convexOn_Icc_two_mul_midpoint_le {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hx : x ∈ Icc a b) :
    2 * f ((a + b) / 2) ≤ f x + f (a + b - x) := by
  have hx' : a + b - x ∈ Icc a b := refl_mem_Icc hx
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (a + b - x) = (a + b) / 2 := by
    simp only [smul_eq_mul]
    ring
  have h := hf.2 hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by ring)
  rw [hmid, smul_eq_mul, smul_eq_mul] at h
  linarith

private lemma convexOn_Icc_add_refl_le {f : ℝ → ℝ} {a b x : ℝ} (hab : a < b)
    (hf : ConvexOn ℝ (Icc a b) f) (hx : x ∈ Icc a b) :
    f x + f (a + b - x) ≤ f a + f b := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hu : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hx.2) hpos.le
  have hv : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
  have huv : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp [hpos.ne']
    ring
  have hvu : (x - a) / (b - a) + (b - x) / (b - a) = 1 := by linarith
  have hx_eq : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
    simp only [smul_eq_mul]
    field_simp [hpos.ne']
    ring
  have hx'_eq : ((x - a) / (b - a)) • a + ((b - x) / (b - a)) • b = a + b - x := by
    simp only [smul_eq_mul]
    field_simp [hpos.ne']
    ring
  have h1 := hf.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hu hv huv
  have h2 := hf.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hv hu hvu
  rw [hx_eq, smul_eq_mul, smul_eq_mul] at h1
  rw [hx'_eq, smul_eq_mul, smul_eq_mul] at h2
  have hsum : ((b - x) / (b - a) + (x - a) / (b - a)) * f a +
      ((x - a) / (b - a) + (b - x) / (b - a)) * f b = f a + f b := by
    rw [huv, hvu, one_mul, one_mul]
  linarith

private lemma integrableOn_Icc_of_convexOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) : IntegrableOn f (Icc a b) volume := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (Icc a b)) := by
    have hcont : ContinuousOn f (Ioo a b) := by
      simpa only [interior_Icc] using hf.continuousOn_interior
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  let M : ℝ := max |max (f a) (f b)| |2 * f ((a + b) / 2) - max (f a) (f b)|
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M)).mono' hmeas ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_
  have hup : f x ≤ max (f a) (f b) := convexOn_Icc_le_max hf hx
  have hup' : f (a + b - x) ≤ max (f a) (f b) := convexOn_Icc_le_max hf (refl_mem_Icc hx)
  have hmid : 2 * f ((a + b) / 2) ≤ f x + f (a + b - x) :=
    convexOn_Icc_two_mul_midpoint_le hf hx
  have hlow : 2 * f ((a + b) / 2) - max (f a) (f b) ≤ f x := by linarith
  rw [Real.norm_eq_abs]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : -|2 * f ((a + b) / 2) - max (f a) (f b)| ≤
        2 * f ((a + b) / 2) - max (f a) (f b) := neg_abs_le _
    have h2 : |2 * f ((a + b) / 2) - max (f a) (f b)| ≤ M := le_max_right _ _
    linarith
  · have h1 : max (f a) (f b) ≤ |max (f a) (f b)| := le_abs_self _
    have h2 : |max (f a) (f b)| ≤ M := le_max_left _ _
    linarith

private lemma intervalIntegrable_refl {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun z ↦ f (a + b - z)) volume a b := by
  have h := (hf.comp_sub_left (a + b)).symm
  rwa [add_sub_cancel_left, add_sub_cancel_right] at h

private lemma integral_refl_eq {f : ℝ → ℝ} (a b : ℝ) :
    (∫ z in a..b, f (a + b - z)) = ∫ z in a..b, f z := by
  rw [intervalIntegral.integral_comp_sub_left f (a + b), add_sub_cancel_right, add_sub_cancel_left]

private lemma integral_affine_chord {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    (∫ z in a..b, (((z - a) / (b - a)) * f a + ((b - z) / (b - a)) * f b)) =
      (b - a) * ((f a + f b) / 2) := by
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hlin : (fun z : ℝ ↦ ((z - a) / (b - a)) * f a + ((b - z) / (b - a)) * f b) =
      fun z ↦ ((f a - f b) / (b - a)) * z + (b * f b - a * f a) / (b - a) := by
    ext z
    field_simp [hne]
    ring
  have hcx : IntervalIntegrable (fun z : ℝ ↦ ((f a - f b) / (b - a)) * z) volume a b :=
    (continuous_const.mul continuous_id').intervalIntegrable a b
  rw [hlin, intervalIntegral.integral_add hcx intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  field_simp [hne]
  ring

end PrivateHelpers

/-- Every real-valued function convex on a subset $J \subseteq \mathbb{R}$ is Lebesgue interval
integrable between any two points $a, b \in J$, without assuming continuity on the endpoints. -/
theorem convexOn_intervalIntegrable_of_mem {J : Set ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConvexOn ℝ J f) (ha : a ∈ J) (hb : b ∈ J) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  rcases le_total a b with hab | hba
  · have hsub : Icc a b ⊆ J := segment_eq_Icc hab ▸ hf.1.segment_subset ha hb
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (integrableOn_Icc_of_convexOn (hf.subset hsub (convex_Icc a b)))
  · have hsub : Icc b a ⊆ J := segment_eq_Icc hba ▸ hf.1.segment_subset hb ha
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).mpr
      (integrableOn_Icc_of_convexOn (hf.subset hsub (convex_Icc b a)))).symm

/-- For $a < b$, nonnegative endpoint values $f(a), f(b) \ge 0$, and $t > 0$, the $t$-power chord
interpolant $z \mapsto \bigl(\frac{z - a}{b - a} f(a)^t + \frac{b - z}{b - a} f(b)^t\bigr)^{1/t}$
is continuous on $[a, b]$ and hence interval integrable with respect to Lebesgue measure on
$a..b$. -/
theorem intervalIntegrable_rpow_chord (f : ℝ → ℝ) {a b t : ℝ}
    (hab : a < b) (hfa : 0 ≤ f a) (hfb : 0 ≤ f b) (ht : 0 < t) :
    IntervalIntegrable
      (fun z : ℝ ↦ (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t))
      volume a b := by
  set g : ℝ → ℝ := fun z ↦ ((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t
  have hg_cont : ContinuousOn g (Icc a b) := by fun_prop
  have hg_maps : MapsTo g (Icc a b) (Ici 0) := fun z hz ↦ by
    have hpos : 0 < b - a := sub_pos.mpr hab
    have h1 : 0 ≤ (z - a) / (b - a) := div_nonneg (sub_nonneg.mpr hz.1) hpos.le
    have h2 : 0 ≤ (b - z) / (b - a) := div_nonneg (sub_nonneg.mpr hz.2) hpos.le
    exact mem_Ici.mpr (add_nonneg (mul_nonneg h1 (Real.rpow_nonneg hfa t))
      (mul_nonneg h2 (Real.rpow_nonneg hfb t)))
  have hpow_cont : ContinuousOn (fun u : ℝ ↦ u ^ (1 / t)) (Ici 0) :=
    (Real.continuous_rpow_const (one_div_nonneg.mpr ht.le)).continuousOn
  exact (hpow_cont.comp hg_cont hg_maps).intervalIntegrable_of_Icc hab.le

/-- Classical Hermite–Hadamard double inequality: for a real-valued function $f$ convex on
$J \subseteq \mathbb{R}$ and points $a, b \in J$ with $a < b$, the integral mean of $f$ over
$[a, b]$ is bounded below by the midpoint value $f\bigl(\frac{a + b}{2}\bigr)$ and above by the
endpoint average $\frac{f(a) + f(b)}{2}$. -/
theorem hermite_hadamard_bounds {J : Set ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : ConvexOn ℝ J f) (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) :
    f ((a + b) / 2) ≤ (1 / (b - a)) * (∫ z in a..b, f z) ∧
      (1 / (b - a)) * (∫ z in a..b, f z) ≤ (f a + f b) / 2 := by
  have hsub : Icc a b ⊆ J := segment_eq_Icc hab.le ▸ hf.1.segment_subset ha hb
  have hf_Icc : ConvexOn ℝ (Icc a b) f := hf.subset hsub (convex_Icc a b)
  have hfi : IntervalIntegrable f volume a b := convexOn_intervalIntegrable_of_mem hf ha hb
  have hfi_refl : IntervalIntegrable (fun z ↦ f (a + b - z)) volume a b :=
    intervalIntegrable_refl hfi
  have hsum_int : IntervalIntegrable (fun z ↦ f z + f (a + b - z)) volume a b :=
    hfi.add hfi_refl
  have hsum_eq : (∫ z in a..b, (f z + f (a + b - z))) = 2 * ∫ z in a..b, f z := by
    rw [intervalIntegral.integral_add hfi hfi_refl, integral_refl_eq, two_mul]
  have hlow_int := intervalIntegral.integral_mono_on hab.le
    intervalIntegrable_const hsum_int fun z hz ↦ convexOn_Icc_two_mul_midpoint_le hf_Icc hz
  have hupp_int := intervalIntegral.integral_mono_on hab.le
    hsum_int intervalIntegrable_const fun z hz ↦ convexOn_Icc_add_refl_le hab hf_Icc hz
  rw [intervalIntegral.integral_const, smul_eq_mul, hsum_eq] at hlow_int hupp_int
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hinv_pos : 0 < 1 / (b - a) := one_div_pos.mpr hpos
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlow_int hinv_pos.le
    have hcancel : (1 / (b - a)) * ((b - a) * (2 * f ((a + b) / 2))) = 2 * f ((a + b) / 2) := by
      field_simp [hpos.ne']
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hupp_int hinv_pos.le
    have hcancel : (1 / (b - a)) * ((b - a) * (f a + f b)) = f a + f b := by
      field_simp [hpos.ne']
    linarith

private lemma convexOn_of_rpow_convexOn {J : Set ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hft : ConvexOn ℝ J (fun x ↦ f x ^ t)) (ht : t ∈ Ioo 0 1) (hf : ∀ x ∈ J, 0 ≤ f x) :
    ConvexOn ℝ J f :=
  ⟨hft.1, fun x hx y hy u v hu hv huv ↦ by
    have h := Real.apply_le_rpow_inv_chord ht hf hft hx hy hu hv huv
    simpa only [smul_eq_mul] using h.1.trans h.2⟩

private lemma hermite_hadamard_rpow_core {J : Set ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (hf_int : IntervalIntegrable f volume a b)
    (hf_pos : ∀ x ∈ J, 0 < f x) (hft : ConvexOn ℝ J (fun x ↦ f x ^ t))
    (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    f ((a + b) / 2) ≤ (1 / (b - a)) * (∫ z in a..b, f z) ∧
      (1 / (b - a)) * (∫ z in a..b, f z) ≤
        (1 / (b - a)) * (∫ z in a..b,
          (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t)) ∧
      (1 / (b - a)) * (∫ z in a..b,
          (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t)) ≤
        (f a + f b) / 2 := by
  have hf_conv : ConvexOn ℝ J f :=
    convexOn_of_rpow_convexOn hft ht fun x hx ↦ (hf_pos x hx).le
  have hhh := hermite_hadamard_bounds hf_conv ha hb hab
  have hchord_int : IntervalIntegrable
      (fun z : ℝ ↦ (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t))
      volume a b :=
    intervalIntegrable_rpow_chord f hab (hf_pos a ha).le (hf_pos b hb).le ht.1
  have hf_refl_int : IntervalIntegrable (fun z ↦ f (a + b - z)) volume a b :=
    intervalIntegrable_refl hf_int
  have haff_int : IntervalIntegrable
      (fun z : ℝ ↦ ((z - a) / (b - a)) * f a + ((b - z) / (b - a)) * f b) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hsub : Icc a b ⊆ J := segment_eq_Icc hab.le ▸ hft.1.segment_subset ha hb
  have hf_Icc : ∀ x ∈ Icc a b, 0 ≤ f x := fun x hx ↦ (hf_pos x (hsub hx)).le
  have hft_Icc : ConvexOn ℝ (Icc a b) (fun x ↦ f x ^ t) := hft.subset hsub (convex_Icc a b)
  have hpt : ∀ z ∈ Icc a b,
      f (a + b - z) ≤
        (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t) ∧
      (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t) ≤
        ((z - a) / (b - a)) * f a + ((b - z) / (b - a)) * f b := fun z hz ↦ by
    have h := Real.apply_le_rpow_inv_secant_Icc hab ht hf_Icc hft_Icc (refl_mem_Icc hz)
    rw [Real.secantSlope_mul_add_secantIntercept] at h
    have hb_sub : b - (a + b - z) = z - a := by ring
    have ha_sub : a + b - z - a = b - z := by ring
    rwa [hb_sub, ha_sub] at h
  have hmid_le : (∫ z in a..b, f z) ≤ ∫ z in a..b,
      (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t) := by
    rw [← integral_refl_eq a b]
    exact intervalIntegral.integral_mono_on hab.le hf_refl_int hchord_int fun z hz ↦ (hpt z hz).1
  have hright_le : (∫ z in a..b,
      (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t)) ≤
      (b - a) * ((f a + f b) / 2) := by
    rw [← integral_affine_chord hab]
    exact intervalIntegral.integral_mono_on hab.le hchord_int haff_int fun z hz ↦ (hpt z hz).2
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hinv_nonneg : 0 ≤ 1 / (b - a) := (one_div_pos.mpr hpos).le
  refine ⟨hhh.1, mul_le_mul_of_nonneg_left hmid_le hinv_nonneg, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hright_le hinv_nonneg
  have hcancel : (1 / (b - a)) * ((b - a) * ((f a + f b) / 2)) = (f a + f b) / 2 := by
    field_simp [hpos.ne']
  linarith

/-- Single-exponent power-chord refinement of the Hermite–Hadamard inequality: if $f > 0$ on
$J \subseteq \mathbb{R}$ and $x \mapsto f(x)^t$ is convex on $J$ for a given $t \in (0, 1)$, then
for any $a, b \in J$ with $a < b$, the normalized $t$-power chord integral interpolates between the
integral mean $\frac{1}{b - a} \int_a^b f(z)\,dz$ and the trapezoid bound $\frac{f(a) + f(b)}{2}$
without assuming continuity of $f$. -/
theorem hermite_hadamard_rpow_refinement_of_single {J : Set ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (hf_pos : ∀ x ∈ J, 0 < f x) (hft : ConvexOn ℝ J (fun x ↦ f x ^ t))
    (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    f ((a + b) / 2) ≤ (1 / (b - a)) * (∫ z in a..b, f z) ∧
      (1 / (b - a)) * (∫ z in a..b, f z) ≤
        (1 / (b - a)) * (∫ z in a..b,
          (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t)) ∧
      (1 / (b - a)) * (∫ z in a..b,
          (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t)) ≤
        (f a + f b) / 2 :=
  hermite_hadamard_rpow_core
    (convexOn_intervalIntegrable_of_mem
      (convexOn_of_rpow_convexOn hft ht fun x hx ↦ (hf_pos x hx).le) ha hb)
    hf_pos hft ha hb hab ht

/-- Power-chord refinement of the Hermite–Hadamard inequality for positive continuous functions
$f : J \to (0, \infty)$ on a convex set $J \subseteq \mathbb{R}$ whose powers $x \mapsto f(x)^s$
are convex on $J$ for all $s \in (0, 1)$: for any $a, b \in J$ with $a < b$ and $t \in (0, 1)$, the
normalized $t$-power chord integral lies between $\frac{1}{b - a} \int_a^b f(z)\,dz$ and
$\frac{f(a) + f(b)}{2}$. -/
theorem hermite_hadamard_rpow_refinement {J : Set ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (hJ : Convex ℝ J) (hf_cont : ContinuousOn f J) (hf_pos : ∀ x ∈ J, 0 < f x)
    (hft : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ConvexOn ℝ J (fun x ↦ f x ^ s))
    (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    f ((a + b) / 2) ≤ (1 / (b - a)) * (∫ z in a..b, f z) ∧
      (1 / (b - a)) * (∫ z in a..b, f z) ≤
        (1 / (b - a)) * (∫ z in a..b,
          (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t)) ∧
      (1 / (b - a)) * (∫ z in a..b,
          (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t)) ≤
        (f a + f b) / 2 := by
  have hsub : Icc a b ⊆ J := segment_eq_Icc hab.le ▸ hJ.segment_subset ha hb
  exact hermite_hadamard_rpow_core ((hf_cont.mono hsub).intervalIntegrable_of_Icc hab.le)
    hf_pos (hft t ht) ha hb hab ht

/-- Counterexample showing that omitting the normalization factor $\frac{1}{b - a}$ in front of the
$t$-power chord integral invalidates the upper trapezoid inequality even on smooth strictly
positive data satisfying all hypotheses ($J = [0, 3]$, $f = \exp$, $a = 0$, $b = 3$, $t = 1/2$). -/
theorem not_hermite_hadamard_rpow_unnormalized :
    Convex ℝ (Set.Icc (0 : ℝ) 3) ∧
      ContinuousOn Real.exp (Set.Icc (0 : ℝ) 3) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 3, 0 < Real.exp x) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, ConvexOn ℝ (Set.Icc (0 : ℝ) 3) (fun x ↦ Real.exp x ^ s)) ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) 3 ∧
      (3 : ℝ) ∈ Set.Icc (0 : ℝ) 3 ∧
      (0 : ℝ) < 3 ∧
      (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ¬ ((∫ z in (0 : ℝ)..3,
          (((z - 0) / (3 - 0)) * Real.exp 0 ^ (1 / 2 : ℝ) +
            ((3 - z) / (3 - 0)) * Real.exp 3 ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ))) ≤
        (Real.exp 0 + Real.exp 3) / 2) := by
  have hJ : Convex ℝ (Icc (0 : ℝ) 3) := convex_Icc 0 3
  have hf_cont : ContinuousOn Real.exp (Icc (0 : ℝ) 3) := Real.continuous_exp.continuousOn
  have hf_pos : ∀ x ∈ Icc (0 : ℝ) 3, 0 < Real.exp x := fun x _ ↦ Real.exp_pos x
  have hft : ∀ s ∈ Ioo (0 : ℝ) 1, ConvexOn ℝ (Icc (0 : ℝ) 3) (fun x ↦ Real.exp x ^ s) := by
    intro s _
    have heq : (fun x : ℝ ↦ Real.exp x ^ s) = fun x ↦ Real.exp (s * x) := by
      ext x
      rw [mul_comm, Real.exp_mul]
    rw [heq]
    exact (convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ s)).subset
      (subset_univ _) hJ
  have ha : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨le_rfl, by norm_num⟩
  have hb : (3 : ℝ) ∈ Icc (0 : ℝ) 3 := ⟨by norm_num, le_rfl⟩
  have hab : (0 : ℝ) < 3 := by norm_num
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hJ, hf_cont, hf_pos, hft, ha, hb, hab, ht, ?_⟩
  have href := (hermite_hadamard_rpow_refinement hJ hf_cont hf_pos hft ha hb hab ht).2.1
  rw [integral_exp, Real.exp_zero] at href
  have hexp3 : 4 < Real.exp 3 := by
    have h := Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)
    linarith
  intro hle
  rw [Real.exp_zero] at hle
  linarith

/-- Pointwise Mercer-type power-chord refinement on $[a, b]$: if $f > 0$ on $J \subseteq \mathbb{R}$
and $x \mapsto f(x)^t$ is convex on $J$ for $t \in (0, 1)$, then for any $a, b \in J$ with $a < b$
and $z \in [a, b]$, the reflected value $f(a + b - z)$ is bounded above by the sum of the two
symmetric $t$-power chords minus $f(z)$, which in turn is bounded above by $f(a) + f(b) - f(z)$. -/
theorem mercer_rpow_refinement {J : Set ℝ} {f : ℝ → ℝ} {a b z t : ℝ}
    (hf_pos : ∀ x ∈ J, 0 < f x) (hft : ConvexOn ℝ J (fun x ↦ f x ^ t))
    (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) (hz : z ∈ Set.Icc a b) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    f (a + b - z) ≤
        (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t) +
          (((b - z) / (b - a)) * f a ^ t + ((z - a) / (b - a)) * f b ^ t) ^ (1 / t) - f z ∧
      (((z - a) / (b - a)) * f a ^ t + ((b - z) / (b - a)) * f b ^ t) ^ (1 / t) +
          (((b - z) / (b - a)) * f a ^ t + ((z - a) / (b - a)) * f b ^ t) ^ (1 / t) - f z ≤
        f a + f b - f z := by
  have hsub : Icc a b ⊆ J := segment_eq_Icc hab.le ▸ hft.1.segment_subset ha hb
  have hf_Icc : ∀ x ∈ Icc a b, 0 ≤ f x := fun x hx ↦ (hf_pos x (hsub hx)).le
  have hft_Icc : ConvexOn ℝ (Icc a b) (fun x ↦ f x ^ t) := hft.subset hsub (convex_Icc a b)
  have h1 := Real.apply_le_rpow_inv_secant_Icc hab ht hf_Icc hft_Icc hz
  have h2 := Real.apply_le_rpow_inv_secant_Icc hab ht hf_Icc hft_Icc (refl_mem_Icc hz)
  rw [Real.secantSlope_mul_add_secantIntercept] at h1 h2
  have hb_sub : b - (a + b - z) = z - a := by ring
  have ha_sub : a + b - z - a = b - z := by ring
  rw [hb_sub, ha_sub] at h2
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hsum : (((z - a) / (b - a)) * f a + ((b - z) / (b - a)) * f b) +
      (((b - z) / (b - a)) * f a + ((z - a) / (b - a)) * f b) = f a + f b := by
    field_simp [hpos.ne']
    ring
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2, hsum]⟩

end Papers.arxiv_2104_02350
