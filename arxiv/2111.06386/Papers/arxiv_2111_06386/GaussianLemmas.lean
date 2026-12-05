module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Graves, Allison Beemer, Jorg Kliewer,
   Oliver Kosut, Paul L. Yu, "Keyless Authentication for AWGN Channels", arXiv:2111.06386,
   https://arxiv.org/abs/2111.06386, DOI: https://doi.org/10.1109/tit.2022.3205886. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2111_06386.Defs

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.Probability.Concentration.MatrixBernstein.HoeffdingComparison
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Gaussian Tail, Posterior, Shift, Grid Approximation, and Sampling Lemmas

Formalizes the analytical concentration, Gaussian conditioning, shift-monotonicity, net-covering,
and without-replacement Hoeffding lemmas used in the proofs of Code Modifications 1 and 2 in
Graves, Beemer, Kliewer, Kosut, and Yu, *"Keyless Authentication for AWGN Channels"*,
`arXiv:2111.06386`.

## Main declarations

- `Papers.arxiv_2111_06386.stdNormalCDF_neg_le`: Gaussian tail bound
  $\Phi(-x) \le \sqrt{2/\pi}\, e^{-x^2/2}$ for $x \ge 0$.
- `Papers.arxiv_2111_06386.chiSq_upper_tail`, `Papers.arxiv_2111_06386.chiSq_lower_tail_le`,
  `Papers.arxiv_2111_06386.chiSq_lower_tail`: chi-squared two-regime concentration bounds
  (Lemma `lem:hoeffck`).
- `Papers.arxiv_2111_06386.gaussian_posterior_integral`,
  `Papers.arxiv_2111_06386.heteroGaussian_posterior_integral`,
  `Papers.arxiv_2111_06386.gaussian_posterior_prob_le_sup`: 1D and `n`-dimensional Gaussian
  posterior conditioning identities and supremum probability bound (Calculation `calc:gauss`).
- `Papers.arxiv_2111_06386.gaussian_shifted_ball_le`: centering maximizes Gaussian ball mass
  (Lemma `lem:replace25`).
- `Papers.arxiv_2111_06386.heteroGaussian_lower_tail`: heterogeneous Gaussian quadratic-form
  lower tail bound (Lemma `lem:iwish`).
- `Papers.arxiv_2111_06386.gaussian_grid_approx`: finite grid approximation for shifted
  heterogeneous Gaussian events via Pinsker's inequality (Lemma `lem:onade`).
- `Papers.arxiv_2111_06386.hoeffding_without_replacement`,
  `Papers.arxiv_2111_06386.hoeffding_without_replacement_bounded`: binary-KL and quadratic
  Hoeffding bounds for uniform subsets without replacement (Lemma `lem:hoeffwo` and Corollary
  `cor:dcutting`).

## Source correspondence

In `main.tex`:
- Section `app:1stcode` (lines 1697–1880):
  - `lem:hoeffck`: `chiSq_upper_tail`, `chiSq_lower_tail_le`, `chiSq_lower_tail`.
  - `calc:gauss`: `gaussian_posterior_integral`, `heteroGaussian_posterior_integral`,
    `gaussian_posterior_prob_le_sup`.
  - `lem:replace25`: `gaussian_shifted_ball_le`.
  - `lem:iwish`: `heteroGaussian_lower_tail`.
- Section `app:2ndcode` (lines 2136–2221):
  - `lem:onade`: `gaussian_grid_approx`.
  - `lem:hoeffwo`: `hoeffding_without_replacement`.
  - `cor:dcutting`: `hoeffding_without_replacement_bounded`.

## Formalization Notes

- Lemma `lem:iwish` (`main.tex`, line 1840) reverses the count
  inequality direction; `heteroGaussian_lower_tail` assumes `|{i | τ i < β}| ≤ γ n`.
- Lemma `lem:onade` (`main.tex`, line 2139) omits `1 ≤ (b - a) * c`,
  without which the net has size `0`; `gaussian_grid_approx` includes `hbc : 1 ≤ (b - a) * c`.
See `Papers/arxiv_2111_06386/README.md`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal Real Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2111_06386

/-! ### 1. Standard normal lower tail bound -/

/-- Upper bound $\Phi(-x) \le \sqrt{2/\pi}\, e^{-x^2/2}$ on the standard normal left tail for
`x ≥ 0`. -/
theorem stdNormalCDF_neg_le {x : ℝ} (hx : 0 ≤ x) :
    stdNormalCDF (-x) ≤ Real.sqrt (2 / Real.pi) * Real.exp (-x ^ 2 / 2) := by
  rw [stdNormalCDF_def, ← ProbabilityTheory.gaussianQ_eq_cdf_neg]
  have hQ := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hx
  have hconst : (1 / 2 : ℝ) ≤ Real.sqrt (2 / Real.pi) := Real.le_sqrt_of_sq_le
    ((le_div_iff₀ Real.pi_pos).mpr (by have := Real.pi_lt_four; nlinarith))
  exact hQ.trans (mul_le_mul_of_nonneg_right hconst (Real.exp_nonneg _))

/-! ### 2. Chi-squared tail bounds (`lem:hoeffck`) -/
private lemma iidGaussian_eq_pi_one (n : ℕ) :
    iidGaussian n 1 = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
  rw [iidGaussian_def, Real.toNNReal_one]
private lemma heteroGaussian_eq_map_sqrt {n : ℕ} {ρ : Fin n → ℝ} (hρ : ∀ i, 0 ≤ ρ i) :
    heteroGaussian ρ = (iidGaussian n 1).map (fun y i ↦ Real.sqrt (ρ i) * y i) := by
  have h1 (i : Fin n) :
      gaussianReal 0 (ρ i).toNNReal = (gaussianReal 0 1).map (Real.sqrt (ρ i) * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1
    exact NNReal.coe_injective
      (by simp only [Real.coe_toNNReal _ (hρ i), NNReal.coe_mk]; exact (Real.sq_sqrt (hρ i)).symm)
  have hsf (i : Fin n) : SigmaFinite ((gaussianReal (0 : ℝ) 1).map (Real.sqrt (ρ i) * ·)) := by
    rw [← h1 i]; infer_instance
  rw [heteroGaussian_def, iidGaussian_eq_pi_one]; simp_rw [h1]
  exact (Measure.pi_map_pi fun _ ↦ (measurable_const_mul _).aemeasurable).symm
private lemma iidGaussian_eq_map_sqrt (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    iidGaussian n ρ = (iidGaussian n 1).map (fun y i ↦ Real.sqrt ρ * y i) := by
  rw [← heteroGaussian_const]; exact heteroGaussian_eq_map_sqrt fun _ ↦ hρ.le

private lemma log_one_add_le_sub_sq_div_four {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Real.log (1 + c) ≤ c - c ^ 2 / 4 := by
  let f : ℝ → ℝ := fun u ↦ u - u ^ 2 / 4 - Real.log (1 + u)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (continuous_id.sub (continuous_pow 2 |>.div_const 4)).continuousOn.sub
      (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        fun u hu ↦ ne_of_gt (by have := (Set.mem_Icc.mp hu).1; linarith))
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hf_cont
      (f' := fun u ↦ 1 - u / 2 - (1 + u)⁻¹) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu; have hu0 : 0 < u := (Set.mem_Ioo.mp hu).1
      have h1 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 4) (1 - u / 2) u := by
        convert (hasDerivAt_id' u).sub ((hasDerivAt_pow 2 u).div_const 4) using 1; ring
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 * (1 + u)⁻¹) u := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log (by linarith)).comp u ((hasDerivAt_id' u).const_add 1)
      convert (h1.sub h2).hasDerivWithinAt using 1; ring
    · rw [interior_Icc] at hu; rcases Set.mem_Ioo.mp hu with ⟨hu0, hu1'⟩
      have hu1 : 0 < 1 + u := by linarith
      have hnum : 0 ≤ u * (1 - u) := mul_nonneg hu0.le (sub_nonneg.mpr hu1'.le)
      rw [show 1 - u / 2 - (1 + u)⁻¹ = u * (1 - u) / (2 * (1 + u)) by field_simp [hu1.ne']; ring]
      positivity
  have h0c := hmono ⟨le_rfl, zero_le_one⟩ ⟨hc0, hc1⟩ hc0
  simp only [f, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, Real.log_one] at h0c; linarith

private lemma log_one_add_le_three_fourth_mul {c : ℝ} (hc1 : 1 ≤ c) :
    Real.log (1 + c) ≤ 3 * c / 4 := by
  let f : ℝ → ℝ := fun u ↦ 3 * u / 4 - Real.log (1 + u)
  have hf_cont : ContinuousOn f (Set.Ici 1) :=
    ((continuous_const.mul continuous_id).div_const 4).continuousOn.sub
      (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        fun u hu ↦ ne_of_gt (by have h1u : 1 ≤ u := Set.mem_Ici.mp hu; linarith))
  have hmono : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) hf_cont
      (f' := fun u ↦ 3 / 4 - (1 + u)⁻¹) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Ici] at hu; have h1u : 1 < u := Set.mem_Ioi.mp hu
      have h1 : HasDerivAt (fun x : ℝ ↦ 3 * x / 4) (3 / 4) u := by
        convert ((hasDerivAt_id' u).const_mul 3).div_const 4 using 1; ring
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 * (1 + u)⁻¹) u := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log (by linarith)).comp u ((hasDerivAt_id' u).const_add 1)
      convert (h1.sub h2).hasDerivWithinAt using 1; ring
    · rw [interior_Ici] at hu; have h1u : 1 < u := Set.mem_Ioi.mp hu
      have hinv : (1 + u)⁻¹ ≤ 1 / 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
      linarith
  have h1c := hmono (Set.mem_Ici.mpr le_rfl) hc1 hc1
  have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
  simp only [f, mul_one, show (1 : ℝ) + 1 = 2 by norm_num] at h1c; linarith

private lemma log_one_sub_le_neg_sub_sq_div_four {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Real.log (1 - c) ≤ -c - c ^ 2 / 4 := by
  let f : ℝ → ℝ := fun u ↦ -u - u ^ 2 / 4 - Real.log (1 - u)
  have hf_cont : ContinuousOn f (Set.Icc 0 c) :=
    (continuous_id.neg.sub (continuous_pow 2 |>.div_const 4)).continuousOn.sub
      (Real.continuousOn_log.comp (continuous_const.sub continuous_id).continuousOn
        fun u hu ↦ ne_of_gt (by have := (Set.mem_Icc.mp hu).2; linarith))
  have hmono : MonotoneOn f (Set.Icc 0 c) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 c) hf_cont
      (f' := fun u ↦ -1 - u / 2 - (-1) * (1 - u)⁻¹) (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu; have huc : u < c := (Set.mem_Ioo.mp hu).2
      have h1 : HasDerivAt (fun x : ℝ ↦ -x - x ^ 2 / 4) (-1 - u / 2) u := by
        convert (hasDerivAt_id' u).neg.sub ((hasDerivAt_pow 2 u).div_const 4) using 1; ring
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) * (1 - u)⁻¹) u := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log (by linarith)).comp u ((hasDerivAt_id' u).const_sub 1)
      exact (h1.sub h2).hasDerivWithinAt
    · rw [interior_Icc] at hu; rcases Set.mem_Ioo.mp hu with ⟨hu0, huc⟩
      have hu1 : 0 < 1 - u := by linarith
      have hnum : 0 ≤ u * (1 + u) := mul_nonneg hu0.le (by linarith)
      rw [show -1 - u / 2 - (-1) * (1 - u)⁻¹ = u * (1 + u) / (2 * (1 - u)) by
        field_simp [hu1.ne']; ring]; positivity
  have h0c := hmono ⟨le_rfl, hc0⟩ ⟨hc0, le_rfl⟩ hc0
  simp only [f, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero, Real.log_one] at h0c; linarith

/-- Upper tail bound for a sum of `n` i.i.d. centered Gaussian squares of variance `ρ > 0`
(Lemma `lem:hoeffck`, upper branch). -/
theorem chiSq_upper_tail (n : ℕ) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c) :
    (iidGaussian n ρ).real {x | (n : ℝ) * (1 + c) * ρ < ∑ i, (x i) ^ 2} ≤
      Real.exp (-(1 / 8 : ℝ) * (if c ≤ 1 then c ^ 2 * (n : ℝ) else c * (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [add_zero, mul_one, zero_le_one, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, mul_zero, Real.exp_zero]; exact measureReal_le_one
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [iidGaussian_eq_map_sqrt n hρ,
    map_measureReal_apply (by fun_prop) (measurableSet_lt measurable_const (by fun_prop))]
  refine (measureReal_mono (s₂ := {y : Fin n → ℝ | (n : ℝ) * (1 + c) * ρ ≤ ∑ i, ρ * y i ^ 2})
      fun y hy ↦ ?_).trans ?_
  · simp only [mem_preimage, mem_ofPred_eq, mul_pow, Real.sq_sqrt hρ.le] at hy ⊢; exact hy.le
  let t : ℝ := c / (2 * (1 + c) * ρ)
  have ht_pos : 0 < t := by positivity
  have h1c_pos : 0 < 1 + c := by linarith
  have h2t : ∀ _ : Fin n, 2 * t * ρ < 1 := fun _ ↦ by
    have : 2 * t * ρ = c / (1 + c) := by dsimp [t]; field_simp [hρ.ne', h1c_pos.ne']
    rw [this, div_lt_one h1c_pos]; linarith
  have hint : Integrable (fun y ↦ Real.exp (t * ∑ i, ρ * y i ^ 2)) (iidGaussian n 1) := by
    rw [iidGaussian_eq_pi_one]
    exact (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
      (fun _ : Fin n ↦ ρ) t).mpr h2t
  refine (measure_ge_le_exp_mul_mgf ((n : ℝ) * (1 + c) * ρ) ht_pos.le hint).trans ?_
  rw [iidGaussian_eq_pi_one, TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal h2t]
  have hfactor : 1 - 2 * t * ρ = (1 + c)⁻¹ := by
    dsimp [t]; field_simp [hρ.ne', h1c_pos.ne']; ring
  simp_rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrpow : (((1 + c)⁻¹) ^ (-1 / 2 : ℝ)) ^ n = Real.exp ((n : ℝ) / 2 * Real.log (1 + c)) := by
    rw [Real.inv_rpow h1c_pos.le, ← Real.rpow_neg h1c_pos.le, neg_div, neg_neg,
      ← Real.rpow_natCast, ← Real.rpow_mul h1c_pos.le, Real.rpow_def_of_pos h1c_pos]; congr 1; ring
  rw [hrpow, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have ht_mul : -t * ((n : ℝ) * (1 + c) * ρ) = -((n : ℝ) * c / 2) := by
    dsimp [t]; field_simp [hρ.ne', h1c_pos.ne']
  rw [ht_mul]; split_ifs with hc1
  · have hlog := log_one_add_le_sub_sq_div_four hc_pos.le hc1; nlinarith
  · push Not at hc1; have hlog := log_one_add_le_three_fourth_mul hc1.le; nlinarith

/-- Non-strict lower tail bound for a sum of `n` i.i.d. centered Gaussian squares of variance
`ρ > 0`. -/
theorem chiSq_lower_tail_le (n : ℕ) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c) :
    (iidGaussian n ρ).real {x | ∑ i, (x i) ^ 2 ≤ (n : ℝ) * (1 - c) * ρ} ≤
      Real.exp (-(1 / 8 : ℝ) * (if c ≤ 1 then c ^ 2 * (n : ℝ) else c * (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp only [sub_zero, mul_one, zero_le_one, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul, mul_zero, Real.exp_zero]; exact measureReal_le_one
  by_cases hc1 : 1 ≤ c
  · have hnonpos : (n : ℝ) * (1 - c) * ρ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith)) hρ.le
    obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hsub : {x : Fin n → ℝ | ∑ i, (x i) ^ 2 ≤ (n : ℝ) * (1 - c) * ρ} ⊆ {x | x i₀ = 0} := by
      intro x hx
      have hsq_le : (x i₀) ^ 2 ≤ 0 := (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j))
        (Finset.mem_univ i₀)).trans (hx.trans hnonpos)
      exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    have hns : NullSingletonClass (gaussianReal 0 ρ.toNNReal) :=
      nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hρ).ne'
    have hnull : (iidGaussian n ρ).real {x | ∑ i, (x i) ^ 2 ≤ (n : ℝ) * (1 - c) * ρ} = 0 :=
      le_antisymm ((measureReal_mono hsub).trans_eq
        (by rw [iidGaussian_def, measureReal_def, Measure.pi_hyperplane]; simp)) measureReal_nonneg
    rw [hnull]; exact Real.exp_nonneg _
  push Not at hc1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  rw [iidGaussian_eq_map_sqrt n hρ,
    map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  have hpre : ((fun (y : Fin n → ℝ) i ↦ Real.sqrt ρ * y i) ⁻¹'
      {x | ∑ i, (x i) ^ 2 ≤ (n : ℝ) * (1 - c) * ρ}) =
      {y : Fin n → ℝ | ∑ i, ρ * (y i) ^ 2 ≤ (n : ℝ) * (1 - c) * ρ} := by
    ext y; simp only [mem_preimage, mem_ofPred_eq, mul_pow, Real.sq_sqrt hρ.le]
  rw [hpre]
  let t : ℝ := -c / (2 * (1 - c) * ρ)
  have ht_neg : t < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) (by positivity)
  have h2t : ∀ _ : Fin n, 2 * t * ρ < 1 := fun _ ↦ by
    have : 2 * t * ρ = -c / (1 - c) := by dsimp [t]; field_simp [hρ.ne', h1c_pos.ne']
    rw [this]; linarith [div_neg_of_neg_of_pos (neg_lt_zero.mpr hc_pos) h1c_pos]
  have hint : Integrable (fun y ↦ Real.exp (t * ∑ i, ρ * y i ^ 2)) (iidGaussian n 1) := by
    rw [iidGaussian_eq_pi_one]
    exact (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff
      (fun _ : Fin n ↦ ρ) t).mpr h2t
  refine (measure_le_le_exp_mul_mgf ((n : ℝ) * (1 - c) * ρ) ht_neg.le hint).trans ?_
  rw [iidGaussian_eq_pi_one, TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal h2t]
  have hfactor : 1 - 2 * t * ρ = (1 - c)⁻¹ := by
    dsimp [t]; field_simp [hρ.ne', h1c_pos.ne']; ring
  simp_rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ite_eq_left hc1.le]
  have hrpow : (((1 - c)⁻¹) ^ (-1 / 2 : ℝ)) ^ n = Real.exp ((n : ℝ) / 2 * Real.log (1 - c)) := by
    rw [Real.inv_rpow h1c_pos.le, ← Real.rpow_neg h1c_pos.le, neg_div, neg_neg,
      ← Real.rpow_natCast, ← Real.rpow_mul h1c_pos.le, Real.rpow_def_of_pos h1c_pos]; congr 1; ring
  rw [hrpow, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have ht_mul : -t * ((n : ℝ) * (1 - c) * ρ) = (n : ℝ) * c / 2 := by
    dsimp [t]; field_simp [hρ.ne', h1c_pos.ne']
  rw [ht_mul]; have hlog := log_one_sub_le_neg_sub_sq_div_four hc_pos.le hc1; nlinarith

/-- Strict lower tail bound for a sum of `n` i.i.d. centered Gaussian squares of variance `ρ > 0`
(Lemma `lem:hoeffck`, lower branch). -/
theorem chiSq_lower_tail (n : ℕ) {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 ≤ c) :
    (iidGaussian n ρ).real {x | ∑ i, (x i) ^ 2 < (n : ℝ) * (1 - c) * ρ} ≤
      Real.exp (-(1 / 8 : ℝ) * (if c ≤ 1 then c ^ 2 * (n : ℝ) else c * (n : ℝ))) :=
  (measureReal_mono (by intro x hx; exact le_of_lt (Set.mem_ofPred_eq.mp hx))
    (measure_ne_top (iidGaussian n ρ) _)).trans (chiSq_lower_tail_le n hρ hc)

/-! ### 3. Gaussian posterior conditioning (`calc:gauss`) -/

private lemma gaussianPDFReal_joint_eq_posterior {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (x z : ℝ) :
    gaussianPDFReal 0 ρ.toNNReal x * gaussianPDFReal 0 a.toNNReal (z - x) =
      gaussianPDFReal 0 (ρ + a).toNNReal z *
        gaussianPDFReal (ρ / (ρ + a) * z) (ρ * a / (ρ + a)).toNNReal x := by
  have hρa : 0 < ρ + a := by linarith
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hρ.le, Real.coe_toNNReal _ ha.le,
    Real.coe_toNNReal _ hρa.le, Real.coe_toNNReal _ (by positivity : 0 ≤ ρ * a / (ρ + a)),
    sub_zero]
  have hpre : (Real.sqrt (2 * Real.pi * ρ))⁻¹ * (Real.sqrt (2 * Real.pi * a))⁻¹ =
      (Real.sqrt (2 * Real.pi * (ρ + a)))⁻¹ *
        (Real.sqrt (2 * Real.pi * (ρ * a / (ρ + a))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp [hρa.ne']
  have hexp : -x ^ 2 / (2 * ρ) + -(z - x) ^ 2 / (2 * a) =
      -z ^ 2 / (2 * (ρ + a)) + -(x - ρ / (ρ + a) * z) ^ 2 / (2 * (ρ * a / (ρ + a))) := by
    have h1 : -x ^ 2 / (2 * ρ) + -(z - x) ^ 2 / (2 * a) =
        (-a * x ^ 2 - ρ * (z - x) ^ 2) / (2 * ρ * a) := by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]; ring
    have hsub : x - ρ / (ρ + a) * z = ((ρ + a) * x - ρ * z) / (ρ + a) := by
      rw [sub_div, mul_div_cancel_left₀ _ hρa.ne', div_mul_eq_mul_div]
    have h2 : -(x - ρ / (ρ + a) * z) ^ 2 / (2 * (ρ * a / (ρ + a))) =
        -((ρ + a) * x - ρ * z) ^ 2 / (2 * ρ * a * (ρ + a)) := by
      rw [hsub, div_pow, neg_div, div_div]; field_simp [hρa.ne']
    have h3 : -z ^ 2 / (2 * (ρ + a)) = -(ρ * a * z ^ 2) / (2 * ρ * a * (ρ + a)) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [h1, h2, h3, ← add_div, div_eq_div_iff (by positivity) (by positivity)]; ring
  have hexp_eq : Real.exp (-x ^ 2 / (2 * ρ)) * Real.exp (-(z - x) ^ 2 / (2 * a)) =
      Real.exp (-z ^ 2 / (2 * (ρ + a))) *
        Real.exp (-(x - ρ / (ρ + a) * z) ^ 2 / (2 * (ρ * a / (ρ + a)))) := by
    rw [← Real.exp_add, ← Real.exp_add, hexp]
  rw [mul_mul_mul_comm, hpre, hexp_eq, ← mul_mul_mul_comm]

private lemma integrable_of_bounded_meas {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_meas : Measurable f) {C : ℝ}
    (hf_bound : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf_meas.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hf_bound ω)

private lemma abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (f : α → ℝ) {C : ℝ} (hf : ∀ z, |f z| ≤ C) :
    |∫ z, f z ∂ν| ≤ C :=
  abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      (integrable_const C) (ae_of_all _ hf)).trans_eq (by simp))

/-- 1D Gaussian posterior conditioning identity (Calculation `calc:gauss`): for `X ~ N(0, ρ)` and
`Y ~ N(0, a)` independent with `ρ > 0`, `a > 0`, conditioning `X` on `X + Y = z` yields
`N(ρ / (ρ + a) * z, ρ * a / (ρ + a))` while `X + Y ~ N(0, ρ + a)`. -/
theorem gaussian_posterior_integral {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    {φ : ℝ → ℝ → ℝ} (hφ_meas : Measurable (Function.uncurry φ))
    {C : ℝ} (hφ_bound : ∀ x z, |φ x z| ≤ C) :
    ∫ p : ℝ × ℝ, φ p.1 (p.1 + p.2)
        ∂((gaussianReal 0 ρ.toNNReal).prod (gaussianReal 0 a.toNNReal)) =
      ∫ z : ℝ,
        (∫ x : ℝ, φ x z ∂gaussianReal (ρ / (ρ + a) * z) (ρ * a / (ρ + a)).toNNReal)
        ∂gaussianReal 0 (ρ + a).toNNReal := by
  have hρ_ne : ρ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hρ).ne'
  have ha_ne : a.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ha).ne'
  have hρa_pos : 0 < ρ + a := by linarith
  have hρa_ne : (ρ + a).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hρa_pos).ne'
  have hpost_ne : (ρ * a / (ρ + a)).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hC_nn : 0 ≤ C := (abs_nonneg (φ 0 0)).trans (hφ_bound 0 0)
  have hint_lhs : Integrable (fun p : ℝ × ℝ ↦ φ p.1 (p.1 + p.2))
      ((gaussianReal 0 ρ.toNNReal).prod (gaussianReal 0 a.toNNReal)) :=
    integrable_of_bounded_meas _
      (hφ_meas.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd)))
      fun p ↦ hφ_bound p.1 (p.1 + p.2)
  let g : ℝ → ℝ → ℝ := fun x z ↦
    gaussianPDFReal 0 ρ.toNNReal x * gaussianPDFReal 0 a.toNNReal (z - x) * φ x z
  have hg_eq : ∀ x z, g x z = gaussianPDFReal 0 (ρ + a).toNNReal z *
      (gaussianPDFReal (ρ / (ρ + a) * z) (ρ * a / (ρ + a)).toNNReal x * φ x z) := fun x z ↦ by
    dsimp [g]; rw [gaussianPDFReal_joint_eq_posterior hρ ha]; ring
  have hg_int : Integrable (Function.uncurry g) (volume.prod volume) := by
    let h : ℝ × ℝ → ℝ := fun p ↦ gaussianPDFReal 0 (ρ + a).toNNReal p.2 *
      gaussianPDFReal (ρ / (ρ + a) * p.2) (ρ * a / (ρ + a)).toNNReal p.1 * C
    have hh_meas : Measurable h := by dsimp [h, gaussianPDFReal]; fun_prop
    have hh_lt_top : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (h p) ∂(volume.prod volume) < ∞ := by
      rw [lintegral_prod _ hh_meas.ennreal_ofReal.aemeasurable,
        lintegral_lintegral_swap hh_meas.ennreal_ofReal.aemeasurable]
      have hinner : ∀ z : ℝ, (∫⁻ x : ℝ, ENNReal.ofReal (h (x, z))) =
          ENNReal.ofReal (gaussianPDFReal 0 (ρ + a).toNNReal z * C) := fun z ↦ by
        have hrew : ∀ x : ℝ, ENNReal.ofReal (h (x, z)) =
            ENNReal.ofReal (gaussianPDFReal 0 (ρ + a).toNNReal z * C) * ENNReal.ofReal
              (gaussianPDFReal (ρ / (ρ + a) * z) (ρ * a / (ρ + a)).toNNReal x) := fun x ↦ by
          dsimp [h]
          rw [← ENNReal.ofReal_mul (mul_nonneg (gaussianPDFReal_nonneg _ _ _) hC_nn)]; congr 1; ring
        simp_rw [hrew]
        rw [lintegral_const_mul _ (by fun_prop),
          lintegral_gaussianPDFReal_eq_one _ hpost_ne, mul_one]
      simp_rw [hinner]
      exact ((integrable_gaussianPDFReal 0 (ρ + a).toNNReal).mul_const C).lintegral_lt_top
    have hh_nn : ∀ p : ℝ × ℝ, 0 ≤ h p := fun p ↦
      mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)) hC_nn
    have hh_int : Integrable h (volume.prod volume) := ⟨hh_meas.aestronglyMeasurable, by
      simpa [hasFiniteIntegral_def, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hh_nn _)]
        using hh_lt_top⟩
    refine hh_int.mono' (by dsimp [Function.uncurry, g, gaussianPDFReal]; fun_prop :
      Measurable (Function.uncurry g)).aestronglyMeasurable (ae_of_all _ fun ⟨x, z⟩ ↦ ?_)
    · rw [Function.uncurry_apply_pair, hg_eq, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      dsimp [h]; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hφ_bound x z)
        (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
  have hlhs :
      ∫ p : ℝ × ℝ, φ p.1 (p.1 + p.2)
          ∂((gaussianReal 0 ρ.toNNReal).prod (gaussianReal 0 a.toNNReal)) =
        ∫ z : ℝ, ∫ x : ℝ, g x z := by
    rw [integral_prod _ hint_lhs]
    simp_rw [integral_gaussianReal_eq_integral_smul ha_ne, smul_eq_mul]
    rw [integral_gaussianReal_eq_integral_smul hρ_ne]; simp_rw [smul_eq_mul]
    have hshift : ∀ x : ℝ,
        gaussianPDFReal 0 ρ.toNNReal x *
            (∫ y : ℝ, gaussianPDFReal 0 a.toNNReal y * φ x (x + y)) =
          ∫ z : ℝ, g x z := fun x ↦ by
      have hsub := integral_sub_right_eq_self (μ := volume)
        (fun y : ℝ ↦ gaussianPDFReal 0 a.toNNReal y * φ x (x + y)) x
      simp only [add_sub_cancel] at hsub
      rw [← hsub, ← integral_const_mul]; congr 1 with z; dsimp [g]; ring
    simp_rw [hshift]; exact integral_integral_swap hg_int
  refine hlhs.trans (Eq.symm ?_)
  simp_rw [integral_gaussianReal_eq_integral_smul hpost_ne, smul_eq_mul]
  rw [integral_gaussianReal_eq_integral_smul hρa_ne]; simp_rw [smul_eq_mul]
  congr 1 with z; rw [← integral_const_mul]; congr 1 with x; exact (hg_eq x z).symm

private lemma pi_gaussianReal_shift {m : ℕ} (means : Fin m → ℝ) (vars : Fin m → ℝ≥0) :
    (Measure.pi fun i ↦ gaussianReal (means i) (vars i)) =
      (Measure.pi fun i ↦ gaussianReal 0 (vars i)).map (fun z i ↦ z i + means i) := by
  have h1 (i : Fin m) :
      gaussianReal (means i) (vars i) = (gaussianReal 0 (vars i)).map (· + means i) := by
    rw [gaussianReal_map_add_const, zero_add]
  have hsf (i : Fin m) : SigmaFinite ((gaussianReal 0 (vars i)).map (· + means i)) := by
    rw [← h1 i]; infer_instance
  simp_rw [h1]
  exact (Measure.pi_map_pi (μ := fun i ↦ gaussianReal 0 (vars i))
    (f := fun i z ↦ z + means i) fun _ ↦ (measurable_add_const _).aemeasurable).symm

private lemma heteroGaussian_posterior_lhs_split {n : ℕ} (ρ : Fin (n + 1) → ℝ) (a : ℝ)
    {φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ} (hφ_meas : Measurable (Function.uncurry φ))
    {C : ℝ} (hφ_bound : ∀ x z, |φ x z| ≤ C) :
    ∫ p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ), φ p.1 (p.1 + p.2)
        ∂((heteroGaussian ρ).prod (iidGaussian (n + 1) a)) =
      ∫ p : ℝ × ℝ,
        (∫ q : (Fin n → ℝ) × (Fin n → ℝ),
          φ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm (p.1, q.1))
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
              (p.1 + p.2, q.1 + q.2))
          ∂((heteroGaussian (Fin.tail ρ)).prod (iidGaussian n a)))
        ∂((gaussianReal 0 (ρ 0).toNNReal).prod (gaussianReal 0 a.toNNReal)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hmp_het (σ : Fin (n + 1) → ℝ) : MeasurePreserving e.symm
      ((gaussianReal 0 (σ 0).toNNReal).prod (heteroGaussian (Fin.tail σ)))
      (heteroGaussian σ) := by
    rw [heteroGaussian_def, heteroGaussian_def]
    exact (measurePreserving_piFinSuccAbove
      (fun i : Fin (n + 1) ↦ gaussianReal 0 (σ i).toNNReal) 0).symm
  have hmp_a : MeasurePreserving e.symm
      ((gaussianReal 0 a.toNNReal).prod (iidGaussian n a)) (iidGaussian (n + 1) a) := by
    rw [← heteroGaussian_const, ← heteroGaussian_const]; exact hmp_het (fun _ ↦ a)
  have hcons_add (x₀ y₀ : ℝ) (x' y' : Fin n → ℝ) :
      e.symm (x₀, x') + e.symm (y₀, y') = e.symm (x₀ + y₀, x' + y') := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
  let μX := gaussianReal 0 (ρ 0).toNNReal; let μX' := heteroGaussian (Fin.tail ρ)
  let μY := gaussianReal 0 a.toNNReal; let μY' := iidGaussian n a
  have hmp_prod : MeasurePreserving (Prod.map e.symm e.symm)
      ((μX.prod μX').prod (μY.prod μY'))
      ((heteroGaussian ρ).prod (iidGaussian (n + 1) a)) := (hmp_het ρ).prod hmp_a
  rw [← hmp_prod.map_eq, integral_map hmp_prod.measurable.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  dsimp only [Function.comp_def, Prod.map]
  rw [integral_prod _ (integrable_of_bounded_meas _ (by fun_prop) fun _ ↦ hφ_bound _ _)]
  have h1 (x : ℝ × (Fin n → ℝ)) :
      (∫ y : ℝ × (Fin n → ℝ), φ (e.symm x) (e.symm x + e.symm y) ∂(μY.prod μY')) =
        ∫ y₀ : ℝ, ∫ y' : Fin n → ℝ,
          φ (e.symm x) (e.symm (x.1 + y₀, x.2 + y')) ∂μY' ∂μY := by
    rw [integral_prod _ (integrable_of_bounded_meas _ (by fun_prop) fun _ ↦ hφ_bound _ _)]
    congr 1 with y₀; congr 1 with y'; rw [hcons_add]
  simp_rw [h1]
  have hm1 : Measurable (Function.uncurry
      fun (p : (ℝ × (Fin n → ℝ)) × ℝ) (y' : Fin n → ℝ) ↦
        φ (e.symm p.1) (e.symm (p.1.1 + p.2, p.1.2 + y'))) := by
    change Measurable (fun q : ((ℝ × (Fin n → ℝ)) × ℝ) × (Fin n → ℝ) ↦
      φ (e.symm q.1.1) (e.symm (q.1.1.1 + q.1.2, q.1.1.2 + q.2))); fun_prop
  rw [integral_prod _ (integrable_of_bounded_meas _
        ((hm1.stronglyMeasurable.integral_prod_right.measurable :
          Measurable (Function.uncurry fun (x : ℝ × (Fin n → ℝ)) (y₀ : ℝ) ↦
            ∫ y' : Fin n → ℝ, φ (e.symm x) (e.symm (x.1 + y₀, x.2 + y')) ∂μY'))
          |>.stronglyMeasurable.integral_prod_right.measurable)
        fun _ ↦ abs_integral_le_of_abs_le _ _ fun _ ↦
          abs_integral_le_of_abs_le _ _ fun _ ↦ hφ_bound _ _),
      integral_prod _ (integrable_of_bounded_meas _
        ((by fun_prop : Measurable (fun u : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
          φ (e.symm (u.1.1, u.2.1))
            (e.symm (u.1.1 + u.1.2, u.2.1 + u.2.2)))).stronglyMeasurable.integral_prod_right
          |>.measurable)
        fun _ ↦ abs_integral_le_of_abs_le _ _ fun _ ↦ hφ_bound _ _)]
  congr 1 with x₀
  have hswap :
      (∫ x' : Fin n → ℝ, ∫ y₀ : ℝ, ∫ y' : Fin n → ℝ,
          φ (e.symm (x₀, x')) (e.symm (x₀ + y₀, x' + y')) ∂μY' ∂μY ∂μX') =
        ∫ y₀ : ℝ, ∫ x' : Fin n → ℝ, ∫ y' : Fin n → ℝ,
          φ (e.symm (x₀, x')) (e.symm (x₀ + y₀, x' + y')) ∂μY' ∂μX' ∂μY := by
    refine integral_integral_swap (integrable_of_bounded_meas _ ?_
      fun _ ↦ abs_integral_le_of_abs_le _ _ fun _ ↦ hφ_bound _ _)
    exact (by fun_prop : Measurable (fun u : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) ↦
      φ (e.symm (x₀, u.1.1)) (e.symm (x₀ + u.1.2, u.1.1 + u.2)))).stronglyMeasurable
        |>.integral_prod_right.measurable
  rw [hswap]; congr 1 with y₀
  rw [integral_prod _ (integrable_of_bounded_meas _ (by
    change Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      φ (e.symm (x₀, q.1)) (e.symm (x₀ + y₀, q.1 + q.2))); fun_prop) fun _ ↦ hφ_bound _ _)]

private lemma heteroGaussian_posterior_hm2 {n : ℕ} (ρ : Fin (n + 1) → ℝ) (a : ℝ)
    (e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ))
    {φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ} (hφ_meas : Measurable (Function.uncurry φ)) :
    Measurable (fun w : (ℝ × ℝ) × (Fin n → ℝ) ↦
      ∫ x' : Fin n → ℝ, φ (e.symm (w.1.1, x')) (e.symm (w.1.2, w.2))
        ∂(Measure.pi fun i ↦
          gaussianReal (Fin.tail ρ i / (Fin.tail ρ i + a) * w.2 i)
            (Fin.tail ρ i * a / (Fin.tail ρ i + a)).toNNReal)) := by
  have hrew : (fun w : (ℝ × ℝ) × (Fin n → ℝ) ↦
      ∫ x' : Fin n → ℝ, φ (e.symm (w.1.1, x')) (e.symm (w.1.2, w.2))
        ∂(Measure.pi fun i ↦
          gaussianReal (Fin.tail ρ i / (Fin.tail ρ i + a) * w.2 i)
            (Fin.tail ρ i * a / (Fin.tail ρ i + a)).toNNReal)) =
      fun w : (ℝ × ℝ) × (Fin n → ℝ) ↦
        ∫ z' : Fin n → ℝ,
          φ (e.symm (w.1.1, fun i ↦ z' i + Fin.tail ρ i / (Fin.tail ρ i + a) * w.2 i))
            (e.symm (w.1.2, w.2))
          ∂(Measure.pi fun i ↦
            gaussianReal 0 (Fin.tail ρ i * a / (Fin.tail ρ i + a)).toNNReal) := by
    ext w
    rw [pi_gaussianReal_shift _ _,
      integral_map (aemeasurable_pi_iff.mpr fun _ ↦ (Measurable.aemeasurable (by fun_prop)))
        (Measurable.aestronglyMeasurable (by fun_prop))]
  rw [hrew]
  exact (by fun_prop : Measurable (fun u : ((ℝ × ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) ↦
    φ (e.symm (u.1.1.1, fun i ↦ u.2 i + Fin.tail ρ i / (Fin.tail ρ i + a) * u.1.2 i))
      (e.symm (u.1.1.2, u.1.2)))).stronglyMeasurable.integral_prod_right.measurable
private lemma heteroGaussian_posterior_rhs_inner {n : ℕ}
    (e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ))
    (μ₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    (μ_tail₁ μ_tail₂ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ_tail₂] (htail_eq : μ_tail₁ = μ_tail₂)
    (μ_cond : (Fin n → ℝ) → Measure (Fin n → ℝ)) [∀ v', IsProbabilityMeasure (μ_cond v')]
    (μ_post : (Fin n → ℝ) → Measure (Fin (n + 1) → ℝ))
    (hmp_post : ∀ v', MeasurePreserving e.symm (μ₀.prod (μ_cond v')) (μ_post v'))
    {φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ} (hφ_meas : Measurable (Function.uncurry φ))
    {C : ℝ} (hφ_bound : ∀ x z, |φ x z| ≤ C) (v₀ : ℝ)
    (hm2_slice : Measurable (Function.uncurry fun (x₀ : ℝ) (v' : Fin n → ℝ) ↦
      ∫ x' : Fin n → ℝ, φ (e.symm (x₀, x')) (e.symm (v₀, v')) ∂(μ_cond v'))) :
    ∫ x₀ : ℝ, (∫ v' : Fin n → ℝ, (∫ x' : Fin n → ℝ, φ (e.symm (x₀, x')) (e.symm (v₀, v'))
      ∂(μ_cond v')) ∂μ_tail₁) ∂μ₀ =
    ∫ v' : Fin n → ℝ, (∫ x : Fin (n + 1) → ℝ, φ x (e.symm (v₀, v')) ∂(μ_post v')) ∂μ_tail₂ := by
  subst htail_eq
  rw [integral_integral_swap (integrable_of_bounded_meas _ hm2_slice
    fun _ ↦ abs_integral_le_of_abs_le _ _ fun _ ↦ hφ_bound _ _)]
  congr 1 with v'
  rw [← (hmp_post v').integral_comp' (g := fun x ↦ φ x (e.symm (v₀, v'))),
    integral_prod (fun p ↦ φ (e.symm p) (e.symm (v₀, v')))
      (integrable_of_bounded_meas _ (by fun_prop) fun _ ↦ hφ_bound _ _)]
private lemma heteroGaussian_posterior_hint_v {n : ℕ} (ρ : Fin (n + 1) → ℝ) (a : ℝ)
    (e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ))
    {φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ} (hφ_meas : Measurable (Function.uncurry φ))
    {C : ℝ} (hφ_bound : ∀ x z, |φ x z| ≤ C) :
    Integrable (fun p : ℝ × (Fin n → ℝ) ↦
      ∫ x : Fin (n + 1) → ℝ, φ x (e.symm p)
        ∂(Measure.pi fun i ↦
          gaussianReal (ρ i / (ρ i + a) * e.symm p i) (ρ i * a / (ρ i + a)).toNNReal))
      ((gaussianReal 0 (ρ 0 + a).toNNReal).prod (heteroGaussian (Fin.tail fun i ↦ ρ i + a))) := by
  refine integrable_of_bounded_meas _ ?_ fun _ ↦
    abs_integral_le_of_abs_le _ _ fun _ ↦ hφ_bound _ _
  have hrew : (fun p : ℝ × (Fin n → ℝ) ↦
      ∫ x : Fin (n + 1) → ℝ, φ x (e.symm p)
        ∂(Measure.pi fun i ↦
          gaussianReal (ρ i / (ρ i + a) * e.symm p i) (ρ i * a / (ρ i + a)).toNNReal)) =
      fun p : ℝ × (Fin n → ℝ) ↦
        ∫ z : Fin (n + 1) → ℝ, φ (fun i ↦ z i + ρ i / (ρ i + a) * e.symm p i) (e.symm p)
          ∂(Measure.pi fun i ↦ gaussianReal 0 (ρ i * a / (ρ i + a)).toNNReal) := by
    ext p
    rw [pi_gaussianReal_shift _ _,
      integral_map (aemeasurable_pi_iff.mpr fun _ ↦ (Measurable.aemeasurable (by fun_prop)))
        (Measurable.aestronglyMeasurable (by fun_prop))]
  rw [hrew]
  exact (by fun_prop : Measurable (fun u : (ℝ × (Fin n → ℝ)) × (Fin (n + 1) → ℝ) ↦
    φ (fun i ↦ u.2 i + ρ i / (ρ i + a) * e.symm u.1 i)
      (e.symm u.1))).stronglyMeasurable.integral_prod_right.measurable

private lemma heteroGaussian_posterior_hmp_post {n : ℕ} (ρ : Fin (n + 1) → ℝ) (a : ℝ)
    (e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ))
    (he0 : ∀ x y, e.symm (x, y) 0 = x) (hes : ∀ x y i, e.symm (x, y) (Fin.succ i) = y i)
    (hmp : ∀ μ : Fin (n + 1) → Measure ℝ, [∀ i, SigmaFinite (μ i)] →
      MeasurePreserving e.symm ((μ 0).prod (Measure.pi (Fin.tail μ))) (Measure.pi μ))
    (v₀ : ℝ) (v' : Fin n → ℝ) :
    MeasurePreserving e.symm
      ((gaussianReal (ρ 0 / (ρ 0 + a) * v₀) (ρ 0 * a / (ρ 0 + a)).toNNReal).prod
        (Measure.pi fun i ↦ gaussianReal (Fin.tail ρ i / (Fin.tail ρ i + a) * v' i)
          (Fin.tail ρ i * a / (Fin.tail ρ i + a)).toNNReal))
      (Measure.pi fun i ↦ gaussianReal (ρ i / (ρ i + a) * e.symm (v₀, v') i)
        (ρ i * a / (ρ i + a)).toNNReal) := by
  have h0 : gaussianReal (ρ 0 / (ρ 0 + a) * v₀) (ρ 0 * a / (ρ 0 + a)).toNNReal =
      gaussianReal (ρ 0 / (ρ 0 + a) * e.symm (v₀, v') 0) (ρ 0 * a / (ρ 0 + a)).toNNReal := by
    rw [he0]
  have htail : (Measure.pi fun i : Fin n ↦ gaussianReal (Fin.tail ρ i / (Fin.tail ρ i + a) * v' i)
      (Fin.tail ρ i * a / (Fin.tail ρ i + a)).toNNReal) =
    Measure.pi (Fin.tail fun i : Fin (n + 1) ↦
      gaussianReal (ρ i / (ρ i + a) * e.symm (v₀, v') i) (ρ i * a / (ρ i + a)).toNNReal) := by
    congr 1; ext i : 1; simp only [Fin.tail, hes]
  rw [h0, htail]
  exact hmp fun i : Fin (n + 1) ↦
    gaussianReal (ρ i / (ρ i + a) * e.symm (v₀, v') i) (ρ i * a / (ρ i + a)).toNNReal

private lemma heteroGaussian_posterior_rhs_step {n : ℕ} {ρ : Fin (n + 1) → ℝ} {a : ℝ}
    (e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ))
    (hmp : ∀ μ : Fin (n + 1) → Measure ℝ, [∀ i, SigmaFinite (μ i)] →
      MeasurePreserving e.symm ((μ 0).prod (Measure.pi (Fin.tail μ))) (Measure.pi μ))
    (hρ : ∀ i, 0 < ρ i) (ha : 0 < a)
    (μ_cond : (Fin n → ℝ) → Measure (Fin n → ℝ)) [∀ v', IsProbabilityMeasure (μ_cond v')]
    (μ_post : (Fin (n + 1) → ℝ) → Measure (Fin (n + 1) → ℝ))
    {φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ} (hφ_meas : Measurable (Function.uncurry φ))
    {C : ℝ} (hφ_bound : ∀ x z, |φ x z| ≤ C)
    (hm2 : Measurable (fun w : (ℝ × ℝ) × (Fin n → ℝ) ↦
      ∫ x' : Fin n → ℝ, φ (e.symm (w.1.1, x')) (e.symm (w.1.2, w.2)) ∂(μ_cond w.2)))
    (hint_v : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ ∫ x, φ x (e.symm p) ∂(μ_post (e.symm p)))
      ((gaussianReal 0 (ρ 0 + a).toNNReal).prod (heteroGaussian (Fin.tail fun i ↦ ρ i + a))))
    (hmp_post : ∀ v₀ v', MeasurePreserving e.symm
      ((gaussianReal (ρ 0 / (ρ 0 + a) * v₀) (ρ 0 * a / (ρ 0 + a)).toNNReal).prod (μ_cond v'))
      (μ_post (e.symm (v₀, v')))) :
    ∫ p : ℝ × ℝ, (∫ v' : Fin n → ℝ, (∫ x' : Fin n → ℝ,
      φ (e.symm (p.1, x')) (e.symm (p.1 + p.2, v')) ∂(μ_cond v'))
      ∂(heteroGaussian fun i ↦ Fin.tail ρ i + a))
      ∂((gaussianReal 0 (ρ 0).toNNReal).prod (gaussianReal 0 a.toNNReal)) =
    ∫ v : Fin (n + 1) → ℝ, (∫ x : Fin (n + 1) → ℝ, φ x v ∂(μ_post v))
      ∂(heteroGaussian fun i ↦ ρ i + a) := by
  have hmp_za : MeasurePreserving e.symm
      ((gaussianReal 0 (ρ 0 + a).toNNReal).prod (heteroGaussian (Fin.tail fun i ↦ ρ i + a)))
      (heteroGaussian fun i ↦ ρ i + a) := by
    rw [heteroGaussian_def, heteroGaussian_def]
    exact hmp fun i : Fin (n + 1) ↦ gaussianReal 0 (ρ i + a).toNNReal
  rw [gaussian_posterior_integral (hρ 0) ha
      (φ := fun x₀ v₀ ↦ ∫ v' : Fin n → ℝ,
        (∫ x' : Fin n → ℝ, φ (e.symm (x₀, x')) (e.symm (v₀, v')) ∂(μ_cond v'))
        ∂(heteroGaussian fun i ↦ Fin.tail ρ i + a))
      (hm2.stronglyMeasurable.integral_prod_right.measurable)
      (fun x₀ v₀ ↦ abs_integral_le_of_abs_le _ _ fun _ ↦
        abs_integral_le_of_abs_le _ _ fun _ ↦ hφ_bound _ _),
    ← hmp_za.integral_comp' (g := fun v ↦ ∫ x, φ x v ∂(μ_post v)),
    integral_prod _ hint_v]
  congr 1 with v₀
  exact heteroGaussian_posterior_rhs_inner e
    (gaussianReal (ρ 0 / (ρ 0 + a) * v₀) (ρ 0 * a / (ρ 0 + a)).toNNReal)
    (heteroGaussian fun i ↦ Fin.tail ρ i + a) (heteroGaussian (Fin.tail fun i ↦ ρ i + a))
    (congrArg heteroGaussian rfl) μ_cond (fun v' ↦ μ_post (e.symm (v₀, v')))
    (hmp_post v₀) hφ_meas hφ_bound v₀
    (hm2.comp (by fun_prop : Measurable fun q : ℝ × (Fin n → ℝ) ↦ ((q.1, v₀), q.2)))

/-- `n`-dimensional coordinatewise Gaussian posterior conditioning identity. -/
theorem heteroGaussian_posterior_integral :
    ∀ (n : ℕ) {ρ : Fin n → ℝ} {a : ℝ}, (∀ i, 0 < ρ i) → (0 < a) →
      ∀ {φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}, Measurable (Function.uncurry φ) →
      ∀ {C : ℝ}, (∀ x z, |φ x z| ≤ C) →
      ∫ p : (Fin n → ℝ) × (Fin n → ℝ), φ p.1 (p.1 + p.2)
          ∂((heteroGaussian ρ).prod (iidGaussian n a)) =
        ∫ v : Fin n → ℝ,
          (∫ x : Fin n → ℝ, φ x v
            ∂(Measure.pi fun i ↦
              gaussianReal (ρ i / (ρ i + a) * v i) (ρ i * a / (ρ i + a)).toNNReal))
          ∂(heteroGaussian fun i ↦ ρ i + a)
  | 0, ρ, a, _, _, φ, _, _, _ => by
    simp [heteroGaussian_def, iidGaussian_def, Measure.pi_of_empty _ 0, Measure.dirac_prod_dirac]
  | n + 1, ρ, a, hρ, ha, φ, hφ_meas, C, hφ_bound => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hinner_ih (p : ℝ × ℝ) := by
      have h := heteroGaussian_posterior_integral n (fun i ↦ hρ i.succ) ha
        (φ := fun x' v' ↦ φ (e.symm (p.1, x')) (e.symm (p.1 + p.2, v'))) (by
          change Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
            φ (e.symm (p.1, q.1)) (e.symm (p.1 + p.2, q.2))); fun_prop)
        (fun _ _ ↦ hφ_bound _ _)
      rwa [← Fin.tail_def] at h
    rw [heteroGaussian_posterior_lhs_split ρ a hφ_meas hφ_bound]
    simp_rw [show MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0 = e from rfl,
      hinner_ih]
    exact heteroGaussian_posterior_rhs_step e
      (fun μ _ ↦ (measurePreserving_piFinSuccAbove μ 0).symm) hρ ha _ _ hφ_meas hφ_bound
      (heteroGaussian_posterior_hm2 ρ a e hφ_meas)
      (heteroGaussian_posterior_hint_v ρ a e hφ_meas hφ_bound)
      (heteroGaussian_posterior_hmp_post ρ a e (fun _ _ ↦ by simp [e]) (fun _ _ _ ↦ by simp [e])
        fun μ _ ↦ (measurePreserving_piFinSuccAbove μ 0).symm)

/-- `n`-dimensional Gaussian posterior probability bound (Calculation `calc:gauss`): the joint
probability that `(X, X + Y) ∈ E` is bounded by the supremum over `v` of the conditional
probability `P(X ∈ {x | (x, v) ∈ E} | X + Y = v)`. -/
theorem gaussian_posterior_prob_le_sup {n : ℕ} {ρ : Fin n → ℝ} {a : ℝ}
    (hρ : ∀ i, 0 < ρ i) (ha : 0 < a)
    {E : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hE : MeasurableSet E) :
    ((heteroGaussian ρ).prod (iidGaussian n a)).real {p | (p.1, p.1 + p.2) ∈ E} ≤
      sSup (Set.range fun v : Fin n → ℝ ↦
        (Measure.pi fun i ↦
          gaussianReal (ρ i / (ρ i + a) * v i) (ρ i * a / (ρ i + a)).toNNReal).real
          {x | (x, v) ∈ E}) := by
  let φ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x v ↦ E.indicator (fun _ ↦ (1 : ℝ)) (x, v)
  have hφ_meas : Measurable (Function.uncurry φ) := by
    change Measurable (E.indicator (fun _ : (Fin n → ℝ) × (Fin n → ℝ) ↦ (1 : ℝ)))
    exact measurable_const.indicator hE
  have hφ_bound : ∀ x v, |φ x v| ≤ 1 := fun x v ↦ by
    dsimp [φ, Set.indicator]; split_ifs <;> norm_num
  have hmeas_pre : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | (p.1, p.1 + p.2) ∈ E} :=
    hE.preimage (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hlhs : ((heteroGaussian ρ).prod (iidGaussian n a)).real {p | (p.1, p.1 + p.2) ∈ E} =
      ∫ p, φ p.1 (p.1 + p.2) ∂((heteroGaussian ρ).prod (iidGaussian n a)) := by
    rw [← integral_indicator_one hmeas_pre]; congr 1 with p
  rw [hlhs, heteroGaussian_posterior_integral n hρ ha hφ_meas hφ_bound]
  let S : Set ℝ := Set.range fun v : Fin n → ℝ ↦
    (Measure.pi fun i ↦
      gaussianReal (ρ i / (ρ i + a) * v i) (ρ i * a / (ρ i + a)).toNNReal).real {x | (x, v) ∈ E}
  have hbdd : BddAbove S := ⟨1, by rintro _ ⟨v, rfl⟩; exact measureReal_le_one⟩
  have hinner_eq (v : Fin n → ℝ) :
      (∫ x : Fin n → ℝ, φ x v
        ∂(Measure.pi fun i ↦
          gaussianReal (ρ i / (ρ i + a) * v i) (ρ i * a / (ρ i + a)).toNNReal)) =
      (Measure.pi fun i ↦
        gaussianReal (ρ i / (ρ i + a) * v i) (ρ i * a / (ρ i + a)).toNNReal).real
        {x | (x, v) ∈ E} := by
    rw [show {x : Fin n → ℝ | (x, v) ∈ E} = (fun x ↦ (x, v)) ⁻¹' E from rfl,
      ← integral_indicator_one (hE.preimage (measurable_id'.prodMk measurable_const))]
    congr 1 with x
  simp_rw [hinner_eq]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg)
    (integrable_const (sSup S)) (ae_of_all _ fun v ↦ le_csSup hbdd ⟨v, rfl⟩)).trans_eq ?_
  simp [S]

/-! ### 4. Centering maximizes Gaussian ball probability (`lem:replace25`) -/

private lemma gaussian_shifted_sq_le {r : ℝ} (hr : 0 ≤ r) (m b : ℝ) :
    (gaussianReal 0 r.toNNReal).real {x | (x + m) ^ 2 ≤ b} ≤
      (gaussianReal 0 r.toNNReal).real {x | x ^ 2 ≤ b} := by
  by_cases hb : b < 0
  · have hemp (u : ℝ) : {x : ℝ | (x + u) ^ 2 ≤ b} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact hb.trans_le (sq_nonneg _)
    rw [hemp m, show {x : ℝ | x ^ 2 ≤ b} = {x : ℝ | (x + 0) ^ 2 ≤ b} by simp, hemp 0,
      measureReal_empty]
  push Not at hb
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp only [Real.toNNReal_zero, gaussianReal_zero_var]
    have hrhs : (Measure.dirac (0 : ℝ)).real {x | x ^ 2 ≤ b} = 1 := by
      rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_le (by fun_prop) measurable_const),
        Set.indicator_of_mem (by simp [hb])]; simp
    rw [hrhs]; exact measureReal_le_one
  let v : ℝ≥0 := r.toNNReal
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr hr_pos).ne'
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hns : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
    have h0u (u : ℝ) : (gaussianReal 0 v).real {x | (x + u) ^ 2 ≤ 0} = 0 := by
      have hsub : {x : ℝ | (x + u) ^ 2 ≤ 0} ⊆ {-u} := fun x hx ↦ by
        have hxu : x + u = 0 := sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _))
        simp [eq_neg_of_add_eq_zero_left hxu]
      exact le_antisymm ((measureReal_mono (μ := gaussianReal 0 v) hsub).trans_eq
        (by rw [measureReal_def, measure_singleton]; simp)) measureReal_nonneg
    rw [h0u m, show {x : ℝ | x ^ 2 ≤ 0} = {x : ℝ | (x + 0) ^ 2 ≤ 0} by simp, h0u 0]
  have hsqrt_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hshift_eq (u : ℝ) :
      (gaussianReal 0 v).real {x | (x + u) ^ 2 ≤ b} =
        (gaussianReal u v).real (Set.Icc (-Real.sqrt b) (Real.sqrt b)) := by
    have hmap : gaussianReal u v = (gaussianReal 0 v).map (· + u) := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [hmap, map_measureReal_apply (measurable_add_const u) measurableSet_Icc]
    congr 1 with x; simp only [mem_ofPred_eq, mem_preimage, mem_Icc]
    have hsq := Real.sq_sqrt hb_pos.le
    exact ⟨fun h ↦
        abs_le.mp (by simpa [abs_of_pos hsqrt_pos] using sq_le_sq.mp (h.trans_eq hsq.symm)),
      fun h ↦ (sq_le_sq.mpr (by simpa [abs_of_pos hsqrt_pos] using abs_le.mpr h)).trans_eq hsq⟩
  rw [hshift_eq m, show (gaussianReal 0 v).real {x | x ^ 2 ≤ b} =
    (gaussianReal 0 v).real (Set.Icc (-Real.sqrt b) (Real.sqrt b)) by simpa using hshift_eq 0]
  let f : ℝ → ℝ := fun u ↦ (gaussianReal u v).real (Set.Icc (-Real.sqrt b) (Real.sqrt b))
  have hf_deriv (u : ℝ) :
      HasDerivAt f (gaussianPDFReal u v (-Real.sqrt b) - gaussianPDFReal u v (Real.sqrt b)) u := by
    have hderiv := TauCeti.Probability.hasDerivAt_measureReal_gaussianReal hv
      (l := ((-Real.sqrt b : ℝ) : EReal)) (r := ((Real.sqrt b : ℝ) : EReal))
      (s := Set.Icc (-Real.sqrt b) (Real.sqrt b))
      (EReal.coe_le_coe_iff.mpr (by linarith [Real.sqrt_nonneg b]))
      (fun x hx ↦ by rw [EReal.preimage_coe_Ioo] at hx; exact Set.Ioo_subset_Icc_self hx)
      (fun x hx ↦ by rw [EReal.preimage_coe_Icc]; exact hx) u
    rw [TauCeti.Probability.gaussianPDFRealEReal_coe,
      TauCeti.Probability.gaussianPDFRealEReal_coe] at hderiv; exact hderiv
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  by_cases hm : 0 ≤ m
  · refine (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hf_deriv u).hasDerivWithinAt) fun u hu ↦ ?_)
      (Set.mem_Ici.mpr le_rfl) hm hm
    rw [interior_Ici] at hu; simp only [gaussianPDFReal, sub_nonpos]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [div_le_div_iff_of_pos_right (by positivity), neg_le_neg_iff]
    have h4 : 0 ≤ 4 * u * Real.sqrt b := by have := le_of_lt hu; positivity
    linarith [show (-Real.sqrt b - u) ^ 2 - (Real.sqrt b - u) ^ 2 = 4 * u * Real.sqrt b by ring]
  · push Not at hm
    refine (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
      (fun u _ ↦ (hf_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hf_deriv u).hasDerivWithinAt) fun u hu ↦ ?_)
      hm.le (Set.mem_Iic.mpr le_rfl) hm.le
    rw [interior_Iic] at hu; simp only [gaussianPDFReal, sub_nonneg]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [div_le_div_iff_of_pos_right (by positivity), neg_le_neg_iff]
    have h4 : 0 ≤ 4 * (-u) * Real.sqrt b := by have := neg_nonneg.mpr (le_of_lt hu); positivity
    linarith [show (Real.sqrt b - u) ^ 2 - (-Real.sqrt b - u) ^ 2 = 4 * (-u) * Real.sqrt b by ring]

private lemma prod_measureReal_eq_integral_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x : α, ν.real {y : β | (x, y) ∈ S} ∂μ := by
  rw [← integral_indicator_one hS,
    integral_prod (S.indicator 1) ((integrable_const (1 : ℝ)).indicator hS)]
  congr 1 with x
  rw [show {y : β | (x, y) ∈ S} = (fun y : β ↦ (x, y)) ⁻¹' S from rfl,
    ← integral_indicator_one (hS.preimage measurable_prodMk_left)]; congr 1 with y

private lemma integrable_measureReal_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} (hS : MeasurableSet S) :
    Integrable (fun x : α ↦ ν.real {y : β | (x, y) ∈ S}) μ := by
  have h1 : Integrable (S.indicator 1) (μ.prod ν) := (integrable_const (1 : ℝ)).indicator hS
  convert h1.integral_prod_left using 1; ext x
  rw [show {y : β | (x, y) ∈ S} = (fun y : β ↦ (x, y)) ⁻¹' S from rfl,
    ← integral_indicator_one (hS.preimage measurable_prodMk_left)]; congr 1 with y

/-- Centering at zero maximizes the Gaussian probability of landing in a Euclidean ball
(Lemma `lem:replace25`). -/
theorem gaussian_shifted_ball_le :
    ∀ {n : ℕ} {ρ : Fin n → ℝ} (_hρ : ∀ i, 0 ≤ ρ i) (μ : Fin n → ℝ) (a : ℝ),
      (heteroGaussian ρ).real {g | ∑ i, (g i + μ i) ^ 2 ≤ a} ≤
        (heteroGaussian ρ).real {g | ∑ i, (g i) ^ 2 ≤ a}
  | 0, ρ, _, _, a => by
    have h0 : heteroGaussian ρ = Measure.dirac 0 := by
      rw [heteroGaussian_def]; exact Measure.pi_of_empty _ 0
    simp [h0]
  | n + 1, ρ, hρ, μ, a => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e.symm
        ((gaussianReal 0 (ρ 0).toNNReal).prod (heteroGaussian (Fin.tail ρ)))
        (heteroGaussian ρ) := by
      rw [heteroGaussian_def, heteroGaussian_def]
      exact (measurePreserving_piFinSuccAbove
        (fun i : Fin (n + 1) ↦ gaussianReal 0 (ρ i).toNNReal) 0).symm
    let μ₀ := gaussianReal 0 (ρ 0).toNNReal; let μ' := heteroGaussian (Fin.tail ρ)
    have hpre_eq (ν : Fin (n + 1) → ℝ) :
        (e.symm ⁻¹' {g : Fin (n + 1) → ℝ | ∑ i, (g i + ν i) ^ 2 ≤ a}) =
          {p : ℝ × (Fin n → ℝ) | (p.1 + ν 0) ^ 2 + ∑ i, (p.2 i + Fin.tail ν i) ^ 2 ≤ a} := by
      ext ⟨g₀, g'⟩; simp only [mem_preimage, mem_ofPred_eq, Fin.sum_univ_succ]
      have h0 : e.symm (g₀, g') 0 = g₀ := by simp [e]
      have ht (i : Fin n) : e.symm (g₀, g') i.succ + ν i.succ = g' i + Fin.tail ν i := by
        simp [e, Fin.tail]
      simp_rw [ht]; rw [h0]
    let S₁ : Set (ℝ × (Fin n → ℝ)) :=
      {p | (p.1 + μ 0) ^ 2 + ∑ i, (p.2 i + Fin.tail μ i) ^ 2 ≤ a}
    let S₂ : Set (ℝ × (Fin n → ℝ)) := {p | p.1 ^ 2 + ∑ i, (p.2 i + Fin.tail μ i) ^ 2 ≤ a}
    let S₃ : Set (ℝ × (Fin n → ℝ)) := {p | p.1 ^ 2 + ∑ i, (p.2 i) ^ 2 ≤ a}
    have hS₁ : MeasurableSet S₁ := measurableSet_le (by fun_prop) measurable_const
    have hS₂ : MeasurableSet S₂ := measurableSet_le (by fun_prop) measurable_const
    have hS₃ : MeasurableSet S₃ := measurableSet_le (by fun_prop) measurable_const
    have h12 : (μ₀.prod μ').real S₁ ≤ (μ₀.prod μ').real S₂ := by
      rw [← (Measure.measurePreserving_swap (μ := μ') (ν := μ₀)).measureReal_preimage
          hS₁.nullMeasurableSet,
        ← (Measure.measurePreserving_swap (μ := μ') (ν := μ₀)).measureReal_preimage
          hS₂.nullMeasurableSet,
        prod_measureReal_eq_integral_fst μ' μ₀ (hS₁.preimage measurable_swap),
        prod_measureReal_eq_integral_fst μ' μ₀ (hS₂.preimage measurable_swap)]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg)
        (integrable_measureReal_prod_fst μ' μ₀ (hS₂.preimage measurable_swap))
        (ae_of_all _ fun g' ↦ ?_)
      dsimp only
      have hf1 : {g₀ : ℝ | (g', g₀) ∈ Prod.swap ⁻¹' S₁} =
          {g₀ : ℝ | (g₀ + μ 0) ^ 2 ≤ a - ∑ i, (g' i + Fin.tail μ i) ^ 2} := by
        ext g₀; simp only [S₁, mem_preimage, Prod.swap_prod_mk, mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      have hf2 : {g₀ : ℝ | (g', g₀) ∈ Prod.swap ⁻¹' S₂} =
          {g₀ : ℝ | g₀ ^ 2 ≤ a - ∑ i, (g' i + Fin.tail μ i) ^ 2} := by
        ext g₀; simp only [S₂, mem_preimage, Prod.swap_prod_mk, mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [hf1, hf2]
      exact gaussian_shifted_sq_le (hρ 0) (μ 0) (a - ∑ i, (g' i + Fin.tail μ i) ^ 2)
    have h23 : (μ₀.prod μ').real S₂ ≤ (μ₀.prod μ').real S₃ := by
      rw [prod_measureReal_eq_integral_fst μ₀ μ' hS₂, prod_measureReal_eq_integral_fst μ₀ μ' hS₃]
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ measureReal_nonneg)
        (integrable_measureReal_prod_fst μ₀ μ' hS₃) (ae_of_all _ fun g₀ ↦ ?_)
      dsimp only
      have hf2 : {g' : Fin n → ℝ | (g₀, g') ∈ S₂} =
          {g' : Fin n → ℝ | ∑ i, (g' i + Fin.tail μ i) ^ 2 ≤ a - g₀ ^ 2} := by
        ext g'; simp only [S₂, mem_ofPred_eq]; constructor <;> intro h <;> linarith
      have hf3 : {g' : Fin n → ℝ | (g₀, g') ∈ S₃} =
          {g' : Fin n → ℝ | ∑ i, (g' i) ^ 2 ≤ a - g₀ ^ 2} := by
        ext g'; simp only [S₃, mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rw [hf2, hf3]
      exact gaussian_shifted_ball_le (fun i ↦ hρ i.succ) (Fin.tail μ) (a - g₀ ^ 2)
    have hmeas_ball (ν : Fin (n + 1) → ℝ) :
        MeasurableSet {g : Fin (n + 1) → ℝ | ∑ i, (g i + ν i) ^ 2 ≤ a} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [← hmp.measureReal_preimage (hmeas_ball μ).nullMeasurableSet, hpre_eq μ]
    have hrhs_eq : (heteroGaussian ρ).real {g | ∑ i, (g i) ^ 2 ≤ a} = (μ₀.prod μ').real S₃ := by
      rw [show {g : Fin (n + 1) → ℝ | ∑ i, (g i) ^ 2 ≤ a} =
          {g : Fin (n + 1) → ℝ | ∑ i, (g i + (0 : Fin (n + 1) → ℝ) i) ^ 2 ≤ a} by simp,
        ← hmp.measureReal_preimage (hmeas_ball 0).nullMeasurableSet, hpre_eq 0]
      congr 1; ext p; simp [S₃, Fin.tail]
    rw [hrhs_eq]; exact h12.trans h23

/-! ### 5. Heterogeneous Gaussian quadratic-form lower tail (`lem:iwish`) -/

private lemma sub_sq_div_two_le_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
      fun x hx ↦ ne_of_gt (by have := Set.mem_Ici.mp hx; dsimp; linarith)).sub
      (continuous_id.sub (continuous_pow 2 |>.div_const 2)).continuousOn
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hf_cont
      (f' := fun x ↦ (1 + x)⁻¹ - (1 - x)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ici] at hx; have hx0 : 0 < x := Set.mem_Ioi.mp hx
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 * (1 + x)⁻¹) x := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log (by linarith)).comp x ((hasDerivAt_id' x).const_add 1)
      have h2 : HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2) (1 - x) x := by
        convert (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2) using 1; ring
      convert (h1.sub h2).hasDerivWithinAt using 1; ring
    · rw [interior_Ici] at hx; have hx0 : 0 < x := Set.mem_Ioi.mp hx
      have hx1 : 0 < 1 + x := by linarith
      rw [show (1 + x)⁻¹ - (1 - x) = x ^ 2 / (1 + x) by field_simp [hx1.ne']; ring]
      positivity
  have h0u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [f, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h0u
  linarith

/-- Lower tail bound for a sum of independent heterogeneous Gaussian squares (Lemma `lem:iwish`). -/
theorem heteroGaussian_lower_tail {n : ℕ} {τ : Fin n → ℝ} {α β b c γ : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hτ : ∀ i, α ≤ τ i)
    (hb : 0 < b) (hc : 0 < c) (hγ0 : 0 < γ)
    (hcard : ((Finset.univ.filter fun i ↦ τ i < β).card : ℝ) ≤ (n : ℝ) * γ) :
    (heteroGaussian τ).real {g | ∑ i, (g i) ^ 2 ≤ (n : ℝ) * (1 + c) * b} ≤
      Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * γ *
        (max 0 (1 - (1 + c) * b / (γ * α + (1 - γ) * β))) ^ 2) +
      Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * (1 - γ) *
        (max 0 (1 - (1 + c) * b / (γ * α + (1 - γ) * β))) ^ 2) := by
  let lam := max 0 (1 - (1 + c) * b / (γ * α + (1 - γ) * β))
  change (heteroGaussian τ).real {g | ∑ i, (g i) ^ 2 ≤ (n : ℝ) * (1 + c) * b} ≤
    Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * γ * lam ^ 2) +
      Real.exp (-(1 / 8 : ℝ) * (n : ℝ) * (1 - γ) * lam ^ 2)
  rcases le_or_gt 1 γ with hγ_ge | hγ1
  · have harg : 0 ≤ -(1 / 8 : ℝ) * (n : ℝ) * (1 - γ) * lam ^ 2 := by
      have h1γ : 0 ≤ -(1 - γ) := by linarith
      have hmul : 0 ≤ (1 / 8 : ℝ) * (n : ℝ) * (-(1 - γ)) * lam ^ 2 := by positivity
      linarith
    exact measureReal_le_one.trans
      (le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.one_le_exp harg))
  rcases le_or_gt lam 0 with hlam0 | hlam_pos
  · rw [le_antisymm hlam0 (le_max_left 0 _)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero]
    exact measureReal_le_one.trans (by linarith [zero_le_one (α := ℝ)])
  have hlam_ge : 0 ≤ 1 - (1 + c) * b / (γ * α + (1 - γ) * β) := by
    by_contra hneg; push Not at hneg
    rw [show lam = 0 from max_eq_left hneg.le] at hlam_pos; exact lt_irrefl 0 hlam_pos
  have hlam_eq : lam = 1 - (1 + c) * b / (γ * α + (1 - γ) * β) := max_eq_right hlam_ge
  have hβ : 0 < β := hα.trans_le hαβ
  have hden_pos : 0 < γ * α + (1 - γ) * β := by nlinarith
  have hnum_pos : 0 < (1 + c) * b := by positivity
  have hlam_lt1 : lam < 1 := by rw [hlam_eq]; linarith [div_pos hnum_pos hden_pos]
  have hthresh : (1 + c) * b = (1 - lam) * (γ * α + (1 - γ) * β) := by
    rw [hlam_eq]; field_simp [hden_pos.ne']; ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero]
    exact measureReal_le_one.trans (by linarith [zero_le_one (α := ℝ)])
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ τ i < β
  let w : Fin n → ℝ := fun i ↦ if i ∈ S then α else β
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by dsimp [w]; split_ifs <;> assumption
  have hw_le_τ : ∀ i, w i ≤ τ i := fun i ↦ by
    dsimp [w]; split_ifs with hi
    · exact hτ i
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi; exact hi
  have hτ_pos : ∀ i, 0 < τ i := fun i ↦ hα.trans_le (hτ i)
  rw [heteroGaussian_eq_map_sqrt fun i ↦ (hτ_pos i).le,
    map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  refine (measureReal_mono (s₂ := {y : Fin n → ℝ | ∑ i, w i * (y i) ^ 2 ≤ (n : ℝ) * (1 + c) * b})
      fun y hy ↦ ?_).trans ?_
  · simp only [mem_preimage, mem_ofPred_eq, mul_pow, Real.sq_sqrt (hτ_pos _).le] at hy ⊢
    exact (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hw_le_τ i) (sq_nonneg _)).trans hy
  let t : ℝ := -lam / (2 * β)
  have ht_neg : t < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hlam_pos) (by positivity)
  have h2t : ∀ i : Fin n, 2 * t * w i < 1 := fun i ↦ by
    linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos ht_neg) (hw_pos i)]
  have hint :
      Integrable (fun y : Fin n → ℝ ↦ Real.exp (t * ∑ i, w i * y i ^ 2)) (iidGaussian n 1) := by
    rw [iidGaussian_eq_pi_one]
    exact (TauCeti.Probability.mem_integrableExpSet_sum_mul_sq_pi_gaussianReal_iff w t).mpr h2t
  refine (measure_le_le_exp_mul_mgf ((n : ℝ) * (1 + c) * b) ht_neg.le hint).trans ?_
  rw [iidGaussian_eq_pi_one, TauCeti.Probability.mgf_sum_mul_sq_pi_gaussianReal h2t]
  have hsplit : (∏ i : Fin n, (1 - 2 * t * w i) ^ (-1 / 2 : ℝ)) =
      (∏ _i ∈ S, (1 - 2 * t * α) ^ (-1 / 2 : ℝ)) *
        (∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∉ S), (1 - 2 * t * β) ^ (-1 / 2 : ℝ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ S),
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [w, hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [w, hi]
  rw [hsplit]; set r : ℝ := α / β
  have hr0 : 0 < r := div_pos hα hβ
  have hr1 : r ≤ 1 := (div_le_one hβ).mpr hαβ
  have hfS : 1 - 2 * t * α = 1 + lam * r := by dsimp [t, r]; field_simp [hβ.ne']; ring
  have hfSc : 1 - 2 * t * β = 1 + lam := by dsimp [t]; field_simp [hβ.ne']; ring
  simp_rw [hfS, hfSc, Finset.prod_const]
  have hSc_card : (Finset.univ.filter (fun i : Fin n ↦ i ∉ S)).card = n - S.card := by
    have hunion : S ∪ Finset.univ.filter (fun i : Fin n ↦ i ∉ S) = Finset.univ := by
      ext i; simp [em]
    have hdisj : Disjoint S (Finset.univ.filter (fun i : Fin n ↦ i ∉ S)) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ (Finset.mem_filter.mp hi2).2 hi1
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum; omega
  rw [hSc_card]
  have h1lamr : 0 < 1 + lam * r := by positivity
  have h1lam : 0 < 1 + lam := by positivity
  have hrpow1 : ((1 + lam * r) ^ (-1 / 2 : ℝ)) ^ S.card =
      Real.exp (-((S.card : ℝ) / 2) * Real.log (1 + lam * r)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1lamr.le, Real.rpow_def_of_pos h1lamr]; congr 1; ring
  have hrpow2 : ((1 + lam) ^ (-1 / 2 : ℝ)) ^ (n - S.card) =
      Real.exp (-(((n - S.card : ℕ) : ℝ) / 2) * Real.log (1 + lam)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1lam.le, Real.rpow_def_of_pos h1lam]; congr 1; ring
  rw [hrpow1, hrpow2, ← Real.exp_add, ← Real.exp_add]
  have hconc : r * Real.log (1 + lam) ≤ Real.log (1 + lam * r) := by
    have hl1 := Real.log_le_sub_one_of_pos (div_pos h1lam h1lamr)
    have hl2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1lamr)
    rw [Real.log_div h1lam.ne' h1lamr.ne'] at hl1; rw [Real.log_inv] at hl2
    have hsub1 : (1 + lam) / (1 + lam * r) - 1 = lam * (1 - r) / (1 + lam * r) := by
      field_simp [h1lamr.ne']; ring
    have hsub2 : (1 + lam * r)⁻¹ - 1 = -(lam * r / (1 + lam * r)) := by
      field_simp [h1lamr.ne']; ring
    rw [hsub1] at hl1; rw [hsub2] at hl2
    have hmul1 := mul_le_mul_of_nonneg_left hl1 hr0.le
    have hmul2 := mul_le_mul_of_nonneg_left hl2 (sub_nonneg.mpr hr1)
    have hsum0 : r * (lam * (1 - r) / (1 + lam * r)) +
        (1 - r) * -(lam * r / (1 + lam * r)) = 0 := by ring
    linarith
  have hSc_cast : ((n - S.card : ℕ) : ℝ) = (n : ℝ) - (S.card : ℝ) :=
    Nat.cast_sub (le_trans (Finset.card_le_univ S) (by simp))
  have hweight_ge : (n : ℝ) * (γ * r + (1 - γ)) ≤ (S.card : ℝ) * r + ((n - S.card : ℕ) : ℝ) := by
    rw [hSc_cast]; have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1; nlinarith
  have hlog_pos : 0 ≤ Real.log (1 + lam) := Real.log_nonneg (by linarith)
  have hlog_sq := sub_sq_div_two_le_log_one_add hlam_pos.le
  clear_value lam S w
  have ht_pref : -t * ((n : ℝ) * (1 + c) * b) =
      (1 / 2 : ℝ) * (n : ℝ) * lam * (1 - lam) * (γ * r + (1 - γ)) := by
    rw [mul_assoc (n : ℝ), hthresh]; dsimp only [t, r]; field_simp [hβ.ne']
  have hexp_bound :
      -t * ((n : ℝ) * (1 + c) * b) +
        (-((S.card : ℝ) / 2) * Real.log (1 + lam * r) +
          -(((n - S.card : ℕ) : ℝ) / 2) * Real.log (1 + lam)) ≤
      -(1 / 8 : ℝ) * (n : ℝ) * (1 - γ) * lam ^ 2 := by
    rw [ht_pref]
    have hstep1 : -((S.card : ℝ) / 2) * Real.log (1 + lam * r) +
        -(((n - S.card : ℕ) : ℝ) / 2) * Real.log (1 + lam) ≤
        -(1 / 2 : ℝ) * (n : ℝ) * (γ * r + (1 - γ)) * Real.log (1 + lam) := by
      have h1 := mul_le_mul_of_nonneg_left hconc (div_nonneg (Nat.cast_nonneg S.card) zero_le_two)
      have h2 := mul_le_mul_of_nonneg_left hweight_ge
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hlog_pos)
      linarith
    have hfac_nn : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) * (γ * r + (1 - γ)) := by positivity
    have hdiff : lam * (1 - lam) - Real.log (1 + lam) ≤ -(lam ^ 2 / 2) := by
      linarith [hlog_sq, show lam * (1 - lam) = lam - lam ^ 2 by ring]
    have hstep2 := mul_le_mul_of_nonneg_left hdiff hfac_nn
    have hstep3 := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg hγ0.le hr0.le) : 1 - γ ≤ γ * r + (1 - γ))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hn_pos.le) (sq_nonneg lam))
    have hhalf : 0 ≤ (1 / 8 : ℝ) * (n : ℝ) * (1 - γ) * lam ^ 2 := by positivity
    ring_nf at hstep1 hstep2 hstep3 hhalf ⊢; linarith
  refine (Real.exp_le_exp.mpr hexp_bound).trans ?_
  linarith [Real.exp_nonneg (-(1 / 8 : ℝ) * (n : ℝ) * γ * lam ^ 2)]

/-! ### 6. Finite grid approximation via Pinsker's inequality (`lem:onade`) -/

private lemma grid1D_approx {a b c y : ℝ} (hab : a < b) (hc : 0 < c)
    (hbc : 1 ≤ (b - a) * c) (hy : y ∈ Set.Icc a b) :
    ∃ z ∈ (Finset.range (Nat.floor ((b - a) * c))).image
        (fun j : ℕ ↦ a + ((j + 1 : ℕ) : ℝ) * c⁻¹), |y - z| ≤ c⁻¹ := by
  let m : ℕ := Nat.floor ((b - a) * c)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hm_pos : 1 ≤ m := Nat.le_floor (by exact_mod_cast hbc)
  let j : ℕ := min (m - 1) (Nat.floor ((y - a) * c))
  have hj_lt : j < m := lt_of_le_of_lt (min_le_left _ _) (by omega)
  refine ⟨a + ((j + 1 : ℕ) : ℝ) * c⁻¹,
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, rfl⟩, ?_⟩
  rw [abs_le]
  rcases le_or_gt (Nat.floor ((y - a) * c)) (m - 1) with hle | hgt
  · have hj_eq : j = Nat.floor ((y - a) * c) := min_eq_right hle
    have hya_nn : 0 ≤ (y - a) * c := mul_nonneg (sub_nonneg.mpr hy.1) hc.le
    have hfl_le : (j : ℝ) ≤ (y - a) * c := by rw [hj_eq]; exact Nat.floor_le hya_nn
    have hlt_fl : (y - a) * c < ((j + 1 : ℕ) : ℝ) := by
      rw [hj_eq]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : a + (j : ℝ) * c⁻¹ ≤ y := by
      have := mul_le_mul_of_nonneg_right hfl_le (inv_nonneg.mpr hc.le)
      rw [mul_assoc, mul_inv_cancel₀ hc.ne', mul_one] at this; linarith
    have h2 : y ≤ a + ((j + 1 : ℕ) : ℝ) * c⁻¹ := by
      have := mul_le_mul_of_nonneg_right hlt_fl.le (inv_nonneg.mpr hc.le)
      rw [mul_assoc, mul_inv_cancel₀ hc.ne', mul_one] at this; linarith
    push_cast at h2 ⊢; constructor <;> linarith
  · have hj_eq : j = m - 1 := min_eq_left hgt.le
    have hj1 : j + 1 = m := by omega
    rw [hj1]
    have hm_le_ya : (m : ℝ) ≤ (y - a) * c :=
      (Nat.cast_le.mpr (by omega)).trans (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hy.1) hc.le))
    have h1 : a + (m : ℝ) * c⁻¹ ≤ y := by
      have := mul_le_mul_of_nonneg_right hm_le_ya (inv_nonneg.mpr hc.le)
      rw [mul_assoc, mul_inv_cancel₀ hc.ne', mul_one] at this; linarith
    have h2 : y ≤ a + (m : ℝ) * c⁻¹ + c⁻¹ := by
      have hfl_pos : 0 ≤ (b - a) * c := mul_nonneg hba.le hc.le
      have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((b - a) * c)).le
        (inv_nonneg.mpr hc.le)
      rw [mul_assoc, mul_inv_cancel₀ hc.ne', mul_one] at this; linarith [hy.2, hfl_pos]
    constructor <;> linarith

/-- Finite grid approximation for shifted heterogeneous Gaussian probabilities via Pinsker's
inequality (Lemma `lem:onade`). -/
theorem gaussian_grid_approx {n : ℕ} {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    (hbc : 1 ≤ (b - a) * c) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) :
    ∃ XDagger : Finset (Fin n → ℝ),
      XDagger.card = (Nat.floor ((b - a) * c)) ^ n ∧
      ∀ (D : Set (Fin n → ℝ)), MeasurableSet D →
      ∀ (xStar : Fin n → ℝ), (∀ i, xStar i ∈ Set.Icc a b) →
      ∃ xDag ∈ XDagger,
        |(heteroGaussian ρ).real {g | g + xStar ∈ D} -
          (heteroGaussian ρ).real {g | g + xDag ∈ D}| ≤ c⁻¹ * Real.sqrt (∑ i, 1 / (2 * ρ i)) := by
  let m : ℕ := Nat.floor ((b - a) * c)
  let grid1D : Finset ℝ := (Finset.range m).image (fun j : ℕ ↦ a + ((j + 1 : ℕ) : ℝ) * c⁻¹)
  have hgrid1D_card : grid1D.card = m := by
    rw [Finset.card_image_of_injective _ fun j₁ j₂ heq ↦
      Nat.succ.inj (Nat.cast_injective
        (mul_right_cancel₀ (inv_ne_zero hc.ne') (add_left_cancel heq)))]
    exact Finset.card_range m
  let XDagger : Finset (Fin n → ℝ) := Fintype.piFinset fun _ : Fin n ↦ grid1D
  refine ⟨XDagger, by simp [XDagger, Fintype.card_piFinset, hgrid1D_card, m], ?_⟩
  intro D hD xStar hxStar
  choose xDag hxDag_mem hxDag_dist using fun i : Fin n ↦ grid1D_approx hab hc hbc (hxStar i)
  refine ⟨xDag, Fintype.mem_piFinset.mpr hxDag_mem, ?_⟩
  have hshift_eq (x : Fin n → ℝ) :
      (heteroGaussian ρ).real {g | g + x ∈ D} =
        (Measure.pi fun i ↦ gaussianReal (x i) (ρ i).toNNReal).real D := by
    have hmap : (heteroGaussian ρ).map (fun g i ↦ g i + x i) =
        Measure.pi fun i ↦ gaussianReal (x i) (ρ i).toNNReal := by
      have h1 (i : Fin n) :
          gaussianReal (x i) (ρ i).toNNReal = (gaussianReal 0 (ρ i).toNNReal).map (· + x i) := by
        rw [gaussianReal_map_add_const, zero_add]
      have hsf (i : Fin n) :
          SigmaFinite ((gaussianReal 0 (ρ i).toNNReal).map (fun z ↦ z + x i)) := by
        rw [← h1 i]; infer_instance
      rw [heteroGaussian_def]; simp_rw [h1]
      exact Measure.pi_map_pi (μ := fun i ↦ gaussianReal 0 (ρ i).toNNReal)
        (f := fun i z ↦ z + x i) fun i ↦ (measurable_add_const (x i)).aemeasurable
    rw [show {g : Fin n → ℝ | g + x ∈ D} = (fun g i ↦ g i + x i) ⁻¹' D from rfl,
      ← map_measureReal_apply (by fun_prop) hD, hmap]
  rw [hshift_eq xStar, hshift_eq xDag]
  let μ₁ := Measure.pi fun i ↦ gaussianReal (xStar i) (ρ i).toNNReal
  let μ₂ := Measure.pi fun i ↦ gaussianReal (xDag i) (ρ i).toNNReal
  have hv : ∀ i : Fin n, (ρ i).toNNReal ≠ 0 := fun i ↦ (Real.toNNReal_pos.mpr (hρ i)).ne'
  have hkl_le : 2 * (μ₁.real D - μ₂.real D) ^ 2 ≤ (InformationTheory.klDiv μ₁ μ₂).toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (InformationTheory.klDiv_pi_gaussianReal_ne_top xStar xDag hv hv)]
    exact TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ₁) (ν := μ₂) hD
  rw [InformationTheory.toReal_klDiv_pi_gaussianReal xStar xDag hv hv] at hkl_le
  have hkl_simp :
      2⁻¹ * ∑ i : Fin n,
          (Real.log (((ρ i).toNNReal : ℝ) / ((ρ i).toNNReal : ℝ)) +
            (((ρ i).toNNReal : ℝ) + (xStar i - xDag i) ^ 2) / ((ρ i).toNNReal : ℝ) - 1) =
        ∑ i : Fin n, (xStar i - xDag i) ^ 2 / (2 * ρ i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Real.coe_toNNReal _ (hρ i).le, div_self (hρ i).ne', Real.log_one, zero_add]
    field_simp [(hρ i).ne']; ring
  rw [hkl_simp] at hkl_le
  have hsq_le : (μ₁.real D - μ₂.real D) ^ 2 ≤ (c⁻¹) ^ 2 * ∑ i, 1 / (2 * ρ i) := by
    have hsum_le : ∑ i : Fin n, (xStar i - xDag i) ^ 2 / (2 * ρ i) ≤
        (c⁻¹) ^ 2 * ∑ i, 1 / (2 * ρ i) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdiff_sq : (xStar i - xDag i) ^ 2 ≤ (c⁻¹) ^ 2 :=
        sq_le_sq.mpr (by simpa [abs_of_pos (inv_pos.mpr hc)] using hxDag_dist i)
      rw [mul_one_div]; exact div_le_div_of_nonneg_right hdiff_sq (mul_pos two_pos (hρ i)).le
    have hsum_nn : 0 ≤ ∑ i : Fin n, (xStar i - xDag i) ^ 2 / (2 * ρ i) :=
      Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (mul_pos two_pos (hρ i)).le
    nlinarith
  calc |μ₁.real D - μ₂.real D| = Real.sqrt ((μ₁.real D - μ₂.real D) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((c⁻¹) ^ 2 * ∑ i, 1 / (2 * ρ i)) := Real.sqrt_le_sqrt hsq_le
    _ = c⁻¹ * Real.sqrt (∑ i, 1 / (2 * ρ i)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc.le)]

/-! ### 7. Hoeffding's inequality without replacement (`lem:hoeffwo` & `cor:dcutting`) -/

private lemma avg_powersetCard_eq_avg_perm {α : Type*} [DecidableEq α]
    (A : Finset α) {β : ℕ} (hβA : β ≤ A.card) (g : Finset α → ℝ) :
    ((A.powersetCard β).card : ℝ)⁻¹ * ∑ B ∈ A.powersetCard β, g B =
      (Nat.factorial A.card : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin A.card),
        g (Finset.univ.image fun i : Fin β ↦ ((A.equivFin.symm) (σ (Fin.castLEEmb hβA i))).1) := by
  classical
  set N := A.card; set eA : Fin N ≃ A := A.equivFin.symm
  let Φ : Equiv.Perm (Fin N) → Finset α := fun σ ↦
    Finset.univ.image fun i : Fin β ↦ (eA (σ (Fin.castLEEmb hβA i))).1
  have hΦ_mem : ∀ σ, Φ σ ∈ A.powersetCard β := fun σ ↦ Finset.mem_powersetCard.mpr
    ⟨fun x hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (eA _).2,
     by rw [Finset.card_image_of_injective _ fun i₁ i₂ h ↦
       (Fin.castLEEmb hβA).injective (σ.injective (eA.injective (Subtype.ext h)))]; simp⟩
  have hfiber_card : ∀ B₁ ∈ A.powersetCard β, ∀ B₂ ∈ A.powersetCard β,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ Φ σ = B₁).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ Φ σ = B₂).card := by
    intro B₁ hB₁ B₂ hB₂; rcases Finset.mem_powersetCard.mp hB₁ with ⟨hB₁A, hB₁c⟩
    rcases Finset.mem_powersetCard.mp hB₂ with ⟨hB₂A, hB₂c⟩
    let S₁ : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ (eA k).1 ∈ B₁
    let S₂ : Finset (Fin N) := Finset.univ.filter fun k : Fin N ↦ (eA k).1 ∈ B₂
    have hSc (B : Finset α) (hBA : B ⊆ A) (hBc : B.card = β) :
        (Finset.univ.filter fun k : Fin N ↦ (eA k).1 ∈ B).card = β := by
      have himg : (Finset.univ.filter fun k : Fin N ↦ (eA k).1 ∈ B).image
          (fun k : Fin N ↦ (eA k).1) = B := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨k, hk, hkx⟩ ↦ hkx ▸ hk, fun hx ↦ ⟨eA.symm ⟨x, hBA hx⟩, by simp [hx], by simp⟩⟩
      rwa [← himg,
        Finset.card_image_of_injective _ fun k₁ k₂ h ↦ eA.injective (Subtype.ext h)] at hBc
    obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq S₁ S₂
      ((hSc B₁ hB₁A hB₁c).trans (hSc B₂ hB₂A hB₂c).symm)
    have hΦ_τ (σ : Equiv.Perm (Fin N)) : Φ (τ * σ) = B₂ ↔ Φ σ = B₁ := by
      have hiff (B : Finset α) (hBA : B ⊆ A) (hBc : B.card = β) (ω : Equiv.Perm (Fin N)) :
          Φ ω = B ↔ ∀ i : Fin β, (eA (ω (Fin.castLEEmb hβA i))).1 ∈ B := by
        refine ⟨fun h i ↦ h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i), fun h ↦
          Finset.eq_of_subset_of_card_le (fun x hx ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact h i)
            (by rw [hBc, Finset.card_image_of_injective _ fun i₁ i₂ h ↦
              (Fin.castLEEmb hβA).injective (ω.injective (eA.injective (Subtype.ext h)))]; simp)⟩
      rw [hiff B₂ hB₂A hB₂c (τ * σ), hiff B₁ hB₁A hB₁c σ]
      refine forall_congr' fun i ↦ ?_; simp only [Equiv.Perm.mul_apply]
      have hmem_S2 (k : Fin N) : (eA (τ k)).1 ∈ B₂ ↔ k ∈ S₁ := by
        have hiff2 : (eA (τ k)).1 ∈ B₂ ↔ τ k ∈ S₂ := by simp [S₂]
        rw [hiff2, ← hτ, Finset.mem_map]
        exact ⟨fun ⟨k', hk', h⟩ ↦ τ.injective h ▸ hk', fun hk ↦ ⟨k, hk, rfl⟩⟩
      rw [hmem_S2]; simp [S₁]
    refine Finset.card_bij (fun σ _ ↦ τ * σ)
      (fun σ hσ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; exact (hΦ_τ σ).mpr hσ)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun ω hω ↦ ⟨τ⁻¹ * ω, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        rw [← hΦ_τ (τ⁻¹ * ω), mul_inv_cancel_left]; exact hω, mul_inv_cancel_left τ ω⟩)
  obtain ⟨B₀, hB₀⟩ : (A.powersetCard β).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]; exact Nat.choose_pos hβA
  let c₀ := (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ Φ σ = B₀).card
  have hpart_univ : (A.powersetCard β).biUnion
      (fun B ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ Φ σ = B) = Finset.univ := by
    ext σ; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨Φ σ, hΦ_mem σ, rfl⟩
  have hdisj : Set.PairwiseDisjoint (A.powersetCard β : Set (Finset α))
      (fun B ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ Φ σ = B) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcount : ((A.powersetCard β).card : ℝ) * (c₀ : ℝ) = (Nat.factorial N : ℝ) := by
    have htotal : ∑ B ∈ A.powersetCard β,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ Φ σ = B).card = Nat.factorial N := by
      rw [← Finset.card_biUnion hdisj, hpart_univ, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
    have hsum_c0 : ∑ B ∈ A.powersetCard β,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ Φ σ = B).card =
          (A.powersetCard β).card * c₀ := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun B hB ↦ hfiber_card B hB B₀ hB₀
    exact_mod_cast hsum_c0.symm.trans htotal
  have hsum_eq : ∑ σ : Equiv.Perm (Fin N), g (Φ σ) = (c₀ : ℝ) * ∑ B ∈ A.powersetCard β, g B := by
    rw [← hpart_univ, Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
      Finset.sum_const, nsmul_eq_mul, hfiber_card B hB B₀ hB₀]
  rw [hsum_eq, ← hcount]
  have hcard_ne : ((A.powersetCard β).card : ℝ) ≠ 0 := by
    rw [Finset.card_powersetCard]; exact Nat.cast_ne_zero.mpr (Nat.choose_pos hβA).ne'
  have hfac_ne : (Nat.factorial N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hc0_ne : (c₀ : ℝ) ≠ 0 := fun h ↦ hfac_ne (by rw [h, mul_zero] at hcount; exact hcount.symm)
  field_simp [hcard_ne, hfac_ne, hc0_ne]

/-- Hoeffding's binary-KL and quadratic upper-tail inequalities for sampling without replacement
(Lemma `lem:hoeffwo`). -/
theorem hoeffding_without_replacement {α : Type*}
    (A : Finset α) {β : ℕ} (hβA : β < A.card)
    (p : α → ℝ) (hp : ∀ a ∈ A, p a ∈ Set.Icc (0 : ℝ) 1) {c : ℝ} (hc1 : 1 < c)
    (hμ_pos : 0 < (∑ a ∈ A, p a) / (A.card : ℝ))
    (hcμ : c * ((∑ a ∈ A, p a) / (A.card : ℝ)) < 1) :
    let μ := (∑ a ∈ A, p a) / (A.card : ℝ)
    (((A.powersetCard β).filter (fun B ↦ c * (β : ℝ) * μ ≤ ∑ a ∈ B, p a)).card : ℝ) /
        ((A.powersetCard β).card : ℝ) ≤
      Real.exp (-(β : ℝ) * InformationTheory.binaryKLDiv (c * μ) μ) ∧
    (((A.powersetCard β).filter (fun B ↦ c * (β : ℝ) * μ ≤ ∑ a ∈ B, p a)).card : ℝ) /
        ((A.powersetCard β).card : ℝ) ≤ Real.exp (-2 * (β : ℝ) * ((c - 1) * μ) ^ 2) := by
  classical
  intro μ
  have hN_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := zero_lt_one.trans hc1; have hcμ_pos : 0 < c * μ := mul_pos hc_pos hμ_pos
  have hμ_lt_cμ : μ < c * μ := lt_mul_of_one_lt_left hμ_pos hc1
  have hμ_lt1 : μ < 1 := hμ_lt_cμ.trans hcμ
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ_lt1; have h1cμ_pos : 0 < 1 - c * μ := sub_pos.mpr hcμ
  let t : ℝ := Real.log (c * (1 - μ) / (1 - c * μ))
  have hratio_gt1 : 1 < c * (1 - μ) / (1 - c * μ) := by rw [one_lt_div h1cμ_pos]; nlinarith
  have ht_pos : 0 < t := Real.log_pos hratio_gt1
  have hexp_t : Real.exp t = c * (1 - μ) / (1 - c * μ) :=
    Real.exp_log (zero_lt_one.trans hratio_gt1)
  have hcard_pos : (0 : ℝ) < ((A.powersetCard β).card : ℝ) := by
    rw [Finset.card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hβA.le)
  have hmarkov :
      (((A.powersetCard β).filter (fun B ↦ c * (β : ℝ) * μ ≤ ∑ a ∈ B, p a)).card : ℝ) /
          ((A.powersetCard β).card : ℝ) ≤
        Real.exp (-t * (c * (β : ℝ) * μ)) *
          (((A.powersetCard β).card : ℝ)⁻¹ *
            ∑ B ∈ A.powersetCard β, Real.exp (t * ∑ a ∈ B, p a)) := by
    have hsum_le :
        (((A.powersetCard β).filter (fun B ↦ c * (β : ℝ) * μ ≤ ∑ a ∈ B, p a)).card : ℝ) *
            Real.exp (t * (c * (β : ℝ) * μ)) ≤
          ∑ B ∈ A.powersetCard β, Real.exp (t * ∑ a ∈ B, p a) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun B hB ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Real.exp_nonneg _)
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hB).2 ht_pos.le)
    rw [div_eq_inv_mul, mul_left_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard_pos.le)
    have h1 : (((A.powersetCard β).filter (fun B ↦ c * (β : ℝ) * μ ≤ ∑ a ∈ B, p a)).card : ℝ) =
        (((A.powersetCard β).filter (fun B ↦ c * (β : ℝ) * μ ≤ ∑ a ∈ B, p a)).card : ℝ) *
          Real.exp (t * (c * (β : ℝ) * μ)) * Real.exp (-t * (c * (β : ℝ) * μ)) := by
      rw [mul_assoc (_ : ℝ) (Real.exp _) (Real.exp _), ← Real.exp_add, neg_mul,
        add_neg_cancel, Real.exp_zero, mul_one]
    rw [h1, mul_comm (Real.exp _)]; exact mul_le_mul_of_nonneg_right hsum_le (Real.exp_nonneg _)
  let N := A.card; let eA : Fin N ≃ A := A.equivFin.symm; let X : Fin N → ℝ := fun k ↦ p (eA k).1
  have hX_mem : ∀ k : Fin N, X k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ hp _ (eA k).2
  have hX_sum : ∑ k : Fin N, X k = (N : ℝ) * μ := by
    have heq : ∑ k : Fin N, X k = ∑ a ∈ A, p a := by
      rw [← Finset.sum_coe_sort A p]; exact Equiv.sum_comp eA (fun x : A ↦ p x.1)
    rw [heq]; dsimp [μ, N]; rw [mul_div_cancel₀ _ hN_pos.ne']
  have hmgf_hoeff :
      ((A.powersetCard β).card : ℝ)⁻¹ * ∑ B ∈ A.powersetCard β, Real.exp (t * ∑ a ∈ B, p a) ≤
        (1 + μ * (Real.exp t - 1)) ^ β := by
    rw [avg_powersetCard_eq_avg_perm A hβA.le (fun B ↦ Real.exp (t * ∑ a ∈ B, p a))]
    have hsum_img (σ : Equiv.Perm (Fin N)) :
        ∑ a ∈ Finset.univ.image (fun i : Fin β ↦ (eA (σ (Fin.castLEEmb hβA.le i))).1), p a =
          ∑ i : Fin β, X (σ (Fin.castLEEmb hβA.le i)) := by
      rw [Finset.sum_image]; intro i₁ _ i₂ _ heq
      exact (Fin.castLEEmb hβA.le).injective (σ.injective (eA.injective (Subtype.ext heq)))
    rw [show (fun σ : Equiv.Perm (Fin N) ↦
          Real.exp (t * ∑ a ∈ Finset.univ.image
            (fun i : Fin β ↦ (eA (σ (Fin.castLEEmb hβA.le i))).1), p a)) =
        fun σ : Equiv.Perm (Fin N) ↦
          Real.exp (t * ∑ i : Fin β, X (σ (Fin.castLEEmb hβA.le i))) from
      funext fun σ ↦ congrArg (fun s ↦ Real.exp (t * s)) (hsum_img σ)]
    have hlin : (fun y : ℝ ↦ Real.exp (t * y)) =
        Real.exp ∘ ((LinearMap.id (R := ℝ) (M := ℝ)).smulRight t) := by
      funext y; simp [mul_comm]
    have hconv : ConvexOn ℝ Set.univ (fun y : ℝ ↦ Real.exp (t * y)) := by
      rw [hlin]; exact convexOn_exp.comp_linearMap _
    refine (ProbabilityTheory.hoeffding_withoutReplacement_le_withReplacement_sum_castLE
      hconv hβA.le X (fun _ _ ↦ Set.mem_univ _)).trans ?_
    have hprod_sum : (∑ σ : Fin β → Fin N, Real.exp (t * ∑ i : Fin β, X (σ i))) =
        (∑ k : Fin N, Real.exp (t * X k)) ^ β := by
      simp_rw [Finset.mul_sum, Real.exp_sum]
      rw [← Fintype.prod_sum (fun (_ : Fin β) (k : Fin N) ↦ Real.exp (t * X k)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_sum, ← inv_pow, ← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ β
    have hchord : ∑ k : Fin N, Real.exp (t * X k) ≤
        (N : ℝ) + (∑ k : Fin N, X k) * (Real.exp t - 1) := by
      refine (Finset.sum_le_sum fun k _ ↦
        ProbabilityTheory.exp_mul_le_one_add_mul_exp_sub_one (hX_mem k) t).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.sum_mul]
    rw [hX_sum] at hchord
    calc (N : ℝ)⁻¹ * ∑ k : Fin N, Real.exp (t * X k)
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) + (N : ℝ) * μ * (Real.exp t - 1)) :=
          mul_le_mul_of_nonneg_left hchord (inv_nonneg.mpr hN_pos.le)
      _ = 1 + μ * (Real.exp t - 1) := by
          rw [mul_add, inv_mul_cancel₀ hN_pos.ne', ← mul_assoc, ← mul_assoc,
            inv_mul_cancel₀ hN_pos.ne', one_mul]
  have h1μt : 1 + μ * (Real.exp t - 1) = (1 - μ) / (1 - c * μ) := by
    rw [hexp_t, eq_div_iff h1cμ_pos.ne']
    have hcancel : μ * (c * (1 - μ) / (1 - c * μ) - 1) * (1 - c * μ) =
        μ * (c * (1 - μ) - (1 - c * μ)) := by field_simp [show 1 - μ * c ≠ 0 by linarith]
    linarith [hcancel, show (1 : ℝ) * (1 - c * μ) + μ * (c * (1 - μ) - (1 - c * μ)) = 1 - μ by ring]
  have hkl_bound :
      (((A.powersetCard β).filter (fun B ↦ c * (β : ℝ) * μ ≤ ∑ a ∈ B, p a)).card : ℝ) /
          ((A.powersetCard β).card : ℝ) ≤
        Real.exp (-(β : ℝ) * InformationTheory.binaryKLDiv (c * μ) μ) := by
    refine hmarkov.trans ((mul_le_mul_of_nonneg_left hmgf_hoeff (Real.exp_nonneg _)).trans_eq ?_)
    rw [h1μt, ← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos h1μ_pos h1cμ_pos),
      ← Real.exp_add]; congr 1
    have hlog_div1 : t = Real.log (c * μ / μ) - Real.log ((1 - c * μ) / (1 - μ)) := by
      have hrew : c * (1 - μ) / (1 - c * μ) = (c * μ / μ) / ((1 - c * μ) / (1 - μ)) := by
        rw [mul_div_cancel_right₀ c hμ_pos.ne', div_div_eq_mul_div, mul_comm]
      dsimp [t]; rw [hrew, Real.log_div (div_pos hcμ_pos hμ_pos).ne' (div_pos h1cμ_pos h1μ_pos).ne']
    rw [hlog_div1, show Real.log ((1 - μ) / (1 - c * μ)) = -Real.log ((1 - c * μ) / (1 - μ)) by
      rw [← Real.log_inv, inv_div], InformationTheory.binaryKLDiv_def]; ring
  refine ⟨hkl_bound, hkl_bound.trans (Real.exp_le_exp.mpr ?_)⟩
  let u₁ : unitInterval := ⟨c * μ, hcμ_pos.le, hcμ.le⟩
  let u₂ : unitInterval := ⟨μ, hμ_pos.le, hμ_lt1.le⟩
  have hpinsker := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL u₁ u₂
  rw [InformationTheory.binaryKL_of_pos_of_lt_one u₁ hμ_pos hμ_lt1,
    ← InformationTheory.binaryKLDiv_def,
    ENNReal.ofReal_le_ofReal_iff
      (InformationTheory.binaryKLDiv_nonneg ⟨hcμ_pos.le, hcμ.le⟩ ⟨hμ_pos, hμ_lt1⟩)] at hpinsker
  rw [show (c - 1) * μ = c * μ - μ by ring]; nlinarith

/-- Sharpened without-replacement tail bound when all weights are bounded by `η < 1`
(Corollary `cor:dcutting`). -/
theorem hoeffding_without_replacement_bounded {α : Type*}
    (A : Finset α) {β : ℕ} (hβA : β < A.card)
    (p : α → ℝ) (hp0 : ∀ a ∈ A, 0 ≤ p a) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hpη : ∀ a ∈ A, p a ≤ η) {c : ℝ} (hc1 : 1 < c)
    (hμ_pos : 0 < (∑ a ∈ A, p a) / (A.card : ℝ))
    (hcμ : c * ((∑ a ∈ A, p a) / (A.card : ℝ)) < η) :
    let μ := (∑ a ∈ A, p a) / (A.card : ℝ)
    (((A.powersetCard β).filter (fun B ↦ c * (β : ℝ) * μ ≤ ∑ a ∈ B, p a)).card : ℝ) /
        ((A.powersetCard β).card : ℝ) ≤
      Real.exp (-(β : ℝ) * InformationTheory.binaryKLDiv (c * μ / η) (μ / η)) ∧
    (((A.powersetCard β).filter (fun B ↦ c * (β : ℝ) * μ ≤ ∑ a ∈ B, p a)).card : ℝ) /
        ((A.powersetCard β).card : ℝ) ≤
      Real.exp (-(c * (β : ℝ) * μ / η) * (Real.log c - 1 / 2 - 1 / (2 * (1 - c * μ / η)))) := by
  classical
  intro μ
  let p' : α → ℝ := fun a ↦ p a / η
  have hp' : ∀ a ∈ A, p' a ∈ Set.Icc (0 : ℝ) 1 := fun a ha ↦
    ⟨div_nonneg (hp0 a ha) hη0.le, (div_le_one hη0).mpr (hpη a ha)⟩
  have hμ'_eq : (∑ a ∈ A, p' a) / (A.card : ℝ) = μ / η := by
    dsimp [p', μ]; rw [← Finset.sum_div, div_right_comm]
  have hμ'_pos : 0 < (∑ a ∈ A, p' a) / (A.card : ℝ) := by rw [hμ'_eq]; exact div_pos hμ_pos hη0
  have hcμ' : c * ((∑ a ∈ A, p' a) / (A.card : ℝ)) < 1 := by
    rw [hμ'_eq, ← mul_div_assoc, div_lt_one hη0]; exact hcμ
  have hflt_eq : (A.powersetCard β).filter (fun B ↦ c * (β : ℝ) * μ ≤ ∑ a ∈ B, p a) =
      (A.powersetCard β).filter (fun B ↦ c * (β : ℝ) * (μ / η) ≤ ∑ a ∈ B, p' a) := by
    ext B; simp only [Finset.mem_filter, p', ← Finset.sum_div, ← mul_div_assoc]
    exact and_congr_right fun _ ↦ (div_le_div_iff_of_pos_right hη0).symm
  have h1 : (((A.powersetCard β).filter (fun B ↦ c * (β : ℝ) * μ ≤ ∑ a ∈ B, p a)).card : ℝ) /
      ((A.powersetCard β).card : ℝ) ≤
      Real.exp (-(β : ℝ) * InformationTheory.binaryKLDiv (c * μ / η) (μ / η)) := by
    have h1' := (hoeffding_without_replacement A hβA p' hp' hc1 hμ'_pos hcμ').1
    rw [hμ'_eq, ← hflt_eq, ← mul_div_assoc c μ η] at h1'; exact h1'
  refine ⟨h1, h1.trans (Real.exp_le_exp.mpr ?_)⟩
  let x : ℝ := c * μ / η; let y : ℝ := μ / η
  have hc_pos : 0 < c := zero_lt_one.trans hc1; have hy_pos : 0 < y := div_pos hμ_pos hη0
  have hx_pos : 0 < x := div_pos (mul_pos hc_pos hμ_pos) hη0
  have hx_lt1 : x < 1 := (div_lt_one hη0).mpr hcμ
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt1
  have hy_lt_x : y < x := div_lt_div_of_pos_right (lt_mul_of_one_lt_left hμ_pos hc1) hη0
  have h1y_pos : 0 < 1 - y := by linarith
  have hxy_div : x / y = c := by
    dsimp [x, y]; rw [div_div_div_cancel_right₀ hη0.ne', mul_div_cancel_right₀ c hμ_pos.ne']
  have hlog1 : Real.log (1 - x) ≤ Real.log ((1 - x) / (1 - y)) :=
    Real.log_le_log h1x_pos ((le_div_iff₀ h1y_pos).mpr (by nlinarith))
  have hlog2 : -x ≤ (1 - x) * Real.log (1 - x) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos); rw [Real.log_inv] at hinv
    have : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1x_pos.ne']; ring
    have hle : -(x / (1 - x)) ≤ Real.log (1 - x) := by linarith
    have := mul_le_mul_of_nonneg_left hle h1x_pos.le
    rw [mul_neg, mul_div_cancel₀ _ h1x_pos.ne'] at this; exact this
  have hkl_ge :
      x * (Real.log c - 1 / 2 - 1 / (2 * (1 - x))) ≤ InformationTheory.binaryKLDiv x y := by
    rw [InformationTheory.binaryKLDiv_def, hxy_div]
    have hrem : 0 ≤ x ^ 2 / (2 * (1 - x)) := div_nonneg (sq_nonneg x) (by linarith)
    have hlog1' := mul_le_mul_of_nonneg_left hlog1 h1x_pos.le
    rw [show x * (Real.log c - 1 / 2 - 1 / (2 * (1 - x))) =
      x * Real.log c - x - x ^ 2 / (2 * (1 - x)) by field_simp [h1x_pos.ne']; ring]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left hkl_ge (Nat.cast_nonneg β)
  have hmul' : (β : ℝ) * (x * (Real.log c - 1 / 2 - 1 / (2 * (1 - x)))) =
      (c * (β : ℝ) * μ / η) * (Real.log c - 1 / 2 - 1 / (2 * (1 - c * μ / η))) := by
    dsimp [x]; ring
  dsimp [x, y] at hmul; linarith
end Papers.arxiv_2111_06386
end
