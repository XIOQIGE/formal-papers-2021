/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyi Zhang, Efstathios Paparoditis,
   Dimitris N. Politis, "Simultaneous statistical inference for second order parameters of time
   series under weak conditions", arXiv:2110.14067, https://arxiv.org/abs/2110.14067, DOI:
   https://doi.org/10.1214/24-aos2439. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2110_14067.ExponentConditions
public import Papers.arxiv_2110_14067.MediumRangeDependence
public import Papers.arxiv_2110_14067.OrderInProbability

import PaperLib.Probability.GaussianTail.MaxComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# High-Dimensional Gaussian Approximation for Quadratic Linear Combinations

Establishes Theorem 1 (`\label{lemma.Gaussian}`) of `arXiv:2110.14067` — uniform Kolmogorov-distance
Gaussian approximation for maxima of simultaneous centered quadratic linear combinations of
non-stationary short-range dependent time series — together with a reusable Slutsky perturbation
lemma for Kolmogorov distances of finite maxima under Gaussian anti-concentration.

## Main declarations

* `Papers.«arxiv-2110.14067».tendsto_sSup_kolmogorov_sup'_abs_of_isBigOProb_sub`,
  `Papers.«arxiv-2110.14067».tendsto_sSup_kolmogorov_sup'_abs_hasLaw_of_isBigOProb_sub`:
  transfers Gaussian approximation across an $O_p(T^{-\eta})$ perturbation ($\gamma < \eta$).
* `Papers.«arxiv-2110.14067».gaussian_approx_of_isMediumRangeDependent`: Gaussian approximation for
  normalized partial sums of $(m / 2, \alpha - 1, \alpha \mathcal{B})$-MRD causal arrays.
* `Papers.«arxiv-2110.14067».gaussian_approx_quadraticLinearComb`,
  `Papers.«arxiv-2110.14067».gaussian_approx_quadraticLinearComb_hasLaw`: Theorem 1
  (`\label{lemma.Gaussian}`) in canonical Gaussian measure and `HasLaw` forms.

## Source correspondence

* Theorem 1 (`\label{lemma.Gaussian}`, `Arxiv.tex:333-363`, proof `Arxiv.tex:1335-1504`).
* Uniform Kolmogorov perturbation step (`Arxiv.tex:1628-1643`, `1691-1704`, `1759-1770`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_14067

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

private abbrev supAbs {κ : Type*} [Fintype κ] [Nonempty κ] (y : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ |y k|

private abbrev ESpace (κ : Type*) := EuclideanSpace ℝ κ
private abbrev pOf (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q
private abbrev gBump : ℝ := smoothMaxBumpDerivBound

/-! ### Part 1: Uniform Kolmogorov Perturbation Lemma for Finite Maxima -/

section SlutskyMaxKolmogorov

private lemma bddAbove_range_abs_measureReal_sub {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] (A : ℝ → Set α) (B : ℝ → Set β) :
    BddAbove (Set.range fun x : ℝ ↦ |μ₁.real (A x) - μ₂.real (B x)|) := by
  refine ⟨1, ?_⟩; rintro _ ⟨x, rfl⟩
  have h1 : μ₁.real (A x) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  have h2 : μ₂.real (B x) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  exact abs_sub_le_iff.mpr ⟨by linarith [@measureReal_nonneg _ _ μ₂ (B x)],
    by linarith [@measureReal_nonneg _ _ μ₁ (A x)]⟩

private lemma sSup_range_abs_nonneg {f : ℝ → ℝ} : 0 ≤ sSup (Set.range fun x : ℝ ↦ |f x|) :=
  Real.sSup_nonneg fun _ ⟨x, hx⟩ ↦ hx ▸ abs_nonneg (f x)

private lemma tendsto_zero_of_eventually_lt_nonneg {f : ℕ → ℝ} (hf : ∀ T, 0 ≤ f T)
    (h : ∀ ε > 0, ∀ᶠ T in atTop, f T < ε) : Tendsto f atTop (𝓝 0) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦ Filter.eventually_atTop.mp <|
    (h ε hε).mono fun T hT ↦ by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hf T)]

private lemma tendsto_log_rpow_mul_rpow_neg {r s : ℝ} (hs : 0 < s) :
    Tendsto (fun T : ℕ ↦ (Real.log (T : ℝ)) ^ r * (T : ℝ) ^ (-s)) atTop (𝓝 0) := by
  refine ((isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).congr' ((eventually_gt_atTop 0).mono fun T _ ↦ ?_)
  dsimp only [Function.comp_def]; rw [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg T)]

private lemma tendsto_const_mul_rpow_neg {C r : ℝ} (hr : r < 0) :
    Tendsto (fun T : ℕ ↦ C * (T : ℝ) ^ r) atTop (𝓝 0) := by
  simpa only [Real.rpow_zero, one_mul, neg_neg, mul_zero] using
    (tendsto_log_rpow_mul_rpow_neg (r := 0) (neg_pos.mpr hr)).const_mul C

private lemma tendsto_one_add_log_sq_mul_rpow_neg {C s : ℝ} (hs : 0 < s) :
    Tendsto (fun T : ℕ ↦ C * ((1 + Real.log (T : ℝ)) ^ 2 * (T : ℝ) ^ (-s))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero, one_mul] using tendsto_log_rpow_mul_rpow_neg (r := 0) hs
  have h1 : Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) * (T : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_rpow_mul_rpow_neg (r := 1) hs
  have h2 : Tendsto (fun T : ℕ ↦ (Real.log (T : ℝ)) ^ 2 * (T : ℝ) ^ (-s)) atTop (𝓝 0) := by
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      tendsto_log_rpow_mul_rpow_neg (r := 2) hs
  have hsum := ((h0.add (h1.const_mul 2)).add h2).const_mul C
  simp only [mul_zero, add_zero] at hsum; exact hsum.congr fun _ ↦ by ring

private lemma sqrt_le_one_add_of_le {x b : ℝ} (hb : 0 ≤ b) (hx : x ≤ b) : Real.sqrt x ≤ 1 + b := by
  rcases le_total x 0 with h0 | h0
  · rw [Real.sqrt_eq_zero'.mpr h0]; positivity
  · rw [Real.sqrt_le_left (by positivity)]; nlinarith

private lemma tendsto_antiConc_bound {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, Nonempty (ι T)]
    {γ αp η CL Cp : ℝ} (hγ : 0 ≤ γ) (hαp : 0 ≤ αp) (hγη : γ < η) (hCL : 0 ≤ CL) (hCp : 0 ≤ Cp)
    (hcard : ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    {L δ : ℕ → ℝ} (hL : ∀ᶠ T : ℕ in atTop, 1 < L T ∧ L T ≤ (CL + 3) * (T : ℝ) ^ γ)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hδ : ∀ᶠ T : ℕ in atTop, C₁ * (T : ℝ) ^ (-η) ≤ δ T ∧
      δ T ≤ C₂ * (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (-η)) :
    Tendsto (fun T ↦ L T * δ T * (1 + Real.sqrt (Real.log (Fintype.card (ι T))) +
      Real.sqrt |Real.log (δ T)| + Real.sqrt (Real.log (L T)))) atTop (𝓝 0) := by
  have hδ_lim : Tendsto (fun T : ℕ ↦ C₂ * (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (-η)) atTop (𝓝 0) :=
    squeeze_zero' (eventually_ge_atTop 1 |>.mono fun T hT1 ↦ mul_nonneg (mul_nonneg hC₂.le
        (by linarith [Real.log_nonneg (by exact_mod_cast hT1 : (1 : ℝ) ≤ T)])) (by positivity))
      (eventually_ge_atTop 1 |>.mono fun T hT1 ↦ by
        have hlg : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT1)
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by nlinarith : 1 + Real.log (T : ℝ) ≤ (1 + Real.log (T : ℝ)) ^ 2) hC₂.le)
          (by positivity)).trans_eq (by ring))
      (tendsto_one_add_log_sq_mul_rpow_neg (C := C₂) (lt_of_le_of_lt hγ hγη))
  set K₀ : ℝ := 4 + |Real.log (Cp + 1)| + |Real.log C₁| + |Real.log (CL + 3)| + αp + η + γ
  refine squeeze_zero' ?_ ?_
    (tendsto_one_add_log_sq_mul_rpow_neg (C := (CL + 3) * C₂ * K₀) (sub_pos.mpr hγη))
  · filter_upwards [eventually_ge_atTop 1, hL, hδ] with T hT1 ⟨hL1, _⟩ ⟨hδ1, _⟩
    have hδ_pos : 0 < δ T :=
      (mul_pos hC₁ (Real.rpow_pos_of_pos (by exact_mod_cast hT1) _)).trans_le hδ1
    positivity
  · filter_upwards [eventually_ge_atTop 2, hcard, hL, hδ,
      hδ_lim.eventually (gt_mem_nhds one_pos)] with T hT2 hcardT ⟨hL1, hL_le⟩ ⟨hδ_lo, hδ_hi⟩ hδ_lt1
    have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
    have hlgT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
    have hlo_pos : 0 < C₁ * (T : ℝ) ^ (-η) := mul_pos hC₁ (Real.rpow_pos_of_pos hT_pos _)
    have hLδ : L T * δ T ≤ (CL + 3) * C₂ * (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (-(η - γ)) := by
      refine (mul_le_mul hL_le hδ_hi (hlo_pos.le.trans hδ_lo) (by positivity)).trans_eq ?_
      rw [show ((CL + 3) * (T : ℝ) ^ γ) * (C₂ * (1 + Real.log (T : ℝ)) * (T : ℝ) ^ (-η)) =
        (CL + 3) * C₂ * (1 + Real.log (T : ℝ)) * ((T : ℝ) ^ γ * (T : ℝ) ^ (-η)) by ring,
        ← Real.rpow_add hT_pos]; congr 2; ring
    have hlog {u A r : ℝ} (hu : 0 < u) (hA : 0 < A) (hr : 0 ≤ r) (hle : u ≤ A * (T : ℝ) ^ r) :
        Real.sqrt (Real.log u) ≤ 1 + (|Real.log A| + r * Real.log (T : ℝ)) := by
      have hlg := Real.log_le_log hu hle
      rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hT_pos _).ne', Real.log_rpow hT_pos] at hlg
      exact sqrt_le_one_add_of_le (by positivity) (by linarith [le_abs_self (Real.log A)])
    have h1 := hlog (Nat.cast_pos.mpr Fintype.card_pos) (by positivity) hαp
      (hcardT.trans (mul_le_mul_of_nonneg_right (by linarith : Cp ≤ Cp + 1) (by positivity)))
    have h2 : Real.sqrt |Real.log (δ T)| ≤ 1 + (|Real.log C₁| + η * Real.log (T : ℝ)) := by
      have hlg := Real.log_le_log hlo_pos hδ_lo
      rw [Real.log_mul hC₁.ne' (Real.rpow_pos_of_pos hT_pos _).ne', Real.log_rpow hT_pos] at hlg
      have hη : 0 ≤ η := hγ.trans hγη.le
      refine sqrt_le_one_add_of_le (by positivity) ?_
      rw [abs_of_nonpos (Real.log_nonpos (hlo_pos.le.trans hδ_lo) (hδ_hi.trans hδ_lt1.le))]
      linarith [neg_le_abs (Real.log C₁)]
    have h3 := hlog (zero_lt_one.trans hL1) (by positivity) hγ hL_le
    have hsum : 1 + Real.sqrt (Real.log (Fintype.card (ι T))) + Real.sqrt |Real.log (δ T)| +
        Real.sqrt (Real.log (L T)) ≤ K₀ * (1 + Real.log (T : ℝ)) := by
      dsimp only [K₀]; nlinarith [abs_nonneg (Real.log (Cp + 1)), abs_nonneg (Real.log C₁),
        abs_nonneg (Real.log (CL + 3))]
    exact (mul_le_mul hLδ hsum (by positivity) (by positivity)).trans_eq (by ring)

private lemma tendsto_sSup_kolmogorov_hasLaw_congr
    {Ω Ω' : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] [∀ T, MeasurableSpace (Ω' T)]
    (P : ∀ T, Measure (Ω T)) (P' : ∀ T, Measure (Ω' T))
    {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, DecidableEq (ι T)] [∀ T, Nonempty (ι T)]
    {U : ∀ T, Ω T → ι T → ℝ} {ξ : ∀ T, Ω' T → ESpace (ι T)} {S : ∀ T, Matrix (ι T) (ι T) ℝ}
    (h : Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(P T).real {ω | supAbs (U T ω) ≤ x} -
        (multivariateGaussian 0 (S T)).real {y | supAbs y ≤ x}|)) atTop (𝓝 0))
    (hξ : ∀ᶠ T in atTop, HasLaw (ξ T) (multivariateGaussian 0 (S T)) (P' T)) :
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(P T).real {ω | supAbs (U T ω) ≤ x} -
        (P' T).real {ω' | supAbs (ξ T ω') ≤ x}|)) atTop (𝓝 0) := by
  refine h.congr' (hξ.mono fun T hξT ↦ ?_)
  have hm (x : ℝ) : MeasurableSet {y : ESpace (ι T) | supAbs y ≤ x} :=
    measurableSet_le (Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs).measurable measurable_const
  dsimp only; simp_rw [hξT.measureReal_eq (hm _)]

/-- **Slutsky / perturbation lemma for uniform Kolmogorov distance of finite maxima.** -/
theorem tendsto_sSup_kolmogorov_sup'_abs_of_isBigOProb_sub
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    (P : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (P T)]
    {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, DecidableEq (ι T)] [∀ T, Nonempty (ι T)]
    {U V : ∀ T, Ω T → ι T → ℝ} {S : ∀ T, Matrix (ι T) (ι T) ℝ}
    {c γ αp η : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (hαp : 0 ≤ αp) (hγη : γ < η)
    (hS : ∀ᶠ T in atTop, (S T).PosSemidef)
    (hdiag_lo : ∀ᶠ T in atTop, ∀ k : ι T, c ≤ Real.sqrt (S T k k))
    (hdiag_hi : ∃ CL ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T, Real.sqrt (S T k k) ≤ CL * (T : ℝ) ^ γ)
    (hcard : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    (hV_gauss : Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(P T).real {ω | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |V T ω k|) ≤ x} -
        (multivariateGaussian 0 (S T)).real
          {y | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |y k|) ≤ x}|))
      atTop (𝓝 0))
    (hdiff : IsBigOProb P
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ |U T ω k - V T ω k|)
      (fun T ↦ (T : ℝ) ^ (-η))) :
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(P T).real {ω | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |U T ω k|) ≤ x} -
        (multivariateGaussian 0 (S T)).real
          {y | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |y k|) ≤ x}|))
      atTop (𝓝 0) := by
  obtain ⟨CL, hCL, hCL_ev⟩ := hdiag_hi; obtain ⟨Cp, hCp, hCp_ev⟩ := hcard
  obtain ⟨Cac, _, hCac⟩ := ProbabilityTheory.exists_gaussian_max_abs_antiConcentration hc
  refine tendsto_zero_of_eventually_lt_nonneg (fun _ ↦ sSup_range_abs_nonneg) fun ε hε ↦ ?_
  set ξ : ℝ := ε / 5; have hξ : 0 < ξ := by positivity
  obtain ⟨Cξ, hCξ, hdiff_ev⟩ := (isBigOProb_iff.mp hdiff) ξ hξ
  let δ : ℕ → ℝ := fun T ↦ Cξ * (T : ℝ) ^ (-η)
  let L : ℕ → ℝ := fun T ↦ max 2 ((CL + 1) * (T : ℝ) ^ γ)
  have hanti_lim : Tendsto (fun T ↦ Cac * (L T * δ T *
      (1 + Real.sqrt (Real.log (Fintype.card (ι T))) +
        Real.sqrt |Real.log (δ T)| + Real.sqrt (Real.log (L T))))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_antiConc_bound hγ hαp hγη hCL hCp hCp_ev
      (eventually_ge_atTop 1 |>.mono fun T hT1 ↦ ⟨lt_of_lt_of_le one_lt_two (le_max_left _ _), by
        have : (1 : ℝ) ≤ (T : ℝ) ^ γ := Real.one_le_rpow (by exact_mod_cast hT1) hγ
        exact max_le (by nlinarith) (by nlinarith)⟩)
      hCξ hCξ (eventually_ge_atTop 1 |>.mono fun T hT1 ↦ ⟨le_rfl,
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCξ.le
          (by linarith [Real.log_nonneg (by exact_mod_cast hT1 : (1 : ℝ) ≤ T)]))
          (by positivity)⟩)).const_mul Cac
  filter_upwards [eventually_ge_atTop 1, hS, hdiag_lo, hCL_ev, hdiff_ev,
    hV_gauss.eventually (gt_mem_nhds hξ), hanti_lim.eventually (gt_mem_nhds hξ)] with
    T hT1 hST hlo hhi hdiffT hDVT hantiT
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  have hδ_pos : 0 < δ T := mul_pos hCξ (Real.rpow_pos_of_pos hT_pos _)
  have hL_gt1 : 1 < L T := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hdiagT : ∀ k : ι T, c ≤ Real.sqrt (S T k k) ∧ Real.sqrt (S T k k) ≤ L T := fun k ↦
    ⟨hlo k, (hhi k).trans ((mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg hT_pos.le _)).trans (le_max_right _ _))⟩
  have hanti_bd : Cac * L T * δ T * (1 + Real.sqrt (Real.log (Fintype.card (ι T))) +
      Real.sqrt |Real.log (δ T)| + Real.sqrt (Real.log (L T))) < ξ := by
    simpa only [mul_assoc] using hantiT
  let Egood : Set (Ω T) := {ω | supAbs (fun k ↦ U T ω k - V T ω k) ≤ δ T}
  have hEcompl : (P T).real Egoodᶜ ≤ ξ := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono fun ω hω ↦ ?_).trans
      hdiffT)).trans_eq (ENNReal.toReal_ofReal hξ.le)
    have hlt : δ T < supAbs fun k ↦ U T ω k - V T ω k := not_le.mp hω
    change Cξ * |(T : ℝ) ^ (-η)| < |supAbs fun k ↦ U T ω k - V T ω k|
    rwa [abs_of_pos (Real.rpow_pos_of_pos hT_pos (-η)), abs_of_pos (hδ_pos.trans hlt)]
  have hshift (A B : Ω T → ι T → ℝ) (r : ℝ)
      (hAB : ∀ ω ∈ Egood, ∀ k, |B ω k| - |A ω k| ≤ δ T) :
      (P T).real {ω | supAbs (A ω) ≤ r} ≤ (P T).real {ω | supAbs (B ω) ≤ r + δ T} + ξ := by
    have hsub : {ω | supAbs (A ω) ≤ r} ⊆ {ω | supAbs (B ω) ≤ r + δ T} ∪ Egoodᶜ := fun ω hω ↦ by
      by_cases hg : ω ∈ Egood
      · exact Or.inl (show supAbs (B ω) ≤ r + δ T from Finset.sup'_le _ _ fun k hk ↦ by
          linarith [(Finset.le_sup' (fun j ↦ |A ω j|) hk).trans hω, hAB ω hg k])
      · exact Or.inr hg
    linarith [(measureReal_mono (μ := P T) hsub).trans (measureReal_union_le _ _), hEcompl]
  have hVBdd := bddAbove_range_abs_measureReal_sub (P T) (multivariateGaussian 0 (S T))
    (fun r ↦ {ω | supAbs (V T ω) ≤ r}) (fun r ↦ {y | supAbs y ≤ r})
  refine lt_of_le_of_lt (csSup_le (Set.range_nonempty _) ?_) (show 3 * ξ < ε by dsimp [ξ]; linarith)
  rintro _ ⟨x, rfl⟩
  have hP_hi := hshift (U T) (V T) x fun ω hg k ↦ by
    linarith [(Finset.le_sup' (fun j ↦ |U T ω j - V T ω j|) (Finset.mem_univ k)).trans hg,
      abs_sub_abs_le_abs_sub (V T ω k) (U T ω k), abs_sub_comm (U T ω k) (V T ω k)]
  have hP_lo := hshift (V T) (U T) (x - δ T) fun ω hg k ↦ by
    linarith [(Finset.le_sup' (fun j ↦ |U T ω j - V T ω j|) (Finset.mem_univ k)).trans hg,
      abs_sub_abs_le_abs_sub (U T ω k) (V T ω k)]
  rw [sub_add_cancel] at hP_lo
  have hV_hi := (le_csSup hVBdd ⟨x + δ T, rfl⟩).trans hDVT.le
  have hV_lo := (le_csSup hVBdd ⟨x - δ T, rfl⟩).trans hDVT.le
  have hG_hi := (hCac hST hL_gt1 hdiagT hδ_pos x).trans hanti_bd.le
  have hG_lo := (hCac hST hL_gt1 hdiagT hδ_pos (x - δ T)).trans hanti_bd.le
  rw [sub_add_cancel] at hG_lo
  exact abs_sub_le_iff.mpr ⟨by linarith [(abs_sub_le_iff.mp hV_hi).1, (abs_sub_le_iff.mp hG_hi).1],
    by linarith [(abs_sub_le_iff.mp hV_lo).2, (abs_sub_le_iff.mp hG_lo).1]⟩

/-- `HasLaw` companion to `tendsto_sSup_kolmogorov_sup'_abs_of_isBigOProb_sub`. -/
theorem tendsto_sSup_kolmogorov_sup'_abs_hasLaw_of_isBigOProb_sub
    {Ω Ω' : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] [∀ T, MeasurableSpace (Ω' T)]
    (P : ∀ T, Measure (Ω T)) [∀ T, IsProbabilityMeasure (P T)] (P' : ∀ T, Measure (Ω' T))
    {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, DecidableEq (ι T)] [∀ T, Nonempty (ι T)]
    {U V : ∀ T, Ω T → ι T → ℝ} {ξ : ∀ T, Ω' T → EuclideanSpace ℝ (ι T)}
    {S : ∀ T, Matrix (ι T) (ι T) ℝ}
    {c γ αp η : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (hαp : 0 ≤ αp) (hγη : γ < η)
    (hS : ∀ᶠ T in atTop, (S T).PosSemidef)
    (hξ : ∀ᶠ T in atTop, HasLaw (ξ T) (multivariateGaussian 0 (S T)) (P' T))
    (hdiag_lo : ∀ᶠ T in atTop, ∀ k : ι T, c ≤ Real.sqrt (S T k k))
    (hdiag_hi : ∃ CL ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T, Real.sqrt (S T k k) ≤ CL * (T : ℝ) ^ γ)
    (hcard : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    (hV_gauss : Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(P T).real {ω | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |V T ω k|) ≤ x} -
        (multivariateGaussian 0 (S T)).real
          {y | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |y k|) ≤ x}|))
      atTop (𝓝 0))
    (hdiff : IsBigOProb P
      (fun T ω ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ |U T ω k - V T ω k|)
      (fun T ↦ (T : ℝ) ^ (-η))) :
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(P T).real {ω | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |U T ω k|) ≤ x} -
        (P' T).real {ω' | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |ξ T ω' k|) ≤ x}|))
      atTop (𝓝 0) :=
  tendsto_sSup_kolmogorov_hasLaw_congr P P'
    (tendsto_sSup_kolmogorov_sup'_abs_of_isBigOProb_sub P hc hγ hαp hγη hS hdiag_lo hdiag_hi
      hcard hV_gauss hdiff) hξ

end SlutskyMaxKolmogorov

/-! ### Part 2: Big-Block / Small-Block Decomposition and Product-Measure Lindeberg Bound -/

section BlockDecompositionAndLindeberg

private def numBlocks (s l T : ℕ) : ℕ := (T + (s + l) - 1) / (s + l)
private def bigBlock (s l T : ℕ) (j : Fin (numBlocks s l T)) : Finset ℤ :=
  Finset.Icc ((j.1 * (s + l) + 1 : ℕ) : ℤ) ((min (j.1 * (s + l) + l) T : ℕ) : ℤ)
private def bigUnion (s l T : ℕ) : Finset ℤ := Finset.univ.biUnion (bigBlock s l T)
private def smallUnion (s l T : ℕ) : Finset ℤ := Finset.Icc (1 : ℤ) (T : ℤ) \ bigUnion s l T

private lemma pairwiseDisjoint_bigBlock {s l T : ℕ} :
    ((Finset.univ : Finset (Fin (numBlocks s l T))) : Set (Fin (numBlocks s l T))).PairwiseDisjoint
      (bigBlock s l T) := by
  intro j₁ _ j₂ _ hne; change Disjoint (bigBlock s l T j₁) (bigBlock s l T j₂)
  have hlt_disj {a b : Fin (numBlocks s l T)} (h : a.1 < b.1) :
      Disjoint (bigBlock s l T a) (bigBlock s l T b) := by
    rw [Finset.disjoint_left]; intro i ha hb; simp only [bigBlock, Finset.mem_Icc] at ha hb
    have : a.1 * (s + l) + l < b.1 * (s + l) + 1 := by linarith [Nat.mul_le_mul_right (s + l) h]
    have := Nat.min_le_left (a.1 * (s + l) + l) T; omega
  exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim hlt_disj fun h ↦ (hlt_disj h).symm

private lemma bigUnion_subset_Icc {s l T : ℕ} : bigUnion s l T ⊆ Finset.Icc (1 : ℤ) (T : ℤ) := by
  intro i hi
  simp only [bigUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, bigBlock, Finset.mem_Icc]
    at hi ⊢
  obtain ⟨j, _, _⟩ := hi; have := Nat.min_le_right (j.1 * (s + l) + l) T; omega

private lemma sum_smallUnion_add_sum_bigBlock {α : Type*} [AddCommMonoid α] (s l T : ℕ)
    (f : ℤ → α) :
    ∑ i ∈ smallUnion s l T, f i + ∑ j : Fin (numBlocks s l T), ∑ i ∈ bigBlock s l T j, f i =
      ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), f i := by
  rw [← Finset.sum_biUnion pairwiseDisjoint_bigBlock]
  exact Finset.sum_sdiff (bigUnion_subset_Icc (s := s) (l := l) (T := T))

private lemma card_bigBlock_le (s l T : ℕ) (j : Fin (numBlocks s l T)) :
    (bigBlock s l T j).card ≤ l := by
  refine (Finset.card_le_card (t := Finset.Icc ((j.1 * (s + l) + 1 : ℕ) : ℤ)
    ((j.1 * (s + l) + l : ℕ) : ℤ)) fun i hi ↦ ?_).trans (by rw [Int.card_Icc]; omega)
  simp only [bigBlock, Finset.mem_Icc] at hi ⊢
  have := Nat.min_le_left (j.1 * (s + l) + l) T; omega

private lemma le_numBlocks_mul {s l T : ℕ} (hb : 1 ≤ s + l) : T ≤ numBlocks s l T * (s + l) := by
  dsimp only [numBlocks]; rw [mul_comm _ (s + l)]
  have := Nat.div_add_mod (T + (s + l) - 1) (s + l)
  have := Nat.mod_lt (T + (s + l) - 1) (by omega : 0 < s + l); omega

private lemma numBlocks_mul_le_two_mul {s l T : ℕ} (hbT : s + l ≤ T) :
    numBlocks s l T * (s + l) ≤ 2 * T := by
  dsimp only [numBlocks]; have := Nat.div_mul_le_self (T + (s + l) - 1) (s + l); omega

private lemma card_smallUnion_le {s l T : ℕ} (hb : 1 ≤ s + l) :
    (smallUnion s l T).card ≤ numBlocks s l T * s := by
  let S_j : Fin (numBlocks s l T) → Finset ℤ := fun j ↦
    Finset.Icc ((j.1 * (s + l) + l + 1 : ℕ) : ℤ) ((j.1 * (s + l) + l + s : ℕ) : ℤ)
  have hsub : smallUnion s l T ⊆ Finset.univ.biUnion S_j := fun i hi ↦ by
    simp only [smallUnion, Finset.mem_sdiff, Finset.mem_Icc, bigUnion, Finset.mem_biUnion,
      Finset.mem_univ, true_and, not_exists] at hi
    obtain ⟨⟨hi1, hiT⟩, hnot⟩ := hi
    let u : ℕ := (i - 1).toNat; have hu_eq : (u : ℤ) = i - 1 := Int.toNat_of_nonneg (by omega)
    have hu_lt : u < numBlocks s l T * (s + l) := by have := le_numBlocks_mul (T := T) hb; omega
    let q : ℕ := u / (s + l)
    have hq_lt : q < numBlocks s l T := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hdiv : (s + l) * q + u % (s + l) = u := Nat.div_add_mod u (s + l)
    have hmod : u % (s + l) < s + l := Nat.mod_lt u (by omega : 0 < s + l)
    have hq_lo : q * (s + l) ≤ u := by rw [mul_comm]; omega
    have hq_hi : u < q * (s + l) + (s + l) := by rw [mul_comm]; omega
    have hnot_q := hnot ⟨q, hq_lt⟩; simp only [bigBlock, Finset.mem_Icc, not_and] at hnot_q
    have hgt : ¬ i ≤ ((min (q * (s + l) + l) T : ℕ) : ℤ) := hnot_q (by omega)
    have hmin_gt : ((q * (s + l) + l : ℕ) : ℤ) < i := by
      by_contra hle; push Not at hle; exact hgt (by
        rcases min_cases (q * (s + l) + l) T with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> omega)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S_j, Finset.mem_Icc]
    exact ⟨⟨q, hq_lt⟩, by dsimp only; omega, by dsimp only; omega⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hcard_j : ∀ j : Fin (numBlocks s l T), (S_j j).card = s := fun j ↦ by
    dsimp only [S_j]; rw [Int.card_Icc]; omega
  simp_rw [hcard_j]; simp

private lemma iIndep_biSup_of_pairwise_disjoint {Ω ι κ : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ι → MeasurableSpace Ω}
    (h_le : ∀ i, m i ≤ mΩ) (h_indep : iIndep m μ) {K : κ → Set ι}
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (K j₁) (K j₂)) :
    iIndep (fun j ↦ ⨆ i ∈ K j, m i) μ := by
  rw [iIndep_iff]; intro s f hf; classical
  induction s using Finset.induction with
  | empty => simp
  | insert j₀ t hj₀ ih =>
    have hft : ∀ j ∈ t, MeasurableSet[⨆ i ∈ K j, m i] (f j) :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hind_U := indep_iSup_of_disjoint h_le h_indep
      (Set.disjoint_iUnion₂_right.mpr fun j hj ↦ hdisj j₀ j (ne_of_mem_of_not_mem hj hj₀).symm)
    have hmem_U : MeasurableSet[⨆ i ∈ ⋃ j ∈ t, K j, m i] (⋂ j ∈ t, f j) :=
      Finset.measurableSet_biInter t fun j hj ↦
        ((@measurable_id Ω (⨆ i ∈ K j, m i)).mono (biSup_mono (Set.subset_biUnion_of_mem hj))
          le_rfl) (hft j hj)
    rw [Finset.set_biInter_insert, Finset.prod_insert hj₀, ← ih hft]
    exact (Indep_iff _ _ μ).mp hind_U _ _ (hf j₀ (Finset.mem_insert_self j₀ t)) hmem_U

private lemma iIndepFun_of_measurable_blockSigma {E κ : Type*} [MeasurableSpace E]
    (μ : ℤ → Measure E) [∀ r, IsProbabilityMeasure (μ r)] {β : κ → Type*}
    [∀ j, MeasurableSpace (β j)] {K : κ → Set ℤ}
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (K j₁) (K j₂)) {F : ∀ j, (ℤ → E) → β j}
    (hF : ∀ j, Measurable[TauCeti.Probability.blockSigma (fun r (x : ℤ → E) ↦ x r) (K j)] (F j)) :
    iIndepFun F (Measure.infinitePi μ) := by
  have hK := iIndep_biSup_of_pairwise_disjoint (fun r ↦ (measurable_pi_apply r).comap_le)
    (TauCeti.Probability.iIndepFun_eval_infinitePi μ).iIndep hdisj
  refine (iIndepFun_iff_iIndep _ _ _).mpr (iIndep_of_iIndep_of_le hK fun j ↦ ?_)
  rw [← TauCeti.Probability.blockSigma_def (fun r (x : ℤ → E) ↦ x r) (K j)]; exact (hF j).comap_le

private lemma euclidean_sum_apply {α κ : Type*} (s : Finset α) (f : α → ESpace κ) (k : κ) :
    (∑ a ∈ s, f a) k = ∑ a ∈ s, f a k := by rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma measurable_toLp_sum_of_le {Ω κ : Type*} {m₀ : MeasurableSpace Ω} (c : ℝ)
    (B : Finset ℤ) {Z : ℤ → κ → Ω → ℝ} {m_i : ℤ → MeasurableSpace Ω}
    (hle : ∀ i ∈ B, m_i i ≤ m₀) (hZ : ∀ i ∈ B, ∀ k, Measurable[m_i i] (Z i k)) :
    Measurable[m₀] (fun ω ↦ WithLp.toLp 2 fun k ↦ c * ∑ i ∈ B, Z i k ω) :=
  (@WithLp.measurable_toLp 2 (κ → ℝ)).comp (measurable_pi_iff.mpr fun k ↦
    measurable_const.mul (Finset.measurable_sum B fun i hi ↦ (hZ i hi k).mono (hle i hi) le_rfl))

private lemma map_sum_pi_multivariateGaussian {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℕ}
    {S_blk : Fin N → Matrix κ κ ℝ} (hS : ∀ j, (S_blk j).PosSemidef) :
    (Measure.pi fun j : Fin N ↦ multivariateGaussian 0 (S_blk j)).map (fun b ↦ ∑ j : Fin N, b j) =
      multivariateGaussian 0 (∑ j : Fin N, S_blk j) := by
  have hm : Measurable (fun b : Fin N → ESpace κ ↦ ∑ j : Fin N, b j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  have _ : IsProbabilityMeasure ((Measure.pi fun j ↦ multivariateGaussian 0 (S_blk j)).map
      (fun b ↦ ∑ j : Fin N, b j)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [congrFun (ProbabilityTheory.charFun_map_sum_pi_eq_prod _) t, Finset.prod_apply,
    ProbabilityTheory.charFun_multivariateGaussian (Matrix.posSemidef_sum _ fun j _ ↦ hS j) t]
  simp_rw [ProbabilityTheory.charFun_multivariateGaussian (hS _) t, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_sum]
  congr 1
  have hquad : t.ofLp ⬝ᵥ (∑ j : Fin N, S_blk j) *ᵥ t.ofLp =
      ∑ j : Fin N, t.ofLp ⬝ᵥ (S_blk j) *ᵥ t.ofLp := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  rw [hquad, Complex.ofReal_sum, Finset.sum_div, Finset.sum_neg_distrib]

private lemma eLpNorm_eval_multivariateGaussian_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (q : ℝ) (k : κ) :
    MemLp (fun x : ESpace κ ↦ x k) (pOf q) (multivariateGaussian 0 S) ∧
      (eLpNorm (fun x : ESpace κ ↦ x k) (pOf q) (multivariateGaussian 0 S)).toReal ≤
        (eLpNorm (id : ℝ → ℝ) (pOf q) (gaussianReal 0 1)).toReal * Real.sqrt (S k k) := by
  set σ : ℝ := Real.sqrt (S k k)
  have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := k)
  simp only [PiLp.zero_apply] at hmp
  have hlaw : (gaussianReal 0 1).map (fun z : ℝ ↦ σ * z) = gaussianReal 0 (S k k).toNNReal := by
    have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 σ
    simp only [zero_add, mul_zero, mul_one] at h; rw [h]; congr 1; ext
    simp [σ, Real.sq_sqrt hS.diag_nonneg, Real.coe_toNNReal _ hS.diag_nonneg]
  have hid : MemLp (id : ℝ → ℝ) (pOf q) (gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal' (pOf q) ENNReal.ofReal_ne_top
  have heq : eLpNorm (fun x : ESpace κ ↦ x k) (pOf q) (multivariateGaussian 0 S) =
      ENNReal.ofReal σ * eLpNorm (id : ℝ → ℝ) (pOf q) (gaussianReal 0 1) := by
    calc eLpNorm (fun x : ESpace κ ↦ x k) (pOf q) (multivariateGaussian 0 S)
        = eLpNorm (id : ℝ → ℝ) (pOf q) (gaussianReal 0 (S k k).toNNReal) :=
          eLpNorm_comp_measurePreserving aestronglyMeasurable_id hmp
      _ = eLpNorm (fun z : ℝ ↦ σ * z) (pOf q) (gaussianReal 0 1) := by
          rw [← hlaw, MeasureTheory.eLpNorm_map_measure aestronglyMeasurable_id (by fun_prop)]; rfl
      _ = ENNReal.ofReal σ * eLpNorm (id : ℝ → ℝ) (pOf q) (gaussianReal 0 1) := by
          rw [show (fun z : ℝ ↦ σ * z) = σ • (id : ℝ → ℝ) by ext z; simp, eLpNorm_const_smul,
            Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)]
  exact ⟨memLp_iff.mpr (heq ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hid.eLpNorm_lt_top),
    by rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm]⟩

private lemma posSemidef_of_integral_mul {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite κ] {X : Ω → ESpace κ} (hX : ∀ k : κ, MemLp (fun ω ↦ X ω k) 2 P) :
    (Matrix.of fun k₁ k₂ ↦ ∫ ω, X ω k₁ * X ω k₂ ∂P).PosSemidef ∧
      ∀ k : κ, Real.sqrt (∫ ω, X ω k * X ω k ∂P) = (eLpNorm (fun ω ↦ X ω k) 2 P).toReal := by
  have heq : (Matrix.of fun k₁ k₂ ↦ ∫ ω, X ω k₁ * X ω k₂ ∂P) =
      normalizedSumCovMatrix P (fun _ k ω ↦ X ω k) 1 := by
    ext k₁ k₂; simp [normalizedSumCovMatrix_apply]
  rw [heq]; refine ⟨posSemidef_normalizedSumCovMatrix P 1 fun _ _ k ↦ hX k, fun k ↦ ?_⟩
  simpa [normalizedSumCovMatrix_apply] using
    sqrt_normalizedSumCovMatrix_diag_eq_eLpNorm P le_rfl k (Z := fun _ k ω ↦ X ω k) fun _ _ ↦ hX k

private lemma integrable_smoothMaxTest_comp {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [Fintype κ] [Nonempty κ] (τ ψ z : ℝ) {f : α → ESpace κ}
    (hf : AEMeasurable f μ) : Integrable (fun a ↦ smoothMaxTest τ ψ z (f a)) μ :=
  (integrable_const (1 : ℝ)).mono'
    ((contDiff_smoothMaxTest_euclidean τ ψ z).continuous.aestronglyMeasurable.comp_aemeasurable hf)
    (ae_of_all _ fun _ ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (smoothMaxTest_mem_Icc τ ψ z _).1]
      exact (smoothMaxTest_mem_Icc τ ψ z _).2)

private lemma abs_integral_sub_le_of_forall_le {α : Type*} [MeasurableSpace α] {η : Measure α}
    [IsProbabilityMeasure η] {f₁ f₂ : α → ℝ} {C : ℝ} (hf₁ : Integrable f₁ η)
    (hf₂ : Integrable f₂ η) (h : ∀ a, |f₁ a - f₂ a| ≤ C) :
    |∫ a, f₁ a ∂η - ∫ a, f₂ a ∂η| ≤ C := by
  rw [← integral_sub hf₁ hf₂]
  simpa [integral_const] using
    abs_integral_le_integral_abs.trans (integral_mono (hf₁.sub hf₂).abs (integrable_const C) h)

private lemma memLp_sup'_abs_of_eLpNorm {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ} {q B : ℝ} (hq : 0 < q)
    (hX : ∀ k : κ, MemLp (X k) (pOf q) P ∧ (eLpNorm (X k) (pOf q) P).toReal ≤ B) :
    MemLp (fun ω ↦ supAbs fun k ↦ X k ω) (pOf q) P ∧
      (eLpNorm (fun ω ↦ supAbs fun k ↦ X k ω) (pOf q) P).toReal ≤
        (Fintype.card κ : ℝ) ^ (1 / q) * B := by
  have hB : 0 ≤ B := ENNReal.toReal_nonneg.trans (hX (Classical.arbitrary κ)).2
  have hle : eLpNorm (fun ω ↦ supAbs fun k ↦ X k ω) (pOf q) P ≤
      ENNReal.ofReal ((Fintype.card κ : ℝ) ^ (1 / q) * B) := by
    have hsup := eLpNorm_sup'_abs_le (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top
      Finset.univ_nonempty ENNReal.ofReal_ne_top fun k _ ↦
        (ENNReal.ofReal_toReal (hX k).1.eLpNorm_ne_top) ▸ ENNReal.ofReal_le_ofReal (hX k).2
    rwa [Finset.card_univ, ENNReal.toReal_ofReal hq.le,
      show (Fintype.card κ : ℝ≥0∞) = ENNReal.ofReal (Fintype.card κ : ℝ) by simp,
      ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at hsup
  exact ⟨memLp_iff.mpr (lt_of_le_of_lt hle ENNReal.ofReal_lt_top),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))⟩

private lemma integral_sup'_abs_pow_three_le_of_eLpNorm {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ]
    {X : Ω → ESpace κ} {q B : ℝ} (hq : 3 ≤ q)
    (hX : ∀ k : κ, MemLp (fun ω ↦ X ω k) (pOf q) P ∧
      (eLpNorm (fun ω ↦ X ω k) (pOf q) P).toReal ≤ B) :
    Integrable (fun ω ↦ (supAbs (X ω)) ^ 3) P ∧
      ∫ ω, (supAbs (X ω)) ^ 3 ∂P ≤ (Fintype.card κ : ℝ) ^ (3 / q) * B ^ 3 := by
  have hM_nn : ∀ ω, 0 ≤ supAbs (X ω) := fun ω ↦ (abs_nonneg _).trans
    (Finset.le_sup' (f := fun k ↦ |X ω k|) (Finset.mem_univ (Classical.arbitrary κ)))
  obtain ⟨hMq, hMq_le⟩ := memLp_sup'_abs_of_eLpNorm (by linarith : 0 < q) hX
  have h3_le : pOf 3 ≤ pOf q := ENNReal.ofReal_le_ofReal hq
  obtain ⟨hint, heq⟩ := integral_rpow_eq_eLpNorm_toReal_rpow (by norm_num : (0 : ℝ) < 3)
    (hMq.mono_exponent h3_le)
  have hfn : (fun ω ↦ |supAbs (X ω)| ^ (3 : ℝ)) = fun ω ↦ (supAbs (X ω)) ^ 3 := by
    ext ω; rw [abs_of_nonneg (hM_nn ω), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hfn] at hint heq; refine ⟨hint, ?_⟩
  have hto3 := (ENNReal.toReal_mono hMq.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le h3_le)).trans hMq_le
  rw [heq, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (pow_le_pow_left₀ ENNReal.toReal_nonneg hto3 3).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast ((Fintype.card κ : ℝ) ^ (1 / q)) 3,
    ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat, show 1 / q * 3 = 3 / q by ring]

private lemma abs_integral_smoothMaxTest_add_sub_le {κ : Type*} [Fintype κ] [Nonempty κ]
    {μ₀ ν₀ : Measure (ESpace κ)} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν₀]
    {τ : ℝ} (hτ : 0 < τ) (z : ℝ) (x : ESpace κ)
    (hμ_c : ∀ k : κ, MemLp (fun y ↦ y k) 2 μ₀) (hν_c : ∀ k : κ, MemLp (fun y ↦ y k) 2 ν₀)
    (hμ3 : Integrable (fun y : ESpace κ ↦ (supAbs y) ^ 3) μ₀)
    (hν3 : Integrable (fun y : ESpace κ ↦ (supAbs y) ^ 3) ν₀)
    (hmean : ∀ k : κ, ∫ y, y k ∂μ₀ = ∫ y, y k ∂ν₀)
    (hcov : ∀ k₁ k₂ : κ, ∫ y, y k₁ * y k₂ ∂μ₀ = ∫ y, y k₁ * y k₂ ∂ν₀) :
    |∫ y, smoothMaxTest τ τ z (x + y) ∂μ₀ - ∫ y, smoothMaxTest τ τ z (x + y) ∂ν₀| ≤
      3 * gBump * τ ^ 3 * (∫ y, (supAbs y) ^ 3 ∂μ₀ + ∫ y, (supAbs y) ^ 3 ∂ν₀) := by
  classical
  let H : ESpace κ → ℝ := fun w ↦ smoothMaxTest τ τ z w
  let d1 : κ → ℝ := fun i ↦ fderiv ℝ H x (EuclideanSpace.single i 1)
  let d2 : κ → κ → ℝ := fun i j ↦
    fderiv ℝ (fun w ↦ fderiv ℝ H w (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1)
  let P2 : ESpace κ → ℝ := fun y ↦
    H x + ∑ i : κ, d1 i * y i + (1 / 2 : ℝ) * ∑ i : κ, ∑ j : κ, d2 i j * (y i * y j)
  have hH_int (η₀ : Measure (ESpace κ)) [IsProbabilityMeasure η₀] :
      Integrable (fun y ↦ H (x + y)) η₀ :=
    integrable_smoothMaxTest_comp τ τ z (continuous_const.add continuous_id).measurable.aemeasurable
  have hP2_int (η₀ : Measure (ESpace κ)) [IsProbabilityMeasure η₀]
      (hc : ∀ k : κ, MemLp (fun y ↦ y k) 2 η₀) : Integrable P2 η₀ :=
    ((integrable_const (H x)).add
      (integrable_finsetSum _ fun i _ ↦ ((hc i).integrable one_le_two).const_mul _)).add
      ((integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((hc i).integrable_mul (hc j)).const_mul _).const_mul _)
  have hexp (η₀ : Measure (ESpace κ)) [IsProbabilityMeasure η₀]
      (hc : ∀ k : κ, MemLp (fun y ↦ y k) 2 η₀) :
      ∫ y, P2 y ∂η₀ = H x + ∑ i : κ, d1 i * (∫ y, y i ∂η₀) +
        (1 / 2 : ℝ) * ∑ i : κ, ∑ j : κ, d2 i j * (∫ y, y i * y j ∂η₀) := by
    have hA : Integrable (fun y : ESpace κ ↦ H x + ∑ i : κ, d1 i * y i) η₀ :=
      (integrable_const (H x)).add
        (integrable_finsetSum _ fun i _ ↦ ((hc i).integrable one_le_two).const_mul _)
    have hB : Integrable (fun y : ESpace κ ↦
        (1 / 2 : ℝ) * ∑ i : κ, ∑ j : κ, d2 i j * (y i * y j)) η₀ :=
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((hc i).integrable_mul (hc j)).const_mul _).const_mul _
    dsimp only [P2]
    rw [integral_add hA hB, integral_add (integrable_const (H x))
        (integrable_finsetSum _ fun i _ ↦ ((hc i).integrable one_le_two).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum Finset.univ (f := fun i (y : ESpace κ) ↦ d1 i * y i)
        (fun i _ ↦ ((hc i).integrable one_le_two).const_mul _),
      integral_finsetSum Finset.univ
        (f := fun i (y : ESpace κ) ↦ ∑ j : κ, d2 i j * (y i * y j))
        (fun i _ ↦ integrable_finsetSum _ fun j _ ↦
          ((hc i).integrable_mul (hc j)).const_mul _)]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum Finset.univ (f := fun j (y : ESpace κ) ↦ d2 i j * (y i * y j))
        (fun j _ ↦ ((hc i).integrable_mul (hc j)).const_mul _)]
      exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  have hrem_bd (η₀ : Measure (ESpace κ)) [IsProbabilityMeasure η₀]
      (hc : ∀ k : κ, MemLp (fun y ↦ y k) 2 η₀)
      (h3 : Integrable (fun y : ESpace κ ↦ (supAbs y) ^ 3) η₀) :
      |∫ y, (H (x + y) - P2 y) ∂η₀| ≤ 3 * gBump * τ ^ 3 * ∫ y, (supAbs y) ^ 3 ∂η₀ := by
    refine (abs_integral_le_integral_abs.trans (integral_mono ((hH_int η₀).sub (hP2_int η₀ hc)).abs
      (h3.const_mul _) fun y ↦ ?_)).trans_eq (integral_const_mul _ _)
    dsimp only
    have htay := ProbabilityTheory.abs_smoothMaxTest_taylor2_remainder_le hτ hτ z x y
    rw [show smoothMaxTest τ τ z (x + y) - smoothMaxTest τ τ z x -
      ∑ i : κ, d1 i * y i - (1 / 2 : ℝ) * ∑ i : κ, ∑ j : κ, d2 i j * (y i * y j) =
      H (x + y) - P2 y by dsimp only [H, P2, d1, d2]; ring] at htay
    refine htay.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg
      ((abs_nonneg _).trans (Finset.le_sup' (f := fun k ↦ |y k|)
        (Finset.mem_univ (Classical.arbitrary κ)))) 3))
    nlinarith [smoothMaxBumpDerivBound_pos, pow_pos hτ 3]
  change |∫ y, H (x + y) ∂μ₀ - ∫ y, H (x + y) ∂ν₀| ≤ _
  rw [show ∫ y, H (x + y) ∂μ₀ - ∫ y, H (x + y) ∂ν₀ =
      ∫ y, (H (x + y) - P2 y) ∂μ₀ - ∫ y, (H (x + y) - P2 y) ∂ν₀ by
    rw [integral_sub (hH_int μ₀) (hP2_int μ₀ hμ_c), integral_sub (hH_int ν₀) (hP2_int ν₀ hν_c),
      hexp μ₀ hμ_c, hexp ν₀ hν_c]; simp_rw [hmean, hcov]; ring]
  linarith [(abs_sub _ _).trans (add_le_add (hrem_bd μ₀ hμ_c hμ3) (hrem_bd ν₀ hν_c hν3))]

private lemma abs_integral_smoothMaxTest_sub_pi_le {κ : Type*} [Fintype κ] [Nonempty κ] :
    ∀ {N : ℕ} (μ_blk ν_blk : Fin N → Measure (ESpace κ))
      [∀ j, IsProbabilityMeasure (μ_blk j)] [∀ j, IsProbabilityMeasure (ν_blk j)]
      {τ : ℝ} (_ : 0 < τ) (z : ℝ) (x₀ : ESpace κ)
      (_ : ∀ j k, MemLp (fun y ↦ y k) 2 (μ_blk j))
      (_ : ∀ j k, MemLp (fun y ↦ y k) 2 (ν_blk j))
      (_ : ∀ j, Integrable (fun y : ESpace κ ↦ (supAbs y) ^ 3) (μ_blk j))
      (_ : ∀ j, Integrable (fun y : ESpace κ ↦ (supAbs y) ^ 3) (ν_blk j))
      (_ : ∀ j k, ∫ y, y k ∂(μ_blk j) = ∫ y, y k ∂(ν_blk j))
      (_ : ∀ j k₁ k₂, ∫ y, y k₁ * y k₂ ∂(μ_blk j) = ∫ y, y k₁ * y k₂ ∂(ν_blk j)),
      |∫ b, smoothMaxTest τ τ z (x₀ + ∑ j : Fin N, b j) ∂(Measure.pi μ_blk) -
        ∫ b, smoothMaxTest τ τ z (x₀ + ∑ j : Fin N, b j) ∂(Measure.pi ν_blk)| ≤
        3 * gBump * τ ^ 3 * ∑ j : Fin N,
          (∫ y, (supAbs y) ^ 3 ∂(μ_blk j) + ∫ y, (supAbs y) ^ 3 ∂(ν_blk j))
  | 0, μ_blk, ν_blk, _, _, τ, _, z, x₀, _, _, _, _, _, _ => by simp [integral_const]
  | N + 1, μ_blk, ν_blk, _, _, τ, hτ, z, x₀, hμ_c, hν_c, hμ3, hν3, hmean, hcov => by
    let g_sum : ESpace κ × (Fin N → ESpace κ) → ESpace κ := fun p ↦ x₀ + (p.1 + ∑ j : Fin N, p.2 j)
    have hg_m : Measurable g_sum :=
      measurable_const.add (measurable_fst.add
        (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd))
    have hsplit (σ : Fin (N + 1) → Measure (ESpace κ)) [∀ j, IsProbabilityMeasure (σ j)] :
        ∫ b, smoothMaxTest τ τ z (x₀ + ∑ j : Fin (N + 1), b j) ∂(Measure.pi σ) =
          ∫ p, smoothMaxTest τ τ z (g_sum p) ∂((σ 0).prod (Measure.pi fun j ↦ σ j.succ)) := by
      rw [← ((measurePreserving_piFinSuccAbove σ 0).symm _).integral_comp'
        (fun b ↦ smoothMaxTest τ τ z (x₀ + ∑ j : Fin (N + 1), b j))]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [g_sum]; congr 2; simp [Fin.sum_univ_succ]
    rw [hsplit μ_blk, hsplit ν_blk]
    set π_μ : Measure (Fin N → ESpace κ) := Measure.pi fun j ↦ μ_blk j.succ
    set π_ν : Measure (Fin N → ESpace κ) := Measure.pi fun j ↦ ν_blk j.succ
    set I_mid := ∫ p, smoothMaxTest τ τ z (g_sum p) ∂((ν_blk 0).prod π_μ)
    have h1 : |∫ p, smoothMaxTest τ τ z (g_sum p) ∂((μ_blk 0).prod π_μ) - I_mid| ≤
        3 * gBump * τ ^ 3 * (∫ y, (supAbs y) ^ 3 ∂(μ_blk 0) + ∫ y, (supAbs y) ^ 3 ∂(ν_blk 0)) := by
      dsimp only [I_mid]
      rw [integral_prod_symm _ (integrable_smoothMaxTest_comp τ τ z hg_m.aemeasurable),
        integral_prod_symm _ (integrable_smoothMaxTest_comp τ τ z hg_m.aemeasurable)]
      refine abs_integral_sub_le_of_forall_le
        (integrable_smoothMaxTest_comp (μ := (μ_blk 0).prod π_μ) τ τ z
          hg_m.aemeasurable).integral_prod_right
        (integrable_smoothMaxTest_comp (μ := (ν_blk 0).prod π_μ) τ τ z
          hg_m.aemeasurable).integral_prod_right fun w ↦ ?_
      have harg : ∀ y : ESpace κ, g_sum (y, w) = (x₀ + ∑ j : Fin N, w j) + y := fun y ↦ by
        dsimp only [g_sum]; abel
      simp_rw [harg]
      exact abs_integral_smoothMaxTest_add_sub_le hτ z _ (hμ_c 0) (hν_c 0) (hμ3 0) (hν3 0)
        (hmean 0) (hcov 0)
    have h2 : |I_mid - ∫ p, smoothMaxTest τ τ z (g_sum p) ∂((ν_blk 0).prod π_ν)| ≤
        3 * gBump * τ ^ 3 * ∑ j : Fin N,
          (∫ y, (supAbs y) ^ 3 ∂(μ_blk j.succ) + ∫ y, (supAbs y) ^ 3 ∂(ν_blk j.succ)) := by
      dsimp only [I_mid]
      rw [integral_prod _ (integrable_smoothMaxTest_comp τ τ z hg_m.aemeasurable),
        integral_prod _ (integrable_smoothMaxTest_comp τ τ z hg_m.aemeasurable)]
      refine abs_integral_sub_le_of_forall_le
        (integrable_smoothMaxTest_comp (μ := (ν_blk 0).prod π_μ) τ τ z
          hg_m.aemeasurable).integral_prod_left
        (integrable_smoothMaxTest_comp (μ := (ν_blk 0).prod π_ν) τ τ z
          hg_m.aemeasurable).integral_prod_left fun y ↦ ?_
      have harg : ∀ w : Fin N → ESpace κ, g_sum (y, w) = (x₀ + y) + ∑ j : Fin N, w j := fun w ↦ by
        dsimp only [g_sum]; abel
      simp_rw [harg]
      exact abs_integral_smoothMaxTest_sub_pi_le (fun j ↦ μ_blk j.succ) (fun j ↦ ν_blk j.succ)
        hτ z (x₀ + y) (fun j ↦ hμ_c j.succ) (fun j ↦ hν_c j.succ) (fun j ↦ hμ3 j.succ)
        (fun j ↦ hν3 j.succ) (fun j ↦ hmean j.succ) (fun j ↦ hcov j.succ)
    rw [Fin.sum_univ_succ, mul_add]
    linarith [abs_sub_le (∫ p, smoothMaxTest τ τ z (g_sum p) ∂((μ_blk 0).prod π_μ)) I_mid
      (∫ p, smoothMaxTest τ τ z (g_sum p) ∂((ν_blk 0).prod π_ν)), h1, h2]

private lemma abs_integral_smoothMaxTest_blockSum_sub_gaussian_le {Ω κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype κ] [DecidableEq κ] [Nonempty κ] {N : ℕ}
    {Sblk : Fin N → Ω → ESpace κ} (hS_m : ∀ j, Measurable (Sblk j))
    (hind : iIndepFun Sblk P) (hmean0 : ∀ j k, ∫ ω, Sblk j ω k ∂P = 0)
    {q Bj τ : ℝ} (hq4 : 4 ≤ q) (hτ : 0 < τ) (z : ℝ)
    (hS_q : ∀ j k, MemLp (fun ω ↦ Sblk j ω k) (pOf q) P ∧
      (eLpNorm (fun ω ↦ Sblk j ω k) (pOf q) P).toReal ≤ Bj) :
    |∫ ω, smoothMaxTest τ τ z (∑ j : Fin N, Sblk j ω : ESpace κ) ∂P -
      ∫ y, smoothMaxTest τ τ z y ∂multivariateGaussian 0
        (∑ j : Fin N, Matrix.of fun k₁ k₂ ↦ ∫ ω, Sblk j ω k₁ * Sblk j ω k₂ ∂P)| ≤
      3 * gBump * (1 + ((eLpNorm (id : ℝ → ℝ) (pOf q) (gaussianReal 0 1)).toReal) ^ 3) *
        τ ^ 3 * (N : ℝ) * (Fintype.card κ : ℝ) ^ (3 / q) * Bj ^ 3 := by
  have h2_le_q : (2 : ℝ≥0∞) ≤ pOf q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  let S_blk : Fin N → Matrix κ κ ℝ := fun j ↦
    Matrix.of fun k₁ k₂ ↦ ∫ ω, Sblk j ω k₁ * Sblk j ω k₂ ∂P
  let μ_blk : Fin N → Measure (ESpace κ) := fun j ↦ P.map (Sblk j)
  let ν_blk : Fin N → Measure (ESpace κ) := fun j ↦ multivariateGaussian 0 (S_blk j)
  have _ : ∀ j, IsProbabilityMeasure (μ_blk j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hS_m j).aemeasurable).mpr inferInstance
  have hS_2 : ∀ j k, MemLp (fun ω ↦ Sblk j ω k) 2 P := fun j k ↦ (hS_q j k).1.mono_exponent h2_le_q
  have hS_psd : ∀ j, (S_blk j).PosSemidef ∧
      ∀ k, Real.sqrt (S_blk j k k) = (eLpNorm (fun ω ↦ Sblk j ω k) 2 P).toReal := fun j ↦
    posSemidef_of_integral_mul (hS_2 j)
  have hmap_pi : P.map (fun ω j ↦ Sblk j ω) = Measure.pi μ_blk :=
    (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hS_m j).aemeasurable).mp hind
  have hsum_c : Continuous (fun b : Fin N → ESpace κ ↦ ∑ j : Fin N, b j) := by fun_prop
  have hH_c := (contDiff_smoothMaxTest_euclidean (ι := κ) τ τ z).continuous
  have hB_eq : ∫ ω, smoothMaxTest τ τ z (∑ j : Fin N, Sblk j ω : ESpace κ) ∂P =
      ∫ b, smoothMaxTest τ τ z (∑ j : Fin N, b j : ESpace κ) ∂(Measure.pi μ_blk) := by
    rw [← hmap_pi]
    exact (integral_map (φ := fun ω j ↦ Sblk j ω) (Measurable.of_eval hS_m).aemeasurable
      (hH_c.comp hsum_c).aestronglyMeasurable).symm
  have hG_eq : ∫ y, smoothMaxTest τ τ z y ∂multivariateGaussian 0 (∑ j : Fin N, S_blk j) =
      ∫ b, smoothMaxTest τ τ z (∑ j : Fin N, b j : ESpace κ) ∂(Measure.pi ν_blk) := by
    dsimp only [ν_blk]; rw [← map_sum_pi_multivariateGaussian fun j ↦ (hS_psd j).1,
      integral_map hsum_c.measurable.aemeasurable hH_c.aestronglyMeasurable]
  have hμ_c : ∀ j k, MemLp (fun y : ESpace κ ↦ y k) 2 (μ_blk j) := fun j k ↦ by
    dsimp only [μ_blk]; rw [memLp_iff, MeasureTheory.eLpNorm_map_measure
      (by fun_prop : Continuous fun y : ESpace κ ↦ y k).aestronglyMeasurable (hS_m j).aemeasurable]
    exact hS_2 j k
  set cg : ℝ := (eLpNorm (id : ℝ → ℝ) (pOf q) (gaussianReal 0 1)).toReal
  have hν_q : ∀ j k, MemLp (fun y : ESpace κ ↦ y k) (pOf q) (ν_blk j) ∧
      (eLpNorm (fun y : ESpace κ ↦ y k) (pOf q) (ν_blk j)).toReal ≤ cg * Bj := fun j k ↦ by
    obtain ⟨hm_k, hle_k⟩ := eLpNorm_eval_multivariateGaussian_le (hS_psd j).1 q k
    refine ⟨hm_k, hle_k.trans (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)⟩
    rw [(hS_psd j).2 k]; exact (ENNReal.toReal_mono (hS_q j k).1.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le h2_le_q)).trans (hS_q j k).2
  have hν_c : ∀ j k, MemLp (fun y : ESpace κ ↦ y k) 2 (ν_blk j) := fun j k ↦
    (hν_q j k).1.mono_exponent h2_le_q
  have hcont_sup : Continuous (fun y : ESpace κ ↦ (supAbs y) ^ 3) :=
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs).pow 3
  have hμ3 : ∀ j, Integrable (fun y : ESpace κ ↦ (supAbs y) ^ 3) (μ_blk j) ∧
      ∫ y, (supAbs y) ^ 3 ∂(μ_blk j) ≤ (Fintype.card κ : ℝ) ^ (3 / q) * Bj ^ 3 := fun j ↦ by
    obtain ⟨hi_P, hle_P⟩ := integral_sup'_abs_pow_three_le_of_eLpNorm (by linarith) (hS_q j)
    refine ⟨(integrable_map_measure hcont_sup.aestronglyMeasurable (hS_m j).aemeasurable).mpr
      hi_P, ?_⟩
    dsimp only [μ_blk]; rwa [integral_map (hS_m j).aemeasurable hcont_sup.aestronglyMeasurable]
  have hν3 : ∀ j, Integrable (fun y : ESpace κ ↦ (supAbs y) ^ 3) (ν_blk j) ∧
      ∫ y, (supAbs y) ^ 3 ∂(ν_blk j) ≤ (Fintype.card κ : ℝ) ^ (3 / q) * (cg * Bj) ^ 3 := fun j ↦
    integral_sup'_abs_pow_three_le_of_eLpNorm (by linarith) (hν_q j)
  have hmean_eq : ∀ j k, ∫ y, y k ∂(μ_blk j) = ∫ y, y k ∂(ν_blk j) := fun j k ↦ by
    dsimp only [μ_blk, ν_blk]; rw [integral_map (hS_m j).aemeasurable
      (by fun_prop : Continuous fun y : ESpace κ ↦ y k).aestronglyMeasurable, hmean0 j k,
      TauCeti.Probability.integral_eval_multivariateGaussian 0 (S_blk j) k, PiLp.zero_apply]
  have hcov_eq : ∀ j k₁ k₂, ∫ y, y k₁ * y k₂ ∂(μ_blk j) = ∫ y, y k₁ * y k₂ ∂(ν_blk j) :=
    fun j k₁ k₂ ↦ by
      dsimp only [μ_blk, ν_blk]; rw [integral_map (hS_m j).aemeasurable
        (by fun_prop : Continuous fun y : ESpace κ ↦ y k₁ * y k₂).aestronglyMeasurable]
      have hcv := ProbabilityTheory.covariance_eval_multivariateGaussian (μ := 0)
        (hS_psd j).1 k₁ k₂
      rw [ProbabilityTheory.covariance_eq_sub (hν_c j k₁) (hν_c j k₂)] at hcv
      have hm1 := TauCeti.Probability.integral_eval_multivariateGaussian 0 (S_blk j) k₁
      have hm2 := TauCeti.Probability.integral_eval_multivariateGaussian 0 (S_blk j) k₂
      simp only [PiLp.zero_apply] at hm1 hm2
      change S_blk j k₁ k₂ = _; rw [← hcv]; dsimp only [Pi.mul_apply, ν_blk] at hcv ⊢
      rw [hm1, hm2, mul_zero, sub_zero]
  change |∫ ω, smoothMaxTest τ τ z (∑ j : Fin N, Sblk j ω : ESpace κ) ∂P -
    ∫ y, smoothMaxTest τ τ z y ∂multivariateGaussian 0 (∑ j : Fin N, S_blk j)| ≤ _
  rw [hB_eq, hG_eq]
  have hpi := abs_integral_smoothMaxTest_sub_pi_le μ_blk ν_blk hτ z (0 : ESpace κ) hμ_c hν_c
    (fun j ↦ (hμ3 j).1) (fun j ↦ (hν3 j).1) hmean_eq hcov_eq
  simp only [zero_add] at hpi; refine hpi.trans ?_
  have hsum_j : ∑ j : Fin N, (∫ y, (supAbs y) ^ 3 ∂(μ_blk j) + ∫ y, (supAbs y) ^ 3 ∂(ν_blk j)) ≤
      (N : ℝ) * ((1 + cg ^ 3) * (Fintype.card κ : ℝ) ^ (3 / q) * Bj ^ 3) := by
    refine (Finset.sum_le_sum fun j _ ↦ add_le_add (hμ3 j).2 (hν3 j).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hsum_j
    (mul_nonneg (by linarith [smoothMaxBumpDerivBound_pos]) (pow_nonneg hτ.le 3))).trans_eq
    (by ring)

private lemma abs_integral_smoothMaxTest_sub_le_of_eLpNorm {Ω κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype κ] [Nonempty κ]
    {U₁ U₂ : Ω → ESpace κ} (hU₁ : AEMeasurable U₁ P) (hU₂ : AEMeasurable U₂ P)
    {τ q B : ℝ} (hτ : 0 < τ) (hq : 1 ≤ q) (z : ℝ)
    (hdiff : ∀ k : κ, MemLp (fun ω ↦ U₁ ω k - U₂ ω k) (pOf q) P ∧
      (eLpNorm (fun ω ↦ U₁ ω k - U₂ ω k) (pOf q) P).toReal ≤ B) :
    |∫ ω, smoothMaxTest τ τ z (U₁ ω) ∂P - ∫ ω, smoothMaxTest τ τ z (U₂ ω) ∂P| ≤
      gBump * τ * (Fintype.card κ : ℝ) ^ (1 / q) * B := by
  have hp1 : (1 : ℝ≥0∞) ≤ pOf q := by simpa using ENNReal.ofReal_le_ofReal hq
  let M : Ω → ℝ := fun ω ↦ supAbs fun k ↦ U₁ ω k - U₂ ω k
  have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦ (abs_nonneg _).trans
    (Finset.le_sup' (f := fun k ↦ |U₁ ω k - U₂ ω k|) (Finset.mem_univ (Classical.arbitrary κ)))
  obtain ⟨hMq, hMq_le⟩ := memLp_sup'_abs_of_eLpNorm (by linarith : 0 < q) hdiff
  obtain ⟨hM_int, hM_eq⟩ := integral_rpow_eq_eLpNorm_toReal_rpow one_pos
    (show MemLp M (ENNReal.ofReal 1) P by rw [ENNReal.ofReal_one]; exact hMq.mono_exponent hp1)
  have hfn : (fun ω ↦ |M ω| ^ (1 : ℝ)) = M := by ext ω; rw [Real.rpow_one, abs_of_nonneg (hM_nn ω)]
  rw [hfn] at hM_int hM_eq; rw [Real.rpow_one, ENNReal.ofReal_one] at hM_eq
  have hM_le : ∫ ω, M ω ∂P ≤ (Fintype.card κ : ℝ) ^ (1 / q) * B :=
    hM_eq ▸ (ENNReal.toReal_mono hMq.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp1)).trans
      hMq_le
  have hint₁ := integrable_smoothMaxTest_comp τ τ z hU₁
  have hint₂ := integrable_smoothMaxTest_comp τ τ z hU₂
  rw [← integral_sub hint₁ hint₂]
  refine (abs_integral_le_integral_abs.trans ((integral_mono (hint₁.sub hint₂).abs
    (hM_int.const_mul _) fun ω ↦ ProbabilityTheory.abs_smoothMaxTest_sub_le hτ hτ z _ _).trans_eq
    (integral_const_mul _ _))).trans ?_
  exact (mul_le_mul_of_nonneg_left hM_le
    (mul_nonneg smoothMaxBumpDerivBound_pos.le hτ.le)).trans_eq (by ring)

private lemma abs_integral_mul_sub_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U₁ U₂ V₁ V₂ : Ω → ℝ} {q : ℝ} (hq : 2 ≤ q)
    (hU₁ : MemLp U₁ (pOf q) P) (hU₂ : MemLp U₂ (pOf q) P)
    (hV₁ : MemLp V₁ (pOf q) P) (hV₂ : MemLp V₂ (pOf q) P) :
    |∫ ω, U₁ ω * U₂ ω ∂P - ∫ ω, V₁ ω * V₂ ω ∂P| ≤
      (eLpNorm (U₁ - V₁) (pOf q) P).toReal * (eLpNorm U₂ (pOf q) P).toReal +
      (eLpNorm V₁ (pOf q) P).toReal * (eLpNorm (U₂ - V₂) (pOf q) P).toReal := by
  have h2_le : (2 : ℝ≥0∞) ≤ pOf q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hq
  have hcs {F G : Ω → ℝ} (hF : MemLp F (pOf q) P) (hG : MemLp G (pOf q) P) :
      Integrable (fun ω ↦ F ω * G ω) P ∧ |∫ ω, F ω * G ω ∂P| ≤
        (eLpNorm F (pOf q) P).toReal * (eLpNorm G (pOf q) P).toReal := by
    have hF2 : MemLp F 2 P := hF.mono_exponent h2_le
    have hG2 : MemLp G 2 P := hG.mono_exponent h2_le
    have hprod := eLpNorm_mul_half_le two_pos
      (by simpa only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using hF2)
      (by simpa only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using hG2)
    have h1 := (integral_rpow_eq_eLpNorm_toReal_rpow one_pos
      (by simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hprod.1)).2
    simp only [Real.rpow_one] at h1
    exact ⟨hF2.integrable_mul hG2, ((abs_integral_le_integral_abs.trans_eq h1).trans
      (by simpa only [show (2 : ℝ) / 2 = 1 by norm_num,
        show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using hprod.2)).trans
      (mul_le_mul (ENNReal.toReal_mono hF.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le h2_le))
        (ENNReal.toReal_mono hG.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le h2_le))
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg)⟩
  rw [show ∫ ω, U₁ ω * U₂ ω ∂P - ∫ ω, V₁ ω * V₂ ω ∂P =
      ∫ ω, (U₁ ω - V₁ ω) * U₂ ω ∂P + ∫ ω, V₁ ω * (U₂ ω - V₂ ω) ∂P by
    rw [← integral_sub (hcs hU₁ hU₂).1 (hcs hV₁ hV₂).1,
      ← integral_add (hcs (F := fun ω ↦ U₁ ω - V₁ ω) (hU₁.sub hV₁) hU₂).1
        (hcs (G := fun ω ↦ U₂ ω - V₂ ω) hV₁ (hU₂.sub hV₂)).1]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)]
  exact (abs_add_le _ _).trans (add_le_add
    (hcs (F := fun ω ↦ U₁ ω - V₁ ω) (hU₁.sub hV₁) hU₂).2
    (hcs (G := fun ω ↦ U₂ ω - V₂ ω) hV₁ (hU₂.sub hV₂)).2)

end BlockDecompositionAndLindeberg

/-! ### Part 3: High-Dimensional Gaussian Approximation (Theorem 1) -/

section GaussianApproximation

private lemma eLpNorm_sum_condExp_of_isMediumRangeDependent {E : Type*} [MeasurableSpace E]
    {ι : ℕ → Type*} {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {G : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {q γ β : ℝ} (hG : IsMediumRangeDependent μ G q γ β) :
    ∃ C ≥ 0, ∀ᶠ T in atTop, ∀ (S : Finset ℤ) (k : ι T) (s : ℕ),
      MemLp (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ S,
          (Measure.infinitePi (μ T))[causalProcess (G T i k) i | finiteLagSigma E i s] ω)
        (pOf q) (Measure.infinitePi (μ T)) ∧
      (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ S,
          (Measure.infinitePi (μ T))[causalProcess (G T i k) i | finiteLagSigma E i s] ω)
        (pOf q) (Measure.infinitePi (μ T))).toReal ≤
        C * (T : ℝ) ^ β * Real.sqrt ((S.card : ℝ) / (T : ℝ)) := by
  obtain ⟨hq4, hγ1, hβ, hg_meas, hmem_all, hmean_all, _, ⟨C₁, hC₁, hC₁_ev⟩, ⟨C₂, hC₂, hdep_ev⟩⟩ :=
    isMediumRangeDependent_iff.mp hG
  have hq1 : (1 : ℝ≥0∞) ≤ pOf q := by simpa using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ q)
  refine ⟨(discreteBdgConst q) ^ (1 / q) * (C₁ + C₂),
    mul_nonneg (Real.rpow_nonneg (discreteBdgConst_pos q).le _) (add_nonneg hC₁ hC₂), ?_⟩
  filter_upwards [eventually_ge_atTop 1, hC₁_ev, hdep_ev] with T hT1 hle ⟨hbdd, htail⟩ S k s
  set P : Measure (ℤ → E) := Measure.infinitePi (μ T)
  rw [show (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ S,
      P[causalProcess (G T i k) i | finiteLagSigma E i s] ω) =
      ∑ i ∈ S, fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        P[causalProcess (G T i k) i | finiteLagSigma E i s] ω by
    ext ω; simp [Finset.mul_sum, Finset.sum_apply]]
  refine ⟨memLp_finsetSum' S fun i _ ↦ ((hmem_all T i k).condExp hq1).const_mul _, ?_⟩
  let δ : ℕ → ℝ := fun r ↦ supPhysDepCoeff (G T) (μ T) (pOf q) (r : ℤ)
  have hbdg := eLpNorm_sum_condExp_causalProcess_le (μ T) (g := fun i ↦ G T i k) (S := S)
    (fun i _ ↦ hg_meas T i k) (by linarith) (fun i _ ↦ hmem_all T i k)
    (fun i _ ↦ hmean_all T i k) (fun _ ↦ (Real.sqrt (T : ℝ))⁻¹) s hC₁ (fun i _ ↦ hle i k)
    (δ := δ) (fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _)
    (by simpa only [δ, add_comm 1] using (htail 1).1)
    (fun i _ r ↦ physDepCoeff_le_supPhysDepCoeff (hbdd (r + 1)) i k)
  rw [show ∑ _i ∈ S, ((Real.sqrt (T : ℝ))⁻¹) ^ 2 = (S.card : ℝ) / (T : ℝ) by
    simp [div_eq_mul_inv, inv_pow, Real.sq_sqrt (Nat.cast_nonneg T)]] at hbdg
  have h1leT : (1 : ℝ) ≤ (T : ℝ) ^ β := Real.one_le_rpow (by exact_mod_cast hT1) hβ
  have hsum_le : ∑' r : ℕ, δ (r + 1) ≤ C₂ * (T : ℝ) ^ β := by
    have hp1 : (1 : ℝ) ≤ (1 + ((1 : ℕ) : ℝ)) ^ γ := Real.one_le_rpow (by norm_num) (by linarith)
    rw [show (∑' r : ℕ, δ (r + 1)) = ∑' l : ℕ, δ (1 + l) from tsum_congr fun _ ↦ by simp [add_comm]]
    exact (le_mul_of_one_le_left (tsum_nonneg fun _ ↦ supPhysDepCoeff_nonneg _ _ _ _) hp1).trans
      (htail 1).2
  exact hbdg.trans ((mul_le_mul_of_nonneg_left
    (by nlinarith : C₁ + ∑' r : ℕ, δ (r + 1) ≤ (C₁ + C₂) * (T : ℝ) ^ β)
    (mul_nonneg (Real.rpow_nonneg (discreteBdgConst_pos q).le _) (Real.sqrt_nonneg _))).trans_eq
    (by ring))

private noncomputable def mrdStepBound (m α ℬ αp αs αl lmb CY Ctr Ccd Cp : ℝ) (T : ℕ) : ℝ :=
  let K_G := 1 + ((eLpNorm (id : ℝ → ℝ) (pOf (m / 2)) (gaussianReal 0 1)).toReal) ^ 3
  gBump * (Cp + 1) ^ (2 / m) * Ctr * (T : ℝ) ^ (2 * α * ℬ + 2 * αp / m - (α - 1) * αs + lmb) +
  2 * gBump * (Cp + 1) ^ (2 / m) * Ccd *
    (T : ℝ) ^ (2 * α * ℬ + 2 * αp / m + αs / 2 - αl / 2 + lmb) +
  6 * gBump * K_G * (Cp + 1) ^ (6 / m) * Ccd ^ 3 *
    (T : ℝ) ^ (6 * α * ℬ + 6 * αp / m + αl / 2 - 1 / 2 + 3 * lmb) +
  4 * gBump * (CY + Ccd) * Ctr * (T : ℝ) ^ (4 * α * ℬ + 2 * lmb - (α - 1) * αs) +
  8 * gBump * (CY + Ccd) * Ccd * (T : ℝ) ^ (4 * α * ℬ + αs / 2 - αl / 2 + 2 * lmb)

private lemma sSup_smoothMaxTest_mrd_step_le {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype κ] [DecidableEq κ] [Nonempty κ] {N : ℕ}
    {Y Ys : Ω → ESpace κ} (hYm : AEMeasurable Y P) (hYsm : AEMeasurable Ys P)
    {Sblk : Fin N → Ω → ESpace κ} (hSm : ∀ j, Measurable (Sblk j))
    (hind : iIndepFun Sblk P) (hmean0 : ∀ j k, ∫ ω, Sblk j ω k ∂P = 0)
    {ST : Matrix κ κ ℝ} (hST_psd : ST.PosSemidef)
    (hST_eq : ∀ k₁ k₂, ST k₁ k₂ = ∫ ω, Y ω k₁ * Y ω k₂ ∂P)
    {m α ℬ αp αs αl lmb CY Ctr Ccd Cp : ℝ} {T s l : ℕ}
    (hm : 8 ≤ m) (hα : 2 < α) (hCY : 0 ≤ CY) (hCtr : 0 ≤ Ctr) (hCcd : 0 ≤ Ccd) (hCp : 0 ≤ Cp)
    (hT_pos : (0 : ℝ) < (T : ℝ)) (hs_le : (T : ℝ) ^ αs ≤ 1 + (s : ℝ))
    (hl_le : (l : ℝ) ≤ (T : ℝ) ^ αl) (hNl : (N : ℝ) * ((l : ℝ) / (T : ℝ)) ≤ 2)
    (hcard : (Fintype.card κ : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    (hY_q : ∀ k, MemLp (fun ω ↦ Y ω k) (pOf (m / 2)) P ∧
      (eLpNorm (fun ω ↦ Y ω k) (pOf (m / 2)) P).toReal ≤ CY * (T : ℝ) ^ (α * ℬ))
    (htrunc_q : ∀ k, MemLp (fun ω ↦ Y ω k - Ys ω k) (pOf (m / 2)) P ∧
      (eLpNorm (fun ω ↦ Y ω k - Ys ω k) (pOf (m / 2)) P).toReal ≤
        Ctr * (T : ℝ) ^ (α * ℬ) / (1 + (s : ℝ)) ^ (α - 1))
    (hsmall_q : ∀ k, MemLp (fun ω ↦ Ys ω k - (∑ j : Fin N, Sblk j ω) k) (pOf (m / 2)) P ∧
      (eLpNorm (fun ω ↦ Ys ω k - (∑ j : Fin N, Sblk j ω) k) (pOf (m / 2)) P).toReal ≤
        2 * Ccd * (T : ℝ) ^ (α * ℬ) * (T : ℝ) ^ (αs / 2 - αl / 2))
    (hBsum_q : ∀ k, MemLp (fun ω ↦ (∑ j : Fin N, Sblk j ω) k) (pOf (m / 2)) P ∧
      (eLpNorm (fun ω ↦ (∑ j : Fin N, Sblk j ω) k) (pOf (m / 2)) P).toReal ≤
        Ccd * (T : ℝ) ^ (α * ℬ))
    (hSblk_q : ∀ j k, MemLp (fun ω ↦ Sblk j ω k) (pOf (m / 2)) P ∧
      (eLpNorm (fun ω ↦ Sblk j ω k) (pOf (m / 2)) P).toReal ≤
        Ccd * (T : ℝ) ^ (α * ℬ) * Real.sqrt ((l : ℝ) / (T : ℝ))) :
    let τ : ℝ := (T : ℝ) ^ (α * ℬ + lmb)
    sSup (Set.range fun z : ℝ ↦ |∫ ω, smoothMaxTest τ τ z (Y ω) ∂P -
      ∫ y, smoothMaxTest τ τ z y ∂multivariateGaussian 0 ST|) ≤
      mrdStepBound m α ℬ αp αs αl lmb CY Ctr Ccd Cp T := by
  intro τ; unfold mrdStepBound; dsimp only
  set q : ℝ := m / 2
  set K_G : ℝ := 1 + ((eLpNorm (id : ℝ → ℝ) (pOf q) (gaussianReal 0 1)).toReal) ^ 3
  have hq4 : 4 ≤ q := by dsimp [q]; linarith
  have hm_pos : 0 < m := by linarith
  have hq1 : (1 : ℝ≥0∞) ≤ pOf q := by simpa using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ q)
  have h2_le_q : (2 : ℝ≥0∞) ≤ pOf q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hT_pos _
  have hgB_pos : 0 < gBump := smoothMaxBumpDerivBound_pos
  let Bsum : Ω → ESpace κ := fun ω ↦ ∑ j : Fin N, Sblk j ω
  have hBm : AEMeasurable Bsum P := (Finset.measurable_sum _ fun j _ ↦ hSm j).aemeasurable
  let S_blk : Fin N → Matrix κ κ ℝ := fun j ↦
    Matrix.of fun k₁ k₂ ↦ ∫ ω, Sblk j ω k₁ * Sblk j ω k₂ ∂P
  have hSblk_2 : ∀ j k, MemLp (fun ω ↦ Sblk j ω k) 2 P := fun j k ↦
    (hSblk_q j k).1.mono_exponent h2_le_q
  have hcard_pow (r : ℝ) (hr : 0 ≤ r) :
      ((Fintype.card κ : ℝ)) ^ r ≤ (Cp + 1) ^ r * (T : ℝ) ^ (r * αp) := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (hcard.trans
      (mul_le_mul_of_nonneg_right (by linarith : Cp ≤ Cp + 1) (by positivity))) hr).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hT_pos.le, mul_comm αp r]
  have hs_pow : ((1 + (s : ℝ)) ^ (α - 1))⁻¹ ≤ (T : ℝ) ^ (-(α - 1) * αs) := by
    rw [← Real.rpow_neg (by linarith [Real.rpow_pos_of_pos hT_pos αs] : 0 ≤ 1 + (s : ℝ)),
      show -(α - 1) * αs = αs * -(α - 1) by ring, Real.rpow_mul hT_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hT_pos _) hs_le (by linarith)
  have htrunc_q' : ∀ k, MemLp (fun ω ↦ Y ω k - Ys ω k) (pOf q) P ∧
      (eLpNorm (fun ω ↦ Y ω k - Ys ω k) (pOf q) P).toReal ≤
        Ctr * (T : ℝ) ^ (α * ℬ) * (T : ℝ) ^ (-(α - 1) * αs) := fun k ↦
    ⟨(htrunc_q k).1, (htrunc_q k).2.trans (by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hs_pow (by positivity))⟩
  have hcov_diff : ∀ k₁ k₂ : κ, |(∑ j : Fin N, S_blk j) k₁ k₂ - ST k₁ k₂| ≤
      2 * (CY + Ccd) * Ctr * (T : ℝ) ^ (2 * α * ℬ - (α - 1) * αs) +
      4 * (CY + Ccd) * Ccd * (T : ℝ) ^ (2 * α * ℬ + αs / 2 - αl / 2) := fun k₁ k₂ ↦ by
    have hsum_cov : (∑ j : Fin N, S_blk j) k₁ k₂ = ∫ ω, Bsum ω k₁ * Bsum ω k₂ ∂P := by
      have hprod_eq : (fun ω ↦ Bsum ω k₁ * Bsum ω k₂) = fun ω ↦
          ∑ j₁ : Fin N, ∑ j₂ : Fin N, Sblk j₁ ω k₁ * Sblk j₂ ω k₂ := by
        ext ω; dsimp only [Bsum]; rw [euclidean_sum_apply, euclidean_sum_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      rw [hprod_eq, integral_finsetSum Finset.univ
        (f := fun j₁ ω ↦ ∑ j₂ : Fin N, Sblk j₁ ω k₁ * Sblk j₂ ω k₂)
        (fun j₁ _ ↦ integrable_finsetSum _ fun j₂ _ ↦
          (hSblk_2 j₁ k₁).integrable_mul (hSblk_2 j₂ k₂)), Matrix.sum_apply]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [integral_finsetSum Finset.univ (f := fun j₂ ω ↦ Sblk j₁ ω k₁ * Sblk j₂ ω k₂)
        (fun j₂ _ ↦ (hSblk_2 j₁ k₁).integrable_mul (hSblk_2 j₂ k₂)),
        Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ ?_) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · rfl
      · have hind12 : IndepFun (fun ω ↦ Sblk j₁ ω k₁) (fun ω ↦ Sblk j₂ ω k₂) P :=
          (hind.indepFun hne.symm).comp (EuclideanSpace.proj (𝕜 := ℝ) k₁).continuous.measurable
            (EuclideanSpace.proj (𝕜 := ℝ) k₂).continuous.measurable
        rw [hind12.integral_fun_mul_eq_mul_integral (hSblk_2 j₁ k₁).aestronglyMeasurable
          (hSblk_2 j₂ k₂).aestronglyMeasurable, hmean0 j₁ k₁, zero_mul]
    rw [hsum_cov, hST_eq k₁ k₂, abs_sub_comm]
    have hdiff_YB (k : κ) : (eLpNorm (fun ω ↦ Y ω k - Bsum ω k) (pOf q) P).toReal ≤
        Ctr * (T : ℝ) ^ (α * ℬ - (α - 1) * αs) +
        2 * Ccd * (T : ℝ) ^ (α * ℬ + αs / 2 - αl / 2) := by
      rw [show (fun ω ↦ Y ω k - Bsum ω k) =
          (fun ω ↦ Y ω k - Ys ω k) + fun ω ↦ Ys ω k - Bsum ω k by
        ext ω; simp only [Pi.add_apply]; ring]
      refine (eLpNorm_toReal_add_le hq1 (htrunc_q' k).1 (hsmall_q k).1).trans ?_
      have ht1 : Ctr * (T : ℝ) ^ (α * ℬ) * (T : ℝ) ^ (-(α - 1) * αs) =
          Ctr * (T : ℝ) ^ (α * ℬ - (α - 1) * αs) := by
        rw [mul_assoc, ← Real.rpow_add hT_pos]; congr 2; ring
      have ht2 : 2 * Ccd * (T : ℝ) ^ (α * ℬ) * (T : ℝ) ^ (αs / 2 - αl / 2) =
          2 * Ccd * (T : ℝ) ^ (α * ℬ + αs / 2 - αl / 2) := by
        rw [mul_assoc, ← Real.rpow_add hT_pos]; congr 2; ring
      linarith [(htrunc_q' k).2, (hsmall_q k).2]
    have hcs := abs_integral_mul_sub_mul_le (by linarith : 2 ≤ q)
      (hY_q k₁).1 (hY_q k₂).1 (hBsum_q k₁).1 (hBsum_q k₂).1
    have hY_le := (hY_q k₂).2.trans
      (mul_le_mul_of_nonneg_right (by linarith : CY ≤ CY + Ccd) (by positivity))
    have hB_le := (hBsum_q k₁).2.trans
      (mul_le_mul_of_nonneg_right (by linarith : Ccd ≤ CY + Ccd) (by positivity))
    refine (hcs.trans (add_le_add
      (mul_le_mul (hdiff_YB k₁) hY_le ENNReal.toReal_nonneg (by positivity))
      (mul_le_mul hB_le (hdiff_YB k₂) ENNReal.toReal_nonneg (by positivity)))).trans_eq ?_
    have hr1 : (T : ℝ) ^ (α * ℬ - (α - 1) * αs) * (T : ℝ) ^ (α * ℬ) =
        (T : ℝ) ^ (2 * α * ℬ - (α - 1) * αs) := by rw [← Real.rpow_add hT_pos]; congr 1; ring
    have hr2 : (T : ℝ) ^ (α * ℬ + αs / 2 - αl / 2) * (T : ℝ) ^ (α * ℬ) =
        (T : ℝ) ^ (2 * α * ℬ + αs / 2 - αl / 2) := by rw [← Real.rpow_add hT_pos]; congr 1; ring
    linear_combination 2 * (CY + Ccd) * Ctr * hr1 + 4 * (CY + Ccd) * Ccd * hr2
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨z, rfl⟩
  have h1q : 1 / q = 2 / m := by dsimp [q]; field_simp [hm_pos.ne']
  have h3q : 3 / q = 6 / m := by dsimp [q]; field_simp [hm_pos.ne']; ring
  have hstep12 {U₁ U₂ : Ω → ESpace κ} (hU₁ : AEMeasurable U₁ P) (hU₂ : AEMeasurable U₂ P)
      {C₀ r : ℝ} (e : ℝ) (hC₀ : 0 ≤ C₀) (he : (α * ℬ + lmb) + 2 / m * αp + α * ℬ + r = e)
      (hU : ∀ k, MemLp (fun ω ↦ U₁ ω k - U₂ ω k) (pOf q) P ∧
        (eLpNorm (fun ω ↦ U₁ ω k - U₂ ω k) (pOf q) P).toReal ≤
          C₀ * (T : ℝ) ^ (α * ℬ) * (T : ℝ) ^ r) :
      |∫ ω, smoothMaxTest τ τ z (U₁ ω) ∂P - ∫ ω, smoothMaxTest τ τ z (U₂ ω) ∂P| ≤
        gBump * (Cp + 1) ^ (2 / m) * C₀ * (T : ℝ) ^ e := by
    have hb := abs_integral_smoothMaxTest_sub_le_of_eLpNorm hU₁ hU₂ hτ_pos (by linarith) z hU
    rw [h1q] at hb; refine hb.trans ?_; dsimp only [τ]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hcard_pow (2 / m) (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
    rw [show gBump * (T : ℝ) ^ (α * ℬ + lmb) * ((Cp + 1) ^ (2 / m) * (T : ℝ) ^ (2 / m * αp)) *
      (C₀ * (T : ℝ) ^ (α * ℬ) * (T : ℝ) ^ r) = gBump * (Cp + 1) ^ (2 / m) * C₀ *
      ((T : ℝ) ^ (α * ℬ + lmb) * (T : ℝ) ^ (2 / m * αp) * (T : ℝ) ^ (α * ℬ) * (T : ℝ) ^ r) by ring]
    simp only [← Real.rpow_add hT_pos, he]
  have h1_z := hstep12 hYm hYsm (2 * α * ℬ + 2 * αp / m - (α - 1) * αs + lmb) hCtr (by ring)
    htrunc_q'
  have h2_z : |∫ ω, smoothMaxTest τ τ z (Ys ω) ∂P - ∫ ω, smoothMaxTest τ τ z (Bsum ω) ∂P| ≤
      2 * gBump * (Cp + 1) ^ (2 / m) * Ccd *
        (T : ℝ) ^ (2 * α * ℬ + 2 * αp / m + αs / 2 - αl / 2 + lmb) :=
    (hstep12 hYsm hBm (2 * α * ℬ + 2 * αp / m + αs / 2 - αl / 2 + lmb)
      (mul_nonneg zero_le_two hCcd) (by ring) hsmall_q).trans_eq (by ring)
  have h3_z : |∫ ω, smoothMaxTest τ τ z (Bsum ω) ∂P -
      ∫ y, smoothMaxTest τ τ z y ∂multivariateGaussian 0 (∑ j : Fin N, S_blk j)| ≤
      6 * gBump * K_G * (Cp + 1) ^ (6 / m) * Ccd ^ 3 *
        (T : ℝ) ^ (6 * α * ℬ + 6 * αp / m + αl / 2 - 1 / 2 + 3 * lmb) := by
    set Bj : ℝ := Ccd * (T : ℝ) ^ (α * ℬ) * Real.sqrt ((l : ℝ) / (T : ℝ))
    have hlind := abs_integral_smoothMaxTest_blockSum_sub_gaussian_le hSm hind hmean0 hq4 hτ_pos z
      hSblk_q
    rw [h3q] at hlind
    have hsq_lT : Real.sqrt ((l : ℝ) / (T : ℝ)) ≤ (T : ℝ) ^ (αl / 2 - 1 / 2) := by
      refine (Real.sqrt_le_sqrt (by
        rwa [div_le_iff₀ hT_pos, ← Real.rpow_add_one hT_pos.ne', sub_add_cancel])).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; congr 1; ring
    have hVB3 : (N : ℝ) * Bj ^ 3 ≤
        2 * Ccd ^ 3 * (T : ℝ) ^ (3 * α * ℬ) * (T : ℝ) ^ (αl / 2 - 1 / 2) := by
      set u : ℝ := (l : ℝ) / (T : ℝ)
      have hu : Real.sqrt u ^ 3 = u * Real.sqrt u := by
        rw [pow_succ (Real.sqrt u) 2, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hT_pos.le)]
      have hT3 : ((T : ℝ) ^ (α * ℬ)) ^ 3 = (T : ℝ) ^ (3 * α * ℬ) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hT_pos.le, Nat.cast_ofNat]; congr 1; ring
      rw [show (N : ℝ) * Bj ^ 3 = Ccd ^ 3 * (T : ℝ) ^ (3 * α * ℬ) * ((N : ℝ) * u) * Real.sqrt u by
        rw [show Bj = Ccd * (T : ℝ) ^ (α * ℬ) * Real.sqrt u from rfl, mul_pow, mul_pow, hT3, hu]
        ring]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hNl (by positivity)) hsq_lT
        (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
    have hτ3 : τ ^ 3 = (T : ℝ) ^ (3 * α * ℬ + 3 * lmb) := by
      dsimp [τ]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hT_pos.le, Nat.cast_ofNat]
      congr 1; ring
    have hK_G_nn : 0 ≤ K_G := by dsimp [K_G]; positivity
    refine hlind.trans ?_
    rw [show 3 * gBump * K_G * τ ^ 3 * (N : ℝ) * (Fintype.card κ : ℝ) ^ (6 / m) * Bj ^ 3 =
      3 * gBump * K_G * τ ^ 3 * (Fintype.card κ : ℝ) ^ (6 / m) * ((N : ℝ) * Bj ^ 3) by ring, hτ3]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hcard_pow (6 / m) (by positivity))
      (by positivity)) hVB3 (by positivity) (by positivity)).trans_eq ?_
    rw [show 3 * gBump * K_G * (T : ℝ) ^ (3 * α * ℬ + 3 * lmb) *
      ((Cp + 1) ^ (6 / m) * (T : ℝ) ^ (6 / m * αp)) *
      (2 * Ccd ^ 3 * (T : ℝ) ^ (3 * α * ℬ) * (T : ℝ) ^ (αl / 2 - 1 / 2)) =
      6 * gBump * K_G * (Cp + 1) ^ (6 / m) * Ccd ^ 3 *
      ((T : ℝ) ^ (3 * α * ℬ + 3 * lmb) * (T : ℝ) ^ (6 / m * αp) *
      (T : ℝ) ^ (3 * α * ℬ) * (T : ℝ) ^ (αl / 2 - 1 / 2)) by ring]
    simp only [← Real.rpow_add hT_pos]; congr 2; ring
  have h4_z : |∫ y, smoothMaxTest τ τ z y ∂multivariateGaussian 0 (∑ j : Fin N, S_blk j) -
      ∫ y, smoothMaxTest τ τ z y ∂multivariateGaussian 0 ST| ≤
      4 * gBump * (CY + Ccd) * Ctr * (T : ℝ) ^ (4 * α * ℬ + 2 * lmb - (α - 1) * αs) +
      8 * gBump * (CY + Ccd) * Ccd * (T : ℝ) ^ (4 * α * ℬ + αs / 2 - αl / 2 + 2 * lmb) := by
    have hslep := ProbabilityTheory.abs_integral_smoothMaxTest_sub_multivariateGaussian_le
      (Matrix.posSemidef_sum Finset.univ fun j _ ↦ (posSemidef_of_integral_mul (hSblk_2 j)).1)
      hST_psd (Δ := 2 * (CY + Ccd) * Ctr * (T : ℝ) ^ (2 * α * ℬ - (α - 1) * αs) +
        4 * (CY + Ccd) * Ccd * (T : ℝ) ^ (2 * α * ℬ + αs / 2 - αl / 2))
      (by positivity) hcov_diff hτ_pos hτ_pos z
    have hτ2 : τ ^ 2 + τ * τ = 2 * (T : ℝ) ^ (2 * α * ℬ + 2 * lmb) := by
      have hsq : τ ^ 2 = (T : ℝ) ^ (2 * α * ℬ + 2 * lmb) := by
        dsimp [τ]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hT_pos.le, Nat.cast_ofNat]
        congr 1; ring
      rw [← sq, hsq]; ring
    refine hslep.trans_eq ?_; rw [hτ2]
    have hr4 : (T : ℝ) ^ (2 * α * ℬ - (α - 1) * αs) * (T : ℝ) ^ (2 * α * ℬ + 2 * lmb) =
        (T : ℝ) ^ (4 * α * ℬ + 2 * lmb - (α - 1) * αs) := by
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    have hr5 : (T : ℝ) ^ (2 * α * ℬ + αs / 2 - αl / 2) * (T : ℝ) ^ (2 * α * ℬ + 2 * lmb) =
        (T : ℝ) ^ (4 * α * ℬ + αs / 2 - αl / 2 + 2 * lmb) := by
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    linear_combination 4 * gBump * (CY + Ccd) * Ctr * hr4 + 8 * gBump * (CY + Ccd) * Ccd * hr5
  set IY := ∫ ω, smoothMaxTest τ τ z (Y ω) ∂P
  set IYs := ∫ ω, smoothMaxTest τ τ z (Ys ω) ∂P
  set IB := ∫ ω, smoothMaxTest τ τ z (Bsum ω) ∂P
  set IGb := ∫ y, smoothMaxTest τ τ z y ∂multivariateGaussian 0 (∑ j : Fin N, S_blk j)
  set IG := ∫ y, smoothMaxTest τ τ z y ∂multivariateGaussian 0 ST
  have htri : |IY - IG| ≤ |IY - IYs| + |IYs - IB| + |IB - IGb| + |IGb - IG| := by
    rw [show IY - IG = (IY - IYs) + (IYs - IB) + (IB - IGb) + (IGb - IG) by ring]
    linarith [abs_add_le ((IY - IYs) + (IYs - IB) + (IB - IGb)) (IGb - IG),
      abs_add_le ((IY - IYs) + (IYs - IB)) (IB - IGb), abs_add_le (IY - IYs) (IYs - IB)]
  linarith [htri, h1_z, h2_z, h3_z, h4_z]

/-- **High-dimensional Gaussian approximation for medium range dependent causal arrays.** -/
theorem gaussian_approx_of_isMediumRangeDependent {E : Type*} [MeasurableSpace E]
    {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, DecidableEq (ι T)] [∀ T, Nonempty (ι T)]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {G : ∀ T, ℤ → ι T → (ℕ → E) → ℝ} {m α ℬ αp αs αl c : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hαp : 0 ≤ αp) (hc : 0 < c)
    (hG : IsMediumRangeDependent μ G (m / 2) (α - 1) (α * ℬ))
    (hp₁ : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    (hvar : ∀ᶠ T in atTop, ∀ k : ι T, c ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), causalProcess (G T i k) i ω)
      2 (Measure.infinitePi (μ T))).toReal)
    (hexp : GaussianApproxExponentCond m α ℬ αp αs αl) :
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(Measure.infinitePi (μ T)).real {ω | Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ |(Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            causalProcess (G T i k) i ω|) ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix (Measure.infinitePi (μ T))
          (fun i k ↦ causalProcess (G T i k) i) T)).real
          {y | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |y k|) ≤ x}|))
      atTop (𝓝 0) := by
  set q : ℝ := m / 2 with hq_def
  have hq1 : (1 : ℝ≥0∞) ≤ pOf q := by simpa using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ q)
  have h2_le_q : (2 : ℝ≥0∞) ≤ pOf q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨_, _, hβ₀, hg_meas, hmem_all, hmean_all, _, _, _⟩ := isMediumRangeDependent_iff.mp hG
  obtain ⟨CY, hCY, hCY_ev⟩ := mediumRangeDependent_linearComb_bound hG
  obtain ⟨Ctr, hCtr, hCtr_ev⟩ := mediumRangeDependent_linearComb_condExp_bound hG
  obtain ⟨Ccd, hCcd, hCcd_ev⟩ := eLpNorm_sum_condExp_of_isMediumRangeDependent hG
  obtain ⟨Cp, hCp, hCp_ev⟩ := hp₁
  obtain ⟨hαs_pos, hαsl, hαl_lt1, _, _, _, _, _⟩ := gaussianApproxExponentCond_iff.mp hexp
  obtain ⟨lmb, hlmb, he1, he2, he3, he4, he5⟩ := hexp.exists_slack
  let sN : ℕ → ℕ := fun T ↦ Nat.floor ((T : ℝ) ^ αs)
  let lN : ℕ → ℕ := fun T ↦ Nat.floor ((T : ℝ) ^ αl)
  let τN : ℕ → ℝ := fun T ↦ (T : ℝ) ^ (α * ℬ + lmb)
  let LN : ℕ → ℝ := fun T ↦ max 2 ((CY + 1) * (T : ℝ) ^ (α * ℬ))
  let tN : ℕ → ℝ := fun T ↦ (τN T)⁻¹ + Real.log (2 * Fintype.card (ι T)) / τN T
  set Ct : ℝ := 1 + |Real.log (2 * (Cp + 1))| + αp
  have hanti_lim : Tendsto (fun T ↦ gaussianMaxAntiConcConst c *
      (LN T * tN T * (1 + Real.sqrt (Real.log (Fintype.card (ι T))) +
        Real.sqrt |Real.log (tN T)| + Real.sqrt (Real.log (LN T))))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_antiConc_bound (C₂ := Ct) hβ₀ hαp
      (by linarith : α * ℬ < α * ℬ + lmb) hCY hCp hCp_ev
      (eventually_ge_atTop 1 |>.mono fun T hT1 ↦ ⟨lt_of_lt_of_le one_lt_two (le_max_left _ _), by
        have : (1 : ℝ) ≤ (T : ℝ) ^ (α * ℬ) := Real.one_le_rpow (by exact_mod_cast hT1) hβ₀
        exact max_le (by nlinarith) (by nlinarith)⟩)
      one_pos (by positivity) (by
        filter_upwards [eventually_ge_atTop 1, hCp_ev] with T hT1 hcardT
        have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
        have hcard1 : (1 : ℝ) ≤ (Fintype.card (ι T) : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
        have hτ_inv : (τN T)⁻¹ = (T : ℝ) ^ (-(α * ℬ + lmb)) := by
          dsimp [τN]; rw [← Real.rpow_neg hT_pos.le]
        refine ⟨by
          dsimp only [tN]; rw [one_mul, ← hτ_inv]
          exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (by linarith)) (by positivity)),
          ?_⟩
        have h1 := Real.log_le_log (by positivity)
          (show 2 * (Fintype.card (ι T) : ℝ) ≤ 2 * (Cp + 1) * (T : ℝ) ^ αp by
            nlinarith [Real.rpow_nonneg hT_pos.le αp])
        rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hT_pos _).ne',
          Real.log_rpow hT_pos] at h1
        have hnum : 1 + Real.log (2 * Fintype.card (ι T)) ≤ Ct * (1 + Real.log (T : ℝ)) := by
          nlinarith [Real.log_nonneg (by exact_mod_cast hT1 : (1 : ℝ) ≤ T),
            le_abs_self (Real.log (2 * (Cp + 1))), abs_nonneg (Real.log (2 * (Cp + 1)))]
        rw [show tN T = (1 + Real.log (2 * Fintype.card (ι T))) * (τN T)⁻¹ by dsimp [tN]; ring,
          hτ_inv]
        exact mul_le_mul_of_nonneg_right hnum (by positivity))
      ).const_mul (gaussianMaxAntiConcConst c)
  have hlim_sum : Tendsto (fun T : ℕ ↦
      gaussianMaxAntiConcConst c * (LN T * tN T * (1 + Real.sqrt (Real.log (Fintype.card (ι T))) +
        Real.sqrt |Real.log (tN T)| + Real.sqrt (Real.log (LN T)))) +
      mrdStepBound m α ℬ αp αs αl lmb CY Ctr Ccd Cp T) atTop (𝓝 0) := by
    unfold mrdStepBound
    simpa using hanti_lim.add (((((tendsto_const_mul_rpow_neg he1).add
      (tendsto_const_mul_rpow_neg he2)).add (tendsto_const_mul_rpow_neg he3)).add
      (tendsto_const_mul_rpow_neg he4)).add (tendsto_const_mul_rpow_neg he5))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ sSup_range_abs_nonneg) ?_ hlim_sum
  filter_upwards [eventually_ge_atTop 2, hCY_ev, hCtr_ev, hCcd_ev, hCp_ev, hvar,
    ((tendsto_rpow_atTop hαs_pos).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2),
    ((tendsto_rpow_atTop (hαs_pos.trans hαsl)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2),
    (tendsto_const_mul_rpow_neg (C := 2) (sub_neg.mpr hαl_lt1)).eventually
      (gt_mem_nhds one_pos)] with T hT2 hCY_T hCtr_T hCcd_T hCp_T hvar_T hs2 hl2 hsl_T
  have hT1 : 1 ≤ T := by omega
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  set P : Measure (ℤ → E) := Measure.infinitePi (μ T)
  let Z : ℤ → ι T → (ℤ → E) → ℝ := fun i k ↦ causalProcess (G T i k) i
  let Zs : ℤ → ι T → (ℤ → E) → ℝ := fun i k ↦ P[Z i k | finiteLagSigma E i (sN T)]
  let ST : Matrix (ι T) (ι T) ℝ := normalizedSumCovMatrix P Z T
  have hZ_2 : ∀ i k, MemLp (Z i k) 2 P := fun i k ↦ (hmem_all T i k).mono_exponent h2_le_q
  have hST_psd : ST.PosSemidef := posSemidef_normalizedSumCovMatrix P T fun i _ k ↦ hZ_2 i k
  let Y : (ℤ → E) → ESpace (ι T) := fun ω ↦ WithLp.toLp 2 fun k ↦
    (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Z i k ω
  let Ys : (ℤ → E) → ESpace (ι T) := fun ω ↦ WithLp.toLp 2 fun k ↦
    (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ), Zs i k ω
  have hY_m : Measurable Y := (@WithLp.measurable_toLp 2 (ι T → ℝ)).comp (measurable_pi_iff.mpr
    fun k ↦ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (hg_meas T i k).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)))
  have hYs_m : Measurable Ys := measurable_toLp_sum_of_le _ _
    (fun i _ ↦ finiteLagSigma_le E i (sN T)) (fun _ _ _ ↦ stronglyMeasurable_condExp.measurable)
  have hsq_inv : ∑ _i ∈ Finset.Icc (1 : ℤ) (T : ℤ), ((Real.sqrt (T : ℝ))⁻¹) ^ 2 = 1 := by
    have hcI : (Finset.Icc (1 : ℤ) (T : ℤ)).card = T := by rw [Int.card_Icc]; omega
    rw [Finset.sum_const, hcI, nsmul_eq_mul, inv_pow, Real.sq_sqrt hT_pos.le,
      mul_inv_cancel₀ hT_pos.ne']
  have hY_q : ∀ k : ι T, MemLp (fun ω ↦ Y ω k) (pOf q) P ∧
      (eLpNorm (fun ω ↦ Y ω k) (pOf q) P).toReal ≤ CY * (T : ℝ) ^ (α * ℬ) := fun k ↦ by
    rw [show (fun ω ↦ Y ω k) = ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * Z i k ω by
      ext ω; simp [Y, Finset.mul_sum, Finset.sum_apply]]
    exact ⟨memLp_finsetSum' _ fun i _ ↦ (hmem_all T i k).const_mul _,
      by simpa only [hsq_inv, Real.sqrt_one, mul_one] using hCY_T k fun _ ↦ (Real.sqrt (T : ℝ))⁻¹⟩
  have hdiagT : ∀ k : ι T, c ≤ Real.sqrt (ST k k) ∧ Real.sqrt (ST k k) ≤ LN T := fun k ↦ by
    dsimp only [ST]; rw [sqrt_normalizedSumCovMatrix_diag_eq_eLpNorm P hT1 k fun i _ ↦ hZ_2 i k]
    exact ⟨hvar_T k, ((ENNReal.toReal_mono (hY_q k).1.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le h2_le_q)).trans (hY_q k).2).trans
      ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (le_max_right _ _))⟩
  have hkol := ProbabilityTheory.sSup_abs_kolmogorov_sup'_abs_sub_le_of_smoothMaxTest (P := P) hc
    hST_psd (lt_of_lt_of_le one_lt_two (le_max_left _ _)) hdiagT hY_m.aemeasurable
    (Real.rpow_pos_of_pos hT_pos (α * ℬ + lmb)) (Real.rpow_pos_of_pos hT_pos (α * ℬ + lmb))
  have hs1 : 1 ≤ sN T := (by omega : 1 ≤ 2).trans (Nat.le_floor hs2)
  have hl1 : 1 ≤ lN T := (by omega : 1 ≤ 2).trans (Nat.le_floor hl2)
  have hsl_le_T : sN T + lN T ≤ T := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add]
    have hmul : 2 * (T : ℝ) ^ αl < (T : ℝ) := by
      have := mul_lt_mul_of_pos_right hsl_T hT_pos
      rwa [one_mul, mul_assoc, ← Real.rpow_add_one hT_pos.ne', sub_add_cancel] at this
    linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (T : ℝ) ^ αs),
      Nat.floor_le (by positivity : (0 : ℝ) ≤ (T : ℝ) ^ αl),
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT1 : (1 : ℝ) ≤ T) hαsl.le]
  set V₀ : ℕ := numBlocks (sN T) (lN T) T
  let Sblk : Fin V₀ → (ℤ → E) → ESpace (ι T) := fun j ω ↦ WithLp.toLp 2 fun k ↦
    (Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ bigBlock (sN T) (lN T) T j, Zs i k ω
  let K_int : Fin V₀ → Set ℤ := fun j ↦
    Set.Icc (((j.1 * (sN T + lN T) + 1 : ℕ) : ℤ) - (sN T : ℤ))
      ((j.1 * (sN T + lN T) + lN T : ℕ) : ℤ)
  have hK_disj : ∀ j₁ j₂ : Fin V₀, j₁ ≠ j₂ → Disjoint (K_int j₁) (K_int j₂) := by
    have hlt_disj {a b : Fin V₀} (h : a.1 < b.1) : Disjoint (K_int a) (K_int b) := by
      rw [Set.disjoint_left]; intro r ha hb; simp only [K_int, Set.mem_Icc] at ha hb
      have : a.1 * (sN T + lN T) + (sN T + lN T) ≤ b.1 * (sN T + lN T) := by
        linarith [Nat.mul_le_mul_right (sN T + lN T) h]
      omega
    intro j₁ j₂ hne
    exact (lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).elim hlt_disj fun h ↦ (hlt_disj h).symm
  have hSblk_blk : ∀ j : Fin V₀,
      Measurable[TauCeti.Probability.blockSigma (fun r (x : ℤ → E) ↦ x r) (K_int j)] (Sblk j) :=
    fun j ↦ measurable_toLp_sum_of_le _ _ (fun i hi ↦ by
      rw [finiteLagSigma_def]; refine TauCeti.Probability.blockSigma_mono fun r hr ↦ ?_
      simp only [Set.mem_Icc, K_int] at hr ⊢; simp only [bigBlock, Finset.mem_Icc] at hi
      have := Nat.min_le_left (j.1 * (sN T + lN T) + lN T) T; omega)
      (fun _ _ _ ↦ stronglyMeasurable_condExp.measurable)
  have hSblk_m : ∀ j : Fin V₀, Measurable (Sblk j) := fun j ↦
    (hSblk_blk j).mono (TauCeti.Probability.blockSigma_le _ fun r _ ↦ measurable_pi_apply r) le_rfl
  have hind_blk : iIndepFun Sblk P := iIndepFun_of_measurable_blockSigma (μ T) hK_disj hSblk_blk
  have hSblk_q : ∀ (j : Fin V₀) (k : ι T), MemLp (fun ω ↦ Sblk j ω k) (pOf q) P ∧
      (eLpNorm (fun ω ↦ Sblk j ω k) (pOf q) P).toReal ≤
        Ccd * (T : ℝ) ^ (α * ℬ) * Real.sqrt ((lN T : ℝ) / (T : ℝ)) := fun j k ↦ by
    obtain ⟨hmem, hle⟩ := hCcd_T (bigBlock (sN T) (lN T) T j) k (sN T)
    exact ⟨hmem, hle.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (by exact_mod_cast card_bigBlock_le (sN T) (lN T) T j) hT_pos.le))
      (by positivity))⟩
  have hmeanP (i : ℤ) (k : ι T) : ∫ ω, Z i k ω ∂P = 0 := hmean_all T i k
  have hSblk_mean : ∀ j k, ∫ ω, Sblk j ω k ∂P = 0 := fun j k ↦ by
    dsimp only [Sblk, WithLp.toLp]
    rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ integrable_condExp,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [integral_condExp (finiteLagSigma_le E i (sN T)), hmeanP i k], mul_zero]
  have htrunc_q : ∀ k : ι T, MemLp (fun ω ↦ Y ω k - Ys ω k) (pOf q) P ∧
      (eLpNorm (fun ω ↦ Y ω k - Ys ω k) (pOf q) P).toReal ≤
        Ctr * (T : ℝ) ^ (α * ℬ) / (1 + (sN T : ℝ)) ^ (α - 1) := fun k ↦ by
    rw [show (fun ω ↦ Y ω k - Ys ω k) = ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
        fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ * (Z i k ω - Zs i k ω) by
      ext ω; simp [Y, Ys, Finset.mul_sum, Finset.sum_apply, ← Finset.sum_sub_distrib, mul_sub]]
    refine ⟨memLp_finsetSum' _ fun i _ ↦
      ((hmem_all T i k).sub ((hmem_all T i k).condExp hq1)).const_mul _, ?_⟩
    rw [le_div_iff₀' (Real.rpow_pos_of_pos (by positivity) _)]
    simpa only [hsq_inv, Real.sqrt_one, mul_one] using hCtr_T k (fun _ ↦ (Real.sqrt (T : ℝ))⁻¹) _
  have hVl_le : (V₀ : ℝ) * ((lN T : ℝ) / (T : ℝ)) ≤ 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hT_pos]
    exact_mod_cast (Nat.mul_le_mul_left V₀ (Nat.le_add_left _ _)).trans
      (numBlocks_mul_le_two_mul hsl_le_T)
  have hsmall_ratio : Real.sqrt (((smallUnion (sN T) (lN T) T).card : ℝ) / (T : ℝ)) ≤
      2 * (T : ℝ) ^ (αs / 2 - αl / 2) := by
    have hc : ((smallUnion (sN T) (lN T) T).card : ℝ) ≤ (V₀ : ℝ) * (sN T : ℝ) := by
      exact_mod_cast card_smallUnion_le (by omega : 1 ≤ sN T + lN T)
    have hl2' : (2 : ℝ) ≤ (T : ℝ) ^ αl := hl2
    have hV_le : (V₀ : ℝ) ≤ 4 * (T : ℝ) / (T : ℝ) ^ αl := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hT_pos _)]
      have hl_lo : (1 / 2 : ℝ) * (T : ℝ) ^ αl ≤ (lN T : ℝ) := by
        linarith [Nat.sub_one_lt_floor ((T : ℝ) ^ αl)]
      have hVl2 : (V₀ : ℝ) * (lN T : ℝ) ≤ 2 * (T : ℝ) := by
        have h := hVl_le; rw [← mul_div_assoc] at h; exact (div_le_iff₀ hT_pos).mp h
      calc (V₀ : ℝ) * (T : ℝ) ^ αl ≤ (V₀ : ℝ) * (2 * (lN T : ℝ)) := by gcongr; linarith
        _ ≤ 4 * (T : ℝ) := by linarith
    have hcard_le : ((smallUnion (sN T) (lN T) T).card : ℝ) / (T : ℝ) ≤
        (2 * (T : ℝ) ^ (αs / 2 - αl / 2)) ^ 2 := by
      refine (div_le_div_of_nonneg_right (hc.trans (mul_le_mul hV_le
        (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity))) hT_pos.le).trans_eq ?_
      rw [show ((4 * (T : ℝ) / (T : ℝ) ^ αl) * (T : ℝ) ^ αs) / (T : ℝ) =
        4 * ((T : ℝ) ^ αs * ((T : ℝ) ^ αl)⁻¹) by field_simp [hT_pos.ne'],
        ← Real.rpow_neg hT_pos.le, ← Real.rpow_add hT_pos, mul_pow,
        ← Real.rpow_natCast ((T : ℝ) ^ _) 2, ← Real.rpow_mul hT_pos.le]
      norm_num; ring_nf
    exact (Real.sqrt_le_sqrt hcard_le).trans_eq (Real.sqrt_sq (by positivity))
  have hsmall_q : ∀ k : ι T,
      MemLp (fun ω ↦ Ys ω k - (∑ j : Fin V₀, Sblk j ω) k) (pOf q) P ∧
      (eLpNorm (fun ω ↦ Ys ω k - (∑ j : Fin V₀, Sblk j ω) k) (pOf q) P).toReal ≤
        2 * Ccd * (T : ℝ) ^ (α * ℬ) * (T : ℝ) ^ (αs / 2 - αl / 2) := fun k ↦ by
    have hfn : (fun ω ↦ Ys ω k - (∑ j : Fin V₀, Sblk j ω) k) = fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        ∑ i ∈ smallUnion (sN T) (lN T) T, Zs i k ω := by
      ext ω; dsimp only [Ys, Sblk]; rw [euclidean_sum_apply]
      have hpart := sum_smallUnion_add_sum_bigBlock (sN T) (lN T) T (fun i ↦ Zs i k ω)
      simp only [← Finset.mul_sum]; linarith [congrArg ((Real.sqrt (T : ℝ))⁻¹ * ·) hpart]
    rw [hfn]; obtain ⟨hmem, hle⟩ := hCcd_T (smallUnion (sN T) (lN T) T) k (sN T)
    exact ⟨hmem, hle.trans ((mul_le_mul_of_nonneg_left hsmall_ratio (by positivity)).trans_eq
      (by ring))⟩
  have hBsum_q : ∀ k : ι T, MemLp (fun ω ↦ (∑ j : Fin V₀, Sblk j ω) k) (pOf q) P ∧
      (eLpNorm (fun ω ↦ (∑ j : Fin V₀, Sblk j ω) k) (pOf q) P).toReal ≤
        Ccd * (T : ℝ) ^ (α * ℬ) := fun k ↦ by
    have hfn : (fun ω ↦ (∑ j : Fin V₀, Sblk j ω) k) = fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        ∑ i ∈ bigUnion (sN T) (lN T) T, Zs i k ω := by
      ext ω; dsimp only [bigUnion, Sblk]
      rw [euclidean_sum_apply, Finset.sum_biUnion pairwiseDisjoint_bigBlock, Finset.mul_sum]
    rw [hfn]; obtain ⟨hmem, hle⟩ := hCcd_T (bigUnion (sN T) (lN T) T) k (sN T)
    have hcard_le : ((bigUnion (sN T) (lN T) T).card : ℝ) / (T : ℝ) ≤ 1 := by
      rw [div_le_one hT_pos]
      have hc := Finset.card_le_card (bigUnion_subset_Icc (s := sN T) (l := lN T) (T := T))
      rw [Int.card_Icc] at hc; exact_mod_cast (by omega : (bigUnion (sN T) (lN T) T).card ≤ T)
    exact ⟨hmem, hle.trans ((mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hcard_le).trans_eq Real.sqrt_one)
      (by positivity)).trans_eq (mul_one _))⟩
  have hsSup_test := sSup_smoothMaxTest_mrd_step_le hY_m.aemeasurable hYs_m.aemeasurable hSblk_m
    hind_blk hSblk_mean hST_psd
    (fun k₁ k₂ ↦ normalizedSumCovMatrix_eq_integral_mul P hT1 k₁ k₂
      (fun i _ ↦ hZ_2 i k₁) (fun i _ ↦ hZ_2 i k₂))
    (lmb := lmb) hm hα hCY hCtr hCcd hCp hT_pos
    (by linarith [Nat.lt_floor_add_one ((T : ℝ) ^ αs)]) (Nat.floor_le (by positivity))
    hVl_le hCp_T hY_q htrunc_q hsmall_q hBsum_q hSblk_q
  refine hkol.trans ?_; dsimp only [τN, tN] at hkol hsSup_test ⊢
  linarith [hsSup_test]

/-- **Theorem 1 (`\label{lemma.Gaussian}`, canonical Gaussian measure form).** -/
theorem gaussian_approx_quadraticLinearComb {E : Type*} [MeasurableSpace E]
    {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, DecidableEq (ι T)] [∀ T, Nonempty (ι T)]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {m α ℬ αp αs αl c : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hℬ : 0 ≤ ℬ) (hαp : 0 ≤ αp) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m α)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ ℬ)
    (a : ∀ T, ι T → Fin (d T + 1) → ℝ)
    (ha : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T, ∑ j : Fin (d T + 1), (a T k j) ^ 2 ≤ Ca ^ 2)
    (hp₁ : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    (hvar : ∀ᶠ T in atTop, ∀ k : ι T, c ≤ (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i ω)
      2 (Measure.infinitePi (μ T))).toReal)
    (hexp : GaussianApproxExponentCond m α ℬ αp αs αl) :
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(Measure.infinitePi (μ T)).real {ω | Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ |(Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i ω|) ≤ x} -
        (multivariateGaussian 0 (normalizedSumCovMatrix (Measure.infinitePi (μ T))
          (fun i k ↦ causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i)
          T)).real {y | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |y k|) ≤ x}|))
      atTop (𝓝 0) :=
  gaussian_approx_of_isMediumRangeDependent hm hα hαp hc
    (isMediumRangeDependent_quadraticLinearComb hm hα hℬ hX d hd a ha) hp₁ hvar hexp

/-- **Theorem 1 (`\label{lemma.Gaussian}`, `HasLaw` form matching `\eqref{eq.delta_prob}`).** -/
theorem gaussian_approx_quadraticLinearComb_hasLaw {E : Type*} [MeasurableSpace E]
    {Ω' : ℕ → Type*} [∀ T, MeasurableSpace (Ω' T)] (P' : ∀ T, Measure (Ω' T))
    {ι : ℕ → Type*} [∀ T, Fintype (ι T)] [∀ T, DecidableEq (ι T)] [∀ T, Nonempty (ι T)]
    {μ : ℕ → ℤ → Measure E} [∀ T i, IsProbabilityMeasure (μ T i)]
    {g : ℕ → ℤ → (ℕ → E) → ℝ} {ξ : ∀ T, Ω' T → EuclideanSpace ℝ (ι T)}
    {m α ℬ αp αs αl c : ℝ}
    (hm : 8 ≤ m) (hα : 2 < α) (hℬ : 0 ≤ ℬ) (hαp : 0 ≤ αp) (hc : 0 < c)
    (hX : IsShortRangeDependentScalar μ g m α)
    (d : ℕ → ℕ) (hd : ∃ Cd ≥ 0, ∀ᶠ T in atTop, (d T : ℝ) ≤ Cd * (T : ℝ) ^ ℬ)
    (a : ∀ T, ι T → Fin (d T + 1) → ℝ)
    (ha : ∃ Ca ≥ 0, ∀ᶠ T in atTop, ∀ k : ι T, ∑ j : Fin (d T + 1), (a T k j) ^ 2 ≤ Ca ^ 2)
    (hp₁ : ∃ Cp ≥ 0, ∀ᶠ T in atTop, (Fintype.card (ι T) : ℝ) ≤ Cp * (T : ℝ) ^ αp)
    (hvar : ∀ᶠ T in atTop, ∀ k : ι T, c < (eLpNorm (fun ω ↦ (Real.sqrt (T : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
          causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i ω)
      2 (Measure.infinitePi (μ T))).toReal)
    (hξ : ∀ᶠ T in atTop, HasLaw (ξ T) (multivariateGaussian 0
      (normalizedSumCovMatrix (Measure.infinitePi (μ T))
        (fun i k ↦ causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i) T))
      (P' T))
    (hexp : GaussianApproxExponentCond m α ℬ αp αs αl) :
    Tendsto (fun T ↦ sSup (Set.range fun x : ℝ ↦
      |(Measure.infinitePi (μ T)).real {ω | Finset.univ.sup' Finset.univ_nonempty
          (fun k ↦ |(Real.sqrt (T : ℝ))⁻¹ * ∑ i ∈ Finset.Icc (1 : ℤ) (T : ℤ),
            causalProcess (quadraticCombFunctional (g T) (μ T) (d T) (a T k) i) i ω|) ≤ x} -
        (P' T).real {ω' | Finset.univ.sup' Finset.univ_nonempty (fun k ↦ |ξ T ω' k|) ≤ x}|))
      atTop (𝓝 0) :=
  tendsto_sSup_kolmogorov_hasLaw_congr _ P'
    (gaussian_approx_quadraticLinearComb hm hα hℬ hαp hc hX d hd a ha hp₁
      (hvar.mono fun _ hT k ↦ (hT k).le) hexp) hξ

end GaussianApproximation

end Papers.arxiv_2110_14067
