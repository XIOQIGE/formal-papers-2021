module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Jessie Jeng, "Estimating The Proportion
   of Signal Variables Under Arbitrary Covariance Dependence", arXiv:2102.09053 (v1),
   https://arxiv.org/abs/2102.09053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GaussianTail
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.HasLaw

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for Signal Proportion Estimation Under Arbitrary Covariance Dependence

This module defines the statistical model, empirical tail processes, bounding-function
estimators, discretized grid estimators, mean absolute correlation (MAC), and adaptive
proportion estimator from X. Jessie Jeng, *Estimating The Proportion of Signal Variables Under
Arbitrary Covariance Dependence* (`arXiv:2102.09053v1`).

## Main declarations

* `Papers.arxiv_2102_09053.signalProp`: true signal proportion `π = |I₁| / p`.
* `Papers.arxiv_2102_09053.IsSignalMixtureModel`: inverse-normal transformed two-component
  mixture model (`def:modelZ`) with joint null distribution `W`.
* `Papers.arxiv_2102_09053.empTailProp`: empirical two-sided tail proportion `F̄_p(t)` /
  `W̄_p(t)`.
* `Papers.arxiv_2102_09053.nullStat`: normalized supremum null fluctuation `V_{p, δ}`
  (`def:Vp`).
* `Papers.arxiv_2102_09053.hatPiDelta`: lower-bound signal proportion estimator `π̂_δ`
  (`def:MR`).
* `Papers.arxiv_2102_09053.meanAbsCorr`: mean absolute correlation `ρ̄_S` (`def:bar_rho`).
* `Papers.arxiv_2102_09053.discreteGrid`, `Papers.arxiv_2102_09053.discreteNullStat`,
  `Papers.arxiv_2102_09053.discretePiHat`: logarithmic integer grid `𝕋` and discretized
  statistics `V*_{p, δ}`, `π̂*_{δ}` (`def:Vp*`, `def:pi*`).
* `Papers.arxiv_2102_09053.thetaBoundingFun`, `Papers.arxiv_2102_09053.adapPiHat`:
  power-tail bounding functions `[Φ̄(t)]^θ` and adaptive estimator `π̂_adap` (`def:adap_pi`).

## Source correspondence

* `Proportion.tex` (`arXiv:2102.09053v1`):
  - Section 2 (`def:modelZ`, lines 135–168): `signalProp`, `IsSignalMixtureModel`, `empTailProp`,
    `nullStat`.
  - Section 2.1 (`def:MR`, lines 177–184): `hatPiDelta`.
  - Section 2.2 (`def:bar_rho`, `def:Vp*`, `def:pi*`, lines 225–248): `meanAbsCorr`,
    `discreteGrid`, `discreteNullStat`, `discretePiHat`, `thetaBoundingFun`.
  - Section 2.3 (`def:adap_pi`, lines 311–315): `adapPiHat`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2102_09053

/-! ### 1. Signal Proportion and Two-Component Mixture Model -/

/-- The true signal proportion `π = |I₁| / p` among `p` variables. -/
def signalProp (p : ℕ) (I₁ : Finset (Fin p)) : ℝ :=
  (I₁.card : ℝ) / (p : ℝ)

theorem signalProp_def (p : ℕ) (I₁ : Finset (Fin p)) :
    signalProp p I₁ = (I₁.card : ℝ) / (p : ℝ) := by
  rfl

@[simp]
theorem signalProp_nonneg (p : ℕ) (I₁ : Finset (Fin p)) : 0 ≤ signalProp p I₁ := by
  rw [signalProp_def]
  positivity

@[simp]
theorem signalProp_le_one (p : ℕ) (I₁ : Finset (Fin p)) : signalProp p I₁ ≤ 1 := by
  rw [signalProp_def]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hp)]
    exact_mod_cast (Finset.card_le_univ I₁).trans_eq (Fintype.card_fin p)

theorem one_sub_signalProp {p : ℕ} (hp : 0 < p) (I₁ : Finset (Fin p)) :
    1 - signalProp p I₁ = ((I₁ᶜ : Finset (Fin p)).card : ℝ) / (p : ℝ) := by
  rw [signalProp_def]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hcard : ((I₁ᶜ : Finset (Fin p)).card : ℝ) + (I₁.card : ℝ) = (p : ℝ) := by
    exact_mod_cast (Finset.card_compl_add_card I₁).trans (Fintype.card_fin p)
  field_simp [hpR]
  linarith

/-- Two-component mixture model after inverse-normal transformation (`def:modelZ`):
`Z` has standard normal null marginals on `I₁ᶜ` whose joint law matches the corresponding block
of the joint null vector `W`, and signal marginals `G` on `I₁`. -/
def IsSignalMixtureModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℕ} (Z W : Ω → Fin p → ℝ) (I₁ : Finset (Fin p)) (G : Measure ℝ) : Prop :=
  (∀ j, Measurable (fun ω ↦ Z ω j)) ∧
  (∀ j, Measurable (fun ω ↦ W ω j)) ∧
  (∀ j, HasLaw (fun ω ↦ W ω j) (gaussianReal 0 1) P) ∧
  P.map (fun ω (j : (I₁ᶜ : Finset (Fin p))) ↦ Z ω j.1) =
    P.map (fun ω (j : (I₁ᶜ : Finset (Fin p))) ↦ W ω j.1) ∧
  (∀ j ∈ I₁, HasLaw (fun ω ↦ Z ω j) G P)

theorem isSignalMixtureModel_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p : ℕ} (Z W : Ω → Fin p → ℝ) (I₁ : Finset (Fin p)) (G : Measure ℝ) :
    IsSignalMixtureModel P Z W I₁ G ↔
      (∀ j, Measurable (fun ω ↦ Z ω j)) ∧
      (∀ j, Measurable (fun ω ↦ W ω j)) ∧
      (∀ j, HasLaw (fun ω ↦ W ω j) (gaussianReal 0 1) P) ∧
      P.map (fun ω (j : (I₁ᶜ : Finset (Fin p))) ↦ Z ω j.1) =
        P.map (fun ω (j : (I₁ᶜ : Finset (Fin p))) ↦ W ω j.1) ∧
      (∀ j ∈ I₁, HasLaw (fun ω ↦ Z ω j) G P) := by
  rfl

/-- Canonical embedding of `Fin s.card` into `Fin p` enumerating a `Finset (Fin p)` in
increasing order. -/
def subsetEnum {p : ℕ} (s : Finset (Fin p)) : Fin s.card ↪ Fin p :=
  (s.orderIsoOfFin rfl).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

theorem subsetEnum_mem {p : ℕ} (s : Finset (Fin p)) (i : Fin s.card) :
    subsetEnum s i ∈ s :=
  ((s.orderIsoOfFin rfl) i).2

theorem sum_subsetEnum {p : ℕ} (s : Finset (Fin p)) (f : Fin p → ℝ) :
    ∑ i : Fin s.card, f (subsetEnum s i) = ∑ j ∈ s, f j := by
  unfold subsetEnum
  let e : Fin s.card ≃ s := (s.orderIsoOfFin rfl).toEquiv
  change ∑ i : Fin s.card, f (e i).1 = ∑ j ∈ s, f j
  rw [Equiv.sum_comp e (fun x : s ↦ f x.1)]
  exact Finset.sum_coe_sort s f

/-! ### 2. Empirical Tail Processes and Family of Estimators -/

/-- Empirical two-sided tail proportion `p⁻¹ ∑_{j=1}^p 1{|x_j| > t}`. -/
def empTailProp {p : ℕ} (x : Fin p → ℝ) (t : ℝ) : ℝ :=
  (p : ℝ)⁻¹ * ∑ j : Fin p, if t < |x j| then 1 else 0

theorem empTailProp_def {p : ℕ} (x : Fin p → ℝ) (t : ℝ) :
    empTailProp x t = (p : ℝ)⁻¹ * ∑ j : Fin p, if t < |x j| then 1 else 0 := by
  rfl

@[simp]
theorem empTailProp_nonneg {p : ℕ} (x : Fin p → ℝ) (t : ℝ) : 0 ≤ empTailProp x t := by
  rw [empTailProp_def]
  positivity

@[simp]
theorem empTailProp_le_one {p : ℕ} (x : Fin p → ℝ) (t : ℝ) : empTailProp x t ≤ 1 := by
  rw [empTailProp_def]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have hsum : (∑ j : Fin p, if t < |x j| then (1 : ℝ) else 0) ≤ (p : ℝ) := by
      calc (∑ j : Fin p, if t < |x j| then (1 : ℝ) else 0)
          ≤ ∑ _j : Fin p, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = (p : ℝ) := by simp
    calc (p : ℝ)⁻¹ * ∑ j : Fin p, (if t < |x j| then (1 : ℝ) else 0)
        ≤ (p : ℝ)⁻¹ * (p : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne')

theorem measurable_empTailProp {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {X : Ω → Fin p → ℝ} (hX : ∀ j, Measurable (fun ω ↦ X ω j)) (t : ℝ) :
    Measurable (fun ω ↦ empTailProp (X ω) t) := by
  simp_rw [empTailProp_def]
  refine Measurable.const_mul (Finset.measurable_sum _ fun j _ ↦ ?_) _
  exact Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX j)))
    measurable_const measurable_const

theorem empTailProp_split {p : ℕ} (hp : 0 < p) (x : Fin p → ℝ) (I₁ : Finset (Fin p)) (t : ℝ) :
    empTailProp x t =
      (1 - signalProp p I₁) * empTailProp (fun i : Fin (I₁ᶜ : Finset (Fin p)).card ↦
        x (subsetEnum (I₁ᶜ) i)) t +
      signalProp p I₁ * empTailProp (fun i : Fin I₁.card ↦ x (subsetEnum I₁ i)) t := by
  simp_rw [empTailProp_def]
  rw [one_sub_signalProp hp I₁, signalProp_def]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hsum :
      (∑ j : Fin p, if t < |x j| then (1 : ℝ) else 0) =
        (∑ j ∈ I₁ᶜ, if t < |x j| then (1 : ℝ) else 0) +
        (∑ j ∈ I₁, if t < |x j| then (1 : ℝ) else 0) :=
    (Finset.sum_compl_add_sum I₁ (fun j ↦ if t < |x j| then (1 : ℝ) else 0)).symm
  rw [hsum, mul_add, sum_subsetEnum (I₁ᶜ) (fun j ↦ if t < |x j| then (1 : ℝ) else 0),
    sum_subsetEnum I₁ (fun j ↦ if t < |x j| then (1 : ℝ) else 0)]
  have hterm : ∀ s : Finset (Fin p),
      (s.card : ℝ) / (p : ℝ) * ((s.card : ℝ)⁻¹ * ∑ j ∈ s, if t < |x j| then (1 : ℝ) else 0) =
        (p : ℝ)⁻¹ * ∑ j ∈ s, if t < |x j| then (1 : ℝ) else 0 := by
    intro s
    rcases Nat.eq_zero_or_pos s.card with h0 | h0
    · have hs : s = ∅ := Finset.card_eq_zero.mp h0
      simp [hs]
    · have hsR : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
      field_simp [hpR, hsR]
  rw [hterm (I₁ᶜ), hterm I₁]

theorem empTailProp_le_null_add_signalProp {p : ℕ} (hp : 0 < p) (x : Fin p → ℝ)
    (I₁ : Finset (Fin p)) (t : ℝ) :
    empTailProp x t ≤
      (1 - signalProp p I₁) * empTailProp (fun i : Fin (I₁ᶜ : Finset (Fin p)).card ↦
        x (subsetEnum (I₁ᶜ) i)) t + signalProp p I₁ := by
  rw [empTailProp_split hp x I₁ t]
  have h1 : empTailProp (fun i : Fin I₁.card ↦ x (subsetEnum I₁ i)) t ≤ 1 :=
    empTailProp_le_one _ t
  nlinarith [signalProp_nonneg p I₁]

/-- Normalized supremum statistic `V_{p, δ} = sup_{t > 0} |W̄_p(t) - 2Φ̄(t)| / δ(t)` (`def:Vp`),
valued in `ℝ≥0∞` so supremum bounds never depend on external `BddAbove` assumptions. -/
def nullStat {p : ℕ} (w : Fin p → ℝ) (δ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ t : Set.Ioi (0 : ℝ), ENNReal.ofReal (|empTailProp w t.1 - 2 * stdGaussianSurv t.1| / δ t.1)

theorem nullStat_def {p : ℕ} (w : Fin p → ℝ) (δ : ℝ → ℝ) :
    nullStat w δ =
      ⨆ t : Set.Ioi (0 : ℝ),
        ENNReal.ofReal (|empTailProp w t.1 - 2 * stdGaussianSurv t.1| / δ t.1) := by
  rfl

theorem nullStat_le_ofReal_iff {p : ℕ} {w : Fin p → ℝ} {δ : ℝ → ℝ}
    {c : ℝ} (hc : 0 ≤ c) :
    nullStat w δ ≤ ENNReal.ofReal c ↔
      ∀ t > 0, |empTailProp w t - 2 * stdGaussianSurv t| / δ t ≤ c := by
  rw [nullStat_def]
  simp only [iSup_le_iff, Subtype.forall, Set.mem_Ioi]
  constructor
  · intro h t ht
    have hle := h t ht
    rwa [ENNReal.ofReal_le_ofReal_iff hc] at hle
  · intro h t ht
    exact ENNReal.ofReal_le_ofReal (h t ht)

/-- Lower-bound proportion estimator `π̂_δ` (`def:MR`). -/
def hatPiDelta {p : ℕ} (z : Fin p → ℝ) (δ : ℝ → ℝ) (c : ℝ) : ℝ :=
  ⨆ t : Set.Ioi (0 : ℝ),
    (empTailProp z t.1 - 2 * stdGaussianSurv t.1 - c * δ t.1) / (1 - 2 * stdGaussianSurv t.1)

theorem hatPiDelta_def {p : ℕ} (z : Fin p → ℝ) (δ : ℝ → ℝ) (c : ℝ) :
    hatPiDelta z δ c =
      ⨆ t : Set.Ioi (0 : ℝ),
        (empTailProp z t.1 - 2 * stdGaussianSurv t.1 - c * δ t.1) /
          (1 - 2 * stdGaussianSurv t.1) := by
  rfl

theorem one_sub_two_mul_stdGaussianSurv_pos {t : ℝ} (ht : 0 < t) :
    0 < 1 - 2 * stdGaussianSurv t := by
  have h : stdGaussianSurv t < 1 / 2 := by
    rw [← stdGaussianSurv_zero]
    exact strictAnti_stdGaussianSurv ht
  linarith

theorem one_sub_two_mul_stdGaussianSurv_lt_one (t : ℝ) :
    1 - 2 * stdGaussianSurv t < 1 := by
  have h := stdGaussianSurv_pos t
  linarith

theorem hatPiDelta_bddAbove {p : ℕ} (z : Fin p → ℝ) {δ : ℝ → ℝ} (hδ : ∀ t > 0, 0 < δ t)
    {c : ℝ} (hc : 0 ≤ c) :
    BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) ↦
      (empTailProp z t.1 - 2 * stdGaussianSurv t.1 - c * δ t.1) /
        (1 - 2 * stdGaussianSurv t.1)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  have hden : 0 < 1 - 2 * stdGaussianSurv t := one_sub_two_mul_stdGaussianSurv_pos ht
  rw [div_le_one hden]
  have hF : empTailProp z t ≤ 1 := empTailProp_le_one z t
  have hδt : 0 ≤ c * δ t := mul_nonneg hc (hδ t ht).le
  linarith

theorem le_hatPiDelta {p : ℕ} (z : Fin p → ℝ) {δ : ℝ → ℝ} (hδ : ∀ t > 0, 0 < δ t)
    {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 < t) :
    (empTailProp z t - 2 * stdGaussianSurv t - c * δ t) / (1 - 2 * stdGaussianSurv t) ≤
      hatPiDelta z δ c := by
  rw [hatPiDelta_def]
  exact le_ciSup (hatPiDelta_bddAbove z hδ hc) ⟨t, ht⟩

theorem hatPiDelta_lt_of_forall {p : ℕ} (z : Fin p → ℝ) {δ : ℝ → ℝ} {B : ℝ} (c : ℝ)
    (hbound : ∃ M < B, ∀ t > 0,
      (empTailProp z t - 2 * stdGaussianSurv t - c * δ t) /
        (1 - 2 * stdGaussianSurv t) ≤ M) :
    hatPiDelta z δ c < B := by
  rcases hbound with ⟨M, hMB, hle⟩
  rw [hatPiDelta_def]
  have hle' : (⨆ t : Set.Ioi (0 : ℝ),
      (empTailProp z t.1 - 2 * stdGaussianSurv t.1 - c * δ t.1) /
        (1 - 2 * stdGaussianSurv t.1)) ≤ M := by
    refine ciSup_le fun ⟨t, ht⟩ ↦ hle t ht
  exact hle'.trans_lt hMB

/-! ### 3. Mean Absolute Correlation, Discretized Grid, and Adaptive Estimator -/

/-- Mean absolute correlation `ρ̄_S = p⁻² ∑_{i,j} |S_{ij}|` (`def:bar_rho`). -/
def meanAbsCorr {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (∑ i : Fin p, ∑ j : Fin p, |S i j|) / (p : ℝ) ^ 2

theorem meanAbsCorr_def {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    meanAbsCorr S = (∑ i : Fin p, ∑ j : Fin p, |S i j|) / (p : ℝ) ^ 2 := by
  rfl

@[simp]
theorem meanAbsCorr_nonneg {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) :
    0 ≤ meanAbsCorr S := by
  rw [meanAbsCorr_def]
  positivity

theorem inv_le_meanAbsCorr {p : ℕ} (hp : 0 < p) {S : Matrix (Fin p) (Fin p) ℝ}
    (hdiag : ∀ i, S i i = 1) :
    (p : ℝ)⁻¹ ≤ meanAbsCorr S := by
  rw [meanAbsCorr_def]
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hdiag_sum : (p : ℝ) ≤ ∑ i : Fin p, ∑ j : Fin p, |S i j| := by
    calc (p : ℝ) = ∑ i : Fin p, |S i i| := by simp [hdiag]
      _ ≤ ∑ i : Fin p, ∑ j : Fin p, |S i j| :=
          Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (f := fun j ↦ |S i j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  rw [inv_eq_one_div, div_le_div_iff₀ hpR (sq_pos_of_pos hpR)]
  nlinarith

/-- Logarithmic integer grid `𝕋_p = [1, √(5 log p)] ∩ ℕ`. -/
def discreteGrid (p : ℕ) : Finset ℕ :=
  Finset.Icc 1 (Nat.floor (Real.sqrt (5 * Real.log p)))

theorem discreteGrid_def (p : ℕ) :
    discreteGrid p = Finset.Icc 1 (Nat.floor (Real.sqrt (5 * Real.log p))) := by
  rfl

theorem mem_discreteGrid_iff {p t : ℕ} :
    t ∈ discreteGrid p ↔ 1 ≤ t ∧ t ≤ Nat.floor (Real.sqrt (5 * Real.log p)) := by
  rw [discreteGrid_def]
  exact Finset.mem_Icc

theorem discreteGrid_nonempty {p : ℕ} (hp : 2 ≤ p) : (discreteGrid p).Nonempty := by
  refine ⟨1, mem_discreteGrid_iff.mpr ⟨le_rfl, Nat.le_floor ?_⟩⟩
  rw [Nat.cast_one, Real.le_sqrt (by norm_num) (by positivity)]
  have hlog : (1 / 2 : ℝ) ≤ Real.log p := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have h12 : (1 / 2 : ℝ) < Real.log 2 := by
      have hexp := Real.exp_one_lt_d9
      have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      have : Real.exp (1 / 2 : ℝ) < 2 := by
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      linarith [Real.log_lt_log (by positivity) this, Real.log_exp (1 / 2 : ℝ)]
    exact h12.le.trans (Real.log_le_log (by norm_num) h2)
  linarith

theorem discreteGrid_one : discreteGrid 1 = ∅ := by
  rw [discreteGrid_def]
  simp

theorem card_discreteGrid_le (p : ℕ) :
    ((discreteGrid p).card : ℝ) ≤ Real.sqrt (5 * Real.log p) := by
  rw [discreteGrid_def]
  rcases le_or_gt p 1 with hp | hp
  · have hp01 : p = 0 ∨ p = 1 := by omega
    rcases hp01 with rfl | rfl <;> simp
  · have hcard : (Finset.Icc 1 (Nat.floor (Real.sqrt (5 * Real.log p)))).card =
        Nat.floor (Real.sqrt (5 * Real.log p)) := by
      rw [Nat.card_Icc]
      omega
    rw [hcard]
    exact Nat.floor_le (Real.sqrt_nonneg _)

theorem le_sqrt_five_log_of_mem_discreteGrid {p t : ℕ} (ht : t ∈ discreteGrid p) :
    (t : ℝ) ≤ Real.sqrt (5 * Real.log p) := by
  rw [mem_discreteGrid_iff] at ht
  exact (Nat.cast_le.mpr ht.2).trans (Nat.floor_le (Real.sqrt_nonneg _))

/-- Discretized null supremum statistic `V*_{p, δ} = max_{t ∈ 𝕋_p} |W̄_p(t) - 2Φ̄(t)| / δ(t)`
(`def:Vp*`), defaulting to `0` when `𝕋_p` is empty (`p ≤ 1`). -/
def discreteNullStat {p : ℕ} (w : Fin p → ℝ) (δ : ℝ → ℝ) : ℝ :=
  if h : (discreteGrid p).Nonempty then
    (discreteGrid p).sup' h (fun k ↦ |empTailProp w k - 2 * stdGaussianSurv k| / δ k)
  else 0

theorem discreteNullStat_def {p : ℕ} (w : Fin p → ℝ) (δ : ℝ → ℝ) :
    discreteNullStat w δ =
      if h : (discreteGrid p).Nonempty then
        (discreteGrid p).sup' h (fun k ↦ |empTailProp w k - 2 * stdGaussianSurv k| / δ k)
      else 0 := by
  rfl

theorem discreteNullStat_nonneg {p : ℕ} (w : Fin p → ℝ) {δ : ℝ → ℝ}
    (hδ : ∀ t > 0, 0 < δ t) : 0 ≤ discreteNullStat w δ := by
  rw [discreteNullStat_def]
  split_ifs with h
  · rcases h with ⟨k, hk⟩
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (mem_discreteGrid_iff.mp hk).1
    have hnn : 0 ≤ |empTailProp w k - 2 * stdGaussianSurv k| / δ k :=
      div_nonneg (abs_nonneg _) (hδ k hkpos).le
    exact hnn.trans
      (Finset.le_sup' (fun k : ℕ ↦ |empTailProp w k - 2 * stdGaussianSurv k| / δ k) hk)
  · exact le_rfl

theorem le_discreteNullStat {p : ℕ} (w : Fin p → ℝ) (δ : ℝ → ℝ) {k : ℕ}
    (hk : k ∈ discreteGrid p) :
    |empTailProp w k - 2 * stdGaussianSurv k| / δ k ≤ discreteNullStat w δ := by
  rw [discreteNullStat_def]
  have hne : (discreteGrid p).Nonempty := ⟨k, hk⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun k : ℕ ↦ |empTailProp w k - 2 * stdGaussianSurv k| / δ k) hk

theorem discreteNullStat_lt_iff {p : ℕ} (hp : 2 ≤ p) (w : Fin p → ℝ) (δ : ℝ → ℝ) (c : ℝ) :
    discreteNullStat w δ < c ↔
      ∀ k ∈ discreteGrid p, |empTailProp w k - 2 * stdGaussianSurv k| / δ k < c := by
  rw [discreteNullStat_def]
  have hne : (discreteGrid p).Nonempty := discreteGrid_nonempty hp
  simp only [hne, ↓reduceDIte]
  exact Finset.sup'_lt_iff hne

theorem discreteNullStat_le_iff {p : ℕ} (hp : 2 ≤ p) (w : Fin p → ℝ) (δ : ℝ → ℝ) (c : ℝ) :
    discreteNullStat w δ ≤ c ↔
      ∀ k ∈ discreteGrid p, |empTailProp w k - 2 * stdGaussianSurv k| / δ k ≤ c := by
  rw [discreteNullStat_def]
  have hne : (discreteGrid p).Nonempty := discreteGrid_nonempty hp
  simp only [hne, ↓reduceDIte]
  exact Finset.sup'_le_iff hne (f := fun k : ℕ ↦ |empTailProp w k - 2 * stdGaussianSurv k| / δ k)

/-- Discretized proportion estimator `π̂*_{δ} = max_{t ∈ 𝕋_p} ...` (`def:pi*`), defaulting to `0`
when `𝕋_p` is empty (`p ≤ 1`). -/
def discretePiHat {p : ℕ} (z : Fin p → ℝ) (δ : ℝ → ℝ) (c : ℝ) : ℝ :=
  if h : (discreteGrid p).Nonempty then
    (discreteGrid p).sup' h (fun k ↦
      (empTailProp z k - 2 * stdGaussianSurv k - c * δ k) / (1 - 2 * stdGaussianSurv k))
  else 0

theorem discretePiHat_def {p : ℕ} (z : Fin p → ℝ) (δ : ℝ → ℝ) (c : ℝ) :
    discretePiHat z δ c =
      if h : (discreteGrid p).Nonempty then
        (discreteGrid p).sup' h (fun k ↦
          (empTailProp z k - 2 * stdGaussianSurv k - c * δ k) / (1 - 2 * stdGaussianSurv k))
      else 0 := by
  rfl

theorem le_discretePiHat {p : ℕ} (z : Fin p → ℝ) (δ : ℝ → ℝ) (c : ℝ) {k : ℕ}
    (hk : k ∈ discreteGrid p) :
    (empTailProp z k - 2 * stdGaussianSurv k - c * δ k) / (1 - 2 * stdGaussianSurv k) ≤
      discretePiHat z δ c := by
  rw [discretePiHat_def]
  have hne : (discreteGrid p).Nonempty := ⟨k, hk⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun k : ℕ ↦
    (empTailProp z k - 2 * stdGaussianSurv k - c * δ k) / (1 - 2 * stdGaussianSurv k)) hk

theorem discretePiHat_lt_iff {p : ℕ} (hp : 2 ≤ p) (z : Fin p → ℝ) (δ : ℝ → ℝ) (c B : ℝ) :
    discretePiHat z δ c < B ↔
      ∀ k ∈ discreteGrid p,
        (empTailProp z k - 2 * stdGaussianSurv k - c * δ k) / (1 - 2 * stdGaussianSurv k) < B := by
  rw [discretePiHat_def]
  have hne : (discreteGrid p).Nonempty := discreteGrid_nonempty hp
  simp only [hne, ↓reduceDIte]
  exact Finset.sup'_lt_iff hne

/-- Power-tail bounding function `δ(t) = [Φ̄(t)]^θ`. -/
def thetaBoundingFun (θ t : ℝ) : ℝ :=
  (stdGaussianSurv t) ^ θ

theorem thetaBoundingFun_def (θ t : ℝ) :
    thetaBoundingFun θ t = (stdGaussianSurv t) ^ θ := by
  rfl

@[simp]
theorem thetaBoundingFun_pos (θ t : ℝ) : 0 < thetaBoundingFun θ t := by
  rw [thetaBoundingFun_def]
  exact Real.rpow_pos_of_pos (stdGaussianSurv_pos t) θ

theorem antitone_thetaBoundingFun {θ : ℝ} (hθ : 0 ≤ θ) :
    Antitone (thetaBoundingFun θ) := by
  intro x y hxy
  simp only [thetaBoundingFun_def]
  exact Real.rpow_le_rpow (stdGaussianSurv_nonneg y) (antitone_stdGaussianSurv hxy) hθ

/-- Adaptive signal proportion estimator `π̂_adap = max {π̂_{0.5}, π̂_1}` (`def:adap_pi`). -/
def adapPiHat {p : ℕ} (z : Fin p → ℝ) (cHalf cOne : ℝ) : ℝ :=
  max (hatPiDelta z (thetaBoundingFun (1 / 2)) cHalf)
      (hatPiDelta z (thetaBoundingFun 1) cOne)

theorem adapPiHat_def {p : ℕ} (z : Fin p → ℝ) (cHalf cOne : ℝ) :
    adapPiHat z cHalf cOne =
      max (hatPiDelta z (thetaBoundingFun (1 / 2)) cHalf)
          (hatPiDelta z (thetaBoundingFun 1) cOne) := by
  rfl

end Papers.arxiv_2102_09053
