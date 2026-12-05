module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11718.CenteredWasserstein
public import Papers.arxiv_2107_11718.Lyapunov

import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.Sequences
import Papers.arxiv_2107_11718.Existence
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# `$d_\alpha$`-Lyapunov Stability, Minimizer Compactness, and Counterexamples

Formalizes the Note 5 counterexamples showing that closed `$d_\alpha$`-bounded subsets and
energy sublevels need not be `$d_\alpha$`-compact for `n \ge 1, \alpha \ge 1, 0 < \beta < \alpha`,
together with the repaired direct proof of Corollary 4.4 (`$d_\alpha$`-Lyapunov stability) and
Remark 4.5 via minimizing-sequence compactness on `CenteredWassersteinSpace n α`.

## Main declarations

* Non-compactness and non-coercivity counterexamples on `\mathcal{P}_{\alpha,0}(\mathbb{R}^n)`:
  `Papers.arxiv_2107_11718.escapingCenteredSeq`,
  `Papers.arxiv_2107_11718.exists_isClosed_isBounded_not_isCompact_centeredWassersteinSpace`,
  `Papers.arxiv_2107_11718.exists_isClosed_isBounded_not_isCompact_wassersteinSpace`,
  `Papers.arxiv_2107_11718.not_isCoercive_energyOnCentered`.
* Repaired minimizing-sequence compactness, Corollary 4.4, and Remark 4.5:
  `Papers.arxiv_2107_11718.argminSet_energyOnCentered_nonempty`,
  `Papers.arxiv_2107_11718.exists_subseq_tendsto_of_tendsto_argminSet_energyOnCentered`,
  `Papers.arxiv_2107_11718.isCompact_argminSet_energyOnCentered`,
  `Papers.arxiv_2107_11718.exists_thickening_argminSet_energyOnCentered_subset`,
  `Papers.arxiv_2107_11718.lyapunov_stability_energyOnCentered`,
  `Papers.arxiv_2107_11718.lyapunov_stability_energyOnCentered_of_dissipative`.

## Source correspondence

* `main.tex` (lines 1039–1071):
  Corollary 4.4 (`$d_\alpha$-Lyapunov stability`) and Remark 4.5.

## Formalization notes

* **Corollary 4.4 proof (`main.tex:1061-1064`)**: The source claims closed and
  `$d_\alpha$`-bounded subsets
  of `\mathcal{P}_\alpha(\mathbb{R}^n)` are `$d_\alpha$`-compact and infers coercivity of
  `\mathcal{E}_{W_{\alpha,\beta}}` on `\mathcal{P}_{\alpha,0}(\mathbb{R}^n)`. Both claims fail
  for every
  `n \ge 1`, `\alpha \ge 1`, and `0 < \beta < \alpha` because mass-escaping spikes
  `(1 - (k+2)^{-\alpha}) \delta_0 + \frac{1}{2}(k+2)^{-\alpha}(\delta_{-(k+2)e_0} +
  \delta_{(k+2)e_0})` have unit `$d_\alpha$`-distance from `\delta_0` and uniformly bounded
  energy while converging weakly to `\delta_0`. Corollary 4.4 and Remark 4.5 remain true by
  proving directly that every minimizing sequence has a `$d_\alpha$`-convergent subsequence.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2107_11718

private lemma one_le_of_fact {α : ℝ} [Fact (1 ≤ ENNReal.ofReal α)] : 1 ≤ α :=
  ENNReal.one_le_ofReal.mp Fact.out

private lemma zero_lt_of_fact {α : ℝ} [Fact (1 ≤ ENNReal.ofReal α)] : 0 < α :=
  zero_lt_one.trans_le one_le_of_fact

private lemma ofReal_ne_zero_of_fact {α : ℝ} [Fact (1 ≤ ENNReal.ofReal α)] :
    ENNReal.ofReal α ≠ 0 :=
  (ENNReal.ofReal_pos.mpr zero_lt_of_fact).ne'

private lemma toReal_ofReal_of_fact {α : ℝ} [Fact (1 ≤ ENNReal.ofReal α)] :
    (ENNReal.ofReal α).toReal = α :=
  ENNReal.toReal_ofReal zero_lt_of_fact.le

/-! ### Section 1: Erratum 4 Non-Compactness and Non-Coercivity Counterexamples -/

section ErratumFour

private noncomputable def unitAxisVec {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)

private lemma norm_unitAxisVec {n : ℕ} (hn : 1 ≤ n) : ‖unitAxisVec hn‖ = 1 := by
  have hsq : ‖unitAxisVec hn‖ ^ 2 = 1 := by
    rw [unitAxisVec, EuclideanSpace.norm_sq_eq]
    have heq : ∀ j : Fin n,
        ‖(EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)).ofLp j‖ ^ 2 =
          if j = ⟨0, hn⟩ then 1 else 0 := fun j ↦ by
      rw [PiLp.ofLp_single, Pi.single_apply]
      by_cases hj : j = ⟨0, hn⟩ <;> simp [hj]
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (unitAxisVec hn)])

private noncomputable def spikeWeight (α : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 2) ^ (-α)

private lemma spikeWeight_pos (α : ℝ) (k : ℕ) : 0 < spikeWeight α k :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma spikeWeight_le_half {α : ℝ} (hα : 1 ≤ α) (k : ℕ) : spikeWeight α k ≤ 1 / 2 := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow : (2 : ℝ) ≤ ((k : ℝ) + 2) ^ α := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ ((k : ℝ) + 2) ^ (1 : ℝ) := by simp [hk2]
      _ ≤ ((k : ℝ) + 2) ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hα
  have heq : spikeWeight α k = (((k : ℝ) + 2) ^ α)⁻¹ := by
    rw [spikeWeight, Real.rpow_neg (by positivity)]
  rw [heq, one_div]
  exact inv_anti₀ (by positivity) hpow

private noncomputable def escapingSpikeMeasure {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (k : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ENNReal.ofReal (1 - spikeWeight α k) • Measure.dirac 0 +
    ENNReal.ofReal (spikeWeight α k / 2) • Measure.dirac (-(((k : ℝ) + 2) • unitAxisVec hn)) +
    ENNReal.ofReal (spikeWeight α k / 2) • Measure.dirac (((k : ℝ) + 2) • unitAxisVec hn)

private lemma isProbabilityMeasure_escapingSpikeMeasure {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 ≤ α)
    (k : ℕ) : IsProbabilityMeasure (escapingSpikeMeasure hn α k) := by
  have hw0 : 0 < spikeWeight α k := spikeWeight_pos α k
  have hw1 : spikeWeight α k ≤ 1 := (spikeWeight_le_half hα k).trans (by norm_num)
  refine ⟨?_⟩
  simp only [escapingSpikeMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hw1) (by positivity),
    ← ENNReal.ofReal_add (by linarith) (by positivity)]
  ring_nf
  exact ENNReal.ofReal_one

private lemma integral_escapingSpikeMeasure {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 ≤ α) (k : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : Continuous f) :
    ∫ x, f x ∂(escapingSpikeMeasure hn α k) =
      (1 - spikeWeight α k) • f 0 +
        (spikeWeight α k / 2) • f (-(((k : ℝ) + 2) • unitAxisVec hn)) +
        (spikeWeight α k / 2) • f (((k : ℝ) + 2) • unitAxisVec hn) := by
  have hw0 : 0 < spikeWeight α k := spikeWeight_pos α k
  have hw1 : spikeWeight α k ≤ 1 := (spikeWeight_le_half hα k).trans (by norm_num)
  let m₁ := ENNReal.ofReal (1 - spikeWeight α k) •
    Measure.dirac (0 : EuclideanSpace ℝ (Fin n))
  let m₂ := ENNReal.ofReal (spikeWeight α k / 2) •
    Measure.dirac (-(((k : ℝ) + 2) • unitAxisVec hn))
  let m₃ := ENNReal.ofReal (spikeWeight α k / 2) •
    Measure.dirac (((k : ℝ) + 2) • unitAxisVec hn)
  have hm₁ : Integrable f m₁ := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hm₂ : Integrable f m₂ := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hm₃ : Integrable f m₃ := (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change ∫ x, f x ∂(m₁ + m₂ + m₃) = _
  rw [integral_add_measure (hm₁.add_measure hm₂) hm₃, integral_add_measure hm₁ hm₂]
  simp only [m₁, m₂, m₃, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hw1),
    ENNReal.toReal_ofReal (show 0 ≤ spikeWeight α k / 2 by positivity)]
  have hd : ∀ a : EuclideanSpace ℝ (Fin n), ∫ x, f x ∂Measure.dirac a = f a := fun a ↦
    integral_dirac' f a hf.stronglyMeasurable
  rw [hd, hd, hd]

private lemma isCentered_escapingSpikeMeasure {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 1 ≤ α) (k : ℕ) :
    IsCentered (escapingSpikeMeasure hn α k) := by
  let _ : IsProbabilityMeasure (escapingSpikeMeasure hn α k) :=
    isProbabilityMeasure_escapingSpikeMeasure hn hα k
  refine isCentered_iff.mpr ⟨inferInstance, ?_, ?_⟩
  · refine (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
  · rw [integral_escapingSpikeMeasure hn hα k (f := fun x ↦ x) continuous_id]
    simp

private lemma hasFiniteAlphaMomentCentered_escapingSpikeMeasure {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : 1 ≤ α) (k : ℕ) :
    HasFiniteAlphaMomentCentered α (escapingSpikeMeasure hn α k) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  let _ : IsProbabilityMeasure (escapingSpikeMeasure hn α k) :=
    isProbabilityMeasure_escapingSpikeMeasure hn hα k
  refine (hasFiniteAlphaMomentCentered_iff_integrable_norm_rpow hα_pos).mpr
    ⟨isCentered_escapingSpikeMeasure hn hα k, ?_⟩
  exact (((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Explicit mass-escaping centered sequence in `CenteredWassersteinSpace n α`:
`(1 - (k+2)^{-α}) δ₀ + ½ (k+2)^{-α} (δ_{-(k+2)e₀} + δ_{(k+2)e₀})`. -/
def escapingCenteredSeq {n : ℕ} (hn : 1 ≤ n) {α : ℝ} [Fact (1 ≤ ENNReal.ofReal α)] (k : ℕ) :
    CenteredWassersteinSpace n α :=
  CenteredWassersteinSpace.ofHasFiniteAlphaMomentCentered
    (hasFiniteAlphaMomentCentered_escapingSpikeMeasure hn one_le_of_fact k)

private lemma escapingCenteredSeq_toMeasure_eq {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    [Fact (1 ≤ ENNReal.ofReal α)] (k : ℕ) :
    (escapingCenteredSeq hn (α := α) k).toMeasure = escapingSpikeMeasure hn α k := by
  rw [escapingCenteredSeq, CenteredWassersteinSpace.toMeasure_ofHasFiniteAlphaMomentCentered]

private lemma toProbabilityMeasure_eq_toWassersteinSpace {n : ℕ} {α : ℝ}
    (μ : CenteredWassersteinSpace n α) :
    μ.toProbabilityMeasure =
      (μ.toWassersteinSpace : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) := by
  have h : IsCentered ((μ.toWassersteinSpace : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :
      Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [← CenteredWassersteinSpace.toMeasure_eq]
    exact μ.isCentered
  calc μ.toProbabilityMeasure
      = (CenteredWassersteinSpace.mk μ.toWassersteinSpace h).toProbabilityMeasure := by
        rw [CenteredWassersteinSpace.mk_toWassersteinSpace]
    _ = (μ.toWassersteinSpace : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
        CenteredWassersteinSpace.toProbabilityMeasure_mk μ.toWassersteinSpace h

private lemma coe_toProbabilityMeasure_eq_toMeasure {n : ℕ} {α : ℝ}
    (μ : CenteredWassersteinSpace n α) :
    (μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin n))) = μ.toMeasure := by
  rw [toProbabilityMeasure_eq_toWassersteinSpace, CenteredWassersteinSpace.toMeasure_eq]

/-- Each element `escapingCenteredSeq hn k` has unit `α`-th moment. -/
theorem integral_norm_rpow_escapingCenteredSeq {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    [Fact (1 ≤ ENNReal.ofReal α)] (k : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ α ∂(escapingCenteredSeq hn (α := α) k).toMeasure = 1 := by
  have hα1 : 1 ≤ α := one_le_of_fact
  have hα : 0 < α := zero_lt_of_fact
  rw [escapingCenteredSeq_toMeasure_eq,
    integral_escapingSpikeMeasure hn hα1 k (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le)]
  simp only [smul_eq_mul, norm_zero, Real.zero_rpow hα.ne', mul_zero, zero_add, norm_neg,
    norm_smul, Real.norm_of_nonneg (show 0 ≤ (k : ℝ) + 2 by positivity), norm_unitAxisVec hn,
    mul_one]
  have hprod : spikeWeight α k * ((k : ℝ) + 2) ^ α = 1 := by
    rw [spikeWeight, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
  linarith

/-- Each element `escapingCenteredSeq hn k` lies at unit `d_α`-distance from `diracZero`. -/
theorem dist_escapingCenteredSeq_diracZero {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    [Fact (1 ≤ ENNReal.ofReal α)] (k : ℕ) :
    dist (escapingCenteredSeq hn (α := α) k) (CenteredWassersteinSpace.diracZero n α) = 1 := by
  have hα : 0 < α := zero_lt_of_fact
  have hp : dist (escapingCenteredSeq hn (α := α) k) (CenteredWassersteinSpace.diracZero n α) ^ α =
      1 := by
    rw [CenteredWassersteinSpace.dist_diracZero_rpow, integral_norm_rpow_escapingCenteredSeq]
  have h1 := congrArg (fun t : ℝ ↦ t ^ (1 / α)) hp
  rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hα.ne', Real.rpow_one, Real.one_rpow] at h1
  exact h1

/-- The sequence `escapingCenteredSeq hn k` converges weakly to `δ₀`. -/
theorem tendsto_escapingCenteredSeq_toProbabilityMeasure {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    [Fact (1 ≤ ENNReal.ofReal α)] :
    Tendsto (fun k ↦ (escapingCenteredSeq hn (α := α) k).toProbabilityMeasure) atTop
      (𝓝 (CenteredWassersteinSpace.diracZero n α).toProbabilityMeasure) := by
  have hα1 : 1 ≤ α := one_le_of_fact
  have hw0 : Tendsto (spikeWeight α) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun k ↦ (spikeWeight_pos α k).le) (fun k ↦ ?_) hinv
    have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [spikeWeight, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity)
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk2 hα1)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro g
  simp_rw [coe_toProbabilityMeasure_eq_toMeasure]
  have hdir : ∫ x, g x ∂(CenteredWassersteinSpace.diracZero n α).toMeasure = g 0 := by
    rw [CenteredWassersteinSpace.toMeasure_diracZero, integral_dirac]
  rw [hdir]
  have hint : ∀ k : ℕ, ∫ x, g x ∂(escapingCenteredSeq hn (α := α) k).toMeasure =
      (1 - spikeWeight α k) * g 0 +
        (spikeWeight α k / 2) * g (-(((k : ℝ) + 2) • unitAxisVec hn)) +
        (spikeWeight α k / 2) * g (((k : ℝ) + 2) • unitAxisVec hn) := fun k ↦ by
    rw [escapingCenteredSeq_toMeasure_eq, integral_escapingSpikeMeasure hn hα1 k g.continuous]
    simp only [smul_eq_mul]
  simp_rw [hint]
  have hlim1 : Tendsto (fun k ↦ (1 - spikeWeight α k) * g 0) atTop (𝓝 (g 0)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hw0).mul_const (g 0)
  have hlim_bd : ∀ s : ℕ → EuclideanSpace ℝ (Fin n),
      Tendsto (fun k ↦ (spikeWeight α k / 2) * g (s k)) atTop (𝓝 0) := fun s ↦ by
    refine squeeze_zero_norm (fun k ↦ ?_) (by simpa using (hw0.div_const 2).mul_const ‖g‖)
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg (spikeWeight_pos α k).le zero_le_two)]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (div_nonneg (spikeWeight_pos α k).le
      zero_le_two)
  simpa using (hlim1.add (hlim_bd _)).add (hlim_bd _)

/-- No subsequence of `escapingCenteredSeq hn` converges in `TauCeti.WassersteinSpace`. -/
theorem not_exists_subseq_tendsto_escapingCenteredSeq {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    [Fact (1 ≤ ENNReal.ofReal α)] :
    ¬ ∃ ν : TauCeti.WassersteinSpace (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin n)),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ (escapingCenteredSeq hn (α := α) (φ k)).toWassersteinSpace) atTop
          (𝓝 ν) := by
  rintro ⟨ν, φ, hφ, hlim⟩
  have hweak_ν : Tendsto
      (fun k ↦ ((escapingCenteredSeq hn (α := α) (φ k)).toWassersteinSpace :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) atTop
      (𝓝 (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :=
    (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto ν).comp hlim
  have hweak_dir : Tendsto
      (fun k ↦ ((escapingCenteredSeq hn (α := α) (φ k)).toWassersteinSpace :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) atTop
      (𝓝 ((CenteredWassersteinSpace.diracZero n α).toWassersteinSpace :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) := by
    have h0 := (tendsto_escapingCenteredSeq_toProbabilityMeasure hn (α := α)).comp hφ.tendsto_atTop
    simpa only [Function.comp_def, toProbabilityMeasure_eq_toWassersteinSpace] using h0
  have hprob_eq : (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) =
      ((CenteredWassersteinSpace.diracZero n α).toWassersteinSpace :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
    tendsto_nhds_unique hweak_ν hweak_dir
  have hν_eq : ν = (CenteredWassersteinSpace.diracZero n α).toWassersteinSpace :=
    TauCeti.WassersteinSpace.ext hprob_eq
  rw [hν_eq] at hlim
  have hdist_lim : Tendsto
      (fun k ↦ dist (escapingCenteredSeq hn (α := α) (φ k)).toWassersteinSpace
        (CenteredWassersteinSpace.diracZero n α).toWassersteinSpace) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hlim
  have hdist_one : ∀ k, dist (escapingCenteredSeq hn (α := α) (φ k)).toWassersteinSpace
      (CenteredWassersteinSpace.diracZero n α).toWassersteinSpace = 1 :=
    fun k ↦ dist_escapingCenteredSeq_diracZero hn (φ k)
  simp_rw [hdist_one] at hdist_lim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hdist_lim
  norm_num at h10

/-- Closed `d_α`-bounded non-compact subset of `CenteredWassersteinSpace n α` for `n ≥ 1` and
`α ≥ 1`. -/
theorem exists_isClosed_isBounded_not_isCompact_centeredWassersteinSpace {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) [Fact (1 ≤ ENNReal.ofReal α)] :
    ∃ S : Set (CenteredWassersteinSpace n α),
      IsClosed S ∧ Bornology.IsBounded S ∧ ¬ IsCompact S := by
  let S : Set (CenteredWassersteinSpace n α) :=
    closure (Set.range (escapingCenteredSeq hn (α := α)))
  refine ⟨S, isClosed_closure, ?_, fun hK ↦ ?_⟩
  · refine ((Metric.isBounded_iff_subset_closedBall
      (CenteredWassersteinSpace.diracZero n α)).mpr ⟨1, ?_⟩).closure
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_escapingCenteredSeq_diracZero]
  · obtain ⟨ν, -, φ, hφ, hlim⟩ :=
      hK.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
    have hlim' : Tendsto
        (fun k ↦ (escapingCenteredSeq hn (α := α) (φ k)).toWassersteinSpace) atTop
        (𝓝 ν.toWassersteinSpace) :=
      ((CenteredWassersteinSpace.continuous_toWassersteinSpace n α).tendsto ν).comp hlim
    exact not_exists_subseq_tendsto_escapingCenteredSeq hn ⟨ν.toWassersteinSpace, φ, hφ, hlim'⟩

/-- Closed `d_α`-bounded non-compact subset of `TauCeti.WassersteinSpace` for `n ≥ 1` and
`α ≥ 1`. -/
theorem exists_isClosed_isBounded_not_isCompact_wassersteinSpace {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) [Fact (1 ≤ ENNReal.ofReal α)] :
    ∃ S : Set (TauCeti.WassersteinSpace (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin n))),
      IsClosed S ∧ Bornology.IsBounded S ∧ ¬ IsCompact S := by
  let S : Set (TauCeti.WassersteinSpace (ENNReal.ofReal α) (EuclideanSpace ℝ (Fin n))) :=
    closure (Set.range fun k ↦ (escapingCenteredSeq hn (α := α) k).toWassersteinSpace)
  refine ⟨S, isClosed_closure, ?_, fun hK ↦ ?_⟩
  · refine ((Metric.isBounded_iff_subset_closedBall
      (CenteredWassersteinSpace.diracZero n α).toWassersteinSpace).mpr ⟨1, ?_⟩).closure
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall]
    exact (dist_escapingCenteredSeq_diracZero hn k).le
  · obtain ⟨ν, -, φ, hφ, hlim⟩ :=
      hK.tendsto_subseq (fun k ↦ subset_closure (mem_range_self k))
    exact not_exists_subseq_tendsto_escapingCenteredSeq hn ⟨ν, φ, hφ, hlim⟩

/-- Uniform upper bound on `energyOnCentered` along `escapingCenteredSeq`. -/
theorem energyOnCentered_escapingCenteredSeq_le {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    [Fact (1 ≤ ENNReal.ofReal α)] (hβ : 0 < β) (hβα : β ≤ α) (k : ℕ) :
    energyOnCentered n α β (escapingCenteredSeq hn (α := α) k) ≤ (2 : ℝ) ^ α / α := by
  have hα : 0 < α := zero_lt_of_fact
  let m := (escapingCenteredSeq hn (α := α) k).toMeasure
  have hm_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) m := by
    simpa only [dist_zero_right] using
      MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment
        (escapingCenteredSeq hn (α := α) k).hasFiniteMoment hα.le toReal_ofReal_of_fact.symm.le 0
  have hW_le : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      interactionKernel α β (z.1 - z.2) ≤
        ((2 : ℝ) ^ α / α) * (‖z.1‖ ^ α + ‖z.2‖ ^ α) := fun z ↦ by
    rw [interactionKernel_apply, powerKernel_apply]
    have hsub := sub_le_self (‖z.1 - z.2‖ ^ α / α) (powerKernel_nonneg hβ (z.1 - z.2))
    have hnorm := div_le_div_of_nonneg_right (norm_sub_rpow_le hα.le z.1 z.2) hα.le
    calc ‖z.1 - z.2‖ ^ α / α - powerKernel β (z.1 - z.2)
        ≤ ‖z.1 - z.2‖ ^ α / α := hsub
      _ ≤ ((2 : ℝ) ^ α * (‖z.1‖ ^ α + ‖z.2‖ ^ α)) / α := hnorm
      _ = ((2 : ℝ) ^ α / α) * (‖z.1‖ ^ α + ‖z.2‖ ^ α) := by ring
  have hint_W := (escapingCenteredSeq hn (α := α) k).toHasFiniteAlphaMomentCentered
    |>.integrable_interactionKernel hβ hβα
  have hmono := integral_mono hint_W (((hm_int.comp_fst m).add (hm_int.comp_snd m)).const_mul
    ((2 : ℝ) ^ α / α)) hW_le
  change ∫ z, interactionKernel α β (z.1 - z.2) ∂(m.prod m) ≤
      ∫ z, ((2 : ℝ) ^ α / α) * (‖z.1‖ ^ α + ‖z.2‖ ^ α) ∂(m.prod m) at hmono
  rw [integral_const_mul, integral_add (hm_int.comp_fst m) (hm_int.comp_snd m)] at hmono
  have hfst : ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ‖z.1‖ ^ α ∂(m.prod m) =
      1 := by
    rw [integral_prod _ (hm_int.comp_fst m)]
    simp only [integral_const, probReal_univ, one_smul]
    exact integral_norm_rpow_escapingCenteredSeq hn k
  have hsnd : ∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), ‖z.2‖ ^ α ∂(m.prod m) =
      1 := by
    rw [integral_prod _ (hm_int.comp_snd m)]
    have hm_norm : ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ α ∂m = 1 :=
      integral_norm_rpow_escapingCenteredSeq hn k
    simp_rw [hm_norm]
    rw [integral_const, probReal_univ, one_smul]
  rw [hfst, hsnd] at hmono
  dsimp only [m] at hmono
  rw [energyOnCentered_eq_integral hβ hβα]
  linarith

/-- Non-coercivity of `energyOnCentered n α β` on `CenteredWassersteinSpace n α` for `n ≥ 1`,
`α ≥ 1`, and `0 < β ≤ α`. -/
theorem not_isCoercive_energyOnCentered {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    [Fact (1 ≤ ENNReal.ofReal α)] (hβ : 0 < β) (hβα : β ≤ α) :
    ¬ IsCoercive (energyOnCentered n α β) := by
  intro hC
  have hK : IsCompact {μ : CenteredWassersteinSpace n α |
      energyOnCentered n α β μ ≤ (2 : ℝ) ^ α / α} :=
    isCoercive_iff.mp hC ((2 : ℝ) ^ α / α)
  obtain ⟨ν, -, φ, hφ, hlim⟩ := hK.tendsto_subseq fun k ↦
    energyOnCentered_escapingCenteredSeq_le hn hβ hβα k
  have hlim' : Tendsto
      (fun k ↦ (escapingCenteredSeq hn (α := α) (φ k)).toWassersteinSpace) atTop
      (𝓝 ν.toWassersteinSpace) :=
    ((CenteredWassersteinSpace.continuous_toWassersteinSpace n α).tendsto ν).comp hlim
  exact not_exists_subseq_tendsto_escapingCenteredSeq hn ⟨ν.toWassersteinSpace, φ, hφ, hlim'⟩

end ErratumFour

/-! ### Section 2: Minimizing-Sequence Compactness and Lyapunov Stability -/

section RepairedStability

/-- For `0 < β < α`, `argminSet (energyOnCentered n α β)` is nonempty. -/
theorem argminSet_energyOnCentered_nonempty {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) :
    (argminSet (energyOnCentered n α β)).Nonempty := by
  obtain ⟨μ, hmin, hcent, hsupp, -, -⟩ :=
    exists_centered_isGlobalMinimizer_interactionKernel (n := n) hβ hβα
  let μ' : CenteredWassersteinSpace n α :=
    CenteredWassersteinSpace.ofHasFiniteAlphaMomentCentered
      (hsupp.hasFiniteAlphaMomentCentered α hcent)
  refine ⟨μ', mem_argminSet_iff.mpr fun ν ↦ ?_⟩
  have hle : interactionEnergy (interactionKernel α β) μ'.toMeasure ≤
      interactionEnergy (interactionKernel α β) ν.toMeasure := by
    rw [CenteredWassersteinSpace.toMeasure_ofHasFiniteAlphaMomentCentered]
    exact hmin.le ν.isCentered.isProbabilityMeasure
  rw [interactionEnergy_eq_coe_energyOnCentered hβ hβα.le μ',
    interactionEnergy_eq_coe_energyOnCentered hβ hβα.le ν, EReal.coe_le_coe_iff] at hle
  exact hle

private noncomputable def bcfCutoffKernel {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (c₀ R : ℝ) :
    BoundedContinuousFunction (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ℝ :=
  let E := EuclideanSpace ℝ (Fin n)
  let U : E → ℝ := fun z ↦ interactionKernel α β z - c₀
  let M_R : ℝ := (2 * (max R 0 + 1)) ^ α / α + (2 * (max R 0 + 1)) ^ β / β + |c₀|
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : E × E ↦ MeasureTheory.radialCutoff (0 : E × E) R z * U (z.1 - z.2))
    ((MeasureTheory.continuous_radialCutoff 0 R).mul
      (((continuous_interactionKernel hα.le hβ.le).sub continuous_const).comp
        (continuous_fst.sub continuous_snd)))
    M_R fun z ↦ by
      by_cases hz : R + 1 ≤ dist z (0 : E × E)
      · rw [MeasureTheory.radialCutoff_eq_zero_of_le_dist hz, zero_mul, norm_zero]
        positivity
      · have hdist : dist z (0 : E × E) ≤ R + 1 := (not_le.mp hz).le
        have hd_max : max ‖z.1‖ ‖z.2‖ ≤ R + 1 := by
          rw [show (0 : E × E) = ((0 : E), (0 : E)) from rfl,
            Prod.dist_eq, dist_zero_right, dist_zero_right] at hdist
          exact hdist
        have hsub_le : ‖z.1 - z.2‖ ≤ 2 * (max R 0 + 1) := by
          calc ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le z.1 z.2
            _ ≤ max ‖z.1‖ ‖z.2‖ + max ‖z.1‖ ‖z.2‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
            _ ≤ (R + 1) + (R + 1) := add_le_add hd_max hd_max
            _ ≤ 2 * (max R 0 + 1) := by linarith [le_max_left R 0]
        have hU_bd : |U (z.1 - z.2)| ≤ M_R := by
          dsimp only [U, M_R]
          rw [interactionKernel_apply, powerKernel_apply, powerKernel_apply]
          have h1 : |‖z.1 - z.2‖ ^ α / α - ‖z.1 - z.2‖ ^ β / β - c₀| ≤
              ‖z.1 - z.2‖ ^ α / α + ‖z.1 - z.2‖ ^ β / β + |c₀| := by
            have ha := div_nonneg (Real.rpow_nonneg (norm_nonneg (z.1 - z.2)) α) hα.le
            have hb := div_nonneg (Real.rpow_nonneg (norm_nonneg (z.1 - z.2)) β) hβ.le
            calc |‖z.1 - z.2‖ ^ α / α - ‖z.1 - z.2‖ ^ β / β - c₀|
                ≤ |‖z.1 - z.2‖ ^ α / α - ‖z.1 - z.2‖ ^ β / β| + |c₀| := abs_sub _ _
              _ ≤ (|‖z.1 - z.2‖ ^ α / α| + |‖z.1 - z.2‖ ^ β / β|) + |c₀| :=
                  add_le_add (abs_sub _ _) le_rfl
              _ = ‖z.1 - z.2‖ ^ α / α + ‖z.1 - z.2‖ ^ β / β + |c₀| := by
                  rw [abs_of_nonneg ha, abs_of_nonneg hb]
          refine h1.trans ?_
          gcongr
        rw [Real.norm_eq_abs, abs_mul, MeasureTheory.radialCutoff_abs]
        exact (mul_le_mul (MeasureTheory.radialCutoff_le_one _ _ _) hU_bd (abs_nonneg _)
          zero_le_one).trans_eq (one_mul M_R)

/-- **Repaired minimizing-sequence compactness**: for `1 ≤ α` and `0 < β < α`, every minimizing
sequence `(μ_k)` in `CenteredWassersteinSpace n α` admits a `d_α`-convergent subsequence whose
limit belongs to `argminSet (energyOnCentered n α β)`. -/
theorem exists_subseq_tendsto_of_tendsto_argminSet_energyOnCentered {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) [Fact (1 ≤ ENNReal.ofReal α)]
    {μs : ℕ → CenteredWassersteinSpace n α}
    (hlim : Tendsto (fun k ↦ energyOnCentered n α β (μs k)) atTop
      (𝓝 (sInf (Set.range (energyOnCentered n α β))))) :
    ∃ ν ∈ argminSet (energyOnCentered n α β), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (μs ∘ φ) atTop (𝓝 ν) := by
  let E := EuclideanSpace ℝ (Fin n)
  let p := ENNReal.ofReal α
  have hα : 0 < α := zero_lt_of_fact
  have htoReal : p.toReal = α := toReal_ofReal_of_fact
  obtain ⟨μ_glob, hμ_glob_min, hμ_glob_cent, hμ_glob_supp, -, -⟩ :=
    exists_centered_isGlobalMinimizer_interactionKernel (n := n) hβ hβα
  let μ₀ : CenteredWassersteinSpace n α :=
    CenteredWassersteinSpace.ofHasFiniteAlphaMomentCentered
      (hμ_glob_supp.hasFiniteAlphaMomentCentered α hμ_glob_cent)
  have hμ₀_min : μ₀ ∈ argminSet (energyOnCentered n α β) := mem_argminSet_iff.mpr fun ν ↦ by
    have hle : interactionEnergy (interactionKernel α β) μ₀.toMeasure ≤
        interactionEnergy (interactionKernel α β) ν.toMeasure := by
      rw [CenteredWassersteinSpace.toMeasure_ofHasFiniteAlphaMomentCentered]
      exact hμ_glob_min.le ν.isCentered.isProbabilityMeasure
    rw [interactionEnergy_eq_coe_energyOnCentered hβ hβα.le μ₀,
      interactionEnergy_eq_coe_energyOnCentered hβ hβα.le ν, EReal.coe_le_coe_iff] at hle
    exact hle
  have hsInf_eq : sInf (Set.range (energyOnCentered n α β)) = energyOnCentered n α β μ₀ :=
    sInf_range_eq_of_mem_argminSet hμ₀_min
  rw [hsInf_eq] at hlim
  obtain ⟨h₀, hh₀⟩ := hlim.bddAbove_range
  have hbdd_sub : Bornology.IsBounded
      {μ : CenteredWassersteinSpace n α | energyOnCentered n α β μ ≤ h₀} :=
    isBounded_sublevel_energyOnCentered hβ hβα h₀
  have hbdd_ws : Bornology.IsBounded (Set.range fun k ↦ (μs k).toWassersteinSpace) := by
    obtain ⟨c, hc⟩ := Metric.isBounded_iff.mp hbdd_sub
    refine Metric.isBounded_iff.mpr ⟨c, fun a ha b hb ↦ ?_⟩
    rcases ha with ⟨i, rfl⟩
    rcases hb with ⟨j, rfl⟩
    exact hc (hh₀ ⟨i, rfl⟩) (hh₀ ⟨j, rfl⟩)
  have htight : IsTightMeasureSet
      {((μ : ProbabilityMeasure E) : Measure E) |
        μ ∈ Set.range fun k ↦ (μs k).toWassersteinSpace} :=
    TauCeti.WassersteinSpace.isTightMeasureSet_of_isBounded hbdd_ws
  obtain ⟨ν_w, ψ, hψ, hweak⟩ :=
    TauCeti.WassersteinSpace.exists_strictMono_tendsto_of_isBounded_of_isTightMeasureSet
      hbdd_ws htight
  let P : ℕ → ProbabilityMeasure E :=
    fun k ↦ ((μs (ψ k)).toWassersteinSpace : ProbabilityMeasure E)
  let m : ℕ → Measure E := fun k ↦ (P k : Measure E)
  let P₀ : ProbabilityMeasure E := (ν_w : ProbabilityMeasure E)
  let m₀ : Measure E := (P₀ : Measure E)
  have hm_eq : ∀ k : ℕ, m k = (μs (ψ k)).toMeasure := fun k ↦
    (CenteredWassersteinSpace.toMeasure_eq (μs (ψ k))).symm
  have hweak_P : Tendsto P atTop (𝓝 P₀) := hweak
  have hweak_prod : Tendsto (fun k ↦ (P k).prod (P k)) atTop (𝓝 (P₀.prod P₀)) :=
    (ProbabilityMeasure.continuous_prod.tendsto (P₀, P₀)).comp (hweak_P.prodMk_nhds hweak_P)
  let c₀ : ℝ := 1 / α - 1 / β
  let U : E → ℝ := fun z ↦ interactionKernel α β z - c₀
  have hU_nonneg : ∀ z : E, 0 ≤ U z := fun z ↦ sub_nonneg.mpr (interactionKernel_ge hβ hβα z)
  have hU_cont : Continuous U := (continuous_interactionKernel hα.le hβ.le).sub continuous_const
  have hU_int_m : ∀ k, Integrable (fun z : E × E ↦ U (z.1 - z.2)) ((m k).prod (m k)) := fun k ↦
    hm_eq k ▸ ((μs (ψ k)).toHasFiniteAlphaMomentCentered.integrable_interactionKernel hβ hβα.le).sub
      (integrable_const c₀)
  have hW_int_m₀ : Integrable (fun z : E × E ↦ interactionKernel α β (z.1 - z.2))
      (m₀.prod m₀) :=
    integrable_interactionKernel_prod_of_wassersteinSpace hβ hβα.le ν_w
  have hU_int_m₀ : Integrable (fun z : E × E ↦ U (z.1 - z.2)) (m₀.prod m₀) :=
    hW_int_m₀.sub (integrable_const c₀)
  have hU_eq_m : ∀ k, ∫ z : E × E, U (z.1 - z.2) ∂((m k).prod (m k)) =
      2 * energyOnCentered n α β (μs (ψ k)) - c₀ := fun k ↦ by
    have h1 := ((μs (ψ k)).toHasFiniteAlphaMomentCentered.integrable_interactionKernel hβ hβα.le)
    rw [hm_eq k, integral_sub h1 (integrable_const c₀), integral_const, probReal_univ, one_smul,
      energyOnCentered_eq_integral hβ hβα.le]
    ring
  let E_raw_m₀ : ℝ := (∫ z : E × E, U (z.1 - z.2) ∂(m₀.prod m₀) + c₀) / 2
  have hE_raw_eq : E_raw_m₀ =
      (interactionEnergy (interactionKernel α β) m₀).toReal := by
    rw [interactionEnergy_of_integrable hW_int_m₀, EReal.toReal_coe]
    dsimp only [E_raw_m₀]
    rw [integral_sub hW_int_m₀ (integrable_const c₀), integral_const, probReal_univ, one_smul]
    ring
  have hcutoff_le_all : ∀ R : ℝ, 0 ≤ R →
      ∫ z : E × E, MeasureTheory.radialCutoff (0 : E × E) R z * U (z.1 - z.2) ∂(m₀.prod m₀) ≤
        2 * energyOnCentered n α β μ₀ - c₀ := fun R _ ↦ by
    let g := bcfCutoffKernel (n := n) hα hβ c₀ R
    have hg_apply : ∀ z : E × E,
        g z = MeasureTheory.radialCutoff (0 : E × E) R z * U (z.1 - z.2) := fun _ ↦ rfl
    have hlim_g : Tendsto (fun k ↦ ∫ z : E × E, g z ∂((m k).prod (m k))) atTop
        (𝓝 (∫ z : E × E, g z ∂(m₀.prod m₀))) := by
      have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak_prod) g
      simpa only [ProbabilityMeasure.toMeasure_prod] using ht
    have hle_k : ∀ k : ℕ, ∫ z : E × E, g z ∂((m k).prod (m k)) ≤
        2 * energyOnCentered n α β (μs (ψ k)) - c₀ := fun k ↦ by
      rw [← hU_eq_m k]
      have hg_int : Integrable (fun z : E × E ↦ g z) ((m k).prod (m k)) :=
        (hU_int_m k).mono' g.continuous.aestronglyMeasurable (.of_forall fun z ↦ by
          rw [hg_apply z, Real.norm_eq_abs, abs_mul, MeasureTheory.radialCutoff_abs,
            abs_of_nonneg (hU_nonneg _)]
          exact mul_le_of_le_one_left (hU_nonneg _) (MeasureTheory.radialCutoff_le_one _ _ _))
      refine integral_mono hg_int (hU_int_m k) fun z ↦ ?_
      rw [hg_apply z]
      exact mul_le_of_le_one_left (hU_nonneg _) (MeasureTheory.radialCutoff_le_one _ _ _)
    have hlim_rhs : Tendsto (fun k ↦ 2 * energyOnCentered n α β (μs (ψ k)) - c₀) atTop
        (𝓝 (2 * energyOnCentered n α β μ₀ - c₀)) :=
      ((hlim.comp hψ.tendsto_atTop).const_mul 2).sub_const c₀
    exact le_of_tendsto_of_tendsto hlim_g hlim_rhs (.of_forall hle_k)
  have hcutoff_tendsto_m₀ : Tendsto
      (fun N : ℕ ↦ ∫ z : E × E,
        MeasureTheory.radialCutoff (0 : E × E) (N : ℝ) z * U (z.1 - z.2) ∂(m₀.prod m₀))
      atTop (𝓝 (∫ z : E × E, U (z.1 - z.2) ∂(m₀.prod m₀))) := by
    refine tendsto_integral_of_dominated_convergence (fun z ↦ U (z.1 - z.2))
      (fun N ↦ ((MeasureTheory.continuous_radialCutoff 0 (N : ℝ)).mul
        (hU_cont.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable)
      hU_int_m₀ (fun N ↦ .of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, MeasureTheory.radialCutoff_abs, abs_of_nonneg (hU_nonneg _)]
      exact mul_le_of_le_one_left (hU_nonneg _) (MeasureTheory.radialCutoff_le_one _ _ _)
    · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (dist z (0 : E × E))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ici_mem_atTop N₀] with N hN
      have hdist_le : dist z (0 : E × E) ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr hN)
      rw [MeasureTheory.radialCutoff_eq_one_of_dist_le hdist_le, one_mul]
  have hm₀_eq : ∫ z : E × E, U (z.1 - z.2) ∂(m₀.prod m₀) =
      2 * energyOnCentered n α β μ₀ - c₀ := by
    refine le_antisymm ?_ ?_
    · exact le_of_tendsto hcutoff_tendsto_m₀
        (.of_forall fun N ↦ hcutoff_le_all N (Nat.cast_nonneg N))
    · have hmin_raw : interactionEnergy (interactionKernel α β) μ₀.toMeasure ≤
          interactionEnergy (interactionKernel α β) m₀ := by
        rw [CenteredWassersteinSpace.toMeasure_ofHasFiniteAlphaMomentCentered]
        exact hμ_glob_min.le (inferInstance : IsProbabilityMeasure m₀)
      rw [interactionEnergy_eq_coe_energyOnCentered hβ hβα.le μ₀,
        interactionEnergy_of_integrable hW_int_m₀, EReal.coe_le_coe_iff] at hmin_raw
      have hmin_le : energyOnCentered n α β μ₀ ≤ E_raw_m₀ := by
        rw [hE_raw_eq, interactionEnergy_of_integrable hW_int_m₀, EReal.toReal_coe]
        exact hmin_raw
      dsimp only [E_raw_m₀] at hmin_le
      linarith
  have htail_edist : ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ≥0, ∀ᶠ k in atTop,
      ∫⁻ x in {x : E | r < nndist (0 : E) x}, edist (0 : E) x ^ α ∂(m k) ≤ ε := by
    intro ε hε
    obtain ⟨η, hη_pos, hη_le⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ ε := by
      by_cases htop : ε = ∞
      · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
    have hrad_m₀ : Tendsto
        (fun N : ℕ ↦ ∫ x : E, MeasureTheory.radialCutoff (0 : E) (N : ℝ) x ∂m₀)
        atTop (𝓝 (1 : ℝ)) := by
      have h1 : (1 : ℝ) = ∫ _x : E, (1 : ℝ) ∂m₀ := by
        rw [integral_const, probReal_univ, one_smul]
      rw [h1]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ (MeasureTheory.continuous_radialCutoff 0 (N : ℝ)).aestronglyMeasurable)
        (integrable_const _) (fun N ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs, MeasureTheory.radialCutoff_abs]
        exact MeasureTheory.radialCutoff_le_one _ _ _
      · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (dist x (0 : E))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ici_mem_atTop N₀] with N hN
        exact (MeasureTheory.radialCutoff_eq_one_of_dist_le
          (hN₀.trans (Nat.cast_le.mpr hN))).symm
    obtain ⟨R₀, hR₀_ge, _⟩ :=
      ((hrad_m₀.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))).and
        (eventually_ge_atTop (1 : ℕ))).exists
    let φ₀ : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : E ↦ MeasureTheory.radialCutoff (0 : E) (R₀ : ℝ) x)
      (MeasureTheory.continuous_radialCutoff 0 (R₀ : ℝ)) 1 fun x ↦ by
        rw [Real.norm_eq_abs, MeasureTheory.radialCutoff_abs]
        exact MeasureTheory.radialCutoff_le_one _ _ _
    have hφ₀_lim : Tendsto (fun k ↦ ∫ x : E, φ₀ x ∂(m k)) atTop (𝓝 (∫ x : E, φ₀ x ∂m₀)) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak_P) φ₀
    have hφ₀_gt : (1 / 2 : ℝ) < ∫ x : E, φ₀ x ∂m₀ := by
      change (1 / 2 : ℝ) < ∫ x : E, MeasureTheory.radialCutoff (0 : E) (R₀ : ℝ) x ∂m₀
      linarith
    have hev_mass : ∀ᶠ k in atTop,
        (1 / 2 : ℝ) ≤ (m k).real (closedBall (0 : E) ((R₀ : ℝ) + 1)) := by
      filter_upwards [hφ₀_lim.eventually (lt_mem_nhds hφ₀_gt)] with k hk
      have hle_ind : ∫ x : E, φ₀ x ∂(m k) ≤
          ∫ x : E, (closedBall (0 : E) ((R₀ : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x ∂(m k) := by
        refine integral_mono (Integrable.of_bound φ₀.continuous.aestronglyMeasurable 1
          (.of_forall fun x ↦ by
            change |MeasureTheory.radialCutoff (0 : E) (R₀ : ℝ) x| ≤ 1
            rw [MeasureTheory.radialCutoff_abs]
            exact MeasureTheory.radialCutoff_le_one _ _ _))
          ((integrable_const (1 : ℝ)).indicator isClosed_closedBall.measurableSet) fun x ↦ ?_
        by_cases hx : x ∈ closedBall (0 : E) ((R₀ : ℝ) + 1)
        · rw [Set.indicator_of_mem hx]
          exact MeasureTheory.radialCutoff_le_one _ _ _
        · rw [Set.indicator_of_notMem hx]
          have hdist : (R₀ : ℝ) + 1 ≤ dist x (0 : E) := by
            rw [mem_closedBall, not_le] at hx
            exact hx.le
          exact (MeasureTheory.radialCutoff_eq_zero_of_le_dist hdist).le
      rw [integral_indicator isClosed_closedBall.measurableSet, integral_const, smul_eq_mul,
        mul_one, Measure.real, Measure.restrict_apply_univ] at hle_ind
      rw [Measure.real]
      linarith
    obtain ⟨C, _, hC⟩ := exists_pos_interactionKernel_ge_norm_rpow (n := n) hβ hβα
    let C' : ℝ := max (C + c₀) 1
    have hC'_pos : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
    let c₂ : ℝ := 1 / (4 * α * (2 : ℝ) ^ α)
    have hc₂_pos : 0 < c₂ := by positivity
    let R₃ : ℝ := max (2 * ((R₀ : ℝ) + 1)) ((C' / c₂) ^ (1 / α))
    have hR₃_nonneg : 0 ≤ R₃ := le_trans (by positivity) (le_max_left _ _)
    have hR₃_pow : C' ≤ c₂ * R₃ ^ α := by
      have h1 : (C' / c₂) ^ (1 / α) ≤ R₃ := le_max_right _ _
      have h2 : C' / c₂ ≤ R₃ ^ α := by
        have hrp := Real.rpow_le_rpow (by positivity) h1 hα.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at hrp
      exact (div_le_iff₀' hc₂_pos).mp h2
    have hpt_lower : ∀ x y : E, R₃ ≤ ‖x‖ → ‖y‖ ≤ (R₀ : ℝ) + 1 →
        c₂ * ‖x‖ ^ α ≤ U (x - y) := fun x y hxR hyR ↦ by
      have hy_half : 2 * ‖y‖ ≤ ‖x‖ := by
        calc 2 * ‖y‖ ≤ 2 * ((R₀ : ℝ) + 1) := by linarith
          _ ≤ R₃ := le_max_left _ _
          _ ≤ ‖x‖ := hxR
      have hsub_half : ‖x‖ / 2 ≤ ‖x - y‖ := by
        linarith [norm_sub_norm_le x y]
      have hsub_rpow : ‖x‖ ^ α / (2 : ℝ) ^ α ≤ ‖x - y‖ ^ α := by
        calc ‖x‖ ^ α / (2 : ℝ) ^ α = (‖x‖ / 2) ^ α :=
              (Real.div_rpow (norm_nonneg x) zero_le_two α).symm
          _ ≤ ‖x - y‖ ^ α := Real.rpow_le_rpow (by positivity) hsub_half hα.le
      have hkernel : 2 * c₂ * ‖x‖ ^ α - C' ≤ U (x - y) := by
        have hW := hC (x - y)
        have hU_ge : (1 / (2 * α)) * ‖x - y‖ ^ α - C' ≤ U (x - y) := by
          dsimp only [U]
          linarith [le_max_left (C + c₀) 1]
        have h2c : 2 * c₂ * ‖x‖ ^ α = (1 / (2 * α)) * (‖x‖ ^ α / (2 : ℝ) ^ α) := by
          dsimp only [c₂]; ring
        rw [h2c]
        have hmul := mul_le_mul_of_nonneg_left hsub_rpow (show 0 ≤ 1 / (2 * α) by positivity)
        linarith
      have hC'_x : C' ≤ c₂ * ‖x‖ ^ α :=
        hR₃_pow.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hR₃_nonneg hxR hα.le) hc₂_pos.le)
      linarith
    let δ_tail : ℝ := (1 / 2) * c₂ * η
    have hδ_pos : 0 < δ_tail := by positivity
    have hdiff_m₀ : Tendsto (fun N : ℕ ↦
        ∫ z : E × E, U (z.1 - z.2) ∂(m₀.prod m₀) -
          ∫ z : E × E, MeasureTheory.radialCutoff (0 : E × E) (N : ℝ) z *
            U (z.1 - z.2) ∂(m₀.prod m₀)) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∫ z : E × E, U (z.1 - z.2) ∂(m₀.prod m₀))).sub
          hcutoff_tendsto_m₀
    obtain ⟨N, hN_lt, _⟩ :=
      ((hdiff_m₀.eventually (gt_mem_nhds hδ_pos)).and (eventually_ge_atTop (1 : ℕ))).exists
    let g_N := bcfCutoffKernel (n := n) hα hβ c₀ (N : ℝ)
    have hg_N_apply : ∀ z : E × E,
        g_N z = MeasureTheory.radialCutoff (0 : E × E) (N : ℝ) z * U (z.1 - z.2) := fun _ ↦ rfl
    have hlim_tail_k : Tendsto (fun k ↦
        ∫ z : E × E, (1 - MeasureTheory.radialCutoff (0 : E × E) (N : ℝ) z) *
          U (z.1 - z.2) ∂((m k).prod (m k))) atTop
        (𝓝 (∫ z : E × E, U (z.1 - z.2) ∂(m₀.prod m₀) -
          ∫ z : E × E, MeasureTheory.radialCutoff (0 : E × E) (N : ℝ) z *
            U (z.1 - z.2) ∂(m₀.prod m₀))) := by
      have hU_lim : Tendsto (fun k ↦ ∫ z : E × E, U (z.1 - z.2) ∂((m k).prod (m k))) atTop
          (𝓝 (∫ z : E × E, U (z.1 - z.2) ∂(m₀.prod m₀))) := by
        simp_rw [hU_eq_m, hm₀_eq]
        exact ((hlim.comp hψ.tendsto_atTop).const_mul 2).sub_const c₀
      have hg_lim : Tendsto (fun k ↦ ∫ z : E × E, g_N z ∂((m k).prod (m k))) atTop
          (𝓝 (∫ z : E × E, g_N z ∂(m₀.prod m₀))) := by
        have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak_prod) g_N
        simpa only [ProbabilityMeasure.toMeasure_prod] using ht
      have hsub_eq : ∀ k : ℕ,
          ∫ z : E × E, (1 - MeasureTheory.radialCutoff (0 : E × E) (N : ℝ) z) *
            U (z.1 - z.2) ∂((m k).prod (m k)) =
            ∫ z : E × E, U (z.1 - z.2) ∂((m k).prod (m k)) -
              ∫ z : E × E, g_N z ∂((m k).prod (m k)) := fun k ↦ by
        have hg_int : Integrable (fun z : E × E ↦ g_N z) ((m k).prod (m k)) :=
          (hU_int_m k).mono' g_N.continuous.aestronglyMeasurable (.of_forall fun z ↦ by
            rw [hg_N_apply z, Real.norm_eq_abs, abs_mul, MeasureTheory.radialCutoff_abs,
              abs_of_nonneg (hU_nonneg _)]
            exact mul_le_of_le_one_left (hU_nonneg _) (MeasureTheory.radialCutoff_le_one _ _ _))
        rw [← integral_sub (hU_int_m k) hg_int]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [hg_N_apply z]
        ring
      simp_rw [hsub_eq]
      exact hU_lim.sub hg_lim
    have hev_tail_k : ∀ᶠ k in atTop,
        ∫ z : E × E, (1 - MeasureTheory.radialCutoff (0 : E × E) (N : ℝ) z) *
          U (z.1 - z.2) ∂((m k).prod (m k)) ≤ δ_tail :=
      (hlim_tail_k.eventually (gt_mem_nhds hN_lt)).mono fun _ hk ↦ hk.le
    let r_real : ℝ := max ((N : ℝ) + 1) R₃
    have hr_nonneg : 0 ≤ r_real := le_trans (by positivity) (le_max_left _ _)
    let r : ℝ≥0 := ⟨r_real, hr_nonneg⟩
    refine ⟨r, ?_⟩
    filter_upwards [hev_mass, hev_tail_k] with k hk_mass hk_tail
    let S : Set E := {x : E | (r : ℝ) < dist (0 : E) x}
    let T : Set E := closedBall (0 : E) ((R₀ : ℝ) + 1)
    have hS_meas : MeasurableSet S :=
      measurableSet_lt measurable_const (continuous_const.dist continuous_id).measurable
    have hT_meas : MeasurableSet T := isClosed_closedBall.measurableSet
    have hm_int : Integrable (fun x : E ↦ ‖x‖ ^ α) (m k) := by
      rw [hm_eq k]
      simpa only [dist_zero_right] using
        MeasureTheory.integrable_dist_rpow_of_hasFiniteMoment (μs (ψ k)).hasFiniteMoment hα.le
          htoReal.symm.le 0
    have htail_int : Integrable
        (fun z : E × E ↦ (1 - MeasureTheory.radialCutoff (0 : E × E) (N : ℝ) z) *
          U (z.1 - z.2)) ((m k).prod (m k)) := by
      refine (hU_int_m k).mono'
        (((continuous_const.sub (MeasureTheory.continuous_radialCutoff 0 (N : ℝ))).mul
          (hU_cont.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hU_nonneg _),
        abs_of_nonneg (sub_nonneg.mpr (MeasureTheory.radialCutoff_le_one _ _ _))]
      exact mul_le_of_le_one_left (hU_nonneg _)
        (by linarith [MeasureTheory.radialCutoff_nonneg (0 : E × E) (N : ℝ) z])
    have hleft_int : Integrable (fun z : E × E ↦ c₂ * ‖z.1‖ ^ α)
        (((m k).restrict S).prod ((m k).restrict T)) :=
      (hm_int.restrict.comp_fst ((m k).restrict T)).const_mul c₂
    have hprod_rest :
        (m k).real T * (c₂ * ∫ x in S, ‖x‖ ^ α ∂(m k)) =
          ∫ z : E × E, c₂ * ‖z.1‖ ^ α ∂(((m k).restrict S).prod ((m k).restrict T)) := by
      rw [integral_prod _ hleft_int]
      simp only [integral_const, Measure.restrict_apply_univ, smul_eq_mul,
        integral_const_mul, Measure.real]
    have hmono_rest :
        ∫ z : E × E, c₂ * ‖z.1‖ ^ α ∂(((m k).restrict S).prod ((m k).restrict T)) ≤
          ∫ z : E × E, (1 - MeasureTheory.radialCutoff (0 : E × E) (N : ℝ) z) *
            U (z.1 - z.2) ∂(((m k).restrict S).prod ((m k).restrict T)) := by
      rw [Measure.prod_restrict]
      have hleft_int' : Integrable (fun z : E × E ↦ c₂ * ‖z.1‖ ^ α)
          (((m k).prod (m k)).restrict (S ×ˢ T)) := by
        rw [← Measure.prod_restrict]
        exact hleft_int
      refine integral_mono_ae hleft_int' htail_int.restrict ?_
      filter_upwards [ae_restrict_mem (hS_meas.prod hT_meas)] with z ⟨hzS, hzT⟩
      have hz1_gt : r_real < ‖z.1‖ := by
        dsimp only [S] at hzS
        rw [mem_ofPred_eq, dist_zero_left, show (r : ℝ) = r_real from NNReal.coe_mk _ _] at hzS
        exact hzS
      have hz2_le : ‖z.2‖ ≤ (R₀ : ℝ) + 1 := mem_closedBall_zero_iff.mp hzT
      have hdist_N : (N : ℝ) + 1 ≤ dist z (0 : E × E) := by
        rw [show (0 : E × E) = ((0 : E), (0 : E)) from rfl,
          Prod.dist_eq, dist_zero_right, dist_zero_right]
        exact (le_max_left ((N : ℝ) + 1) R₃).trans (le_trans hz1_gt.le (le_max_left _ _))
      rw [MeasureTheory.radialCutoff_eq_zero_of_le_dist hdist_N, sub_zero, one_mul]
      exact hpt_lower z.1 z.2 ((le_max_right ((N : ℝ) + 1) R₃).trans hz1_gt.le) hz2_le
    have hrest_le_full :
        ∫ z : E × E, (1 - MeasureTheory.radialCutoff (0 : E × E) (N : ℝ) z) *
          U (z.1 - z.2) ∂(((m k).restrict S).prod ((m k).restrict T)) ≤
          ∫ z : E × E, (1 - MeasureTheory.radialCutoff (0 : E × E) (N : ℝ) z) *
            U (z.1 - z.2) ∂((m k).prod (m k)) := by
      rw [Measure.prod_restrict]
      exact setIntegral_le_integral htail_int (.of_forall fun z ↦
        mul_nonneg (sub_nonneg.mpr (MeasureTheory.radialCutoff_le_one _ _ _)) (hU_nonneg _))
    have hS_int_nonneg : 0 ≤ c₂ * ∫ x in S, ‖x‖ ^ α ∂(m k) :=
      mul_nonneg hc₂_pos.le
        (setIntegral_nonneg hS_meas fun x _ ↦ Real.rpow_nonneg (norm_nonneg x) α)
    have hchain : (1 / 2 : ℝ) * (c₂ * ∫ x in S, ‖x‖ ^ α ∂(m k)) ≤ (1 / 2) * c₂ * η := by
      calc (1 / 2 : ℝ) * (c₂ * ∫ x in S, ‖x‖ ^ α ∂(m k))
          ≤ (m k).real T * (c₂ * ∫ x in S, ‖x‖ ^ α ∂(m k)) :=
            mul_le_mul_of_nonneg_right hk_mass hS_int_nonneg
        _ = ∫ z : E × E, c₂ * ‖z.1‖ ^ α ∂(((m k).restrict S).prod ((m k).restrict T)) :=
            hprod_rest
        _ ≤ ∫ z : E × E, (1 - MeasureTheory.radialCutoff (0 : E × E) (N : ℝ) z) *
              U (z.1 - z.2) ∂((m k).prod (m k)) := hmono_rest.trans hrest_le_full
        _ ≤ (1 / 2) * c₂ * η := hk_tail
    have hS_le_η : ∫ x in S, ‖x‖ ^ α ∂(m k) ≤ η := by
      have hpos_half_c₂ : 0 < (1 / 2 : ℝ) * c₂ := by positivity
      have hmul : ((1 / 2 : ℝ) * c₂) * ∫ x in S, ‖x‖ ^ α ∂(m k) ≤ ((1 / 2 : ℝ) * c₂) * η := by
        linarith
      exact le_of_mul_le_mul_left hmul hpos_half_c₂
    have hSnndist : {x : E | r < nndist (0 : E) x} = S := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, dist_nndist, NNReal.coe_lt_coe]
    have hl_ne_top : ∫⁻ x in S, edist (0 : E) x ^ α ∂(m k) ≠ ∞ := by
      have hle_full : ∫⁻ x in S, edist (0 : E) x ^ α ∂(m k) ≤
          ∫⁻ x : E, edist (0 : E) x ^ α ∂(m k) := setLIntegral_le_lintegral _ _
      refine ne_top_of_le_ne_top ?_ hle_full
      rw [← htoReal]
      exact (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        ofReal_ne_zero_of_fact ENNReal.ofReal_ne_top 0 (m k)).mp
        (hm_eq k ▸ (μs (ψ k)).hasFiniteMoment)
    have hset_eq : ∫ x in S, ‖x‖ ^ α ∂(m k) =
        (∫⁻ x in S, edist (0 : E) x ^ α ∂(m k)).toReal := by
      have hs := MeasureTheory.setIntegral_dist_rpow_eq_toReal_setLIntegral
        (μ := m k) (s := S) (x₀ := 0) hα.le hl_ne_top
      simpa only [dist_zero_right] using hs
    rw [hSnndist]
    calc ∫⁻ x in S, edist (0 : E) x ^ α ∂(m k)
        = ENNReal.ofReal (∫ x in S, ‖x‖ ^ α ∂(m k)) := by
          rw [hset_eq, ENNReal.ofReal_toReal hl_ne_top]
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hS_le_η
      _ ≤ ε := hη_le
  have hmom_lim : Tendsto (fun k ↦ ∫⁻ x : E, edist (0 : E) x ^ α ∂(m k)) atTop
      (𝓝 (∫⁻ x : E, edist (0 : E) x ^ α ∂m₀)) :=
    TauCeti.tendsto_lintegral_edist_rpow hα hweak_P 0 htail_edist
  have hW_lim : Tendsto (fun k ↦ TauCeti.wassersteinEDist p (m k) m₀) atTop (𝓝 0) := by
    have hm₀_ne_top : ∫⁻ x : E, edist (0 : E) x ^ p.toReal ∂m₀ ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        ofReal_ne_zero_of_fact ENNReal.ofReal_ne_top 0 m₀).mp ν_w.hasFiniteMoment
    rw [htoReal] at hm₀_ne_top
    refine TauCeti.tendsto_wassersteinEDist_of_tendsto_probabilityMeasure_of_tendsto_lintegral
      ofReal_ne_zero_of_fact ENNReal.ofReal_ne_top hweak_P 0 ?_ ?_
    · rwa [htoReal]
    · rwa [htoReal]
  have hws_lim : Tendsto (fun k ↦ (μs (ψ k)).toWassersteinSpace) atTop (𝓝 ν_w) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine hW_lim.congr fun k ↦ ?_
    rw [TauCeti.WassersteinSpace.edist_def]
  have hν_mem_range : ν_w ∈ Set.range (CenteredWassersteinSpace.toWassersteinSpace
      (n := n) (α := α)) :=
    (CenteredWassersteinSpace.isClosed_range_toWassersteinSpace n α).mem_of_tendsto hws_lim
      (.of_forall fun k ↦ ⟨μs (ψ k), rfl⟩)
  obtain ⟨ν, hν⟩ := hν_mem_range
  have hc_lim : Tendsto (fun k ↦ μs (ψ k)) atTop (𝓝 ν) := by
    rw [(CenteredWassersteinSpace.isClosedEmbedding_toWassersteinSpace n α)
      |>.toIsInducing.tendsto_nhds_iff, hν]
    exact hws_lim
  have hE_cont : Continuous (energyOnCentered n α β) := continuous_energyOnCentered hβ hβα.le
  have hE_lim1 : Tendsto (fun k ↦ energyOnCentered n α β (μs (ψ k))) atTop
      (𝓝 (energyOnCentered n α β ν)) :=
    (hE_cont.tendsto ν).comp hc_lim
  have hE_lim2 : Tendsto (fun k ↦ energyOnCentered n α β (μs (ψ k))) atTop
      (𝓝 (energyOnCentered n α β μ₀)) :=
    hlim.comp hψ.tendsto_atTop
  have hE_eq : energyOnCentered n α β ν = energyOnCentered n α β μ₀ :=
    tendsto_nhds_unique hE_lim1 hE_lim2
  refine ⟨ν, mem_argminSet_iff.mpr fun ρ ↦ ?_, ψ, hψ, hc_lim⟩
  rw [hE_eq]
  exact mem_argminSet_iff.mp hμ₀_min ρ

/-- For `1 ≤ α` and `0 < β < α`, the global minimizer set `argminSet (energyOnCentered n α β)`
is compact in `CenteredWassersteinSpace n α`. -/
theorem isCompact_argminSet_energyOnCentered {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) [Fact (1 ≤ ENNReal.ofReal α)] :
    IsCompact (argminSet (energyOnCentered n α β)) := by
  refine isCompact_iff_isSeqCompact.mpr fun u hu ↦ ?_
  obtain ⟨μ₀, hμ₀⟩ := argminSet_energyOnCentered_nonempty (n := n) hβ hβα
  have hsInf : sInf (Set.range (energyOnCentered n α β)) = energyOnCentered n α β μ₀ :=
    sInf_range_eq_of_mem_argminSet hμ₀
  have hlim : Tendsto (fun k ↦ energyOnCentered n α β (u k)) atTop
      (𝓝 (sInf (Set.range (energyOnCentered n α β)))) := by
    rw [hsInf]
    have hconst : (fun k ↦ energyOnCentered n α β (u k)) = fun _ ↦ energyOnCentered n α β μ₀ :=
      funext fun k ↦ eq_of_mem_argminSet (hu k) hμ₀
    rw [hconst]
    exact tendsto_const_nhds
  exact exists_subseq_tendsto_of_tendsto_argminSet_energyOnCentered hβ hβα hlim

/-- For `1 ≤ α` and `0 < β ≤ α`, `argminSet (energyOnCentered n α β)` is closed in
`CenteredWassersteinSpace n α`. -/
theorem isClosed_argminSet_energyOnCentered {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β ≤ α) [Fact (1 ≤ ENNReal.ofReal α)] :
    IsClosed (argminSet (energyOnCentered n α β)) :=
  isClosed_argminSet (continuous_energyOnCentered hβ hβα)

/-- **Lyapunov energy-level sandwich**: for `1 ≤ α`, `0 < β < α`, and any `ε > 0`, there exist
`δ > 0` and `h : ℝ` such that `Metric.thickening δ (argminSet E) ⊆ {μ | E μ < h}` and
`{μ | E μ < h} ⊆ Metric.thickening ε (argminSet E)` in `CenteredWassersteinSpace n α`. -/
theorem exists_thickening_argminSet_energyOnCentered_subset {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) [Fact (1 ≤ ENNReal.ofReal α)] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ h : ℝ,
      Metric.thickening δ (argminSet (energyOnCentered n α β)) ⊆
        {μ | energyOnCentered n α β μ < h} ∧
      {μ | energyOnCentered n α β μ < h} ⊆
        Metric.thickening ε (argminSet (energyOnCentered n α β)) := by
  let E := energyOnCentered n α β
  let A := argminSet E
  have hE_cont : Continuous E := continuous_energyOnCentered hβ hβα.le
  obtain ⟨μ₀, hμ₀⟩ := argminSet_energyOnCentered_nonempty (n := n) hβ hβα
  have hsInf : sInf (Set.range E) = E μ₀ := sInf_range_eq_of_mem_argminSet hμ₀
  have hex_h : ∃ h : ℝ, E μ₀ < h ∧ {μ | E μ < h} ⊆ Metric.thickening ε A := by
    by_contra hnot
    push Not at hnot
    have hpick : ∀ k : ℕ, ∃ μ : CenteredWassersteinSpace n α,
        E μ < E μ₀ + 1 / ((k : ℝ) + 1) ∧ μ ∉ Metric.thickening ε A := by
      intro k
      have hk : E μ₀ < E μ₀ + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
      obtain ⟨μ, hμ_lt, hμ_not⟩ := not_subset.mp (hnot (E μ₀ + 1 / ((k : ℝ) + 1)) hk)
      exact ⟨μ, hμ_lt, hμ_not⟩
    choose u hu_lt hu_not using hpick
    have hlim : Tendsto (fun k ↦ E (u k)) atTop (𝓝 (sInf (Set.range E))) := by
      rw [hsInf]
      have h0 : Tendsto (fun k : ℕ ↦ E μ₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 (E μ₀)) := by
        simpa using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (.of_forall fun k ↦ mem_argminSet_iff.mp hμ₀ (u k)) (.of_forall fun k ↦ (hu_lt k).le)
    obtain ⟨ν, hν_min, φ, -, hφ_lim⟩ :=
      exists_subseq_tendsto_of_tendsto_argminSet_energyOnCentered hβ hβα hlim
    have hν_mem : ν ∈ Metric.thickening ε A := Metric.self_subset_thickening hε A hν_min
    obtain ⟨k, hk⟩ := (hφ_lim.eventually (Metric.isOpen_thickening.mem_nhds hν_mem)).exists
    exact hu_not (φ k) hk
  obtain ⟨h, hh_gt, hUp⟩ := hex_h
  have hA_sub : A ⊆ {μ | E μ < h} := fun μ hμ ↦ (eq_of_mem_argminSet hμ hμ₀).trans_lt hh_gt
  obtain ⟨δ, hδ, hLow⟩ :=
    (isCompact_argminSet_energyOnCentered hβ hβα).exists_thickening_subset_open
    (isOpen_Iio.preimage hE_cont) hA_sub
  exact ⟨δ, hδ, h, hLow, hUp⟩

/-- **`infDist` form of the Lyapunov energy-level sandwich** on `CenteredWassersteinSpace n α`. -/
theorem exists_infDist_argminSet_energyOnCentered_subset {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) [Fact (1 ≤ ENNReal.ofReal α)] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ h : ℝ,
      {μ : CenteredWassersteinSpace n α |
        Metric.infDist μ (argminSet (energyOnCentered n α β)) < δ} ⊆
        {μ | energyOnCentered n α β μ < h} ∧
      {μ | energyOnCentered n α β μ < h} ⊆
        {μ : CenteredWassersteinSpace n α |
          Metric.infDist μ (argminSet (energyOnCentered n α β)) < ε} := by
  have hne := argminSet_energyOnCentered_nonempty (n := n) (α := α) hβ hβα
  have hEq : ∀ r : ℝ, Metric.thickening r (argminSet (energyOnCentered n α β)) =
      {μ | Metric.infDist μ (argminSet (energyOnCentered n α β)) < r} := fun r ↦ by
    ext μ
    exact Metric.mem_thickening_iff_infDist_lt hne
  simpa only [← hEq] using exists_thickening_argminSet_energyOnCentered_subset hβ hβα hε

/-- **Uniform `$d_\alpha$`-Lyapunov stability (`infDist` form)**: for `1 ≤ α`, `0 < β < α`, and
any `ε > 0`, there exists `δ > 0` such that every energy-nonincreasing curve
`μ : ℝ → CenteredWassersteinSpace n α` starting within `d_α`-distance `δ` of the minimizer set at
`t₀` remains within `d_α`-distance `ε` of the minimizer set for all `t ≥ t₀`. -/
theorem lyapunov_stability_energyOnCentered_infDist {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) [Fact (1 ≤ ENNReal.ofReal α)] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ : ℝ → CenteredWassersteinSpace n α) (t₀ : ℝ),
      Metric.infDist (μ t₀) (argminSet (energyOnCentered n α β)) < δ →
      (∀ t ≥ t₀, energyOnCentered n α β (μ t) ≤ energyOnCentered n α β (μ t₀)) →
      ∀ t ≥ t₀, Metric.infDist (μ t) (argminSet (energyOnCentered n α β)) < ε := by
  obtain ⟨δ, hδ, h, hLow, hUp⟩ := exists_infDist_argminSet_energyOnCentered_subset hβ hβα hε
  refine ⟨δ, hδ, fun μ t₀ ht₀ hDec t ht ↦ hUp ?_⟩
  exact (hDec t ht).trans_lt (hLow ht₀)

/-- **Uniform `$d_\alpha$`-Lyapunov stability (existential minimizer form)**: for `1 ≤ α`,
`0 < β < α`, and any `ε > 0`, there exists `δ > 0` such that any curve
`μ : ℝ → CenteredWassersteinSpace n α` starting within `d_α`-distance `δ` of some energy minimizer
at `t₀` and satisfying `E (μ t) ≤ E (μ t₀)` for all `t ≥ t₀` remains within `d_α`-distance `ε` of
an energy minimizer for all `t ≥ t₀`. -/
theorem lyapunov_stability_energyOnCentered {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) [Fact (1 ≤ ENNReal.ofReal α)] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ : ℝ → CenteredWassersteinSpace n α) (t₀ : ℝ),
      (∃ ν₀ ∈ argminSet (energyOnCentered n α β), dist (μ t₀) ν₀ < δ) →
      (∀ t ≥ t₀, energyOnCentered n α β (μ t) ≤ energyOnCentered n α β (μ t₀)) →
      ∀ t ≥ t₀, ∃ ν ∈ argminSet (energyOnCentered n α β), dist (μ t) ν < ε := by
  obtain ⟨δ, hδ, h, hLow, hUp⟩ := exists_thickening_argminSet_energyOnCentered_subset hβ hβα hε
  refine ⟨δ, hδ, fun μ t₀ ⟨ν₀, hν₀, hdist⟩ hDec t ht ↦ ?_⟩
  have ht₀_thick : μ t₀ ∈ Metric.thickening δ (argminSet (energyOnCentered n α β)) :=
    Metric.mem_thickening_iff.mpr ⟨ν₀, hν₀, hdist⟩
  exact Metric.mem_thickening_iff.mp (hUp ((hDec t ht).trans_lt (hLow ht₀_thick)))

/-- Discrete-time `$d_\alpha$`-Lyapunov stability for `ℕ → CenteredWassersteinSpace n α`. -/
theorem lyapunov_stability_nat_energyOnCentered {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) [Fact (1 ≤ ENNReal.ofReal α)] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ : ℕ → CenteredWassersteinSpace n α) (k₀ : ℕ),
      (∃ ν₀ ∈ argminSet (energyOnCentered n α β), dist (μ k₀) ν₀ < δ) →
      (∀ k ≥ k₀, energyOnCentered n α β (μ k) ≤ energyOnCentered n α β (μ k₀)) →
      ∀ k ≥ k₀, ∃ ν ∈ argminSet (energyOnCentered n α β), dist (μ k) ν < ε := by
  obtain ⟨δ, hδ, h, hLow, hUp⟩ := exists_thickening_argminSet_energyOnCentered_subset hβ hβα hε
  refine ⟨δ, hδ, fun μ k₀ ⟨ν₀, hν₀, hdist⟩ hDec k hk ↦ ?_⟩
  have hk₀_thick : μ k₀ ∈ Metric.thickening δ (argminSet (energyOnCentered n α β)) :=
    Metric.mem_thickening_iff.mpr ⟨ν₀, hν₀, hdist⟩
  exact Metric.mem_thickening_iff.mp (hUp ((hDec k hk).trans_lt (hLow hk₀_thick)))

/-- **Model-independent `$d_\alpha$`-Lyapunov stability for energy-dissipating flows**: any flow
`μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))` starting at `t₀` with finite `α`-moment within
`d_α`-distance `δ` of an energy minimizer, preserving `IsCentered` (nonnegativity, unit mass,
zero center of mass), and dissipating `interactionEnergy (interactionKernel α β)` automatically
retains finite `α`-moments and remains within `d_α`-distance `ε` of an energy minimizer for all
`t ≥ t₀`. -/
theorem lyapunov_stability_energyOnCentered_of_dissipative {n : ℕ} {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) [Fact (1 ≤ ENNReal.ofReal α)] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (μ : ℝ → Measure (EuclideanSpace ℝ (Fin n))) (t₀ : ℝ)
      (h₀ : HasFiniteAlphaMomentCentered α (μ t₀)),
      (∃ ν₀ ∈ argminSet (energyOnCentered n α β),
        dist (CenteredWassersteinSpace.ofHasFiniteAlphaMomentCentered h₀) ν₀ < δ) →
      (∀ t ≥ t₀, IsCentered (μ t)) →
      (∀ t ≥ t₀, interactionEnergy (interactionKernel α β) (μ t) ≤
        interactionEnergy (interactionKernel α β) (μ t₀)) →
      ∀ t ≥ t₀, ∃ (ht : HasFiniteAlphaMomentCentered α (μ t)),
        ∃ ν ∈ argminSet (energyOnCentered n α β),
          dist (CenteredWassersteinSpace.ofHasFiniteAlphaMomentCentered ht) ν < ε := by
  have hα : 0 < α := zero_lt_of_fact
  obtain ⟨δ, hδ, h, hLow, hUp⟩ := exists_thickening_argminSet_energyOnCentered_subset hβ hβα hε
  refine ⟨δ, hδ, fun μ t₀ h₀ ⟨ν₀, hν₀, hdist⟩ hcent hdiss t ht_ge ↦ ?_⟩
  let μ₀ : CenteredWassersteinSpace n α :=
    CenteredWassersteinSpace.ofHasFiniteAlphaMomentCentered h₀
  have ht₀_lt_top : interactionEnergy (interactionKernel α β) (μ t₀) < ⊤ := by
    rw [← CenteredWassersteinSpace.toMeasure_ofHasFiniteAlphaMomentCentered h₀]
    exact lt_top_iff_ne_top.mpr (interactionEnergy_ne_top_of_centered hβ hβα.le μ₀)
  have ht_lt_top : interactionEnergy (interactionKernel α β) (μ t) < ⊤ :=
    (hdiss t ht_ge).trans_lt ht₀_lt_top
  have ht_prob : IsProbabilityMeasure (μ t) := (hcent t ht_ge).isProbabilityMeasure
  have ht_mom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) (μ t) :=
    integrable_norm_rpow_of_interactionEnergy_lt_top hβ hβα ht_lt_top
  have ht_fin : HasFiniteAlphaMomentCentered α (μ t) :=
    (hasFiniteAlphaMomentCentered_iff_integrable_norm_rpow hα).mpr ⟨hcent t ht_ge, ht_mom⟩
  let μt : CenteredWassersteinSpace n α :=
    CenteredWassersteinSpace.ofHasFiniteAlphaMomentCentered ht_fin
  have hE_le : energyOnCentered n α β μt ≤ energyOnCentered n α β μ₀ := by
    have hle := hdiss t ht_ge
    rw [← CenteredWassersteinSpace.toMeasure_ofHasFiniteAlphaMomentCentered ht_fin,
      ← CenteredWassersteinSpace.toMeasure_ofHasFiniteAlphaMomentCentered h₀] at hle
    rw [interactionEnergy_eq_coe_energyOnCentered hβ hβα.le μt,
      interactionEnergy_eq_coe_energyOnCentered hβ hβα.le μ₀, EReal.coe_le_coe_iff] at hle
    exact hle
  have ht₀_thick : μ₀ ∈ Metric.thickening δ (argminSet (energyOnCentered n α β)) :=
    Metric.mem_thickening_iff.mpr ⟨ν₀, hν₀, hdist⟩
  obtain ⟨ν, hν_min, hν_dist⟩ := Metric.mem_thickening_iff.mp
    (hUp (hE_le.trans_lt (hLow ht₀_thick)))
  exact ⟨ht_fin, ν, hν_min, hν_dist⟩

end RepairedStability

end Papers.arxiv_2107_11718
