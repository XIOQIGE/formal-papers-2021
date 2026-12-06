module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Confidence disc and square for Cauchy distributions", arXiv:2104.06124,
   https://arxiv.org/abs/2104.06124, DOI: https://doi.org/10.37863/umzh.v75i3.6797. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Papers.arxiv_2104_06124.CauchyContourExpectations

import PaperLib.Statistics.Asymptotic.UniformSLLN
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Location Subtraction, Sample Median Collapse, and Imaginary-Shifted Estimators

Formalization under standard Lean axioms of Section 4.6 (`lines 1127–1208`) of Yuichi Akaoka,
Kazuki Okamura, and Yoshiki Otobe, *"Confidence disc and square for Cauchy distributions"*,
`arXiv:2104.06124` (`3-confidence_disc-revised.tex`), covering
`shiftedGeometricMean`, `shiftedImGeometricMean`, median collapse, uniform integrability, and
consistency (`2 ≤ N`; see `README.md#formalization-notes`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2104_06124

/-! ### 1. Shifted Geometric Mean Definitions, Continuity, and Supremum Measurability -/

/-- Location-shifted geometric mean `θ + ∏_{j < N} (x_j - θ) ^ (1 / N)` on branch `k`. -/
@[nolint defsWithUnderscore]
def shiftedGeometricMean (k : ℤ) (N : ℕ) (x : ℕ → ℝ) (θ : ℝ) : ℂ :=
  (θ : ℂ) + ∏ j ∈ Finset.range N, cauchyBranchPow k ((x j - θ : ℝ) : ℂ) ((N : ℝ)⁻¹)
/-- Unapplied function definition of `shiftedGeometricMean`. -/
theorem shiftedGeometricMean_def (k : ℤ) (N : ℕ) (x : ℕ → ℝ) :
    shiftedGeometricMean k N x = fun θ : ℝ ↦
      (θ : ℂ) + ∏ j ∈ Finset.range N, cauchyBranchPow k ((x j - θ : ℝ) : ℂ) ((N : ℝ)⁻¹) := by rfl
/-- Pointwise evaluation of `shiftedGeometricMean`. -/
@[simp, grind =] theorem shiftedGeometricMean_apply (k : ℤ) (N : ℕ) (x : ℕ → ℝ) (θ : ℝ) :
    shiftedGeometricMean k N x θ =
      (θ : ℂ) + ∏ j ∈ Finset.range N, cauchyBranchPow k ((x j - θ : ℝ) : ℂ) ((N : ℝ)⁻¹) := by rfl

/-- Imaginary-shifted geometric mean `θ - iε + ∏_{j < N} (x_j - θ + iε) ^ (1 / N)`. -/
@[nolint defsWithUnderscore]
def shiftedImGeometricMean (k : ℤ) (N : ℕ) (x : ℕ → ℝ) (θ ε : ℝ) : ℂ :=
  (θ : ℂ) - (ε : ℂ) * Complex.I + ∏ j ∈ Finset.range N,
    cauchyBranchPow k (((x j - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I) ((N : ℝ)⁻¹)
/-- Unapplied function definition of `shiftedImGeometricMean`. -/
theorem shiftedImGeometricMean_def (k : ℤ) (N : ℕ) (x : ℕ → ℝ) :
    shiftedImGeometricMean k N x = fun (θ ε : ℝ) ↦ (θ : ℂ) - (ε : ℂ) * Complex.I +
      ∏ j ∈ Finset.range N,
        cauchyBranchPow k (((x j - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I) ((N : ℝ)⁻¹) := by rfl
/-- Pointwise evaluation of `shiftedImGeometricMean`. -/
@[simp, grind =] theorem shiftedImGeometricMean_apply (k : ℤ) (N : ℕ) (x : ℕ → ℝ) (θ ε : ℝ) :
    shiftedImGeometricMean k N x θ ε = (θ : ℂ) - (ε : ℂ) * Complex.I + ∏ j ∈ Finset.range N,
      cauchyBranchPow k (((x j - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I) ((N : ℝ)⁻¹) := by rfl

private lemma shiftedGeometricMean_eq_shiftedIm_zero (k : ℤ) (N : ℕ) (x : ℕ → ℝ) (θ : ℝ) :
    shiftedGeometricMean k N x θ = shiftedImGeometricMean k N x θ 0 := by simp
private lemma ofReal_add_mul_I_ne_zero (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (r : ℂ) + (ε : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
  have := congrArg Complex.im h0; simp [hε.ne'] at this
private lemma norm_ofReal_add_mul_I_le (r : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖(r : ℂ) + (ε : ℂ) * Complex.I‖ ≤ |r| + ε := (norm_add_le _ _).trans_eq <| by
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
private lemma continuous_prod_range {f : ℕ → ℝ → ℂ} (n : ℕ) (hf : ∀ j < n, Continuous (f j)) :
    Continuous (fun θ : ℝ ↦ ∏ j ∈ Finset.range n, f j θ) := by
  induction n with
  | zero => simpa using continuous_const
  | succ m ih => simp only [Finset.prod_range_succ]; exact
      (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).mul (hf m (Nat.lt_succ_self m))

/-- For `1 ≤ N`, `θ ↦ shiftedGeometricMean k N x θ` is continuous on `ℝ`. -/
theorem continuous_shiftedGeometricMean (k : ℤ) {N : ℕ} (hN : 1 ≤ N) (x : ℕ → ℝ) :
    Continuous (shiftedGeometricMean k N x) := Complex.continuous_ofReal.add <|
  continuous_prod_range N fun _ _ ↦ (continuousOn_cauchyBranchPow_uhp_cl_of_pos k
    (inv_pos.mpr (Nat.cast_pos.mpr hN))).comp_continuous
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)) fun _ ↦ by simp

/-- For `0 < ε` and any `N : ℕ`, `θ ↦ shiftedImGeometricMean k N x θ ε` is continuous on `ℝ`. -/
theorem continuous_shiftedImGeometricMean (k : ℤ) (N : ℕ) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun θ : ℝ ↦ shiftedImGeometricMean k N x θ ε) :=
  (Complex.continuous_ofReal.sub continuous_const).add <| continuous_prod_range N fun j _ ↦
    (continuousOn_cauchyBranchPow_uhp_cl k ((N : ℝ)⁻¹)).comp_continuous
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).add continuous_const)
      fun θ ↦ ⟨by simp [hε.le], ofReal_add_mul_I_ne_zero (x j - θ) hε⟩

private lemma sSup_norm_sub_Icc_nonneg {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ} (hf : Continuous f)
    (c : ℂ) : 0 ≤ sSup ((fun θ : ℝ ↦ ‖f θ - c‖) '' Icc a b) :=
  (norm_nonneg _).trans (le_csSup (isCompact_Icc.image ((hf.sub continuous_const).norm)).bddAbove
    ⟨a, ⟨le_rfl, hab⟩, rfl⟩)
private def denseRatIcc (a b : ℝ) : Set ℝ :=
  {a} ∪ (Rat.cast '' {q : ℚ | a ≤ (q : ℝ) ∧ (q : ℝ) ≤ b})
private lemma sSup_image_Icc_eq_denseRatIcc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Continuous f) : sSup (f '' Icc a b) = sSup (f '' denseRatIcc a b) := by
  have hD_sub : denseRatIcc a b ⊆ Icc a b := by
    rintro x (rfl | ⟨q, hq, rfl⟩); exacts [⟨le_rfl, hab⟩, hq]
  have hIcc_cl : Icc a b ⊆ closure (denseRatIcc a b) := fun θ hθ ↦ Metric.mem_closure_iff.mpr
    fun r hr ↦ by
      rcases eq_or_lt_of_le hθ.1 with rfl | hlt
      · exact ⟨a, Or.inl rfl, by simp [hr]⟩
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hlt (by linarith : θ - r / 2 < θ))
        refine ⟨(q : ℝ), Or.inr ⟨q, ⟨(le_max_left _ _).trans hq1.le, hq2.le.trans hθ.2⟩, rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hq2)]; linarith [le_max_right a (θ - r / 2)]
  have hbdd : BddAbove (f '' Icc a b) := (isCompact_Icc.image hf).bddAbove
  refine le_antisymm (csSup_le ((nonempty_Icc.mpr hab).image f) fun y hy ↦ ?_)
    (csSup_le_csSup hbdd (Set.Nonempty.image f ⟨a, Or.inl rfl⟩) (image_mono hD_sub))
  exact closure_minimal (fun _ hz ↦ le_csSup (hbdd.mono (image_mono hD_sub)) hz) isClosed_Iic
    (image_closure_subset_closure_image hf (image_mono hIcc_cl hy))
private lemma measurable_sup_shiftedIm_aux {Ω : Type*} [MeasurableSpace Ω] (k : ℤ) (N : ℕ)
    {a b ε : ℝ} (hab : a ≤ b) (hNε : (1 ≤ N ∧ ε = 0) ∨ 0 < ε) (c : ℂ) {X : ℕ → Ω → ℝ}
    (hX : ∀ j < N, Measurable (X j)) : Measurable (fun ω ↦ sSup ((fun θ : ℝ ↦
      ‖shiftedImGeometricMean k N (fun j ↦ X j ω) θ ε - c‖) '' Icc a b)) := by
  have hcont : ∀ ω, Continuous (fun θ : ℝ ↦
      ‖shiftedImGeometricMean k N (fun j ↦ X j ω) θ ε - c‖) := fun ω ↦ by
    rcases hNε with ⟨hN, rfl⟩ | hε
    · simpa [← shiftedGeometricMean_eq_shiftedIm_zero] using
        ((continuous_shiftedGeometricMean k hN (fun j ↦ X j ω)).sub continuous_const).norm
    · exact ((continuous_shiftedImGeometricMean k N (fun j ↦ X j ω) hε).sub continuous_const).norm
  simp_rw [fun ω ↦ sSup_image_Icc_eq_denseRatIcc hab (hcont ω)]
  exact Measurable.sSup ((countable_singleton a).union ((Set.to_countable _).image _)) fun _ _ ↦
    ((measurable_const.add (Finset.measurable_prod (Finset.range N) fun j hj ↦
      (measurable_cauchyBranchPow k ((N : ℝ)⁻¹)).comp ((Complex.continuous_ofReal.measurable.comp
        ((hX j (Finset.mem_range.mp hj)).sub measurable_const)).add measurable_const))).sub
      measurable_const).norm
private lemma aestronglyMeasurable_sup_shiftedIm_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (k : ℤ) (N : ℕ) {a b ε : ℝ} (hab : a ≤ b) (hNε : (1 ≤ N ∧ ε = 0) ∨ 0 < ε)
    (c : ℂ) {X : ℕ → Ω → ℝ} (hX : ∀ j < N, AEMeasurable (X j) P) : AEStronglyMeasurable (fun ω ↦
      sSup ((fun θ : ℝ ↦ ‖shiftedImGeometricMean k N (fun j ↦ X j ω) θ ε - c‖) '' Icc a b)) P := by
  let X' : ℕ → Ω → ℝ := fun j ↦ if hj : j < N then (hX j hj).mk (X j) else 0
  refine (measurable_sup_shiftedIm_aux k N hab hNε c (X := X') fun j hj ↦
    ?_).aestronglyMeasurable.congr ?_
  · simp only [X', hj, ↓reduceDIte]; exact (hX j hj).measurable_mk
  · filter_upwards [ae_all_iff.mpr fun j : Fin N ↦ (hX j j.isLt).ae_eq_mk] with ω hω
    congr 1; refine image_congr fun θ _ ↦ congrArg (‖· - c‖) ?_
    simp only [shiftedImGeometricMean_apply]; congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : j < N := Finset.mem_range.mp hj; simp only [X', hj', ↓reduceDIte, hω ⟨j, hj'⟩]

/-- Measurability of the compact-interval supremum of `‖shiftedGeometricMean - c‖` (`1 ≤ N`). -/
theorem measurable_sup_shiftedGeometricMean {Ω : Type*} [MeasurableSpace Ω] (k : ℤ) {N : ℕ}
    (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) (c : ℂ) {X : ℕ → Ω → ℝ}
    (hX : ∀ j < N, Measurable (X j)) : Measurable (fun ω ↦ sSup ((fun θ : ℝ ↦
      ‖shiftedGeometricMean k N (fun j ↦ X j ω) θ - c‖) '' Icc a b)) := by
  simpa only [shiftedGeometricMean_eq_shiftedIm_zero] using
    measurable_sup_shiftedIm_aux k N hab (Or.inl ⟨hN, rfl⟩) c hX
/-- `AEStronglyMeasurable` for the supremum of `‖shiftedGeometricMean - c‖` (`1 ≤ N`). -/
theorem aestronglyMeasurable_sup_shiftedGeometricMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (k : ℤ) {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) (c : ℂ)
    {X : ℕ → Ω → ℝ} (hX : ∀ j < N, AEMeasurable (X j) P) : AEStronglyMeasurable (fun ω ↦
      sSup ((fun θ : ℝ ↦ ‖shiftedGeometricMean k N (fun j ↦ X j ω) θ - c‖) '' Icc a b)) P := by
  simpa only [shiftedGeometricMean_eq_shiftedIm_zero] using
    aestronglyMeasurable_sup_shiftedIm_aux k N hab (Or.inl ⟨hN, rfl⟩) c hX
/-- Measurability of the compact-interval supremum of `‖shiftedImGeometricMean - c‖` (`0 < ε`). -/
theorem measurable_sup_shiftedImGeometricMean {Ω : Type*} [MeasurableSpace Ω] (k : ℤ) (N : ℕ)
    {a b : ℝ} (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) (c : ℂ) {X : ℕ → Ω → ℝ}
    (hX : ∀ j < N, Measurable (X j)) : Measurable (fun ω ↦ sSup ((fun θ : ℝ ↦
      ‖shiftedImGeometricMean k N (fun j ↦ X j ω) θ ε - c‖) '' Icc a b)) :=
  measurable_sup_shiftedIm_aux k N hab (Or.inr hε) c hX
/-- `AEStronglyMeasurable` for the supremum of `‖shiftedImGeometricMean - c‖` (`0 < ε`). -/
theorem aestronglyMeasurable_sup_shiftedImGeometricMean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (k : ℤ) (N : ℕ) {a b : ℝ} (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) (c : ℂ)
    {X : ℕ → Ω → ℝ} (hX : ∀ j < N, AEMeasurable (X j) P) : AEStronglyMeasurable (fun ω ↦
      sSup ((fun θ : ℝ ↦ ‖shiftedImGeometricMean k N (fun j ↦ X j ω) θ ε - c‖) '' Icc a b)) P :=
  aestronglyMeasurable_sup_shiftedIm_aux k N hab (Or.inr hε) c hX

/-! ### 2. Sample Order-Statistic Median Consistency, Collapse, and Non-Convergence -/

private lemma orderStatMedian_le_iff_half_lt_avg {N : ℕ} (hN : 0 < N) (x : ℕ → ℝ) (c : ℝ) :
    orderStatMedian N x ≤ c ↔
      (1 / 2 : ℝ) < (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, if x j ≤ c then (1 : ℝ) else 0 := by
  rw [orderStatMedian_of_pos hN, TauCeti.orderStatistic_le_iff,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ if x j ≤ c then (1 : ℝ) else 0) N, Finset.sum_boole]
  change N / 2 < (Finset.univ.filter fun i : Fin N ↦ x i ≤ c).card ↔ _
  set M := (Finset.univ.filter fun i : Fin N ↦ x i ≤ c).card
  rw [show (N / 2 < M ↔ N < 2 * M) by omega, inv_mul_eq_div, lt_div_iff₀ (Nat.cast_pos.mpr hN)]
  refine ⟨fun h ↦ ?_, fun h ↦ by exact_mod_cast (show (N : ℝ) < 2 * (M : ℝ) by linarith)⟩
  have hR : (N : ℝ) < 2 * (M : ℝ) := by exact_mod_cast h
  linarith
private lemma ae_empirical_cdf_cauchyMeasure_tendsto (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (c : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, if X j ω ≤ c then (1 : ℝ) else 0)
      atTop (𝓝 (1 / 2 + Real.arctan ((c - μ) / σ) / Real.pi)) := by
  let g : ℝ → ℝ := (Iic c).indicator 1
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Iic
  let Y : ℕ → Ω → ℝ := fun j ω ↦ g (X j ω)
  have hY_eq : ∀ j ω, Y j ω = if X j ω ≤ c then (1 : ℝ) else 0 := fun _ _ ↦ by
    simp [Y, g, Set.indicator_apply]
  have hY0_int : Integrable (Y 0) P :=
    Integrable.of_bound (hg_meas.comp_aemeasurable (hlaw 0).aemeasurable).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by rw [hY_eq]; split_ifs <;> norm_num)
  have hmean : ∫ ω, Y 0 ω ∂P = 1 / 2 + Real.arctan ((c - μ) / σ) / Real.pi := by
    let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have hσ₀ : σ₀ ≠ 0 := fun h ↦ hσ.ne' (congrArg Subtype.val h)
    have hlaw0 : HasLaw (X 0) (cauchyMeasure μ σ₀) P := hlaw 0; change ∫ ω, g (X 0 ω) ∂P = _
    rw [← integral_map hlaw0.aemeasurable hg_meas.aestronglyMeasurable, hlaw0.map_eq,
      integral_indicator_one measurableSet_Iic, ← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero μ hσ₀ c]; rfl
  filter_upwards [ProbabilityTheory.strong_law_ae_real Y hY0_int
    (fun _ _ hij ↦ (hindep.indepFun hij).comp hg_meas hg_meas) fun i ↦
      (IdentDistrib.mk (hlaw i).aemeasurable (hlaw 0).aemeasurable
        ((hlaw i).map_eq.trans (hlaw 0).map_eq.symm)).comp hg_meas] with ω hω
  rw [hmean] at hω; simpa only [hY_eq, div_eq_inv_mul] using hω

/-- Almost-sure consistency of `orderStatMedian N` for i.i.d. `C(μ, σ)` samples (`0 < σ`). -/
theorem orderStatMedian_tendsto_ae (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ orderStatMedian N (fun j ↦ X j ω)) atTop (𝓝 μ) := by
  filter_upwards [ae_all_iff.mpr fun m : ℕ ↦
    (ae_empirical_cdf_cauchyMeasure_tendsto μ hσ (μ - ((m : ℝ) + 1)⁻¹) hindep hlaw).and
      (ae_empirical_cdf_cauchyMeasure_tendsto μ hσ (μ + ((m : ℝ) + 1)⁻¹) hindep hlaw)] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  have hm_inv : ((m : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hm
  have hm_pos : 0 < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
  have hlt_low :
      (1 / 2 : ℝ) + Real.arctan (((μ - ((m : ℝ) + 1)⁻¹) - μ) / σ) / Real.pi < 1 / 2 := by
    rw [sub_sub_cancel_left]; linarith [div_neg_of_neg_of_pos
      (Real.arctan_lt_zero.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hm_pos) hσ)) Real.pi_pos]
  have hgt_high :
      (1 / 2 : ℝ) < 1 / 2 + Real.arctan (((μ + ((m : ℝ) + 1)⁻¹) - μ) / σ) / Real.pi := by
    rw [add_sub_cancel_left]; linarith [div_pos (Real.arctan_pos.mpr (div_pos hm_pos hσ))
      Real.pi_pos]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 1).and
    (((hω m).1.eventually (gt_mem_nhds hlt_low)).and ((hω m).2.eventually (lt_mem_nhds hgt_high))))
  refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨hN1, hlow, hhigh⟩ := hN₀ N hN
  have hle_high := (orderStatMedian_le_iff_half_lt_avg hN1 (fun j ↦ X j ω) _).mpr hhigh
  have hgt_low : μ - ((m : ℝ) + 1)⁻¹ < orderStatMedian N (fun j ↦ X j ω) := lt_of_not_ge fun hle ↦
    not_lt_of_gt hlow ((orderStatMedian_le_iff_half_lt_avg hN1 (fun j ↦ X j ω) _).mp hle)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma shiftedGeometricMean_eq_of_exists_eq (k : ℤ) {N : ℕ} (hN : 1 ≤ N)
    {x : ℕ → ℝ} {θ : ℝ} (hθ : ∃ j < N, x j = θ) : shiftedGeometricMean k N x θ = (θ : ℂ) := by
  obtain ⟨j, hj, rfl⟩ := hθ
  rw [shiftedGeometricMean_apply, Finset.prod_eq_zero (Finset.mem_range.mpr hj), add_zero]
  rw [sub_self, Complex.ofReal_zero]; exact cauchyBranchPow_zero_base k (by positivity)
/-- Subtracting `orderStatMedian N x` collapses `shiftedGeometricMean k N x` to a real value. -/
theorem shiftedGeometricMean_orderStatMedian_eq (k : ℤ) {N : ℕ} (hN : 1 ≤ N) (x : ℕ → ℝ) :
    shiftedGeometricMean k N x (orderStatMedian N x) = (orderStatMedian N x : ℂ) :=
  let ⟨j, hj⟩ := orderStatMedian_mem_range hN x
  shiftedGeometricMean_eq_of_exists_eq k hN ⟨j.1, j.isLt, hj⟩
/-- Subtracting `orderStatMedian N x` forces `(shiftedGeometricMean k N x _).im = 0` (`1 ≤ N`). -/
theorem shiftedGeometricMean_orderStatMedian_im (k : ℤ) {N : ℕ} (hN : 1 ≤ N) (x : ℕ → ℝ) :
    (shiftedGeometricMean k N x (orderStatMedian N x)).im = 0 := by
  rw [shiftedGeometricMean_orderStatMedian_eq k hN x, Complex.ofReal_im]
/-- Subtracting `orderStatMedian N` prevents convergence in probability to `γ = μ + iσ`. -/
theorem not_tendstoInMeasure_shiftedGeometricMean_orderStatMedian (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) : ¬ TendstoInMeasure P
      (fun N ω ↦ shiftedGeometricMean k N (fun j ↦ X j ω) (orderStatMedian N (fun j ↦ X j ω)))
      atTop (fun _ ↦ cauchyComplexParam μ σ) := fun htend ↦ by
  refine one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
    (((tendstoInMeasure_iff_dist.mp htend) (σ / 2) (half_pos hσ)).congr' ?_))
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  suffices {ω : Ω | (σ / 2 : ℝ) ≤ dist
      (shiftedGeometricMean k N (fun j ↦ X j ω) (orderStatMedian N (fun j ↦ X j ω)))
      (cauchyComplexParam μ σ)} = univ by rw [this, measure_univ]
  ext ω; simp only [Set.mem_ofPred, mem_univ, iff_true, dist_eq_norm,
    shiftedGeometricMean_orderStatMedian_eq k hN (fun j ↦ X j ω)]
  have him : |(((orderStatMedian N (fun j ↦ X j ω) : ℂ) - cauchyComplexParam μ σ)).im| = σ := by
    simp [abs_of_pos hσ]
  linarith [Complex.abs_im_le_norm ((orderStatMedian N (fun j ↦ X j ω) : ℂ) -
    cauchyComplexParam μ σ)]
/-- Existence of `Y_N → μ` a.s. such that `shiftedGeometricMean` fails to converge in measure. -/
theorem exists_ae_tendsto_and_not_tendstoInMeasure_shiftedGeometricMean (μ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∃ Y : ℕ → Ω → ℝ, (∀ᵐ ω ∂P, Tendsto (fun N ↦ Y N ω) atTop (𝓝 μ)) ∧
      ¬ TendstoInMeasure P (fun N ω ↦ shiftedGeometricMean k N (fun j ↦ X j ω) (Y N ω))
        atTop (fun _ ↦ cauchyComplexParam μ σ) :=
  ⟨fun N ω ↦ orderStatMedian N (fun j ↦ X j ω), orderStatMedian_tendsto_ae μ hσ hindep hlaw,
    not_tendstoInMeasure_shiftedGeometricMean_orderStatMedian μ hσ k X⟩

/-! ### 3. Compact-Interval Supremum Lower Bound and Probability Limit -/

/-- If some `x j ∈ Icc a b` (`j < N`, `1 ≤ N`), the supremum over `Icc a b` is at least `σ`. -/
theorem sup_shiftedGeometricMean_ge_scale_of_exists_mem (μ σ : ℝ) {N : ℕ} (hN : 1 ≤ N) (k : ℤ)
    {a b : ℝ} {x : ℕ → ℝ} (hx : ∃ j < N, x j ∈ Icc a b) : σ ≤ sSup
      ((fun θ : ℝ ↦ ‖shiftedGeometricMean k N x θ - cauchyComplexParam μ σ‖) '' Icc a b) := by
  obtain ⟨j, hj, hj_mem⟩ := hx
  refine le_trans ?_ (le_csSup (isCompact_Icc.image
    (((continuous_shiftedGeometricMean k hN x).sub continuous_const).norm)).bddAbove
    ⟨x j, hj_mem, rfl⟩)
  dsimp only; rw [shiftedGeometricMean_eq_of_exists_eq k hN ⟨j, hj, rfl⟩]
  calc σ ≤ |((x j : ℂ) - cauchyComplexParam μ σ).im| := by simp [abs_neg, le_abs_self]
    _ ≤ ‖(x j : ℂ) - cauchyComplexParam μ σ‖ := Complex.abs_im_le_norm _
/-- If `orderStatMedian N x ∈ Icc a b` (`1 ≤ N`), the supremum over `Icc a b` is `≥ σ`. -/
theorem sup_shiftedGeometricMean_ge_scale_of_orderStatMedian_mem (μ σ : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (k : ℤ) {a b : ℝ} {x : ℕ → ℝ} (hmed : orderStatMedian N x ∈ Icc a b) : σ ≤ sSup
      ((fun θ : ℝ ↦ ‖shiftedGeometricMean k N x θ - cauchyComplexParam μ σ‖) '' Icc a b) :=
  let ⟨j, hj⟩ := orderStatMedian_mem_range hN x
  sup_shiftedGeometricMean_ge_scale_of_exists_mem μ σ hN k ⟨j.1, j.isLt, hj.symm ▸ hmed⟩
/-- When `a < μ < b`, `P.real {ω | σ ≤ sSup_{θ ∈ Icc a b} ‖shiftedGeometricMean - γ‖} → 1`. -/
theorem tendsto_measureReal_sup_shiftedGeometricMean_ge_scale (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (k : ℤ) {a b : ℝ} (ha : a < μ) (hb : μ < b) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Tendsto (fun N : ℕ ↦ P.real {ω | σ ≤ sSup ((fun θ : ℝ ↦
      ‖shiftedGeometricMean k N (fun j ↦ X j ω) θ - cauchyComplexParam μ σ‖) '' Icc a b)})
      atTop (𝓝 1) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  let X' : ℕ → Ω → ℝ := fun j ↦ (hlaw j).aemeasurable.mk (X j)
  have hae_eq : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
    ae_all_iff.mpr fun j ↦ (hlaw j).aemeasurable.ae_eq_mk
  let A : ℕ → Set Ω := fun n ↦ {ω | orderStatMedian (n + 1) (fun j ↦ X' j ω) ∈ Icc a b}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    (measurable_orderStatMedian (n + 1) fun j _ ↦ (hlaw j).aemeasurable.measurable_mk)
      measurableSet_Icc
  have hA_tendsto : Tendsto (fun n : ℕ ↦ P.real (A n)) atTop (𝓝 1) := by
    simp_rw [← integral_indicator_one (hA_meas _)]
    rw [show (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P by rw [integral_const, probReal_univ, one_smul]]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_const.indicator (hA_meas n)).aestronglyMeasurable) (integrable_const 1)
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
        simp only [Set.indicator_apply, Pi.one_apply]; split_ifs <;> norm_num) ?_
    filter_upwards [orderStatMedian_tendsto_ae μ hσ hindep hlaw, hae_eq] with ω hmed hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hmed.comp (tendsto_add_atTop_nat 1)).eventually (Ioo_mem_nhds ha hb)] with n hn
    exact (Set.indicator_of_mem (by dsimp [A]; rw [← funext hω]; exact Ioo_subset_Icc_self hn)
      (1 : Ω → ℝ)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hA_tendsto tendsto_const_nhds (fun n ↦ ?_)
    fun _ ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hnull : P {ω | ∃ j, X j ω ≠ X' j ω} = 0 := by
    rw [ae_iff] at hae_eq; convert hae_eq using 2; ext ω; simp
  rw [← show P.real (A n \ {ω | ∃ j, X j ω ≠ X' j ω}) = P.real (A n) by
    simp only [Measure.real, MeasureTheory.measure_sdiff_null hnull]]
  refine measureReal_mono (fun ω ⟨hAn, hnot⟩ ↦ ?_) (measure_ne_top P _)
  rw [Set.mem_ofPred, show (fun j ↦ X j ω) = fun j ↦ X' j ω from
    funext fun j ↦ by_contra fun hne ↦ hnot ⟨j, hne⟩]
  exact sup_shiftedGeometricMean_ge_scale_of_orderStatMedian_mem μ σ (by omega) k hAn

/-! ### 4. Uniform Integrability of the Shifted Geometric Mean Supremum -/

private lemma add_rpow_le_four_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq0 : 0 ≤ q) (hq2 : q ≤ 2) : (a + b) ^ q ≤ 4 * a ^ q + 4 * b ^ q := by
  let u : ℝ := max a b; have hu : 0 ≤ u := ha.trans (le_max_left _ _)
  have h1 : (a + b) ^ q ≤ 4 * u ^ q := (Real.rpow_le_rpow (add_nonneg ha hb)
    (by linarith [le_max_left a b, le_max_right a b]) hq0).trans ((Real.mul_rpow two_pos.le
      hu).trans_le (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two
        hq2).trans_eq (by norm_num)) (Real.rpow_nonneg hu q)))
  rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [u, h] at h1 <;>
    linarith [Real.rpow_nonneg ha q, Real.rpow_nonneg hb q]
private lemma finset_prod_rpow_nonneg (n : ℕ) (f : ℕ → ℝ) (hf : ∀ j < n, 0 ≤ f j) (p : ℝ) :
    (∏ j ∈ Finset.range n, f j) ^ p = ∏ j ∈ Finset.range n, f j ^ p := by
  induction n with
  | zero => simp [Real.one_rpow]
  | succ m ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, Real.mul_rpow
      (Finset.prod_nonneg fun j hj ↦ hf j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
      (hf m (Nat.lt_succ_self m)), ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)]
private lemma prod_range_le_prod_range (n : ℕ) {f g : ℕ → ℝ}
    (hf : ∀ j < n, 0 ≤ f j) (hfg : ∀ j < n, f j ≤ g j) :
    ∏ j ∈ Finset.range n, f j ≤ ∏ j ∈ Finset.range n, g j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul (ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
      fun j hj ↦ hfg j (Nat.lt_succ_of_lt hj)) (hfg m (Nat.lt_succ_self m))
      (hf m (Nat.lt_succ_self m)) (Finset.prod_nonneg fun j hj ↦
        (hf j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).trans
          (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))
private lemma norm_prod_shiftedIm_branchPow_le (k : ℤ) {N : ℕ} (hN : 1 ≤ N) (x : ℕ → ℝ)
    (μ θ : ℝ) {ε K : ℝ} (hε : 0 ≤ ε) (hK : |θ - μ| + ε ≤ K) :
    ‖∏ j ∈ Finset.range N,
      cauchyBranchPow k (((x j - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I) ((N : ℝ)⁻¹)‖ ≤
      ∏ j ∈ Finset.range N, (|x j - μ| + K) ^ ((N : ℝ)⁻¹) := by
  have hp_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  rw [norm_prod]; refine prod_range_le_prod_range N (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  have htri : |x j - θ| + ε ≤ |x j - μ| + K := by
    have h := abs_sub_le (x j) μ θ; rw [abs_sub_comm μ θ] at h; linarith
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [Complex.ofReal_zero, zero_mul, add_zero,
      norm_cauchyBranchPow_ofReal k (x j - θ) hp_pos]
    exact Real.rpow_le_rpow (abs_nonneg _) (by linarith) hp_pos.le
  · rw [norm_cauchyBranchPow k (ofReal_add_mul_I_ne_zero (x j - θ) hε_pos)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((norm_ofReal_add_mul_I_le (x j - θ) hε_pos.le).trans htri) hp_pos.le
private lemma integrable_abs_sub_add_rpow_cauchyMeasure (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {K : ℝ} (hK : 0 ≤ K) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Integrable (fun x : ℝ ↦ (|x - μ| + K) ^ q) (cauchyMeasure μ ⟨σ, hσ.le⟩) := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have : IsProbabilityMeasure (cauchyMeasure μ σ₀) := inferInstance
  change Integrable _ (cauchyMeasure μ σ₀)
  refine (((integrable_abs_rpow_cauchyMeasure μ hσ (by rwa [abs_of_pos hq0])).const_mul 4).add
    (integrable_const (4 * (|μ| + K) ^ q))).mono'
    (((continuous_id.sub continuous_const).abs.add continuous_const).rpow_const
      fun _ ↦ Or.inr hq0.le).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (Real.rpow_le_rpow (by positivity) (by linarith [abs_sub x μ]) hq0.le).trans
    (add_rpow_le_four_mul (abs_nonneg x) (by positivity) hq0.le (by linarith))
private lemma lintegral_prod_shifted_rpow_cauchy (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (N : ℕ)
    {K p : ℝ} (hK : 0 ≤ K) (hp0 : 0 < p) (hp1 : p < 1) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫⁻ ω, (∏ j ∈ Finset.range N, ENNReal.ofReal ((|X j ω - μ| + K) ^ p)) ∂P =
      ENNReal.ofReal ((∫ ω, (|X 0 ω - μ| + K) ^ p ∂P) ^ N) := by
  let X' : ℕ → Ω → ℝ := fun j ↦ (hlaw j).aemeasurable.mk (X j)
  have hX'_ae : ∀ j, X j =ᵐ[P] X' j := fun j ↦ (hlaw j).aemeasurable.ae_eq_mk
  have hlaw' : ∀ j, HasLaw (X' j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P :=
    fun j ↦ (hlaw j).congr (hX'_ae j).symm
  let g : ℝ → ℝ := fun x ↦ (|x - μ| + K) ^ p
  have hg_meas : Measurable g := ((continuous_abs.measurable.comp
    (measurable_id.sub measurable_const)).add measurable_const).pow_const p
  have hg_int : Integrable (fun ω ↦ g (X' 0 ω)) P :=
    (hlaw' 0).integrable_comp (integrable_abs_sub_add_rpow_cauchyMeasure μ hσ hK hp0 hp1)
  have hlhs : ∫⁻ ω, (∏ j ∈ Finset.range N, ENNReal.ofReal (g (X j ω))) ∂P =
      ∫⁻ ω, (∏ j ∈ Finset.range N, ENNReal.ofReal (g (X' j ω))) ∂P :=
    lintegral_congr_ae ((ae_all_iff.mpr fun j : Fin N ↦ hX'_ae j.1).mono fun ω h ↦
      Finset.prod_congr rfl fun j hj ↦ by rw [h ⟨j, Finset.mem_range.mp hj⟩])
  have hind : iIndepFun (fun j ω ↦ ENNReal.ofReal (g (X' j ω))) P :=
    (hindep.congr hX'_ae).comp (fun _ ↦ ENNReal.ofReal ∘ g)
      fun _ ↦ ENNReal.measurable_ofReal.comp hg_meas
  rw [hlhs, lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range N) _ hind
    fun j ↦ ENNReal.measurable_ofReal.comp (hg_meas.comp (hlaw j).aemeasurable.measurable_mk)]
  have heq : ∀ j : ℕ, ∫⁻ ω, ENNReal.ofReal (g (X' j ω)) ∂P =
      ENNReal.ofReal (∫ ω, g (X 0 ω) ∂P) := fun j ↦ by
    have hid : IdentDistrib (fun ω ↦ g (X' j ω)) (fun ω ↦ g (X' 0 ω)) P P :=
      (IdentDistrib.mk (hlaw' j).aemeasurable (hlaw' 0).aemeasurable
        ((hlaw' j).map_eq.trans (hlaw' 0).map_eq.symm)).comp hg_meas
    rw [← ofReal_integral_eq_lintegral_ofReal (hid.integrable_iff.mpr hg_int)
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) p), hid.integral_eq]
    exact congrArg ENNReal.ofReal (integral_congr_ae ((hX'_ae 0).symm.fun_comp g))
  simp_rw [heq, Finset.prod_const, Finset.card_range]
  rw [ENNReal.ofReal_pow (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) p)]
private lemma uniformIntegrable_of_shifted_geom_bound (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P)
    {W : {N : ℕ // 2 ≤ N} → Ω → ℝ} (hW_meas : ∀ i, AEStronglyMeasurable (W i) P)
    (hW_nn : ∀ i ω, 0 ≤ W i ω) {C₀ K : ℝ}
    (hW_le : ∀ i ω, W i ω ≤ C₀ * ∏ j ∈ Finset.range i.1, (|X j ω - μ| + K) ^ ((i.1 : ℝ)⁻¹))
    (hC₀ : 0 ≤ C₀) (hK : 0 ≤ K) :
    UniformIntegrable W 1 P := by
  have hg_top_int : Integrable (fun ω ↦ (|X 0 ω - μ| + K) ^ (3 / 4 : ℝ)) P :=
    (hlaw 0).integrable_comp (integrable_abs_sub_add_rpow_cauchyMeasure μ hσ hK
      (by norm_num) (by norm_num))
  let M_top : ℝ := ∫ ω, (|X 0 ω - μ| + K) ^ (3 / 4 : ℝ) ∂P
  let B_real : ℝ := C₀ ^ (3 / 2 : ℝ) * M_top ^ 2; have hB_nn : 0 ≤ B_real := by positivity
  have hmoment : ∀ i : {N : ℕ // 2 ≤ N},
      ∫⁻ ω, ENNReal.ofReal (‖W i ω‖ ^ (3 / 2 : ℝ)) ∂P ≤ ENNReal.ofReal B_real := by
    rintro ⟨N, hN⟩; have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let p_N : ℝ := (N : ℝ)⁻¹ * (3 / 2); have hp_pos : 0 < p_N := by dsimp [p_N]; positivity
    have hp_lt1 : p_N < 1 := by
      dsimp [p_N]; linarith [inv_anti₀ two_pos (show (2 : ℝ) ≤ N by exact_mod_cast hN)]
    have hpt_bound : ∀ ω, ENNReal.ofReal (‖W ⟨N, hN⟩ ω‖ ^ (3 / 2 : ℝ)) ≤
        ENNReal.ofReal (C₀ ^ (3 / 2 : ℝ)) *
          ∏ j ∈ Finset.range N, ENNReal.ofReal ((|X j ω - μ| + K) ^ p_N) := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn _ ω), ← ENNReal.ofReal_prod_of_nonneg
        fun _ _ ↦ Real.rpow_nonneg (by positivity) _, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (hW_nn _ ω) (hW_le ⟨N, hN⟩ ω)
        (by norm_num)).trans_eq ?_)
      rw [Real.mul_rpow hC₀ (Finset.prod_nonneg fun _ _ ↦ by positivity),
        finset_prod_rpow_nonneg N _ fun _ _ ↦ by positivity]
      exact congrArg _ (Finset.prod_congr rfl fun _ _ ↦ (Real.rpow_mul (by positivity) _ _).symm)
    have hjensen : (∫ ω, (|X 0 ω - μ| + K) ^ p_N ∂P) ^ N ≤ M_top ^ 2 := by
      let q : ℝ := (N : ℝ) / 2; have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hq1 : 1 ≤ q := by dsimp [q]; linarith
      have hpt_eq : ∀ ω, ((|X 0 ω - μ| + K) ^ p_N) ^ q = (|X 0 ω - μ| + K) ^ (3 / 4 : ℝ) :=
        fun _ ↦ by dsimp [p_N, q]; rw [← Real.rpow_mul (by positivity)]; congr 1
                   field_simp [hN_pos.ne']; ring
      have hmap := (convexOn_rpow hq1).map_integral_le
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_le_one.trans hq1)) isClosed_Ici
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (by positivity) p_N)
        ((hlaw 0).integrable_comp (integrable_abs_sub_add_rpow_cauchyMeasure μ hσ hK hp_pos hp_lt1))
        (by rwa [show ((fun t : ℝ ↦ t ^ q) ∘ fun ω ↦ (|X 0 ω - μ| + K) ^ p_N) =
          fun ω ↦ (|X 0 ω - μ| + K) ^ (3 / 4 : ℝ) from funext hpt_eq])
      have h_int_nn : 0 ≤ ∫ ω, (|X 0 ω - μ| + K) ^ p_N ∂P :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) p_N
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg h_int_nn q)
        (hmap.trans_eq (integral_congr_ae (Filter.Eventually.of_forall hpt_eq))) 2
      rwa [← Real.rpow_natCast (_ ^ q) 2, ← Real.rpow_mul h_int_nn,
        show q * ((2 : ℕ) : ℝ) = (N : ℝ) by dsimp [q]; ring, Real.rpow_natCast] at hsq
    refine (lintegral_mono hpt_bound).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_prod_shifted_rpow_cauchy μ hσ N hK hp_pos hp_lt1 hindep hlaw,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hjensen (by positivity))
  have hsuper : Tendsto (fun t : ℝ ↦ t ^ (3 / 2 : ℝ) / t) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' <| by
      filter_upwards [Filter.eventually_gt_atTop 0] with t ht
      rw [show (1 / 2 : ℝ) = 3 / 2 - 1 by norm_num, Real.rpow_sub ht, Real.rpow_one]
  refine ⟨TauCeti.unifIntegrable_of_lintegral_ofReal_le hsuper hW_meas ENNReal.ofReal_ne_top
    hmoment, lt_of_le_of_lt (b := ENNReal.ofReal (B_real + 1)) (iSup_le fun i ↦ ?_)
      ENNReal.ofReal_lt_top⟩
  rw [eLpNorm_one_eq_lintegral_eNorm (hW_meas i)]
  have hle_one : ∀ ω, ‖W i ω‖ₑ ≤ ENNReal.ofReal (‖W i ω‖ ^ (3 / 2 : ℝ)) + 1 := fun ω ↦ by
    have hw : 0 ≤ ‖W i ω‖ := norm_nonneg _
    rw [← eNorm_norm, Real.eNorm_eq_ofReal hw, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by positivity) zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_; rcases le_or_gt ‖W i ω‖ 1 with h1 | h1
    · linarith [Real.rpow_nonneg hw (3 / 2 : ℝ)]
    · linarith [(Real.rpow_one ‖W i ω‖).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num : (1 : ℝ) ≤ 3 / 2))]
  refine (lintegral_mono hle_one).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    ← ENNReal.ofReal_one]
  exact (add_le_add (hmoment i) le_rfl).trans_eq (ENNReal.ofReal_add hB_nn zero_le_one).symm
private lemma sSup_shiftedImGeometricMean_sub_le (k : ℤ) {N : ℕ} (hN : 1 ≤ N) {a b : ℝ}
    (hab : a ≤ b) (μ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (γ : ℂ) (x : ℕ → ℝ) :
    sSup ((fun θ : ℝ ↦ ‖shiftedImGeometricMean k N x θ ε - γ‖) '' Icc a b) ≤
      (|μ| + (max |a - μ| |b - μ| + ε + 1) + ‖γ‖ + 1) *
        ∏ j ∈ Finset.range N, (|x j - μ| + (max |a - μ| |b - μ| + ε + 1)) ^ ((N : ℝ)⁻¹) := by
  let K : ℝ := max |a - μ| |b - μ| + ε + 1
  have hM_nn : 0 ≤ max |a - μ| |b - μ| := (abs_nonneg _).trans (le_max_left _ _)
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hprod1 : 1 ≤ ∏ j ∈ Finset.range N, (|x j - μ| + K) ^ ((N : ℝ)⁻¹) := by
    simpa using prod_range_le_prod_range N (fun _ _ ↦ zero_le_one) fun j _ ↦
      Real.one_le_rpow (by linarith [abs_nonneg (x j - μ)]) (inv_nonneg.mpr (Nat.cast_nonneg N))
  refine csSup_le ((nonempty_Icc.mpr hab).image _) ?_; rintro _ ⟨θ, hθ, rfl⟩; dsimp only
  have hθ_sub : |θ - μ| + ε ≤ K := by
    have h1 : |θ - μ| ≤ max |a - μ| |b - μ| := abs_le.mpr
      ⟨by linarith [hθ.1, neg_abs_le (a - μ), le_max_left |a - μ| |b - μ|],
        by linarith [hθ.2, le_abs_self (b - μ), le_max_right |a - μ| |b - μ|]⟩
    dsimp [K]; linarith
  have htri_θ : |θ| ≤ |μ| + |θ - μ| := by simpa only [add_sub_cancel] using abs_add_le μ (θ - μ)
  have hθ_norm : ‖(θ : ℂ) - (ε : ℂ) * Complex.I - γ‖ ≤ |μ| + K + ‖γ‖ := by
    refine ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]; linarith
  rw [shiftedImGeometricMean_apply, add_sub_right_comm]
  linarith [(norm_add_le _ _).trans (add_le_add hθ_norm
    (norm_prod_shiftedIm_branchPow_le k hN x μ θ hε hθ_sub)),
    mul_le_mul_of_nonneg_left hprod1 (by positivity : 0 ≤ |μ| + K + ‖γ‖)]

/-- Uniform integrability over `{N : ℕ // 2 ≤ N}` of `shiftedGeometricMean` supremum error. -/
theorem uniformIntegrable_sup_shiftedGeometricMean (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {a b : ℝ}
    (hab : a ≤ b) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    UniformIntegrable (fun (N : {N : ℕ // 2 ≤ N}) ω ↦ sSup ((fun θ : ℝ ↦
      ‖shiftedGeometricMean k N.1 (fun j ↦ X j ω) θ - cauchyComplexParam μ σ‖) '' Icc a b))
      1 P := by
  have hM : 0 ≤ max |a - μ| |b - μ| := (abs_nonneg _).trans (le_max_left _ _)
  exact uniformIntegrable_of_shifted_geom_bound μ hσ hindep hlaw
    (fun N ↦ aestronglyMeasurable_sup_shiftedGeometricMean k (one_le_two.trans N.2) hab _
      fun j _ ↦ (hlaw j).aemeasurable)
    (fun N _ ↦ sSup_norm_sub_Icc_nonneg hab
      (continuous_shiftedGeometricMean k (one_le_two.trans N.2) _) _)
    (fun N ω ↦ by simpa only [shiftedGeometricMean_eq_shiftedIm_zero] using
      sSup_shiftedImGeometricMean_sub_le k (one_le_two.trans N.2) hab μ le_rfl _ (fun j ↦ X j ω))
    (by positivity) (by positivity)

/-! ### 5. Imaginary-Shifted Estimator Unbiasedness and Consistency -/

/-- Unbiasedness of `shiftedImGeometricMean k N (X · ω) θ ε` (`0 < ε`, `2 ≤ N`). -/
theorem shiftedImGeometricMean_unbiased (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε : 0 < ε)
    {N : ℕ} (hN : 2 ≤ N) (θ : ℝ) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∫ ω, shiftedImGeometricMean k N (fun j ↦ X j ω) θ ε ∂P = cauchyComplexParam μ σ := by
  have hN_pos : 0 < N := by omega
  have hp_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN_pos)
  have hp_lt1 : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hN)
  let F : ℂ → ℂ := fun z ↦ cauchyBranchPow k (z - (θ : ℂ) + (ε : ℂ) * Complex.I) ((N : ℝ)⁻¹)
  have hF_meas : Measurable F := (measurable_cauchyBranchPow k ((N : ℝ)⁻¹)).comp
    ((measurable_id.sub measurable_const).add measurable_const)
  let prodFun : Ω → ℂ := fun ω ↦ ∏ j ∈ Finset.range N, F (X j ω : ℂ)
  have hprod_int : Integrable prodFun P := by
    refine ⟨(Finset.aemeasurable_fun_prod (Finset.range N) fun j _ ↦ hF_meas.comp_aemeasurable
      (Complex.continuous_ofReal.measurable.comp_aemeasurable
        (hlaw j).aemeasurable)).aestronglyMeasurable, ?_⟩
    let K : ℝ := |θ - μ| + ε
    have hpt : ∀ ω, ‖prodFun ω‖ₑ ≤
        ∏ j ∈ Finset.range N, ENNReal.ofReal ((|X j ω - μ| + K) ^ ((N : ℝ)⁻¹)) := fun ω ↦ by
      have hnorm : ‖prodFun ω‖ ≤ ∏ j ∈ Finset.range N, (|X j ω - μ| + K) ^ ((N : ℝ)⁻¹) := by
        simpa only [prodFun, F, Complex.ofReal_sub] using
          norm_prod_shiftedIm_branchPow_le k (by omega) (fun j ↦ X j ω) μ θ hε.le le_rfl
      rw [← eNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg _),
        ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _]
      exact ENNReal.ofReal_le_ofReal hnorm
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [lintegral_prod_shifted_rpow_cauchy μ hσ N (by positivity) hp_pos hp_lt1 hindep hlaw]
    exact ENNReal.ofReal_lt_top
  rw [show (fun ω ↦ shiftedImGeometricMean k N (fun j ↦ X j ω) θ ε) =
      fun ω ↦ ((θ : ℂ) - (ε : ℂ) * Complex.I) + prodFun ω from
    funext fun _ ↦ by simp [shiftedImGeometricMean_apply, prodFun, F, Complex.ofReal_sub],
    integral_add (integrable_const _) hprod_int, integral_const, probReal_univ, one_smul]
  have hprod_eval : ∫ ω, prodFun ω ∂P =
      cauchyComplexParam μ σ - (θ : ℂ) + (ε : ℂ) * Complex.I := by
    rw [show prodFun = fun ω ↦ ∏ j : Fin N, (F ∘ Complex.ofReal) (X j ω) from
      funext fun ω ↦ (Fin.prod_univ_eq_prod_range (fun j ↦ F (X j ω : ℂ)) N).symm,
      (hindep.precomp Fin.val_injective).integral_fun_prod_comp (fun j ↦ (hlaw j).aemeasurable)
      (fun _ ↦ (hF_meas.comp Complex.continuous_ofReal.measurable).aestronglyMeasurable)]
    have hterm : ∀ j : Fin N, ∫ ω, (F ∘ Complex.ofReal) (X j ω) ∂P =
        cauchyBranchPow k (cauchyComplexParam μ σ - (θ : ℂ) + (ε : ℂ) * Complex.I)
          ((N : ℝ)⁻¹) := fun j ↦ by
      simpa [F, Complex.ofReal_sub] using cauchy_shiftedIm_branchPow_expectation μ hσ θ hε k
        (by rwa [abs_of_pos hp_pos]) (hlaw j)
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact cauchyBranchPow_inv_pow_nat k _ hN_pos
  rw [hprod_eval]; ring

private lemma norm_shiftedIm_branchLog_sub_le (k : ℤ) {ε : ℝ} (hε : 0 < ε) (x θ₁ θ₂ : ℝ) :
    ‖cauchyBranchLog k (((x - θ₁ : ℝ) : ℂ) + (ε : ℂ) * Complex.I) -
      cauchyBranchLog k (((x - θ₂ : ℝ) : ℂ) + (ε : ℂ) * Complex.I)‖ ≤ ε⁻¹ * dist θ₁ θ₂ := by
  let w : ℝ → ℂ := fun θ ↦ ((x - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I
  have hderiv : ∀ θ ∈ (univ : Set ℝ), HasDerivWithinAt (cauchyBranchLog k ∘ w)
      (((-1 : ℝ) : ℂ) • (w θ)⁻¹) univ θ ∧ ‖(((-1 : ℝ) : ℂ) • (w θ)⁻¹)‖ ≤ ε⁻¹ := fun θ _ ↦ by
    have hw : ¬ (0 ≤ (w θ).re ∧ (w θ).im = 0) := fun ⟨_, him⟩ ↦ by simp [w, hε.ne'] at him
    have hdw : HasDerivAt w ((-1 : ℝ) : ℂ) θ := ((((hasDerivAt_const θ x).sub
      (hasDerivAt_id θ)).congr_deriv (by ring)).ofReal_comp).add_const _
    refine ⟨((hasDerivAt_cauchyBranchLog k hw).scomp θ hdw).hasDerivWithinAt, ?_⟩
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, norm_neg, norm_inv]
    exact inv_anti₀ hε ((by simp [w, abs_of_pos hε] : ε = |(w θ).im|).trans_le
      (Complex.abs_im_le_norm (w θ)))
  simpa [w, dist_eq_norm, norm_sub_rev] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun θ hθ ↦ (hderiv θ hθ).1) (fun θ hθ ↦ (hderiv θ hθ).2) convex_univ (mem_univ θ₂)
    (mem_univ θ₁)
private lemma integrable_shiftedIm_branchLog (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : HasLaw X (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Integrable (fun ω ↦ cauchyBranchLog k (((X ω - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) P := by
  let σ₀ : ℝ≥0 := ⟨σ, hσ.le⟩; have : IsProbabilityMeasure (cauchyMeasure μ σ₀) := inferInstance
  have hX' : HasLaw X (cauchyMeasure μ σ₀) P := hX; let A : ℝ := 1 + |θ| + ε
  refine hX'.integrable_comp (f := fun x ↦
    cauchyBranchLog k (((x - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) ?_
  let C₀ : ℝ := |Real.log ε| + (|2 * (k : ℝ)| + 2) * Real.pi + 8 * A ^ (1 / 2 : ℝ)
  refine ((integrable_const C₀).add ((integrable_abs_rpow_cauchyMeasure μ hσ
    (by norm_num : |(1 / 2 : ℝ)| < 1)).const_mul 8)).mono'
    (((measurable_cauchyBranchLog k).comp ((Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub measurable_const)).add measurable_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  let z : ℂ := ((x - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I
  have hz_ge : ε ≤ ‖z‖ := (by simp [z, abs_of_pos hε] : ε = |z.im|).trans_le
    (Complex.abs_im_le_norm z)
  have hz_le : ‖z‖ ≤ A + |x| := (norm_ofReal_add_mul_I_le (x - θ) hε.le).trans
    (by dsimp [A]; linarith [abs_sub x θ])
  have hlog_le : |Real.log ‖z‖| ≤ |Real.log ε| + 2 * (A + |x|) ^ (1 / 2 : ℝ) := by
    rcases lt_or_ge ‖z‖ 1 with hlt1 | hge1
    · have h1 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (hε.le.trans hz_ge) hlt1.le
      have h2 : Real.log ε ≤ Real.log ‖z‖ := Real.log_le_log hε hz_ge
      rw [abs_of_nonpos h1, abs_of_nonpos (h2.trans h1)]
      linarith [Real.rpow_nonneg (by dsimp [A]; positivity : 0 ≤ A + |x|) (1 / 2 : ℝ)]
    · rw [abs_of_nonneg (Real.log_nonneg hge1)]
      linarith [Real.log_le_log (zero_lt_one.trans_le hge1) hz_le,
        Real.log_le_rpow_div (by dsimp [A]; positivity : 0 ≤ A + |x|)
          (by norm_num : (0 : ℝ) < 1 / 2), abs_nonneg (Real.log ε)]
  have hsqrt := add_rpow_le_four_mul (by dsimp [A]; positivity : 0 ≤ A) (abs_nonneg x)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hb := norm_cauchyBranchLog_le k (ofReal_add_mul_I_ne_zero (x - θ) hε)
  dsimp [C₀, z] at hb ⊢; linarith
private lemma ae_uniform_tendsto_clm_shiftedIm_branchLog (μ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {ε : ℝ} (hε : 0 < ε) {a b : ℝ} (k : ℤ) (ℓ : ℂ →L[ℝ] ℝ) (hℓ_le : ∀ z, |ℓ z| ≤ ‖z‖)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∀ᵐ ω ∂P, ∀ δ > 0, ∀ᶠ N : ℕ in atTop, ∀ θ ∈ Icc a b,
      |(N : ℝ)⁻¹ * (∑ j ∈ Finset.range N,
          ℓ (cauchyBranchLog k (((X j ω - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I))) -
        ℓ (cauchyBranchLog k (cauchyComplexParam μ σ - (θ : ℂ) + (ε : ℂ) * Complex.I))| < δ := by
  let g : ℝ → ℝ → ℂ := fun x θ ↦ cauchyBranchLog k (((x - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I)
  have hslln := ProbabilityTheory.ae_uniform_tendsto_sampleAvgCriterion_of_iid
    (Θ := Icc a b) (Z := X) (f := fun x θ ↦ ℓ (g x θ)) (env := fun _ : ℝ ↦ ε⁻¹)
    isCompact_Icc (fun _ _ hij ↦ hindep.indepFun hij)
    (fun j ↦ IdentDistrib.mk (hlaw j).aemeasurable (hlaw 0).aemeasurable
      ((hlaw j).map_eq.trans (hlaw 0).map_eq.symm)) (fun _ ↦ inv_nonneg.mpr hε.le)
    (fun x θ₁ _ θ₂ _ ↦ by
      rw [← map_sub]; exact (hℓ_le _).trans (norm_shiftedIm_branchLog_sub_le k hε x θ₁ θ₂))
    (fun _ _ ↦ ℓ.continuous.measurable.comp ((measurable_cauchyBranchLog k).comp
      ((Complex.continuous_ofReal.measurable.comp (measurable_id.sub measurable_const)).add
        measurable_const))) measurable_const
    (fun θ _ ↦ ℓ.integrable_comp (integrable_shiftedIm_branchLog μ hσ θ hε k (hlaw 0)))
    (integrable_const ε⁻¹)
  have hmean : ∀ θ : ℝ, ∫ ω', ℓ (g (X 0 ω') θ) ∂P =
      ℓ (cauchyBranchLog k (cauchyComplexParam μ σ - (θ : ℂ) + (ε : ℂ) * Complex.I)) := fun θ ↦ by
    rw [ℓ.integral_comp_comm (integrable_shiftedIm_branchLog μ hσ θ hε k (hlaw 0)),
      cauchy_shiftedIm_branchLog_expectation μ hσ θ hε k (hlaw 0)]
  filter_upwards [hslln] with ω hω δ hδ; filter_upwards [hω δ hδ] with N hN θ hθ
  simpa only [sampleAvgCriterion_def, hmean θ] using hN θ hθ

/-- Almost-sure convergence to `0` of the supremum error of `shiftedImGeometricMean` (`0 < ε`). -/
theorem tendsto_ae_sup_shiftedImGeometricMean (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε : 0 < ε)
    {a b : ℝ} (hab : a ≤ b) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ sSup ((fun θ : ℝ ↦
      ‖shiftedImGeometricMean k N (fun j ↦ X j ω) θ ε - cauchyComplexParam μ σ‖) '' Icc a b))
      atTop (𝓝 0) := by
  let γ : ℂ := cauchyComplexParam μ σ
  let L : ℝ → ℂ := fun θ ↦ cauchyBranchLog k (γ - (θ : ℂ) + (ε : ℂ) * Complex.I)
  let R : ℝ := ‖γ‖ + max |a| |b| + ε + 1; have hR_pos : 0 < R := by dsimp [R]; positivity
  filter_upwards [ae_uniform_tendsto_clm_shiftedIm_branchLog μ hσ hε k Complex.reCLM
      Complex.abs_re_le_norm hindep hlaw,
    ae_uniform_tendsto_clm_shiftedIm_branchLog μ hσ hε k Complex.imCLM
      Complex.abs_im_le_norm hindep hlaw] with ω hre him
  rw [Metric.tendsto_atTop]; intro η hη
  have hexp_cont : ContinuousAt (fun z : ℂ ↦ Complex.exp z - 1) 0 :=
    (Complex.continuous_exp.sub continuous_const).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hexp_cont
    (η / (2 * R)) (div_pos hη (by positivity))
  simp only [Complex.exp_zero, sub_self, dist_zero_right] at hδ
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((hre (δ / 2) (half_pos hδ_pos)).and (him (δ / 2) (half_pos hδ_pos)))
  refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨hN_re, hN_im⟩ := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (sSup_norm_sub_Icc_nonneg hab (continuous_shiftedImGeometricMean k N _ hε) γ)]
  refine lt_of_le_of_lt (csSup_le ((nonempty_Icc.mpr hab).image _) ?_) (half_lt_self hη)
  rintro _ ⟨θ, hθ, rfl⟩; dsimp only
  let LN : ℂ := ((N : ℂ)⁻¹) *
    ∑ j ∈ Finset.range N, cauchyBranchLog k (((X j ω - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I)
  have hprod_exp : ∏ j ∈ Finset.range N,
      cauchyBranchPow k (((X j ω - θ : ℝ) : ℂ) + (ε : ℂ) * Complex.I) ((N : ℝ)⁻¹) =
      Complex.exp LN := by
    dsimp only [LN]; rw [Finset.mul_sum, Complex.exp_sum]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [cauchyBranchPow_of_ne_zero k (ofReal_add_mul_I_ne_zero (X j ω - θ) hε),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have hexp_L : Complex.exp (L θ) = γ - (θ : ℂ) + (ε : ℂ) * Complex.I :=
    exp_cauchyBranchLog k fun h0 ↦ by
      have := congrArg Complex.im h0; simp [γ, (add_pos hσ hε).ne'] at this
  have hdiff_eq : shiftedImGeometricMean k N (fun j ↦ X j ω) θ ε - γ =
      (γ - (θ : ℂ) + (ε : ℂ) * Complex.I) * (Complex.exp (LN - L θ) - 1) := by
    rw [shiftedImGeometricMean_apply, hprod_exp, mul_sub, mul_one, ← hexp_L,
      ← Complex.exp_add, add_sub_cancel, hexp_L]; ring
  have hnorm_LN : ‖LN - L θ‖ < δ := (Complex.norm_le_abs_re_add_abs_im _).trans_lt <|
    (add_lt_add (by simpa [LN, ← Complex.ofReal_natCast, ← Complex.ofReal_inv] using hN_re θ hθ)
      (by simpa [LN, ← Complex.ofReal_natCast, ← Complex.ofReal_inv] using hN_im θ hθ)).trans_eq
      (add_halves δ)
  have hθ_abs : |θ| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [hθ.1, neg_abs_le a, le_max_left |a| |b|],
      by linarith [hθ.2, le_abs_self b, le_max_right |a| |b|]⟩
  have hbase_le : ‖γ - (θ : ℂ) + (ε : ℂ) * Complex.I‖ ≤ R := by
    refine ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]; dsimp [R]; linarith
  rw [hdiff_eq, norm_mul]; exact (mul_le_mul hbase_le (hδ hnorm_LN).le (norm_nonneg _)
    hR_pos.le).trans_eq (by field_simp [hR_pos.ne'])
/-- Uniform integrability over `{N : ℕ // 2 ≤ N}` of `shiftedImGeometricMean` supremum error. -/
theorem uniformIntegrable_sup_shiftedImGeometricMean (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {ε : ℝ}
    (hε : 0 < ε) {a b : ℝ} (hab : a ≤ b) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    UniformIntegrable (fun (N : {N : ℕ // 2 ≤ N}) ω ↦ sSup ((fun θ : ℝ ↦
      ‖shiftedImGeometricMean k N.1 (fun j ↦ X j ω) θ ε - cauchyComplexParam μ σ‖) '' Icc a b))
      1 P := by
  have hM : 0 ≤ max |a - μ| |b - μ| := (abs_nonneg _).trans (le_max_left _ _)
  exact uniformIntegrable_of_shifted_geom_bound μ hσ hindep hlaw
    (fun N ↦ aestronglyMeasurable_sup_shiftedImGeometricMean k N.1 hab hε _
      fun j _ ↦ (hlaw j).aemeasurable)
    (fun N _ ↦ sSup_norm_sub_Icc_nonneg hab (continuous_shiftedImGeometricMean k N.1 _ hε) _)
    (fun N ω ↦ sSup_shiftedImGeometricMean_sub_le k (one_le_two.trans N.2) hab μ hε.le _
      (fun j ↦ X j ω)) (by positivity) (by positivity)
/-- `L¹` (`eLpNorm · 1 P`) convergence to `0` of `shiftedImGeometricMean` supremum error. -/
theorem tendsto_eLpNorm_sup_shiftedImGeometricMean (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {ε : ℝ}
    (hε : 0 < ε) {a b : ℝ} (hab : a ≤ b) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ sSup ((fun θ : ℝ ↦
      ‖shiftedImGeometricMean k N (fun j ↦ X j ω) θ ε - cauchyComplexParam μ σ‖) '' Icc a b))
      1 P) atTop (𝓝 0) := by
  have hUI := (uniformIntegrable_sup_shiftedImGeometricMean μ hσ hε hab k hindep hlaw).1.comp
    (fun n : ℕ ↦ (⟨n + 2, Nat.le_add_left 2 n⟩ : {N : ℕ // 2 ≤ N}))
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ sSup ((fun θ : ℝ ↦
      ‖shiftedImGeometricMean k (n + 2) (fun j ↦ X j ω) θ ε - cauchyComplexParam μ σ‖) ''
        Icc a b)) atTop (𝓝 ((0 : Ω → ℝ) ω)) :=
    (tendsto_ae_sup_shiftedImGeometricMean μ hσ hε hab k hindep hlaw).mono fun _ hω ↦
      hω.comp (tendsto_add_atTop_nat 2)
  have hlp := tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    (fun n ↦ aestronglyMeasurable_sup_shiftedImGeometricMean k (n + 2) hab hε
      (cauchyComplexParam μ σ) fun j _ ↦ (hlaw j).aemeasurable) MemLp.zero hUI hae
  simp only [sub_zero] at hlp; exact (Filter.tendsto_add_atTop_iff_nat 2).mp hlp
/-- Expectation (`L¹` integral) convergence to `0` of `shiftedImGeometricMean` supremum error. -/
theorem tendsto_integral_sup_shiftedImGeometricMean (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {ε : ℝ}
    (hε : 0 < ε) {a b : ℝ} (hab : a ≤ b) (k : ℤ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (cauchyMeasure μ ⟨σ, hσ.le⟩) P) :
    Tendsto (fun N : ℕ ↦ ∫ ω, sSup ((fun θ : ℝ ↦
      ‖shiftedImGeometricMean k N (fun j ↦ X j ω) θ ε - cauchyComplexParam μ σ‖) '' Icc a b) ∂P)
      atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Function.comp_def, toReal_eNorm, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_eLpNorm_sup_shiftedImGeometricMean μ hσ hε hab k hindep hlaw) (fun _ ↦ zero_le)
        fun N ↦ (eNorm_integral_le_lintegral_eNorm _).trans_eq
          (eLpNorm_one_eq_lintegral_eNorm (aestronglyMeasurable_sup_shiftedImGeometricMean k N hab
            hε (cauchyComplexParam μ σ) fun j _ ↦ (hlaw j).aemeasurable)).symm)

end Papers.arxiv_2104_06124
