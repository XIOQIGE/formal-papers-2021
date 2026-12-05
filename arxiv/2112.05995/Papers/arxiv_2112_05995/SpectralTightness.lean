module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Jianfeng Yao, Wangjun Yuan,
   "On spectral distribution of sample covariance matrices from large dimensional and large
   k-fold tensor products", arXiv:2112.05995, https://arxiv.org/abs/2112.05995, DOI:
   https://doi.org/10.1214/22-ejp825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2112_05995.Defs
public import Papers.arxiv_2112_05995.TensorExpectations

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Papers.arxiv_2112_05995.CentralizationRank
import TauCeti.Combinatorics.NoncrossingPartition.Narayana
import TauCeti.Probability.Distributions.MarchenkoPastur.Moments
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.WeakConvergence

/-!
# Almost-Sure Moment Convergence, Tightness, Marčenko--Pastur Weak Limits, and Tensor Models

This module proves the probabilistic and measure-theoretic bridges from convergent trace moments
and summable variances to almost-sure spectral moment convergence, tightness of empirical spectral
measures, method-of-moments weak convergence to the scaled Marčenko--Pastur law, the second-moment
obstruction to Marčenko--Pastur convergence, and concrete infinite-product probability space models
realizing both `m₄ = 1` and `m₄ = 2 > 1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_05995.ae_tendsto_of_tendsto_integral_of_summable_variance`: Chebyshev and
  first Borel--Cantelli engine for almost-sure convergence from summable variances.
* `Papers.arxiv_2112_05995.isTightMeasureSet_range_of_bdd_second_moment`,
  `Papers.arxiv_2112_05995.isTightMeasureSet_spectralMeasure_of_tendsto_second_moment`:
  tightness of probability measures and empirical spectral measures from second moments.
* `Papers.arxiv_2112_05995.scaledMarchenkoPastur_compl_Icc_eq_zero`,
  `Papers.arxiv_2112_05995.integrable_pow_scaledMarchenkoPastur`,
  `Papers.arxiv_2112_05995.integral_id_scaledMarchenkoPastur`,
  `Papers.arxiv_2112_05995.integral_sq_scaledMarchenkoPastur`,
  `Papers.arxiv_2112_05995.integral_pow_scaledMarchenkoPastur_eq_sum`,
  `Papers.arxiv_2112_05995.tendsto_spectralMeasure_scaledMarchenkoPastur_of_tendsto_moments`:
  compact support, Narayana moment formulas, and weak convergence to `scaledMarchenkoPastur c`.
* `Papers.arxiv_2112_05995.second_moment_limit_le_of_tendsto_probabilityMeasure`,
  `Papers.arxiv_2112_05995.not_tendsto_scaledMarchenkoPastur_of_second_moment_gt`:
  second-moment lower semicontinuity under bounded fourth moments and Marčenko--Pastur obstruction.
* `Papers.arxiv_2112_05995.kurtosisTwoVar`, `Papers.arxiv_2112_05995.InfiniteTensorSampleSpace`,
  `Papers.arxiv_2112_05995.infiniteTensorMeasure`,
  `Papers.arxiv_2112_05995.iIndepFun_infiniteTensorMeasure`,
  `Papers.arxiv_2112_05995.identDistrib_infiniteTensorMeasure`:
  explicit base variables (`m₄ = 1` and `m₄ = 2`) and canonical infinite-product sample space.

## Source correspondence

* `LSD-1211.tex`, lines 153, 184--185, 206 (`arXiv:2112.05995`):
  `ae_tendsto_of_tendsto_integral_of_summable_variance`,
  `isTightMeasureSet_range_of_bdd_second_moment`,
  `isTightMeasureSet_spectralMeasure_of_tendsto_second_moment`,
  `ae_isTightMeasureSet_spectralMeasure_of_ae_tendsto_second_moment`.
* `LSD-1211.tex`, lines 57, 90, 659--666 (`arXiv:2112.05995`):
  `scaledMarchenkoPastur_compl_Icc_eq_zero`, `integrable_pow_scaledMarchenkoPastur`,
  `integral_id_scaledMarchenkoPastur`, `integral_sq_scaledMarchenkoPastur`,
  `integral_pow_scaledMarchenkoPastur_eq_sum`,
  `tendsto_spectralMeasure_scaledMarchenkoPastur_of_tendsto_moments`,
  `second_moment_limit_le_of_tendsto_probabilityMeasure`,
  `not_tendsto_scaledMarchenkoPastur_of_second_moment_gt`, `kurtosisTwoVar`,
  `InfiniteTensorSampleSpace`, `infiniteTensorMeasure`, `iIndepFun_infiniteTensorMeasure`,
  `identDistrib_infiniteTensorMeasure`.

## Formalization Notes

See `README.md#formalization-notes` for documented statement discrepancies in
`LSD-1211.tex` (`arXiv:2112.05995`).
-/

public section
noncomputable section

namespace Papers.arxiv_2112_05995

open MeasureTheory ProbabilityTheory Matrix BigOperators Finset Filter
open scoped NNReal ENNReal Topology

/-! ### Chebyshev and first Borel--Cantelli almost-sure convergence engine -/

/-- Chebyshev and first Borel--Cantelli almost-sure convergence theorem: if a sequence of square-
integrable real random variables `X n` on a probability space has expectations converging to `L` and
summable variances, then `X n ω → L` almost surely. -/
theorem ae_tendsto_of_tendsto_integral_of_summable_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {L : ℝ} (hMem : ∀ n, MemLp (X n) 2 P)
    (hMean : Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 L))
    (hVar : Summable (fun n ↦ ProbabilityTheory.variance (X n) P)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 L) := by
  have hBorel : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |X n ω - ∫ ω', X n ω' ∂P| < ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    let ε : ℝ := ((m : ℝ) + 1)⁻¹
    have hε : 0 < ε := inv_pos.mpr (by positivity)
    let E : ℕ → Set Ω := fun n ↦ {ω | ε ≤ |X n ω - ∫ ω', X n ω' ∂P|}
    have hle : ∀ n, P.real (E n) ≤ ProbabilityTheory.variance (X n) P / ε ^ 2 := fun n ↦ by
      have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (hMem n) hε
      have hnn := div_nonneg (ProbabilityTheory.variance_nonneg (X n) P) (sq_nonneg ε)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq (ENNReal.toReal_ofReal hnn)
    have hSumE : Summable (fun n ↦ P.real (E n)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hle (hVar.div_const (ε ^ 2))
    have htsum := (ProbabilityTheory.tsum_measure_ne_top_iff_summable_measureReal E).mpr hSumE
    exact (MeasureTheory.ae_eventually_notMem htsum).mono fun _ hω ↦
      hω.mono fun _ hn ↦ lt_of_not_ge hn
  filter_upwards [MeasureTheory.ae_all_iff.mpr hBorel] with ω hω
  have hZero : Tendsto (fun n ↦ X n ω - ∫ ω', X n ω' ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hω m)
    exact ⟨N, fun n hn ↦ by
      rw [Real.dist_eq, sub_zero]; exact (hN n hn).trans (by simpa only [one_div] using hm)⟩
  simpa only [sub_add_cancel, zero_add] using hZero.add hMean

/-! ### Tightness of probability measures and empirical spectral measures -/

private theorem integrable_sum_measure {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (ν : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every real-valued function is integrable with respect to the empirical spectral measure of a
Hermitian matrix on a nonempty finite index type. -/
theorem integrable_spectralMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ) :
    Integrable f (A.spectralMeasure hA : Measure ℝ) := by
  rw [congrArg ProbabilityMeasure.toMeasure (Matrix.spectralMeasure_def A hA),
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  exact integrable_sum_measure Finset.univ _ fun i _ ↦
    (integrable_dirac (by simp)).smul_measure (by simp)

/-- Uniformly bounded second moments imply tightness for a sequence of Borel probability measures
on `ℝ`. -/
theorem isTightMeasureSet_range_of_bdd_second_moment
    (μ : ℕ → ProbabilityMeasure ℝ)
    (hInt : ∀ n, Integrable (fun x : ℝ ↦ x ^ 2) (μ n : Measure ℝ))
    (hBdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∫ x, x ^ 2 ∂(μ n : Measure ℝ) ≤ M) :
    MeasureTheory.IsTightMeasureSet (Set.range fun n : ℕ ↦ (μ n : Measure ℝ)) := by
  obtain ⟨M, hM0, hM⟩ := hBdd
  rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, (ENNReal.ofReal_toReal htop).le⟩
  let R : ℝ := Real.sqrt (M / δ) + 1
  have hR : 0 < R := by linarith [Real.sqrt_nonneg (M / δ)]
  have hMR : M / R ^ 2 ≤ δ := by
    have hsq : M / δ ≤ R ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg hM0 hδ.le)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    have hM_le : M ≤ R ^ 2 * δ := (div_le_iff₀ hδ).mp hsq
    exact (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by linarith)
  refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsub : (Set.Icc (-R) R)ᶜ ⊆ {x : ℝ | R ≤ ‖x‖} := fun x hx ↦ by
    rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le] at hx
    change R ≤ ‖x‖
    rw [Real.norm_eq_abs]
    exact hx.le
  have hIntNorm : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) (μ n : Measure ℝ) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hInt n
  have hIntEq : (∫ x, ‖x‖ ^ 2 ∂(μ n : Measure ℝ)) = ∫ x, x ^ 2 ∂(μ n : Measure ℝ) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  calc (μ n : Measure ℝ) (Set.Icc (-R) R)ᶜ
      ≤ (μ n : Measure ℝ) {x : ℝ | R ≤ ‖x‖} := measure_mono hsub
    _ ≤ ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 ∂(μ n : Measure ℝ)) / R ^ 2) :=
        TauCeti.meas_ge_le_integral_norm_sq_div_sq hIntNorm hR
    _ = ENNReal.ofReal ((∫ x, x ^ 2 ∂(μ n : Measure ℝ)) / R ^ 2) := by rw [hIntEq]
    _ ≤ ENNReal.ofReal (M / R ^ 2) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hM n) (sq_nonneg R))
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hMR
    _ ≤ ε := hδε

/-- Convergence of the second normalized trace moments `normalizedTrace (M n) 2` of a sequence of
Hermitian tensor-dimension matrices implies tightness of their empirical spectral measures. -/
theorem isTightMeasureSet_spectralMeasure_of_tendsto_second_moment
    {k : ℕ → ℕ} {L : ℝ}
    (M : (n : ℕ) → Matrix (Fin (k (n + 1)) → Fin (n + 1)) (Fin (k (n + 1)) → Fin (n + 1)) ℂ)
    (hM : ∀ n, (M n).IsHermitian)
    (hTendsto : Tendsto (fun n : ℕ ↦ normalizedTrace (M n) 2) atTop (𝓝 L)) :
    MeasureTheory.IsTightMeasureSet
      (Set.range fun n : ℕ ↦ ((M n).spectralMeasure (hM n) : Measure ℝ)) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hTendsto 1 zero_lt_one
  let B : ℝ := (|L| + 1) + ∑ i ∈ Finset.range N, |normalizedTrace (M i) 2|
  have hB0 : 0 ≤ B := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine isTightMeasureSet_range_of_bdd_second_moment
    (fun n ↦ (M n).spectralMeasure (hM n))
    (fun n ↦ integrable_spectralMeasure (M n) (hM n) (fun x ↦ x ^ 2)) ⟨B, hB0, fun n ↦ ?_⟩
  rw [← normalizedTrace_eq_integral_pow_spectralMeasure (M n) (hM n) 2]
  by_cases hn : n < N
  · have hsum : |normalizedTrace (M n) 2| ≤ ∑ i ∈ Finset.range N, |normalizedTrace (M i) 2| :=
      Finset.single_le_sum (f := fun i ↦ |normalizedTrace (M i) 2|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)
    linarith [le_abs_self (normalizedTrace (M n) 2), abs_nonneg L]
  · have hdist := hN n (Nat.le_of_not_lt hn)
    rw [Real.dist_eq] at hdist
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range N, |normalizedTrace (M i) 2| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [(le_abs_self (normalizedTrace (M n) 2 - L)).trans hdist.le, le_abs_self L]

/-- Almost-sure convergence of second normalized trace moments implies almost-sure tightness of the
sequence of empirical spectral measures. -/
theorem ae_isTightMeasureSet_spectralMeasure_of_ae_tendsto_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ → ℕ} {L : ℝ}
    (M : (n : ℕ) → Ω →
      Matrix (Fin (k (n + 1)) → Fin (n + 1)) (Fin (k (n + 1)) → Fin (n + 1)) ℂ)
    (hM : ∀ n ω, (M n ω).IsHermitian)
    (hAE : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ normalizedTrace (M n ω) 2) atTop (𝓝 L)) :
    ∀ᵐ ω ∂P, MeasureTheory.IsTightMeasureSet
      (Set.range fun n : ℕ ↦ ((M n ω).spectralMeasure (hM n ω) : Measure ℝ)) :=
  hAE.mono fun ω hω ↦
    isTightMeasureSet_spectralMeasure_of_tendsto_second_moment (fun n ↦ M n ω) (fun n ↦ hM n ω) hω

/-! ### Scaled Marčenko--Pastur support, moments, weak convergence, and kurtosis obstruction -/

/-- For every `c : ℝ≥0`, `scaledMarchenkoPastur c` is concentrated on the compact interval
`[0, (√c + 1)²]`. -/
theorem scaledMarchenkoPastur_compl_Icc_eq_zero (c : ℝ≥0) :
    (scaledMarchenkoPastur c : Measure ℝ) (Set.Icc 0 (((c : ℝ).sqrt + 1) ^ 2))ᶜ = 0 := by
  by_cases hc : c = 0
  · subst hc
    rw [scaledMarchenkoPastur_zero_toMeasure, Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp
  · have hm : Measurable (fun x : ℝ ↦ (c : ℝ) * x) := measurable_const_mul (c : ℝ)
    rw [scaledMarchenkoPastur_toMeasure_of_ne_zero hc,
      Measure.map_apply hm measurableSet_Icc.compl]
    have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
    have hsqrt_ne : (c : ℝ).sqrt ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    have hedge : (c : ℝ) * (1 + ((c⁻¹ : ℝ≥0) : ℝ).sqrt) ^ 2 = ((c : ℝ).sqrt + 1) ^ 2 := by
      rw [NNReal.coe_inv, Real.sqrt_inv]
      calc (c : ℝ) * (1 + ((c : ℝ).sqrt)⁻¹) ^ 2
          = ((c : ℝ).sqrt) ^ 2 * (1 + ((c : ℝ).sqrt)⁻¹) ^ 2 := by rw [Real.sq_sqrt hc_pos.le]
        _ = ((c : ℝ).sqrt * (1 + ((c : ℝ).sqrt)⁻¹)) ^ 2 := (mul_pow _ _ 2).symm
        _ = ((c : ℝ).sqrt + 1) ^ 2 := by rw [mul_add, mul_one, mul_inv_cancel₀ hsqrt_ne]
    have hsub : (fun x : ℝ ↦ (c : ℝ) * x) ⁻¹' (Set.Icc 0 (((c : ℝ).sqrt + 1) ^ 2))ᶜ ⊆
        (Set.Icc 0 ((1 + ((c⁻¹ : ℝ≥0) : ℝ).sqrt) ^ 2))ᶜ := by
      intro x hx hx_mem
      apply hx
      rw [Set.mem_Icc] at hx_mem ⊢
      exact ⟨mul_nonneg hc_pos.le hx_mem.1, hedge ▸ mul_le_mul_of_nonneg_left hx_mem.2 hc_pos.le⟩
    exact measure_mono_null hsub
      (ae_iff.mp (TauCeti.Probability.ae_mem_Icc_zero_marchenkoPastur c⁻¹))

/-- Every monomial `x ↦ x ^ p` is integrable under `scaledMarchenkoPastur c`. -/
theorem integrable_pow_scaledMarchenkoPastur (c : ℝ≥0) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p) (scaledMarchenkoPastur c : Measure ℝ) := by
  by_cases hc : c = 0
  · subst hc
    rw [scaledMarchenkoPastur_zero_toMeasure]
    exact integrable_dirac (by simp)
  · have hm : Measurable (fun x : ℝ ↦ (c : ℝ) * x) := measurable_const_mul (c : ℝ)
    rw [scaledMarchenkoPastur_toMeasure_of_ne_zero hc]
    refine (integrable_map_measure (g := fun x : ℝ ↦ x ^ p)
      (continuous_pow p).aestronglyMeasurable hm.aemeasurable).mpr ?_
    have hcomp : ((fun x : ℝ ↦ x ^ p) ∘ fun x : ℝ ↦ (c : ℝ) * x) =
        fun x : ℝ ↦ (c : ℝ) ^ p * x ^ p := funext fun x ↦ mul_pow (c : ℝ) x p
    rw [hcomp]
    exact (TauCeti.Probability.integrable_pow_marchenkoPastur c⁻¹ p).const_mul ((c : ℝ) ^ p)

/-- The first moment (mean) of `scaledMarchenkoPastur c` equals `c`. -/
@[simp]
theorem integral_id_scaledMarchenkoPastur (c : ℝ≥0) :
    ∫ x, x ∂(scaledMarchenkoPastur c : Measure ℝ) = (c : ℝ) := by
  by_cases hc : c = 0
  · subst hc
    rw [scaledMarchenkoPastur_zero_toMeasure]
    simp
  · have hm : Measurable (fun x : ℝ ↦ (c : ℝ) * x) := measurable_const_mul (c : ℝ)
    rw [scaledMarchenkoPastur_toMeasure_of_ne_zero hc,
      integral_map hm.aemeasurable (f := fun x : ℝ ↦ x) continuous_id.aestronglyMeasurable,
      integral_const_mul, TauCeti.Probability.integral_id_marchenkoPastur, mul_one]

/-- The second moment of `scaledMarchenkoPastur c` equals `c + c ^ 2`. -/
@[simp]
theorem integral_sq_scaledMarchenkoPastur (c : ℝ≥0) :
    ∫ x, x ^ 2 ∂(scaledMarchenkoPastur c : Measure ℝ) = (c : ℝ) + (c : ℝ) ^ 2 := by
  by_cases hc : c = 0
  · subst hc
    rw [scaledMarchenkoPastur_zero_toMeasure]
    simp
  · have hc_ne : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc
    have hm : Measurable (fun x : ℝ ↦ (c : ℝ) * x) := measurable_const_mul (c : ℝ)
    rw [scaledMarchenkoPastur_toMeasure_of_ne_zero hc,
      integral_map hm.aemeasurable (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable]
    have hmul : (fun x : ℝ ↦ ((c : ℝ) * x) ^ 2) = fun x : ℝ ↦ (c : ℝ) ^ 2 * x ^ 2 :=
      funext fun x ↦ mul_pow (c : ℝ) x 2
    rw [hmul, integral_const_mul, TauCeti.Probability.integral_sq_marchenkoPastur, NNReal.coe_inv]
    field_simp [hc_ne]
    ring

/-- Explicit Narayana polynomial formula for the `p`-th moment of `scaledMarchenkoPastur c` for
`1 ≤ p`: `∫ x ^ p d(scaledMarchenkoPastur c) = ∑_{s=1}^p (1 / p) C(p, s - 1) C(p, s) c ^ s`. -/
theorem integral_pow_scaledMarchenkoPastur_eq_sum (c : ℝ≥0) {p : ℕ} (hp : 1 ≤ p) :
    ∫ x, x ^ p ∂(scaledMarchenkoPastur c : Measure ℝ) =
      ∑ s ∈ Finset.Icc 1 p,
        (1 / (p : ℝ)) * (p.choose (s - 1) : ℝ) * (p.choose s : ℝ) * (c : ℝ) ^ s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  by_cases hc : c = 0
  · subst hc
    rw [scaledMarchenkoPastur_zero_toMeasure, integral_dirac, zero_pow (Nat.add_one_ne_zero k)]
    symm
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_ne : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
    simp [zero_pow hs_ne]
  · have hc_ne : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc
    have hp_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero k)
    have hm : Measurable (fun x : ℝ ↦ (c : ℝ) * x) := measurable_const_mul (c : ℝ)
    rw [scaledMarchenkoPastur_toMeasure_of_ne_zero hc,
      integral_map hm.aemeasurable (f := fun x : ℝ ↦ x ^ (k + 1))
        (continuous_pow (k + 1)).aestronglyMeasurable]
    have hmul : (fun x : ℝ ↦ ((c : ℝ) * x) ^ (k + 1)) =
        fun x : ℝ ↦ (c : ℝ) ^ (k + 1) * x ^ (k + 1) := funext fun x ↦ mul_pow (c : ℝ) x (k + 1)
    rw [hmul, integral_const_mul,
      TauCeti.Probability.integral_pow_succ_marchenkoPastur_eq_sum_range c⁻¹ k, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun s _ ↦ k + 1 - s)
      (fun s hs ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hs).1; omega))
      (fun s₁ hs₁ s₂ hs₂ hEq ↦ by
        have := (Finset.mem_Icc.mp hs₁).2; have := (Finset.mem_Icc.mp hs₂).2; omega)
      (fun i hi ↦ ⟨k + 1 - i,
        Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hi; omega, Nat.sub_le _ _⟩,
        by have := Finset.mem_range.mp hi; omega⟩)
      fun s hs ↦ ?_
    obtain ⟨hs1, hsk⟩ := Finset.mem_Icc.mp hs
    have hc1 : (k + 1).choose (k + 1 - s + 1) = (k + 1).choose (s - 1) := by
      have hsub : k + 1 - s + 1 = k + 1 - (s - 1) := by omega
      rw [hsub]; exact Nat.choose_symm (by omega)
    have hc2 : (k + 1).choose (k + 1 - s) = (k + 1).choose s := Nat.choose_symm hsk
    have hdvd : (k + 1) ∣ (k + 1).choose (s - 1) * (k + 1).choose s := by
      refine ⟨#{P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin (k + 1))) |
          #P.1.parts = (s - 1) + 1}, ?_⟩
      have hcard := TauCeti.NoncrossingPartition.card_fin_mul_card_parts_eq (k + 1) (s - 1)
      have hs_eq : s - 1 + 1 = s := by omega
      rw [hs_eq] at hcard ⊢; linarith
    have hnat_div : (((k + 1).choose (s - 1) * (k + 1).choose s / (k + 1) : ℕ) : ℝ) =
        (1 / ((k + 1 : ℕ) : ℝ)) * ((k + 1).choose (s - 1) : ℝ) * ((k + 1).choose s : ℝ) := by
      rw [Nat.cast_div hdvd hp_ne, Nat.cast_mul]; ring
    have hpow : (c : ℝ) ^ (k + 1) * (((c⁻¹ : ℝ≥0) : ℝ) ^ (k + 1 - s)) = (c : ℝ) ^ s := by
      calc (c : ℝ) ^ (k + 1) * (((c⁻¹ : ℝ≥0) : ℝ) ^ (k + 1 - s))
          = ((c : ℝ) ^ s * (c : ℝ) ^ (k + 1 - s)) * ((c : ℝ)⁻¹ ^ (k + 1 - s)) := by
            rw [NNReal.coe_inv, ← pow_add, Nat.add_sub_of_le hsk]
        _ = (c : ℝ) ^ s * ((c : ℝ) * (c : ℝ)⁻¹) ^ (k + 1 - s) := by rw [mul_assoc, ← mul_pow]
        _ = (c : ℝ) ^ s := by rw [mul_inv_cancel₀ hc_ne, one_pow, mul_one]
    rw [hc1, hc2, hnat_div, ← hpow]
    ring

/-- Method-of-moments weak convergence to `scaledMarchenkoPastur c` for any family of Borel
probability measures on `ℝ` whose positive integer moments are eventually integrable and converge to
those of `scaledMarchenkoPastur c`. -/
theorem tendsto_scaledMarchenkoPastur_of_tendsto_integral_pow
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure ℝ} (c : ℝ≥0)
    (hInt : ∀ p : ℕ, 1 ≤ p → ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ p) (μs i : Measure ℝ))
    (hMom : ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun i ↦ ∫ x, x ^ p ∂(μs i : Measure ℝ)) l
        (𝓝 (∫ x, x ^ p ∂(scaledMarchenkoPastur c : Measure ℝ)))) :
    Tendsto μs l (𝓝 (scaledMarchenkoPastur c)) := by
  refine MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_integral_pow
    isCompact_Icc (scaledMarchenkoPastur_compl_Icc_eq_zero c) ?_ ?_
  · rintro (_ | p)
    · exact Filter.Eventually.of_forall fun i ↦ by simp
    · exact hInt (p + 1) (Nat.succ_le_succ (Nat.zero_le p))
  · rintro (_ | p)
    · simpa using tendsto_const_nhds
    · exact hMom (p + 1) (Nat.succ_le_succ (Nat.zero_le p))

/-- If every positive integer normalized trace moment `normalizedTrace (M n) p` of a sequence of
Hermitian tensor-dimension matrices converges to the `p`-th moment of `scaledMarchenkoPastur c`,
then their empirical spectral measures converge weakly to `scaledMarchenkoPastur c`. -/
theorem tendsto_spectralMeasure_scaledMarchenkoPastur_of_tendsto_moments
    {k : ℕ → ℕ}
    (M : (n : ℕ) → Matrix (Fin (k (n + 1)) → Fin (n + 1)) (Fin (k (n + 1)) → Fin (n + 1)) ℂ)
    (hM : ∀ n, (M n).IsHermitian) (c : ℝ≥0)
    (hMom : ∀ p : ℕ, 1 ≤ p →
      Tendsto (fun n : ℕ ↦ normalizedTrace (M n) p) atTop
        (𝓝 (∫ x, x ^ p ∂(scaledMarchenkoPastur c : Measure ℝ)))) :
    Tendsto (fun n : ℕ ↦ (M n).spectralMeasure (hM n)) atTop (𝓝 (scaledMarchenkoPastur c)) := by
  refine tendsto_scaledMarchenkoPastur_of_tendsto_integral_pow c
    (fun p _ ↦ Filter.Eventually.of_forall fun n ↦
      integrable_spectralMeasure (M n) (hM n) (fun x ↦ x ^ p))
    fun p hp ↦ ?_
  simpa only [← normalizedTrace_eq_integral_pow_spectralMeasure _ (hM _) p] using hMom p hp

/-- Lower-semicontinuity inequality for limiting second moments under weak convergence and uniformly
bounded fourth moments: if `μ j → ν` weakly, `∫ x² dμ_j → L₂`, and `∫ x⁴ dμ_j ≤ B`, then
`L₂ ≤ ∫ x² dν`. -/
theorem second_moment_limit_le_of_tendsto_probabilityMeasure
    {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} {L₂ : ℝ}
    (hInt2 : ∀ j, Integrable (fun x : ℝ ↦ x ^ 2) (μ j : Measure ℝ))
    (hInt4 : ∀ j, Integrable (fun x : ℝ ↦ x ^ 4) (μ j : Measure ℝ))
    (hIntν : Integrable (fun x : ℝ ↦ x ^ 2) (ν : Measure ℝ))
    (hMom2 : Tendsto (fun j ↦ ∫ x, x ^ 2 ∂(μ j : Measure ℝ)) atTop (𝓝 L₂))
    (hBdd4 : ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∫ x, x ^ 4 ∂(μ j : Measure ℝ) ≤ B)
    (hWeak : Tendsto μ atTop (𝓝 ν)) :
    L₂ ≤ ∫ x, x ^ 2 ∂(ν : Measure ℝ) := by
  obtain ⟨B, hB0, hB⟩ := hBdd4
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let R : ℝ := Real.sqrt (B / ε) + 1
  have hR : 0 < R := by linarith [Real.sqrt_nonneg (B / ε)]
  have hBR : B / R ^ 2 ≤ ε := by
    have hsq : B / ε ≤ R ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg hB0 hε.le)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    have hB_le : B ≤ R ^ 2 * ε := (div_le_iff₀ hε).mp hsq
    exact (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by linarith)
  let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ min (x ^ 2) (R ^ 2))
    ((continuous_pow 2).min continuous_const) (R ^ 2) fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg x) (sq_nonneg R))]
      exact min_le_right _ _
  have hg_apply : ∀ x : ℝ, g x = min (x ^ 2) (R ^ 2) := fun _ ↦ rfl
  have hpoint : ∀ x : ℝ, x ^ 2 ≤ g x + x ^ 4 / R ^ 2 := fun x ↦ by
    rw [hg_apply]
    by_cases hx : x ^ 2 ≤ R ^ 2
    · rw [min_eq_left hx]
      linarith [div_nonneg (by positivity : 0 ≤ x ^ 4) (sq_nonneg R)]
    · have hgt : R ^ 2 ≤ x ^ 2 := le_of_not_ge hx
      have hdiv : x ^ 2 ≤ x ^ 4 / R ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hR)]
        calc x ^ 2 * R ^ 2 ≤ x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left hgt (sq_nonneg x)
          _ = x ^ 4 := by ring
      linarith [le_min (sq_nonneg x) (sq_nonneg R)]
  have hj_le : ∀ j : ℕ,
      ∫ x, x ^ 2 ∂(μ j : Measure ℝ) ≤ (∫ x, g x ∂(μ j : Measure ℝ)) + B / R ^ 2 := fun j ↦ by
    have hInt_rhs : Integrable (fun x : ℝ ↦ g x + x ^ 4 / R ^ 2) (μ j : Measure ℝ) :=
      (g.integrable _).add ((hInt4 j).div_const (R ^ 2))
    calc ∫ x, x ^ 2 ∂(μ j : Measure ℝ)
        ≤ ∫ x, (g x + x ^ 4 / R ^ 2) ∂(μ j : Measure ℝ) :=
          integral_mono (hInt2 j) hInt_rhs hpoint
      _ = (∫ x, g x ∂(μ j : Measure ℝ)) + (∫ x, x ^ 4 ∂(μ j : Measure ℝ)) / R ^ 2 := by
          rw [integral_add (g.integrable _) ((hInt4 j).div_const (R ^ 2)), integral_div]
      _ ≤ (∫ x, g x ∂(μ j : Measure ℝ)) + B / R ^ 2 := by
          gcongr; exact hB j
  have hg_tendsto :
      Tendsto (fun j ↦ (∫ x, g x ∂(μ j : Measure ℝ)) + B / R ^ 2) atTop
        (𝓝 ((∫ x, g x ∂(ν : Measure ℝ)) + B / R ^ 2)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak g).add_const (B / R ^ 2)
  have hL₂_le : L₂ ≤ (∫ x, g x ∂(ν : Measure ℝ)) + B / R ^ 2 :=
    le_of_tendsto_of_tendsto hMom2 hg_tendsto (Filter.Eventually.of_forall hj_le)
  have hg_le_ν : ∫ x, g x ∂(ν : Measure ℝ) ≤ ∫ x, x ^ 2 ∂(ν : Measure ℝ) :=
    integral_mono (g.integrable _) hIntν fun x ↦ by rw [hg_apply]; exact min_le_left _ _
  linarith

/-- Second-moment obstruction to Marčenko--Pastur weak convergence: no sequence of probability
measures on `ℝ` with uniformly bounded fourth moments and second moments converging to
`L₂ > c + c ^ 2` can converge weakly to `scaledMarchenkoPastur c`. -/
theorem not_tendsto_scaledMarchenkoPastur_of_second_moment_gt
    {μ : ℕ → ProbabilityMeasure ℝ} {c : ℝ≥0} {L₂ : ℝ}
    (hInt2 : ∀ j, Integrable (fun x : ℝ ↦ x ^ 2) (μ j : Measure ℝ))
    (hInt4 : ∀ j, Integrable (fun x : ℝ ↦ x ^ 4) (μ j : Measure ℝ))
    (hMom2 : Tendsto (fun j ↦ ∫ x, x ^ 2 ∂(μ j : Measure ℝ)) atTop (𝓝 L₂))
    (hBdd4 : ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ∫ x, x ^ 4 ∂(μ j : Measure ℝ) ≤ B)
    (hgt : (c : ℝ) + (c : ℝ) ^ 2 < L₂) :
    ¬ Tendsto μ atTop (𝓝 (scaledMarchenkoPastur c)) := by
  intro hWeak
  have hle := second_moment_limit_le_of_tendsto_probabilityMeasure hInt2 hInt4
    (integrable_pow_scaledMarchenkoPastur c 2) hMom2 hBdd4 hWeak
  rw [integral_sq_scaledMarchenkoPastur] at hle
  linarith

/-! ### Explicit base distributions (`m₄ = 1` and `m₄ = 2`) and infinite-product sample space -/

/-- Every raw absolute moment `rawAbsMoment fourPhaseVar fourPhaseMeasure q` of the unit-modulus
four-phase variable equals `1`. -/
@[simp]
theorem rawAbsMoment_fourPhaseVar (q : ℕ) :
    rawAbsMoment fourPhaseVar fourPhaseMeasure q = 1 := by
  rw [rawAbsMoment_def, fourPhaseMeasure_def, integral_smul_measure, integral_count,
    Fin.sum_univ_four, fourPhaseVar_def]
  simp [ENNReal.toReal_inv]; norm_num

/-- In particular, the fourth raw absolute moment of `fourPhaseVar` under `fourPhaseMeasure` equals
`1` (`m₄ = 1`). -/
theorem rawAbsMoment_fourPhaseVar_four :
    rawAbsMoment fourPhaseVar fourPhaseMeasure 4 = 1 := rawAbsMoment_fourPhaseVar 4

/-- Symmetric complex-valued random variable `![-√2, √2, 0, 0]` on `Fin 4` having zero mean, unit
variance, and fourth raw absolute moment `m₄ = 2 > 1` under `fourPhaseMeasure`. -/
def kurtosisTwoVar : Fin 4 → ℂ := ![-(Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ), 0, 0]

/-- Function-level unfolding of `kurtosisTwoVar`. -/
theorem kurtosisTwoVar_def :
    kurtosisTwoVar = ![-(Real.sqrt 2 : ℂ), (Real.sqrt 2 : ℂ), 0, 0] := by rfl

/-- `kurtosisTwoVar` is centered under `fourPhaseMeasure`. -/
@[simp]
theorem integral_kurtosisTwoVar : ∫ ω, kurtosisTwoVar ω ∂fourPhaseMeasure = 0 := by
  rw [fourPhaseMeasure_def, integral_smul_measure, integral_count, Fin.sum_univ_four,
    kurtosisTwoVar_def]; simp

/-- `kurtosisTwoVar` has unit second raw absolute moment (`m₂ = 1`) under `fourPhaseMeasure`. -/
@[simp]
theorem rawAbsMoment_kurtosisTwoVar_two : rawAbsMoment kurtosisTwoVar fourPhaseMeasure 2 = 1 := by
  rw [rawAbsMoment_def, fourPhaseMeasure_def, integral_smul_measure, integral_count,
    Fin.sum_univ_four, kurtosisTwoVar_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), norm_zero, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- `kurtosisTwoVar` has fourth raw absolute moment `2` (`m₄ = 2 > 1`) under `fourPhaseMeasure`. -/
@[simp]
theorem rawAbsMoment_kurtosisTwoVar_four : rawAbsMoment kurtosisTwoVar fourPhaseMeasure 4 = 2 := by
  rw [rawAbsMoment_def, fourPhaseMeasure_def, integral_smul_measure, integral_count,
    Fin.sum_univ_four, kurtosisTwoVar_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), norm_zero, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul]
  have hpow4 : (Real.sqrt 2) ^ 4 = 4 := by
    calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ = 4 := by norm_num
  rw [hpow4]; norm_num

/-- Every raw absolute moment `‖kurtosisTwoVar ω‖ ^ q` is integrable under `fourPhaseMeasure`. -/
theorem integrable_norm_pow_kurtosisTwoVar (q : ℕ) :
    Integrable (fun ω ↦ ‖kurtosisTwoVar ω‖ ^ q) fourPhaseMeasure := Integrable.of_finite

/-- Combined moment summary for `kurtosisTwoVar` under `fourPhaseMeasure`: zero expectation, unit
variance, fourth raw absolute moment equal to `2`, and integrability of all polynomial moments. -/
theorem kurtosisTwoVar_centered_unit_variance_kurtosis_two :
    (∫ ω, kurtosisTwoVar ω ∂fourPhaseMeasure = 0) ∧
      rawAbsMoment kurtosisTwoVar fourPhaseMeasure 2 = 1 ∧
      rawAbsMoment kurtosisTwoVar fourPhaseMeasure 4 = 2 ∧
      ∀ q : ℕ, Integrable (fun ω ↦ ‖kurtosisTwoVar ω‖ ^ q) fourPhaseMeasure :=
  ⟨integral_kurtosisTwoVar, rawAbsMoment_kurtosisTwoVar_two, rawAbsMoment_kurtosisTwoVar_four,
    integrable_norm_pow_kurtosisTwoVar⟩

/-- Canonical infinite-product sample space `Option (ℕ × ℕ × ℕ × ℕ) → Fin 4`, where coordinate
`none` hosts the reference base variable `ξ₁` and coordinates `some (n, α, l, i)` host the
independent level-`n` tensor entry arrays across all dimensions. -/
abbrev InfiniteTensorSampleSpace : Type := Option (ℕ × ℕ × ℕ × ℕ) → Fin 4

/-- Infinite-product probability measure on `InfiniteTensorSampleSpace` with independent
`fourPhaseMeasure` marginals on all coordinates. -/
def infiniteTensorMeasure : Measure InfiniteTensorSampleSpace :=
  Measure.infinitePi (fun _ : Option (ℕ × ℕ × ℕ × ℕ) ↦ fourPhaseMeasure)

/-- Unapplied definitional unfolding of `infiniteTensorMeasure`. -/
theorem infiniteTensorMeasure_def :
    infiniteTensorMeasure =
      Measure.infinitePi (fun _ : Option (ℕ × ℕ × ℕ × ℕ) ↦ fourPhaseMeasure) := by rfl

/-- `infiniteTensorMeasure` is a probability measure on `InfiniteTensorSampleSpace`. -/
instance isProbabilityMeasure_infiniteTensorMeasure :
    IsProbabilityMeasure infiniteTensorMeasure := by
  rw [infiniteTensorMeasure_def]; infer_instance

/-- Coordinate evaluation at any index `coord : Option (ℕ × ℕ × ℕ × ℕ)` is measure-preserving from
`infiniteTensorMeasure` to `fourPhaseMeasure`. -/
theorem measurePreserving_eval_infiniteTensorMeasure (coord : Option (ℕ × ℕ × ℕ × ℕ)) :
    MeasurePreserving (fun ω : InfiniteTensorSampleSpace ↦ ω coord)
      infiniteTensorMeasure fourPhaseMeasure := by
  rw [infiniteTensorMeasure_def]
  exact measurePreserving_eval_infinitePi
    (fun _ : Option (ℕ × ℕ × ℕ × ℕ) ↦ fourPhaseMeasure) coord

private theorem identDistrib_eval_infiniteTensorMeasure (coord : Option (ℕ × ℕ × ℕ × ℕ))
    {f : Fin 4 → ℂ} (hf : Measurable f) :
    IdentDistrib (fun ω : InfiniteTensorSampleSpace ↦ f (ω coord)) f
      infiniteTensorMeasure fourPhaseMeasure := by
  have hc := measurePreserving_eval_infiniteTensorMeasure coord
  refine ⟨(hf.comp hc.measurable).aemeasurable, hf.aemeasurable, ?_⟩
  change infiniteTensorMeasure.map (f ∘ fun ω : InfiniteTensorSampleSpace ↦ ω coord) =
    fourPhaseMeasure.map f
  rw [← Measure.map_map hf hc.measurable, hc.map_eq]

/-- For any measurable `f : Fin 4 → ℂ` and any dimension sequences `m k : ℕ → ℕ`, the level-`n`
entry array `idx ↦ (ω ↦ f (ω (some (n, idx.1.val, idx.2.1.val, idx.2.2.val))))` is mutually
independent under `infiniteTensorMeasure`. -/
theorem iIndepFun_infiniteTensorMeasure (m k : ℕ → ℕ) {f : Fin 4 → ℂ} (hf : Measurable f)
    (n : ℕ) :
    iIndepFun
      (fun idx : Fin (m n) × Fin (k n) × Fin n ↦
        fun ω : InfiniteTensorSampleSpace ↦
          f (ω (some (n, idx.1.val, idx.2.1.val, idx.2.2.val))))
      infiniteTensorMeasure := by
  rw [infiniteTensorMeasure_def]
  let emb : Fin (m n) × Fin (k n) × Fin n → Option (ℕ × ℕ × ℕ × ℕ) :=
    fun idx ↦ some (n, idx.1.val, idx.2.1.val, idx.2.2.val)
  have hemb : Function.Injective emb := fun a b hab ↦ by
    simp only [emb, Option.some.injEq, Prod.mk.injEq] at hab
    exact Prod.ext (Fin.ext hab.2.1) (Prod.ext (Fin.ext hab.2.2.1) (Fin.ext hab.2.2.2))
  exact (ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ hf)).precomp hemb

/-- The base coordinate `ω ↦ f (ω none)` under `infiniteTensorMeasure` has the same distribution as
`f` under `fourPhaseMeasure`. -/
theorem identDistrib_infiniteTensorBase_fourPhaseMeasure {f : Fin 4 → ℂ} (hf : Measurable f) :
    IdentDistrib (fun ω : InfiniteTensorSampleSpace ↦ f (ω none)) f
      infiniteTensorMeasure fourPhaseMeasure :=
  identDistrib_eval_infiniteTensorMeasure none hf

/-- Every entry `ω ↦ f (ω (some (n, idx.1.val, idx.2.1.val, idx.2.2.val)))` of the level-`n` array
is identically distributed with the base coordinate `ω ↦ f (ω none)` under
`infiniteTensorMeasure`. -/
theorem identDistrib_infiniteTensorMeasure (m k : ℕ → ℕ) {f : Fin 4 → ℂ} (hf : Measurable f)
    (n : ℕ) (idx : Fin (m n) × Fin (k n) × Fin n) :
    IdentDistrib
      (fun ω : InfiniteTensorSampleSpace ↦
        f (ω (some (n, idx.1.val, idx.2.1.val, idx.2.2.val))))
      (fun ω : InfiniteTensorSampleSpace ↦ f (ω none))
      infiniteTensorMeasure infiniteTensorMeasure :=
  (identDistrib_eval_infiniteTensorMeasure (some (n, idx.1.val, idx.2.1.val, idx.2.2.val)) hf).trans
    (identDistrib_infiniteTensorBase_fourPhaseMeasure hf).symm

/-- Expectation of the base coordinate `ω ↦ f (ω none)` under `infiniteTensorMeasure` agrees with
the expectation of `f` under `fourPhaseMeasure`. -/
theorem integral_infiniteTensorBase {f : Fin 4 → ℂ} (hf : Measurable f) :
    (∫ ω : InfiniteTensorSampleSpace, f (ω none) ∂infiniteTensorMeasure) =
      ∫ x, f x ∂fourPhaseMeasure :=
  (identDistrib_infiniteTensorBase_fourPhaseMeasure hf).integral_eq

/-- Every raw absolute moment of the base coordinate `ω ↦ f (ω none)` under `infiniteTensorMeasure`
agrees with the corresponding raw absolute moment of `f` under `fourPhaseMeasure`, and all moments
are integrable. -/
theorem rawAbsMoment_infiniteTensorBase {f : Fin 4 → ℂ} (hf : Measurable f) (q : ℕ) :
    rawAbsMoment (fun ω : InfiniteTensorSampleSpace ↦ f (ω none)) infiniteTensorMeasure q =
      rawAbsMoment f fourPhaseMeasure q ∧
    Integrable (fun ω : InfiniteTensorSampleSpace ↦ ‖f (ω none)‖ ^ q) infiniteTensorMeasure := by
  have hnorm : IdentDistrib (fun ω : InfiniteTensorSampleSpace ↦ ‖f (ω none)‖ ^ q)
      (fun x : Fin 4 ↦ ‖f x‖ ^ q) infiniteTensorMeasure fourPhaseMeasure :=
    (identDistrib_infiniteTensorBase_fourPhaseMeasure hf).comp
      ((continuous_pow q).comp continuous_norm).measurable
  refine ⟨?_, hnorm.integrable_iff.mpr Integrable.of_finite⟩
  rw [rawAbsMoment_def, rawAbsMoment_def]; exact hnorm.integral_eq

end Papers.arxiv_2112_05995

end
