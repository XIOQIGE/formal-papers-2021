module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Vira Babenko, Oleg
   Kovalenko, "Fixed Point Theorems in M-distance Spaces", arXiv:2103.13914,
   https://arxiv.org/abs/2103.13914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2103_13914.ContractionTheorems

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Nonlinear and Linear Fredholm Integral Equations in $L$-Spaces

This module formalizes Section 4.3 (`\subsection{Fredholm integral equations.}`) of
Vladyslav Babenko, Vira Babenko, and Oleg Kovalenko, *Fixed Point Theorems in M-distance Spaces*,
`arXiv:2103.13914v1`, under standard Lean axioms, together with concrete intended-domain
non-vacuity and strict-generality witnesses on `NonemptyInterval ℝ` over `Set.Icc (0 : ℝ) 1`.

## Main declarations

* Series convergence equivalences in `C(T, ℝ)`:
  `seriesConvergesTo_contMapNullSeqFamily_iff_tendsto_partialSum`,
  `seriesConvergesTo_contMapNullSeqFamily_iff_convergesTo_partialSum`,
  `seriesConvergesTo_contMapNullSeqFamily_iff_hasSum`,
  `isConvergentSeries_contMapNullSeqFamily_iff_summable`,
  `isConvergentSeries_contMapNullSeqFamily_iff_isCauchySeries`.
* Iterated kernel integrals and contraction criteria for `kernelOp μ Q`:
  `kernelOp_mem_contMapNullSeqFamily`, `iteratedKernelIntegral`, `iteratedKernelIntegral_apply`,
  `kernelOp_iterate_le_norm_smul`, `isContractionOp_kernelOp_of_forall_isConvergentSeries`,
  `isContractionOp_kernelOp_of_iteratedKernelIntegral`, `isContractionOp_kernelOp_iff`,
  `isConvergentSeries_of_norm_kernelOp_one_lt_one`, `isConvergentSeries_of_norm_mul_measure_lt_one`.
* Nonlinear and linear Fredholm integral equations in $L$-spaces:
  `fredholmIntegrand`, `fredholmOp`, `IsFredholmSolution`, `isFredholmSolution_iff_isFixedPt`,
  `fredholmOp_apply_bochner`, `contMapMMetric_dist_fredholmOp_le`,
  `fredholm_existsUnique_of_forall_isConvergentSeries`, `fredholm_existsUnique`,
  `fredholm_existsUnique_and_picard`, `linearFredholmKernel`, `linearFredholm_existsUnique`.
* Intended-domain interval witnesses on `Set.Icc (0 : ℝ) 1` and `NonemptyInterval ℝ`:
  `benchmarkSmallKernel`, `benchmarkLargeKernel`, `norm_benchmarkLargeKernel`,
  `norm_kernelOp_benchmarkLargeKernel_one`, `iteratedKernel_benchmarkLargeKernel`,
  `isConvergentSeries_benchmarkLargeKernel`, `benchmarkSmallKernel_linear_interval_witness`,
  `benchmarkLargeKernel_linear_interval_witness`, `benchmarkLargeKernel_nonlinear_interval_witness`.

## Source correspondence

* `article.tex` (`\label{s::fredholmEquation}`, lines 704–753):
  * Lines 712–728 -> `fredholmIntegrand`, `fredholmOp`, `IsFredholmSolution`,
    `isFredholmSolution_iff_isFixedPt`, `fredholmOp_apply_bochner`, `linearFredholmKernel`,
    `dist_linearFredholmKernel`, `linearFredholm_existsUnique`.
  * Lines 729–742 -> `contMapMMetric_dist_fredholmOp_le`, `iteratedKernelIntegral`,
    `iteratedKernelIntegral_apply`.
  * Lines 743–752 -> `isContractionOp_kernelOp_of_forall_isConvergentSeries`,
    `isContractionOp_kernelOp_of_iteratedKernelIntegral`,
    `fredholm_existsUnique_of_forall_isConvergentSeries`, `fredholm_existsUnique`,
    `fredholm_existsUnique_and_picard`, `benchmarkLargeKernel_linear_interval_witness`,
    `benchmarkLargeKernel_nonlinear_interval_witness`.
-/

public section

open Filter Set MeasureTheory
open scoped Topology Papers.arxiv_2103_13914 Papers.arxiv_2103_13914.IsLSpace

namespace Papers.arxiv_2103_13914

/-! ### Series convergence equivalences in `C(T, ℝ)` -/

section ContMapSeries

/-- In a commutative additive monoid, `partialSum u n` equals `∑ k ∈ Finset.range (n + 1), u k`. -/
theorem partialSum_eq_sum_range {M : Type*} [AddCommMonoid M] (u : ℕ → M) (n : ℕ) :
    partialSum u n = ∑ k ∈ Finset.range (n + 1), u k := by
  rw [partialSum_def, orderedSum_eq_sum_Icc]
  congr 1; ext k; simp [Finset.mem_Icc, Finset.mem_range]

private lemma partialSum_le_of_tendsto {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {u : ℕ → C(T, ℝ)} (hu : ∀ n, 0 ≤ u n) {s : C(T, ℝ)}
    (ht : Tendsto (partialSum u) atTop (𝓝 s)) (n : ℕ) : partialSum u n ≤ s := by
  rw [ContinuousMap.le_def]; intro t
  have hmono : Monotone (fun m ↦ partialSum u m t) := monotone_nat_of_le_succ fun m ↦ by
    rw [partialSum_succ, ContinuousMap.add_apply]
    exact le_add_of_nonneg_right (ContinuousMap.le_def.mp (hu (m + 1)) t)
  have hcont_eval : Continuous (fun f : C(T, ℝ) ↦ f t) := Metric.continuous_iff.mpr fun _ ε hε ↦
    ⟨ε, hε, fun _ hfg ↦ (ContinuousMap.dist_apply_le_dist t).trans_lt hfg⟩
  exact ge_of_tendsto (((hcont_eval.tendsto s).comp ht).comp (tendsto_add_atTop_nat n))
    (Eventually.of_forall fun k ↦ hmono (Nat.le_add_left n k))

section CompactNonempty

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]

private lemma contMapNullSeqFamily_eq_epsilon :
    contMapNullSeqFamily T = epsilonNullSeqFamily (contMapPosEpsilonSet T) := by
  refine SetLike.ext fun u ↦ ?_
  rw [mem_contMapNullSeqFamily_iff, mem_epsilonNullSeqFamily_iff]
  refine and_congr_right fun hu ↦ ?_
  rw [Metric.tendsto_atTop]; refine ⟨fun h e he ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty e.continuous.continuousOn
    have hm : 0 < e t₀ := he t₀
    obtain ⟨K, hK⟩ := h (e t₀ / 2) (half_pos hm)
    refine ⟨K, fun n hn ↦ ContinuousMap.lt_def.mpr ?_⟩
    have hnorm : ‖u n‖ < e t₀ / 2 := by simpa only [dist_zero_right] using hK n hn
    have hpt : ∀ t, u n t < e t := fun t ↦ by
      have h2 : e t₀ ≤ e t := ht₀ (mem_univ t)
      linarith [ContinuousMap.apply_le_norm (u n) t]
    exact ⟨fun t ↦ (hpt t).le, t₀, hpt t₀⟩
  · obtain ⟨K, hK⟩ := h (ContinuousMap.const T (ε / 2)) (fun _ ↦ half_pos hε)
    refine ⟨K, fun n hn ↦ ?_⟩; rw [dist_zero_right]
    have hnorm : ‖u n‖ ≤ ε / 2 := (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ContinuousMap.le_def.mp (hu n) t)]
      exact (hK n hn).le t
    linarith

/-- For `u : ℕ → C(T, ℝ)` with `∀ n, 0 ≤ u n` on a compact nonempty space `T`,
`SeriesConvergesTo (contMapNullSeqFamily T) u s` iff `Tendsto (partialSum u) atTop (𝓝 s)`. -/
theorem seriesConvergesTo_contMapNullSeqFamily_iff_tendsto_partialSum
    {u : ℕ → C(T, ℝ)} (hu : ∀ n, 0 ≤ u n) {s : C(T, ℝ)} :
    SeriesConvergesTo (contMapNullSeqFamily T) u s ↔ Tendsto (partialSum u) atTop (𝓝 s) := by
  rw [seriesConvergesTo_def]; constructor
  · rintro ⟨_, _, r, hrN, hrs⟩
    have hrt : Tendsto r atTop (𝓝 0) := ((mem_contMapNullSeqFamily_iff T).mp hrN).2
    have heq : partialSum u = fun n ↦ s - r n := funext fun n ↦ eq_sub_of_add_eq (hrs n).symm
    rw [heq]; simpa only [sub_zero] using (tendsto_const_nhds (x := s)).sub hrt
  · intro ht
    have hle : ∀ n, partialSum u n ≤ s := partialSum_le_of_tendsto hu ht
    refine ⟨(hu 0).trans (partialSum_zero u ▸ hle 0), hu, fun n ↦ s - partialSum u n, ?_,
      fun n ↦ (add_sub_cancel _ _).symm⟩
    rw [mem_contMapNullSeqFamily_iff]
    exact ⟨fun n t ↦ sub_nonneg.mpr (hle n t),
      by simpa only [sub_self] using (tendsto_const_nhds (x := s)).sub ht⟩

/-- For `u : ℕ → C(T, ℝ)` with `∀ n, 0 ≤ u n`, monoid series convergence to `s` coincides with
convergence of `partialSum u` to `s` in `(C(T, ℝ), contMapMMetric T ℝ)`. -/
theorem seriesConvergesTo_contMapNullSeqFamily_iff_convergesTo_partialSum
    {u : ℕ → C(T, ℝ)} (hu : ∀ n, 0 ≤ u n) {s : C(T, ℝ)} :
    SeriesConvergesTo (contMapNullSeqFamily T) u s ↔
      (contMapMMetric T ℝ).toMDistance.ConvergesTo (contMapNullSeqFamily T) (partialSum u) s := by
  rw [seriesConvergesTo_contMapNullSeqFamily_iff_tendsto_partialSum hu,
    contMapMMetric_convergesTo_iff]

/-- For `u : ℕ → C(T, ℝ)` with `∀ n, 0 ≤ u n` on a compact nonempty space `T`,
`SeriesConvergesTo (contMapNullSeqFamily T) u s` is equivalent to `HasSum u s` in `C(T, ℝ)`. -/
theorem seriesConvergesTo_contMapNullSeqFamily_iff_hasSum
    {u : ℕ → C(T, ℝ)} (hu : ∀ n, 0 ≤ u n) {s : C(T, ℝ)} :
    SeriesConvergesTo (contMapNullSeqFamily T) u s ↔ HasSum u s := by
  rw [seriesConvergesTo_contMapNullSeqFamily_iff_tendsto_partialSum hu]
  have hu_pt : ∀ k t, 0 ≤ u k t := fun k t ↦ ContinuousMap.le_def.mp (hu k) t
  constructor
  · intro ht
    have hle_pt : ∀ n t, partialSum u n t ≤ s t := fun n t ↦
      ContinuousMap.le_def.mp (partialSum_le_of_tendsto hu ht n) t
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) ε hε
    refine ⟨Finset.range (N + 1), fun F hF ↦ ?_⟩
    let M : ℕ := F.sup id
    have hFM : F ⊆ Finset.range (M + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have hnorm : ‖(∑ k ∈ F, u k) - s‖ ≤ ‖partialSum u N - s‖ := by
      refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ ?_
      have hlow : partialSum u N t ≤ (∑ k ∈ F, u k) t := by
        rw [partialSum_eq_sum_range, ContinuousMap.coe_sum, ContinuousMap.coe_sum,
          Finset.sum_apply, Finset.sum_apply]
        exact Finset.sum_le_sum_of_subset_of_nonneg hF fun k _ _ ↦ hu_pt k t
      have hhigh : (∑ k ∈ F, u k) t ≤ s t := by
        refine (?_ : (∑ k ∈ F, u k) t ≤ partialSum u M t).trans (hle_pt M t)
        rw [partialSum_eq_sum_range, ContinuousMap.coe_sum, ContinuousMap.coe_sum,
          Finset.sum_apply, Finset.sum_apply]
        exact Finset.sum_le_sum_of_subset_of_nonneg hFM fun k _ _ ↦ hu_pt k t
      calc ‖((∑ k ∈ F, u k) - s) t‖
          = s t - (∑ k ∈ F, u k) t := by
            rw [ContinuousMap.sub_apply, Real.norm_eq_abs, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr hhigh)]
        _ ≤ s t - partialSum u N t := sub_le_sub_left hlow (s t)
        _ = ‖(partialSum u N - s) t‖ := by
            rw [ContinuousMap.sub_apply, Real.norm_eq_abs, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr (hle_pt N t))]
        _ ≤ ‖partialSum u N - s‖ := (partialSum u N - s).norm_coe_le_norm t
    have hdistN : ‖partialSum u N - s‖ < ε := by simpa only [dist_eq_norm] using hN N le_rfl
    exact (dist_eq_norm _ _).trans_lt (hnorm.trans_lt hdistN)
  · intro hs
    have hsum := hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have heq : (fun n ↦ ∑ k ∈ Finset.range (n + 1), u k) = partialSum u :=
      funext fun n ↦ (partialSum_eq_sum_range u n).symm
    rwa [Function.comp_def, heq] at hsum

/-- For `u : ℕ → C(T, ℝ)` with `∀ n, 0 ≤ u n` on a compact nonempty space `T`,
`IsConvergentSeries (contMapNullSeqFamily T) u` is equivalent to `Summable u` in `C(T, ℝ)`. -/
theorem isConvergentSeries_contMapNullSeqFamily_iff_summable
    {u : ℕ → C(T, ℝ)} (hu : ∀ n, 0 ≤ u n) :
    IsConvergentSeries (contMapNullSeqFamily T) u ↔ Summable u := by
  rw [isConvergentSeries_def, Summable]
  exact exists_congr fun _ ↦ seriesConvergesTo_contMapNullSeqFamily_iff_hasSum hu

/-- On a compact nonempty space `T`, `IsConvergentSeries (contMapNullSeqFamily T) u` holds if and
only if `IsCauchySeries (contMapNullSeqFamily T) u` holds. -/
theorem isConvergentSeries_contMapNullSeqFamily_iff_isCauchySeries {u : ℕ → C(T, ℝ)} :
    IsConvergentSeries (contMapNullSeqFamily T) u ↔
      IsCauchySeries (contMapNullSeqFamily T) u := by
  refine ⟨isCauchySeries_of_isConvergentSeries, fun hc ↦ ?_⟩
  have hu : ∀ n, 0 ≤ u n := (isCauchySeries_def _ u |>.mp hc).1
  have hc' : IsCauchySeries (epsilonNullSeqFamily (contMapPosEpsilonSet T)) u :=
    contMapNullSeqFamily_eq_epsilon (T := T) ▸ hc
  have htail := (isCauchySeries_epsilonNullSeqFamily_iff (contMapPosEpsilonSet T) hu).mp hc'
  have hcauchy : CauchySeq (partialSum u) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hK⟩ := htail (ContinuousMap.const T (ε / 2)) (fun _ ↦ half_pos hε)
    have hbd : ∀ ⦃a b : ℕ⦄, K ≤ a → a ≤ b → dist (partialSum u a) (partialSum u b) < ε := by
      intro a b ha hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simpa using hε
      · have hdiff : partialSum u b - partialSum u a = orderedSum u (a + 1) b :=
          sub_eq_of_eq_add' (partialSum_split u hab)
        have hlt_const := hK (ha.trans (Nat.le_succ a)) hlt
        have hnorm : ‖orderedSum u (a + 1) b‖ ≤ ε / 2 :=
          (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t ↦ by
            have h0 : 0 ≤ orderedSum u (a + 1) b t :=
              ContinuousMap.le_def.mp (orderedSum_nonneg (M := C(T, ℝ)) fun k _ _ ↦ hu k) t
            rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact hlt_const.le t
        rw [dist_comm, dist_eq_norm, hdiff]; linarith
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rcases le_total m n with hmn | hnm
    · exact hbd hm hmn
    · rw [dist_comm]; exact hbd hn hnm
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact (isConvergentSeries_def _ u).mpr
    ⟨s, (seriesConvergesTo_contMapNullSeqFamily_iff_tendsto_partialSum hu).mpr hs⟩

end CompactNonempty

end ContMapSeries

/-! ### Iterated kernel integrals and contraction operator criteria for `kernelOp` -/

section KernelContractionCriteria

variable {T : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
variable (μ : Measure T) [IsFiniteMeasure μ]

/-- Scalar homogeneity of `n`-fold iterates of `kernelOp μ Q`. -/
theorem kernelOp_iterate_smul (Q : C(T × T, ℝ)) (c : ℝ) (w : C(T, ℝ)) :
    ∀ n : ℕ, (kernelOp μ Q)^[n] (c • w) = c • (kernelOp μ Q)^[n] w
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        kernelOp_iterate_smul Q c w n, kernelOp_smul]

/-- Monotonicity of `n`-fold iterates of `kernelOp μ Q` for a non-negative kernel `Q`. -/
theorem kernelOp_iterate_mono {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p) {w₁ w₂ : C(T, ℝ)}
    (hw : w₁ ≤ w₂) : ∀ n : ℕ, (kernelOp μ Q)^[n] w₁ ≤ (kernelOp μ Q)^[n] w₂
  | 0 => hw
  | n + 1 => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact kernelOp_mono μ hQ (kernelOp_iterate_mono hQ hw n)

/-- Non-negativity preservation of `n`-fold iterates of `kernelOp μ Q`. -/
theorem kernelOp_iterate_nonneg {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p) {w : C(T, ℝ)} (hw : 0 ≤ w)
    (n : ℕ) : 0 ≤ (kernelOp μ Q)^[n] w := by
  have h0 : (kernelOp μ Q)^[n] 0 = 0 := by
    induction n with
    | zero => rfl
    | succ _ ih => rw [Function.iterate_succ_apply', ih, kernelOp_zero]
  exact h0 ▸ kernelOp_iterate_mono μ hQ hw n

/-- The `n`-th iterated-kernel integral `(kernelOp μ Q)^[n] 1 : C(T, ℝ)`. -/
noncomputable def iteratedKernelIntegral (Q : C(T × T, ℝ)) (n : ℕ) : C(T, ℝ) :=
  (kernelOp μ Q)^[n] 1

theorem iteratedKernelIntegral_def (Q : C(T × T, ℝ)) (n : ℕ) :
    iteratedKernelIntegral μ Q n = (kernelOp μ Q)^[n] 1 := by rfl

@[simp, grind =]
theorem iteratedKernelIntegral_zero (Q : C(T × T, ℝ)) : iteratedKernelIntegral μ Q 0 = 1 := by rfl

/-- Step formula for `iteratedKernelIntegral μ Q (n + 1)` via `kernelOp μ Q`. -/
theorem iteratedKernelIntegral_succ (Q : C(T × T, ℝ)) (n : ℕ) :
    iteratedKernelIntegral μ Q (n + 1) = kernelOp μ Q (iteratedKernelIntegral μ Q n) :=
  Function.iterate_succ_apply' (kernelOp μ Q) n 1

/-- For every `n ≥ 1`, `iteratedKernelIntegral μ Q n t = ∫ s, iteratedKernel μ Q n (t, s) ∂μ`. -/
theorem iteratedKernelIntegral_apply (Q : C(T × T, ℝ)) {n : ℕ} (hn : 1 ≤ n) (t : T) :
    iteratedKernelIntegral μ Q n t = ∫ s, iteratedKernel μ Q n (t, s) ∂μ := by
  rw [iteratedKernelIntegral_def, kernelOp_iterate_apply μ Q hn 1 t]; simp

@[simp, grind =]
theorem iteratedKernelIntegral_succ_apply (Q : C(T × T, ℝ)) (n : ℕ) (t : T) :
    iteratedKernelIntegral μ Q (n + 1) t = ∫ s, iteratedKernel μ Q (n + 1) (t, s) ∂μ :=
  iteratedKernelIntegral_apply μ Q (Nat.succ_le_succ (Nat.zero_le n)) t

/-- Non-negativity of `iteratedKernelIntegral μ Q n` for a non-negative kernel `Q`. -/
theorem iteratedKernelIntegral_nonneg {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p) (n : ℕ) :
    0 ≤ iteratedKernelIntegral μ Q n :=
  kernelOp_iterate_nonneg μ hQ (fun _ ↦ zero_le_one) n

/-- Pointwise domination `(kernelOp μ Q)^[n] w ≤ ‖w‖ • iteratedKernelIntegral μ Q n`. -/
theorem kernelOp_iterate_le_norm_smul {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p) (w : C(T, ℝ))
    (n : ℕ) : (kernelOp μ Q)^[n] w ≤ ‖w‖ • iteratedKernelIntegral μ Q n := by
  have hw_le : w ≤ ‖w‖ • (1 : C(T, ℝ)) := fun s ↦ by simpa using ContinuousMap.apply_le_norm w s
  calc (kernelOp μ Q)^[n] w
      ≤ (kernelOp μ Q)^[n] (‖w‖ • 1) := kernelOp_iterate_mono μ hQ hw_le n
    _ = ‖w‖ • iteratedKernelIntegral μ Q n := by
        rw [kernelOp_iterate_smul μ Q ‖w‖ 1 n, iteratedKernelIntegral_def]

/-- Geometric norm bound `‖iteratedKernelIntegral μ Q (n + 1)‖ ≤ ‖kernelOp μ Q 1‖ ^ (n + 1)`. -/
theorem norm_iteratedKernelIntegral_succ_le_pow {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p) :
    ∀ n : ℕ, ‖iteratedKernelIntegral μ Q (n + 1)‖ ≤ ‖kernelOp μ Q 1‖ ^ (n + 1) := by
  have hle : ∀ n : ℕ,
      iteratedKernelIntegral μ Q (n + 1) ≤ (‖kernelOp μ Q 1‖ ^ (n + 1)) • (1 : C(T, ℝ)) := by
    intro n; induction n with
    | zero =>
      rw [pow_one, iteratedKernelIntegral_succ, iteratedKernelIntegral_zero]
      exact fun t ↦ by simpa using ContinuousMap.apply_le_norm (kernelOp μ Q 1) t
    | succ n ih =>
      rw [iteratedKernelIntegral_succ, pow_succ]
      calc kernelOp μ Q (iteratedKernelIntegral μ Q (n + 1))
          ≤ kernelOp μ Q ((‖kernelOp μ Q 1‖ ^ (n + 1)) • 1) := kernelOp_mono μ hQ ih
        _ = (‖kernelOp μ Q 1‖ ^ (n + 1)) • kernelOp μ Q 1 := kernelOp_smul μ Q _ 1
        _ ≤ (‖kernelOp μ Q 1‖ ^ (n + 1)) • (‖kernelOp μ Q 1‖ • 1) := fun t ↦
            mul_le_mul_of_nonneg_left
              (by simpa using ContinuousMap.apply_le_norm (kernelOp μ Q 1) t) (by positivity)
        _ = (‖kernelOp μ Q 1‖ ^ (n + 1) * ‖kernelOp μ Q 1‖) • 1 := by ext t; simp
  intro n; refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  have h0 : 0 ≤ iteratedKernelIntegral μ Q (n + 1) t :=
    ContinuousMap.le_def.mp (iteratedKernelIntegral_nonneg μ hQ (n + 1)) t
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; simpa using ContinuousMap.le_def.mp (hle n) t

section NonemptyDomain

variable [Nonempty T]

/-- For a non-negative continuous kernel `Q`, `kernelOp μ Q` preserves `contMapNullSeqFamily T`. -/
theorem kernelOp_mem_contMapNullSeqFamily {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p)
    {u : ℕ → C(T, ℝ)} (hu : u ∈ contMapNullSeqFamily T) :
    (fun n ↦ kernelOp μ Q (u n)) ∈ contMapNullSeqFamily T := by
  obtain ⟨hu0, hut⟩ := (mem_contMapNullSeqFamily_iff T).mp hu
  rw [mem_contMapNullSeqFamily_iff]; refine ⟨fun n ↦ kernelOp_nonneg μ hQ (hu0 n), ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at hut ⊢
  have hbd : ∀ n, ‖kernelOp μ Q (u n) - 0‖ ≤ (‖Q‖ * (μ Set.univ).toReal) * ‖u n - 0‖ := fun n ↦ by
    simpa only [sub_zero] using norm_kernelOp_le μ Q (u n)
  have hrhs : Tendsto (fun n ↦ (‖Q‖ * (μ Set.univ).toReal) * ‖u n - 0‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hut.const_mul (‖Q‖ * (μ Set.univ).toReal)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hrhs

/-- Cauchy-series contraction operator criterion for `kernelOp μ Q`. -/
theorem isContractionOp_kernelOp_of_forall_isCauchySeries {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p)
    (hser : ∀ ⦃w : C(T, ℝ)⦄, 0 ≤ w →
      IsCauchySeries (contMapNullSeqFamily T) (fun n ↦ (kernelOp μ Q)^[n + 1] w)) :
    IsContractionOp (contMapNullSeqFamily T) (kernelOp μ Q) where
  mapsTo_posCone _ hw := kernelOp_nonneg μ hQ hw
  monoOn_posCone _ _ _ hxy := kernelOp_mono μ hQ hxy
  mem_of_mem _ hu := kernelOp_mem_contMapNullSeqFamily μ hQ hu
  isCauchySeries_iterate := hser

/-- Weighted convergent-series contraction operator criterion for `kernelOp μ Q`. -/
theorem isContractionOp_kernelOp_of_forall_isConvergentSeries {Q : C(T × T, ℝ)}
    (hQ : ∀ p, 0 ≤ Q p) (hser : ∀ ⦃w : C(T, ℝ)⦄, 0 ≤ w →
      IsConvergentSeries (contMapNullSeqFamily T) (fun n ↦ (kernelOp μ Q)^[n + 1] w)) :
    IsContractionOp (contMapNullSeqFamily T) (kernelOp μ Q) :=
  isContractionOp_kernelOp_of_forall_isCauchySeries μ hQ fun _ hw ↦
    isCauchySeries_of_isConvergentSeries (hser hw)

/-- Convergence of `iteratedKernelIntegral μ Q (n + 1)` implies convergence for all `0 ≤ w`. -/
theorem forall_isConvergentSeries_of_iteratedKernelIntegral {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p)
    (hser : IsConvergentSeries (contMapNullSeqFamily T)
      (fun n ↦ iteratedKernelIntegral μ Q (n + 1))) :
    ∀ ⦃w : C(T, ℝ)⦄, 0 ≤ w →
      IsConvergentSeries (contMapNullSeqFamily T) (fun n ↦ (kernelOp μ Q)^[n + 1] w) := by
  have hsum_one : Summable (fun n ↦ iteratedKernelIntegral μ Q (n + 1)) :=
    (isConvergentSeries_contMapNullSeqFamily_iff_summable
      (fun n ↦ iteratedKernelIntegral_nonneg μ hQ (n + 1))).mp hser
  intro w hw
  have hdom_nonneg : ∀ n, 0 ≤ ‖w‖ • iteratedKernelIntegral μ Q (n + 1) := fun n t ↦
    mul_nonneg (norm_nonneg w) (iteratedKernelIntegral_nonneg μ hQ (n + 1) t)
  have hdom_cauchy := isCauchySeries_of_isConvergentSeries
    ((isConvergentSeries_contMapNullSeqFamily_iff_summable hdom_nonneg).mpr
      (hsum_one.const_smul ‖w‖))
  exact isConvergentSeries_contMapNullSeqFamily_iff_isCauchySeries.mpr
    (hdom_cauchy.of_le (fun n ↦ kernelOp_iterate_nonneg μ hQ hw (n + 1))
      (fun n ↦ kernelOp_iterate_le_norm_smul μ hQ w (n + 1)))

/-- Headline contraction criterion for `kernelOp μ Q` via `iteratedKernelIntegral`. -/
theorem isContractionOp_kernelOp_of_iteratedKernelIntegral {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p)
    (hser : IsConvergentSeries (contMapNullSeqFamily T)
      (fun n ↦ iteratedKernelIntegral μ Q (n + 1))) :
    IsContractionOp (contMapNullSeqFamily T) (kernelOp μ Q) :=
  isContractionOp_kernelOp_of_forall_isConvergentSeries μ hQ
    (forall_isConvergentSeries_of_iteratedKernelIntegral μ hQ hser)

/-- Characterization of `IsContractionOp (contMapNullSeqFamily T) (kernelOp μ Q)` for `0 ≤ Q`. -/
theorem isContractionOp_kernelOp_iff {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p) :
    IsContractionOp (contMapNullSeqFamily T) (kernelOp μ Q) ↔
      IsConvergentSeries (contMapNullSeqFamily T)
        (fun n ↦ iteratedKernelIntegral μ Q (n + 1)) := by
  refine ⟨fun h ↦ isConvergentSeries_contMapNullSeqFamily_iff_isCauchySeries.mpr ?_,
    isContractionOp_kernelOp_of_iteratedKernelIntegral μ hQ⟩
  simpa only [iteratedKernelIntegral_def] using
    h.isCauchySeries_iterate (a := 1) (fun _ ↦ zero_le_one)

/-- Summable formulation of `isContractionOp_kernelOp_iff` in `C(T, ℝ)`. -/
theorem isContractionOp_kernelOp_iff_summable {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p) :
    IsContractionOp (contMapNullSeqFamily T) (kernelOp μ Q) ↔
      Summable (fun n ↦ iteratedKernelIntegral μ Q (n + 1)) :=
  (isContractionOp_kernelOp_iff μ hQ).trans
    (isConvergentSeries_contMapNullSeqFamily_iff_summable
      fun n ↦ iteratedKernelIntegral_nonneg μ hQ (n + 1))

/-- Whenever `‖kernelOp μ Q 1‖ < 1`, the iterated-kernel integral series converges geometrically.
-/
theorem isConvergentSeries_of_norm_kernelOp_one_lt_one {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p)
    (hlt : ‖kernelOp μ Q 1‖ < 1) :
    IsConvergentSeries (contMapNullSeqFamily T)
      (fun n ↦ iteratedKernelIntegral μ Q (n + 1)) := by
  rw [isConvergentSeries_contMapNullSeqFamily_iff_summable
    fun n ↦ iteratedKernelIntegral_nonneg μ hQ (n + 1)]
  exact Summable.of_norm_bounded
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hlt))
    (norm_iteratedKernelIntegral_succ_le_pow μ hQ)

/-- Whenever `‖Q‖ * (μ Set.univ).toReal < 1`, the iterated-kernel integral series converges. -/
theorem isConvergentSeries_of_norm_mul_measure_lt_one {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p)
    (hlt : ‖Q‖ * (μ Set.univ).toReal < 1) :
    IsConvergentSeries (contMapNullSeqFamily T)
      (fun n ↦ iteratedKernelIntegral μ Q (n + 1)) := by
  refine isConvergentSeries_of_norm_kernelOp_one_lt_one μ hQ ?_
  have hnorm1 : ‖(1 : C(T, ℝ))‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
  calc ‖kernelOp μ Q 1‖
      ≤ ‖Q‖ * (μ Set.univ).toReal * ‖(1 : C(T, ℝ))‖ := norm_kernelOp_le μ Q 1
    _ ≤ ‖Q‖ * (μ Set.univ).toReal * 1 := mul_le_mul_of_nonneg_left hnorm1 (by positivity)
    _ < 1 := by linarith

end NonemptyDomain

end KernelContractionCriteria

/-! ### Nonlinear and linear Fredholm integral operators and existence-uniqueness theorems -/

section FredholmOperator

/-- The continuous two-variable integrand `(t, s) ↦ g (t, s, x s)` in `C(T × T, X)`. -/
def fredholmIntegrand {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    (g : C(T × T × X, X)) (x : C(T, X)) : C(T × T, X) where
  toFun p := g (p.1, p.2, x p.2)
  continuous_toFun := g.continuous.comp
    (continuous_fst.prodMk (continuous_snd.prodMk (x.continuous.comp continuous_snd)))

theorem fredholmIntegrand_def {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    (g : C(T × T × X, X)) (x : C(T, X)) :
    fredholmIntegrand g x = ⟨fun p ↦ g (p.1, p.2, x p.2), g.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk (x.continuous.comp continuous_snd)))⟩ := by rfl

@[simp, grind =]
theorem fredholmIntegrand_apply {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    (g : C(T × T × X, X)) (x : C(T, X)) (p : T × T) :
    fredholmIntegrand g x p = g (p.1, p.2, x p.2) := by rfl

/-- Pointwise and `C(T, X)`-level Lipschitz-in-`X` kernel inequalities are equivalent. -/
theorem fredholm_lipschitz_contMap_iff_pointwise {T X : Type*} [TopologicalSpace T] [MetricSpace X]
    (g : C(T × T × X, X)) (Q : C(T × T, ℝ)) :
    (∀ (x y : C(T, X)) (t s : T),
        dist (g (t, s, x s)) (g (t, s, y s)) ≤ Q (t, s) * dist (x s) (y s)) ↔
      (∀ (t s : T) (u v : X), dist (g (t, s, u)) (g (t, s, v)) ≤ Q (t, s) * dist u v) :=
  ⟨fun h t s u v ↦ h (ContinuousMap.const T u) (ContinuousMap.const T v) t s,
    fun h x y t s ↦ h t s (x s) (y s)⟩

section OperatorAndInequality

variable {T : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
variable (μ : Measure T) [IsFiniteMeasure μ]

section LSpaceTarget

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [AddCommMonoid X] [SMul ℝ X] [IsLSpace X]

/-- The nonlinear Fredholm integral operator `(A x)(t) = f(t) + ∫_T g(t, s, x(s)) dμ(s)`. -/
noncomputable def fredholmOp (f : C(T, X)) (g : C(T × T × X, X)) (x : C(T, X)) : C(T, X) :=
  f + parametricLSpaceIntegral μ (fredholmIntegrand g x)

theorem fredholmOp_def (f : C(T, X)) (g : C(T × T × X, X)) (x : C(T, X)) :
    fredholmOp μ f g x = f + parametricLSpaceIntegral μ (fredholmIntegrand g x) := by rfl

@[simp, grind =]
theorem fredholmOp_apply (f : C(T, X)) (g : C(T × T × X, X)) (x : C(T, X)) (t : T) :
    fredholmOp μ f g x t = f t + lspaceIntegral μ ⟨fun s ↦ g (t, s, x s),
      g.continuous.comp (continuous_const.prodMk (continuous_id.prodMk x.continuous))⟩ := by rfl

/-- Predicate stating that `x : C(T, X)` solves `x(t) = f(t) + ∫_T g(t, s, x(s)) dμ(s)`. -/
def IsFredholmSolution (f : C(T, X)) (g : C(T × T × X, X)) (x : C(T, X)) : Prop :=
  ∀ t : T, x t = f t + lspaceIntegral μ ⟨fun s ↦ g (t, s, x s),
    g.continuous.comp (continuous_const.prodMk (continuous_id.prodMk x.continuous))⟩

theorem isFredholmSolution_def (f : C(T, X)) (g : C(T × T × X, X)) (x : C(T, X)) :
    IsFredholmSolution μ f g x ↔ ∀ t : T, x t = f t + lspaceIntegral μ ⟨fun s ↦ g (t, s, x s),
      g.continuous.comp (continuous_const.prodMk (continuous_id.prodMk x.continuous))⟩ := by rfl

@[simp, grind =]
theorem isFredholmSolution_iff_isFixedPt (f : C(T, X)) (g : C(T × T × X, X)) (x : C(T, X)) :
    IsFredholmSolution μ f g x ↔ Function.IsFixedPt (fredholmOp μ f g) x :=
  ⟨fun h ↦ ContinuousMap.ext fun t ↦ (h t).symm, fun h t ↦ (DFunLike.congr_fun h t).symm⟩

/-- Fundamental `C(T, ℝ)`-metric contraction inequality for the nonlinear Fredholm operator. -/
theorem contMapMMetric_dist_fredholmOp_le (f : C(T, X)) {g : C(T × T × X, X)} {Q : C(T × T, ℝ)}
    (hg : ∀ (x y : C(T, X)) (t s : T),
      dist (g (t, s, x s)) (g (t, s, y s)) ≤ Q (t, s) * dist (x s) (y s)) (x y : C(T, X)) :
    (contMapMMetric T X).dist (fredholmOp μ f g x) (fredholmOp μ f g y) ≤
      kernelOp μ Q ((contMapMMetric T X).dist x y) := by
  rw [ContinuousMap.le_def]; intro t
  rw [contMapMMetric_dist_apply, kernelOp_apply, fredholmOp_def, fredholmOp_def,
    ContinuousMap.add_apply, ContinuousMap.add_apply]
  have hint_lhs : Integrable (fun s : T ↦ dist (g (t, s, x s)) (g (t, s, y s))) μ :=
    ((g.continuous.comp (continuous_const.prodMk (continuous_id.prodMk x.continuous))).dist
      (g.continuous.comp (continuous_const.prodMk (continuous_id.prodMk y.continuous)))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun s : T ↦ Q (t, s) * dist (x s) (y s)) μ :=
    ((Q.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (x.continuous.dist y.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc dist (f t + parametricLSpaceIntegral μ (fredholmIntegrand g x) t)
          (f t + parametricLSpaceIntegral μ (fredholmIntegrand g y) t)
      ≤ dist (parametricLSpaceIntegral μ (fredholmIntegrand g x) t)
          (parametricLSpaceIntegral μ (fredholmIntegrand g y) t) := IsLSpace.dist_add_left (f t) _ _
    _ ≤ ∫ s, dist (g (t, s, x s)) (g (t, s, y s)) ∂μ := by
        simpa only [fredholmIntegrand_apply] using
          dist_parametricLSpaceIntegral_apply_le μ (fredholmIntegrand g x) (fredholmIntegrand g y) t
    _ ≤ ∫ s, Q (t, s) * dist (x s) (y s) ∂μ := integral_mono hint_lhs hint_rhs (hg x y t)
    _ = ∫ s, Q (t, s) * ((contMapMMetric T X).dist x y) s ∂μ := by
        simp_rw [contMapMMetric_dist_apply]

end LSpaceTarget

/-- On any real Banach space `E`, `fredholmOp μ f g x t = f t + ∫ s, g (t, s, x s) ∂μ`. -/
theorem fredholmOp_apply_bochner {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : C(T, E)) (g : C(T × T × E, E)) (x : C(T, E)) (t : T) :
    fredholmOp μ f g x t = f t + ∫ s, g (t, s, x s) ∂μ := by
  rw [fredholmOp_apply, lspaceIntegral_eq_bochner]; rfl

/-- Banach-space equivalence `IsFredholmSolution μ f g x ↔ ∀ t, x t = f t + ∫ s, g (t, s, x s) ∂μ`.
-/
theorem isFredholmSolution_bochner_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : C(T, E)) (g : C(T × T × E, E)) (x : C(T, E)) :
    IsFredholmSolution μ f g x ↔ ∀ t : T, x t = f t + ∫ s, g (t, s, x s) ∂μ := by
  simp_rw [isFredholmSolution_iff_isFixedPt, Function.IsFixedPt, ContinuousMap.ext_iff,
    fredholmOp_apply_bochner, eq_comm]

end OperatorAndInequality

/-! ### Main Fredholm existence, uniqueness, Picard convergence, and linear kernel theorems -/

section FredholmMainTheorems

variable {T : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
  [MeasurableSpace T] [BorelSpace T]
variable (μ : Measure T) [IsFiniteMeasure μ]
variable {X : Type*} [MetricSpace X] [CompleteSpace X] [AddCommMonoid X] [SMul ℝ X] [IsLSpace X]

/-- Master reduction of the nonlinear $L$-space Fredholm equation to `IsContractionOp`. -/
theorem fredholm_of_isContractionOp (f : C(T, X)) {g : C(T × T × X, X)} {Q : C(T × T, ℝ)}
    (hcontr : IsContractionOp (contMapNullSeqFamily T) (kernelOp μ Q))
    (hg : ∀ (x y : C(T, X)) (t s : T),
      dist (g (t, s, x s)) (g (t, s, y s)) ≤ Q (t, s) * dist (x s) (y s)) :
    (∃! x : C(T, X), IsFredholmSolution μ f g x) ∧
      ∀ x : C(T, X), IsFredholmSolution μ f g x → ∀ x₀ : C(T, X),
        (contMapMMetric T X).toMDistance.ConvergesTo (contMapNullSeqFamily T)
            (fun n ↦ (fredholmOp μ f g)^[n] x₀) x ∧
          Tendsto (fun n ↦ (fredholmOp μ f g)^[n] x₀) atTop (𝓝 x) := by
  obtain ⟨⟨xbar, hfix, huniq⟩, hconv⟩ :=
    general_contraction_of_point (contMapMMetric_isFMSpace T X (contMapNullSeqFamily T))
      (contMapMMetric_isComplete T X) hcontr (contMapMMetric_dist_fredholmOp_le μ f hg)
      (0 : C(T, X))
  refine ⟨⟨xbar, (isFredholmSolution_iff_isFixedPt μ f g xbar).mpr hfix,
      fun y hy ↦ huniq y ((isFredholmSolution_iff_isFixedPt μ f g y).mp hy)⟩, fun y hy x₀ ↦ ?_⟩
  have hc := hconv y ((isFredholmSolution_iff_isFixedPt μ f g y).mp hy) x₀
  exact ⟨hc, contMapMMetric_convergesTo_iff.mp hc⟩

/-- Weighted-series Fredholm solvability theorem: unique continuous solution and Picard convergence
when `fun n ↦ (kernelOp μ Q)^[n + 1] w` converges for all `0 ≤ w`. -/
theorem fredholm_existsUnique_of_forall_isConvergentSeries (f : C(T, X)) {g : C(T × T × X, X)}
    {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p)
    (hg : ∀ (x y : C(T, X)) (t s : T),
      dist (g (t, s, x s)) (g (t, s, y s)) ≤ Q (t, s) * dist (x s) (y s))
    (hser : ∀ ⦃w : C(T, ℝ)⦄, 0 ≤ w →
      IsConvergentSeries (contMapNullSeqFamily T) (fun n ↦ (kernelOp μ Q)^[n + 1] w)) :
    (∃! x : C(T, X), IsFredholmSolution μ f g x) ∧
      ∀ x : C(T, X), IsFredholmSolution μ f g x → ∀ x₀ : C(T, X),
        (contMapMMetric T X).toMDistance.ConvergesTo (contMapNullSeqFamily T)
            (fun n ↦ (fredholmOp μ f g)^[n] x₀) x ∧
          Tendsto (fun n ↦ (fredholmOp μ f g)^[n] x₀) atTop (𝓝 x) :=
  fredholm_of_isContractionOp μ f
    (isContractionOp_kernelOp_of_forall_isConvergentSeries μ hQ hser) hg

/-- Headline nonlinear $L$-space Fredholm theorem under convergence of
`fun n ↦ iteratedKernelIntegral μ Q (n + 1)`. -/
theorem fredholm_existsUnique (f : C(T, X)) {g : C(T × T × X, X)} {Q : C(T × T, ℝ)}
    (hQ : ∀ p, 0 ≤ Q p)
    (hg : ∀ (x y : C(T, X)) (t s : T),
      dist (g (t, s, x s)) (g (t, s, y s)) ≤ Q (t, s) * dist (x s) (y s))
    (hser : IsConvergentSeries (contMapNullSeqFamily T)
      (fun n ↦ iteratedKernelIntegral μ Q (n + 1))) :
    ∃! x : C(T, X), IsFredholmSolution μ f g x :=
  (fredholm_of_isContractionOp μ f
    (isContractionOp_kernelOp_of_iteratedKernelIntegral μ hQ hser) hg).1

/-- Combined existence, global uniqueness, and uniform Picard convergence under convergence of
`fun n ↦ iteratedKernelIntegral μ Q (n + 1)`. -/
theorem fredholm_existsUnique_and_picard (f : C(T, X)) {g : C(T × T × X, X)} {Q : C(T × T, ℝ)}
    (hQ : ∀ p, 0 ≤ Q p)
    (hg : ∀ (x y : C(T, X)) (t s : T),
      dist (g (t, s, x s)) (g (t, s, y s)) ≤ Q (t, s) * dist (x s) (y s))
    (hser : IsConvergentSeries (contMapNullSeqFamily T)
      (fun n ↦ iteratedKernelIntegral μ Q (n + 1))) :
    (∃! x : C(T, X), IsFredholmSolution μ f g x) ∧
      ∀ x : C(T, X), IsFredholmSolution μ f g x → ∀ x₀ : C(T, X),
        (contMapMMetric T X).toMDistance.ConvergesTo (contMapNullSeqFamily T)
            (fun n ↦ (fredholmOp μ f g)^[n] x₀) x ∧
          Tendsto (fun n ↦ (fredholmOp μ f g)^[n] x₀) atTop (𝓝 x) :=
  fredholm_of_isContractionOp μ f
    (isContractionOp_kernelOp_of_iteratedKernelIntegral μ hQ hser) hg

/-- Pointwise-Lipschitz and Banach `Summable` formulation of the nonlinear Fredholm theorem. -/
theorem fredholm_existsUnique_of_summable (f : C(T, X)) {g : C(T × T × X, X)} {Q : C(T × T, ℝ)}
    (hQ : ∀ p, 0 ≤ Q p)
    (hg : ∀ (t s : T) (u v : X), dist (g (t, s, u)) (g (t, s, v)) ≤ Q (t, s) * dist u v)
    (hsum : Summable (fun n ↦ iteratedKernelIntegral μ Q (n + 1))) :
    ∃! x : C(T, X), IsFredholmSolution μ f g x :=
  fredholm_existsUnique μ f hQ ((fredholm_lipschitz_contMap_iff_pointwise g Q).mpr hg)
    ((isConvergentSeries_contMapNullSeqFamily_iff_summable
      fun n ↦ iteratedKernelIntegral_nonneg μ hQ (n + 1)).mpr hsum)

/-- Single-step contraction special case `‖kernelOp μ Q 1‖ < 1` for the nonlinear Fredholm equation.
-/
theorem fredholm_existsUnique_of_norm_kernelOp_one_lt_one (f : C(T, X)) {g : C(T × T × X, X)}
    {Q : C(T × T, ℝ)} (hQ : ∀ p, 0 ≤ Q p)
    (hg : ∀ (t s : T) (u v : X), dist (g (t, s, u)) (g (t, s, v)) ≤ Q (t, s) * dist u v)
    (hlt : ‖kernelOp μ Q 1‖ < 1) :
    ∃! x : C(T, X), IsFredholmSolution μ f g x :=
  fredholm_existsUnique μ f hQ ((fredholm_lipschitz_contMap_iff_pointwise g Q).mpr hg)
    (isConvergentSeries_of_norm_kernelOp_one_lt_one μ hQ hlt)

end FredholmMainTheorems

section LinearFredholm

/-- Linear Fredholm integrand `(t, s, u) ↦ K (t, s) • u` in `C(T × T × X, X)`. -/
def linearFredholmKernel {T X : Type*} [TopologicalSpace T] [MetricSpace X]
    [AddCommMonoid X] [SMul ℝ X] [IsLSpace X] (K : C(T × T, ℝ)) : C(T × T × X, X) where
  toFun p := K (p.1, p.2.1) • p.2.2
  continuous_toFun := (K.continuous.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).smul
    (continuous_snd.comp continuous_snd)

theorem linearFredholmKernel_def {T X : Type*} [TopologicalSpace T] [MetricSpace X]
    [AddCommMonoid X] [SMul ℝ X] [IsLSpace X] (K : C(T × T, ℝ)) :
    linearFredholmKernel (X := X) K = ⟨fun p ↦ K (p.1, p.2.1) • p.2.2,
      (K.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).smul
        (continuous_snd.comp continuous_snd)⟩ := by rfl

@[simp, grind =]
theorem linearFredholmKernel_apply {T X : Type*} [TopologicalSpace T] [MetricSpace X]
    [AddCommMonoid X] [SMul ℝ X] [IsLSpace X] (K : C(T × T, ℝ)) (t s : T) (u : X) :
    linearFredholmKernel K (t, s, u) = K (t, s) • u := by rfl

/-- Exact distance homogeneity `dist (K (t, s) • u) (K (t, s) • v) = K (t, s) * dist u v`. -/
theorem dist_linearFredholmKernel {T X : Type*} [TopologicalSpace T] [MetricSpace X]
    [AddCommMonoid X] [SMul ℝ X] [IsLSpace X] {K : C(T × T, ℝ)} (hK : ∀ p, 0 ≤ K p)
    (t s : T) (u v : X) :
    dist (linearFredholmKernel K (t, s, u)) (linearFredholmKernel K (t, s, v)) =
      K (t, s) * dist u v := by
  rw [linearFredholmKernel_apply, linearFredholmKernel_apply, IsLSpace.dist_smul,
    abs_of_nonneg (hK (t, s))]

/-- Unique solvability and uniform Picard convergence for the linear $L$-space Fredholm equation
`x(t) = f(t) + ∫_T K(t, s) • x(s) dμ(s)` with non-negative kernel `K`. -/
theorem linearFredholm_existsUnique {T : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
    [MeasurableSpace T] [BorelSpace T] (μ : Measure T) [IsFiniteMeasure μ]
    {X : Type*} [MetricSpace X] [CompleteSpace X] [AddCommMonoid X] [SMul ℝ X] [IsLSpace X]
    (f : C(T, X)) {K : C(T × T, ℝ)} (hK : ∀ p, 0 ≤ K p)
    (hser : IsConvergentSeries (contMapNullSeqFamily T)
      (fun n ↦ iteratedKernelIntegral μ K (n + 1))) :
    (∃! x : C(T, X), IsFredholmSolution μ f (linearFredholmKernel K) x) ∧
      ∀ x : C(T, X), IsFredholmSolution μ f (linearFredholmKernel K) x → ∀ x₀ : C(T, X),
        (contMapMMetric T X).toMDistance.ConvergesTo (contMapNullSeqFamily T)
            (fun n ↦ (fredholmOp μ f (linearFredholmKernel K))^[n] x₀) x ∧
          Tendsto (fun n ↦ (fredholmOp μ f (linearFredholmKernel K))^[n] x₀) atTop (𝓝 x) :=
  fredholm_existsUnique_and_picard μ f hK
    (fun x y t s ↦ (dist_linearFredholmKernel hK t s (x s) (y s)).le) hser

end LinearFredholm

end FredholmOperator

/-! ### Concrete intended-domain witnesses on `Set.Icc (0 : ℝ) 1` and `NonemptyInterval ℝ` -/

section ConcreteIntervalWitnesses

private abbrev UnitIcc : Type := Set.Icc (0 : ℝ) 1

private lemma integral_unitIcc_eq_intervalIntegral (φ : ℝ → ℝ) :
    ∫ u : UnitIcc, φ u.1 ∂volume = ∫ x in (0 : ℝ)..1, φ x := by
  rw [unitInterval.volume_def, integral_subtype_comap measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

private lemma integral_unitIcc_one_sub : ∫ s : UnitIcc, (1 - s.1) ∂volume = 1 / 2 := by
  rw [integral_unitIcc_eq_intervalIntegral (fun x ↦ 1 - x),
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]; norm_num

private lemma integral_unitIcc_id_add (a : ℝ) : ∫ s : UnitIcc, (a + s.1) ∂volume = a + 1 / 2 := by
  rw [integral_unitIcc_eq_intervalIntegral (fun x ↦ a + x),
    intervalIntegral.integral_add intervalIntegrable_const (continuous_id'.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]; ring

private lemma integral_unitIcc_mul_one_sub : ∫ u : UnitIcc, (u.1 - u.1 ^ 2) ∂volume = 1 / 6 := by
  rw [integral_unitIcc_eq_intervalIntegral (fun x ↦ x - x ^ 2),
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable 0 1)
      ((continuous_pow 2).intervalIntegrable 0 1), integral_id, integral_pow]; norm_num

/-- Non-constant small continuous kernel `K(t, s) = (1 / 2) * (t + s)` on `[0, 1] × [0, 1]`. -/
noncomputable def benchmarkSmallKernel : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) where
  toFun p := (1 / 2 : ℝ) * (p.1.1 + p.2.1)
  continuous_toFun := continuous_const.mul ((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd))

@[simp, grind =]
theorem benchmarkSmallKernel_apply (t s : Set.Icc (0 : ℝ) 1) :
    benchmarkSmallKernel (t, s) = (1 / 2 : ℝ) * (t.1 + s.1) := by rfl

/-- `benchmarkSmallKernel` is non-negative on `[0, 1] × [0, 1]`. -/
theorem benchmarkSmallKernel_nonneg (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    0 ≤ benchmarkSmallKernel p := by
  have ht : 0 ≤ p.1.1 := p.1.2.1; have hs : 0 ≤ p.2.1 := p.2.2.1
  change 0 ≤ (1 / 2 : ℝ) * (p.1.1 + p.2.1); positivity

/-- The integral operator of `benchmarkSmallKernel` has `‖kernelOp volume K 1‖ = 3 / 4 < 1`. -/
theorem norm_kernelOp_benchmarkSmallKernel_one :
    ‖kernelOp volume benchmarkSmallKernel 1‖ = 3 / 4 := by
  have hval : ∀ t : Set.Icc (0 : ℝ) 1,
      kernelOp volume benchmarkSmallKernel 1 t = (1 / 2 : ℝ) * (t.1 + 1 / 2) := fun t ↦ by
    rw [kernelOp_apply]; simp only [ContinuousMap.one_apply, mul_one, benchmarkSmallKernel_apply]
    rw [integral_const_mul, integral_unitIcc_id_add]
  refine le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).mpr fun t ↦ ?_) ?_
  · rw [hval t, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.1])]; linarith [t.2.2]
  · let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    have h1 := (kernelOp volume benchmarkSmallKernel 1).norm_coe_le_norm t₁
    rw [hval t₁] at h1; norm_num [t₁] at h1; exact h1

/-- Non-constant continuous kernel `Q(t, s) = 3 * t * (1 - s)` on `[0, 1] × [0, 1]` with `‖Q‖ = 3`
and `‖kernelOp volume Q 1‖ = 3 / 2`, whose iterated-kernel series converges geometrically. -/
noncomputable def benchmarkLargeKernel : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) where
  toFun p := 3 * p.1.1 * (1 - p.2.1)
  continuous_toFun := (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd))

@[simp, grind =]
theorem benchmarkLargeKernel_apply (t s : Set.Icc (0 : ℝ) 1) :
    benchmarkLargeKernel (t, s) = 3 * t.1 * (1 - s.1) := by rfl

/-- `benchmarkLargeKernel` is non-negative everywhere on `[0, 1] × [0, 1]`. -/
theorem benchmarkLargeKernel_nonneg (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    0 ≤ benchmarkLargeKernel p := by
  have ht : 0 ≤ p.1.1 := p.1.2.1; have hs : 0 ≤ 1 - p.2.1 := sub_nonneg.mpr p.2.2.2
  change 0 ≤ 3 * p.1.1 * (1 - p.2.1); positivity

/-- The supremum norm of `benchmarkLargeKernel` on `[0, 1] × [0, 1]` is `3`. -/
theorem norm_benchmarkLargeKernel : ‖benchmarkLargeKernel‖ = 3 := by
  refine le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).mpr fun p ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (benchmarkLargeKernel_nonneg p)]
    change 3 * p.1.1 * (1 - p.2.1) ≤ 3; nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]
  · let p₀ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 := (⟨1, by norm_num⟩, ⟨0, by norm_num⟩)
    have hp := benchmarkLargeKernel.norm_coe_le_norm p₀; norm_num [p₀] at hp; exact hp

/-- `‖kernelOp volume benchmarkLargeKernel 1‖ = 3 / 2 > 1` on `C([0, 1], ℝ)`. -/
theorem norm_kernelOp_benchmarkLargeKernel_one :
    ‖kernelOp volume benchmarkLargeKernel 1‖ = 3 / 2 := by
  have hval : ∀ t : Set.Icc (0 : ℝ) 1,
      kernelOp volume benchmarkLargeKernel 1 t = (3 / 2 : ℝ) * t.1 := fun t ↦ by
    rw [kernelOp_apply]; simp only [ContinuousMap.one_apply, mul_one, benchmarkLargeKernel_apply]
    rw [integral_const_mul, integral_unitIcc_one_sub]; ring
  refine le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).mpr fun t ↦ ?_) ?_
  · rw [hval t, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.1])]; linarith [t.2.2]
  · let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
    have h1 := (kernelOp volume benchmarkLargeKernel 1).norm_coe_le_norm t₁
    rw [hval t₁] at h1; norm_num [t₁] at h1; exact h1

/-- Exact closed-form formula `Q_{m + 1}(t, s) = 3 * (1 / 2) ^ m * t * (1 - s)`. -/
theorem iteratedKernel_benchmarkLargeKernel :
    ∀ (m : ℕ) (t s : Set.Icc (0 : ℝ) 1),
      iteratedKernel volume benchmarkLargeKernel (m + 1) (t, s) =
        3 * (1 / 2 : ℝ) ^ m * t.1 * (1 - s.1)
  | 0, _, _ => by simp
  | m + 1, t, s => by
      rw [iteratedKernel_add_two, compKernel_apply]
      have hcongr : (fun u : Set.Icc (0 : ℝ) 1 ↦
          iteratedKernel volume benchmarkLargeKernel (m + 1) (t, u) * benchmarkLargeKernel (u, s)) =
          fun u ↦ (9 * (1 / 2 : ℝ) ^ m * t.1 * (1 - s.1)) * (u.1 - u.1 ^ 2) := by
        ext u; rw [iteratedKernel_benchmarkLargeKernel m t u, benchmarkLargeKernel_apply]; ring
      rw [hcongr, integral_const_mul, integral_unitIcc_mul_one_sub]; ring

/-- Closed-form formula `(3 / 2) * (1 / 2) ^ m * t` for `iteratedKernelIntegral`. -/
theorem iteratedKernelIntegral_benchmarkLargeKernel (m : ℕ) (t : Set.Icc (0 : ℝ) 1) :
    iteratedKernelIntegral volume benchmarkLargeKernel (m + 1) t =
      (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ m * t.1 := by
  rw [iteratedKernelIntegral_succ_apply]; simp_rw [iteratedKernel_benchmarkLargeKernel m t]
  rw [integral_const_mul, integral_unitIcc_one_sub]; ring

/-- Geometric series convergence of `iteratedKernelIntegral volume benchmarkLargeKernel (n + 1)`. -/
theorem isConvergentSeries_benchmarkLargeKernel :
    IsConvergentSeries (contMapNullSeqFamily (Set.Icc (0 : ℝ) 1))
      (fun n ↦ iteratedKernelIntegral volume benchmarkLargeKernel (n + 1)) := by
  rw [isConvergentSeries_contMapNullSeqFamily_iff_summable fun n ↦
    iteratedKernelIntegral_nonneg volume benchmarkLargeKernel_nonneg (n + 1)]
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).mul_left (3 / 2 : ℝ)) fun n ↦
      (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  rw [iteratedKernelIntegral_benchmarkLargeKernel n t, Real.norm_eq_abs,
    abs_of_nonneg (by have := t.2.1; positivity)]
  exact (mul_le_mul_of_nonneg_left t.2.2 (by positivity)).trans_eq (mul_one _)

/-- Non-degenerate continuous interval forcing function `t ↦ [0, 1 + t]`. -/
noncomputable def benchmarkIntervalForcing : C(Set.Icc (0 : ℝ) 1, NonemptyInterval ℝ) where
  toFun t := NonemptyInterval.unordered 0 (1 + t.1)
  continuous_toFun := NonemptyInterval.continuous_unordered.comp
    (continuous_const.prodMk (continuous_const.add continuous_subtype_val))

@[simp, grind =]
theorem benchmarkIntervalForcing_apply (t : Set.Icc (0 : ℝ) 1) :
    benchmarkIntervalForcing t = NonemptyInterval.unordered 0 (1 + t.1) := by rfl

/-- Nonlinear interval-valued integrand `(t, s, u) ↦ 3 * t * (1 - s) • [0, ‖u‖ / (1 + ‖u‖)]`. -/
noncomputable def benchmarkNonlinearIntegrand :
    C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 × NonemptyInterval ℝ, NonemptyInterval ℝ) where
  toFun p :=
    benchmarkLargeKernel (p.1, p.2.1) • NonemptyInterval.unordered 0 (‖p.2.2‖ / (1 + ‖p.2.2‖))
  continuous_toFun := by
    have hnorm : Continuous (fun p : UnitIcc × UnitIcc × NonemptyInterval ℝ ↦ ‖p.2.2‖) := by
      simp_rw [NonemptyInterval.norm_eq_dist_zero]
      exact (continuous_snd.comp continuous_snd).dist continuous_const
    have hfrac : Continuous (fun p :
        UnitIcc × UnitIcc × NonemptyInterval ℝ ↦ ‖p.2.2‖ / (1 + ‖p.2.2‖)) :=
      hnorm.div (continuous_const.add hnorm) fun p ↦ by
        linarith [NonemptyInterval.norm_nonneg p.2.2]
    exact (benchmarkLargeKernel.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).smul
      (NonemptyInterval.continuous_unordered.comp (continuous_const.prodMk hfrac))

@[simp, grind =]
theorem benchmarkNonlinearIntegrand_apply (t s : Set.Icc (0 : ℝ) 1) (u : NonemptyInterval ℝ) :
    benchmarkNonlinearIntegrand (t, s, u) =
      benchmarkLargeKernel (t, s) • NonemptyInterval.unordered 0 (‖u‖ / (1 + ‖u‖)) := by rfl

private lemma abs_frac_sub_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a / (1 + a) - b / (1 + b)| ≤ |a - b| := by
  have hpos : 0 < (1 + a) * (1 + b) := mul_pos (by linarith) (by linarith)
  have hident : a / (1 + a) - b / (1 + b) = (a - b) / ((1 + a) * (1 + b)) := by field_simp; ring
  rw [hident, abs_div, abs_of_pos hpos]; exact div_le_self (abs_nonneg _) (by nlinarith)

/-- Pointwise `benchmarkLargeKernel`-Lipschitz bound for `benchmarkNonlinearIntegrand`. -/
theorem dist_benchmarkNonlinearIntegrand_le (t s : Set.Icc (0 : ℝ) 1) (u v : NonemptyInterval ℝ) :
    dist (benchmarkNonlinearIntegrand (t, s, u)) (benchmarkNonlinearIntegrand (t, s, v)) ≤
      benchmarkLargeKernel (t, s) * dist u v := by
  rw [benchmarkNonlinearIntegrand_apply, benchmarkNonlinearIntegrand_apply,
    IsLSpace.dist_smul, abs_of_nonneg (benchmarkLargeKernel_nonneg (t, s))]
  refine mul_le_mul_of_nonneg_left ?_ (benchmarkLargeKernel_nonneg (t, s))
  calc dist (NonemptyInterval.unordered 0 (‖u‖ / (1 + ‖u‖)))
          (NonemptyInterval.unordered 0 (‖v‖ / (1 + ‖v‖)))
      ≤ max |0 - 0| |‖u‖ / (1 + ‖u‖) - ‖v‖ / (1 + ‖v‖)| :=
        NonemptyInterval.dist_unordered_le _ _ _ _
    _ = |‖u‖ / (1 + ‖u‖) - ‖v‖ / (1 + ‖v‖)| := by simp
    _ ≤ |‖u‖ - ‖v‖| := abs_frac_sub_le_of_nonneg u.norm_nonneg v.norm_nonneg
    _ ≤ dist u v := by
        rw [NonemptyInterval.norm_eq_dist_zero, NonemptyInterval.norm_eq_dist_zero]
        exact abs_dist_sub_le u v 0

private lemma forcing_add_fst_lt_snd (t : Set.Icc (0 : ℝ) 1) (z : NonemptyInterval ℝ) :
    (benchmarkIntervalForcing t + z).fst < (benchmarkIntervalForcing t + z).snd := by
  have ht : 0 ≤ 1 + t.1 := by linarith [t.2.1]
  rw [benchmarkIntervalForcing_apply, NonemptyInterval.unordered_of_le ht,
    NonemptyInterval.fst_add, NonemptyInterval.snd_add]
  change 0 + z.fst < (1 + t.1) + z.snd; linarith [t.2.1, z.fst_le_snd]

/-- Joint non-vacuity witness for the small-kernel linear $L$-space Fredholm equation. -/
theorem benchmarkSmallKernel_linear_interval_witness :
    ‖kernelOp volume benchmarkSmallKernel 1‖ < 1 ∧
      (∃ w : NonemptyInterval ℝ, w + (-1 : ℝ) • w ≠ 0) ∧
      (∃! x : C(Set.Icc (0 : ℝ) 1, NonemptyInterval ℝ), IsFredholmSolution volume
        benchmarkIntervalForcing (linearFredholmKernel benchmarkSmallKernel) x) ∧
      ∀ x, IsFredholmSolution volume benchmarkIntervalForcing
          (linearFredholmKernel benchmarkSmallKernel) x →
        (∀ t, (x t).fst < (x t).snd) ∧ ∀ x₀, Tendsto (fun n ↦ (fredholmOp volume
          benchmarkIntervalForcing (linearFredholmKernel benchmarkSmallKernel))^[n] x₀)
          atTop (𝓝 x) := by
  have hlt : ‖kernelOp volume benchmarkSmallKernel 1‖ < 1 := by
    rw [norm_kernelOp_benchmarkSmallKernel_one]; norm_num
  obtain ⟨heu, hpic⟩ := linearFredholm_existsUnique volume benchmarkIntervalForcing
    benchmarkSmallKernel_nonneg (isConvergentSeries_of_norm_kernelOp_one_lt_one volume
      benchmarkSmallKernel_nonneg hlt)
  exact ⟨hlt, exists_nonemptyInterval_add_neg_one_smul_ne_zero, heu,
    fun x hx ↦ ⟨fun t ↦ hx t ▸ forcing_add_fst_lt_snd t _, fun x₀ ↦ (hpic x hx x₀).2⟩⟩

/-- Joint non-vacuity and strict-generality witness for the linear $L$-space Fredholm equation on
`C([0, 1], NonemptyInterval ℝ)` with `benchmarkLargeKernel`. -/
theorem benchmarkLargeKernel_linear_interval_witness :
    1 < ‖benchmarkLargeKernel‖ * ((volume : Measure (Set.Icc (0 : ℝ) 1)) Set.univ).toReal ∧
      1 < ‖kernelOp volume benchmarkLargeKernel 1‖ ∧
      IsConvergentSeries (contMapNullSeqFamily (Set.Icc (0 : ℝ) 1))
        (fun n ↦ iteratedKernelIntegral volume benchmarkLargeKernel (n + 1)) ∧
      (∃! x : C(Set.Icc (0 : ℝ) 1, NonemptyInterval ℝ),
        IsFredholmSolution volume benchmarkIntervalForcing
          (linearFredholmKernel benchmarkLargeKernel) x) ∧
      ∀ x, IsFredholmSolution volume benchmarkIntervalForcing
          (linearFredholmKernel benchmarkLargeKernel) x →
        (∀ t, (x t).fst < (x t).snd) ∧ ∀ x₀,
          Tendsto (fun n ↦ (fredholmOp volume benchmarkIntervalForcing
            (linearFredholmKernel benchmarkLargeKernel))^[n] x₀) atTop (𝓝 x) := by
  obtain ⟨heu, hpic⟩ := linearFredholm_existsUnique volume benchmarkIntervalForcing
    benchmarkLargeKernel_nonneg isConvergentSeries_benchmarkLargeKernel
  exact ⟨by simp [norm_benchmarkLargeKernel],
    by rw [norm_kernelOp_benchmarkLargeKernel_one]; norm_num,
    isConvergentSeries_benchmarkLargeKernel, heu,
    fun x hx ↦ ⟨fun t ↦ hx t ▸ forcing_add_fst_lt_snd t _, fun x₀ ↦ (hpic x hx x₀).2⟩⟩

/-- Joint non-vacuity and strict-generality witness for the nonlinear $L$-space Fredholm equation
`x(t) = [0, 1 + t] + ∫_0^1 3 t (1 - s) • [0, ‖x(s)‖ / (1 + ‖x(s)‖)] ds`. -/
theorem benchmarkLargeKernel_nonlinear_interval_witness :
    1 < ‖kernelOp volume benchmarkLargeKernel 1‖ ∧
      (∃! x : C(Set.Icc (0 : ℝ) 1, NonemptyInterval ℝ),
        IsFredholmSolution volume benchmarkIntervalForcing benchmarkNonlinearIntegrand x) ∧
      ∀ x, IsFredholmSolution volume benchmarkIntervalForcing benchmarkNonlinearIntegrand x →
        (∀ t, (x t).fst < (x t).snd) ∧ ∀ x₀,
          Tendsto (fun n ↦ (fredholmOp volume benchmarkIntervalForcing
            benchmarkNonlinearIntegrand)^[n] x₀) atTop (𝓝 x) := by
  obtain ⟨heu, hpic⟩ := fredholm_existsUnique_and_picard volume benchmarkIntervalForcing
    benchmarkLargeKernel_nonneg (fun x y t s ↦ dist_benchmarkNonlinearIntegrand_le t s (x s) (y s))
    isConvergentSeries_benchmarkLargeKernel
  exact ⟨by rw [norm_kernelOp_benchmarkLargeKernel_one]; norm_num, heu,
    fun x hx ↦ ⟨fun t ↦ hx t ▸ forcing_add_fst_lt_snd t _, fun x₀ ↦ (hpic x hx x₀).2⟩⟩

end ConcreteIntervalWitnesses

end Papers.arxiv_2103_13914
