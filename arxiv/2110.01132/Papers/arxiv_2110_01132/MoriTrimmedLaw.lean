module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Krishna B. Athreya,
   "Extrema of Luroth Digits and a zeta function limit relation", arXiv:2110.01132,
   https://arxiv.org/abs/2110.01132. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Independence.HoffmannJorgensen
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Mori's Lightly Trimmed Strong Law of Large Numbers

This module formalizes Mori's (1977) lightly trimmed strong law of large numbers when the single
largest term is removed from partial sums of nonnegative i.i.d. random variables (`r = 1`),
together with truncated and conditional centering variants and a one-dimensional monotone
change-of-variables integrability criterion for the Mori tail integral.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
without additional axioms or `megatheorem` declarations, building on Hoffmann–Jørgensen's tail
inequality, Kolmogorov's maximal inequality, layer-cake representation, and the Borel–Cantelli
lemma.

## Main declarations

* `Papers.arxiv_2110_01132.partialSumReal`, `Papers.arxiv_2110_01132.partialMaxReal`:
  real-valued partial sums and sample maxima over initial prefixes.
* `Papers.arxiv_2110_01132.moriTruncMean`, `Papers.arxiv_2110_01132.moriTruncMeanLt`,
  `Papers.arxiv_2110_01132.moriCondMean`: Mori's truncated and conditional centering sequences.
* `Papers.arxiv_2110_01132.tendsto_trimmedSum_sub_moriTruncMean_ae`,
  `Papers.arxiv_2110_01132.tendsto_trimmedSum_sub_moriTruncMeanLt_ae`,
  `Papers.arxiv_2110_01132.tendsto_trimmedSum_sub_moriCondMean_ae`: almost-sure convergence
  of the single-maximum trimmed sum centered by Mori's truncated or conditional expectation.
* `Papers.arxiv_2110_01132.integrableOn_mori_of_deriv_changeOfVars`: change-of-variables
  criterion reducing the Mori tail integrability condition to a weighted derivative integral.
-/

public section

namespace Papers.arxiv_2110_01132

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

noncomputable section

section Definitions

/-- Real-valued partial sum `∑ i ∈ Finset.range n, X i ω` of the first `n` random variables. -/
def partialSumReal {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, X i ω

/-- Definitional unfolding of `partialSumReal`. -/
theorem partialSumReal_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) :
    partialSumReal X n = fun ω ↦ ∑ i ∈ Finset.range n, X i ω := by rfl

/-- Pointwise evaluation of `partialSumReal`. -/
@[simp, grind =]
theorem partialSumReal_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    partialSumReal X n ω = ∑ i ∈ Finset.range n, X i ω := by rfl

/-- Compatibility of `partialSumReal` with `ℕ`-valued random variables cast to `ℝ`. -/
theorem partialSumReal_natCast {Ω : Type*} (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    partialSumReal (fun i ω' ↦ (Z i ω' : ℝ)) n ω =
      ((∑ i ∈ Finset.range n, Z i ω : ℕ) : ℝ) := by
  simp [partialSumReal_apply]

/-- Sample maximum of the first `n` values `X 0 ω, ..., X (n - 1) ω`, returning `0` when
`n = 0`. -/
def partialMaxReal {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if h : 0 < n then (Finset.range n).sup' ⟨0, Finset.mem_range.mpr h⟩ (fun i ↦ X i ω) else 0

/-- Definitional unfolding of `partialMaxReal`. -/
theorem partialMaxReal_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) :
    partialMaxReal X n = fun ω ↦
      if h : 0 < n then
        (Finset.range n).sup' ⟨0, Finset.mem_range.mpr h⟩ (fun i ↦ X i ω)
      else 0 := by rfl

/-- For `n = 0`, `partialMaxReal` vanishes identically. -/
@[simp, grind =]
theorem partialMaxReal_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    partialMaxReal X 0 ω = 0 := by rw [partialMaxReal_def]; simp

/-- For positive `n`, `partialMaxReal` equals the `Finset.sup'` over `Finset.range n`. -/
@[simp, grind =]
theorem partialMaxReal_pos_apply {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    partialMaxReal X n ω =
      (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn⟩ (fun i ↦ X i ω) := by
  rw [partialMaxReal_def]; simp [hn]

/-- Compatibility of `partialMaxReal` with `ℕ`-valued random variables cast to `ℝ`. -/
theorem partialMaxReal_natCast {Ω : Type*} (Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    partialMaxReal (fun i ω' ↦ (Z i ω' : ℝ)) n ω =
      (((Finset.range n).sup Z ω : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [partialMaxReal_pos_apply _ hn]
    have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
    have hsup : (Finset.range n).sup Z ω = (Finset.range n).sup' hne (fun i ↦ Z i ω) := by
      rw [Finset.sup'_eq_sup]; simp [Finset.sup_apply]
    rw [hsup]
    exact (Finset.apply_sup'_eq_sup'_comp hne _ (fun a b ↦ Nat.cast_max a b)).symm

/-- Mori's truncated centering sequence with non-strict cutoff `X 0 ω ≤ A (n : ℝ)`. -/
def moriTruncMean {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (A : ℝ → ℝ) (μ : Measure Ω)
    (n : ℕ) : ℝ :=
  ((n : ℝ) / A (n : ℝ)) * ∫ ω, (if X 0 ω ≤ A (n : ℝ) then X 0 ω else 0) ∂μ

/-- Definitional unfolding of `moriTruncMean`. -/
theorem moriTruncMean_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (A : ℝ → ℝ)
    (μ : Measure Ω) : moriTruncMean X A μ = fun n : ℕ ↦
      ((n : ℝ) / A (n : ℝ)) * ∫ ω, (if X 0 ω ≤ A (n : ℝ) then X 0 ω else 0) ∂μ := by rfl

/-- Evaluation of `moriTruncMean` at `n`. -/
@[simp, grind =]
theorem moriTruncMean_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (A : ℝ → ℝ)
    (μ : Measure Ω) (n : ℕ) : moriTruncMean X A μ n =
      ((n : ℝ) / A (n : ℝ)) * ∫ ω, (if X 0 ω ≤ A (n : ℝ) then X 0 ω else 0) ∂μ := by rfl

/-- Mori's truncated centering sequence with strict cutoff `X 0 ω < A (n : ℝ)`. -/
def moriTruncMeanLt {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (A : ℝ → ℝ) (μ : Measure Ω)
    (n : ℕ) : ℝ :=
  ((n : ℝ) / A (n : ℝ)) * ∫ ω, (if X 0 ω < A (n : ℝ) then X 0 ω else 0) ∂μ

/-- Definitional unfolding of `moriTruncMeanLt`. -/
theorem moriTruncMeanLt_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (A : ℝ → ℝ)
    (μ : Measure Ω) : moriTruncMeanLt X A μ = fun n : ℕ ↦
      ((n : ℝ) / A (n : ℝ)) * ∫ ω, (if X 0 ω < A (n : ℝ) then X 0 ω else 0) ∂μ := by rfl

/-- Evaluation of `moriTruncMeanLt` at `n`. -/
@[simp, grind =]
theorem moriTruncMeanLt_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (A : ℝ → ℝ)
    (μ : Measure Ω) (n : ℕ) : moriTruncMeanLt X A μ n =
      ((n : ℝ) / A (n : ℝ)) * ∫ ω, (if X 0 ω < A (n : ℝ) then X 0 ω else 0) ∂μ := by rfl

/-- Mori's conditional centering sequence `((n : ℝ) / A n) * 𝔼[X₀ | X₀ < A n]`. -/
def moriCondMean {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (A : ℝ → ℝ) (μ : Measure Ω)
    (n : ℕ) : ℝ :=
  ((n : ℝ) / A (n : ℝ)) *
    ((∫ ω, (if X 0 ω < A (n : ℝ) then X 0 ω else 0) ∂μ) /
      μ.real {ω | X 0 ω < A (n : ℝ)})

/-- Definitional unfolding of `moriCondMean`. -/
theorem moriCondMean_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (A : ℝ → ℝ)
    (μ : Measure Ω) : moriCondMean X A μ = fun n : ℕ ↦ ((n : ℝ) / A (n : ℝ)) *
      ((∫ ω, (if X 0 ω < A (n : ℝ) then X 0 ω else 0) ∂μ) /
        μ.real {ω | X 0 ω < A (n : ℝ)}) := by rfl

/-- Evaluation of `moriCondMean` at `n`. -/
@[simp, grind =]
theorem moriCondMean_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (A : ℝ → ℝ)
    (μ : Measure Ω) (n : ℕ) : moriCondMean X A μ n = ((n : ℝ) / A (n : ℝ)) *
      ((∫ ω, (if X 0 ω < A (n : ℝ) then X 0 ω else 0) ∂μ) /
        μ.real {ω | X 0 ω < A (n : ℝ)}) := by rfl

end Definitions

section ChangeOfVariables

private lemma measurable_tail_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X₀ : Ω → ℝ) : Measurable (fun t : ℝ ↦ μ.real {ω | t < X₀ ω}) := by
  have hant : Antitone (fun t : ℝ ↦ μ {ω | t < X₀ ω}) :=
    fun _ _ hab ↦ measure_mono fun _ hω ↦ lt_of_le_of_lt hab hω
  exact hant.measurable.ennreal_toReal

/-- Change-of-variables criterion for the Mori tail integral: if `B` is continuous and monotone on
`Set.Ici y₀` with `0 ≤ B y₀ ≤ x₀`, differentiable on `Set.Ioi y₀` with derivative `B'`, diverges
to `+∞`, satisfies `A (B x) = x` on `Set.Ioi y₀`, and `μ.real {ω | x < X₀ ω} ≤ g x` where
`x ↦ g x ^ 2 * (2 * B x * B' x)` is integrable on `Set.Ici y₀`, then
`t ↦ t * (μ.real {ω | A t < X₀ ω}) ^ 2` is integrable on `Set.Ici x₀`. -/
theorem integrableOn_mori_of_deriv_changeOfVars {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₀ : Ω → ℝ} {A B B' g : ℝ → ℝ} {x₀ y₀ : ℝ}
    (hB_nonneg : 0 ≤ B y₀) (hB_le : B y₀ ≤ x₀)
    (hB_cont : ContinuousOn B (Set.Ici y₀))
    (hB_deriv : ∀ x ∈ Set.Ioi y₀, HasDerivAt B (B' x) x)
    (hB_mono : MonotoneOn B (Set.Ici y₀))
    (hB_top : Filter.Tendsto B Filter.atTop Filter.atTop)
    (hAB : ∀ x ∈ Set.Ioi y₀, A (B x) = x)
    (hbound : ∀ x ∈ Set.Ioi y₀, μ.real {ω | x < X₀ ω} ≤ g x)
    (hg_int : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ g x ^ 2 * (2 * B x * B' x)) (Set.Ici y₀) volume) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t * (μ.real {ω | A t < X₀ ω}) ^ 2) (Set.Ici x₀) volume := by
  let s : Set ℝ := Set.Ioi y₀; have hs : MeasurableSet s := measurableSet_Ioi
  have hB_deriv' : ∀ x ∈ s, HasDerivWithinAt B (B' x) s x :=
    fun x hx ↦ (hB_deriv x hx).hasDerivWithinAt
  have hB_mono' : MonotoneOn B s := hB_mono.mono Set.Ioi_subset_Ici_self
  have hsub : Set.Ioi x₀ ⊆ B '' s := by
    intro t ht
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hB_top.eventually_ge_atTop (t + 1))
    let z : ℝ := max (y₀ + 1) R
    have hyz : y₀ ≤ z := le_trans (by linarith) (le_max_left _ _)
    obtain ⟨x, hxIcc, hxB⟩ := intermediate_value_Icc hyz (hB_cont.mono Set.Icc_subset_Ici_self)
      ⟨(lt_of_le_of_lt hB_le ht).le, by linarith [hR z (le_max_right _ _)]⟩
    have hne : x ≠ y₀ := by intro hxy; rw [hxy] at hxB; linarith [Set.mem_Ioi.mp ht, hB_le]
    exact ⟨x, lt_of_le_of_ne hxIcc.1 hne.symm, hxB⟩
  let F : ℝ → ℝ := fun x ↦ (μ.real {ω | x < X₀ ω}) ^ 2 * (B x * B' x)
  let G : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (g x ^ 2 * (2 * B x * B' x))
  have hG_int : IntegrableOn G s volume :=
    (hg_int.mono_set Set.Ioi_subset_Ici_self).const_mul (1 / 2)
  have hF_meas : AEStronglyMeasurable F (volume.restrict s) := by
    have htail_meas : Measurable (fun x : ℝ ↦ (μ.real {ω | x < X₀ ω}) ^ 2) :=
      (measurable_tail_real μ X₀).pow_const 2
    have hB_meas : AEStronglyMeasurable B (volume.restrict s) :=
      (hB_cont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable hs
    have hB'_meas : AEStronglyMeasurable B' (volume.restrict s) := by
      let L : ℝ → (ℝ →L[ℝ] ℝ) := fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (B' x)
      have hL_ae : AEMeasurable L (volume.restrict s) :=
        aemeasurable_fderivWithin volume hs fun x hx ↦ (hB_deriv' x hx).hasFDerivWithinAt
      have heval : Continuous (fun f : ℝ →L[ℝ] ℝ ↦ f 1) :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous
      have hB'_eq : B' = (fun f : ℝ →L[ℝ] ℝ ↦ f 1) ∘ L := by ext x; simp [L]
      exact (hB'_eq ▸ heval.measurable.comp_aemeasurable hL_ae).aestronglyMeasurable
    exact htail_meas.aestronglyMeasurable.mul (hB_meas.mul hB'_meas)
  have hFG : ∀ᵐ x ∂(volume.restrict s), ‖F x‖ ≤ G x := by
    filter_upwards [ae_restrict_mem hs] with x hx
    have hBx_nn : 0 ≤ B x := le_trans hB_nonneg (hB_mono (Set.mem_Ici.mpr le_rfl) hx.le hx.le)
    have hB'x_nn : 0 ≤ B' x := by
      refine (hB_deriv' x hx).nonneg_of_monotoneOn ?_ hB_mono'
      rw [accPt_principal_iff_nhdsWithin]
      have hsub_nhds : (𝓝[Set.Ioo y₀ x] x).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsLT hx]; infer_instance
      exact hsub_nhds.mono (nhdsWithin_mono x fun y hy ↦ ⟨hy.1, ne_of_lt hy.2⟩)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hBx_nn hB'x_nn))]
    dsimp [F, G]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ measureReal_nonneg (hbound x hx) 2)
      (mul_nonneg hBx_nn hB'x_nn)).trans_eq (by ring)
  have hF_int : IntegrableOn F s volume := hG_int.mono' hF_meas hFG
  have hcomp_int : IntegrableOn
      (fun x ↦ B' x • (B x * (μ.real {ω | A (B x) < X₀ ω}) ^ 2)) s volume :=
    hF_int.congr_fun (fun x hx ↦ by dsimp [F]; rw [hAB x hx]; ring) hs
  have himg_int : IntegrableOn (fun t : ℝ ↦ t * (μ.real {ω | A t < X₀ ω}) ^ 2) (B '' s) volume :=
    (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hs hB_deriv' hB_mono' _).mpr
      hcomp_int
  rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact himg_int.mono_set hsub

end ChangeOfVariables

section MoriHelpers

private lemma ae_nonneg_all {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
    {X : ℕ → Ω → ℝ} (hIID : IsIIDSample X ν μ) (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ X 0 ω) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, 0 ≤ X k ω := by
  refine ae_all_iff.mpr fun k ↦ ?_
  rw [ae_iff]
  have hset : ∀ j : ℕ, {ω | ¬ 0 ≤ X j ω} = X j ⁻¹' Set.Iio 0 := fun j ↦ by ext ω; simp [not_le]
  rw [hset k, ← Measure.map_apply (hIID.measurable k) measurableSet_Iio, hIID.map_eq k,
    ← hIID.map_eq 0, Measure.map_apply (hIID.measurable 0) measurableSet_Iio, ← hset 0]
  exact ae_iff.mp hnonneg

private lemma measurable_trunc_le {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ}
    (hX : Measurable X) (M : ℝ) : Measurable (fun ω ↦ if X ω ≤ M then X ω else 0) :=
  hX.ite (hX measurableSet_Iic) measurable_const

private lemma memLp_trunc_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hnn : ∀ᵐ ω ∂μ, 0 ≤ X ω) {M : ℝ} (hM : 0 ≤ M) :
    MemLp (fun ω ↦ if X ω ≤ M then X ω else 0) 2 μ := by
  refine MemLp.of_bound (measurable_trunc_le hX M).aestronglyMeasurable M ?_
  filter_upwards [hnn] with ω hω
  split_ifs with hle <;> [rw [Real.norm_of_nonneg hω]; simp only [norm_zero]] <;> assumption

private lemma integrable_trunc_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hnn : ∀ᵐ ω ∂μ, 0 ≤ X ω) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (fun ω ↦ if X ω ≤ M then X ω else 0) μ :=
  (memLp_trunc_le hX hnn hM).integrable one_le_two

private lemma integral_comp_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} {X : ℕ → Ω → ℝ} (hIID : IsIIDSample X ν μ) {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (k : ℕ) : ∫ ω, ψ (X k ω) ∂μ = ∫ ω, ψ (X 0 ω) ∂μ := by
  have hk := integral_map (μ := μ) (hIID.measurable k).aemeasurable hψ.aestronglyMeasurable
  have h0 := integral_map (μ := μ) (hIID.measurable 0).aemeasurable hψ.aestronglyMeasurable
  rw [← hk, ← h0, hIID.map_eq k, hIID.map_eq 0]

private lemma intervalIntegrable_two_mul_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X₀ : Ω → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (2 * t) * μ.real {ω | t < X₀ ω}) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.of_bound
    ((measurable_const.mul measurable_id).mul (measurable_tail_real μ X₀)).aestronglyMeasurable
    (2 * b) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (by linarith [ha, ht.1]) measureReal_nonneg)]
  exact (mul_le_mul (by linarith [ht.2]) measureReal_le_one
    measureReal_nonneg (by linarith)).trans_eq (mul_one _)

private lemma ae_eventually_not_mem_of_summable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hsum : Summable (fun k ↦ μ.real (E k))) :
    ∀ᵐ ω ∂μ, ∃ K₀ : ℕ, ∀ k ≥ K₀, ω ∉ E k := by
  have hnull : μ (limsup E atTop) = 0 := measure_limsup_eq_zero_of_summable_measureReal hsum
  have hae : ∀ᵐ ω ∂μ, ω ∉ limsup E atTop := by rw [ae_iff]; simpa [Set.compl_ofPred] using hnull
  filter_upwards [hae] with ω hω
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.not_frequently] at hω
  exact Filter.eventually_atTop.mp hω

private lemma aemeasurable_tail_sq_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₀ : Ω → ℝ} {A : ℝ → ℝ} {x₀ ε : ℝ} (hε : 0 ≤ ε)
    (hA_mono : MonotoneOn A (Set.Ici x₀)) :
    AEStronglyMeasurable (fun t : ℝ ↦ t * (μ.real {ω | ε * A t < X₀ ω}) ^ 2)
      (volume.restrict (Set.Ici x₀)) := by
  let f : ℝ → ℝ := fun t ↦ t * (μ.real {ω | ε * A (max t x₀) < X₀ ω}) ^ 2
  have hant : Antitone (fun t : ℝ ↦ μ {ω | ε * A (max t x₀) < X₀ ω}) := fun a b hab ↦
    measure_mono fun ω hω ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hA_mono (le_max_right _ _) (le_max_right _ _) (max_le_max hab le_rfl)) hε) hω
  have hf_meas : Measurable f := measurable_id.mul ((hant.measurable.ennreal_toReal).pow_const 2)
  refine hf_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  dsimp [f]; rw [max_eq_left ht]

private lemma integrableOn_tail_sq_scaled {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X₀ : Ω → ℝ} {A : ℝ → ℝ} {x₀ α : ℝ} (hx₀ : 1 ≤ x₀)
    (hα : α ∈ Set.Ioo 0 2) (hA_pos : ∀ t ≥ x₀, 0 < A t) (hA_mono : MonotoneOn A (Set.Ici x₀))
    (hA_reg : MonotoneOn (fun t ↦ A t * t ^ (-(1 / α))) (Set.Ici x₀))
    (hJ2 : IntegrableOn (fun t : ℝ ↦ t * (μ.real {ω | A t < X₀ ω}) ^ 2) (Set.Ici x₀) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ ≥ x₀, IntegrableOn (fun t : ℝ ↦ t * (μ.real {ω | ε * A t < X₀ ω}) ^ 2)
      (Set.Ici T₀) volume := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨x₀, le_rfl, hJ2.mono' (aemeasurable_tail_sq_nonneg hε.le hA_mono) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht_nn : 0 ≤ t := le_trans (by linarith) ht
    have htail : μ.real {ω | ε * A t < X₀ ω} ≤ μ.real {ω | A t < X₀ ω} :=
      measureReal_mono (fun _ hω ↦ lt_of_le_of_lt (le_mul_of_one_le_left (hA_pos t ht).le hε1) hω)
        (measure_ne_top μ _)
    rw [Real.norm_of_nonneg (mul_nonneg ht_nn (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg htail 2) ht_nn
  · push Not at hε1
    let c : ℝ := ε ^ α
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hε α
    have hc_lt : c < 1 := Real.rpow_lt_one hε.le hε1 hα.1
    have hcpow : c ^ (1 / α) = ε := by
      dsimp [c]; rw [← Real.rpow_mul hε.le, mul_one_div_cancel hα.1.ne', Real.rpow_one]
    let T₀ : ℝ := x₀ / c
    have hT₀ : x₀ ≤ T₀ := le_div_self (by linarith) hc_pos hc_lt.le
    refine ⟨T₀, hT₀, ?_⟩
    have hcomp_int : IntegrableOn
        (fun t : ℝ ↦ t * (μ.real {ω | A (c * t) < X₀ ω}) ^ 2) (Set.Ici T₀) volume := by
      have himg : (fun t : ℝ ↦ c * t) '' Set.Ici T₀ = Set.Ici x₀ := by
        ext u; simp only [Set.mem_image, Set.mem_Ici]
        refine ⟨fun ⟨t, ht, htu⟩ ↦ htu ▸ (mul_div_cancel₀ x₀ hc_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left ht hc_pos.le), fun hu ↦ ⟨u / c, (le_div_iff₀ hc_pos).mpr
            (by dsimp [T₀]; rwa [div_mul_cancel₀ _ hc_pos.ne']), mul_div_cancel₀ u hc_pos.ne'⟩⟩
      have hJ2' : IntegrableOn (fun u : ℝ ↦ u * (μ.real {ω | A u < X₀ ω}) ^ 2)
          ((fun t : ℝ ↦ c * t) '' Set.Ici T₀) volume := by simpa [himg] using hJ2
      have hmul := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ici
        (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul c).hasDerivWithinAt)
        (fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left hab hc_pos.le) _).mp hJ2'
      refine IntegrableOn.congr_fun (hmul.const_mul (c⁻¹ ^ 2)) (fun t _ ↦ ?_) measurableSet_Ici
      dsimp only [smul_eq_mul]; field_simp [hc_pos.ne']
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t * (μ.real {ω | ε * A t < X₀ ω}) ^ 2)
        (volume.restrict (Set.Ici T₀)) :=
      (aemeasurable_tail_sq_nonneg hε.le hA_mono).mono_measure
        (Measure.restrict_mono (Set.Ici_subset_Ici.mpr hT₀) le_rfl)
    refine hcomp_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have hct_ge : x₀ ≤ c * t :=
      (mul_div_cancel₀ x₀ hc_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left ht hc_pos.le)
    have ht_ge : x₀ ≤ t := le_trans hT₀ ht
    have hct_pos : 0 < c * t := by linarith
    have ht_pos : 0 < t := by linarith
    have hreg := hA_reg hct_ge ht_ge (mul_le_of_le_one_left (by linarith) hc_lt.le)
    have hAct_le : A (c * t) ≤ ε * A t := by
      have h1 : A (c * t) * ((c * t) ^ (-(1 / α)) * (c * t) ^ (1 / α)) ≤
          A t * (t ^ (-(1 / α)) * (c * t) ^ (1 / α)) := by
        simpa [mul_assoc] using
          mul_le_mul_of_nonneg_right hreg (Real.rpow_pos_of_pos hct_pos _).le
      have hcan1 : (c * t) ^ (-(1 / α)) * (c * t) ^ (1 / α) = 1 := by
        rw [← Real.rpow_add hct_pos, neg_add_cancel, Real.rpow_zero]
      have hcan2 : t ^ (-(1 / α)) * (c * t) ^ (1 / α) = ε := by
        rw [Real.mul_rpow hc_pos.le ht_pos.le, mul_left_comm, ← Real.rpow_add ht_pos,
          neg_add_cancel, Real.rpow_zero, mul_one, hcpow]
      rw [hcan1, mul_one, hcan2] at h1; linarith
    have htail : μ.real {ω | ε * A t < X₀ ω} ≤ μ.real {ω | A (c * t) < X₀ ω} :=
      measureReal_mono (fun ω hω ↦ lt_of_le_of_lt hAct_le hω) (measure_ne_top μ _)
    rw [Real.norm_of_nonneg (mul_nonneg ht_pos.le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg htail 2) ht_pos.le

private lemma summable_dyadic_tail_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X₀ : Ω → ℝ} {A : ℝ → ℝ} {x₀ α : ℝ} (hx₀ : 1 ≤ x₀)
    (hα : α ∈ Set.Ioo 0 2) (hA_pos : ∀ t ≥ x₀, 0 < A t) (hA_mono : MonotoneOn A (Set.Ici x₀))
    (hA_reg : MonotoneOn (fun t ↦ A t * t ^ (-(1 / α))) (Set.Ici x₀))
    (hJ2 : IntegrableOn (fun t : ℝ ↦ t * (μ.real {ω | A t < X₀ ω}) ^ 2) (Set.Ici x₀) volume)
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun k : ℕ ↦ ((2 : ℝ) ^ k * μ.real {ω | ε * A ((2 : ℝ) ^ k) < X₀ ω}) ^ 2) := by
  obtain ⟨T₀, hT₀, hInt⟩ := integrableOn_tail_sq_scaled hx₀ hα hA_pos hA_mono hA_reg hJ2 hε
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_ge_atTop T₀)
  let F : ℝ → ℝ := fun t ↦ t * (μ.real {ω | ε * A t < X₀ ω}) ^ 2
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k)
  let p : ℕ → ℝ := fun k ↦ μ.real {ω | ε * A ((2 : ℝ) ^ k) < X₀ ω}
  have hI_sub : ∀ k, k₀ + 1 ≤ k → I k ⊆ Set.Ici T₀ := fun k hk t ht ↦
    le_trans (le_trans (hk₀ k₀ le_rfl) (pow_le_pow_right₀ one_le_two (by omega))) ht.1.le
  have hblock : ∀ k, k₀ + 1 ≤ k → ((2 : ℝ) ^ k * p k) ^ 2 ≤ 4 * ∫ t in I k, F t := by
    intro k hk
    have hpow_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hvol : volume.real (I k) = (2 : ℝ) ^ (k - 1) := by
      rw [Real.volume_real_Ioc_of_le (pow_le_pow_right₀ one_le_two (by omega))]; linarith
    have hF_low : ∀ t ∈ I k, ((2 : ℝ) ^ (k - 1)) * (p k) ^ 2 ≤ F t := by
      intro t ht
      have ht_ge : x₀ ≤ t := le_trans hT₀ (hI_sub k hk ht)
      have hA_le : ε * A t ≤ ε * A ((2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left (hA_mono ht_ge (le_trans ht_ge ht.2) ht.2) hε.le
      have hp_le : p k ≤ μ.real {ω | ε * A t < X₀ ω} :=
        measureReal_mono (fun ω hω ↦ lt_of_le_of_lt hA_le hω) (measure_ne_top μ _)
      exact mul_le_mul ht.1.le (pow_le_pow_left₀ measureReal_nonneg hp_le 2) (sq_nonneg _)
        (le_trans (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) ht.1.le)
    have hconst_le : ∫ _ in I k, ((2 : ℝ) ^ (k - 1)) * (p k) ^ 2 ≤ ∫ t in I k, F t :=
      setIntegral_mono_on (integrableOn_const (hs := by simp [I, Real.volume_Ioc]))
        (hInt.mono_set (hI_sub k hk)) measurableSet_Ioc hF_low
    rw [setIntegral_const, smul_eq_mul, hvol] at hconst_le
    exact (mul_le_mul_of_nonneg_left hconst_le (by norm_num)).trans_eq' (by rw [hpow_eq]; ring)
  let C₀ : ℝ := ∑ k ∈ Finset.range (k₀ + 1), ((2 : ℝ) ^ k * p k) ^ 2
  refine summable_of_sum_range_le (c := C₀ + 4 * ∫ t in Set.Ici T₀, F t)
    (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hsplit : ∑ k ∈ Finset.range N, ((2 : ℝ) ^ k * p k) ^ 2 ≤
      C₀ + ∑ k ∈ Finset.Ico (k₀ + 1) N, ((2 : ℝ) ^ k * p k) ^ 2 := by
    by_cases hN : N ≤ k₀ + 1
    · rw [Finset.Ico_eq_empty_of_le hN, Finset.sum_empty, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ ↦ sq_nonneg _
    · push Not at hN; rw [← Finset.sum_range_add_sum_Ico _ hN.le]
  refine hsplit.trans (add_le_add le_rfl ?_)
  calc ∑ k ∈ Finset.Ico (k₀ + 1) N, ((2 : ℝ) ^ k * p k) ^ 2
      ≤ ∑ k ∈ Finset.Ico (k₀ + 1) N, 4 * ∫ t in I k, F t :=
        Finset.sum_le_sum fun k hk ↦ hblock k (Finset.mem_Ico.mp hk).1
    _ = 4 * ∫ t in ⋃ k ∈ Finset.Ico (k₀ + 1) N, I k, F t := by
        rw [← Finset.mul_sum]; congr 1; symm
        refine integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc) ?_
          fun k hk ↦ hInt.mono_set (hI_sub k (Finset.mem_Ico.mp hk).1)
        intro j hj k hk hne
        simp only [Finset.coe_Ico, Set.mem_Ico] at hj hk
        rcases lt_or_gt_of_ne hne with hjk | hkj <;>
          refine Set.disjoint_left.mpr fun t htj htk ↦ ?_
        · linarith [htj.2, htk.1, show (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k - 1) from
            pow_le_pow_right₀ one_le_two (by omega)]
        · linarith [htk.2, htj.1, show (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (j - 1) from
            pow_le_pow_right₀ one_le_two (by omega)]
    _ ≤ 4 * ∫ t in Set.Ici T₀, F t := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hInt ?_ ?_) (by norm_num)
        · exact (ae_restrict_mem measurableSet_Ici).mono fun _ ht ↦
            mul_nonneg (le_trans (by linarith) ht) (sq_nonneg _)
        · refine Eventually.of_forall fun t ht ↦ ?_
          simp only [Set.mem_iUnion] at ht; obtain ⟨k, hk, htk⟩ := ht
          exact hI_sub k (Finset.mem_Ico.mp hk).1 htk

private lemma tendsto_dyadic_mul_tail_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X₀ : Ω → ℝ} {A : ℝ → ℝ} {x₀ α : ℝ} (hx₀ : 1 ≤ x₀)
    (hα : α ∈ Set.Ioo 0 2) (hA_pos : ∀ t ≥ x₀, 0 < A t) (hA_mono : MonotoneOn A (Set.Ici x₀))
    (hA_reg : MonotoneOn (fun t ↦ A t * t ^ (-(1 / α))) (Set.Ici x₀))
    (hJ2 : IntegrableOn (fun t : ℝ ↦ t * (μ.real {ω | A t < X₀ ω}) ^ 2) (Set.Ici x₀) volume)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * μ.real {ω | ε * A ((2 : ℝ) ^ k) < X₀ ω}) atTop (𝓝 0) := by
  have hsq_tend : Tendsto
      (fun k : ℕ ↦ ((2 : ℝ) ^ k * μ.real {ω | ε * A ((2 : ℝ) ^ k) < X₀ ω}) ^ 2) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact (summable_dyadic_tail_sq hx₀ hα hA_pos hA_mono hA_reg hJ2 hε).tendsto_cofinite_zero
  rw [Metric.tendsto_atTop] at hsq_tend ⊢
  intro δ hδ; obtain ⟨N, hN⟩ := hsq_tend (δ ^ 2) (sq_pos_of_pos hδ)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_sq := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk_sq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
  nlinarith

private lemma tendsto_nat_mul_tail_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X₀ : Ω → ℝ} {A : ℝ → ℝ} {x₀ α : ℝ} (hx₀ : 1 ≤ x₀)
    (hα : α ∈ Set.Ioo 0 2) (hA_pos : ∀ t ≥ x₀, 0 < A t) (hA_mono : MonotoneOn A (Set.Ici x₀))
    (hA_reg : MonotoneOn (fun t ↦ A t * t ^ (-(1 / α))) (Set.Ici x₀))
    (hJ2 : IntegrableOn (fun t : ℝ ↦ t * (μ.real {ω | A t < X₀ ω}) ^ 2) (Set.Ici x₀) volume)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real {ω | ε * A (n : ℝ) < X₀ ω}) atTop (𝓝 0) := by
  have hdy := tendsto_dyadic_mul_tail_zero hx₀ hα hA_pos hA_mono hA_reg hJ2 hε
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_ge_atTop x₀)
  rw [Metric.tendsto_atTop] at hdy ⊢
  intro δ hδ; obtain ⟨K₁, hK₁⟩ := hdy (δ / 2) (half_pos hδ)
  refine ⟨2 ^ max k₀ K₁, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos two_pos) hn
  let k := Nat.log 2 n
  have hk_ge : max k₀ K₁ ≤ k := Nat.le_log_of_pow_le one_lt_two hn
  have h2k_le_nR : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne'
  have hx₀_2k : x₀ ≤ (2 : ℝ) ^ k :=
    le_trans (hk₀ k₀ le_rfl) (pow_le_pow_right₀ one_le_two (le_trans (le_max_left _ _) hk_ge))
  have hn_le_2k1 : (n : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le
    simpa [pow_succ'] using this
  have htail_le : μ.real {ω | ε * A (n : ℝ) < X₀ ω} ≤ μ.real {ω | ε * A ((2 : ℝ) ^ k) < X₀ ω} :=
    measureReal_mono (fun _ hω ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hA_mono hx₀_2k (le_trans hx₀_2k h2k_le_nR) h2k_le_nR) hε.le) hω) (measure_ne_top μ _)
  have hk_dist := hK₁ k (le_trans (le_max_right _ _) hk_ge)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
    at hk_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)]
  calc (n : ℝ) * μ.real {ω | ε * A (n : ℝ) < X₀ ω}
      ≤ (2 * (2 : ℝ) ^ k) * μ.real {ω | ε * A ((2 : ℝ) ^ k) < X₀ ω} :=
        mul_le_mul hn_le_2k1 htail_le measureReal_nonneg (by positivity)
    _ = 2 * ((2 : ℝ) ^ k * μ.real {ω | ε * A ((2 : ℝ) ^ k) < X₀ ω}) := by ring
    _ < δ := by linarith

private lemma ae_eventually_atMostOne_exceed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} {X : ℕ → Ω → ℝ} (hIID : IsIIDSample X ν μ)
    {A : ℝ → ℝ} {x₀ α : ℝ} (hx₀ : 1 ≤ x₀) (hα : α ∈ Set.Ioo 0 2)
    (hA_pos : ∀ t ≥ x₀, 0 < A t) (hA_mono : MonotoneOn A (Set.Ici x₀))
    (hA_reg : MonotoneOn (fun t ↦ A t * t ^ (-(1 / α))) (Set.Ici x₀))
    (hJ2 : IntegrableOn (fun t : ℝ ↦ t * (μ.real {ω | A t < X 0 ω}) ^ 2) (Set.Ici x₀) volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ i j : ℕ, i < j → j < 2 ^ (k + 1) →
      ¬ (ε * A ((2 : ℝ) ^ k) < X i ω ∧ ε * A ((2 : ℝ) ^ k) < X j ω) := by
  have : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  let E : ℕ → Set Ω := fun k ↦ {ω : Ω | ∃ i j : ℕ, i < j ∧ j < 2 ^ (k + 1) ∧
    ε * A ((2 : ℝ) ^ k) < X i ω ∧ ε * A ((2 : ℝ) ^ k) < X j ω}
  have hE_le : ∀ k : ℕ, μ.real (E k) ≤
      4 * ((2 : ℝ) ^ k * μ.real {ω | ε * A ((2 : ℝ) ^ k) < X 0 ω}) ^ 2 := by
    intro k
    let c := ε * A ((2 : ℝ) ^ k); let U : Set ℝ := Set.Ioi c
    let s := (Finset.range (2 ^ (k + 1)) ×ˢ Finset.range (2 ^ (k + 1))).filter
      (fun p : ℕ × ℕ ↦ p.1 < p.2)
    have hE_sub : E k ⊆ ⋃ p ∈ s, (X p.1 ⁻¹' U ∩ X p.2 ⁻¹' U) := by
      intro ω ⟨i, j, hij, hj, hXi, hXj⟩
      refine Set.mem_biUnion (x := (i, j)) ?_ ⟨hXi, hXj⟩
      simp only [s, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨lt_trans hij hj, hj⟩, hij⟩
    have hpair : ∀ p ∈ s,
        μ.real (X p.1 ⁻¹' U ∩ X p.2 ⁻¹' U) = (μ.real {ω | c < X 0 ω}) ^ 2 := by
      intro p hp
      have hind := (hIID.iIndepFun.indepFun
        (Finset.mem_filter.mp hp).2.ne).measure_inter_preimage_eq_mul
        U U measurableSet_Ioi measurableSet_Ioi
      have hm : ∀ i : ℕ, μ (X i ⁻¹' U) = μ {ω | c < X 0 ω} := fun i ↦ by
        rw [← Measure.map_apply (hIID.measurable i) measurableSet_Ioi, hIID.map_eq i,
          ← hIID.map_eq 0, Measure.map_apply (hIID.measurable 0) measurableSet_Ioi]; rfl
      rw [measureReal_def, hind, ENNReal.toReal_mul, hm p.1, hm p.2, ← measureReal_def, sq]
    have hcard : (s.card : ℝ) ≤ 4 * ((2 : ℝ) ^ k) ^ 2 := by
      have hsc : s.card ≤ (2 ^ (k + 1)) * (2 ^ (k + 1)) :=
        (Finset.card_filter_le _ _).trans (by rw [Finset.card_product, Finset.card_range])
      have hscR : (s.card : ℝ) ≤ ((2 ^ (k + 1) * 2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hsc
      push_cast at hscR; calc _ ≤ (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := hscR
        _ = 4 * ((2 : ℝ) ^ k) ^ 2 := by rw [pow_succ']; ring
    calc μ.real (E k)
        ≤ μ.real (⋃ p ∈ s, (X p.1 ⁻¹' U ∩ X p.2 ⁻¹' U)) :=
          measureReal_mono hE_sub (measure_ne_top μ _)
      _ ≤ ∑ p ∈ s, μ.real (X p.1 ⁻¹' U ∩ X p.2 ⁻¹' U) := measureReal_biUnion_finset_le s _
      _ = (s.card : ℝ) * (μ.real {ω | c < X 0 ω}) ^ 2 := by
          rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * ((2 : ℝ) ^ k) ^ 2) * (μ.real {ω | c < X 0 ω}) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = 4 * ((2 : ℝ) ^ k * μ.real {ω | c < X 0 ω}) ^ 2 := by ring
  have hsum_dy := summable_dyadic_tail_sq hx₀ hα hA_pos hA_mono hA_reg hJ2 hε
  have hsum_E : Summable (fun k ↦ μ.real (E k)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hE_le (hsum_dy.mul_left 4)
  refine (ae_eventually_not_mem_of_summable hsum_E).mono fun ω ⟨K₀, hK₀⟩ ↦
    ⟨K₀, fun k hk i j hij hj hboth ↦ hK₀ k hk ⟨i, j, hij, hj, hboth⟩⟩

private lemma trimmed_sub_truncSum_le {Ω : Type*} {X : ℕ → Ω → ℝ} {k n : ℕ}
    (hn_ge : 2 ^ k ≤ n) (hn_lt : n < 2 ^ (k + 1)) {c : ℝ} (hc : 0 ≤ c) {ω : Ω}
    (hnn : ∀ i < n, 0 ≤ X i ω)
    (hunique : ∀ i j : ℕ, i < j → j < 2 ^ (k + 1) → ¬ (c < X i ω ∧ c < X j ω)) :
    |(partialSumReal X n ω - partialMaxReal X n ω) -
        ∑ i ∈ Finset.range n, (if X i ω ≤ c then X i ω else 0)| ≤ c := by
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos two_pos) hn_ge
  rw [partialSumReal_apply, partialMaxReal_pos_apply _ hn_pos]
  by_cases hex : ∃ i₀ ∈ Finset.range n, c < X i₀ ω
  · obtain ⟨i₀, hi₀, hc_i₀⟩ := hex
    have hi₀_lt : i₀ < n := Finset.mem_range.mp hi₀
    have hother : ∀ j ∈ Finset.range n, j ≠ i₀ → X j ω ≤ c := by
      intro j hj hjne
      have hj_lt : j < n := Finset.mem_range.mp hj
      by_contra hgt; push Not at hgt
      rcases lt_or_gt_of_ne hjne with hji | hij
      · exact hunique j i₀ hji (lt_trans hi₀_lt hn_lt) ⟨hgt, hc_i₀⟩
      · exact hunique i₀ j hij (lt_trans hj_lt hn_lt) ⟨hc_i₀, hgt⟩
    have hmax_eq :
        (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn_pos⟩ (fun i ↦ X i ω) = X i₀ ω := by
      refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) (Finset.le_sup' (fun i ↦ X i ω) hi₀)
      rcases eq_or_ne j i₀ with rfl | hjne
      · exact le_rfl
      · exact (hother j hj hjne).trans hc_i₀.le
    have hsum_eq : ∑ i ∈ Finset.range n, (if X i ω ≤ c then X i ω else 0) =
        (∑ i ∈ Finset.range n, X i ω) - X i₀ ω := by
      rw [← Finset.add_sum_erase (Finset.range n) _ hi₀,
        ← Finset.add_sum_erase (Finset.range n) (fun i ↦ X i ω) hi₀,
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hc_i₀), zero_add]
      have hcongr : ∑ i ∈ (Finset.range n).erase i₀, (if X i ω ≤ c then X i ω else 0) =
          ∑ i ∈ (Finset.range n).erase i₀, X i ω :=
        Finset.sum_congr rfl fun j hj ↦
          ite_eq_left_iff.mpr fun hnot ↦
            absurd (hother j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1) hnot
      rw [hcongr]; ring
    rw [hmax_eq, hsum_eq, sub_self, abs_zero]; exact hc
  · push Not at hex
    have hsum_eq : ∑ i ∈ Finset.range n, (if X i ω ≤ c then X i ω else 0) =
        ∑ i ∈ Finset.range n, X i ω :=
      Finset.sum_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (hex i hi) hnot
    have hmax_nn : 0 ≤ (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn_pos⟩ (fun i ↦ X i ω) :=
      le_trans (hnn 0 hn_pos) (Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_range.mpr hn_pos))
    have hmax_le : (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn_pos⟩ (fun i ↦ X i ω) ≤ c :=
      Finset.sup'_le _ _ fun i hi ↦ hex i hi
    rw [hsum_eq, show (∑ i ∈ Finset.range n, X i ω) -
        (Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn_pos⟩ (fun i ↦ X i ω) -
        ∑ i ∈ Finset.range n, X i ω =
        -(Finset.range n).sup' ⟨0, Finset.mem_range.mpr hn_pos⟩ (fun i ↦ X i ω) by ring,
      abs_neg, abs_of_nonneg hmax_nn]
    exact hmax_le

private lemma integral_sq_trunc_le_layercake {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hnn : ∀ᵐ ω ∂μ, 0 ≤ X₀ ω)
    {M : ℝ} (hM : 0 ≤ M) :
    ∫ ω, (if X₀ ω ≤ M then X₀ ω else 0) ^ 2 ∂μ ≤
      ∫ t in Set.Ioc 0 M, (2 * t) * μ.real {ω | t < X₀ ω} := by
  let Z : Ω → ℝ := fun ω ↦ if X₀ ω ≤ M then X₀ ω else 0
  let f : Ω → ℝ := fun ω ↦ max (Z ω) 0
  have hf_meas : Measurable f := (measurable_trunc_le hX₀ M).max measurable_const
  have hf_nn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun _ ↦ le_max_right _ _
  have hf_eq : Z =ᵐ[μ] f := by
    filter_upwards [hnn] with ω hω
    exact (max_eq_left (by dsimp [Z]; split_ifs <;> linarith)).symm
  have hf_sq_eq : (fun ω ↦ Z ω ^ 2) =ᵐ[μ] (fun ω ↦ f ω ^ 2) := by
    filter_upwards [hf_eq] with ω hω; rw [hω]
  have hf_le_M : ∀ ω, f ω ≤ M := fun ω ↦ max_le (by dsimp [Z]; split_ifs with h <;> linarith) hM
  have hg_int : ∀ t > 0, IntervalIntegrable (fun u : ℝ ↦ 2 * u) volume 0 t :=
    fun t _ ↦ (continuous_const.mul continuous_id).intervalIntegrable 0 t
  have hg_nn : ∀ᵐ u ∂((volume : Measure ℝ).restrict (Set.Ioi 0)), 0 ≤ (2 * u) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hu ↦ by linarith [Set.mem_Ioi.mp hu]
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul μ hf_nn hf_meas.aemeasurable hg_int hg_nn
  have hint_f : ∀ ω, ENNReal.ofReal (∫ u in (0 : ℝ)..f ω, 2 * u) = ENNReal.ofReal (f ω ^ 2) := by
    intro ω
    have hftc : ∫ u in (0 : ℝ)..f ω, 2 * u = f ω ^ 2 - 0 ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ by simpa using (hasDerivAt_pow 2 u))
        ((continuous_const.mul continuous_id).intervalIntegrable 0 (f ω))
    rw [hftc]; ring_nf
  simp_rw [hint_f] at hlayer
  have hzero_tail : ∫⁻ t in Set.Ioi M, μ {ω | t ≤ f ω} * ENNReal.ofReal (2 * t) = 0 :=
    setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ by
      simp [show {ω | t ≤ f ω} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun ω h ↦
        not_le_of_gt (lt_of_le_of_lt (hf_le_M ω) (Set.mem_Ioi.mp ht)) h]
  have hle_lint : ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ ≤
      ∫⁻ t in Set.Ioc 0 M, ENNReal.ofReal ((2 * t) * μ.real {ω | t < X₀ ω}) := by
    rw [hlayer, ← Set.Ioc_union_Ioi_eq_Ioi hM,
      lintegral_union measurableSet_Ioi (Set.Ioc_disjoint_Ioi le_rfl), hzero_tail, add_zero]
    have hae_lt : (fun t ↦ μ {ω | t ≤ X₀ ω}) =ᵐ[volume.restrict (Set.Ioc 0 M)]
        fun t ↦ μ {ω | t < X₀ ω} := meas_le_ae_eq_meas_lt μ (volume.restrict (Set.Ioc 0 M)) X₀
    calc ∫⁻ t in Set.Ioc 0 M, μ {ω | t ≤ f ω} * ENNReal.ofReal (2 * t)
        ≤ ∫⁻ t in Set.Ioc 0 M, μ {ω | t ≤ X₀ ω} * ENNReal.ofReal (2 * t) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
          have hsub : {ω | t ≤ f ω} ⊆ {ω | t ≤ X₀ ω} := by
            intro ω hω
            have hlt0 : 0 < f ω := lt_of_lt_of_le ht.1 hω
            have hZ_eq : Z ω = f ω := by
              dsimp [f] at hlt0 ⊢
              rcases max_choice (Z ω) 0 with h1 | h2
              · exact h1.symm
              · exact absurd (h2 ▸ hlt0) (lt_irrefl 0)
            have htZ : t ≤ Z ω := hZ_eq ▸ hω
            have hZ_ne : Z ω ≠ 0 := ne_of_gt (lt_of_lt_of_le ht.1 htZ)
            dsimp [Z] at htZ hZ_ne; split_ifs at htZ hZ_ne with hle
            · exact htZ
            · exact absurd rfl hZ_ne
          exact mul_le_mul_of_nonneg_right (measure_mono hsub) zero_le
      _ = ∫⁻ t in Set.Ioc 0 M, ENNReal.ofReal ((2 * t) * μ.real {ω | t < X₀ ω}) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae_lt, ae_restrict_mem measurableSet_Ioc] with t ht ht_mem
          rw [ht, mul_comm, ← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def,
            ← ENNReal.ofReal_mul (by linarith [ht_mem.1])]
  have hf2_int : Integrable (fun ω ↦ f ω ^ 2) μ := by
    refine Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (M ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (hf_le_M ω) 2
  let H : ℝ → ℝ := fun t ↦ (2 * t) * μ.real {ω | t < X₀ ω}
  have hH_int : IntegrableOn H (Set.Ioc 0 M) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hM).mp
      (intervalIntegrable_two_mul_tail X₀ le_rfl hM)
  have hH_nn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc 0 M)] H :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ mul_nonneg (by linarith [ht.1])
      measureReal_nonneg
  change ∫ ω, Z ω ^ 2 ∂μ ≤ ∫ t in Set.Ioc 0 M, H t
  rw [integral_congr_ae hf_sq_eq,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hf2_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hH_nn hH_int.aestronglyMeasurable]
  exact ENNReal.toReal_mono hH_int.lintegral_lt_top.ne hle_lint

private lemma schur_conv_sq_summable {r C₁ C₂ : ℝ} (hr_nn : 0 ≤ r) (hr_lt : r < 1)
    {u v : ℕ → ℝ} (hu_sum : Summable (fun j ↦ u j ^ 2)) (k₀ : ℕ)
    (hv : ∀ k ≥ k₀, 0 ≤ v k ∧
      v k ≤ C₁ * r ^ (k - k₀) + C₂ * ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j) :
    Summable (fun k ↦ v k ^ 2) := by
  have hgeom_le : ∀ {q : ℝ}, 0 ≤ q → q < 1 → ∀ m : ℕ,
      ∑ i ∈ Finset.range m, q ^ i ≤ (1 - q)⁻¹ := by
    intro q hq_nn hq_lt m
    have hmul : (1 - q) * ∑ i ∈ Finset.range m, q ^ i = 1 - q ^ m := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hq_lt), mul_comm, hmul]; linarith [pow_nonneg hq_nn m]
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range m, r ^ i ≤ (1 - r)⁻¹ := hgeom_le hr_nn hr_lt
  have hgeom2 : ∀ m : ℕ, ∑ i ∈ Finset.range m, (r ^ 2) ^ i ≤ (1 - r ^ 2)⁻¹ :=
    hgeom_le (sq_nonneg r) (by nlinarith)
  have hsum_inj : ∀ {q : ℝ} (hq_nn : 0 ≤ q) (hq_bd : ∀ m, ∑ i ∈ Finset.range m, q ^ i ≤ (1 - q)⁻¹)
      (s : Finset ℕ) (f : ℕ → ℕ) (N : ℕ), (∀ j ∈ s, f j < N) → Set.InjOn f s →
      ∑ j ∈ s, q ^ f j ≤ (1 - q)⁻¹ := fun hq_nn hq_bd s f N hf hinj ↦
    (Finset.sum_le_sum_of_injOn f hinj
      (Finset.image_subset_iff.mpr fun j hj ↦ Finset.mem_range.mpr (hf j hj))
      (fun _ _ ↦ le_rfl) (fun m _ _ ↦ pow_nonneg hq_nn m)).trans (hq_bd N)
  let B₀ : ℝ := ∑ k ∈ Finset.range k₀, v k ^ 2
  let B_tot : ℝ := B₀ + 2 * C₁ ^ 2 * (1 - r ^ 2)⁻¹ +
    2 * C₂ ^ 2 * (1 - r)⁻¹ ^ 2 * ∑' j : ℕ, u j ^ 2
  refine summable_of_sum_range_le (c := B_tot) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  have hsplit : ∑ k ∈ Finset.range N, v k ^ 2 ≤ B₀ + ∑ k ∈ Finset.Ico k₀ N, v k ^ 2 := by
    by_cases hN : N ≤ k₀
    · rw [Finset.Ico_eq_empty_of_le hN, Finset.sum_empty, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ ↦ sq_nonneg _
    · push Not at hN; rw [← Finset.sum_range_add_sum_Ico _ hN.le]
  refine hsplit.trans ?_
  have hconv : ∀ k ∈ Finset.Ico k₀ N, v k ^ 2 ≤ 2 * C₁ ^ 2 * (r ^ 2) ^ (k - k₀) +
      2 * C₂ ^ 2 * (1 - r)⁻¹ * ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j ^ 2 := by
    intro k hk
    have hvk := hv k (Finset.mem_Ico.mp hk).1
    have hsq1 := pow_le_pow_left₀ hvk.1 hvk.2 2
    have hsq2 : (C₁ * r ^ (k - k₀) + C₂ * ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j) ^ 2 ≤
        2 * (C₁ * r ^ (k - k₀)) ^ 2 +
          2 * (C₂ * ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j) ^ 2 := by
      nlinarith [sq_nonneg (C₁ * r ^ (k - k₀) - C₂ * ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico k₀ k)
      (fun j ↦ Real.sqrt (r ^ (k - j))) (fun j ↦ Real.sqrt (r ^ (k - j)) * u j)
    have hrpow : ∀ j, Real.sqrt (r ^ (k - j)) ^ 2 = r ^ (k - j) :=
      fun j ↦ Real.sq_sqrt (pow_nonneg hr_nn _)
    simp only [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hr_nn _), mul_pow, hrpow] at hcs
    have hg_k : ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) ≤ (1 - r)⁻¹ :=
      hsum_inj hr_nn hgeom (Finset.Ico k₀ k) (fun j ↦ k - j) (k + 1) (fun _ _ ↦ by omega)
        (fun a ha b hb hab ↦ by
          dsimp only at hab; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega)
    have hcs_le : (∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j) ^ 2 ≤
        (1 - r)⁻¹ * ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hg_k
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hr_nn _) (sq_nonneg _)))
    calc v k ^ 2 ≤ 2 * (C₁ * r ^ (k - k₀)) ^ 2 +
          2 * (C₂ * ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j) ^ 2 := hsq1.trans hsq2
      _ = 2 * C₁ ^ 2 * (r ^ 2) ^ (k - k₀) +
            2 * C₂ ^ 2 * (∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (k - k₀)]; ring
      _ ≤ 2 * C₁ ^ 2 * (r ^ 2) ^ (k - k₀) + 2 * C₂ ^ 2 *
            ((1 - r)⁻¹ * ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j ^ 2) := by gcongr
      _ = _ := by ring
  have hsum1 : ∑ k ∈ Finset.Ico k₀ N, (r ^ 2) ^ (k - k₀) ≤ (1 - r ^ 2)⁻¹ :=
    hsum_inj (sq_nonneg r) hgeom2 (Finset.Ico k₀ N) (fun k ↦ k - k₀) (N + 1)
      (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).2; omega) (fun a ha b hb hab ↦ by
        dsimp only at hab; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega)
  have hsum2 : ∑ k ∈ Finset.Ico k₀ N, ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j ^ 2 ≤
      (1 - r)⁻¹ * ∑' j : ℕ, u j ^ 2 := by
    have hswap :
        ∑ k ∈ Finset.Ico k₀ N, ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j ^ 2 =
          ∑ j ∈ Finset.Ico k₀ N, u j ^ 2 * ∑ k ∈ Finset.Ico (j + 1) N, r ^ (k - j) := by
      trans ∑ k ∈ Finset.Ico k₀ N, ∑ j ∈ Finset.Ico k₀ N,
          (if j < k then r ^ (k - j) * u j ^ 2 else 0)
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_Ico]
                                   have := Finset.mem_Ico.mp hk; omega) fun _ _ ↦ rfl
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← Finset.sum_filter, Finset.mul_sum]; have := Finset.mem_Ico.mp hj
        exact Finset.sum_congr
          (by ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega) fun _ _ ↦ by ring
    rw [hswap]
    have hinner : ∀ j ∈ Finset.Ico k₀ N, ∑ k ∈ Finset.Ico (j + 1) N, r ^ (k - j) ≤ (1 - r)⁻¹ :=
      fun j _ ↦ hsum_inj hr_nn hgeom (Finset.Ico (j + 1) N) (fun k ↦ k - j) (N + 1)
        (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).2; omega) (fun a ha b hb hab ↦ by
          dsimp only at hab; simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega)
    calc ∑ j ∈ Finset.Ico k₀ N, u j ^ 2 * ∑ k ∈ Finset.Ico (j + 1) N, r ^ (k - j)
        ≤ ∑ j ∈ Finset.Ico k₀ N, u j ^ 2 * (1 - r)⁻¹ :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hinner j hj) (sq_nonneg _)
      _ = (1 - r)⁻¹ * ∑ j ∈ Finset.Ico k₀ N, u j ^ 2 := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ (1 - r)⁻¹ * ∑' j : ℕ, u j ^ 2 := mul_le_mul_of_nonneg_left
          (hu_sum.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) (inv_nonneg.mpr (by linarith))
  calc B₀ + ∑ k ∈ Finset.Ico k₀ N, v k ^ 2
      ≤ B₀ + ∑ k ∈ Finset.Ico k₀ N, (2 * C₁ ^ 2 * (r ^ 2) ^ (k - k₀) +
          2 * C₂ ^ 2 * (1 - r)⁻¹ * ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j ^ 2) :=
        add_le_add le_rfl (Finset.sum_le_sum hconv)
    _ = B₀ + 2 * C₁ ^ 2 * ∑ k ∈ Finset.Ico k₀ N, (r ^ 2) ^ (k - k₀) +
          2 * C₂ ^ 2 * (1 - r)⁻¹ *
            ∑ k ∈ Finset.Ico k₀ N, ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ ≤ B₀ + 2 * C₁ ^ 2 * (1 - r ^ 2)⁻¹ +
          2 * C₂ ^ 2 * (1 - r)⁻¹ * ((1 - r)⁻¹ * ∑' j : ℕ, u j ^ 2) := by gcongr
    _ = B_tot := by dsimp [B_tot]; ring

private lemma integrable_trunc_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hnn : ∀ᵐ ω ∂μ, 0 ≤ X ω) (M : ℝ) :
    Integrable (fun ω ↦ (if X ω ≤ M then X ω else 0) ^ 2) μ := by
  refine Integrable.of_bound
    ((measurable_trunc_le hX M).pow_const 2).aestronglyMeasurable (M ^ 2) ?_
  filter_upwards [hnn] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  split_ifs with hle <;> [exact pow_le_pow_left₀ hω hle 2; simpa using sq_nonneg M]

private lemma integrable_trunc_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hnn : ∀ᵐ ω ∂μ, 0 ≤ X ω) {M : ℝ} (hM : 0 ≤ M) :
    Integrable (fun ω ↦ if X ω < M then X ω else 0) μ := by
  refine Integrable.of_bound
    (hX.ite (hX measurableSet_Iio) measurable_const).aestronglyMeasurable M ?_
  filter_upwards [hnn] with ω hω
  split_ifs with hlt <;> [rw [Real.norm_of_nonneg hω]; rw [norm_zero]] <;> linarith [hM]

private lemma integral_indicator_gt_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) (c C : ℝ) :
    ∫ ω, ({ω | c < X₀ ω}).indicator (fun _ ↦ C) ω ∂μ = C * μ.real {ω | c < X₀ ω} := by
  rw [show {ω | c < X₀ ω} = X₀ ⁻¹' Set.Ioi c from rfl,
    integral_indicator (hX₀ measurableSet_Ioi), setIntegral_const, smul_eq_mul, mul_comm]

private lemma integral_indicator_lt_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) (c C : ℝ) :
    ∫ ω, ({ω | X₀ ω < c}).indicator (fun _ ↦ C) ω ∂μ = C * μ.real {ω | X₀ ω < c} := by
  rw [show {ω | X₀ ω < c} = X₀ ⁻¹' Set.Iio c from rfl,
    integral_indicator (hX₀ measurableSet_Iio), setIntegral_const, smul_eq_mul, mul_comm]

private lemma integral_trunc_le_sub_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hnn : ∀ᵐ ω ∂μ, 0 ≤ X₀ ω)
    {c M : ℝ} (hc : 0 ≤ c) (hcM : c ≤ M) :
    0 ≤ (∫ ω, (if X₀ ω ≤ M then X₀ ω else 0) ∂μ) -
        (∫ ω, (if X₀ ω ≤ c then X₀ ω else 0) ∂μ) ∧
      (∫ ω, (if X₀ ω ≤ M then X₀ ω else 0) ∂μ) -
        (∫ ω, (if X₀ ω ≤ c then X₀ ω else 0) ∂μ) ≤ M * μ.real {ω | c < X₀ ω} := by
  have hint_M := integrable_trunc_le hX₀ hnn (hc.trans hcM)
  have hint_c := integrable_trunc_le hX₀ hnn hc
  have hint_ind : Integrable (fun ω ↦ ({ω | c < X₀ ω}).indicator (fun _ ↦ M) ω) μ :=
    (integrable_const M).indicator (hX₀ measurableSet_Ioi)
  rw [← integral_sub hint_M hint_c]
  refine ⟨integral_nonneg_of_ae ?_, ?_⟩
  · filter_upwards [hnn] with ω hω; simp only [Pi.zero_apply]; split_ifs <;> linarith
  · refine (integral_mono_ae (hint_M.sub hint_c) hint_ind ?_).trans_eq
      (integral_indicator_gt_const hX₀ c M)
    filter_upwards [hnn] with ω _; dsimp only [Pi.sub_apply]
    by_cases hcn : c < X₀ ω
    · rw [Set.indicator_of_mem hcn,
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hcn), sub_zero]
      split_ifs <;> linarith
    · have hle_c : X₀ ω ≤ c := le_of_not_gt hcn
      rw [Set.indicator_of_notMem hcn,
        ite_eq_left_iff.mpr fun hnot ↦ absurd (hle_c.trans hcM) hnot,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hle_c hnot, sub_self]

private noncomputable def moriDyadicVar {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (A : ℝ → ℝ) (μ : Measure Ω) (ε : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k + 1) *
    (∫ ω, (if X 0 ω ≤ ε * A ((2 : ℝ) ^ k) then X 0 ω else 0) ^ 2 ∂μ) /
    A ((2 : ℝ) ^ k) ^ 2

private lemma summable_dyadic_second_moment_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} {X : ℕ → Ω → ℝ} (hIID : IsIIDSample X ν μ)
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ X 0 ω) {A : ℝ → ℝ} {x₀ α K : ℝ}
    (hx₀ : 1 ≤ x₀) (hα : α ∈ Set.Ioo 0 2) (hK : 0 < K)
    (hA_pos : ∀ t ≥ x₀, 0 < A t) (hA_mono : MonotoneOn A (Set.Ici x₀))
    (hA_reg : MonotoneOn (fun t ↦ A t * t ^ (-(1 / α))) (Set.Ici x₀))
    (hA_double : ∀ t ≥ x₀, A (2 * t) ≤ K * A t)
    (hJ2 : IntegrableOn (fun t : ℝ ↦ t * (μ.real {ω | A t < X 0 ω}) ^ 2) (Set.Ici x₀) volume)
    {ε : ℝ} (hε1 : ε ≤ 1) :
    Summable (fun k : ℕ ↦ (moriDyadicVar X A μ ε k) ^ 2) := by
  have : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_ge_atTop x₀)
  let h : ℝ → ℝ := fun t ↦ (2 * t) * μ.real {ω | t < X 0 ω}
  have hh_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable h volume a b :=
    fun _ _ ↦ intervalIntegrable_two_mul_tail (X 0)
  let q : ℕ → ℝ := fun j ↦ μ.real {ω | A ((2 : ℝ) ^ j) < X 0 ω}
  let u : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * q j
  let C₀ : ℝ := ∫ t in Set.Ioc 0 (A ((2 : ℝ) ^ k₀)), h t
  have h2k_ge : ∀ k ≥ k₀, x₀ ≤ (2 : ℝ) ^ k :=
    fun k hk ↦ le_trans (hk₀ k₀ le_rfl) (pow_le_pow_right₀ one_le_two hk)
  have hdyadic_int : ∀ k ≥ k₀, ∫ t in Set.Ioc 0 (A ((2 : ℝ) ^ k)), h t ≤
      C₀ + ∑ j ∈ Finset.Ico k₀ k, K ^ 2 * A ((2 : ℝ) ^ j) ^ 2 * q j := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [C₀]
    | succ k hk ih =>
      have hAk_pos : 0 < A ((2 : ℝ) ^ k) := hA_pos _ (h2k_ge k hk)
      have hAk1_pos : 0 < A ((2 : ℝ) ^ (k + 1)) := hA_pos _ (h2k_ge (k + 1) (by omega))
      have hAk_le : A ((2 : ℝ) ^ k) ≤ A ((2 : ℝ) ^ (k + 1)) :=
        hA_mono (h2k_ge k hk) (h2k_ge (k + 1) (by omega))
          (pow_le_pow_right₀ one_le_two (by omega))
      have hadd : ∫ t in Set.Ioc 0 (A ((2 : ℝ) ^ (k + 1))), h t =
          (∫ t in Set.Ioc 0 (A ((2 : ℝ) ^ k)), h t) +
            ∫ t in Set.Ioc (A ((2 : ℝ) ^ k)) (A ((2 : ℝ) ^ (k + 1))), h t := by
        rw [← intervalIntegral.integral_of_le hAk1_pos.le,
          ← intervalIntegral.integral_of_le hAk_pos.le, ← intervalIntegral.integral_of_le hAk_le,
          intervalIntegral.integral_add_adjacent_intervals
            (hh_int 0 _ le_rfl hAk_pos.le) (hh_int _ _ hAk_pos.le hAk_le)]
      have hstep : ∫ t in Set.Ioc (A ((2 : ℝ) ^ k)) (A ((2 : ℝ) ^ (k + 1))), h t ≤
          K ^ 2 * A ((2 : ℝ) ^ k) ^ 2 * q k := by
        have hint_step := (intervalIntegrable_iff_integrableOn_Ioc_of_le hAk_le).mp
          (hh_int _ _ hAk_pos.le hAk_le)
        have hint_2t : IntegrableOn (fun t : ℝ ↦ (2 * t) * q k)
            (Set.Ioc (A ((2 : ℝ) ^ k)) (A ((2 : ℝ) ^ (k + 1)))) volume :=
          ((continuous_const.mul continuous_id).mul
            continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
        have hmono_int := setIntegral_mono_on hint_step hint_2t measurableSet_Ioc fun t ht ↦
          mul_le_mul_of_nonneg_left (measureReal_mono (fun ω hω ↦ lt_trans ht.1 hω)
            (measure_ne_top μ _)) (by linarith [hAk_pos, ht.1])
        have h2t_eval :
            ∫ t in Set.Ioc (A ((2 : ℝ) ^ k)) (A ((2 : ℝ) ^ (k + 1))), (2 * t) * q k =
              (A ((2 : ℝ) ^ (k + 1)) ^ 2 - A ((2 : ℝ) ^ k) ^ 2) * q k := by
          rw [integral_mul_const, ← intervalIntegral.integral_of_le hAk_le]; congr 1
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2)
            (fun t _ ↦ by simpa using (hasDerivAt_pow 2 t))
            ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        have hAdoub : A ((2 : ℝ) ^ (k + 1)) ≤ K * A ((2 : ℝ) ^ k) := by
          simpa [pow_succ'] using hA_double ((2 : ℝ) ^ k) (h2k_ge k hk)
        have hdiff_le : A ((2 : ℝ) ^ (k + 1)) ^ 2 - A ((2 : ℝ) ^ k) ^ 2 ≤
            K ^ 2 * A ((2 : ℝ) ^ k) ^ 2 := by
          have := pow_le_pow_left₀ hAk1_pos.le hAdoub 2; nlinarith [sq_nonneg (A ((2 : ℝ) ^ k))]
        rw [h2t_eval] at hmono_int
        exact hmono_int.trans ((mul_le_mul_of_nonneg_right hdiff_le measureReal_nonneg).trans_eq
          (by ring))
      rw [hadd, Finset.sum_Ico_succ_top hk]; linarith
  let r : ℝ := (2 : ℝ) ^ (1 - 2 / α)
  have h1sub_neg : 1 - 2 / α < 0 := by have := (one_lt_div hα.1).mpr hα.2; linarith
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two h1sub_neg
  have hratio : ∀ j k, k₀ ≤ j → j ≤ k →
      (2 : ℝ) ^ (k - j) * (A ((2 : ℝ) ^ j) / A ((2 : ℝ) ^ k)) ^ 2 ≤ r ^ (k - j) := by
    intro j k hj hjk
    have hreg := hA_reg (h2k_ge j hj) (h2k_ge k (hj.trans hjk)) (pow_le_pow_right₀ one_le_two hjk)
    have hAk_pos : 0 < A ((2 : ℝ) ^ k) := hA_pos _ (h2k_ge k (hj.trans hjk))
    have hAj_pos : 0 < A ((2 : ℝ) ^ j) := hA_pos _ (h2k_ge j hj)
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hA_div : A ((2 : ℝ) ^ j) / A ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ (-((k - j : ℕ) : ℝ) / α) := by
      have h1 := mul_le_mul_of_nonneg_right hreg (Real.rpow_pos_of_pos h2j_pos (1 / α)).le
      have hcan1 : ((2 : ℝ) ^ j) ^ (-(1 / α)) * ((2 : ℝ) ^ j) ^ (1 / α) = 1 := by
        rw [← Real.rpow_add h2j_pos, neg_add_cancel, Real.rpow_zero]
      have hcan2 : ((2 : ℝ) ^ k) ^ (-(1 / α)) * ((2 : ℝ) ^ j) ^ (1 / α) =
          (2 : ℝ) ^ (-((k - j : ℕ) : ℝ) / α) := by
        rw [← Real.rpow_natCast 2 k, ← Real.rpow_natCast 2 j, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
        congr 1; rw [Nat.cast_sub hjk]; ring
      rw [mul_assoc, hcan1, mul_one, mul_assoc, hcan2] at h1
      exact (div_le_iff₀ hAk_pos).mpr (by simpa [mul_comm] using h1)
    have hA_sq : (A ((2 : ℝ) ^ j) / A ((2 : ℝ) ^ k)) ^ 2 ≤
        (2 : ℝ) ^ (-2 * ((k - j : ℕ) : ℝ) / α) := by
      refine (pow_le_pow_left₀ (div_nonneg hAj_pos.le hAk_pos.le) hA_div 2).trans_eq ?_
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring
    calc (2 : ℝ) ^ (k - j) * (A ((2 : ℝ) ^ j) / A ((2 : ℝ) ^ k)) ^ 2
        ≤ (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ (-2 * ((k - j : ℕ) : ℝ) / α) :=
          mul_le_mul_of_nonneg_left hA_sq (by positivity)
      _ = (2 : ℝ) ^ (((k - j : ℕ) : ℝ) * (1 - 2 / α)) := by
          rw [← Real.rpow_natCast 2 (k - j), ← Real.rpow_add two_pos]; congr 1; ring
      _ = r ^ (k - j) := by
          dsimp [r]; rw [← Real.rpow_natCast _ (k - j), ← Real.rpow_mul two_pos.le]; congr 1; ring
  have hv_le : ∀ k ≥ k₀, 0 ≤ moriDyadicVar X A μ ε k ∧ moriDyadicVar X A μ ε k ≤
      (2 * max C₀ 0 * ((2 : ℝ) ^ k₀ / A ((2 : ℝ) ^ k₀) ^ 2)) * r ^ (k - k₀) +
        (2 * K ^ 2) * ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j := by
    intro k hk
    have hAk_pos : 0 < A ((2 : ℝ) ^ k) := hA_pos _ (h2k_ge k hk)
    refine ⟨div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
      (sq_nonneg _), ?_⟩
    have htrunc_le : ∫ ω, (if X 0 ω ≤ ε * A ((2 : ℝ) ^ k) then X 0 ω else 0) ^ 2 ∂μ ≤
        ∫ ω, (if X 0 ω ≤ A ((2 : ℝ) ^ k) then X 0 ω else 0) ^ 2 ∂μ := by
      refine integral_mono_ae
        (integrable_trunc_sq_le (hIID.measurable 0) hnonneg (ε * A ((2 : ℝ) ^ k)))
        (integrable_trunc_sq_le (hIID.measurable 0) hnonneg (A ((2 : ℝ) ^ k))) ?_
      filter_upwards [hnonneg] with ω _
      have hle1 : ε * A ((2 : ℝ) ^ k) ≤ A ((2 : ℝ) ^ k) := mul_le_of_le_one_left hAk_pos.le hε1
      split_ifs with h1 h2 <;>
        [exact le_rfl; exact absurd (le_trans h1 hle1) h2; simpa using sq_nonneg _; exact le_rfl]
    have hlay := integral_sq_trunc_le_layercake (hIID.measurable 0) hnonneg hAk_pos.le
    have hdy := hdyadic_int k hk; have hC₀_le : C₀ ≤ max C₀ 0 := le_max_left _ _
    have hmain : ∫ ω, (if X 0 ω ≤ ε * A ((2 : ℝ) ^ k) then X 0 ω else 0) ^ 2 ∂μ ≤
        max C₀ 0 + ∑ j ∈ Finset.Ico k₀ k, K ^ 2 * A ((2 : ℝ) ^ j) ^ 2 * q j := by linarith
    have hscale : moriDyadicVar X A μ ε k ≤ (2 : ℝ) ^ (k + 1) / A ((2 : ℝ) ^ k) ^ 2 *
        (max C₀ 0 + ∑ j ∈ Finset.Ico k₀ k, K ^ 2 * A ((2 : ℝ) ^ j) ^ 2 * q j) := by
      dsimp [moriDyadicVar]; rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hmain (by positivity)
    have hterm1 : (2 : ℝ) ^ (k + 1) / A ((2 : ℝ) ^ k) ^ 2 * max C₀ 0 ≤
        (2 * max C₀ 0 * ((2 : ℝ) ^ k₀ / A ((2 : ℝ) ^ k₀) ^ 2)) * r ^ (k - k₀) := by
      have hAk₀_pos : 0 < A ((2 : ℝ) ^ k₀) := hA_pos _ (h2k_ge k₀ le_rfl)
      have heq1 : (2 : ℝ) ^ (k + 1) / A ((2 : ℝ) ^ k) ^ 2 * max C₀ 0 =
          2 * max C₀ 0 * ((2 : ℝ) ^ k₀ / A ((2 : ℝ) ^ k₀) ^ 2) *
            ((2 : ℝ) ^ (k - k₀) * (A ((2 : ℝ) ^ k₀) / A ((2 : ℝ) ^ k)) ^ 2) := by
        rw [pow_succ', show (2 : ℝ) ^ k = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k - k₀) by
          rw [← pow_add, Nat.add_sub_of_le hk]]
        field_simp [hAk₀_pos.ne', hAk_pos.ne']
      rw [heq1]; exact mul_le_mul_of_nonneg_left (hratio k₀ k le_rfl hk) (by positivity)
    have hterm2 : (2 : ℝ) ^ (k + 1) / A ((2 : ℝ) ^ k) ^ 2 *
        ∑ j ∈ Finset.Ico k₀ k, K ^ 2 * A ((2 : ℝ) ^ j) ^ 2 * q j ≤
        (2 * K ^ 2) * ∑ j ∈ Finset.Ico k₀ k, r ^ (k - j) * u j := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_mem := Finset.mem_Ico.mp hj
      have heq2 : (2 : ℝ) ^ (k + 1) / A ((2 : ℝ) ^ k) ^ 2 * (K ^ 2 * A ((2 : ℝ) ^ j) ^ 2 * q j) =
          (2 * K ^ 2) *
            (((2 : ℝ) ^ (k - j) * (A ((2 : ℝ) ^ j) / A ((2 : ℝ) ^ k)) ^ 2) * u j) := by
        dsimp [u]; rw [pow_succ', show (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ (k - j) by
          rw [← pow_add, Nat.add_sub_of_le hj_mem.2.le]]
        field_simp [hAk_pos.ne']
      rw [heq2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hratio j k hj_mem.1 hj_mem.2.le) (mul_nonneg (by positivity) measureReal_nonneg))
        (by positivity)
    rw [mul_add] at hscale; exact hscale.trans (add_le_add hterm1 hterm2)
  refine schur_conv_sq_summable hr_pos.le hr_lt ?_ k₀ hv_le
  simpa [u, q, one_mul] using summable_dyadic_tail_sq hx₀ hα hA_pos hA_mono hA_reg hJ2 one_pos

private lemma ae_eventually_norm_sum_centered_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} {X : ℕ → Ω → ℝ} (hIID : IsIIDSample X ν μ)
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ X 0 ω) {A : ℝ → ℝ} {x₀ α K : ℝ}
    (hx₀ : 1 ≤ x₀) (hα : α ∈ Set.Ioo 0 2) (hK : 0 < K)
    (hA_pos : ∀ t ≥ x₀, 0 < A t) (hA_mono : MonotoneOn A (Set.Ici x₀))
    (hA_reg : MonotoneOn (fun t ↦ A t * t ^ (-(1 / α))) (Set.Ici x₀))
    (hA_double : ∀ t ≥ x₀, A (2 * t) ≤ K * A t)
    (hJ2 : IntegrableOn (fun t : ℝ ↦ t * (μ.real {ω | A t < X 0 ω}) ^ 2) (Set.Ici x₀) volume)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ n ≤ 2 ^ (k + 1),
      |∑ i ∈ Finset.range n, ((if X i ω ≤ ε * A ((2 : ℝ) ^ k) then X i ω else 0) -
        ∫ ω', (if X 0 ω' ≤ ε * A ((2 : ℝ) ^ k) then X 0 ω' else 0) ∂μ)| ≤
          (3 * δ + ε) * A ((2 : ℝ) ^ k) := by
  have : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_ge_atTop x₀)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one 0
  let B : ℕ → Set Ω := fun k ↦ {ω : Ω | ∃ n ≤ 2 ^ (k + 1),
    (3 * δ + ε) * A ((2 : ℝ) ^ k) <
      |∑ i ∈ Finset.range n, ((if X i ω ≤ ε * A ((2 : ℝ) ^ k) then X i ω else 0) -
        ∫ ω', (if X 0 ω' ≤ ε * A ((2 : ℝ) ^ k) then X 0 ω' else 0) ∂μ)|}
  have hB_le : ∀ k ≥ k₀, μ.real (B k) ≤ (moriDyadicVar X A μ ε k / δ ^ 2) ^ 2 := by
    intro k hk
    have hAk_pos : 0 < A ((2 : ℝ) ^ k) :=
      hA_pos _ (le_trans (hk₀ k₀ le_rfl) (pow_le_pow_right₀ one_le_two hk))
    let M := ε * A ((2 : ℝ) ^ k)
    have hM_nn : 0 ≤ M := mul_nonneg hε.le hAk_pos.le
    let μ₀ : ℝ := ∫ ω', (if X 0 ω' ≤ M then X 0 ω' else 0) ∂μ
    let ψ : ℝ → ℝ := fun x ↦ if x ≤ M then x else 0
    have hψ_meas : Measurable ψ := Measurable.ite measurableSet_Iic measurable_id measurable_const
    let φ : ℝ → ℝ := fun x ↦ ψ x - μ₀
    have hφ_meas : Measurable φ := hψ_meas.sub measurable_const
    let W : ℕ → Ω → ℝ := fun i ω ↦ φ (X i ω)
    let Wfin : Fin (2 ^ (k + 1)) → Ω → ℝ := fun i ω ↦ W i.1 ω
    have hind_W : iIndepFun W μ := hIID.iIndepFun.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
    have hind_Wfin : iIndepFun Wfin μ := hind_W.precomp Fin.val_injective
    have hW_meas : ∀ i, Measurable (W i) := fun i ↦ hφ_meas.comp (hIID.measurable i)
    have hμ₀_bounds : 0 ≤ μ₀ ∧ μ₀ ≤ M := by
      have hint0 := integrable_trunc_le (hIID.measurable 0) hnonneg hM_nn
      refine ⟨integral_nonneg_of_ae ?_, (integral_mono_ae hint0 (integrable_const M) ?_).trans_eq
        (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])⟩
      · filter_upwards [hnonneg] with ω _; simp only [Pi.zero_apply]; split_ifs <;> linarith
      · filter_upwards [hnonneg] with ω _; split_ifs with hle <;> [exact hle; exact hM_nn]
    have hsingle_zero : μ.real {ω | M < maxSingleNorm Wfin ω} = 0 := by
      have hae_le : ∀ᵐ ω ∂μ, maxSingleNorm Wfin ω ≤ M := by
        filter_upwards [ae_nonneg_all hIID hnonneg] with ω hω
        rw [maxSingleNorm_le_iff]; refine ⟨hM_nn, fun i ↦ ?_⟩; dsimp [Wfin, W, φ, ψ]
        have hYi : 0 ≤ (if X i.1 ω ≤ M then X i.1 ω else 0) ∧
            (if X i.1 ω ≤ M then X i.1 ω else 0) ≤ M := by
          split_ifs with hle <;> [exact ⟨hω i.1, hle⟩; exact ⟨le_rfl, hM_nn⟩]
        rw [abs_le]; constructor <;> linarith [hμ₀_bounds.1, hμ₀_bounds.2, hYi.1, hYi.2]
      have hnull : μ {ω | M < maxSingleNorm Wfin ω} = 0 :=
        measure_mono_null (fun ω (hω : M < maxSingleNorm Wfin ω) ↦ not_le.mpr hω)
          (ae_iff.mp hae_le)
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
    let WE : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun i ω ↦ W i ω • e₀
    have hWE_meas : ∀ i, Measurable (WE i) :=
      fun i ↦ (continuous_id.smul continuous_const).measurable.comp (hW_meas i)
    have hind_WE : iIndepFun WE μ :=
      hind_W.comp (fun _ x ↦ x • e₀) (fun _ ↦ (continuous_id.smul continuous_const).measurable)
    have hWE_Lp : ∀ i, MemLp (WE i) 2 μ := fun i ↦ by
      refine MemLp.of_bound (hWE_meas i).aestronglyMeasurable (M + |μ₀|) ?_
      filter_upwards [ae_nonneg_all hIID hnonneg] with ω hω
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
      have hYi : |(if X i ω ≤ M then X i ω else 0)| ≤ M := by
        split_ifs with hle <;> [rw [abs_of_nonneg (hω i)]; rw [abs_zero]] <;> linarith [hM_nn]
      exact (abs_sub _ _).trans (add_le_add hYi le_rfl)
    have hWE_mean : ∀ i, ∫ ω, WE i ω ∂μ = 0 := fun i ↦ by
      dsimp [WE]; rw [integral_smul_const]
      have hW_int : ∫ ω, W i ω ∂μ = 0 := by
        dsimp [W, φ, ψ]
        have h1 := integrable_trunc_le (hIID.measurable i)
          ((ae_nonneg_all hIID hnonneg).mono fun ω hω ↦ hω i) hM_nn
        rw [integral_sub h1 (integrable_const μ₀), integral_comp_eq_zero hIID hψ_meas i,
          integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
      rw [hW_int, zero_smul]
    have hkol := measureReal_exists_le_norm_sum_range_le hind_WE hWE_Lp hWE_mean
      (2 ^ (k + 1)) (mul_pos hδ hAk_pos)
    have hW_norm_eq : ∀ i, ∫ ω, ‖WE i ω‖ ^ 2 ∂μ ≤
        ∫ ω, (if X 0 ω ≤ M then X 0 ω else 0) ^ 2 ∂μ := fun i ↦ by
      rw [show (fun ω ↦ ‖WE i ω‖ ^ 2) = fun ω ↦ W i ω ^ 2 by
        ext ω; rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]]
      have hae_nn : ∀ᵐ ω ∂μ, 0 ≤ X i ω := (ae_nonneg_all hIID hnonneg).mono fun ω hω ↦ hω i
      have h1 := integrable_trunc_le (hIID.measurable i) hae_nn hM_nn
      have h1_sq := integrable_trunc_sq_le (hIID.measurable i) hae_nn M
      have hint_sub : Integrable (fun ω ↦ (if X i ω ≤ M then X i ω else 0) ^ 2 -
          2 * μ₀ * (if X i ω ≤ M then X i ω else 0)) μ := h1_sq.sub (h1.const_mul (2 * μ₀))
      have hW_sq_eq : ∫ ω, W i ω ^ 2 ∂μ =
          ∫ ω, (if X i ω ≤ M then X i ω else 0) ^ 2 ∂μ - μ₀ ^ 2 := by
        rw [show (fun ω ↦ W i ω ^ 2) = fun ω ↦ (if X i ω ≤ M then X i ω else 0) ^ 2 -
            2 * μ₀ * (if X i ω ≤ M then X i ω else 0) + μ₀ ^ 2 by ext ω; dsimp [W, φ, ψ]; ring,
          integral_add hint_sub (integrable_const _),
          integral_sub h1_sq (h1.const_mul (2 * μ₀)), integral_const_mul,
          integral_comp_eq_zero hIID hψ_meas i, integral_const, smul_eq_mul, probReal_univ,
          one_mul]
        dsimp [μ₀]; ring
      rw [hW_sq_eq, integral_comp_eq_zero hIID (hψ_meas.pow_const 2) i]; linarith [sq_nonneg μ₀]
    have hsum_fin_eq : ∀ (m : ℕ) (hm : m ≤ 2 ^ (k + 1)) (ω : Ω),
        ∑ i : Fin (2 ^ (k + 1)) with i.1 < m, Wfin i ω = ∑ i ∈ Finset.range m, W i ω :=
      fun m hm ω ↦ Finset.sum_bij (fun i _ ↦ i.1)
        (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hkol_bound : μ.real {ω | δ * A ((2 : ℝ) ^ k) < maxPartialNorm Wfin ω} ≤
        moriDyadicVar X A μ ε k / δ ^ 2 := by
      have hsub_ev : {ω | δ * A ((2 : ℝ) ^ k) < maxPartialNorm Wfin ω} ⊆
          {ω | ∃ m ≤ 2 ^ (k + 1), δ * A ((2 : ℝ) ^ k) ≤ ‖∑ i ∈ Finset.range m, WE i ω‖} := by
        intro ω hω; dsimp only [Set.mem_ofPred_eq] at hω; rw [lt_maxPartialNorm_iff] at hω
        obtain ⟨m, hm, hlt⟩ := hω; refine ⟨m, hm, hlt.le.trans_eq ?_⟩
        dsimp [WE]; rw [← Finset.sum_smul, norm_smul, he₀_norm, mul_one, ← hsum_fin_eq m hm ω,
          Real.norm_eq_abs]
      calc μ.real {ω | δ * A ((2 : ℝ) ^ k) < maxPartialNorm Wfin ω}
          ≤ μ.real {ω | ∃ m ≤ 2 ^ (k + 1),
              δ * A ((2 : ℝ) ^ k) ≤ ‖∑ i ∈ Finset.range m, WE i ω‖} :=
            measureReal_mono hsub_ev (measure_ne_top μ _)
        _ ≤ (δ * A ((2 : ℝ) ^ k))⁻¹ ^ 2 *
              ∑ i ∈ Finset.range (2 ^ (k + 1)), ∫ ω, ‖WE i ω‖ ^ 2 ∂μ := hkol
        _ ≤ (δ * A ((2 : ℝ) ^ k))⁻¹ ^ 2 *
              ((2 : ℝ) ^ (k + 1) * ∫ ω, (if X 0 ω ≤ M then X 0 ω else 0) ^ 2 ∂μ) := by
            refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ hW_norm_eq i).trans_eq
              ?_) (sq_nonneg _)
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = moriDyadicVar X A μ ε k / δ ^ 2 := by
            dsimp [moriDyadicVar, M]; field_simp [hδ.ne', hAk_pos.ne']
    have hHJ := measureReal_maxPartialNorm_gt_three_mul_add_le
      (fun i ↦ (hW_meas i.1).aemeasurable) hind_Wfin (δ * A ((2 : ℝ) ^ k)) M
    have hB_sub : B k ⊆ {ω | 3 * (δ * A ((2 : ℝ) ^ k)) + M < maxPartialNorm Wfin ω} := by
      intro ω ⟨n, hn, hlt⟩
      rw [Set.mem_ofPred_eq, show 3 * (δ * A ((2 : ℝ) ^ k)) + M =
        (3 * δ + ε) * A ((2 : ℝ) ^ k) by dsimp [M]; ring]
      refine hlt.trans_le ?_
      calc |∑ i ∈ Finset.range n, W i ω|
          = ‖∑ i : Fin (2 ^ (k + 1)) with i.1 < n, Wfin i ω‖ := by
            rw [hsum_fin_eq n hn ω, Real.norm_eq_abs]
        _ ≤ maxPartialNorm Wfin ω := norm_sum_lt_le_maxPartialNorm Wfin ω hn
    calc μ.real (B k)
        ≤ μ.real {ω | 3 * (δ * A ((2 : ℝ) ^ k)) + M < maxPartialNorm Wfin ω} :=
          measureReal_mono hB_sub (measure_ne_top μ _)
      _ ≤ (μ.real {ω | δ * A ((2 : ℝ) ^ k) < maxPartialNorm Wfin ω}) ^ 2 := by
          rw [hsingle_zero, zero_add] at hHJ; exact hHJ
      _ ≤ (moriDyadicVar X A μ ε k / δ ^ 2) ^ 2 :=
          pow_le_pow_left₀ measureReal_nonneg hkol_bound 2
  have hsum_var := summable_dyadic_second_moment_sq hIID hnonneg hx₀ hα hK hA_pos hA_mono
    hA_reg hA_double hJ2 hε1
  have hsum_rhs : Summable (fun k : ℕ ↦ (moriDyadicVar X A μ ε k / δ ^ 2) ^ 2) := by
    rw [show (fun k : ℕ ↦ (moriDyadicVar X A μ ε k / δ ^ 2) ^ 2) =
      fun k ↦ (δ ^ 4)⁻¹ * (moriDyadicVar X A μ ε k) ^ 2 by ext k; ring]
    exact hsum_var.mul_left _
  have hsum_B : Summable (fun k : ℕ ↦ μ.real (B k)) :=
    (summable_nat_add_iff k₀).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hB_le (k + k₀) (Nat.le_add_left k₀ k)) ((summable_nat_add_iff k₀).mpr hsum_rhs))
  refine (ae_eventually_not_mem_of_summable hsum_B).mono
    fun ω ⟨K₀, hK₀⟩ ↦ ⟨K₀, fun k hk n hn ↦ ?_⟩
  have hnot := hK₀ k hk; dsimp [B] at hnot; push Not at hnot; exact hnot n hn

end MoriHelpers

section MainTheorems

/-- Mori's lightly trimmed strong law of large numbers (removing the single sample maximum) with
non-strict truncated expectation centering `moriTruncMean`. -/
theorem tendsto_trimmedSum_sub_moriTruncMean_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} {X : ℕ → Ω → ℝ} (hIID : ProbabilityTheory.IsIIDSample X ν μ)
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ X 0 ω) {A : ℝ → ℝ} {x₀ α K : ℝ} (hx₀ : 1 ≤ x₀)
    (hα : α ∈ Set.Ioo 0 2) (hK : 0 < K) (hA_pos : ∀ t ≥ x₀, 0 < A t)
    (hA_mono : MonotoneOn A (Set.Ici x₀))
    (hA_top : Filter.Tendsto A Filter.atTop Filter.atTop)
    (hA_reg : MonotoneOn (fun t ↦ A t * t ^ (-(1 / α))) (Set.Ici x₀))
    (hA_double : ∀ t ≥ x₀, A (2 * t) ≤ K * A t)
    (hJ2 : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t * (μ.real {ω | A t < X 0 ω}) ^ 2) (Set.Ici x₀) volume) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n : ℕ ↦ (partialSumReal X n ω - partialMaxReal X n ω) / A (n : ℝ) -
        moriTruncMean X A μ n)
      Filter.atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_ge_atTop x₀)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hA_top.eventually_ge_atTop (1 : ℝ))
  have hae_m : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N,
      |(partialSumReal X n ω - partialMaxReal X n ω) / A (n : ℝ) - moriTruncMean X A μ n| ≤
        6 / ((m : ℝ) + 1) := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hae_ex := ae_eventually_atMostOne_exceed hIID hx₀ hα hA_pos hA_mono hA_reg hJ2 hε_pos
    have hae_sum := ae_eventually_norm_sum_centered_le hIID hnonneg hx₀ hα hK hA_pos hA_mono
      hA_reg hA_double hJ2 hε_pos hε_le hε_pos
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp
      (tendsto_dyadic_mul_tail_zero hx₀ hα hA_pos hA_mono hA_reg hJ2 hε_pos))
      (ε / 2) (half_pos hε_pos)
    filter_upwards [ae_nonneg_all hIID hnonneg, hae_ex, hae_sum] with ω hnn ⟨K₂, hK₂⟩ ⟨K₃, hK₃⟩
    let K_all := max (max k₀ K₁) (max K₂ K₃)
    refine ⟨max (2 ^ K_all) ⌈N₀⌉₊, fun n hn ↦ ?_⟩
    have hn_ge_pow : 2 ^ K_all ≤ n := le_trans (le_max_left _ _) hn
    have hAn_ge1 : 1 ≤ A (n : ℝ) := hN₀ (n : ℝ)
      (le_trans (Nat.le_ceil N₀) (by exact_mod_cast le_trans (le_max_right _ _) hn))
    have hAn_pos : 0 < A (n : ℝ) := lt_of_lt_of_le zero_lt_one hAn_ge1
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos two_pos) hn_ge_pow
    let k := Nat.log 2 n
    have hk_le : k₀ ≤ k ∧ K₁ ≤ k ∧ K₂ ≤ k ∧ K₃ ≤ k := by
      have h := Nat.le_log_of_pow_le one_lt_two hn_ge_pow; refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    have h2k_le_n : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
    have hn_lt_2k1 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    have hx₀_2k : x₀ ≤ (2 : ℝ) ^ k :=
      le_trans (hk₀ k₀ le_rfl) (pow_le_pow_right₀ one_le_two hk_le.1)
    have h2k_le_nR : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h2k_le_n
    have hA2k_pos : 0 < A ((2 : ℝ) ^ k) := hA_pos _ hx₀_2k
    have hA2k_le_An : A ((2 : ℝ) ^ k) ≤ A (n : ℝ) :=
      hA_mono hx₀_2k (le_trans hx₀_2k h2k_le_nR) h2k_le_nR
    let c := ε * A ((2 : ℝ) ^ k)
    have hc_nn : 0 ≤ c := mul_nonneg hε_pos.le hA2k_pos.le
    have htrim := trimmed_sub_truncSum_le h2k_le_n hn_lt_2k1 hc_nn
      (fun i _ ↦ hnn i) (hK₂ k hk_le.2.2.1)
    have hcent := hK₃ k hk_le.2.2.2 n hn_lt_2k1.le
    let μc : ℝ := ∫ ω', (if X 0 ω' ≤ c then X 0 ω' else 0) ∂μ
    let μn : ℝ := ∫ ω', (if X 0 ω' ≤ A (n : ℝ) then X 0 ω' else 0) ∂μ
    have hsum_eq : ∑ i ∈ Finset.range n, ((if X i ω ≤ c then X i ω else 0) - μc) =
        (∑ i ∈ Finset.range n, (if X i ω ≤ c then X i ω else 0)) - (n : ℝ) * μc := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_eq] at hcent
    have hgap : |((n : ℝ) * μc) / A (n : ℝ) - moriTruncMean X A μ n| ≤ ε := by
      rw [moriTruncMean_apply]
      have hc_le_An : c ≤ A (n : ℝ) :=
        le_trans (mul_le_of_le_one_left hA2k_pos.le hε_le) hA2k_le_An
      have hdiff := integral_trunc_le_sub_bound (hIID.measurable 0) hnonneg hc_nn hc_le_An
      have hn_le_2k1 : (n : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
        have : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hn_lt_2k1.le
        simpa [pow_succ'] using this
      have hk1_dist := hK₁ k hk_le.2.1
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)] at hk1_dist
      rw [show ((n : ℝ) * μc) / A (n : ℝ) - ((n : ℝ) / A (n : ℝ)) * μn =
          -((n : ℝ) / A (n : ℝ)) * (μn - μc) by ring, neg_mul, abs_neg, abs_mul,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hAn_pos.le), abs_of_nonneg hdiff.1]
      calc ((n : ℝ) / A (n : ℝ)) * (μn - μc)
          ≤ ((n : ℝ) / A (n : ℝ)) * (A (n : ℝ) * μ.real {ω' | c < X 0 ω'}) :=
            mul_le_mul_of_nonneg_left hdiff.2 (div_nonneg (Nat.cast_nonneg _) hAn_pos.le)
        _ = (n : ℝ) * μ.real {ω' | c < X 0 ω'} := by field_simp [hAn_pos.ne']
        _ ≤ (2 * (2 : ℝ) ^ k) * μ.real {ω' | c < X 0 ω'} :=
            mul_le_mul_of_nonneg_right hn_le_2k1 measureReal_nonneg
        _ = 2 * ((2 : ℝ) ^ k * μ.real {ω' | c < X 0 ω'}) := by ring
        _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_left hk1_dist.le (by norm_num)
        _ = ε := by ring
    have htri1 : |((partialSumReal X n ω - partialMaxReal X n ω) -
        ∑ i ∈ Finset.range n, (if X i ω ≤ c then X i ω else 0)) / A (n : ℝ)| ≤ ε := by
      rw [abs_div, abs_of_pos hAn_pos, div_le_iff₀ hAn_pos]
      exact htrim.trans (mul_le_mul_of_nonneg_left hA2k_le_An hε_pos.le)
    have htri2 : |(∑ i ∈ Finset.range n, (if X i ω ≤ c then X i ω else 0) - (n : ℝ) * μc) /
        A (n : ℝ)| ≤ 4 * ε := by
      rw [abs_div, abs_of_pos hAn_pos, div_le_iff₀ hAn_pos]
      exact hcent.trans (by
        linarith [mul_le_mul_of_nonneg_left hA2k_le_An (show 0 ≤ 4 * ε by positivity)])
    rw [show (partialSumReal X n ω - partialMaxReal X n ω) / A (n : ℝ) - moriTruncMean X A μ n =
      ((partialSumReal X n ω - partialMaxReal X n ω) -
        ∑ i ∈ Finset.range n, (if X i ω ≤ c then X i ω else 0)) / A (n : ℝ) +
      (∑ i ∈ Finset.range n, (if X i ω ≤ c then X i ω else 0) - (n : ℝ) * μc) / A (n : ℝ) +
      (((n : ℝ) * μc) / A (n : ℝ) - moriTruncMean X A μ n) by ring]
    calc |_ + _ + _|
        ≤ |_ + _| + |(((n : ℝ) * μc) / A (n : ℝ) - moriTruncMean X A μ n)| := abs_add_le _ _
      _ ≤ (|_ / A (n : ℝ)| + |_ / A (n : ℝ)|) +
            |(((n : ℝ) * μc) / A (n : ℝ) - moriTruncMean X A μ n)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (ε + 4 * ε) + ε := add_le_add (add_le_add htri1 htri2) hgap
      _ = 6 / ((m : ℝ) + 1) := by dsimp [ε]; ring
  filter_upwards [ae_all_iff.mpr hae_m] with ω hω
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨m, hm⟩ := exists_nat_gt (6 / η); obtain ⟨N, hN⟩ := hω m
  refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (hN n hn) ?_
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
  exact ((div_lt_iff₀ hη).mp (lt_trans hm (lt_add_one _))).trans_eq (mul_comm _ _)

/-- Mori's lightly trimmed strong law of large numbers with strict truncated expectation centering
`moriTruncMeanLt`. -/
theorem tendsto_trimmedSum_sub_moriTruncMeanLt_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} {X : ℕ → Ω → ℝ} (hIID : ProbabilityTheory.IsIIDSample X ν μ)
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ X 0 ω) {A : ℝ → ℝ} {x₀ α K : ℝ} (hx₀ : 1 ≤ x₀)
    (hα : α ∈ Set.Ioo 0 2) (hK : 0 < K) (hA_pos : ∀ t ≥ x₀, 0 < A t)
    (hA_mono : MonotoneOn A (Set.Ici x₀))
    (hA_top : Filter.Tendsto A Filter.atTop Filter.atTop)
    (hA_reg : MonotoneOn (fun t ↦ A t * t ^ (-(1 / α))) (Set.Ici x₀))
    (hA_double : ∀ t ≥ x₀, A (2 * t) ≤ K * A t)
    (hJ2 : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t * (μ.real {ω | A t < X 0 ω}) ^ 2) (Set.Ici x₀) volume) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n : ℕ ↦ (partialSumReal X n ω - partialMaxReal X n ω) / A (n : ℝ) -
        moriTruncMeanLt X A μ n)
      Filter.atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  have hmain := tendsto_trimmedSum_sub_moriTruncMean_ae hIID hnonneg hx₀ hα hK hA_pos hA_mono
    hA_top hA_reg hA_double hJ2
  have htail := tendsto_nat_mul_tail_zero hx₀ hα hA_pos hA_mono hA_reg hJ2
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hdiff_tend : Tendsto (fun n : ℕ ↦ moriTruncMean X A μ n - moriTruncMeanLt X A μ n)
      atTop (𝓝 0) := by
    have hge : ∀ᶠ n : ℕ in atTop,
        0 ≤ moriTruncMean X A μ n - moriTruncMeanLt X A μ n ∧
        moriTruncMean X A μ n - moriTruncMeanLt X A μ n ≤
          (n : ℝ) * μ.real {ω | (1 / 2 : ℝ) * A (n : ℝ) < X 0 ω} := by
      refine Filter.eventually_atTop.mpr ⟨⌈x₀⌉₊, fun n hn ↦ ?_⟩
      have hAn_pos : 0 < A (n : ℝ) :=
        hA_pos (n : ℝ) (le_trans (Nat.le_ceil x₀) (by exact_mod_cast hn))
      have hint_le := integrable_trunc_le (hIID.measurable 0) hnonneg hAn_pos.le
      have hint_lt := integrable_trunc_lt (hIID.measurable 0) hnonneg hAn_pos.le
      have heq_sub : moriTruncMean X A μ n - moriTruncMeanLt X A μ n = ((n : ℝ) / A (n : ℝ)) *
          ∫ ω, ((if X 0 ω ≤ A (n : ℝ) then X 0 ω else 0) -
            (if X 0 ω < A (n : ℝ) then X 0 ω else 0)) ∂μ := by
        rw [moriTruncMean_apply, moriTruncMeanLt_apply, ← mul_sub, ← integral_sub hint_le hint_lt]
      have hint_nn : 0 ≤ ∫ ω, ((if X 0 ω ≤ A (n : ℝ) then X 0 ω else 0) -
          (if X 0 ω < A (n : ℝ) then X 0 ω else 0)) ∂μ :=
        integral_nonneg_of_ae <| hnonneg.mono fun ω _ ↦ by
          simp only [Pi.zero_apply]; split_ifs <;> linarith
      have hint_ind : Integrable (fun ω ↦
          ({ω | (1 / 2 : ℝ) * A (n : ℝ) < X 0 ω}).indicator (fun _ ↦ A (n : ℝ)) ω) μ :=
        (integrable_const _).indicator ((hIID.measurable 0) measurableSet_Ioi)
      have hint_ub : ∫ ω, ((if X 0 ω ≤ A (n : ℝ) then X 0 ω else 0) -
          (if X 0 ω < A (n : ℝ) then X 0 ω else 0)) ∂μ ≤
          A (n : ℝ) * μ.real {ω | (1 / 2 : ℝ) * A (n : ℝ) < X 0 ω} := by
        refine (integral_mono_ae (hint_le.sub hint_lt) hint_ind ?_).trans_eq
          (integral_indicator_gt_const (hIID.measurable 0) _ (A (n : ℝ)))
        filter_upwards [hnonneg] with ω _; dsimp only [Pi.sub_apply]
        by_cases hgt : (1 / 2 : ℝ) * A (n : ℝ) < X 0 ω
        · rw [Set.indicator_of_mem hgt]; split_ifs <;> linarith [hAn_pos]
        · rw [Set.indicator_of_notMem hgt]
          have hlt_An : X 0 ω < A (n : ℝ) := by linarith [le_of_not_gt hgt]
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hlt_An.le hnot,
            ite_eq_left_iff.mpr fun hnot ↦ absurd hlt_An hnot, sub_self]
      rw [heq_sub]
      refine ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) hAn_pos.le) hint_nn,
        (mul_le_mul_of_nonneg_left hint_ub
          (div_nonneg (Nat.cast_nonneg _) hAn_pos.le)).trans_eq ?_⟩
      field_simp [hAn_pos.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (hge.mono fun _ h ↦ h.1) (hge.mono fun _ h ↦ h.2)
  filter_upwards [hmain] with ω hω
  rw [show (fun n : ℕ ↦ (partialSumReal X n ω - partialMaxReal X n ω) / A (n : ℝ) -
      moriTruncMeanLt X A μ n) = fun n : ℕ ↦
      ((partialSumReal X n ω - partialMaxReal X n ω) / A (n : ℝ) - moriTruncMean X A μ n) +
        (moriTruncMean X A μ n - moriTruncMeanLt X A μ n) by ext n; ring]
  simpa using hω.add hdiff_tend

/-- Mori's lightly trimmed strong law of large numbers with conditional expectation centering
`moriCondMean`. -/
theorem tendsto_trimmedSum_sub_moriCondMean_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} {X : ℕ → Ω → ℝ} (hIID : ProbabilityTheory.IsIIDSample X ν μ)
    (hnonneg : ∀ᵐ ω ∂μ, 0 ≤ X 0 ω) {A : ℝ → ℝ} {x₀ α K : ℝ} (hx₀ : 1 ≤ x₀)
    (hα : α ∈ Set.Ioo 0 2) (hK : 0 < K) (hA_pos : ∀ t ≥ x₀, 0 < A t)
    (hA_mono : MonotoneOn A (Set.Ici x₀))
    (hA_top : Filter.Tendsto A Filter.atTop Filter.atTop)
    (hA_reg : MonotoneOn (fun t ↦ A t * t ^ (-(1 / α))) (Set.Ici x₀))
    (hA_double : ∀ t ≥ x₀, A (2 * t) ≤ K * A t)
    (hJ2 : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ t * (μ.real {ω | A t < X 0 ω}) ^ 2) (Set.Ici x₀) volume) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun n : ℕ ↦ (partialSumReal X n ω - partialMaxReal X n ω) / A (n : ℝ) -
        moriCondMean X A μ n)
      Filter.atTop (𝓝 0) := by
  have : IsProbabilityMeasure μ := hIID.isProbabilityMeasure_left
  have hlt := tendsto_trimmedSum_sub_moriTruncMeanLt_ae hIID hnonneg hx₀ hα hK hA_pos hA_mono
    hA_top hA_reg hA_double hJ2
  have htail := tendsto_nat_mul_tail_zero hx₀ hα hA_pos hA_mono hA_reg hJ2
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hcompl_le : ∀ n : ℕ, 0 < A (n : ℝ) →
      1 - μ.real {ω | X 0 ω < A (n : ℝ)} ≤ μ.real {ω | (1 / 2 : ℝ) * A (n : ℝ) < X 0 ω} := by
    intro n _
    rw [← probReal_compl_eq_one_sub (s := {ω | X 0 ω < A (n : ℝ)})
        ((hIID.measurable 0) measurableSet_Iio),
      show {ω | X 0 ω < A (n : ℝ)}ᶜ = {ω | A (n : ℝ) ≤ X 0 ω} by ext ω; simp [not_lt]]
    exact measureReal_mono
      (fun ω (hω : A (n : ℝ) ≤ X 0 ω) ↦ lt_of_lt_of_le (by linarith) hω) (measure_ne_top μ _)
  have hcompl_tend : Tendsto (fun n : ℕ ↦ 1 - μ.real {ω | X 0 ω < A (n : ℝ)}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Eventually.of_forall fun _ ↦ sub_nonneg.mpr measureReal_le_one)
      (Filter.eventually_atTop.mpr ⟨max 1 ⌈x₀⌉₊, fun n hn ↦ ?_⟩)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
    have hAn_pos : 0 < A (n : ℝ) := hA_pos (n : ℝ)
      (le_trans (Nat.le_ceil x₀) (by exact_mod_cast le_trans (le_max_right _ _) hn))
    exact (hcompl_le n hAn_pos).trans (le_mul_of_one_le_left measureReal_nonneg hn1)
  have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < μ.real {ω | X 0 ω < A (n : ℝ)} := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hcompl_tend) (1 / 2) (by norm_num)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)] at h; linarith
  have hdiff_tend : Tendsto (fun n : ℕ ↦ moriCondMean X A μ n - moriTruncMeanLt X A μ n)
      atTop (𝓝 0) := by
    have hge : ∀ᶠ n : ℕ in atTop,
        0 ≤ moriCondMean X A μ n - moriTruncMeanLt X A μ n ∧
        moriCondMean X A μ n - moriTruncMeanLt X A μ n ≤
          (n : ℝ) * μ.real {ω | (1 / 2 : ℝ) * A (n : ℝ) < X 0 ω} := by
      filter_upwards [Filter.eventually_atTop.mpr ⟨⌈x₀⌉₊, fun n hn ↦ hn⟩, hpos_ev] with
        n hn hp_pos
      have hAn_pos : 0 < A (n : ℝ) :=
        hA_pos (n : ℝ) (le_trans (Nat.le_ceil x₀) (by exact_mod_cast hn))
      let p := μ.real {ω | X 0 ω < A (n : ℝ)}
      let I := ∫ ω, (if X 0 ω < A (n : ℝ) then X 0 ω else 0) ∂μ
      have hint_lt := integrable_trunc_lt (hIID.measurable 0) hnonneg hAn_pos.le
      have hI_nn : 0 ≤ I := integral_nonneg_of_ae <| hnonneg.mono fun ω _ ↦ by
        simp only [Pi.zero_apply]; split_ifs <;> linarith
      have hint_ind : Integrable
          (fun ω ↦ ({ω | X 0 ω < A (n : ℝ)}).indicator (fun _ ↦ A (n : ℝ)) ω) μ :=
        (integrable_const _).indicator ((hIID.measurable 0) measurableSet_Iio)
      have hI_le : I ≤ A (n : ℝ) * p := by
        refine (integral_mono_ae hint_lt hint_ind ?_).trans_eq
          (integral_indicator_lt_const (hIID.measurable 0) _ (A (n : ℝ)))
        filter_upwards [hnonneg] with ω _
        by_cases h1 : X 0 ω < A (n : ℝ)
        · rw [Set.indicator_of_mem h1, ite_eq_left_iff.mpr fun hnot ↦ absurd h1 hnot]; exact h1.le
        · rw [Set.indicator_of_notMem h1, ite_eq_right_iff.mpr fun hlt' ↦ absurd hlt' h1]
      have hdiff_eq : moriCondMean X A μ n - moriTruncMeanLt X A μ n =
          ((n : ℝ) / A (n : ℝ)) * (I / p) * (1 - p) := by
        rw [moriCondMean_apply, moriTruncMeanLt_apply]
        change ((n : ℝ) / A (n : ℝ)) * (I / p) - ((n : ℝ) / A (n : ℝ)) * I =
          ((n : ℝ) / A (n : ℝ)) * (I / p) * (1 - p)
        field_simp [show p ≠ 0 from hp_pos.ne']
      rw [hdiff_eq]
      refine ⟨mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hAn_pos.le)
        (div_nonneg hI_nn hp_pos.le)) (sub_nonneg.mpr measureReal_le_one), ?_⟩
      refine (mul_le_mul (mul_le_mul_of_nonneg_left ((div_le_iff₀ hp_pos).mpr hI_le)
          (div_nonneg (Nat.cast_nonneg _) hAn_pos.le)) (hcompl_le n hAn_pos)
          (sub_nonneg.mpr measureReal_le_one)
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hAn_pos.le) hAn_pos.le)).trans_eq ?_
      field_simp [hAn_pos.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (hge.mono fun _ h ↦ h.1) (hge.mono fun _ h ↦ h.2)
  filter_upwards [hlt] with ω hω
  rw [show (fun n : ℕ ↦ (partialSumReal X n ω - partialMaxReal X n ω) / A (n : ℝ) -
      moriCondMean X A μ n) = fun n : ℕ ↦
      ((partialSumReal X n ω - partialMaxReal X n ω) / A (n : ℝ) - moriTruncMeanLt X A μ n) -
        (moriCondMean X A μ n - moriTruncMeanLt X A μ n) by ext n; ring]
  simpa using hω.sub hdiff_tend

end MainTheorems

end

end Papers.arxiv_2110_01132
