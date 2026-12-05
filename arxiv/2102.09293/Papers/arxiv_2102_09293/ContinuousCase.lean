module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Arnal, "Convolution of a symmetric
   log-concave distribution and a symmetric bimodal distribution can have any number of modes",
   arXiv:2102.09293, https://arxiv.org/abs/2102.09293, DOI:
   https://doi.org/10.1016/j.spl.2021.109082. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09293.BimodalApprox
public import Papers.arxiv_2102_09293.LogConcaveApprox

/-!
# Convolution of Smooth Symmetric Log-Concave and Bimodal Distributions

This module completes the formalization of Section 4 (`ContinuousCase.tex`) and proves the
continuous main existence result (`Introduction.tex`, ``) of Charles Arnal's
paper *Convolution of a symmetric log-concave distribution and a symmetric bimodal distribution can
have any number of modes* (`arXiv:2102.09293`).

Combining the `L¹` convergence of the super-Gaussian smooth symmetric log-concave densities
`smoothLogConcaveDensity n N` (`f_n^N`) to `stepExtend (discreteLogConcavePMF n)` (`\Phi(p_n)`) with
the `L¹` convergence and uniform boundedness of the smooth symmetric bimodal densities
`smoothBimodalDensity n N` (`g_n^N`) to `stepExtend (discreteBimodalPMF n)` (`\Phi(q_n)`), we prove
that `f_n^N ⋆ g_n^N` converges uniformly on `ℝ` to `\Phi(p_n) ⋆ \Phi(q_n)` and uniformly on `ℤ` to
the discrete convolution `p_n * q_n`. For sufficiently large `N`, the `n` strict integer peaks of
`p_n * q_n` transfer to `f_n^N ⋆ g_n^N`, yielding at least `n` continuous modes on `ℝ`. We deduce
both the smooth density formulation and the absolutely continuous probability-measure formulation of
the main continuous result, together with concrete multi-modal instances for the paper's illustrated
even (`n = 6`) and odd (`n = 7`) examples.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2102_09293`:

- **Uniform convergence of smooth convolutions**:
  `tendsto_sSup_convolution_smoothLogConcave_bimodal`,
  `tendstoUniformly_convolution_smoothLogConcave_bimodal`,
  `tendstoUniformly_intCast_convolution_smoothLogConcave_bimodal`.
- **Eventual mode-count lower bound**:
  `eventually_strict_peaks_convolution_smoothLogConcave_bimodal`,
  `eventually_le_encard_continuousModes_convolution`.
- **Main continuous existence theorems and illustrated instances**:
  `exists_smooth_even_logConcave_and_bimodal_le_modes`,
  `exists_ac_probabilityMeasures_logConcave_and_bimodal_le_modes`,
  `discrete_and_continuous_six_modes`, `discrete_and_continuous_seven_modes`.

## Source correspondence

- `Introduction.tex` (``,
  `arXiv:2102.09293`): `exists_smooth_even_logConcave_and_bimodal_le_modes`,
  `exists_ac_probabilityMeasures_logConcave_and_bimodal_le_modes`.
- `ContinuousCase.tex` (``,
  `arXiv:2102.09293`): `tendsto_sSup_convolution_smoothLogConcave_bimodal`,
  `tendstoUniformly_convolution_smoothLogConcave_bimodal`,
  `tendstoUniformly_intCast_convolution_smoothLogConcave_bimodal`,
  `eventually_strict_peaks_convolution_smoothLogConcave_bimodal`,
  `eventually_le_encard_continuousModes_convolution`.
- `DiscreteCase.tex` (``,
  ``, ``, `arXiv:2102.09293`):
  `discrete_and_continuous_six_modes`, `discrete_and_continuous_seven_modes`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace Papers.arxiv_2102_09293

/-! ### 1. Uniform Convergence of `f_n^N ⋆ g_n^N` -/

section UniformConvergence

private lemma bddAbove_abs_convolution_smoothLogConcave_bimodal {n N : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) :
    BddAbove (Set.range fun x : ℝ ↦
      |(smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          smoothBimodalDensity n N) x -
        (stepExtend (discreteLogConcavePMF n) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          stepExtend (discreteBimodalPMF n)) x|) :=
  bddAbove_range_abs_convolution_sub_convolution
    (integrable_smoothLogConcaveDensity hn hN)
    (isProbabilityDensity_stepExtend (isDiscretePMF_discreteLogConcavePMF hn)).integrable
    (isProbabilityDensity_smoothBimodalDensity hn N).integrable
    (isProbabilityDensity_stepExtend (isDiscretePMF_discreteBimodalPMF hn)).integrable
    (abs_smoothBimodalDensity_le hn N)
    (abs_stepExtend_discreteLogConcavePMF_le hn)

/-- As `N → ∞`, the uniform norm (`sSup`) of the difference between
`smoothLogConcaveDensity n N ⋆ smoothBimodalDensity n N` and
`stepExtend (discreteLogConcavePMF n) ⋆ stepExtend (discreteBimodalPMF n)` tends to `0` for every
`1 ≤ n`. -/
theorem tendsto_sSup_convolution_smoothLogConcave_bimodal {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun N : ℕ ↦ sSup (Set.range fun x : ℝ ↦
      |(smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          smoothBimodalDensity n N) x -
        (stepExtend (discreteLogConcavePMF n) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          stepExtend (discreteBimodalPMF n)) x|)) atTop (𝓝 0) := by
  let U : ℕ → ℝ := fun N ↦
    2 * (∫ t : ℝ, |smoothLogConcaveDensity n N t - stepExtend (discreteLogConcavePMF n) t|) +
      (2 * logConcaveScale n)⁻¹ *
        (∫ t : ℝ, |smoothBimodalDensity n N t - stepExtend (discreteBimodalPMF n) t|)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h1 := (tendsto_l1_smoothLogConcaveDensity hn).const_mul 2
    have h2 := (tendsto_l1_smoothBimodalDensity hn).const_mul (2 * logConcaveScale n)⁻¹
    simpa [U] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact (abs_nonneg _).trans
      (le_csSup (bddAbove_abs_convolution_smoothLogConcave_bimodal hn hN) ⟨0, rfl⟩)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact sSup_abs_convolution_sub_convolution_le
      (integrable_smoothLogConcaveDensity hn hN)
      (isProbabilityDensity_stepExtend (isDiscretePMF_discreteLogConcavePMF hn)).integrable
      (isProbabilityDensity_smoothBimodalDensity hn N).integrable
      (isProbabilityDensity_stepExtend (isDiscretePMF_discreteBimodalPMF hn)).integrable
      (abs_smoothBimodalDensity_le hn N)
      (abs_stepExtend_discreteLogConcavePMF_le hn)

/-- For `1 ≤ n`, the smooth convolutions `smoothLogConcaveDensity n N ⋆ smoothBimodalDensity n N`
converge uniformly on `ℝ` to
`stepExtend (discreteLogConcavePMF n) ⋆ stepExtend (discreteBimodalPMF n)` as `N → ∞`. -/
theorem tendstoUniformly_convolution_smoothLogConcave_bimodal {n : ℕ} (hn : 1 ≤ n) :
    TendstoUniformly
      (fun N : ℕ ↦ smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        smoothBimodalDensity n N)
      (stepExtend (discreteLogConcavePMF n) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        stepExtend (discreteBimodalPMF n)) atTop := by
  have hsSup := tendsto_sSup_convolution_smoothLogConcave_bimodal hn
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, (tendsto_order.mp hsSup).2 ε hε] with N hN hlt x
  rw [Real.dist_eq, abs_sub_comm]
  exact (le_csSup (bddAbove_abs_convolution_smoothLogConcave_bimodal hn hN) ⟨x, rfl⟩).trans_lt hlt

/-- Restricting `smoothLogConcaveDensity n N ⋆ smoothBimodalDensity n N` to `ℤ` yields uniform
convergence to the discrete convolution `intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)`
as `N → ∞` for `1 ≤ n`. -/
theorem tendstoUniformly_intCast_convolution_smoothLogConcave_bimodal {n : ℕ} (hn : 1 ≤ n) :
    TendstoUniformly
      (fun N : ℕ ↦ fun m : ℤ ↦
        (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          smoothBimodalDensity n N) (m : ℝ))
      (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n)) atTop := by
  have hcomp : TendstoUniformly
      (fun N : ℕ ↦ fun m : ℤ ↦
        (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          smoothBimodalDensity n N) (m : ℝ))
      (fun m : ℤ ↦
        (stepExtend (discreteLogConcavePMF n) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          stepExtend (discreteBimodalPMF n)) (m : ℝ)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp
      (tendstoUniformly_convolution_smoothLogConcave_bimodal hn) ε hε] with N hN m
    exact hN (m : ℝ)
  have heq : (fun m : ℤ ↦
      (stepExtend (discreteLogConcavePMF n) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        stepExtend (discreteBimodalPMF n)) (m : ℝ)) =
      intConv (discreteLogConcavePMF n) (discreteBimodalPMF n) :=
    funext (stepExtend_convolution_intCast (support_discreteLogConcavePMF_finite n)
      (support_discreteBimodalPMF_finite n))
  exact heq ▸ hcomp

end UniformConvergence

/-! ### 2. Eventual `≥ n` Continuous Modes of `f_n^N ⋆ g_n^N` -/

section EventualModes

/-- For `1 ≤ n` and all sufficiently large `N`, the smooth convolution
`smoothLogConcaveDensity n N ⋆ smoothBimodalDensity n N` strictly exceeds its endpoint values at
each of the `n` odd-offset integer peak positions `-n + 2i + 1` (`0 ≤ i < n`). -/
theorem eventually_strict_peaks_convolution_smoothLogConcave_bimodal {n : ℕ} (hn : 1 ≤ n) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, i < n →
      (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          smoothBimodalDensity n N) (-(n : ℝ) + 2 * (i : ℝ)) <
        (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          smoothBimodalDensity n N) (-(n : ℝ) + 2 * (i : ℝ) + 1) ∧
      (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          smoothBimodalDensity n N) (-(n : ℝ) + 2 * (i : ℝ) + 2) <
        (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          smoothBimodalDensity n N) (-(n : ℝ) + 2 * (i : ℝ) + 1) := by
  have hunif := tendstoUniformly_intCast_convolution_smoothLogConcave_bimodal hn
  have hpt : ∀ m : ℤ, Tendsto
      (fun N : ℕ ↦ (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        smoothBimodalDensity n N) (m : ℝ))
      atTop (𝓝 (intConv (discreteLogConcavePMF n) (discreteBimodalPMF n) m)) :=
    fun m ↦ hunif.tendsto_at m
  have hall : ∀ i ∈ Finset.range n, ∀ᶠ N : ℕ in atTop,
      (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          smoothBimodalDensity n N) (-(n : ℝ) + 2 * (i : ℝ)) <
        (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          smoothBimodalDensity n N) (-(n : ℝ) + 2 * (i : ℝ) + 1) ∧
      (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          smoothBimodalDensity n N) (-(n : ℝ) + 2 * (i : ℝ) + 2) <
        (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          smoothBimodalDensity n N) (-(n : ℝ) + 2 * (i : ℝ) + 1) := by
    intro i hi
    obtain ⟨hL, hR⟩ := intConv_discreteLogConcave_bimodal_lt_peak hn (Finset.mem_range.mp hi)
    let m₀ : ℤ := -(n : ℤ) + 2 * (i : ℤ)
    let m₁ : ℤ := -(n : ℤ) + 2 * (i : ℤ) + 1
    let m₂ : ℤ := -(n : ℤ) + 2 * (i : ℤ) + 2
    have hL_ev := (hpt m₀).eventually_lt (hpt m₁) hL
    have hR_ev := (hpt m₂).eventually_lt (hpt m₁) hR
    filter_upwards [hL_ev, hR_ev] with N hLN hRN
    exact ⟨by simpa [m₀, m₁] using hLN, by simpa [m₂, m₁] using hRN⟩
  filter_upwards [Filter.eventually_all_finset (Finset.range n) |>.mpr hall] with N hN i hi
  exact hN i (Finset.mem_range.mpr hi)

/-- For `1 ≤ n` and all sufficiently large `N`, `1 ≤ N` and the smooth convolution
`smoothLogConcaveDensity n N ⋆ smoothBimodalDensity n N` has at least `n` continuous modes on
`ℝ`. -/
theorem eventually_le_encard_continuousModes_convolution {n : ℕ} (hn : 1 ≤ n) :
    ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧
        (n : ℕ∞) ≤
          (continuousModes
            (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
              smoothBimodalDensity n N)).encard := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_strict_peaks_convolution_smoothLogConcave_bimodal hn] with N hN hpeaks
  have hcont : Continuous
      (smoothLogConcaveDensity n N ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        smoothBimodalDensity n N) :=
    continuous_convolution_of_integrable_of_bdd
      (integrable_smoothLogConcaveDensity hn hN)
      (contDiff_smoothBimodalDensity n N).continuous
      (abs_smoothBimodalDensity_le hn N)
  exact ⟨hN, le_encard_continuousModes_of_strict_peaks hcont hpeaks⟩

end EventualModes

/-! ### 3. Main Continuous Convolution Existence Theorems and Illustrated Examples -/

section MainTheorem

/-- For every integer `n ≥ 1`, there exist a smooth symmetric log-concave probability density `f`
on `ℝ` (which is strictly and continuously `1`-modal) and a smooth symmetric probability density
`g` on `ℝ` that is strictly and continuously `2`-modal such that their convolution `f ⋆ g` has at
least `n` continuous modes. -/
theorem exists_smooth_even_logConcave_and_bimodal_le_modes {n : ℕ} (hn : 1 ≤ n) :
    ∃ f g : ℝ → ℝ,
      ContDiff ℝ ∞ f ∧ f.Even ∧ MeasureTheory.IsLogConcaveDensity f ∧
      IsStrictlyNModal 1 f ∧ IsContinuousNModal 1 f ∧
      InformationTheory.IsProbabilityDensity g ∧ ContDiff ℝ ∞ g ∧ g.Even ∧
      IsStrictlyNModal 2 g ∧ IsContinuousNModal 2 g ∧
      (n : ℕ∞) ≤ (continuousModes (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g)).encard := by
  obtain ⟨N, hN, hmodes⟩ := (eventually_le_encard_continuousModes_convolution hn).exists
  exact ⟨smoothLogConcaveDensity n N, smoothBimodalDensity n N,
    contDiff_smoothLogConcaveDensity hn hN, even_smoothLogConcaveDensity n N,
    isLogConcaveDensity_smoothLogConcaveDensity hn hN,
    isStrictlyNModal_smoothLogConcaveDensity hn hN,
    isContinuousNModal_smoothLogConcaveDensity hn hN,
    isProbabilityDensity_smoothBimodalDensity hn N, contDiff_smoothBimodalDensity n N,
    even_smoothBimodalDensity n N, isStrictlyNModal_smoothBimodalDensity hn N,
    isContinuousNModal_smoothBimodalDensity hn N, hmodes⟩

/-- Absolutely continuous probability-measure formulation: for every integer `n ≥ 1`, there exist
probability measures `μ` and `ν` on `ℝ` that are absolutely continuous with respect to Lebesgue
measure `volume`, with smooth symmetric log-concave unimodal density `f` and smooth symmetric
strictly bimodal density `g`, such that `μ ∗ ν` has density `f ⋆ g` with at least `n` continuous
modes. -/
theorem exists_ac_probabilityMeasures_logConcave_and_bimodal_le_modes {n : ℕ} (hn : 1 ≤ n) :
    ∃ (μ ν : Measure ℝ) (f g : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ μ ≪ volume ∧
      μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
      ContDiff ℝ ∞ f ∧ f.Even ∧ MeasureTheory.IsLogConcaveDensity f ∧
      IsContinuousNModal 1 f ∧
      IsProbabilityMeasure ν ∧ ν ≪ volume ∧
      ν = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) ∧
      InformationTheory.IsProbabilityDensity g ∧ ContDiff ℝ ∞ g ∧ g.Even ∧
      IsStrictlyNModal 2 g ∧ IsContinuousNModal 2 g ∧
      μ ∗ ν = volume.withDensity
        (fun x ↦ ENNReal.ofReal ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) x)) ∧
      (n : ℕ∞) ≤ (continuousModes (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g)).encard := by
  obtain ⟨f, g, hf_smooth, hf_even, hf_lc, _, hf_1mod,
    hg_prob, hg_smooth, hg_even, hg_s2mod, hg_2mod, hmodes⟩ :=
    exists_smooth_even_logConcave_and_bimodal_le_modes hn
  have hf_prob : InformationTheory.IsProbabilityDensity f := hf_lc.isProbabilityDensity
  refine ⟨volume.withDensity (fun x ↦ ENNReal.ofReal (f x)),
    volume.withDensity (fun x ↦ ENNReal.ofReal (g x)), f, g,
    hf_prob.isProbabilityMeasure_withDensity, withDensity_absolutelyContinuous volume _, rfl,
    hf_smooth, hf_even, hf_lc, hf_1mod,
    hg_prob.isProbabilityMeasure_withDensity, withDensity_absolutelyContinuous volume _, rfl,
    hg_prob, hg_smooth, hg_even, hg_s2mod, hg_2mod,
    conv_withDensity_eq_withDensity_convolution hf_prob hg_prob
      hf_smooth.continuous.measurable hg_smooth.continuous.measurable,
    hmodes⟩

/-- Concrete multi-modal benchmark for the illustrated even case `n = 6`: the discrete symmetric
log-concave law `p₆` and discrete symmetric bimodal law `q₆` (with modes `{-5}` and `{5}`) have a
`6`-modal discrete convolution `p₆ * q₆`, and there exist smooth symmetric log-concave and bimodal
densities on `ℝ` whose convolution has at least `6` continuous modes. -/
theorem discrete_and_continuous_six_modes :
    IsDiscretePMF (discreteLogConcavePMF 6) ∧
      (discreteLogConcavePMF 6).Even ∧
      IsDiscreteLogConcave (discreteLogConcavePMF 6) ∧
      IsDiscretePMF (discreteBimodalPMF 6) ∧
      (discreteBimodalPMF 6).Even ∧
      discreteModes (discreteBimodalPMF 6) = {{-5}, {5}} ∧
      IsDiscreteNModal 6 (intConv (discreteLogConcavePMF 6) (discreteBimodalPMF 6)) ∧
      ∃ f g : ℝ → ℝ,
        ContDiff ℝ ∞ f ∧ f.Even ∧ MeasureTheory.IsLogConcaveDensity f ∧
        InformationTheory.IsProbabilityDensity g ∧ ContDiff ℝ ∞ g ∧ g.Even ∧
        IsStrictlyNModal 2 g ∧
        (6 : ℕ∞) ≤ (continuousModes (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g)).encard := by
  have hn : 1 ≤ (6 : ℕ) := by decide
  have hmodes6 : discreteModes (discreteBimodalPMF 6) = {{-5}, {5}} := by
    rw [discreteModes_discreteBimodalPMF hn, bimodalPeakPos_even (by decide) ⟨3, rfl⟩]; norm_num
  obtain ⟨f, g, hf_s, hf_e, hf_lc, _, _, hg_p, hg_s, hg_e, hg_2, _, hconv⟩ :=
    exists_smooth_even_logConcave_and_bimodal_le_modes hn
  exact ⟨isDiscretePMF_discreteLogConcavePMF hn, even_discreteLogConcavePMF 6,
    isDiscreteLogConcave_discreteLogConcavePMF hn, isDiscretePMF_discreteBimodalPMF hn,
    even_discreteBimodalPMF 6, hmodes6, isDiscreteNModal_intConv_discreteLogConcave_bimodal hn,
    f, g, hf_s, hf_e, hf_lc, hg_p, hg_s, hg_e, hg_2, hconv⟩

/-- Concrete multi-modal benchmark for the illustrated odd case `n = 7`: the discrete symmetric
log-concave law `p₇` and discrete symmetric bimodal law `q₇` (with modes `{-5}` and `{5}`) have a
`7`-modal discrete convolution `p₇ * q₇`, and there exist smooth symmetric log-concave and bimodal
densities on `ℝ` whose convolution has at least `7` continuous modes. -/
theorem discrete_and_continuous_seven_modes :
    IsDiscretePMF (discreteLogConcavePMF 7) ∧
      (discreteLogConcavePMF 7).Even ∧
      IsDiscreteLogConcave (discreteLogConcavePMF 7) ∧
      IsDiscretePMF (discreteBimodalPMF 7) ∧
      (discreteBimodalPMF 7).Even ∧
      discreteModes (discreteBimodalPMF 7) = {{-5}, {5}} ∧
      IsDiscreteNModal 7 (intConv (discreteLogConcavePMF 7) (discreteBimodalPMF 7)) ∧
      ∃ f g : ℝ → ℝ,
        ContDiff ℝ ∞ f ∧ f.Even ∧ MeasureTheory.IsLogConcaveDensity f ∧
        InformationTheory.IsProbabilityDensity g ∧ ContDiff ℝ ∞ g ∧ g.Even ∧
        IsStrictlyNModal 2 g ∧
        (7 : ℕ∞) ≤ (continuousModes (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g)).encard := by
  have hn : 1 ≤ (7 : ℕ) := by decide
  have hmodes7 : discreteModes (discreteBimodalPMF 7) = {{-5}, {5}} := by
    rw [discreteModes_discreteBimodalPMF hn, bimodalPeakPos_odd (by decide) ⟨3, by decide⟩]
    norm_num
  obtain ⟨f, g, hf_s, hf_e, hf_lc, _, _, hg_p, hg_s, hg_e, hg_2, _, hconv⟩ :=
    exists_smooth_even_logConcave_and_bimodal_le_modes hn
  exact ⟨isDiscretePMF_discreteLogConcavePMF hn, even_discreteLogConcavePMF 7,
    isDiscreteLogConcave_discreteLogConcavePMF hn, isDiscretePMF_discreteBimodalPMF hn,
    even_discreteBimodalPMF 7, hmodes7, isDiscreteNModal_intConv_discreteLogConcave_bimodal hn,
    f, g, hf_s, hf_e, hf_lc, hg_p, hg_s, hg_e, hg_2, hconv⟩

end MainTheorem

end Papers.arxiv_2102_09293
