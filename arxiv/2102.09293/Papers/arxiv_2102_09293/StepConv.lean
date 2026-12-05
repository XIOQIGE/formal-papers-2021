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

public import Papers.arxiv_2102_09293.Defs

/-!
# Step-Function Extension and Piecewise-Affine Convolution

This module formalizes the step-function extension `\Phi` (`stepExtend`) and the piecewise-affine
convolution properties from the opening of Section 4 (`ContinuousCase.tex`,
``) of Charles Arnal's paper *Convolution of a symmetric log-concave
distribution and a symmetric bimodal distribution can have any number of modes*
(`arXiv:2102.09293`).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2102_09293`:

- **Step-function extension `\Phi`**: `stepExtend`, `stepExtend_def`, `stepExtend_eq_ceil`,
  `stepExtend_intCast`, `stepExtend_apply_of_mem_Ioc`, `stepExtend_eq_finset_sum`,
  `measurable_stepExtend`, `stepExtend_nonneg`, `abs_stepExtend_le`, `integrable_stepExtend`,
  `integral_stepExtend`, `isProbabilityDensity_stepExtend`, `stepExtend_uniform_symm`.
- **Piecewise-affine convolution and restriction to `ℤ`**:
  `indicator_Ioc_convolution_indicator_Ioc`, `stepExtend_convolution_affine_Icc`,
  `continuous_stepExtend_convolution`, `stepExtend_convolution_intCast`, and their `ℤ → ℤ`
  specializations `stepExtend_int_convolution_affine_Icc`, `continuous_stepExtend_int_convolution`,
  `stepExtend_int_convolution_intCast`, `stepExtend_int_convolution_intCast_finsum`.
- **Mode correspondences and counterexamples**: `IsContinuousPlateauMode`,
  `isContinuousPlateauMode_stepExtend_convolution_iff`,
  `encard_continuousPlateauModes_stepExtend_convolution`,
  `strictLocalMax_stepExtend_convolution_eq`,
  `encard_strictLocalMax_stepExtend_convolution_of_singletons`,
  `encard_continuousModes_stepExtend_convolution_eq_top`,
  `stepExtend_convolution_modes_counterexample_pmf`,
  `stepExtend_convolution_modes_counterexample_int`,
  `strictLocalMax_stepExtend_convolution_eq_empty_counterexample`.

## Source correspondence

- `ContinuousCase.tex` (``,
  `arXiv:2102.09293`): `\Phi(p)` and `\Phi(p)|_{\mathbb{Z}} = p` (`stepExtend`,
  `stepExtend_intCast`); `` (`stepExtend_convolution_affine_Icc`,
  `continuous_stepExtend_convolution`, `stepExtend_convolution_intCast`,
  `stepExtend_int_convolution_affine_Icc`, `continuous_stepExtend_int_convolution`,
  `stepExtend_int_convolution_intCast`, `isContinuousPlateauMode_stepExtend_convolution_iff`,
  `strictLocalMax_stepExtend_convolution_eq`).

## Formalization Notes

In `ContinuousCase.tex` (``, line 12 of `arXiv:2102.09293`), after
establishing that `\Phi(p) *_{\mathbb{R}} \Phi(q)` is continuous, affine on each `[l, l + 1]`, and
restricts to `p *_{\mathbb{Z}} q` on `\mathbb{Z}`, the lemma concludes: *"In particular,
`p *_{\mathbb{Z}} q` and `\Phi(p) *_{\mathbb{R}} \Phi(q)` have the same modes."* (This closing
remark is not used in the proof of the main smooth theorem, which uses only the restriction
identity `(\Phi(p_n) * \Phi(q_n))|_{\mathbb{Z}} = p_n * q_n` on line 88.)

- Under Section 2's pointwise local-maximum definition (`Definitions.tex`, line 5: modes of a
  continuous density `f` are the local maxima of `f`), `\Phi(p) *_{\mathbb{R}} \Phi(q)` has
  compact support whenever `p` and `q` have finite support, so every point outside its support is
  a weak local maximum (`encard_continuousModes_stepExtend_convolution_eq_top`). Even for the
  paper's `n = 1` discrete symmetric log-concave mass function `p₁ = 1_{[-1, 1]} / 3` and
  symmetric bimodal mass function `q₁ = 1_{\{-1, 1\}} / 2` (and their integer-valued multiples
  `\tilde{p}_1, \tilde{q}_1`), `p₁ *_{\mathbb{Z}} q₁` has `1` discrete mode while
  `continuousModes (\Phi(p₁) *_{\mathbb{R}} \Phi(q₁))` is infinite
  (`stepExtend_convolution_modes_counterexample_pmf`,
  `stepExtend_convolution_modes_counterexample_int`).
- Under strict local maxima (`IsStrictLocalMax`), only singleton discrete modes `{m}` lift to
  strict local maxima (`strictLocalMax_stepExtend_convolution_eq`); a multi-point discrete plateau
  mode `{m, ..., m + k}` (`k ≥ 1`) produces a flat interval `[m, m + k]` with no strict local
  maxima (`strictLocalMax_stepExtend_convolution_eq_empty_counterexample`).
- Modeling continuous modes as maximal flat plateau intervals (`IsContinuousPlateauMode`) restores
  an unconditional bijection `[m, m + k] ↔ {m, ..., m + k}` for all finitely supported `p` and `q`
  (`isContinuousPlateauMode_stepExtend_convolution_iff`,
  `encard_continuousPlateauModes_stepExtend_convolution`).
-/

public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped Convolution ENNReal NNReal Topology

namespace Papers.arxiv_2102_09293

/-! ### 1. Step-Function Extension `\Phi` (`stepExtend`) -/

section StepExtend

/-- Step-function extension `\Phi(p)` of `p : ℤ → ℝ` to `ℝ`, taking the value `p k` on each
half-open interval `(k - 1 / 2, k + 1 / 2]`. -/
noncomputable def stepExtend (p : ℤ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℤ, p k * (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator 1 x

theorem stepExtend_def (p : ℤ → ℝ) (x : ℝ) :
    stepExtend p x =
      ∑' k : ℤ, p k * (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator 1 x := (rfl)

private lemma mem_Ioc_sub_half_add_half_iff {k : ℤ} {x : ℝ} :
    x ∈ Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ↔ k = ⌈x - 1 / 2⌉ := by
  rw [Set.mem_Ioc, eq_comm, Int.ceil_eq_iff]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every real `x` lies in the unique unit-length half-open cell centered at `⌈x - 1 / 2⌉`, so
`stepExtend p x = p ⌈x - 1 / 2⌉`. -/
theorem stepExtend_eq_ceil (p : ℤ → ℝ) (x : ℝ) : stepExtend p x = p ⌈x - 1 / 2⌉ := by
  rw [stepExtend_def, tsum_eq_single ⌈x - 1 / 2⌉]
  · rw [Set.indicator_of_mem (mem_Ioc_sub_half_add_half_iff.mpr rfl), Pi.one_apply, mul_one]
  · intro k hk
    rw [Set.indicator_of_notMem (mt mem_Ioc_sub_half_add_half_iff.mp hk), mul_zero]

/-- Restricting `stepExtend p` to `ℤ` recovers `p` (`\Phi(p)|_{\mathbb{Z}} = p`). -/
@[simp, grind =]
theorem stepExtend_intCast (p : ℤ → ℝ) (m : ℤ) : stepExtend p (m : ℝ) = p m := by
  rw [stepExtend_eq_ceil, show ⌈(m : ℝ) - 1 / 2⌉ = m from
    Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩]

/-- On `(k - 1 / 2, k + 1 / 2]`, `stepExtend p` takes the constant value `p k`. -/
theorem stepExtend_apply_of_mem_Ioc {p : ℤ → ℝ} {k : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) : stepExtend p x = p k := by
  rw [stepExtend_eq_ceil, ← mem_Ioc_sub_half_add_half_iff.mp hx]

/-- When `p` is supported inside `S : Finset ℤ`, `stepExtend p x` reduces to the finite sum over
`S`. -/
theorem stepExtend_eq_finset_sum {p : ℤ → ℝ} {S : Finset ℤ}
    (hS : Function.support p ⊆ (S : Set ℤ)) (x : ℝ) :
    stepExtend p x =
      ∑ k ∈ S, p k * (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator 1 x := by
  rw [stepExtend_def, tsum_eq_sum]
  intro k hk
  have hpk : p k = 0 := Function.notMem_support.mp fun hm ↦ hk (hS hm)
  rw [hpk, zero_mul]

/-- For every `p : ℤ → ℝ`, `stepExtend p` is Borel-measurable on `ℝ`. -/
theorem measurable_stepExtend (p : ℤ → ℝ) : Measurable (stepExtend p) := by
  rw [funext (stepExtend_eq_ceil p)]
  refine (measurable_of_countable p).comp (measurable_to_countable' fun k ↦ ?_)
  have hpre : (fun x : ℝ ↦ ⌈x - 1 / 2⌉) ⁻¹' {k} =
      Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm, mem_Ioc_sub_half_add_half_iff]
  exact hpre ▸ measurableSet_Ioc

/-- Nonnegativity of `p` transfers pointwise to `stepExtend p`. -/
theorem stepExtend_nonneg {p : ℤ → ℝ} (hp : ∀ m, 0 ≤ p m) (x : ℝ) : 0 ≤ stepExtend p x := by
  rw [stepExtend_eq_ceil]; exact hp _

/-- Uniform upper bounds on `|p m|` transfer pointwise to `|stepExtend p x|`. -/
theorem abs_stepExtend_le {p : ℤ → ℝ} {M : ℝ} (hp : ∀ m, |p m| ≤ M) (x : ℝ) :
    |stepExtend p x| ≤ M := by
  rw [stepExtend_eq_ceil]; exact hp _

private lemma integrable_indicator_Ioc_half (k : ℤ) :
    Integrable ((Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (1 : ℝ → ℝ)) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))

private lemma integral_indicator_Ioc_half (k : ℤ) :
    ∫ x : ℝ, (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (1 : ℝ → ℝ) x = 1 := by
  rw [integral_indicator_one measurableSet_Ioc, Measure.real_def, Real.volume_Ioc,
    show ((k : ℝ) + 1 / 2) - ((k : ℝ) - 1 / 2) = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one]

/-- Whenever `p` is summable over `ℤ`, `stepExtend p` is Lebesgue integrable on `ℝ`. -/
theorem integrable_stepExtend {p : ℤ → ℝ} (hp : Summable p) :
    Integrable (stepExtend p) volume := by
  refine ⟨(measurable_stepExtend p).aestronglyMeasurable, ?_⟩
  change ∫⁻ x : ℝ, ‖stepExtend p x‖ₑ < ⊤
  have hpt : (fun x : ℝ ↦ ‖stepExtend p x‖ₑ) = fun x ↦ ∑' k : ℤ,
      (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (fun _ ↦ ‖p k‖ₑ) x := by
    ext x; rw [stepExtend_eq_ceil, tsum_eq_single ⌈x - 1 / 2⌉]
    · rw [Set.indicator_of_mem (mem_Ioc_sub_half_add_half_iff.mpr rfl)]
    · intro k hk; rw [Set.indicator_of_notMem (mt mem_Ioc_sub_half_add_half_iff.mp hk)]
  rw [hpt, lintegral_tsum fun k ↦ (measurable_const.indicator measurableSet_Ioc).aemeasurable]
  have heval : ∀ k : ℤ, (∫⁻ x : ℝ, (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator
      (fun _ ↦ ‖p k‖ₑ) x) = (‖p k‖₊ : ℝ≥0∞) := fun k ↦ by
    rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc,
      show ((k : ℝ) + 1 / 2) - ((k : ℝ) - 1 / 2) = 1 by ring, ENNReal.ofReal_one, mul_one,
      eNorm_eq_nnNorm]
  simp_rw [heval]
  exact lt_top_iff_ne_top.mpr
    (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hp.norm))

/-- Whenever `p` is summable over `ℤ`, `∫ x, stepExtend p x = ∑' k, p k`. -/
theorem integral_stepExtend {p : ℤ → ℝ} (hp : Summable p) :
    ∫ x : ℝ, stepExtend p x = ∑' k : ℤ, p k := by
  let f : ℤ → ℝ → ℝ := fun k x ↦ p k * (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator 1 x
  have hf_int : ∀ k : ℤ, Integrable (f k) volume := fun k ↦
    (integrable_indicator_Ioc_half k).const_mul (p k)
  have hf_norm : ∀ k : ℤ, (∫ x : ℝ, ‖f k x‖) = ‖p k‖ := fun k ↦ by
    have hpt : (fun x : ℝ ↦ ‖f k x‖) =
        fun x ↦ ‖p k‖ * (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator 1 x := by
      ext x; by_cases hx : x ∈ Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
      · rw [show f k x = p k * (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator 1 x from rfl,
          Set.indicator_of_mem hx, Pi.one_apply, mul_one, mul_one]
      · rw [show f k x = p k * (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator 1 x from rfl,
          Set.indicator_of_notMem hx, mul_zero, norm_zero, mul_zero]
    rw [hpt, integral_const_mul, integral_indicator_Ioc_half, mul_one]
  have hsum_norm : Summable (fun k : ℤ ↦ ∫ x : ℝ, ‖f k x‖) := by simp_rw [hf_norm]; exact hp.norm
  have hf_eval : ∀ k : ℤ, (∫ x : ℝ, f k x) = p k := fun k ↦ by
    rw [integral_const_mul, integral_indicator_Ioc_half, mul_one]
  exact (integral_tsum_of_summable_integral_norm hf_int hsum_norm).symm.trans (tsum_congr hf_eval)

/-- If `p` is a discrete probability mass function on `ℤ`, then `stepExtend p` is a Lebesgue
probability density on `ℝ`. -/
theorem isProbabilityDensity_stepExtend {p : ℤ → ℝ} (hp : IsDiscretePMF p) :
    InformationTheory.IsProbabilityDensity (stepExtend p) :=
  InformationTheory.isProbabilityDensity_iff.mpr
    ⟨stepExtend_nonneg hp.nonneg, integrable_stepExtend hp.summable,
      (integral_stepExtend hp.summable).trans hp.tsum_eq_one⟩

/-- Extending a constant sequence on `[-k, k] ∩ ℤ` produces the constant indicator of
`(-k - 1 / 2, k + 1 / 2]`. -/
theorem stepExtend_uniform_symm {k : ℕ} {c : ℝ} :
    stepExtend (fun m : ℤ ↦ if -(k : ℤ) ≤ m ∧ m ≤ (k : ℤ) then c else 0) =
      (Set.Ioc (-(k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (fun _ ↦ c) := by
  ext x; rw [stepExtend_eq_ceil]
  set m : ℤ := ⌈x - 1 / 2⌉
  obtain ⟨hm1, hm2⟩ := Set.mem_Ioc.mp (mem_Ioc_sub_half_add_half_iff (k := m).mpr rfl)
  have hiff : (-(k : ℤ) ≤ m ∧ m ≤ (k : ℤ)) ↔ x ∈ Set.Ioc (-(k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
    rw [Set.mem_Ioc]; refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have h1r : -(k : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
      have h2r : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2
      exact ⟨by linarith, by linarith⟩
    · have h1z : -(k : ℤ) - 1 < m := by
        exact_mod_cast (show ((-(k : ℤ) - 1 : ℤ) : ℝ) < (m : ℝ) by push_cast; linarith)
      have h2z : m < (k : ℤ) + 1 := by
        exact_mod_cast (show (m : ℝ) < (((k : ℤ) + 1 : ℤ) : ℝ) by push_cast; linarith)
      omega
  by_cases hx : x ∈ Set.Ioc (-(k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)
  · rw [Set.indicator_of_mem hx, ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hx) h]
  · rw [Set.indicator_of_notMem hx, ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hx]

end StepExtend

/-! ### 2. Piecewise-Affine Convolution and Restriction to `ℤ` (``) -/

section PiecewiseAffineConvolution

private lemma indicator_mul_indicator_ae_eq (j k : ℤ) (x : ℝ) :
    (fun t : ℝ ↦
      (Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)).indicator (1 : ℝ → ℝ) t *
        (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (1 : ℝ → ℝ) (x - t)) =ᵐ[volume]
      (Set.Ioc (max ((j : ℝ) - 1 / 2) (x - (k : ℝ) - 1 / 2))
        (min ((j : ℝ) + 1 / 2) (x - (k : ℝ) + 1 / 2))).indicator (1 : ℝ → ℝ) := by
  let S : Set ℝ :=
    {(j : ℝ) - 1 / 2, (j : ℝ) + 1 / 2, x - (k : ℝ) - 1 / 2, x - (k : ℝ) + 1 / 2}
  have hS_fin : S.Finite := by simp [S]
  have hae : ∀ᵐ t : ℝ ∂volume, t ∉ S :=
    compl_mem_ae_iff.mpr (by simpa using hS_fin.measure_zero volume)
  filter_upwards [hae] with t ht
  simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  obtain ⟨_, _, ht3, ht4⟩ := ht
  have hmem :
      (t ∈ Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2) ∧
        x - t ∈ Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) ↔
      t ∈ Set.Ioc (max ((j : ℝ) - 1 / 2) (x - (k : ℝ) - 1 / 2))
        (min ((j : ℝ) + 1 / 2) (x - (k : ℝ) + 1 / 2)) := by
    simp only [Set.mem_Ioc, max_lt_iff, le_min_iff]
    refine ⟨fun ⟨⟨hj1, hj2⟩, ⟨_, hk2⟩⟩ ↦ ⟨⟨hj1, lt_of_le_of_ne (by linarith) (Ne.symm ht3)⟩,
      ⟨hj2, by linarith⟩⟩, fun ⟨⟨hj1, hk2⟩, ⟨hj2, hk1⟩⟩ ↦
      ⟨⟨hj1, hj2⟩, ⟨lt_of_le_of_ne (by linarith) (fun h ↦ ht4 (by linarith)), by linarith⟩⟩⟩
  by_cases hI : t ∈ Set.Ioc (max ((j : ℝ) - 1 / 2) (x - (k : ℝ) - 1 / 2))
      (min ((j : ℝ) + 1 / 2) (x - (k : ℝ) + 1 / 2))
  · obtain ⟨h1, h2⟩ := hmem.mpr hI
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hI]
    simp
  · rw [Set.indicator_of_notMem hI]
    rcases not_and_or.mp (mt hmem.mp hI) with h1 | h2
    · rw [Set.indicator_of_notMem h1, zero_mul]
    · rw [Set.indicator_of_notMem h2, mul_zero]

private lemma integrable_indicator_mul_indicator_sub (j k : ℤ) (x : ℝ) :
    Integrable (fun t : ℝ ↦
      (Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)).indicator (1 : ℝ → ℝ) t *
        (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (1 : ℝ → ℝ) (x - t)) volume :=
  Integrable.congr ((integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)))
    (indicator_mul_indicator_ae_eq j k x).symm

/-- Convolving two unit-length box indicators `1_{(j - 1 / 2, j + 1 / 2]}` and
`1_{(k - 1 / 2, k + 1 / 2]}` yields the tent function `x ↦ max 0 (1 - |x - (j + k)|)`. -/
theorem indicator_Ioc_convolution_indicator_Ioc (j k : ℤ) (x : ℝ) :
    ((Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)).indicator (1 : ℝ → ℝ) ⋆[
        ContinuousLinearMap.mul ℝ ℝ, volume]
      (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (1 : ℝ → ℝ)) x =
      max 0 (1 - |x - ((j : ℝ) + (k : ℝ))|) := by
  rw [convolution_mul, integral_congr_ae (indicator_mul_indicator_ae_eq j k x),
    integral_indicator_one measurableSet_Ioc, Measure.real_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal', max_comm]
  suffices h : min ((j : ℝ) + 1 / 2) (x - (k : ℝ) + 1 / 2) -
      max ((j : ℝ) - 1 / 2) (x - (k : ℝ) - 1 / 2) = 1 - |x - ((j : ℝ) + (k : ℝ))| by rw [h]
  rcases le_total (j : ℝ) (x - (k : ℝ)) with hle | hge
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]; ring

private lemma stepExtend_convolution_eq_double_sum {p q : ℤ → ℝ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite) (x : ℝ) :
    (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) x =
      ∑ j ∈ hp.toFinset, ∑ k ∈ hq.toFinset,
        p j * q k * max 0 (1 - |x - ((j : ℝ) + (k : ℝ))|) := by
  have hpS : Function.support p ⊆ (hp.toFinset : Set ℤ) := fun m hm ↦ hp.mem_toFinset.mpr hm
  have hqS : Function.support q ⊆ (hq.toFinset : Set ℤ) := fun m hm ↦ hq.mem_toFinset.mpr hm
  rw [convolution_mul]
  have hexpand : (fun t : ℝ ↦ stepExtend p t * stepExtend q (x - t)) =
      fun t : ℝ ↦ ∑ j ∈ hp.toFinset, ∑ k ∈ hq.toFinset,
        (p j * q k) *
          ((Set.Ioc ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2)).indicator (1 : ℝ → ℝ) t *
            (Set.Ioc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)).indicator (1 : ℝ → ℝ) (x - t)) := by
    ext t
    rw [stepExtend_eq_finset_sum hpS t, stepExtend_eq_finset_sum hqS (x - t), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexpand, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (integrable_indicator_mul_indicator_sub j k x).const_mul (p j * q k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦
    (integrable_indicator_mul_indicator_sub j k x).const_mul (p j * q k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← convolution_mul, indicator_Ioc_convolution_indicator_Ioc]

private lemma tent_eq_ite_on_Icc (m l : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1)) :
    max 0 (1 - |x - (m : ℝ)|) =
      (if m = l then 1 - (x - (l : ℝ)) else 0) + (if m = l + 1 then x - (l : ℝ) else 0) := by
  obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
  by_cases hml : m = l
  · subst hml; have hne : m ≠ m + 1 := by omega
    simp only [↓reduceIte, hne, add_zero]
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  · by_cases hml1 : m = l + 1
    · subst hml1; simp only [hml, ↓reduceIte, zero_add]
      have habs : |x - ((l + 1 : ℤ) : ℝ)| = (l : ℝ) + 1 - x := by
        push_cast; rw [abs_of_nonpos (by linarith)]; ring
      rw [habs, max_eq_right (by linarith)]; ring
    · simp only [hml, hml1, ↓reduceIte, add_zero]
      rcases (show m ≤ l - 1 ∨ l + 2 ≤ m by omega) with hle | hge
      · have hle_r : (m : ℝ) ≤ (l : ℝ) - 1 := by exact_mod_cast hle
        rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)
      · have hge_r : (l : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hge
        rw [abs_of_nonpos (by linarith)]; exact max_eq_left (by linarith)

private lemma intConv_eq_double_sum_ite {p q : ℤ → ℝ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite) (r : ℤ) (c : ℝ) :
    (∑ j ∈ hp.toFinset, ∑ k ∈ hq.toFinset, p j * q k * (if j + k = r then c else 0)) =
      c * intConv p q r := by
  rw [intConv_apply, tsum_eq_sum (s := hp.toFinset) fun j hj ↦ by
    rw [Function.notMem_support.mp fun hm ↦ hj (hp.mem_toFinset.mpr hm), zero_mul]]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hrj : r - j ∈ hq.toFinset
  · rw [Finset.sum_eq_single (r - j)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; ring
    · exact fun _ _ hk ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hk, mul_zero]
    · exact fun hnot ↦ absurd hrj hnot
  · rw [Function.notMem_support.mp fun hm ↦ hrj (hq.mem_toFinset.mpr hm), mul_zero, mul_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : j + k ≠ r := fun heq ↦ hrj (by rwa [show r - j = k by omega])
    simp only [hne, ↓reduceIte, mul_zero]

/-- On every unit integer interval `[l, l + 1]`, `stepExtend p ⋆ stepExtend q` is affine and
interpolates linearly between `intConv p q l` and `intConv p q (l + 1)`
(``). -/
theorem stepExtend_convolution_affine_Icc {p q : ℤ → ℝ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite)
    (l : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1)) :
    (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) x =
      (1 - (x - (l : ℝ))) * intConv p q l + (x - (l : ℝ)) * intConv p q (l + 1) := by
  rw [stepExtend_convolution_eq_double_sum hp hq x]
  have hsum : (∑ j ∈ hp.toFinset, ∑ k ∈ hq.toFinset,
      p j * q k * max 0 (1 - |x - ((j : ℝ) + (k : ℝ))|)) =
      (∑ j ∈ hp.toFinset, ∑ k ∈ hq.toFinset,
        p j * q k * (if j + k = l then 1 - (x - (l : ℝ)) else 0)) +
      (∑ j ∈ hp.toFinset, ∑ k ∈ hq.toFinset,
        p j * q k * (if j + k = l + 1 then x - (l : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (j : ℝ) + (k : ℝ) = ((j + k : ℤ) : ℝ) by push_cast; rfl,
      tent_eq_ite_on_Icc (j + k) l hx, mul_add]
  rw [hsum, intConv_eq_double_sum_ite hp hq l (1 - (x - (l : ℝ))),
    intConv_eq_double_sum_ite hp hq (l + 1) (x - (l : ℝ))]

/-- For finitely supported `p, q : ℤ → ℝ`, the convolution `stepExtend p ⋆ stepExtend q` is
continuous on `ℝ` (``). -/
theorem continuous_stepExtend_convolution {p q : ℤ → ℝ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite) :
    Continuous (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) := by
  rw [funext (stepExtend_convolution_eq_double_sum hp hq)]; fun_prop

/-- Restricting `stepExtend p ⋆ stepExtend q` to `ℤ` coincides with `intConv p q`
(`(\Phi(p) *_{\mathbb{R}} \Phi(q))|_{\mathbb{Z}} = p *_{\mathbb{Z}} q`,
``). -/
theorem stepExtend_convolution_intCast {p q : ℤ → ℝ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite) (m : ℤ) :
    (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) (m : ℝ) =
      intConv p q m := by
  rw [stepExtend_convolution_affine_Icc hp hq m ⟨le_rfl, by linarith⟩]; ring

private lemma support_intCast_comp_finite {p : ℤ → ℤ} (hp : (Function.support p).Finite) :
    (Function.support fun k : ℤ ↦ (p k : ℝ)).Finite :=
  hp.subset fun k hk ↦ by simpa using hk

/-- Integer-valued specialization of `stepExtend_convolution_affine_Icc` for finitely supported
`p, q : ℤ → ℤ` (``). -/
theorem stepExtend_int_convolution_affine_Icc {p q : ℤ → ℤ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite)
    (l : ℤ) {x : ℝ} (hx : x ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1)) :
    (stepExtend (fun k ↦ (p k : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        stepExtend (fun k ↦ (q k : ℝ))) x =
      (1 - (x - (l : ℝ))) * intConv (fun k ↦ (p k : ℝ)) (fun k ↦ (q k : ℝ)) l +
        (x - (l : ℝ)) * intConv (fun k ↦ (p k : ℝ)) (fun k ↦ (q k : ℝ)) (l + 1) :=
  stepExtend_convolution_affine_Icc (support_intCast_comp_finite hp)
    (support_intCast_comp_finite hq) l hx

/-- Integer-valued specialization of `continuous_stepExtend_convolution` for finitely supported
`p, q : ℤ → ℤ` (``). -/
theorem continuous_stepExtend_int_convolution {p q : ℤ → ℤ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite) :
    Continuous (stepExtend (fun k ↦ (p k : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      stepExtend (fun k ↦ (q k : ℝ))) :=
  continuous_stepExtend_convolution (support_intCast_comp_finite hp)
    (support_intCast_comp_finite hq)

/-- Integer-valued specialization of `stepExtend_convolution_intCast` for finitely supported
`p, q : ℤ → ℤ` (``). -/
theorem stepExtend_int_convolution_intCast {p q : ℤ → ℤ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite) (m : ℤ) :
    (stepExtend (fun k ↦ (p k : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        stepExtend (fun k ↦ (q k : ℝ))) (m : ℝ) =
      intConv (fun k ↦ (p k : ℝ)) (fun k ↦ (q k : ℝ)) m :=
  stepExtend_convolution_intCast (support_intCast_comp_finite hp)
    (support_intCast_comp_finite hq) m

/-- For finitely supported `p, q : ℤ → ℤ`, evaluating `stepExtend p ⋆ stepExtend q` at `m : ℤ`
coincides with the integer convolution sum `∑ᶠ k : ℤ, p k * q (m - k)` cast to `ℝ`
(``). -/
theorem stepExtend_int_convolution_intCast_finsum {p q : ℤ → ℤ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite) (m : ℤ) :
    (stepExtend (fun k ↦ (p k : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        stepExtend (fun k ↦ (q k : ℝ))) (m : ℝ) =
      ((∑ᶠ k : ℤ, p k * q (m - k) : ℤ) : ℝ) := by
  rw [stepExtend_int_convolution_intCast hp hq m, intConv_apply,
    tsum_eq_sum (s := hp.toFinset) fun k hk ↦ by
      simp [Function.notMem_support.mp fun hm ↦ hk (hp.mem_toFinset.mpr hm)],
    finsum_eq_sum_of_support_subset _ (s := hp.toFinset) fun k hk ↦ by
      rw [Finset.mem_coe, hp.mem_toFinset, Function.mem_support]
      exact fun hpk ↦ Function.mem_support.mp hk (by simp [hpk])]
  push_cast; rfl

end PiecewiseAffineConvolution

/-! ### 3. Mode Correspondences and Counterexamples for `` -/

section ModeCorrespondences

/-- A set `I : Set ℝ` is a continuous plateau mode of `f : ℝ → ℝ` if `I = [a, b]` (`a ≤ b`) is a
compact flat plateau on which `f` is constant and strictly drops in one-sided neighborhoods to the
left of `a` and to the right of `b`. -/
def IsContinuousPlateauMode (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b ∧
    (∀ x ∈ Set.Icc a b, f x = f a) ∧
    (∀ᶠ x in 𝓝[<] a, f x < f a) ∧
    (∀ᶠ x in 𝓝[>] b, f x < f b)

theorem isContinuousPlateauMode_def (f : ℝ → ℝ) (I : Set ℝ) :
    IsContinuousPlateauMode f I =
      (∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b ∧
        (∀ x ∈ Set.Icc a b, f x = f a) ∧
        (∀ᶠ x in 𝓝[<] a, f x < f a) ∧
        (∀ᶠ x in 𝓝[>] b, f x < f b)) := (rfl)

@[simp, grind =]
theorem isContinuousPlateauMode_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsContinuousPlateauMode f I ↔
      ∃ a b : ℝ, a ≤ b ∧ I = Set.Icc a b ∧
        (∀ x ∈ Set.Icc a b, f x = f a) ∧
        (∀ᶠ x in 𝓝[<] a, f x < f a) ∧
        (∀ᶠ x in 𝓝[>] b, f x < f b) := Iff.rfl

private lemma Icc_eq_Icc_endpoints {α : Type*} [LinearOrder α] {a b c d : α}
    (hab : a ≤ b) (hcd : c ≤ d) (h : Set.Icc a b = Set.Icc c d) : a = c ∧ b = d := by
  have ha : a ∈ Set.Icc c d := h ▸ Set.left_mem_Icc.mpr hab
  have hc : c ∈ Set.Icc a b := h.symm ▸ Set.left_mem_Icc.mpr hcd
  have hb : b ∈ Set.Icc c d := h ▸ Set.right_mem_Icc.mpr hab
  have hd : d ∈ Set.Icc a b := h.symm ▸ Set.right_mem_Icc.mpr hcd
  exact ⟨le_antisymm hc.1 ha.1, le_antisymm hb.2 hd.2⟩

private lemma exists_mem_Ioo_of_eventually_nhdsLT {P : ℝ → Prop} {u a : ℝ} (hua : u < a)
    (hP : ∀ᶠ x in 𝓝[<] a, P x) : ∃ x ∈ Set.Ioo u a, P x :=
  (hP.and (Ioo_mem_nhdsLT hua)).exists.imp fun _ hx ↦ ⟨hx.2, hx.1⟩

private lemma exists_mem_Ioo_of_eventually_nhdsGT {P : ℝ → Prop} {b v : ℝ} (hbv : b < v)
    (hP : ∀ᶠ x in 𝓝[>] b, P x) : ∃ x ∈ Set.Ioo b v, P x :=
  (hP.and (Ioo_mem_nhdsGT hbv)).exists.imp fun _ hx ↦ ⟨hx.2, hx.1⟩

private lemma stepExtend_conv_diff_on_Icc {p q : ℤ → ℝ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite)
    (l : ℤ) {x y : ℝ} (hx : x ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1))
    (hy : y ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1)) :
    (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) y -
        (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) x =
      (y - x) * (intConv p q (l + 1) - intConv p q l) := by
  rw [stepExtend_convolution_affine_Icc hp hq l hx, stepExtend_convolution_affine_Icc hp hq l hy]
  ring

private lemma endpoints_eq_floor_of_plateau {p q : ℤ → ℝ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite)
    {a b : ℝ} (hab : a ≤ b)
    (hconst : ∀ x ∈ Set.Icc a b,
      (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) x =
        (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) a)
    (hleft : ∀ᶠ x in 𝓝[<] a,
      (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) x <
        (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) a)
    (hright : ∀ᶠ x in 𝓝[>] b,
      (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) x <
        (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) b) :
    a = (⌊a⌋ : ℝ) ∧ b = (⌊b⌋ : ℝ) := by
  have ha_int : a = (⌊a⌋ : ℝ) := by
    by_contra hne; let l : ℤ := ⌊a⌋
    have hla : (l : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (Ne.symm hne)
    have hal1 : a < (l : ℝ) + 1 := Int.lt_floor_add_one a
    have ha_mem : a ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1) := ⟨hla.le, hal1.le⟩
    obtain ⟨x₁, ⟨hx₁_gt, hx₁_lt⟩, hfx₁⟩ := exists_mem_Ioo_of_eventually_nhdsLT hla hleft
    have hdiff₁ := stepExtend_conv_diff_on_Icc hp hq l ⟨hx₁_gt.le, hx₁_lt.le.trans hal1.le⟩ ha_mem
    have hslope : 0 < intConv p q (l + 1) - intConv p q l := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a - x₁) hle]
    rcases eq_or_lt_of_le hab with rfl | hlt_ab
    · obtain ⟨x₂, ⟨hx₂_gt, hx₂_lt⟩, hfx₂⟩ := exists_mem_Ioo_of_eventually_nhdsGT hal1 hright
      linarith [stepExtend_conv_diff_on_Icc hp hq l ha_mem ⟨hla.le.trans hx₂_gt.le, hx₂_lt.le⟩,
        mul_pos (by linarith : 0 < x₂ - a) hslope]
    · let x₂ : ℝ := min b ((a + ((l : ℝ) + 1)) / 2)
      have hx₂_gt : a < x₂ := lt_min hlt_ab (by linarith)
      linarith [stepExtend_conv_diff_on_Icc hp hq l ha_mem
        ⟨hla.le.trans hx₂_gt.le, (min_le_right _ _).trans (by linarith)⟩,
        hconst x₂ ⟨hx₂_gt.le, min_le_left _ _⟩, mul_pos (by linarith : 0 < x₂ - a) hslope]
  refine ⟨ha_int, ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt_ab
  · exact ha_int
  · by_contra hne; let l : ℤ := ⌊b⌋
    have hlb : (l : ℝ) < b := lt_of_le_of_ne (Int.floor_le b) (Ne.symm hne)
    have hbl1 : b < (l : ℝ) + 1 := Int.lt_floor_add_one b
    have hb_mem : b ∈ Set.Icc (l : ℝ) ((l : ℝ) + 1) := ⟨hlb.le, hbl1.le⟩
    obtain ⟨x₂, ⟨hx₂_gt, hx₂_lt⟩, hfx₂⟩ := exists_mem_Ioo_of_eventually_nhdsGT hbl1 hright
    have hdiff₂ := stepExtend_conv_diff_on_Icc hp hq l hb_mem ⟨hlb.le.trans hx₂_gt.le, hx₂_lt.le⟩
    have hslope : intConv p q (l + 1) - intConv p q l < 0 := by
      by_contra hge; push Not at hge; linarith [mul_nonneg (by linarith : 0 ≤ x₂ - b) hge]
    let x₁ : ℝ := max a (((l : ℝ) + b) / 2)
    have hx₁_lt : x₁ < b := max_lt hlt_ab (by linarith)
    linarith [stepExtend_conv_diff_on_Icc hp hq l
      ⟨(by linarith : (l : ℝ) ≤ ((l : ℝ) + b) / 2).trans (le_max_right _ _),
        hx₁_lt.le.trans hbl1.le⟩ hb_mem,
      hconst x₁ ⟨le_max_left _ _, hx₁_lt.le⟩, hconst b ⟨hab, le_rfl⟩,
      mul_neg_of_pos_of_neg (by linarith : 0 < b - x₁) hslope]

/-- Maximal flat plateau modes of `stepExtend p ⋆ stepExtend q` correspond `1`-to-`1` to discrete
modes `{m, ..., m + k}` of `intConv p q` via `[m, m + k] ↔ {m, ..., m + k}`. -/
theorem isContinuousPlateauMode_stepExtend_convolution_iff {p q : ℤ → ℝ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite) {I : Set ℝ} :
    IsContinuousPlateauMode
        (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) I ↔
      ∃ m : ℤ, ∃ k : ℕ,
        I = Set.Icc (m : ℝ) ((m : ℝ) + (k : ℝ)) ∧
        IsDiscreteMode (intConv p q) (Set.Icc m (m + k)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab, rfl, hconst, hleft, hright⟩
    obtain ⟨ha_int, hb_int⟩ := endpoints_eq_floor_of_plateau hp hq hab hconst hleft hright
    let m : ℤ := ⌊a⌋; let n : ℤ := ⌊b⌋
    have hmn : m ≤ n := by exact_mod_cast (ha_int ▸ hb_int ▸ hab : (m : ℝ) ≤ (n : ℝ))
    let k : ℕ := (n - m).toNat
    have hb_eq : b = (m : ℝ) + (k : ℝ) := by
      rw [hb_int, show (⌊b⌋ : ℝ) = (n : ℝ) from rfl, show n = m + k by omega]; push_cast; rfl
    refine ⟨m, k, by rw [ha_int, hb_eq], isDiscreteMode_Icc_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨x₁, ⟨hx₁_gt, hx₁_lt⟩, hfx₁⟩ := exists_mem_Ioo_of_eventually_nhdsLT
        (show (m : ℝ) - 1 < (m : ℝ) by linarith) (ha_int ▸ hleft)
      have hdiff := stepExtend_conv_diff_on_Icc hp hq (m - 1) (x := x₁) (y := (m : ℝ))
        (by push_cast; exact ⟨hx₁_gt.le, by linarith⟩)
        (by push_cast; exact ⟨by linarith, by linarith⟩)
      rw [show m - 1 + 1 = m by omega] at hdiff; by_contra hge; push Not at hge
      linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (m : ℝ) - x₁)
        (by linarith : intConv p q m - intConv p q (m - 1) ≤ 0)]
    · intro j hj
      have hcj := hconst (j : ℝ) (by
        rw [ha_int, hb_eq]; exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩)
      rwa [stepExtend_convolution_intCast hp hq j, ha_int,
        stepExtend_convolution_intCast hp hq m] at hcj
    · obtain ⟨x₂, ⟨hx₂_gt, hx₂_lt⟩, hfx₂⟩ := exists_mem_Ioo_of_eventually_nhdsGT
        (show (m : ℝ) + (k : ℝ) < (m : ℝ) + (k : ℝ) + 1 by linarith) (hb_eq ▸ hright)
      have hcast : ((m + k : ℤ) : ℝ) = (m : ℝ) + (k : ℝ) := by push_cast; rfl
      have hdiff := stepExtend_conv_diff_on_Icc hp hq (m + k) ⟨le_rfl, by linarith⟩
        (by push_cast; exact ⟨hx₂_gt.le, hx₂_lt.le⟩)
      rw [hcast] at hdiff; by_contra hge; push Not at hge
      linarith [mul_nonneg (by linarith : 0 ≤ x₂ - ((m : ℝ) + (k : ℝ)))
        (by linarith : 0 ≤ intConv p q (m + k + 1) - intConv p q (m + k))]
  · rintro ⟨m, k, rfl, hmode⟩
    obtain ⟨hleft, hplat, hright⟩ := isDiscreteMode_Icc_iff.mp hmode
    refine ⟨(m : ℝ), (m : ℝ) + (k : ℝ), le_add_of_nonneg_right (Nat.cast_nonneg k), rfl, ?_, ?_, ?_⟩
    · intro x hx; rw [stepExtend_convolution_intCast hp hq m]
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · rw [show (m : ℝ) + (k : ℝ) = ((m + k : ℤ) : ℝ) by push_cast; rfl,
          stepExtend_convolution_intCast hp hq (m + k)]
        exact hplat (m + k) (Set.right_mem_Icc.mpr (by omega))
      · let l : ℤ := ⌊x⌋
        have hml : m ≤ l := Int.le_floor.mpr hx.1
        have hlmk : l < m + k := Int.floor_lt.mpr (by push_cast; exact hx_lt)
        rw [stepExtend_convolution_affine_Icc hp hq l ⟨Int.floor_le x, (Int.lt_floor_add_one x).le⟩,
          hplat l ⟨hml, by omega⟩, hplat (l + 1) ⟨by omega, by omega⟩]; ring
    · filter_upwards [Ioo_mem_nhdsLT (show (m : ℝ) - 1 < (m : ℝ) by linarith)] with x hx
      rw [stepExtend_convolution_intCast hp hq m, stepExtend_convolution_affine_Icc hp hq (m - 1)
          (by push_cast; exact ⟨hx.1.le, by linarith [hx.2]⟩),
        show m - 1 + 1 = m by omega, show ((m - 1 : ℤ) : ℝ) = (m : ℝ) - 1 by push_cast; rfl]
      nlinarith [hx.2]
    · filter_upwards [Ioo_mem_nhdsGT
          (show (m : ℝ) + (k : ℝ) < (m : ℝ) + (k : ℝ) + 1 by linarith)] with x hx
      have hcast : (m : ℝ) + (k : ℝ) = ((m + k : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, stepExtend_convolution_intCast hp hq (m + k),
        stepExtend_convolution_affine_Icc hp hq (m + k)
          (by push_cast; exact ⟨hx.1.le, hx.2.le⟩), ← hcast]; nlinarith [hx.1]

/-- For all finitely supported `p, q : ℤ → ℝ`, the extended cardinality of continuous plateau
modes of `stepExtend p ⋆ stepExtend q` equals `(discreteModes (intConv p q)).encard`. -/
theorem encard_continuousPlateauModes_stepExtend_convolution {p q : ℤ → ℝ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite) :
    {I : Set ℝ | IsContinuousPlateauMode
      (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) I}.encard =
      (discreteModes (intConv p q)).encard := by
  let P : Set (ℤ × ℕ) := {mk | IsDiscreteMode (intConv p q) (Set.Icc mk.1 (mk.1 + mk.2))}
  let φ : ℤ × ℕ → Set ℝ := fun mk ↦ Set.Icc (mk.1 : ℝ) ((mk.1 : ℝ) + (mk.2 : ℝ))
  let ψ : ℤ × ℕ → Set ℤ := fun mk ↦ Set.Icc mk.1 (mk.1 + mk.2)
  have hφ_inj : Function.Injective φ := fun ⟨m, k⟩ ⟨m', k'⟩ heq ↦ by
    obtain ⟨hm, hk⟩ := Icc_eq_Icc_endpoints (le_add_of_nonneg_right (Nat.cast_nonneg k))
      (le_add_of_nonneg_right (Nat.cast_nonneg k')) heq
    exact Prod.ext (by exact_mod_cast hm) (by exact_mod_cast (by linarith : (k : ℝ) = (k' : ℝ)))
  have hψ_inj : Function.Injective ψ := fun ⟨m, k⟩ ⟨m', k'⟩ heq ↦ by
    obtain ⟨hm, hk⟩ := Icc_eq_Icc_endpoints (by omega) (by omega) heq; exact Prod.ext hm (by omega)
  have hL : {I : Set ℝ | IsContinuousPlateauMode
      (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) I} = φ '' P := by
    ext I; rw [Set.mem_ofPred_eq, isContinuousPlateauMode_stepExtend_convolution_iff hp hq,
      Set.mem_image]
    exact ⟨fun ⟨m, k, hI, hm⟩ ↦ ⟨(m, k), hm, hI.symm⟩, fun ⟨⟨m, k⟩, hm, hI⟩ ↦ ⟨m, k, hI.symm, hm⟩⟩
  have hR : discreteModes (intConv p q) = ψ '' P := by
    ext s; rw [mem_discreteModes_iff, isDiscreteMode_iff, Set.mem_image]
    refine ⟨fun ⟨m, k, hs, h1, h2, h3⟩ ↦ ⟨(m, k), isDiscreteMode_Icc_iff.mpr ⟨h1, h2, h3⟩, hs.symm⟩,
      fun ⟨⟨m, k⟩, hm, hs⟩ ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := isDiscreteMode_Icc_iff.mp hm; exact ⟨m, k, hs.symm, h1, h2, h3⟩
  rw [hL, hR, hφ_inj.encard_image, hψ_inj.encard_image]

private lemma isStrictLocalMax_iff_isContinuousPlateauMode_singleton {f : ℝ → ℝ} {x : ℝ} :
    IsStrictLocalMax f x ↔ IsContinuousPlateauMode f {x} := by
  rw [isStrictLocalMax_iff, isContinuousPlateauMode_iff]
  refine ⟨fun h ↦ ⟨x, x, le_rfl, (Set.Icc_self x).symm, fun y hy ↦ by
      rw [Set.Icc_self, Set.mem_singleton_iff] at hy; rw [hy],
      eventually_nhdsWithin_iff.mpr (h.mono fun y hy hlt ↦ hy (Set.mem_Iio.mp hlt).ne),
      eventually_nhdsWithin_iff.mpr (h.mono fun y hy hgt ↦ hy (Set.mem_Ioi.mp hgt).ne')⟩, ?_⟩
  rintro ⟨a, b, hab, heq, _, hL, hR⟩
  obtain ⟨rfl, rfl⟩ := Icc_eq_Icc_endpoints le_rfl hab (Set.Icc_self x ▸ heq)
  filter_upwards [eventually_nhdsWithin_iff.mp hL, eventually_nhdsWithin_iff.mp hR]
    with y hyL hyR hne
  exact (lt_or_gt_of_ne hne).elim hyL hyR

/-- Strict local maxima of `stepExtend p ⋆ stepExtend q` are precisely the integer casts of
singleton discrete modes `{m}` of `intConv p q`. -/
theorem strictLocalMax_stepExtend_convolution_eq {p q : ℤ → ℝ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite) :
    {x : ℝ | IsStrictLocalMax
      (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) x} =
      ((↑) : ℤ → ℝ) '' {m : ℤ | IsDiscreteMode (intConv p q) {m}} := by
  ext x; rw [Set.mem_ofPred_eq, isStrictLocalMax_iff_isContinuousPlateauMode_singleton,
    isContinuousPlateauMode_stepExtend_convolution_iff hp hq, Set.mem_image]
  refine ⟨?_, fun ⟨m, hm, hmx⟩ ↦ ⟨m, 0, by simp [hmx], by simpa using hm⟩⟩
  rintro ⟨m, k, heq, hmode⟩
  obtain ⟨hxm, hxmk⟩ := Icc_eq_Icc_endpoints le_rfl (le_add_of_nonneg_right (Nat.cast_nonneg k))
    (Set.Icc_self x ▸ heq)
  have hk0 : k = 0 := by exact_mod_cast (by linarith : (k : ℝ) = 0)
  subst hk0; simp only [Nat.cast_zero, add_zero, Set.Icc_self] at hmode; exact ⟨m, hmode, hxm.symm⟩

/-- When every discrete mode of `intConv p q` is a singleton, the extended cardinality of strict
local maxima of `stepExtend p ⋆ stepExtend q` equals `(discreteModes (intConv p q)).encard`. -/
theorem encard_strictLocalMax_stepExtend_convolution_of_singletons {p q : ℤ → ℝ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite)
    (hsingle : ∀ s ∈ discreteModes (intConv p q), ∃ m : ℤ, s = {m}) :
    {x : ℝ | IsStrictLocalMax
      (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) x}.encard =
      (discreteModes (intConv p q)).encard := by
  rw [strictLocalMax_stepExtend_convolution_eq hp hq, (Int.cast_injective (α := ℝ)).encard_image]
  have hmodes : discreteModes (intConv p q) =
      (fun m : ℤ ↦ ({m} : Set ℤ)) '' {m : ℤ | IsDiscreteMode (intConv p q) {m}} := by
    ext s; rw [mem_discreteModes_iff, Set.mem_image]
    exact ⟨fun hs ↦ let ⟨m, hm⟩ := hsingle s (mem_discreteModes_iff.mpr hs)
        ⟨m, Set.mem_ofPred_eq.mpr (hm ▸ hs), hm.symm⟩, fun ⟨_, hm, hs⟩ ↦ hs ▸ hm⟩
  rw [hmodes, Set.singleton_injective.encard_image]

/-- For any finitely supported `p, q : ℤ → ℝ`, `stepExtend p ⋆ stepExtend q` vanishes outside a
bounded interval, so its set of weak local maxima `continuousModes` has infinite extended
cardinality `⊤`. -/
theorem encard_continuousModes_stepExtend_convolution_eq_top {p q : ℤ → ℝ}
    (hp : (Function.support p).Finite) (hq : (Function.support q).Finite) :
    (continuousModes
      (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q)).encard = ⊤ := by
  let Mp : ℕ := hp.toFinset.sup Int.natAbs
  let Mq : ℕ := hq.toFinset.sup Int.natAbs
  have hconv_zero : ∀ m : ℤ, (Mp + Mq : ℤ) < m → intConv p q m = 0 := by
    intro m hm
    rw [intConv_apply]
    have h0 : ∀ j : ℤ, p j * q (m - j) = 0 := fun j ↦ by
      by_cases hpj : p j = 0
      · simp [hpj]
      · have hj_le : j.natAbs ≤ Mp :=
          Finset.le_sup (f := Int.natAbs) (hp.mem_toFinset.mpr (Function.mem_support.mpr hpj))
        have hj_int : j ≤ (Mp : ℤ) := le_trans (le_abs_self j) (by
          rw [Int.abs_eq_natAbs]; exact_mod_cast hj_le)
        have hqj : q (m - j) = 0 := by
          by_contra hne
          have hle := Finset.le_sup (f := Int.natAbs)
            (hq.mem_toFinset.mpr (Function.mem_support.mpr hne))
          omega
        simp [hqj]
    simp_rw [h0]
    exact tsum_zero
  let B : ℝ := (Mp : ℝ) + (Mq : ℝ) + 2
  have hzero_on : ∀ y : ℝ, B - 1 < y →
      (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) y = 0 := by
    intro y hy
    let l : ℤ := ⌊y⌋
    have hyl1 : y < (l : ℝ) + 1 := Int.lt_floor_add_one y
    have hl_gt : (Mp + Mq : ℤ) < l := by
      exact_mod_cast (show ((Mp + Mq : ℤ) : ℝ) < (l : ℝ) by push_cast; linarith)
    rw [stepExtend_convolution_affine_Icc hp hq l ⟨Int.floor_le y, hyl1.le⟩,
      hconv_zero l hl_gt, hconv_zero (l + 1) (by omega)]
    ring
  have hsub : Set.range (fun n : ℕ ↦ B + (n : ℝ)) ⊆
      continuousModes (stepExtend p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q) := by
    rintro x ⟨n, rfl⟩
    rw [mem_continuousModes_iff]
    have hBn : B - 1 < B + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    filter_upwards [Ioi_mem_nhds hBn] with y hy
    rw [hzero_on y hy, hzero_on (B + (n : ℝ)) hBn]
  refine ((Set.infinite_range_of_injective fun n₁ n₂ h ↦ ?_).mono hsub).encard_eq
  exact Nat.cast_injective (R := ℝ) (by linarith)

private lemma support_symm_two_point_finite {α : Type*} [Zero α] (d : ℤ) (c : α) :
    (Function.support fun m : ℤ ↦ if m = -d ∨ m = d then c else 0).Finite :=
  (({-d, d} : Finset ℤ).finite_toSet).subset fun m hm ↦ by
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact Function.mem_support.mp hm (by simp [hnot])

private lemma isDiscretePMF_symm_two_point {d : ℤ} (hd : 0 < d) :
    IsDiscretePMF (fun m : ℤ ↦ if m = -d ∨ m = d then (2 : ℝ)⁻¹ else 0) := by
  rw [isDiscretePMF_iff]; refine ⟨fun m ↦ by split_ifs <;> positivity, ?_⟩
  let S : Finset ℤ := {-d, d}
  have hsum : HasSum (fun m : ℤ ↦ if m = -d ∨ m = d then (2 : ℝ)⁻¹ else 0)
      (∑ m ∈ S, if m = -d ∨ m = d then (2 : ℝ)⁻¹ else 0) :=
    hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hm; simp [hm]
  have hval : (∑ m ∈ S, if m = -d ∨ m = d then (2 : ℝ)⁻¹ else 0) = 1 := by
    rw [Finset.sum_pair (by omega)]; norm_num
  exact hval ▸ hsum

private lemma isDiscreteNModal_two_symm_two_point {d : ℤ} (hd : 0 < d) :
    IsDiscreteNModal 2 (fun m : ℤ ↦ if m = -d ∨ m = d then (2 : ℝ)⁻¹ else 0) := by
  set q : ℤ → ℝ := fun m ↦ if m = -d ∨ m = d then (2 : ℝ)⁻¹ else 0
  let S : Finset ℤ := {-d, d}
  rw [← show S.card = 2 from Finset.card_pair (by omega)]
  refine isDiscreteNModal_of_singletons ?_
  ext s; rw [mem_discreteModes_iff, Set.mem_image]; refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨m, k, rfl, hleft, hplat, _⟩ := isDiscreteMode_iff.mp hs
    have hqm_pos : 0 < q m := lt_of_le_of_lt (by dsimp only [q]; split_ifs <;> positivity) hleft
    have hqmk_pos : 0 < q (m + k) := by
      rw [hplat (m + k) (Set.right_mem_Icc.mpr (by omega))]; exact hqm_pos
    have hm_or : m = -d ∨ m = d := by
      by_contra h; linarith [show q m = 0 from ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    have hmk_or : m + k = -d ∨ m + k = d := by
      by_contra h; linarith [show q (m + k) = 0 from ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    have hk0 : k = 0 := by
      rcases hm_or with hm | hm <;> rcases hmk_or with hmk | hmk <;> try omega
      exfalso; have h0_val : q 0 = 0 := ite_eq_right_iff.mpr (by omega)
      linarith [hplat 0 ⟨by omega, by omega⟩, h0_val, hqm_pos]
    subst hk0; exact ⟨m, by simp [S, hm_or], by simp⟩
  · rintro ⟨m, hmS, rfl⟩
    rw [isDiscreteMode_singleton_iff]
    simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hmS
    rcases hmS with hm | hm <;> rw [hm]
    · rw [show q (-d - 1) = 0 from ite_eq_right_iff.mpr (by omega),
        show q (-d + 1) = 0 from ite_eq_right_iff.mpr (by omega),
        show q (-d) = (2 : ℝ)⁻¹ from ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h]; norm_num
    · rw [show q (d - 1) = 0 from ite_eq_right_iff.mpr (by omega),
        show q (d + 1) = 0 from ite_eq_right_iff.mpr (by omega),
        show q d = (2 : ℝ)⁻¹ from ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h]; norm_num

private lemma intConv_symm_two_point {p : ℤ → ℝ} {d : ℤ} (hd : 0 < d) (c : ℝ) (m : ℤ) :
    intConv p (fun k : ℤ ↦ if k = -d ∨ k = d then c else 0) m = c * (p (m + d) + p (m - d)) := by
  rw [intConv_comm, intConv_apply, tsum_eq_sum (s := ({-d, d} : Finset ℤ)) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hk]]
  rw [Finset.sum_pair (by omega)]; simp only [true_or, or_true, ↓reduceIte, sub_neg_eq_add]; ring

private lemma isDiscreteNModal_one_scaled_p1_q1 {c : ℝ} (hc : 0 < c) :
    IsDiscreteNModal 1 (fun m : ℤ ↦
      c * ((if -1 ≤ m + 1 ∧ m + 1 ≤ 1 then (1 : ℝ) else 0) +
        (if -1 ≤ m - 1 ∧ m - 1 ≤ 1 then (1 : ℝ) else 0))) := by
  set r : ℤ → ℝ := fun m ↦ c * ((if -1 ≤ m + 1 ∧ m + 1 ≤ 1 then (1 : ℝ) else 0) +
    (if -1 ≤ m - 1 ∧ m - 1 ≤ 1 then (1 : ℝ) else 0))
  have hr_out : ∀ m : ℤ, (m ≤ -3 ∨ 3 ≤ m) → r m = 0 := fun m hm ↦ by
    dsimp only [r]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
  have hr_m2 : r (-2) = c := by norm_num [r]
  have hr_m1 : r (-1) = c := by norm_num [r]
  have hr_0 : r 0 = 2 * c := by norm_num [r]; ring
  have hr_1 : r 1 = c := by norm_num [r]
  have hr_2 : r 2 = c := by norm_num [r]
  refine isDiscreteNModal_of_singletons (S := {0}) ?_
  ext s; rw [mem_discreteModes_iff, Set.mem_image]; refine ⟨fun hs ↦ ?_, ?_⟩
  · obtain ⟨m, k, rfl, hleft, hplat, hright⟩ := isDiscreteMode_iff.mp hs
    have hm_ge : -2 ≤ m := by
      by_contra h; linarith [hr_out m (Or.inl (by omega)), hr_out (m - 1) (Or.inl (by omega))]
    have hm_le : m ≤ 2 := by
      by_contra h; rcases (show m = 3 ∨ 4 ≤ m by omega) with rfl | hm4
      · rw [show (3 : ℤ) - 1 = 2 by omega] at hleft; linarith [hr_out 3 (Or.inr (by omega)), hr_2]
      · linarith [hr_out m (Or.inr (by omega)), hr_out (m - 1) (Or.inr (by omega))]
    rcases (show m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 by omega) with
      rfl | rfl | rfl | rfl | rfl
    · exfalso; rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
      · rw [show (-2 : ℤ) + (0 : ℕ) + 1 = -1 by omega,
          show (-2 : ℤ) + (0 : ℕ) = -2 by omega] at hright; linarith [hr_m2, hr_m1, hright]
      · rw [show (-2 : ℤ) + (1 : ℕ) + 1 = 0 by omega,
          show (-2 : ℤ) + (1 : ℕ) = -1 by omega] at hright; linarith [hr_m1, hr_0, hright]
      · linarith [hplat 0 ⟨by omega, by omega⟩, hr_0, hr_m2]
    · exfalso; rw [show (-1 : ℤ) - 1 = -2 by omega] at hleft; linarith [hr_m2, hr_m1, hleft]
    · have hk0 : k = 0 := by by_contra hne; linarith [hplat 1 ⟨by omega, by omega⟩, hr_1, hr_0]
      subst hk0; exact ⟨0, by simp, by simp⟩
    · exfalso; rw [show (1 : ℤ) - 1 = 0 by omega] at hleft; linarith [hr_0, hr_1, hleft]
    · exfalso; rw [show (2 : ℤ) - 1 = 1 by omega] at hleft; linarith [hr_1, hr_2, hleft]
  · rintro ⟨m, hm, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_singleton] at hm; subst hm
    rw [isDiscreteMode_singleton_iff, show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega]
    exact ⟨by linarith [hr_m1, hr_0], by linarith [hr_1, hr_0]⟩

private lemma uniform_neg_one_one_props :
    let p₁ : ℤ → ℝ := fun m ↦ if -1 ≤ m ∧ m ≤ 1 then (3 : ℝ)⁻¹ else 0
    IsDiscretePMF p₁ ∧ p₁.Even ∧ IsDiscreteLogConcave p₁ := by
  intro p₁
  have hp₁_eq : p₁ = fun m : ℤ ↦
      if (-1 : ℤ) ≤ m ∧ m ≤ 1 then ((1 - (-1 : ℤ) + 1 : ℤ) : ℝ)⁻¹ else 0 := by
    ext m; norm_num [p₁]
  exact ⟨hp₁_eq ▸ isDiscretePMF_uniform_Icc (by omega),
    fun m ↦ by dsimp only [p₁]; split_ifs <;> first | rfl | omega,
    hp₁_eq ▸ isDiscreteLogConcave_uniform_Icc (by omega)⟩

/-- Concrete probability-mass-function counterexample to the literal pointwise-mode reading of
`` (`arXiv:2102.09293v1`): for the symmetric discrete log-concave PMF
`p₁ = 1_{[-1, 1]} / 3` and symmetric bimodal PMF `q₁ = 1_{\{-1, 1\}} / 2`, the continuous
density `stepExtend p₁ ⋆ stepExtend q₁` has infinitely many weak local maxima (`encard = ⊤`),
whereas `intConv p₁ q₁` has a single discrete mode (`encard = 1`). -/
theorem stepExtend_convolution_modes_counterexample_pmf :
    let p₁ : ℤ → ℝ := fun m ↦ if -1 ≤ m ∧ m ≤ 1 then (3 : ℝ)⁻¹ else 0
    let q₁ : ℤ → ℝ := fun m ↦ if m = -1 ∨ m = 1 then (2 : ℝ)⁻¹ else 0
    IsDiscretePMF p₁ ∧ p₁.Even ∧ IsDiscreteLogConcave p₁ ∧
      IsDiscretePMF q₁ ∧ q₁.Even ∧ IsDiscreteNModal 2 q₁ ∧
      InformationTheory.IsProbabilityDensity
        (stepExtend p₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q₁) ∧
      Continuous (stepExtend p₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q₁) ∧
      IsDiscreteNModal 1 (intConv p₁ q₁) ∧
      (continuousModes
        (stepExtend p₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q₁)).encard ≠
        (discreteModes (intConv p₁ q₁)).encard := by
  intro p₁ q₁
  obtain ⟨hp₁_pmf, hp₁_even, hp₁_lc⟩ := uniform_neg_one_one_props
  have hq₁_pmf : IsDiscretePMF q₁ := isDiscretePMF_symm_two_point (d := 1) (by omega)
  have hq₁_even : q₁.Even := fun m ↦ by dsimp only [q₁]; split_ifs <;> first | rfl | omega
  have hq₁_fin : (Function.support q₁).Finite := support_symm_two_point_finite 1 (2 : ℝ)⁻¹
  have hint_eq : intConv p₁ q₁ = fun m : ℤ ↦
      (6 : ℝ)⁻¹ * ((if -1 ≤ m + 1 ∧ m + 1 ≤ 1 then (1 : ℝ) else 0) +
        (if -1 ≤ m - 1 ∧ m - 1 ≤ 1 then (1 : ℝ) else 0)) := funext fun m ↦ by
    rw [intConv_symm_two_point (d := 1) (by omega) (2 : ℝ)⁻¹ m]
    dsimp only [p₁]; split_ifs <;> ring
  have hint_uni : IsDiscreteNModal 1 (intConv p₁ q₁) :=
    hint_eq ▸ isDiscreteNModal_one_scaled_p1_q1 (by positivity)
  refine ⟨hp₁_pmf, hp₁_even, hp₁_lc, hq₁_pmf, hq₁_even,
    isDiscreteNModal_two_symm_two_point (d := 1) (by omega),
    isProbabilityDensity_convolution (isProbabilityDensity_stepExtend hp₁_pmf)
      (isProbabilityDensity_stepExtend hq₁_pmf),
    continuous_stepExtend_convolution hp₁_lc.support_finite hq₁_fin, hint_uni, ?_⟩
  rw [encard_continuousModes_stepExtend_convolution_eq_top hp₁_lc.support_finite hq₁_fin,
    isDiscreteNModal_iff.mp hint_uni]; simp

/-- Unnormalized integer-valued `ℤ → ℤ` companion to
`stepExtend_convolution_modes_counterexample_pmf`, directly matching the `p, q : \mathbb{Z} \to
\mathbb{Z}` domain of `` (`\tilde{p}_1 = 3 p_1`, `\tilde{q}_1 = 2 q_1`). -/
theorem stepExtend_convolution_modes_counterexample_int :
    let pInt₁ : ℤ → ℤ := fun m ↦ if -1 ≤ m ∧ m ≤ 1 then 1 else 0
    let qInt₁ : ℤ → ℤ := fun m ↦ if m = -1 ∨ m = 1 then 1 else 0
    (Function.support pInt₁).Finite ∧ (Function.support qInt₁).Finite ∧
      IsDiscreteNModal 1 (intConv (fun m ↦ (pInt₁ m : ℝ)) (fun m ↦ (qInt₁ m : ℝ))) ∧
      (continuousModes
        (stepExtend (fun m ↦ (pInt₁ m : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          stepExtend (fun m ↦ (qInt₁ m : ℝ)))).encard ≠
        (discreteModes (intConv (fun m ↦ (pInt₁ m : ℝ)) (fun m ↦ (qInt₁ m : ℝ)))).encard := by
  intro pInt₁ qInt₁
  have hp_fin : (Function.support pInt₁).Finite :=
    (Finset.Icc (-1 : ℤ) 1).finite_toSet.subset fun m hm ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc]
      by_contra hnot; exact Function.mem_support.mp hm (by simp [pInt₁, hnot])
  have hq_fin : (Function.support qInt₁).Finite := support_symm_two_point_finite 1 (1 : ℤ)
  have hint_eq : intConv (fun m ↦ (pInt₁ m : ℝ)) (fun m ↦ (qInt₁ m : ℝ)) = fun m : ℤ ↦
      (1 : ℝ) * ((if -1 ≤ m + 1 ∧ m + 1 ≤ 1 then (1 : ℝ) else 0) +
        (if -1 ≤ m - 1 ∧ m - 1 ≤ 1 then (1 : ℝ) else 0)) := funext fun m ↦ by
    have hq_cast : (fun k : ℤ ↦ (qInt₁ k : ℝ)) =
        fun k : ℤ ↦ if k = -1 ∨ k = 1 then (1 : ℝ) else 0 := by
      ext k; dsimp only [qInt₁]; split_ifs <;> norm_num
    rw [hq_cast, intConv_symm_two_point (d := 1) (by omega) (1 : ℝ) m]
    dsimp only [pInt₁]; split_ifs <;> norm_num
  have hint_uni : IsDiscreteNModal 1 (intConv (fun m ↦ (pInt₁ m : ℝ)) (fun m ↦ (qInt₁ m : ℝ))) :=
    hint_eq ▸ isDiscreteNModal_one_scaled_p1_q1 zero_lt_one
  refine ⟨hp_fin, hq_fin, hint_uni, ?_⟩
  rw [encard_continuousModes_stepExtend_convolution_eq_top
      (support_intCast_comp_finite hp_fin) (support_intCast_comp_finite hq_fin),
    isDiscreteNModal_iff.mp hint_uni]; simp

/-- Plateau counterexample under `IsStrictLocalMax`: for `p₁ = 1_{[-1, 1]} / 3` and the symmetric
bimodal PMF `q_plat = 1_{\{-2, 2\}} / 2`, `intConv p₁ q_plat` has `2` discrete plateau modes
`{-3, -2, -1}` and `{1, 2, 3}`, whereas `stepExtend p₁ ⋆ stepExtend q_plat` has zero strict local
maxima. -/
theorem strictLocalMax_stepExtend_convolution_eq_empty_counterexample :
    let p₁ : ℤ → ℝ := fun m ↦ if -1 ≤ m ∧ m ≤ 1 then (3 : ℝ)⁻¹ else 0
    let q_plat : ℤ → ℝ := fun m ↦ if m = -2 ∨ m = 2 then (2 : ℝ)⁻¹ else 0
    IsDiscretePMF p₁ ∧ p₁.Even ∧ IsDiscreteLogConcave p₁ ∧
      IsDiscretePMF q_plat ∧ q_plat.Even ∧ IsDiscreteNModal 2 q_plat ∧
      IsDiscreteNModal 2 (intConv p₁ q_plat) ∧
      {x : ℝ | IsStrictLocalMax
        (stepExtend p₁ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] stepExtend q_plat) x} = ∅ := by
  intro p₁ q_plat
  obtain ⟨hp₁_pmf, hp₁_even, hp₁_lc⟩ := uniform_neg_one_one_props
  have hq_pmf : IsDiscretePMF q_plat := isDiscretePMF_symm_two_point (d := 2) (by omega)
  have hq_even : q_plat.Even := fun m ↦ by dsimp only [q_plat]; split_ifs <;> first | rfl | omega
  have hq_fin : (Function.support q_plat).Finite := support_symm_two_point_finite 2 (2 : ℝ)⁻¹
  let r := intConv p₁ q_plat
  have hr_val : ∀ m : ℤ,
      r m = if (-3 ≤ m ∧ m ≤ -1) ∨ (1 ≤ m ∧ m ≤ 3) then (6 : ℝ)⁻¹ else 0 := fun m ↦ by
    dsimp only [r]; rw [intConv_symm_two_point (d := 2) (by omega) (2 : ℝ)⁻¹ m]
    dsimp only [p₁]; split_ifs <;> first | omega | ring
  have hblock : ∀ a : ℤ, r (a - 1) = 0 → (∀ j ∈ Set.Icc a (a + 2), r j = (6 : ℝ)⁻¹) →
      r (a + 3) = 0 → IsDiscreteMode r (Set.Icc a (a + 2)) := fun a hL hM hR ↦ by
    rw [show Set.Icc a (a + 2) = Set.Icc a (a + (2 : ℕ)) by rfl, isDiscreteMode_Icc_iff]
    exact ⟨by rw [hL, hM a ⟨le_rfl, by omega⟩]; norm_num,
      fun j hj ↦ by rw [hM j hj, hM a ⟨le_rfl, by omega⟩],
      by rw [show a + (2 : ℕ) + 1 = a + 3 by omega, hR,
        hM (a + (2 : ℕ)) ⟨by omega, by omega⟩]; norm_num⟩
  have huniq : ∀ a m : ℤ, ∀ k : ℕ, a ≤ m → m ≤ a + 2 → r m = (6 : ℝ)⁻¹ →
      (∀ j ∈ Set.Icc a (a + 2), r j = (6 : ℝ)⁻¹) → r (a + 3) = 0 →
      r (m - 1) < r m → (∀ j ∈ Set.Icc m (m + k), r j = r m) → r (m + k + 1) < r (m + k) →
      m = a ∧ k = 2 := fun a m k ham hma hrm hM hR hleft hplat hright ↦ by
    have hm_eq : m = a := by by_contra hne; linarith [hM (m - 1) ⟨by omega, by omega⟩]
    subst hm_eq; refine ⟨rfl, ?_⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
    · exfalso; rw [show m + (0 : ℕ) + 1 = m + 1 by omega, show m + (0 : ℕ) = m by omega] at hright
      linarith [hM (m + 1) ⟨by omega, by omega⟩, hM m ⟨le_rfl, by omega⟩]
    · exfalso; rw [show m + (1 : ℕ) + 1 = m + 2 by omega,
        show m + (1 : ℕ) = m + 1 by omega] at hright
      linarith [hM (m + 2) ⟨by omega, by omega⟩, hM (m + 1) ⟨by omega, by omega⟩]
    · rfl
    · exfalso; linarith [hplat (m + 3) ⟨by omega, by omega⟩, hR]
  have hM_neg : ∀ j ∈ Set.Icc (-3 : ℤ) (-3 + 2), r j = (6 : ℝ)⁻¹ := fun j hj ↦ by
    have hj2 := hj.2; rw [hr_val j, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨hj.1, by omega⟩) h]
  have hM_pos : ∀ j ∈ Set.Icc (1 : ℤ) (1 + 2), r j = (6 : ℝ)⁻¹ := fun j hj ↦ by
    have hj2 := hj.2; rw [hr_val j, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr ⟨hj.1, by omega⟩) h]
  let S : Finset (Set ℤ) := {Set.Icc (-3) (-1), Set.Icc 1 3}
  have hS_ne : Set.Icc (-3 : ℤ) (-1) ≠ Set.Icc 1 3 := fun heq ↦ by
    obtain ⟨h, _⟩ := Icc_eq_Icc_endpoints (by omega) (by omega) heq; omega
  have hmodes_eq : discreteModes r = (S : Set (Set ℤ)) := by
    ext s; rw [mem_discreteModes_iff]
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun hs ↦ ?_, ?_⟩
    · obtain ⟨m, k, rfl, hleft, hplat, hright⟩ := isDiscreteMode_iff.mp hs
      have hrm_pos : 0 < r m := lt_of_le_of_lt (by rw [hr_val]; split_ifs <;> positivity) hleft
      have hm_supp : (-3 ≤ m ∧ m ≤ -1) ∨ (1 ≤ m ∧ m ≤ 3) := by
        by_contra h; linarith [hr_val m ▸ ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      have hrm_eq : r m = (6 : ℝ)⁻¹ := by
        rw [hr_val m, ite_eq_left_iff.mpr fun h ↦ absurd hm_supp h]
      rcases hm_supp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨rfl, rfl⟩ := huniq (-3) m k h1 h2 hrm_eq hM_neg
          (by rw [hr_val]; norm_num) hleft hplat hright
        exact Or.inl rfl
      · obtain ⟨rfl, rfl⟩ := huniq 1 m k h1 h2 hrm_eq hM_pos
          (by rw [hr_val]; norm_num) hleft hplat hright
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hblock (-3) (by rw [hr_val]; norm_num) hM_neg (by rw [hr_val]; norm_num)
      · exact hblock 1 (by rw [hr_val]; norm_num) hM_pos (by rw [hr_val]; norm_num)
  have hr_bi : IsDiscreteNModal 2 r :=
    (Finset.card_pair hS_ne) ▸ isDiscreteNModal_of_eq_finset hmodes_eq
  refine ⟨hp₁_pmf, hp₁_even, hp₁_lc, hq_pmf, hq_even,
    isDiscreteNModal_two_symm_two_point (d := 2) (by omega), hr_bi, ?_⟩
  rw [strictLocalMax_stepExtend_convolution_eq hp₁_lc.support_finite hq_fin, Set.image_eq_empty]
  ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hsing
  have hmem : ({m} : Set ℤ) ∈ (S : Set (Set ℤ)) := hmodes_eq ▸ mem_discreteModes_iff.mpr hsing
  simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hmem
  rcases hmem with h1 | h2
  · obtain ⟨ha, hb⟩ := Icc_eq_Icc_endpoints le_rfl (by omega) (Set.Icc_self m ▸ h1); omega
  · obtain ⟨ha, hb⟩ := Icc_eq_Icc_endpoints le_rfl (by omega) (Set.Icc_self m ▸ h2); omega

end ModeCorrespondences

end Papers.arxiv_2102_09293
