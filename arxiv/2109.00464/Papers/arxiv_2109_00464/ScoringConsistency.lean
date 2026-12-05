

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Heinrich-Mertsching, Tobias
   Fissler, "Is the mode elicitable relative to unimodal distributions?", arXiv:2109.00464v2,
   https://arxiv.org/abs/2109.00464v2, DOI: https://doi.org/10.1093/biomet/asab065. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.Elicitability.Basic
public import PaperLib.Statistics.Estimation.Elicitability.Defs

import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2109_00464.NullFubini

/-!
# Non-Elicitability of the Mode Relative to Continuous Unimodal Densities

Formalization of the density hierarchy and scoring-function non-elicitability results of
Heinrich-Mertsching and Fissler ("Is the mode elicitable relative to unimodal distributions?").

Starting from any scoring function `s : ℝ × ℝ → ℝ` that is strictly consistent for `modeSet` on
smooth strictly unimodal Lebesgue probability densities (`smoothStrictlyUnimodalDensities`)—hence
in particular on continuous strictly unimodal densities `strictlyUnimodalContDensities` (`\F_0`)—
we deduce:

1. `s` is locally `y`-integrable on every compact interval (`y ↦ s (x, y)` tested against Gaussian
   densities).
2. Off-diagonal exterior agreement (`lemma_first`): `s (x₁, y) = s (x₂, y)` for Lebesgue almost
   all `y ∉ (x₁, x₂)` (`x₁ ≤ x₂`).
3. Section reduction (`lemma_second`): via the repaired Fubini null-set theorem
   (`NullFubini.lean`), for any `a, b : ℝ`,
   `s (x, y) = s (a, y) * 1{x < y} + s (b, y) * 1{y < x}` for Lebesgue almost all
   `(x, y) ∈ ℝ × [a, b]`.
4. Diagonal continuity (`lemma_third`): `s (a, y) = s (b, y)` for Lebesgue almost all
   `y ∈ (a, b)`.
5. Non-elicitability of `modeSet` (`mode_not_elicitable_unimodal` and smooth strengthening
   `mode_not_elicitable_smoothUnimodal`), superclass corollaries (`continuousDensities`,
   `unimodalDensities`, `uniqueGlobalMaxDensities`, `allLebesgueDensities`) and positive Gaussian
   non-vacuity benchmarks.

## Main declarations

- `Papers.arxiv_2109_00464.allLebesgueDensities`,
  `Papers.arxiv_2109_00464.uniqueGlobalMaxDensities`,
  `Papers.arxiv_2109_00464.continuousDensities`, `Papers.arxiv_2109_00464.unimodalDensities`,
  `Papers.arxiv_2109_00464.strictlyUnimodalContDensities`,
  `Papers.arxiv_2109_00464.smoothStrictlyUnimodalDensities`:
  canonical probability-density classes on `ℝ`, with inclusion and separation theorems.
- `Papers.arxiv_2109_00464.locallyIntegrable_of_isStrictlyConsistent_unimodal`,
  `Papers.arxiv_2109_00464.intervalIntegrable_of_isStrictlyConsistent_unimodal`:
  local `y`-integrability.
- `Papers.arxiv_2109_00464.lemma_first_smooth`, `Papers.arxiv_2109_00464.lemma_first`:
  agreement outside `(x₁, x₂)`.
- `Papers.arxiv_2109_00464.lemma_second_smooth`, `Papers.arxiv_2109_00464.lemma_second`:
  off-diagonal section reduction.
- `Papers.arxiv_2109_00464.lemma_third_smooth`, `Papers.arxiv_2109_00464.lemma_third`:
  no jump across the diagonal.
- `Papers.arxiv_2109_00464.mode_not_elicitable_smoothUnimodal`,
  `Papers.arxiv_2109_00464.mode_not_elicitable_unimodal`,
  `Papers.arxiv_2109_00464.mode_not_elicitable_of_subset`,
  `Papers.arxiv_2109_00464.mode_not_elicitable_continuous`,
  `Papers.arxiv_2109_00464.mode_not_elicitable_khintchineUnimodal`,
  `Papers.arxiv_2109_00464.mode_not_elicitable_uniqueGlobalMax`,
  `Papers.arxiv_2109_00464.mode_not_elicitable_allLebesgue`:
  non-elicitability of the mode relative to all unimodal, continuous, smooth, and unrestricted
  Lebesgue density classes.
- `Papers.arxiv_2109_00464.mode_isElicitable_gaussian`: positive benchmark showing `(x - y) ^ 2`
  strictly elicits `modeSet` on the non-degenerate Gaussian subclass of
  `smoothStrictlyUnimodalDensities`.

## Source correspondence

From `paper_arxiv_v2.tex`:

- Line 145 (`\cite{Heinrich2014}`): `Papers.arxiv_2109_00464.allLebesgueDensities`,
  `Papers.arxiv_2109_00464.mode_not_elicitable_allLebesgue`.
- Line 172 (`\cite{Heinrich2014}` unique global maximum) and line 176 (`\F_0`):
  `Papers.arxiv_2109_00464.uniqueGlobalMaxDensities`,
  `Papers.arxiv_2109_00464.strictlyUnimodalContDensities`,
  `Papers.arxiv_2109_00464.modeSet_eq_singleton_of_mem_strictlyUnimodalCont`.
- Theorem 1, lines 180--182: `Papers.arxiv_2109_00464.mode_not_elicitable_unimodal`.
- Lines 185--186 (superclass corollaries): `Papers.arxiv_2109_00464.mode_not_elicitable_of_subset`,
  `Papers.arxiv_2109_00464.mode_not_elicitable_continuous`,
  `Papers.arxiv_2109_00464.mode_not_elicitable_khintchineUnimodal`,
  `Papers.arxiv_2109_00464.mode_not_elicitable_uniqueGlobalMax`.
- Lines 189--193 (local `y`-integrability):
  `Papers.arxiv_2109_00464.locallyIntegrable_of_isStrictlyConsistent_unimodal`,
  `Papers.arxiv_2109_00464.intervalIntegrable_of_isStrictlyConsistent_unimodal`.
- Line 202 (smooth strictly unimodal strengthening):
  `Papers.arxiv_2109_00464.smoothStrictlyUnimodalDensities`,
  `Papers.arxiv_2109_00464.mode_not_elicitable_smoothUnimodal`.
- Lemma 2, lines 206--238: `Papers.arxiv_2109_00464.lemma_first_smooth`,
  `Papers.arxiv_2109_00464.lemma_first`.
- Lemma 4, lines 256--307: `Papers.arxiv_2109_00464.lemma_second_smooth`,
  `Papers.arxiv_2109_00464.lemma_second`.
- Lemma 5, lines 312--343: `Papers.arxiv_2109_00464.lemma_third_smooth`,
  `Papers.arxiv_2109_00464.lemma_third`.

## Formalization notes

See `README.md#formalization-notes` for Notes 1a and 1b in Theorem 3 (lines 244--252), repaired in
`Papers/arxiv_2109_00464/NullFubini.lean` and used in
`Papers.arxiv_2109_00464.lemma_second_smooth`.
-/

public section

open Filter InformationTheory MeasureTheory PaperLib PaperLib.MeasureTheory PaperLib.Statistics
  ProbabilityTheory Set
open scoped NNReal Real Topology

namespace Papers.arxiv_2109_00464

/-! ### Probability density classes on `ℝ` -/

section DensityClasses

/-- The class of all Lebesgue probability densities on `ℝ`. -/
@[expose] def allLebesgueDensities : Set (ℝ → ℝ) :=
  {f | IsProbDensity volume f}

theorem allLebesgueDensities_def :
    allLebesgueDensities = {f | IsProbDensity volume f} := rfl

@[simp, grind =]
theorem mem_allLebesgueDensities_iff {f : ℝ → ℝ} :
    f ∈ allLebesgueDensities ↔ IsProbDensity volume f := Iff.rfl

/-- The class of Lebesgue probability densities on `ℝ` possessing a unique global maximum
(`modeSet f` is a singleton). -/
@[expose] def uniqueGlobalMaxDensities : Set (ℝ → ℝ) :=
  {f | IsProbDensity volume f ∧ ∃! m : ℝ, m ∈ modeSet f}

theorem uniqueGlobalMaxDensities_def :
    uniqueGlobalMaxDensities = {f | IsProbDensity volume f ∧ ∃! m : ℝ, m ∈ modeSet f} := rfl

@[simp, grind =]
theorem mem_uniqueGlobalMaxDensities_iff {f : ℝ → ℝ} :
    f ∈ uniqueGlobalMaxDensities ↔ IsProbDensity volume f ∧ ∃! m : ℝ, m ∈ modeSet f := Iff.rfl

/-- The class of all continuous Lebesgue probability densities on `ℝ`. -/
@[expose] def continuousDensities : Set (ℝ → ℝ) :=
  {f | IsProbDensity volume f ∧ Continuous f}

theorem continuousDensities_def :
    continuousDensities = {f | IsProbDensity volume f ∧ Continuous f} := rfl

@[simp, grind =]
theorem mem_continuousDensities_iff {f : ℝ → ℝ} :
    f ∈ continuousDensities ↔ IsProbDensity volume f ∧ Continuous f := Iff.rfl

/-- The class of all Khintchine unimodal Lebesgue probability densities on `ℝ`. -/
@[expose] def unimodalDensities : Set (ℝ → ℝ) :=
  {f | IsProbDensity volume f ∧ IsUnimodal f}

theorem unimodalDensities_def :
    unimodalDensities = {f | IsProbDensity volume f ∧ IsUnimodal f} := rfl

@[simp, grind =]
theorem mem_unimodalDensities_iff {f : ℝ → ℝ} :
    f ∈ unimodalDensities ↔ IsProbDensity volume f ∧ IsUnimodal f := Iff.rfl

/-- The class of all continuous strictly unimodal Lebesgue probability densities on `ℝ`, i.e.,
continuous probability densities with a unique local maximum (`\F_0`). -/
@[expose] def strictlyUnimodalContDensities : Set (ℝ → ℝ) :=
  {f | IsProbDensity volume f ∧ Continuous f ∧ IsStrictlyUnimodal f}

theorem strictlyUnimodalContDensities_def :
    strictlyUnimodalContDensities =
      {f | IsProbDensity volume f ∧ Continuous f ∧ IsStrictlyUnimodal f} := rfl

@[simp, grind =]
theorem mem_strictlyUnimodalContDensities_iff {f : ℝ → ℝ} :
    f ∈ strictlyUnimodalContDensities ↔
      IsProbDensity volume f ∧ Continuous f ∧ IsStrictlyUnimodal f := Iff.rfl

/-- The class of all smooth (`C^∞`) strictly unimodal Lebesgue probability densities on `ℝ`. -/
@[expose] def smoothStrictlyUnimodalDensities : Set (ℝ → ℝ) :=
  {f | IsProbDensity volume f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ IsStrictlyUnimodal f}

theorem smoothStrictlyUnimodalDensities_def :
    smoothStrictlyUnimodalDensities =
      {f | IsProbDensity volume f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ IsStrictlyUnimodal f} := rfl

@[simp, grind =]
theorem mem_smoothStrictlyUnimodalDensities_iff {f : ℝ → ℝ} :
    f ∈ smoothStrictlyUnimodalDensities ↔
      IsProbDensity volume f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ IsStrictlyUnimodal f := Iff.rfl

theorem smoothStrictlyUnimodalDensities_subset_strictlyUnimodalContDensities :
    smoothStrictlyUnimodalDensities ⊆ strictlyUnimodalContDensities := by
  rintro f ⟨hprob, hsmooth, hsu⟩
  exact ⟨hprob, hsmooth.continuous, hsu⟩

theorem strictlyUnimodalContDensities_subset_continuousDensities :
    strictlyUnimodalContDensities ⊆ continuousDensities :=
  fun _ ⟨hprob, hcont, _⟩ ↦ ⟨hprob, hcont⟩

theorem strictlyUnimodalContDensities_subset_unimodalDensities :
    strictlyUnimodalContDensities ⊆ unimodalDensities :=
  fun _ ⟨hprob, hcont, hsu⟩ ↦
    ⟨hprob, isUnimodal_of_isProbDensity_continuous_isStrictlyUnimodal hprob hcont hsu⟩

theorem strictlyUnimodalContDensities_subset_uniqueGlobalMaxDensities :
    strictlyUnimodalContDensities ⊆ uniqueGlobalMaxDensities := by
  rintro f ⟨hprob, hcont, hsu⟩
  refine ⟨hprob, uniqueLocalMax f hsu, ?_⟩
  simp [modeSet_eq_singleton_uniqueLocalMax hprob hcont hsu]

theorem continuousDensities_subset_allLebesgueDensities :
    continuousDensities ⊆ allLebesgueDensities :=
  fun _ h ↦ h.1

theorem unimodalDensities_subset_allLebesgueDensities :
    unimodalDensities ⊆ allLebesgueDensities :=
  fun _ h ↦ h.1

theorem uniqueGlobalMaxDensities_subset_allLebesgueDensities :
    uniqueGlobalMaxDensities ⊆ allLebesgueDensities :=
  fun _ h ↦ h.1

/-- On `strictlyUnimodalContDensities`, `modeSet f` is the singleton `{uniqueLocalMax f _}`. -/
theorem modeSet_eq_singleton_of_mem_strictlyUnimodalCont {f : ℝ → ℝ}
    (hf : f ∈ strictlyUnimodalContDensities) :
    modeSet f = {uniqueLocalMax f hf.2.2} :=
  modeSet_eq_singleton_uniqueLocalMax hf.1 hf.2.1 hf.2.2

/-- Every non-degenerate Gaussian density `gaussianPDFReal μ v` (`v ≠ 0`) lies in
`smoothStrictlyUnimodalDensities`. -/
theorem gaussianPDFReal_mem_smoothStrictlyUnimodalDensities {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianPDFReal μ v ∈ smoothStrictlyUnimodalDensities :=
  ⟨gaussianPDFReal_isProbDensity hv, gaussianPDFReal_contDiff μ v,
    gaussianPDFReal_isStrictlyUnimodal hv⟩

/-- Every non-degenerate Gaussian density `gaussianPDFReal μ v` (`v ≠ 0`) lies in
`strictlyUnimodalContDensities`. -/
theorem gaussianPDFReal_mem_strictlyUnimodalContDensities {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianPDFReal μ v ∈ strictlyUnimodalContDensities :=
  smoothStrictlyUnimodalDensities_subset_strictlyUnimodalContDensities
    (gaussianPDFReal_mem_smoothStrictlyUnimodalDensities hv)

/-- For `a < b` and `m ∈ [a, b]`, the approximant `smoothUnimodalApprox a b m n` lies in
`smoothStrictlyUnimodalDensities`. -/
theorem smoothUnimodalApprox_mem_smoothStrictlyUnimodalDensities {a b m : ℝ} (hab : a < b)
    (hm : m ∈ Icc a b) (n : ℕ) :
    smoothUnimodalApprox a b m n ∈ smoothStrictlyUnimodalDensities :=
  ⟨isProbDensity_smoothUnimodalApprox hab m n, contDiff_smoothUnimodalApprox a b m n,
    isStrictlyUnimodal_smoothUnimodalApprox hab hm n⟩

/-- Separation witness: the symmetric bimodal Gaussian mixture lies in `continuousDensities`,
outside `unimodalDensities` and `strictlyUnimodalContDensities`. -/
theorem bimodalGaussianMix_mem_continuousDensities_not_unimodal :
    let g : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * gaussianPDFReal (-4) 1 y +
      (1 / 2 : ℝ) * gaussianPDFReal 4 1 y
    g ∈ continuousDensities ∧ g ∉ unimodalDensities ∧ g ∉ strictlyUnimodalContDensities := by
  intro g
  obtain ⟨hg_prob, hg_smooth, hg_not_uni⟩ := bimodalGaussianMix_not_isUnimodal
  refine ⟨⟨hg_prob, hg_smooth.continuous⟩, fun h ↦ hg_not_uni h.2, fun h ↦ ?_⟩
  exact hg_not_uni (strictlyUnimodalContDensities_subset_unimodalDensities h).2

/-- Separation witness: the uniform density on `[0, 1]` lies in `unimodalDensities`, outside
`continuousDensities`, `strictlyUnimodalContDensities`, and `uniqueGlobalMaxDensities`. -/
theorem uniformUnit_mem_unimodalDensities_not_strict :
    let u : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    u ∈ unimodalDensities ∧ u ∉ continuousDensities ∧ u ∉ strictlyUnimodalContDensities ∧
      u ∉ uniqueGlobalMaxDensities := by
  intro u
  obtain ⟨hu_prob, hu_uni, hu_notcont, hu_notsu⟩ := uniformUnit_isProbDensity_isUnimodal_not_strict
  have hnot_ugm : u ∉ uniqueGlobalMaxDensities := by
    rintro ⟨_, m, _, hm_uniq⟩
    have hm0 : (0 : ℝ) ∈ modeSet u := fun y ↦ by
      by_cases hy : y ∈ Icc (0 : ℝ) 1 <;> simp [u, hy]
    have hm1 : (1 : ℝ) ∈ modeSet u := fun y ↦ by
      by_cases hy : y ∈ Icc (0 : ℝ) 1 <;> simp [u, hy]
    have h01 := (hm_uniq 0 hm0).trans (hm_uniq 1 hm1).symm
    norm_num at h01
  exact ⟨⟨hu_prob, hu_uni⟩, fun h ↦ hu_notcont h.2, fun h ↦ hu_notsu h.2.2, hnot_ugm⟩

end DensityClasses

/-! ### Local `y`-integrability and key lemmas -/

section ScoringProof

private lemma measurable_score_slice {s : ℝ × ℝ → ℝ} (hs : Measurable s) (x : ℝ) :
    Measurable (fun y : ℝ ↦ s (x, y)) :=
  hs.comp (measurable_const.prodMk measurable_id')

/-- Any scoring function strictly consistent for `modeSet` on `smoothStrictlyUnimodalDensities`
is locally `y`-integrable on `ℝ`. -/
theorem locallyIntegrable_of_isStrictlyConsistent_smoothUnimodal {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume smoothStrictlyUnimodalDensities modeSet s) (x : ℝ) :
    LocallyIntegrable (fun y ↦ s (x, y)) volume :=
  locallyIntegrable_of_integrable_mul_gaussianPDFReal one_ne_zero
    (measurable_score_slice hs.measurable x)
    (hs.integrable (gaussianPDFReal_mem_smoothStrictlyUnimodalDensities (μ := 0) one_ne_zero) x)

/-- Any scoring function strictly consistent for `modeSet` on `strictlyUnimodalContDensities`
is locally `y`-integrable on `ℝ`. -/
theorem locallyIntegrable_of_isStrictlyConsistent_unimodal {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume strictlyUnimodalContDensities modeSet s) (x : ℝ) :
    LocallyIntegrable (fun y ↦ s (x, y)) volume :=
  locallyIntegrable_of_isStrictlyConsistent_smoothUnimodal
    (hs.mono smoothStrictlyUnimodalDensities_subset_strictlyUnimodalContDensities) x

/-- Any scoring function strictly consistent for `modeSet` on `smoothStrictlyUnimodalDensities`
is interval-integrable in `y` on every compact interval `[a, b]`. -/
theorem intervalIntegrable_of_isStrictlyConsistent_smoothUnimodal {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume smoothStrictlyUnimodalDensities modeSet s)
    (a b x : ℝ) : IntervalIntegrable (fun y ↦ s (x, y)) volume a b :=
  intervalIntegrable_of_integrable_mul_gaussianPDFReal one_ne_zero
    (measurable_score_slice hs.measurable x)
    (hs.integrable (gaussianPDFReal_mem_smoothStrictlyUnimodalDensities (μ := 0) one_ne_zero) x)
    a b

/-- Any scoring function strictly consistent for `modeSet` on `strictlyUnimodalContDensities`
is interval-integrable in `y` on every compact interval `[a, b]`. -/
theorem intervalIntegrable_of_isStrictlyConsistent_unimodal {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume strictlyUnimodalContDensities modeSet s) (a b x : ℝ) :
    IntervalIntegrable (fun y ↦ s (x, y)) volume a b :=
  intervalIntegrable_of_isStrictlyConsistent_smoothUnimodal
    (hs.mono smoothStrictlyUnimodalDensities_subset_strictlyUnimodalContDensities) a b x

private lemma intervalIntegral_le_of_smoothUnimodalApprox {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume smoothStrictlyUnimodalDensities modeSet s)
    {a b x₁ x₂ : ℝ} (hab : a < b) (hx₁ : x₁ ∈ Icc a b) :
    ∫ y in a..b, s (x₁, y) ≤ ∫ y in a..b, s (x₂, y) := by
  have h1_mem : ∀ n : ℕ, smoothUnimodalApprox a b x₁ n ∈ smoothStrictlyUnimodalDensities :=
    smoothUnimodalApprox_mem_smoothStrictlyUnimodalDensities hab hx₁
  have hmode : ∀ n : ℕ, x₁ ∈ modeSet (smoothUnimodalApprox a b x₁ n) := fun n ↦ by
    simp [modeSet_smoothUnimodalApprox hab hx₁ n]
  have hle_n : ∀ n : ℕ,
      ∫ y, s (x₁, y) * smoothUnimodalApprox a b x₁ n y ∂volume ≤
        ∫ y, s (x₂, y) * smoothUnimodalApprox a b x₁ n y ∂volume := fun n ↦
    hs.expectedScore_le (h1_mem n) (hmode n) x₂
  have hlim₁ := tendsto_integral_mul_smoothUnimodalApprox hab
    (measurable_score_slice hs.measurable x₁)
    (hs.integrable (gaussianPDFReal_mem_smoothStrictlyUnimodalDensities (μ := x₁) one_ne_zero) x₁)
  have hlim₂ := tendsto_integral_mul_smoothUnimodalApprox hab
    (measurable_score_slice hs.measurable x₂)
    (hs.integrable (gaussianPDFReal_mem_smoothStrictlyUnimodalDensities (μ := x₁) one_ne_zero) x₂)
  have hscaled : (b - a)⁻¹ * ∫ y in a..b, s (x₁, y) ≤ (b - a)⁻¹ * ∫ y in a..b, s (x₂, y) :=
    le_of_tendsto_of_tendsto' hlim₁ hlim₂ hle_n
  have hinv_pos : 0 < (b - a)⁻¹ := inv_pos.mpr (sub_pos.mpr hab)
  exact le_of_mul_le_mul_left hscaled hinv_pos

private lemma intervalIntegral_eq_of_isStrictlyConsistent_smoothUnimodal {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume smoothStrictlyUnimodalDensities modeSet s)
    {x₀ x₁ x₂ x₃ : ℝ} (h₀₁ : x₀ ≤ x₁) (h₁₂ : x₁ < x₂) (h₂₃ : x₂ ≤ x₃) :
    ∫ y in x₀..x₃, s (x₁, y) = ∫ y in x₀..x₃, s (x₂, y) := by
  have h03 : x₀ < x₃ := lt_of_le_of_lt h₀₁ (lt_of_lt_of_le h₁₂ h₂₃)
  have hx₁ : x₁ ∈ Icc x₀ x₃ := ⟨h₀₁, h₁₂.le.trans h₂₃⟩
  have hx₂ : x₂ ∈ Icc x₀ x₃ := ⟨h₀₁.trans h₁₂.le, h₂₃⟩
  exact le_antisymm
    (intervalIntegral_le_of_smoothUnimodalApprox hs h03 hx₁)
    (intervalIntegral_le_of_smoothUnimodalApprox hs h03 hx₂)

private lemma intervalIntegral_sub_eq_zero_of_smoothUnimodal {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume smoothStrictlyUnimodalDensities modeSet s)
    {u x₁ x₂ v : ℝ} (hu : u ≤ x₁) (h₁₂ : x₁ < x₂) (hv : x₂ ≤ v) :
    ∫ y in u..v, (s (x₁, y) - s (x₂, y)) = 0 := by
  rw [intervalIntegral.integral_sub
    (intervalIntegrable_of_isStrictlyConsistent_smoothUnimodal hs u v x₁)
    (intervalIntegrable_of_isStrictlyConsistent_smoothUnimodal hs u v x₂)]
  exact sub_eq_zero.mpr (intervalIntegral_eq_of_isStrictlyConsistent_smoothUnimodal hs hu h₁₂ hv)

/-- **Exterior constancy (smooth version)**: for any scoring function `s` strictly consistent for
`modeSet` on smooth strictly unimodal densities and any `x₁ ≤ x₂`, `s (x₁, y) = s (x₂, y)` for
Lebesgue almost all `y ∉ (x₁, x₂)`. -/
theorem lemma_first_smooth {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume smoothStrictlyUnimodalDensities modeSet s)
    {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) :
    ∀ᵐ y ∂volume, y ∉ Ioo x₁ x₂ → s (x₁, y) = s (x₂, y) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact ae_of_all _ fun _ _ ↦ rfl
  let φ : ℝ → ℝ := fun y ↦ s (x₁, y) - s (x₂, y)
  have hφ_int : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b ↦
    (intervalIntegrable_of_isStrictlyConsistent_smoothUnimodal hs a b x₁).sub
      (intervalIntegrable_of_isStrictlyConsistent_smoothUnimodal hs a b x₂)
  have hI₁₂ : ∫ y in x₁..x₂, φ y = 0 :=
    intervalIntegral_sub_eq_zero_of_smoothUnimodal hs le_rfl hlt le_rfl
  have hright : φ =ᵐ[volume.restrict (Ioi x₂)] 0 := by
    refine ae_eq_zero_restrict_Ioi_of_forall_intervalIntegral_eq_zero
      (fun b _ ↦ hφ_int x₂ b) fun c d hc hcd ↦ ?_
    have hx₂d : ∫ y in x₂..d, φ y = 0 := by
      have hx₁d : ∫ y in x₁..d, φ y = 0 :=
        intervalIntegral_sub_eq_zero_of_smoothUnimodal hs le_rfl hlt (hc.trans hcd)
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hφ_int x₁ x₂) (hφ_int x₂ d)
      linarith
    have hx₂c : ∫ y in x₂..c, φ y = 0 := by
      have hx₁c : ∫ y in x₁..c, φ y = 0 :=
        intervalIntegral_sub_eq_zero_of_smoothUnimodal hs le_rfl hlt hc
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hφ_int x₁ x₂) (hφ_int x₂ c)
      linarith
    have hsub := intervalIntegral.integral_interval_sub_left (hφ_int x₂ d) (hφ_int x₂ c)
    linarith
  have hleft : φ =ᵐ[volume.restrict (Iio x₁)] 0 := by
    refine ae_eq_zero_restrict_Iio_of_forall_intervalIntegral_eq_zero
      (fun a _ ↦ hφ_int a x₁) fun c d hcd hd ↦ ?_
    have hcx₁ : ∫ y in c..x₁, φ y = 0 := by
      have hcx₂ : ∫ y in c..x₂, φ y = 0 :=
        intervalIntegral_sub_eq_zero_of_smoothUnimodal hs (hcd.trans hd) hlt le_rfl
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hφ_int c x₁) (hφ_int x₁ x₂)
      linarith
    have hdx₁ : ∫ y in d..x₁, φ y = 0 := by
      have hdx₂ : ∫ y in d..x₂, φ y = 0 :=
        intervalIntegral_sub_eq_zero_of_smoothUnimodal hs hd hlt le_rfl
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hφ_int d x₁) (hφ_int x₁ x₂)
      linarith
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hφ_int c d) (hφ_int d x₁)
    linarith
  have hae_right : ∀ᵐ y ∂volume, x₂ < y → s (x₁, y) = s (x₂, y) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hright
    exact hright.mono fun y hy hxy ↦ sub_eq_zero.mp (hy hxy)
  have hae_left : ∀ᵐ y ∂volume, y < x₁ → s (x₁, y) = s (x₂, y) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hleft
    exact hleft.mono fun y hy hyx ↦ sub_eq_zero.mp (hy hyx)
  have hne₁ : ∀ᵐ y ∂volume, y ≠ x₁ := ae_iff.mpr (by simp)
  have hne₂ : ∀ᵐ y ∂volume, y ≠ x₂ := ae_iff.mpr (by simp)
  filter_upwards [hae_right, hae_left, hne₁, hne₂] with y hyr hyl h1 h2 hnot
  rcases lt_or_ge y x₁ with hy_lt | hy_ge
  · exact hyl hy_lt
  · have hx₁_lt : x₁ < y := lt_of_le_of_ne hy_ge h1.symm
    have hx₂_le : x₂ ≤ y := by
      by_contra hlt2
      push Not at hlt2
      exact hnot ⟨hx₁_lt, hlt2⟩
    exact hyr (lt_of_le_of_ne hx₂_le h2.symm)

/-- **Exterior constancy**: for any scoring function `s` strictly consistent for `modeSet` on
`strictlyUnimodalContDensities` and any `x₁ ≤ x₂`, `s (x₁, y) = s (x₂, y)` for Lebesgue almost
all `y ∉ (x₁, x₂)`. -/
theorem lemma_first {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume strictlyUnimodalContDensities modeSet s)
    {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) :
    ∀ᵐ y ∂volume, y ∉ Ioo x₁ x₂ → s (x₁, y) = s (x₂, y) :=
  lemma_first_smooth (hs.mono smoothStrictlyUnimodalDensities_subset_strictlyUnimodalContDensities)
    hle

private lemma badSet_null_of_lemma_first {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume smoothStrictlyUnimodalDensities modeSet s) (a : ℝ) :
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∉ uIcc a p.1 ∧ s p ≠ s (a, p.2)}
    MeasurableSet E ∧ (volume.prod volume) E = 0 := by
  intro E
  have hmeas_int : MeasurableSet {p : ℝ × ℝ | p.2 ∈ uIcc a p.1} := by
    have heq : {p : ℝ × ℝ | p.2 ∈ uIcc a p.1} =
        {p : ℝ × ℝ | min a p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ max a p.1} := by
      ext p
      simp [uIcc, mem_Icc]
    rw [heq]
    exact (measurableSet_le (measurable_const.min measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.max measurable_fst))
  have hmeas_neq : MeasurableSet {p : ℝ × ℝ | s p ≠ s (a, p.2)} :=
    (measurableSet_eq_fun hs.measurable
      (hs.measurable.comp (measurable_const.prodMk measurable_snd))).compl
  have hE_meas : MeasurableSet E := hmeas_int.compl.inter hmeas_neq
  refine ⟨hE_meas, (null_prod_iff_ae_section_null_of_measurableSet hE_meas).mpr ?_⟩
  refine ae_of_all _ fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' E = {y : ℝ | ¬ (y ∉ uIcc a x → s (x, y) = s (a, y))} := by
    ext y
    simp only [E, mem_preimage, Set.mem_ofPred_eq, not_imp]
  rw [hpre, ← ae_iff]
  have h1 := lemma_first_smooth hs (min_le_max : min a x ≤ max a x)
  filter_upwards [h1] with y hy hy_not
  have hy_not_Ioo : y ∉ Ioo (min a x) (max a x) := fun h ↦ hy_not (Ioo_subset_Icc_self h)
  have heq := hy hy_not_Ioo
  rcases le_total a x with hax | hxa
  · simpa [min_eq_left hax, max_eq_right hax] using heq.symm
  · simpa [min_eq_right hxa, max_eq_left hxa] using heq

/-- **Off-diagonal section reduction (smooth version)**: for any scoring function `s` strictly
consistent for `modeSet` on smooth strictly unimodal densities and any `a, b : ℝ`,
`s (x, y) = s (a, y) * 1{x < y} + s (b, y) * 1{y < x}` for Lebesgue almost all
`(x, y) ∈ ℝ × [a, b]` (in particular for all `a < b`). -/
theorem lemma_second_smooth {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume smoothStrictlyUnimodalDensities modeSet s) (a b : ℝ) :
    ∀ᵐ p ∂(volume.prod volume).restrict (Set.univ ×ˢ Icc a b),
      s p = if p.1 < p.2 then s (a, p.2) else if p.2 < p.1 then s (b, p.2) else 0 := by
  let Ea : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∉ uIcc a p.1 ∧ s p ≠ s (a, p.2)}
  let Eb : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∉ uIcc b p.1 ∧ s p ≠ s (b, p.2)}
  obtain ⟨-, hEa_null⟩ := badSet_null_of_lemma_first hs a
  obtain ⟨-, hEb_null⟩ := badSet_null_of_lemma_first hs b
  have hdiag_null : (volume.prod volume) {p : ℝ × ℝ | p.1 = p.2} = 0 :=
    erratum_shadowedSection_counterexample.2.1
  have hya_null : (volume.prod volume) ((Set.univ : Set ℝ) ×ˢ ({a} : Set ℝ)) = 0 := by
    rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hyb_null : (volume.prod volume) ((Set.univ : Set ℝ) ×ˢ ({b} : Set ℝ)) = 0 := by
    rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hae_Ea : ∀ᵐ p ∂volume.prod volume, p ∉ Ea :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hEa_null)
  have hae_Eb : ∀ᵐ p ∂volume.prod volume, p ∉ Eb :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hEb_null)
  have hae_diag : ∀ᵐ p ∂volume.prod volume, p.1 ≠ p.2 :=
    ae_iff.mpr (by simpa only [ne_eq, not_not] using hdiag_null)
  have hae_ya : ∀ᵐ p ∂volume.prod volume, p ∉ (Set.univ : Set ℝ) ×ˢ ({a} : Set ℝ) :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hya_null)
  have hae_yb : ∀ᵐ p ∂volume.prod volume, p ∉ (Set.univ : Set ℝ) ×ˢ ({b} : Set ℝ) :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hyb_null)
  rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Icc)]
  filter_upwards [hae_Ea, hae_Eb, hae_diag, hae_ya, hae_yb]
    with p hpa hpb hdiag hnya hnyb hp_mem
  have hy_lt_b : p.2 < b := lt_of_le_of_ne hp_mem.2.2 fun h ↦ hnyb ⟨trivial, h⟩
  have ha_lt_y : a < p.2 := lt_of_le_of_ne hp_mem.2.1 fun h ↦ hnya ⟨trivial, h.symm⟩
  split_ifs with h1 h2
  · have hnot_uIcc : p.2 ∉ uIcc a p.1 := fun hmem ↦ (max_lt ha_lt_y h1).not_ge hmem.2
    by_contra hneq
    exact hpa ⟨hnot_uIcc, hneq⟩
  · have hnot_uIcc : p.2 ∉ uIcc b p.1 := fun hmem ↦ (lt_min hy_lt_b h2).not_ge hmem.1
    by_contra hneq
    exact hpb ⟨hnot_uIcc, hneq⟩
  · exact absurd (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) hdiag

/-- **Off-diagonal section reduction**: for any scoring function `s` strictly consistent for
`modeSet` on `strictlyUnimodalContDensities` and any `a, b : ℝ`,
`s (x, y) = s (a, y) * 1{x < y} + s (b, y) * 1{y < x}` for Lebesgue almost all
`(x, y) ∈ ℝ × [a, b]` (in particular for all `a < b`). -/
theorem lemma_second {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume strictlyUnimodalContDensities modeSet s) (a b : ℝ) :
    ∀ᵐ p ∂(volume.prod volume).restrict (Set.univ ×ˢ Icc a b),
      s p = if p.1 < p.2 then s (a, p.2) else if p.2 < p.1 then s (b, p.2) else 0 :=
  lemma_second_smooth (hs.mono smoothStrictlyUnimodalDensities_subset_strictlyUnimodalContDensities)
    a b

/-- **Interior agreement across the diagonal (smooth version)**: for any scoring function `s`
strictly consistent for `modeSet` on smooth strictly unimodal densities and any `a < b`,
`s (a, y) = s (b, y)` for Lebesgue almost all `y ∈ (a, b)`. -/
theorem lemma_third_smooth {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume smoothStrictlyUnimodalDensities modeSet s)
    {a b : ℝ} (hab : a < b) :
    ∀ᵐ y ∂volume.restrict (Ioo a b), s (a, y) = s (b, y) := by
  have h2 := lemma_second_smooth hs a b
  rw [ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Icc)] at h2
  have h2_ae : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, (x, y) ∈ Set.univ ×ˢ Icc a b →
      s (x, y) = if x < y then s (a, y) else if y < x then s (b, y) else 0 :=
    Measure.ae_ae_of_ae_prod h2
  let D : Set ℝ := {x : ℝ | ∀ᵐ y ∂volume, (x, y) ∈ Set.univ ×ˢ Icc a b →
    s (x, y) = if x < y then s (a, y) else if y < x then s (b, y) else 0}
  have hD_null : volume Dᶜ = 0 := ae_iff.mpr h2_ae
  have hD_dense : Dense D := by
    simpa only [compl_compl] using dense_compl_of_measure_eq_zero hD_null
  let δ : ℝ → ℝ := fun y ↦ s (a, y) - s (b, y)
  have hδ_int : ∀ c d : ℝ, a < c → c ≤ d → d < b → IntervalIntegrable δ volume c d :=
    fun c d _ _ _ ↦
      (intervalIntegrable_of_isStrictlyConsistent_smoothUnimodal hs c d a).sub
        (intervalIntegrable_of_isStrictlyConsistent_smoothUnimodal hs c d b)
  have hδ_zero : ∀ c ∈ D, ∀ d ∈ D, a < c → c < d → d < b → ∫ y in c..d, δ y = 0 := by
    intro c hc d hd hac hcd hdb
    let ψ : ℝ → ℝ := (Ioo c d).indicator (fun y ↦ s (b, y) - s (a, y))
    have hψ_meas : Measurable ψ :=
      ((measurable_score_slice hs.measurable b).sub
        (measurable_score_slice hs.measurable a)).indicator measurableSet_Ioo
    have hψ_ae : ∀ᵐ y ∂volume, s (d, y) - s (c, y) = ψ y := by
      have h1 := lemma_first_smooth hs hcd.le
      filter_upwards [h1, hc, hd] with y hy1 hyc hyd
      by_cases hy_in : y ∈ Ioo c d
      · have hy_mem : y ∈ Icc a b := ⟨(hac.trans hy_in.1).le, (hy_in.2.trans hdb).le⟩
        have hcy := hyc ⟨trivial, hy_mem⟩
        have hdy := hyd ⟨trivial, hy_mem⟩
        split_ifs at hcy <;> try linarith [hy_in.1]
        split_ifs at hdy <;> try linarith [hy_in.2]
        simp [ψ, hy_in, hcy, hdy]
      · simp [ψ, hy_in, hy1 hy_in]
    have hψ_gauss_of : ∀ m : ℝ, Integrable (fun y ↦ ψ y * gaussianPDFReal m 1 y) volume := by
      intro m
      have hd_g := hs.integrable (gaussianPDFReal_mem_smoothStrictlyUnimodalDensities
        (μ := m) one_ne_zero) d
      have hc_g := hs.integrable (gaussianPDFReal_mem_smoothStrictlyUnimodalDensities
        (μ := m) one_ne_zero) c
      have hdiff_fun : (fun y ↦ (s (d, y) - s (c, y)) * gaussianPDFReal m 1 y) =
          fun y ↦ s (d, y) * gaussianPDFReal m 1 y - s (c, y) * gaussianPDFReal m 1 y := by
        ext y; ring
      have hdiff_int : Integrable
          (fun y ↦ (s (d, y) - s (c, y)) * gaussianPDFReal m 1 y) volume := by
        rw [hdiff_fun]
        exact hd_g.sub hc_g
      refine hdiff_int.congr ?_
      filter_upwards [hψ_ae] with y hy
      rw [hy]
    have hc_icc : c ∈ Icc c d := left_mem_Icc.mpr hcd.le
    have hd_icc : d ∈ Icc c d := right_mem_Icc.mpr hcd.le
    have hnonneg_n : ∀ n : ℕ, 0 ≤ ∫ y, ψ y * smoothUnimodalApprox c d c n y ∂volume := by
      intro n
      have hmem := smoothUnimodalApprox_mem_smoothStrictlyUnimodalDensities hcd hc_icc n
      have hmode : c ∈ modeSet (smoothUnimodalApprox c d c n) := by
        simp [modeSet_smoothUnimodalApprox hcd hc_icc n]
      have hsc : ∫ y, s (c, y) * smoothUnimodalApprox c d c n y ∂volume ≤
          ∫ y, s (d, y) * smoothUnimodalApprox c d c n y ∂volume :=
        hs.expectedScore_le hmem hmode d
      have hid := integral_sub (hs.integrable hmem d) (hs.integrable hmem c)
      have hcongr : ∫ y, (s (d, y) - s (c, y)) * smoothUnimodalApprox c d c n y ∂volume =
          ∫ y, ψ y * smoothUnimodalApprox c d c n y ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hψ_ae] with y hy
        rw [hy]
      have heq_sub :
          ∫ y, (s (d, y) - s (c, y)) * smoothUnimodalApprox c d c n y ∂volume =
            ∫ y, s (d, y) * smoothUnimodalApprox c d c n y ∂volume -
              ∫ y, s (c, y) * smoothUnimodalApprox c d c n y ∂volume := by
        rw [← hid]
        congr 1; ext y; ring
      linarith
    have hnonpos_n : ∀ n : ℕ, ∫ y, ψ y * smoothUnimodalApprox c d d n y ∂volume ≤ 0 := by
      intro n
      have hmem := smoothUnimodalApprox_mem_smoothStrictlyUnimodalDensities hcd hd_icc n
      have hmode : d ∈ modeSet (smoothUnimodalApprox c d d n) := by
        simp [modeSet_smoothUnimodalApprox hcd hd_icc n]
      have hsc : ∫ y, s (d, y) * smoothUnimodalApprox c d d n y ∂volume ≤
          ∫ y, s (c, y) * smoothUnimodalApprox c d d n y ∂volume :=
        hs.expectedScore_le hmem hmode c
      have hid := integral_sub (hs.integrable hmem d) (hs.integrable hmem c)
      have hcongr : ∫ y, (s (d, y) - s (c, y)) * smoothUnimodalApprox c d d n y ∂volume =
          ∫ y, ψ y * smoothUnimodalApprox c d d n y ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hψ_ae] with y hy
        rw [hy]
      have heq_sub :
          ∫ y, (s (d, y) - s (c, y)) * smoothUnimodalApprox c d d n y ∂volume =
            ∫ y, s (d, y) * smoothUnimodalApprox c d d n y ∂volume -
              ∫ y, s (c, y) * smoothUnimodalApprox c d d n y ∂volume := by
        rw [← hid]
        congr 1; ext y; ring
      linarith
    have hlim_c := tendsto_integral_mul_smoothUnimodalApprox hcd hψ_meas (hψ_gauss_of c)
    have hlim_d := tendsto_integral_mul_smoothUnimodalApprox hcd hψ_meas (hψ_gauss_of d)
    have hpos_lim : 0 ≤ (d - c)⁻¹ * ∫ y in c..d, ψ y :=
      ge_of_tendsto hlim_c (Eventually.of_forall hnonneg_n)
    have hneg_lim : (d - c)⁻¹ * ∫ y in c..d, ψ y ≤ 0 :=
      le_of_tendsto hlim_d (Eventually.of_forall hnonpos_n)
    have hψ_eq0 : ∫ y in c..d, ψ y = 0 := by
      have hscaled0 : (d - c)⁻¹ * ∫ y in c..d, ψ y = 0 := le_antisymm hneg_lim hpos_lim
      exact (mul_eq_zero.mp hscaled0).resolve_left (inv_ne_zero (sub_pos.mpr hcd).ne')
    have hint_neg : ∫ y in c..d, ψ y = -∫ y in c..d, δ y := by
      rw [intervalIntegral.integral_of_le hcd.le, intervalIntegral.integral_of_le hcd.le]
      have hae_ioc : ψ =ᵐ[volume.restrict (Ioc c d)] (fun y ↦ -δ y) := by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        have hne_d : ∀ᵐ y ∂volume, y ≠ d := ae_iff.mpr (by simp)
        filter_upwards [hne_d] with y hne hy_ioc
        have hy_oo : y ∈ Ioo c d := ⟨hy_ioc.1, lt_of_le_of_ne hy_ioc.2 hne⟩
        simp only [ψ, indicator_of_mem hy_oo, δ]
        ring
      rw [integral_congr_ae hae_ioc, integral_neg]
    linarith
  have hae_Ioo := ae_eq_zero_restrict_Ioo_of_dense_intervalIntegral_eq_zero hab hD_dense
    hδ_int hδ_zero
  exact hae_Ioo.mono fun y hy ↦ sub_eq_zero.mp hy

/-- **Interior agreement across the diagonal**: for any scoring function `s` strictly consistent for
`modeSet` on `strictlyUnimodalContDensities` and any `a < b`, `s (a, y) = s (b, y)` for Lebesgue
almost all `y ∈ (a, b)`. -/
theorem lemma_third {s : ℝ × ℝ → ℝ}
    (hs : IsStrictlyConsistent volume strictlyUnimodalContDensities modeSet s)
    {a b : ℝ} (hab : a < b) :
    ∀ᵐ y ∂volume.restrict (Ioo a b), s (a, y) = s (b, y) :=
  lemma_third_smooth (hs.mono smoothStrictlyUnimodalDensities_subset_strictlyUnimodalContDensities)
    hab

end ScoringProof

/-! ### Non-elicitability of the mode and positive Gaussian benchmark -/

section MainResults

/-- **Stronger main theorem**: the mode functional `modeSet` is not elicitable relative to the class
`smoothStrictlyUnimodalDensities` of smooth strictly unimodal Lebesgue probability densities. -/
theorem mode_not_elicitable_smoothUnimodal :
    ¬ IsElicitable volume smoothStrictlyUnimodalDensities modeSet := by
  rw [isElicitable_iff]
  rintro ⟨s, hs⟩
  have h1 : ∀ᵐ y ∂volume, y ∉ Ioo (0 : ℝ) 1 → s (0, y) = s (1, y) :=
    lemma_first_smooth hs zero_le_one
  have h3 : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), s (0, y) = s (1, y) :=
    lemma_third_smooth hs zero_lt_one
  rw [ae_restrict_iff' measurableSet_Ioo] at h3
  have hae : ∀ᵐ y ∂volume, s (0, y) = s (1, y) := by
    filter_upwards [h1, h3] with y hy1 hy3
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · exact hy3 hy
    · exact hy1 hy
  have hf : gaussianPDFReal 0 1 ∈ smoothStrictlyUnimodalDensities :=
    gaussianPDFReal_mem_smoothStrictlyUnimodalDensities one_ne_zero
  have hm0 : (0 : ℝ) ∈ modeSet (gaussianPDFReal 0 1) := by
    simp [gaussianPDFReal_modeSet one_ne_zero]
  have hm1 : (1 : ℝ) ∉ modeSet (gaussianPDFReal 0 1) := by
    simp [gaussianPDFReal_modeSet one_ne_zero]
  have hlt := hs.expectedScore_lt hf hm0 hm1
  have heq : ∫ y, s (0, y) * gaussianPDFReal 0 1 y ∂volume =
      ∫ y, s (1, y) * gaussianPDFReal 0 1 y ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [hy]
  linarith

/-- **Main theorem**: the mode functional `modeSet` is not elicitable relative to the class
`strictlyUnimodalContDensities` of continuous strictly unimodal Lebesgue probability densities. -/
theorem mode_not_elicitable_unimodal :
    ¬ IsElicitable volume strictlyUnimodalContDensities modeSet :=
  not_isElicitable_of_subset smoothStrictlyUnimodalDensities_subset_strictlyUnimodalContDensities
    mode_not_elicitable_smoothUnimodal

/-- The mode functional `modeSet` is not elicitable relative to any superclass
`F ⊇ strictlyUnimodalContDensities`. -/
theorem mode_not_elicitable_of_subset {F : Set (ℝ → ℝ)}
    (hsub : strictlyUnimodalContDensities ⊆ F) :
    ¬ IsElicitable volume F modeSet :=
  not_isElicitable_of_subset hsub mode_not_elicitable_unimodal

/-- The mode functional `modeSet` is not elicitable relative to the class `continuousDensities` of
all continuous Lebesgue probability densities. -/
theorem mode_not_elicitable_continuous :
    ¬ IsElicitable volume continuousDensities modeSet :=
  mode_not_elicitable_of_subset strictlyUnimodalContDensities_subset_continuousDensities

/-- The mode functional `modeSet` is not elicitable relative to the class `unimodalDensities` of
all Khintchine unimodal Lebesgue probability densities. -/
theorem mode_not_elicitable_khintchineUnimodal :
    ¬ IsElicitable volume unimodalDensities modeSet :=
  mode_not_elicitable_of_subset strictlyUnimodalContDensities_subset_unimodalDensities

/-- The mode functional `modeSet` is not elicitable relative to the class
`uniqueGlobalMaxDensities` of Lebesgue probability densities with a unique global maximum. -/
theorem mode_not_elicitable_uniqueGlobalMax :
    ¬ IsElicitable volume uniqueGlobalMaxDensities modeSet :=
  mode_not_elicitable_of_subset strictlyUnimodalContDensities_subset_uniqueGlobalMaxDensities

/-- The mode functional `modeSet` is not elicitable relative to the class `allLebesgueDensities` of
all Lebesgue probability densities on `ℝ`. -/
theorem mode_not_elicitable_allLebesgue :
    ¬ IsElicitable volume allLebesgueDensities modeSet :=
  mode_not_elicitable_of_subset
    (strictlyUnimodalContDensities_subset_continuousDensities.trans
      continuousDensities_subset_allLebesgueDensities)

/-- Positive non-vacuity benchmark: on the family of non-degenerate Gaussian densities (a genuine
nontrivial subclass of `smoothStrictlyUnimodalDensities`), `modeSet` coincides with `meanSet` and is
strictly elicited by the squared loss `(x, y) ↦ (x - y) ^ 2`. -/
theorem mode_isElicitable_gaussian :
    let G : Set (ℝ → ℝ) := {f | ∃ (μ : ℝ) (v : ℝ≥0), v ≠ 0 ∧ f = gaussianPDFReal μ v}
    G ⊆ smoothStrictlyUnimodalDensities ∧
      IsStrictlyConsistent volume G modeSet (fun p ↦ (p.1 - p.2) ^ 2) ∧
      IsElicitable volume G modeSet := by
  intro G
  have hsub : G ⊆ smoothStrictlyUnimodalDensities := by
    rintro f ⟨μ, v, hv, rfl⟩
    exact gaussianPDFReal_mem_smoothStrictlyUnimodalDensities hv
  have hsub2 : G ⊆ {f | IsProbDensity volume f ∧ Integrable (fun y ↦ y ^ 2 * f y) volume} := by
    rintro f ⟨μ, v, hv, rfl⟩
    exact ⟨gaussianPDFReal_isProbDensity hv, gaussianPDFReal_integrable_sq_mul μ hv⟩
  have hT : ∀ f ∈ G, meanSet f = modeSet f := by
    rintro f ⟨μ, v, hv, rfl⟩
    rw [gaussianPDFReal_meanSet μ hv, gaussianPDFReal_modeSet hv]
  have hsc : IsStrictlyConsistent volume G modeSet (fun p ↦ (p.1 - p.2) ^ 2) :=
    (squaredLoss_isStrictlyConsistent_mean.mono hsub2).congr_functional hT
  exact ⟨hsub, hsc, isElicitable_iff.2 ⟨_, hsc⟩⟩

end MainResults

end Papers.arxiv_2109_00464
