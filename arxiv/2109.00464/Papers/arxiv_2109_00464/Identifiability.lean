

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

public import Papers.arxiv_2109_00464.ScoringConsistency

/-!
# Non-Identifiability of the Mode Relative to Continuous Unimodal Densities

Formalization of the identifiability impossibility results of Heinrich-Mertsching and Fissler
("Is the mode elicitable relative to unimodal distributions?").

If a jointly measurable function `v : ℝ × ℝ → ℝ` strictly identifies `modeSet` relative to the
smooth strictly unimodal Lebesgue probability densities (`smoothStrictlyUnimodalDensities`), testing
`v (x, ·)` against smooth unimodal uniform approximants `smoothUnimodalApprox a b x n` on
intervals `[a, b]` containing `x` yields `∫ y in a..b, v (x, y) = 0`. Interval-integral recovery
(`PaperLib.MeasureTheory.ae_eq_zero_restrict_Ioi_of_forall_intervalIntegral_eq_zero` and
`PaperLib.MeasureTheory.ae_eq_zero_restrict_Iio_of_forall_intervalIntegral_eq_zero`) then forces
`v (x, y) = 0` for Lebesgue almost all `y : ℝ`, contradicting strict identification on shifted
Gaussian densities.

## Main declarations

- `Papers.arxiv_2109_00464.identFun_ae_eq_zero_smoothUnimodal`,
  `Papers.arxiv_2109_00464.identFun_ae_eq_zero_unimodal`:
  any strict identification function for `modeSet` on smooth (or continuous) strictly unimodal
  densities vanishes Lebesgue almost everywhere along every `x`-slice.
- `Papers.arxiv_2109_00464.mode_not_identifiable_smoothUnimodal`: stronger non-identifiability
  relative to smooth strictly unimodal probability densities.
- `Papers.arxiv_2109_00464.mode_not_identifiable_unimodal`: main non-identifiability theorem
  relative to continuous strictly unimodal probability densities (`\F_0`).
- `Papers.arxiv_2109_00464.mode_not_identifiable_of_subset`,
  `Papers.arxiv_2109_00464.mode_not_identifiable_uniqueGlobalMax`,
  `Papers.arxiv_2109_00464.mode_not_identifiable_continuous`,
  `Papers.arxiv_2109_00464.mode_not_identifiable_khintchineUnimodal`,
  `Papers.arxiv_2109_00464.mode_not_identifiable_allLebesgue`:
  superclass non-identifiability corollaries.
- `Papers.arxiv_2109_00464.mode_isIdentifiable_gaussian`: positive non-vacuity benchmark showing
  that `(x, y) ↦ x - y` strictly identifies `modeSet` on the non-degenerate Gaussian subclass of
  `smoothStrictlyUnimodalDensities`.

## Source correspondence

From `paper_arxiv_v2.tex`:

- Theorem 6, lines 367--369: `Papers.arxiv_2109_00464.mode_not_identifiable_unimodal`.
- Line 370 (`\citet[Lemma 1]{DearbornFrongillo2020}`):
  `Papers.arxiv_2109_00464.mode_not_identifiable_uniqueGlobalMax`.
- Line 371 (superclass corollaries): `Papers.arxiv_2109_00464.mode_not_identifiable_of_subset`,
  `Papers.arxiv_2109_00464.mode_not_identifiable_continuous`,
  `Papers.arxiv_2109_00464.mode_not_identifiable_khintchineUnimodal`,
  `Papers.arxiv_2109_00464.mode_not_identifiable_allLebesgue`.
- Lines 373--379 (proof for smooth approximants):
  `Papers.arxiv_2109_00464.identFun_ae_eq_zero_smoothUnimodal`,
  `Papers.arxiv_2109_00464.identFun_ae_eq_zero_unimodal`,
  `Papers.arxiv_2109_00464.mode_not_identifiable_smoothUnimodal`.
-/

public section

open Filter InformationTheory MeasureTheory PaperLib PaperLib.MeasureTheory PaperLib.Statistics
  ProbabilityTheory Set
open scoped NNReal Real Topology

namespace Papers.arxiv_2109_00464

private lemma intervalIntegral_identFun_eq_zero {v : ℝ × ℝ → ℝ}
    (hv : IsStrictlyIdentifiable volume smoothStrictlyUnimodalDensities modeSet v)
    {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    ∫ y in a..b, v (x, y) = 0 := by
  have hmeas : Measurable (fun y : ℝ ↦ v (x, y)) :=
    hv.measurable.comp (measurable_const.prodMk measurable_id')
  have hgauss : Integrable (fun y ↦ v (x, y) * gaussianPDFReal x 1 y) volume :=
    hv.integrable (gaussianPDFReal_mem_smoothStrictlyUnimodalDensities (μ := x) one_ne_zero) x
  have hlim := tendsto_integral_mul_smoothUnimodalApprox hab hmeas hgauss
  have hzero_n : ∀ n : ℕ, ∫ y, v (x, y) * smoothUnimodalApprox a b x n y ∂volume = 0 := by
    intro n
    have hmem := smoothUnimodalApprox_mem_smoothStrictlyUnimodalDensities hab hx n
    have hmode : x ∈ modeSet (smoothUnimodalApprox a b x n) := by
      simp [modeSet_smoothUnimodalApprox hab hx n]
    exact (hv.integral_eq_zero_iff hmem x).2 hmode
  have hlim0 : (b - a)⁻¹ * ∫ y in a..b, v (x, y) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun _ ↦ (hzero_n _).symm)
  exact (mul_eq_zero.mp hlim0).resolve_left (inv_ne_zero (sub_pos.mpr hab).ne')

/-- Any strict identification function `v` for `modeSet` on `smoothStrictlyUnimodalDensities`
vanishes Lebesgue almost everywhere in `y` for every fixed `x : ℝ`. -/
theorem identFun_ae_eq_zero_smoothUnimodal {v : ℝ × ℝ → ℝ}
    (hv : IsStrictlyIdentifiable volume smoothStrictlyUnimodalDensities modeSet v) (x : ℝ) :
    ∀ᵐ y ∂volume, v (x, y) = 0 := by
  have hmeas : Measurable (fun y : ℝ ↦ v (x, y)) :=
    hv.measurable.comp (measurable_const.prodMk measurable_id')
  have hv_int : ∀ a b : ℝ, IntervalIntegrable (fun y ↦ v (x, y)) volume a b := fun a b ↦
    intervalIntegrable_of_integrable_mul_gaussianPDFReal one_ne_zero hmeas
      (hv.integrable (gaussianPDFReal_mem_smoothStrictlyUnimodalDensities (μ := x) one_ne_zero) x)
      a b
  have hright : (fun y ↦ v (x, y)) =ᵐ[volume.restrict (Ioi x)] 0 := by
    refine ae_eq_zero_restrict_Ioi_of_forall_intervalIntegral_eq_zero
      (fun b _ ↦ hv_int x b) fun c d hc hcd ↦ ?_
    rcases eq_or_lt_of_le hcd with rfl | hcd_lt
    · exact intervalIntegral.integral_same
    have hxd : ∫ y in x..d, v (x, y) = 0 :=
      intervalIntegral_identFun_eq_zero hv (lt_of_le_of_lt hc hcd_lt)
        ⟨le_rfl, (hc.trans hcd_lt.le)⟩
    have hxc : ∫ y in x..c, v (x, y) = 0 := by
      rcases eq_or_lt_of_le hc with rfl | hc_lt
      · exact intervalIntegral.integral_same
      · exact intervalIntegral_identFun_eq_zero hv hc_lt ⟨le_rfl, hc⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hv_int x c) (hv_int c d)
    linarith
  have hleft : (fun y ↦ v (x, y)) =ᵐ[volume.restrict (Iio x)] 0 := by
    refine ae_eq_zero_restrict_Iio_of_forall_intervalIntegral_eq_zero
      (fun a _ ↦ hv_int a x) fun c d hcd hd ↦ ?_
    rcases eq_or_lt_of_le hcd with rfl | hcd_lt
    · exact intervalIntegral.integral_same
    have hcx : ∫ y in c..x, v (x, y) = 0 :=
      intervalIntegral_identFun_eq_zero hv (lt_of_lt_of_le hcd_lt hd)
        ⟨hcd_lt.le.trans hd, le_rfl⟩
    have hdx : ∫ y in d..x, v (x, y) = 0 := by
      rcases eq_or_lt_of_le hd with rfl | hd_lt
      · exact intervalIntegral.integral_same
      · exact intervalIntegral_identFun_eq_zero hv hd_lt ⟨hd, le_rfl⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hv_int c d) (hv_int d x)
    linarith
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at hright
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hleft
  have hne : ∀ᵐ y ∂volume, y ≠ x := ae_iff.mpr (by simp)
  filter_upwards [hright, hleft, hne] with y hyr hyl hyx
  rcases lt_or_gt_of_ne hyx with hlt | hgt
  · exact hyl hlt
  · exact hyr hgt

/-- Any strict identification function `v` for `modeSet` on `strictlyUnimodalContDensities`
vanishes Lebesgue almost everywhere in `y` for every fixed `x : ℝ`. -/
theorem identFun_ae_eq_zero_unimodal {v : ℝ × ℝ → ℝ}
    (hv : IsStrictlyIdentifiable volume strictlyUnimodalContDensities modeSet v) (x : ℝ) :
    ∀ᵐ y ∂volume, v (x, y) = 0 :=
  identFun_ae_eq_zero_smoothUnimodal
    (hv.mono smoothStrictlyUnimodalDensities_subset_strictlyUnimodalContDensities) x

/-- **Stronger identifiability impossibility**: the mode functional `modeSet` is not identifiable
relative to `smoothStrictlyUnimodalDensities`. -/
theorem mode_not_identifiable_smoothUnimodal :
    ¬ IsIdentifiable volume smoothStrictlyUnimodalDensities modeSet := by
  rw [isIdentifiable_iff]
  rintro ⟨v, hv⟩
  have hzero : ∀ᵐ y ∂volume, v (0, y) = 0 := identFun_ae_eq_zero_smoothUnimodal hv 0
  have hf : gaussianPDFReal 1 1 ∈ smoothStrictlyUnimodalDensities :=
    gaussianPDFReal_mem_smoothStrictlyUnimodalDensities one_ne_zero
  have hint0 : ∫ y, v (0, y) * gaussianPDFReal 1 1 y ∂volume = 0 := by
    have hae : (fun y ↦ v (0, y) * gaussianPDFReal 1 1 y) =ᵐ[volume] 0 :=
      hzero.mono fun y hy ↦ by simp [hy]
    simp [integral_congr_ae hae]
  have hmem : (0 : ℝ) ∈ modeSet (gaussianPDFReal 1 1) :=
    (hv.integral_eq_zero_iff hf 0).1 hint0
  simp [gaussianPDFReal_modeSet one_ne_zero] at hmem

/-- **Main identifiability theorem**: the mode functional `modeSet` is not identifiable relative to
`strictlyUnimodalContDensities` (`\F_0`). -/
theorem mode_not_identifiable_unimodal :
    ¬ IsIdentifiable volume strictlyUnimodalContDensities modeSet :=
  not_isIdentifiable_of_subset smoothStrictlyUnimodalDensities_subset_strictlyUnimodalContDensities
    mode_not_identifiable_smoothUnimodal

/-- The mode functional `modeSet` is not identifiable relative to any superclass
`F ⊇ strictlyUnimodalContDensities`. -/
theorem mode_not_identifiable_of_subset {F : Set (ℝ → ℝ)}
    (hsub : strictlyUnimodalContDensities ⊆ F) :
    ¬ IsIdentifiable volume F modeSet :=
  not_isIdentifiable_of_subset hsub mode_not_identifiable_unimodal

/-- The mode functional `modeSet` is not identifiable relative to `uniqueGlobalMaxDensities`, the
class of Lebesgue probability densities with a unique global maximum. -/
theorem mode_not_identifiable_uniqueGlobalMax :
    ¬ IsIdentifiable volume uniqueGlobalMaxDensities modeSet :=
  mode_not_identifiable_of_subset strictlyUnimodalContDensities_subset_uniqueGlobalMaxDensities

/-- The mode functional `modeSet` is not identifiable relative to `continuousDensities`. -/
theorem mode_not_identifiable_continuous :
    ¬ IsIdentifiable volume continuousDensities modeSet :=
  mode_not_identifiable_of_subset strictlyUnimodalContDensities_subset_continuousDensities

/-- The mode functional `modeSet` is not identifiable relative to `unimodalDensities`. -/
theorem mode_not_identifiable_khintchineUnimodal :
    ¬ IsIdentifiable volume unimodalDensities modeSet :=
  mode_not_identifiable_of_subset strictlyUnimodalContDensities_subset_unimodalDensities

/-- The mode functional `modeSet` is not identifiable relative to `allLebesgueDensities`. -/
theorem mode_not_identifiable_allLebesgue :
    ¬ IsIdentifiable volume allLebesgueDensities modeSet :=
  mode_not_identifiable_of_subset
    (strictlyUnimodalContDensities_subset_continuousDensities.trans
      continuousDensities_subset_allLebesgueDensities)

/-- Positive non-vacuity benchmark: on the family of non-degenerate Gaussian densities (a genuine
nontrivial subclass of `smoothStrictlyUnimodalDensities`), `modeSet` coincides with `meanSet` and is
strictly identified by `(x, y) ↦ x - y`. -/
theorem mode_isIdentifiable_gaussian :
    let G : Set (ℝ → ℝ) := {f | ∃ (μ : ℝ) (v : ℝ≥0), v ≠ 0 ∧ f = gaussianPDFReal μ v}
    G ⊆ smoothStrictlyUnimodalDensities ∧
      IsStrictlyIdentifiable volume G modeSet (fun p ↦ p.1 - p.2) ∧
      IsIdentifiable volume G modeSet := by
  intro G
  have hsub : G ⊆ smoothStrictlyUnimodalDensities := by
    rintro f ⟨μ, v, hv, rfl⟩
    exact gaussianPDFReal_mem_smoothStrictlyUnimodalDensities hv
  have hsub1 : G ⊆ {f | IsProbDensity volume f ∧ Integrable (fun y ↦ y * f y) volume} := by
    rintro f ⟨μ, v, hv, rfl⟩
    exact ⟨gaussianPDFReal_isProbDensity hv, gaussianPDFReal_integrable_mul μ hv⟩
  have hT : ∀ f ∈ G, meanSet f = modeSet f := by
    rintro f ⟨μ, v, hv, rfl⟩
    rw [gaussianPDFReal_meanSet μ hv, gaussianPDFReal_modeSet hv]
  have hid : IsStrictlyIdentifiable volume G modeSet (fun p ↦ p.1 - p.2) :=
    (linearIdentFun_isStrictlyIdentifiable_mean.mono hsub1).congr_functional hT
  exact ⟨hsub, hid, isIdentifiable_iff.2 ⟨_, hid⟩⟩

end Papers.arxiv_2109_00464
