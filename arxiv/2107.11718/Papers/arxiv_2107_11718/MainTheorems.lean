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

public import Papers.arxiv_2107_11718.OneDimFrontier
public import Papers.arxiv_2107_11718.QuarticEndpoint
public import Papers.arxiv_2107_11718.RadialPotential
public import Papers.arxiv_2107_11718.ShellMinimizers
public import Papers.arxiv_2107_11718.SimplexFrontier

import Papers.arxiv_2107_11718.Existence

/-!
# Unified Main Theorems for Spherical Shell and Simplex Minimizers

This module packages the main classification theorems of Davies–Lim–McCann
(`main.tex`) into single top-level statements:

* **Theorem 2.2 (`radialPotential_single_inflection_classification`)**:
  global Hölder regularity `C^{\lceil \alpha \rceil - 1, \alpha - (\lceil \alpha \rceil - 1)}`,
  non-odd-integer `C^{\lfloor \alpha \rfloor, \alpha - \lfloor \alpha \rfloor}` regularity,
  `C^3` regularity away from `0`, strict third-derivative positivity on `(0, \infty)`, and the
  unique inflection radius `R \ge 0`.
* **Corollary 2.3(c)**
  (`isGlobalMinimizer_prob_iff_exists_translate_sphericalShell_main`):
  unified classification of probability global minimizers for all `(n, \alpha, \beta)` in
  `InMainRange n \alpha \beta` (combining `2 < \alpha < 4` for `n \ge 2` and `\alpha > 3` for
  `n = 1` without restricting `\alpha < 4` in dimension `1`).
* **Theorem 2.4 (`frontier_beta_two_classification`)**:
  complete characterization of energy minimizers on `\beta = 2` in dimensions `n \ge 2` across
  `2 < \alpha < 4`, `\alpha = 4` (both centered characterization and unconditional global-minimizer
  translation-equivalence characterization), and `\alpha > 4`.

## Main declarations

* `Papers.arxiv_2107_11718.radialPotential_single_inflection_classification`,
  `Papers.arxiv_2107_11718.isGlobalMinimizer_prob_iff_exists_translate_sphericalShell_main`,
  `Papers.arxiv_2107_11718.isGlobalMinimizer_prob_four_two_iff`,
  `Papers.arxiv_2107_11718.frontier_beta_two_classification`.

## Source correspondence

* `main.tex`:
  - Theorem 2.2 (lines 598–615):
    `Papers.arxiv_2107_11718.radialPotential_single_inflection_classification`.
  - Corollary 2.3(c) (line 635):
    `Papers.arxiv_2107_11718.isGlobalMinimizer_prob_iff_exists_translate_sphericalShell_main`.
  - Theorem 2.4(i)–(iii) (lines 672–685):
    `Papers.arxiv_2107_11718.isGlobalMinimizer_prob_four_two_iff`,
    `Papers.arxiv_2107_11718.frontier_beta_two_classification`.

## Formalization notes

* Incorporates the sharp odd-integer regularity bound
  `C^{\lceil \alpha \rceil - 1, \alpha - (\lceil \alpha \rceil - 1)}` for Theorem 2.2
  and the true critical shell radius `optimalShellRadius n α` in Corollary 2.3(c)
  (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

/-- Unified radial-potential theorem: for `(n, α, β)` in the main range, `μ` spherically symmetric
and compactly supported, and unit direction `e`, `radialProfile α β μ e` enjoys global
`C^{⌈α⌉₊ - 1, α - (⌈α⌉₊ - 1)}` regularity (and `C^{⌊α⌋₊, α - ⌊α⌋₊}` off odd integers), `C^3`
regularity away from `0`, strictly positive third derivative on `(0, ∞)`, and a single inflection
radius `R ≥ 0`. -/
theorem radialPotential_single_inflection_classification {n : ℕ} {α β : ℝ}
    (h : InMainRange n α β) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hss : IsSphericallySymmetric μ) (hc : HasCompactSupportMeasure μ)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    ContDiff ℝ (⌈α⌉₊ - 1) (radialProfile α β μ e) ∧
      (∀ a b : ℝ, ∃ C : ℝ≥0, ∃ hγ : 0 ≤ α - ((⌈α⌉₊ - 1 : ℕ) : ℝ),
        HolderOnWith C ⟨α - ((⌈α⌉₊ - 1 : ℕ) : ℝ), hγ⟩
          (iteratedDeriv (⌈α⌉₊ - 1) (radialProfile α β μ e)) (Icc a b)) ∧
      ((¬ ∃ m : ℕ, Odd m ∧ α = (m : ℝ)) →
        ContDiff ℝ ⌊α⌋₊ (radialProfile α β μ e) ∧
        ∀ a b : ℝ, ∃ C : ℝ≥0, ∃ hγ : 0 ≤ α - (⌊α⌋₊ : ℝ),
          HolderOnWith C ⟨α - (⌊α⌋₊ : ℝ), hγ⟩
            (iteratedDeriv ⌊α⌋₊ (radialProfile α β μ e)) (Icc a b)) ∧
      ContDiffOn ℝ 3 (radialProfile α β μ e) {r : ℝ | r ≠ 0} ∧
      (∀ r > 0, 0 < iteratedDeriv 3 (radialProfile α β μ e) r) ∧
      ∃ R : ℝ, 0 ≤ R ∧
        StrictConcaveOn ℝ (Icc (-R) R) (radialProfile α β μ e) ∧
        StrictConvexOn ℝ (Ici R) (radialProfile α β μ e) ∧
        StrictConvexOn ℝ (Iic (-R)) (radialProfile α β μ e) := by
  refine ⟨radialProfile_contDiff_ceil_sub_one h hc he,
    fun a b ↦ radialProfile_holderOnWith_ceil_sub_one h hc he a b,
    fun hnot ↦ ⟨radialProfile_contDiff_floor_of_not_odd h hnot hc he,
      fun a b ↦ radialProfile_holderOnWith_floor_of_not_odd h hnot hc he a b⟩,
    contDiffOn_three_radialProfile_ne_zero h hss hc he,
    fun r hr ↦ iteratedDeriv_three_radialProfile_pos h hss hc he hr,
    exists_inflectionRadius_radialProfile h hss hc he⟩

/-- Unified probability global minimizer classification across the entire main range
`InMainRange n α β`: for either `n ≥ 2, 2 < α < 4` or `n = 1, α > 3` (with `β = 2`), `μ` is a
global minimizer of `interactionEnergy (interactionKernel α β)` over probability measures iff `μ`
is a translate of `sphericalShell n (optimalShellRadius n α)`. -/
theorem isGlobalMinimizer_prob_iff_exists_translate_sphericalShell_main {n : ℕ} [NeZero n]
    {α β : ℝ} (hrange : InMainRange n α β) {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsGlobalMinimizer (interactionKernel α β) {ν | IsProbabilityMeasure ν} μ ↔
      ∃ a : EuclideanSpace ℝ (Fin n),
        μ = (sphericalShell n (optimalShellRadius n α)).map (· + a) := by
  rcases inMainRange_iff.mp hrange with ⟨rfl, ⟨hn2, hα2, hα4⟩ | ⟨rfl, hα3⟩⟩
  · exact isGlobalMinimizer_prob_iff_exists_translate_sphericalShell
      (inMainRange_iff.mpr ⟨rfl, Or.inl ⟨hn2, hα2, hα4⟩⟩) hα4
  · rw [optimalShellRadius_one (by linarith)]
    exact isGlobalMinimizer_prob_fin_one_iff_exists_translate_sphericalShell_half hα3.le

private lemma isCentered_map_sub_of_interactionEnergy_lt_top_four {n : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (hlt : interactionEnergy (interactionKernel 4 2) ν < ⊤) :
    let m : EuclideanSpace ℝ (Fin n) := ∫ y, y ∂ν
    IsCentered (ν.map (· - m)) ∧
      interactionEnergy (interactionKernel 4 2) (ν.map (· - m)) =
        interactionEnergy (interactionKernel 4 2) ν := by
  intro m
  have h4_int := integrable_norm_rpow_of_interactionEnergy_lt_top
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4) hlt
  have h1_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖) ν := by
    simpa only [Real.rpow_one] using
      integrable_norm_rpow_of_le zero_le_one (by norm_num : (1 : ℝ) ≤ 4) h4_int
  have hid_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) ν :=
    (integrable_norm_iff aestronglyMeasurable_id).mp h1_int
  have hm_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x - m) :=
    continuous_id.sub continuous_const
  have hprob_map : IsProbabilityMeasure (ν.map (· - m)) :=
    ⟨by rw [Measure.map_apply hm_cont.measurable .univ, preimage_univ, measure_univ]⟩
  refine ⟨isCentered_iff.mpr ⟨hprob_map, ?_, ?_⟩,
    interactionEnergy_map_sub_right (measurable_interactionKernel 4 2) ν m⟩
  · rw [integrable_map_measure continuous_norm.aestronglyMeasurable
      hm_cont.measurable.aemeasurable]
    refine (h1_int.add (integrable_const ‖m‖)).mono'
      (continuous_norm.comp hm_cont).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, Pi.add_apply]
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le x m
  · rw [integral_map (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x)
      hm_cont.measurable.aemeasurable aestronglyMeasurable_id,
      integral_sub hid_int (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]

/-- Global probability minimizer characterization at the quartic-quadratic endpoint `(4, 2)`
without an a priori centering hypothesis: `μ` minimizes `interactionEnergy (interactionKernel 4 2)`
over `IsProbabilityMeasure` iff its centered translate concentrates on the sphere of radius
`√(n / (2n + 2))` and satisfies `HasUniformSecondMomentTensor n`. -/
theorem isGlobalMinimizer_prob_four_two_iff {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsGlobalMinimizer (interactionKernel 4 2) {ν | IsProbabilityMeasure ν} μ ↔
      IsProbabilityMeasure μ ∧
        ∃ m : EuclideanSpace ℝ (Fin n),
          IsCentered (μ.map (· - m)) ∧
          (μ.map (· - m)) (sphere (0 : EuclideanSpace ℝ (Fin n))
            √((n : ℝ) / (2 * (n : ℝ) + 2)))ᶜ = 0 ∧
          HasUniformSecondMomentTensor n (μ.map (· - m)) := by
  constructor
  · intro hmin
    have hprob : IsProbabilityMeasure μ := hmin.mem
    have hsupp := hmin.hasCompactSupportMeasure (by norm_num) (by norm_num)
    let m : EuclideanSpace ℝ (Fin n) := ∫ y, y ∂μ
    let μ₀ : Measure (EuclideanSpace ℝ (Fin n)) := μ.map (· - m)
    have hμ₀_c : IsCentered μ₀ := hsupp.isCentered_map_sub_integral
    have hmin₀ : IsGlobalMinimizer (interactionKernel 4 2) {ν | IsCentered ν} μ₀ := by
      refine isGlobalMinimizer_iff.mpr ⟨hμ₀_c, fun ν hν ↦ ?_⟩
      rw [interactionEnergy_map_sub_right (measurable_interactionKernel 4 2) μ m]
      exact hmin.le hν.isProbabilityMeasure
    obtain ⟨hsph, hten⟩ := (isGlobalMinimizer_centered_four_two_iff hμ₀_c).mp hmin₀
    exact ⟨hprob, m, hμ₀_c, hsph, hten⟩
  · rintro ⟨hprob, m, hc, hsph, hten⟩
    have hmin₀ : IsGlobalMinimizer (interactionKernel 4 2) {ν | IsCentered ν} (μ.map (· - m)) :=
      (isGlobalMinimizer_centered_four_two_iff hc).mpr ⟨hsph, hten⟩
    refine isGlobalMinimizer_iff.mpr ⟨hprob, fun ν hν ↦ ?_⟩
    have : IsProbabilityMeasure ν := hν
    rw [← interactionEnergy_map_sub_right (measurable_interactionKernel 4 2) μ m]
    by_cases htop : interactionEnergy (interactionKernel 4 2) ν = ⊤
    · rw [htop]; exact le_top
    · have hlt : interactionEnergy (interactionKernel 4 2) ν < ⊤ := lt_top_iff_ne_top.mpr htop
      obtain ⟨hν₀_c, hE_eq⟩ := isCentered_map_sub_of_interactionEnergy_lt_top_four hlt
      exact (hmin₀.le hν₀_c).trans_eq hE_eq

/-- Unified centrifugal-line (`β = 2`) classification for dimensions `n ≥ 2` across all three
exponent regimes `2 < α < 4` (unique centered spherical shell), `α = 4` (sphere concentration plus
uniform second-moment tensor), and `α > 4` (unit regular simplex measures). -/
theorem frontier_beta_two_classification {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (∀ α : ℝ, 2 < α → α < 4 → ∀ μ : Measure (EuclideanSpace ℝ (Fin n)),
      IsGlobalMinimizer (interactionKernel α 2) {ν | IsCentered ν} μ ↔
        μ = sphericalShell n (optimalShellRadius n α)) ∧
    (∀ μ : Measure (EuclideanSpace ℝ (Fin n)), (hc : IsCentered μ) →
      (IsGlobalMinimizer (interactionKernel 4 2) {ν | IsCentered ν} μ ↔
        μ (sphere (0 : EuclideanSpace ℝ (Fin n)) √((n : ℝ) / (2 * (n : ℝ) + 2)))ᶜ = 0 ∧
          HasUniformSecondMomentTensor n μ)) ∧
    (∀ α : ℝ, 4 < α → ∀ μ : Measure (EuclideanSpace ℝ (Fin n)),
      IsGlobalMinimizer (interactionKernel α 2) {ν | IsProbabilityMeasure ν} μ ↔
        IsUnitSimplexUniform μ) :=
  ⟨fun _ hα2 hα4 _ ↦ isGlobalMinimizer_centered_iff_eq_sphericalShell_of_two_le hn hα2 hα4,
   fun _ hc ↦ isGlobalMinimizer_centered_four_two_iff hc,
   fun _ hα4 _ ↦ isGlobalMinimizer_gt_four_two_iff_isUnitSimplexUniform hα4⟩

end Papers.arxiv_2107_11718
