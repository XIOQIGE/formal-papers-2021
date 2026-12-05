module

/- Source paper attribution (adapted work):
Title: Obstructions to extension of Wasserstein distances for variable masses
Authors: Luca Lombardini, Francesco Rossi
Source: arXiv:2112.04763 (https://arxiv.org/abs/2112.04763),
  Proc. Amer. Math. Soc. (2022), DOI: https://doi.org/10.1090/proc/16030
Copyright: Copyright (c) 2021-2022 Luca Lombardini and Francesco Rossi (retained under license).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors or publisher is implied. -/

public import PaperLib.MeasureTheory.OptimalTransport.CompactSupport
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Papers.arxiv_2112_04763.ProductMetrics

/-!
# Obstructions and Extensions for Variable-Mass Wasserstein Metrics

This file formalizes Section 1 (`Main_res_Sect`) and Section 2.1 (`Proof_Sec`) of Luca Lombardini
and Francesco Rossi, *Obstructions to extension of Wasserstein distances for variable masses*
(`arXiv:2112.04763`), establishing scaling rigidity and zero-extension obstructions for metrics on
compactly supported measures over unbounded spaces, together with a positive construction with
non-constant scaling when the probability metric is bounded.

## Main declarations

- `Papers.arxiv_2112_04763.exists_const_scaling_of_unbounded_prob_metric`: general obstruction
  forcing constant fiber scaling whenever a metric on `PosCompactSupportMeasure X` scales each
  constant-mass fiber by `f m * dP` and satisfies local uniform vertical boundedness on an unbounded
  subset `S` of `(CompactSupportProbabilityMeasure X, dP)`.
- `Papers.arxiv_2112_04763.fiber_condition_iff_smulPos`: equivalence between the equal-mass
  normalized fiber condition and the `smulPos` fiber scaling formulation for the `p`-Wasserstein
  distance.
- `Papers.arxiv_2112_04763.exists_const_scaling_of_wasserstein_fiber_unbounded`: scaling rigidity
  for `p`-Wasserstein fibers (`1 ≤ p ≤ ∞`) on
  `PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))` under local uniform vertical boundedness
  on Dirac masses over an unbounded set `s ⊆ ℝⁿ`.
- `Papers.arxiv_2112_04763.no_zero_extension_of_const_fiber_tendsto_zero`: non-existence of two
  distinct probability measures converging to `0` as mass decreases to `0` for any metric on
  `CompactSupportMeasure (EuclideanSpace ℝ (Fin n))` with constant positive `p`-Wasserstein fiber
  scaling.
- `Papers.arxiv_2112_04763.no_extension_to_zero_of_wasserstein_fiber_unbounded`: non-existence of an
  extension of a metric satisfying the unbounded `p`-Wasserstein fiber assumptions to
  `CompactSupportMeasure (EuclideanSpace ℝ (Fin n))` with either bounded distance from `0` along a
  Dirac fiber or two distinct probability measures approaching `0` as mass vanishes.
- `Papers.arxiv_2112_04763.boundedProbWithZeroMetricSpace`: metric space structure on
  `CompactSupportMeasure X` for bounded `(CompactSupportProbabilityMeasure X, dP)` and monotone
  Lipschitz scaling `f : ℝ_{>0} → ℝ_{>0}` tending to `0` at `0`, together with exact distance
  evaluation lemmas, fiber and vertical formulas, convergence to `0`, and a non-constant witness on
  `[0, 1]` with the `1`-Wasserstein metric
  (`Papers.arxiv_2112_04763.exists_nonconst_boundedProbWithZeroMetricSpace_Icc`).

## Source correspondence

- `\label{fiber_condition_Wp}`: `Papers.arxiv_2112_04763.fiber_condition_iff_smulPos`
- General Polish-space / arbitrary-metric unbounded remark (Section 1, lines 182–188):
  `Papers.arxiv_2112_04763.exists_const_scaling_of_unbounded_prob_metric`
- `\label{Teo_pWas}` (Section 1 & Section 2.1):
  `Papers.arxiv_2112_04763.exists_const_scaling_of_wasserstein_fiber_unbounded`
- `\label{Cor_pWas}` (Section 1 & Section 2.1):
  `Papers.arxiv_2112_04763.no_zero_extension_of_const_fiber_tendsto_zero`,
  `Papers.arxiv_2112_04763.no_extension_to_zero_of_wasserstein_fiber_unbounded`
- `\label{general_Teo}` (Section 1 & Section 2.1):
  `Papers.arxiv_2112_04763.boundedProbWithZeroMetricSpace`,
  `Papers.arxiv_2112_04763.boundedProbWithZeroMetricSpace_dist_zero_zero`,
  `Papers.arxiv_2112_04763.boundedProbWithZeroMetricSpace_dist_zero_smulPos`,
  `Papers.arxiv_2112_04763.boundedProbWithZeroMetricSpace_dist_smulPos_zero`,
  `Papers.arxiv_2112_04763.boundedProbWithZeroMetricSpace_dist_smulPos_smulPos`,
  `Papers.arxiv_2112_04763.boundedProbWithZeroMetricSpace_fiber`,
  `Papers.arxiv_2112_04763.boundedProbWithZeroMetricSpace_vertical`,
  `Papers.arxiv_2112_04763.boundedProbWithZeroMetricSpace_tendsto_zero`,
  `Papers.arxiv_2112_04763.exists_nonconst_boundedProbWithZeroMetricSpace_Icc`
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_04763

/-! ### Private helpers -/

private lemma comap_val_nhdsGT_zero_neBot :
    Filter.NeBot (Filter.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))) := by
  rw [Filter.comap_neBot_iff]
  intro t ht
  obtain ⟨u, hu_mem, hu_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hu_mem
  refine ⟨⟨ε / 2, half_pos hε⟩, hu_sub ⟨hball ?_, half_pos hε⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
  linarith

private lemma ediam_univ_subtype {α : Type*} [PseudoMetricSpace α] (s : Set α) :
    Metric.ediam (Set.univ : Set s) = Metric.ediam s := by
  rw [← isometry_subtype_coe.ediam_image Set.univ, Set.image_univ, Subtype.range_coe]

private lemma smulNNReal_toCompactSupportMeasure_eq_smulPos
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {c : ℝ≥0} (hc : 0 < (c : ℝ)) (μ : CompactSupportProbabilityMeasure X) :
    CompactSupportMeasure.smulNNReal c μ.toCompactSupportMeasure =
      (μ.smulPos ⟨(c : ℝ), hc⟩ : CompactSupportMeasure X) := by
  apply CompactSupportMeasure.ext
  rw [CompactSupportMeasure.toMeasure_smulNNReal,
    CompactSupportProbabilityMeasure.toCompactSupportMeasure_toMeasure,
    ← PosCompactSupportMeasure.toMeasure_def,
    CompactSupportProbabilityMeasure.smulPos_toMeasure,
    ENNReal.ofReal_coe_nnreal]

/-! ### 1. General unbounded probability-metric obstruction -/

/-- If a metric `dM` on `PosCompactSupportMeasure X` scales every constant-mass fiber by
`f m * dP` and has locally uniformly bounded vertical distances across a `dP`-unbounded subset `S`
of `CompactSupportProbabilityMeasure X`, then `f` must be globally constant on `ℝ_{>0}`. -/
theorem exists_const_scaling_of_unbounded_prob_metric
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (dP : MetricSpace (CompactSupportProbabilityMeasure X))
    (dM : MetricSpace (PosCompactSupportMeasure X))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ m, 0 < f m)
    (h_fiber : ∀ (m : Set.Ioi (0 : ℝ)) (μ₁ μ₂ : CompactSupportProbabilityMeasure X),
      dM.dist (μ₁.smulPos m) (μ₂.smulPos m) = f m * dP.dist μ₁ μ₂)
    (S : Set (CompactSupportProbabilityMeasure X))
    (hS : @Metric.ediam _ dP.toEDist S = ⊤)
    (h_unif : ∀ m₀ : Set.Ioi (0 : ℝ), ∃ r > 0, ∃ C > 0,
      ∀ m ∈ Metric.ball m₀ r, ∀ μ ∈ S, dM.dist (μ.smulPos m₀) (μ.smulPos m) ≤ C) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ m : Set.Ioi (0 : ℝ), f m = lam := by
  let _ : MetricSpace (CompactSupportProbabilityMeasure X) := dP
  have h_preconn : PreconnectedSpace (Set.Ioi (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  let φ : Set.Ioi (0 : ℝ) × S → PosCompactSupportMeasure X := fun p ↦ p.2.1.smulPos p.1
  have hφ_inj : Function.Injective φ := by
    rintro ⟨m₁, μ₁, hμ₁⟩ ⟨m₂, μ₂, hμ₂⟩ h
    obtain ⟨hm, hμ⟩ := CompactSupportProbabilityMeasure.smulPos_inj.mp h
    exact Prod.ext hm (Subtype.ext hμ)
  let dProd : MetricSpace (Set.Ioi (0 : ℝ) × S) := MetricSpace.induced φ hφ_inj dM
  have h_fiber' : ∀ (m : Set.Ioi (0 : ℝ)) (y₁ y₂ : S),
      dProd.dist (m, y₁) (m, y₂) = f m * dist y₁ y₂ := fun m y₁ y₂ ↦
    h_fiber m y₁.1 y₂.1
  have h_unif' : ∀ m₀ : Set.Ioi (0 : ℝ), ∃ r > 0, ∃ C > 0,
      ∀ m ∈ Metric.ball m₀ r, ∀ y : S, dProd.dist (m₀, y) (m, y) ≤ C := by
    intro m₀
    obtain ⟨r, hr, C, hC, hb⟩ := h_unif m₀
    exact ⟨r, hr, C, hC, fun m hm y ↦ hb m hm y.1 y.2⟩
  have hY : Metric.ediam (Set.univ : Set S) = ⊤ := by
    rw [ediam_univ_subtype S, hS]
  exact exists_const_scaling_of_fiber_metric_unbounded dProd f hf_pos h_fiber' h_unif' hY

/-! ### 2. Unbounded Euclidean space with Wasserstein fibers -/

/-- Equivalence between the equal-mass normalized `p`-Wasserstein fiber condition and the positive
scaling formulation via `CompactSupportProbabilityMeasure.smulPos`. -/
theorem fiber_condition_iff_smulPos {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (p : ℝ≥0∞) (dM : MetricSpace (PosCompactSupportMeasure X)) (f : Set.Ioi (0 : ℝ) → ℝ) :
    (∀ μ₁ μ₂ : PosCompactSupportMeasure X, μ₁.mass = μ₂.mass →
        dM.dist μ₁ μ₂ = f μ₁.posMass *
          CompactSupportProbabilityMeasure.wassersteinDist p μ₁.normalize μ₂.normalize) ↔
      (∀ (m : Set.Ioi (0 : ℝ)) (μ₁ μ₂ : CompactSupportProbabilityMeasure X),
        dM.dist (μ₁.smulPos m) (μ₂.smulPos m) =
          f m * CompactSupportProbabilityMeasure.wassersteinDist p μ₁ μ₂) := by
  constructor
  · intro h m μ₁ μ₂
    have hmass : (μ₁.smulPos m).mass = (μ₂.smulPos m).mass := by simp
    simpa using h (μ₁.smulPos m) (μ₂.smulPos m) hmass
  · intro h μ₁ μ₂ hmass
    have hpm : μ₁.posMass = μ₂.posMass :=
      Subtype.ext (by
        rw [PosCompactSupportMeasure.coe_posMass, PosCompactSupportMeasure.coe_posMass, hmass])
    have h1 : μ₁.normalize.smulPos μ₁.posMass = μ₁ :=
      PosCompactSupportMeasure.smulPos_normalize μ₁
    have h2 : μ₂.normalize.smulPos μ₁.posMass = μ₂ := by
      rw [hpm, PosCompactSupportMeasure.smulPos_normalize]
    simpa only [h1, h2] using h μ₁.posMass μ₁.normalize μ₂.normalize

/-- For `1 ≤ p ≤ ∞`, any metric on `PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))` that
scales every constant-mass fiber by `f m * W_p` and has locally uniformly bounded vertical
distances along Dirac masses over an unbounded set `s ⊆ ℝⁿ` must have constant scaling `f`. -/
theorem exists_const_scaling_of_wasserstein_fiber_unbounded (n : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (dM : MetricSpace (PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ m, 0 < f m)
    (h_fiber : ∀ (m : Set.Ioi (0 : ℝ))
        (μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      dM.dist (μ₁.smulPos m) (μ₂.smulPos m) =
        f m * CompactSupportProbabilityMeasure.wassersteinDist p μ₁ μ₂)
    (s : Set (EuclideanSpace ℝ (Fin n))) (hs : ¬ Bornology.IsBounded s)
    (h_unif : ∀ m₀ : Set.Ioi (0 : ℝ), ∃ r > 0, ∃ C > 0,
      ∀ m ∈ Metric.ball m₀ r, ∀ x ∈ s,
        dM.dist ((CompactSupportProbabilityMeasure.dirac x).smulPos m₀)
          ((CompactSupportProbabilityMeasure.dirac x).smulPos m) ≤ C) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ m : Set.Ioi (0 : ℝ), f m = lam := by
  let dP : MetricSpace (CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
    CompactSupportProbabilityMeasure.wassersteinMetricSpace p hp
  let _ : MetricSpace (CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) := dP
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have h_isom : Isometry
      (CompactSupportProbabilityMeasure.dirac :
        EuclideanSpace ℝ (Fin n) →
          CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [CompactSupportProbabilityMeasure.wassersteinMetricSpace_dist p hp,
      CompactSupportProbabilityMeasure.wassersteinDist_dirac_dirac hp0]
  have h_fiber' : ∀ (m : Set.Ioi (0 : ℝ))
      (μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      dM.dist (μ₁.smulPos m) (μ₂.smulPos m) = f m * dP.dist μ₁ μ₂ := fun m μ₁ μ₂ ↦ by
    rw [h_fiber m μ₁ μ₂]
    exact congrArg (f m * ·)
      (CompactSupportProbabilityMeasure.wassersteinMetricSpace_dist p hp μ₁ μ₂).symm
  have hS : @Metric.ediam _ dP.toEDist
      (CompactSupportProbabilityMeasure.dirac '' s) = ⊤ := by
    change Metric.ediam (CompactSupportProbabilityMeasure.dirac '' s) = ⊤
    rw [h_isom.ediam_image s]
    exact not_ne_iff.mp (mt Metric.isBounded_iff_ediam_ne_top.mpr hs)
  have h_unif' : ∀ m₀ : Set.Ioi (0 : ℝ), ∃ r > 0, ∃ C > 0,
      ∀ m ∈ Metric.ball m₀ r, ∀ μ ∈ CompactSupportProbabilityMeasure.dirac '' s,
        dM.dist (μ.smulPos m₀) (μ.smulPos m) ≤ C := by
    intro m₀
    obtain ⟨r, hr, C, hC, hb⟩ := h_unif m₀
    refine ⟨r, hr, C, hC, fun m hm μ hμ ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hμ
    exact hb m hm x hx
  exact exists_const_scaling_of_unbounded_prob_metric dP dM f hf_pos h_fiber'
    (CompactSupportProbabilityMeasure.dirac '' s) hS h_unif'

/-! ### 3. Obstructions to extension to the zero measure -/

/-- If a metric `dM0` on `CompactSupportMeasure (EuclideanSpace ℝ (Fin n))` scales every
constant-mass fiber by a fixed positive multiple `lam * W_p` (`1 ≤ p ≤ ∞`), then no two distinct
compactly supported probability measures `μ₁ ≠ μ₂` can satisfy `dM0 0 (m • μᵢ) → 0` as `m ↘ 0`. -/
theorem no_zero_extension_of_const_fiber_tendsto_zero (n : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (dM0 : MetricSpace (CompactSupportMeasure (EuclideanSpace ℝ (Fin n))))
    (lam : ℝ) (hlam : 0 < lam)
    (h_fiber : ∀ (m : Set.Ioi (0 : ℝ))
        (μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      dM0.dist ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _)
        ((μ₂.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _) =
        lam * CompactSupportProbabilityMeasure.wassersteinDist p μ₁ μ₂) :
    ¬ ∃ μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
        μ₁ ≠ μ₂ ∧
        Filter.Tendsto (fun m : Set.Ioi (0 : ℝ) ↦
          dM0.dist 0 ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _))
          (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) ∧
        Filter.Tendsto (fun m : Set.Ioi (0 : ℝ) ↦
          dM0.dist 0 ((μ₂.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _))
          (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  rintro ⟨μ₁, μ₂, hne, hlim₁, hlim₂⟩
  let _ : MetricSpace (CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))) :=
    CompactSupportProbabilityMeasure.wassersteinMetricSpace p hp
  have hdist_pos : 0 < CompactSupportProbabilityMeasure.wassersteinDist p μ₁ μ₂ := by
    rw [← CompactSupportProbabilityMeasure.wassersteinMetricSpace_dist p hp]
    exact dist_pos.mpr hne
  have h_const_pos : 0 < lam * CompactSupportProbabilityMeasure.wassersteinDist p μ₁ μ₂ :=
    mul_pos hlam hdist_pos
  have h_sum_lim : Filter.Tendsto
      (fun m : Set.Ioi (0 : ℝ) ↦
        dM0.dist 0 ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _) +
          dM0.dist 0 ((μ₂.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [add_zero] using hlim₁.add hlim₂
  have h_ev_lt : ∀ᶠ m : Set.Ioi (0 : ℝ) in Filter.comap Subtype.val (𝓝[>] (0 : ℝ)),
      dM0.dist 0 ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _) +
        dM0.dist 0 ((μ₂.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _) <
        lam * CompactSupportProbabilityMeasure.wassersteinDist p μ₁ μ₂ :=
    h_sum_lim.eventually (gt_mem_nhds h_const_pos)
  have _ : Filter.NeBot (Filter.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))) :=
    comap_val_nhdsGT_zero_neBot
  obtain ⟨m, hm⟩ := h_ev_lt.exists
  have h_tri := dM0.dist_triangle
    ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _)
    0
    ((μ₂.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _)
  rw [h_fiber m μ₁ μ₂, dM0.dist_comm _ 0] at h_tri
  linarith

/-- Under the unbounded `p`-Wasserstein fiber-scaling and local vertical boundedness assumptions on
`PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))` (`1 ≤ p ≤ ∞`), there is no extension to a
metric on `CompactSupportMeasure (EuclideanSpace ℝ (Fin n))` for which either some Dirac fiber
`{m₀ • δ_x : x ∈ s}` lies at bounded distance from `0`, or two distinct probability measures
approach `0` as their mass decreases to `0`. -/
theorem no_extension_to_zero_of_wasserstein_fiber_unbounded (n : ℕ) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (dM : MetricSpace (PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ m, 0 < f m)
    (h_fiber : ∀ (m : Set.Ioi (0 : ℝ))
        (μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      dM.dist (μ₁.smulPos m) (μ₂.smulPos m) =
        f m * CompactSupportProbabilityMeasure.wassersteinDist p μ₁ μ₂)
    (s : Set (EuclideanSpace ℝ (Fin n))) (hs : ¬ Bornology.IsBounded s)
    (h_unif : ∀ m₀ : Set.Ioi (0 : ℝ), ∃ r > 0, ∃ C > 0,
      ∀ m ∈ Metric.ball m₀ r, ∀ x ∈ s,
        dM.dist ((CompactSupportProbabilityMeasure.dirac x).smulPos m₀)
          ((CompactSupportProbabilityMeasure.dirac x).smulPos m) ≤ C) :
    ¬ ∃ dM0 : MetricSpace (CompactSupportMeasure (EuclideanSpace ℝ (Fin n))),
        (∀ μ ν : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n)),
          dM0.dist (μ : CompactSupportMeasure _) (ν : CompactSupportMeasure _) = dM.dist μ ν) ∧
        ((∃ m₀ : Set.Ioi (0 : ℝ), ∃ Λ : ℝ, ∀ x ∈ s,
            dM0.dist 0 (((CompactSupportProbabilityMeasure.dirac x).smulPos m₀ :
              PosCompactSupportMeasure _) : CompactSupportMeasure _) ≤ Λ) ∨
         (∃ μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
            μ₁ ≠ μ₂ ∧
            Filter.Tendsto (fun m : Set.Ioi (0 : ℝ) ↦
              dM0.dist 0 ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _))
              (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) ∧
            Filter.Tendsto (fun m : Set.Ioi (0 : ℝ) ↦
              dM0.dist 0 ((μ₂.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _))
              (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))) := by
  rintro ⟨dM0, h_agree, h_bdd | h_tendsto⟩
  · obtain ⟨m₀, Λ, hΛ⟩ := h_bdd
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    let ι : Option (Set.Ioi (0 : ℝ) × s) → CompactSupportMeasure (EuclideanSpace ℝ (Fin n))
      | none => 0
      | some (m, x) =>
          (((CompactSupportProbabilityMeasure.dirac x.1).smulPos m :
            PosCompactSupportMeasure _) : CompactSupportMeasure _)
    have hι_inj : Function.Injective ι := by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some q =>
          exact absurd hab.symm ((CompactSupportProbabilityMeasure.dirac q.2.1).smulPos q.1).ne_zero
      | some p' =>
        cases b with
        | none =>
          exact absurd hab ((CompactSupportProbabilityMeasure.dirac p'.2.1).smulPos p'.1).ne_zero
        | some q =>
          have hpos := PosCompactSupportMeasure.toCompactSupportMeasure_injective hab
          obtain ⟨hm, hdir⟩ := CompactSupportProbabilityMeasure.smulPos_inj.mp hpos
          have hx : p'.2.1 = q.2.1 := by
            have hd : dist p'.2.1 q.2.1 = 0 := by
              rw [← CompactSupportProbabilityMeasure.wassersteinDist_dirac_dirac hp0, hdir,
                CompactSupportProbabilityMeasure.wassersteinDist_self]
            exact dist_eq_zero.mp hd
          exact congrArg Option.some (Prod.ext hm (Subtype.ext hx))
    let dOpt : MetricSpace (Option (Set.Ioi (0 : ℝ) × s)) := MetricSpace.induced ι hι_inj dM0
    have h_fiber_opt : ∀ y₁ y₂ : s,
        dOpt.dist (some (m₀, y₁)) (some (m₀, y₂)) = f m₀ * dist y₁ y₂ := by
      intro y₁ y₂
      change dM0.dist (((CompactSupportProbabilityMeasure.dirac y₁.1).smulPos m₀ :
          PosCompactSupportMeasure _) : CompactSupportMeasure _)
        (((CompactSupportProbabilityMeasure.dirac y₂.1).smulPos m₀ :
          PosCompactSupportMeasure _) : CompactSupportMeasure _) = f m₀ * dist y₁ y₂
      rw [h_agree, h_fiber, CompactSupportProbabilityMeasure.wassersteinDist_dirac_dirac hp0,
        Subtype.dist_eq]
    have hΛ_opt : ∀ y : s, dOpt.dist (some (m₀, y)) none ≤ Λ := by
      intro y
      change dM0.dist (((CompactSupportProbabilityMeasure.dirac y.1).smulPos m₀ :
          PosCompactSupportMeasure _) : CompactSupportMeasure _) 0 ≤ Λ
      rw [dM0.dist_comm]
      exact hΛ y.1 y.2
    have hlt :=
      (ediam_lt_top_and_diam_le_of_fiber_and_bounded_zero dOpt m₀ (f m₀) (hf_pos m₀)
        h_fiber_opt Λ hΛ_opt).1
    rw [ediam_univ_subtype s] at hlt
    exact hs (Metric.isBounded_iff_ediam_ne_top.mpr hlt.ne)
  · obtain ⟨lam, hlam_pos, hlam_eq⟩ :=
      exists_const_scaling_of_wasserstein_fiber_unbounded n p hp dM f hf_pos h_fiber s hs h_unif
    have h_fiber0 : ∀ (m : Set.Ioi (0 : ℝ))
        (μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
        dM0.dist ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _)
          ((μ₂.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _) =
          lam * CompactSupportProbabilityMeasure.wassersteinDist p μ₁ μ₂ := fun m μ₁ μ₂ ↦ by
      rw [h_agree, h_fiber, hlam_eq m]
    exact no_zero_extension_of_const_fiber_tendsto_zero n p hp dM0 lam hlam_pos h_fiber0 h_tendsto

/-! ### 4. Bounded probability-metric construction with zero -/

section BoundedWithZero

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Metric space structure on `CompactSupportMeasure X` extending a bounded probability metric `dP`
via `|(m₁ : ℝ) - m₂| + min (f m₁) (f m₂) * dP.dist μ₁ μ₂` on positive-mass measures and distance
`m` from `0` to `m • μ`, for positive monotone Lipschitz `f : ℝ_{>0} → ℝ_{>0}` with
`|f m₁ - f m₂| * diam(P_c(X)) ≤ |m₁ - m₂|` and `f(m) → 0` as `m ↘ 0`. -/
@[instance_reducible]
def boundedProbWithZeroMetricSpace
    (dP : MetricSpace (CompactSupportProbabilityMeasure X))
    (hP : @Bornology.IsBounded _ dP.toPseudoMetricSpace.toBornology Set.univ)
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ m, 0 < f m) (hf_mono : Monotone f)
    (hf_lip : ∀ m₁ m₂ : Set.Ioi (0 : ℝ),
      |f m₁ - f m₂| * @Metric.diam _ dP.toPseudoMetricSpace Set.univ ≤ |(m₁ : ℝ) - m₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) :
    MetricSpace (CompactSupportMeasure X) :=
  let _ : MetricSpace (CompactSupportProbabilityMeasure X) := dP
  MetricSpace.induced CompactSupportMeasure.optionPolarEquiv
    CompactSupportMeasure.optionPolarEquiv.injective
    (minScalingProdWithZeroMetricSpace hP f hf_pos hf_mono hf_lip hf_zero)

/-- Distance from `0` to `0` under `boundedProbWithZeroMetricSpace` equals `0`. -/
theorem boundedProbWithZeroMetricSpace_dist_zero_zero
    (dP : MetricSpace (CompactSupportProbabilityMeasure X))
    (hP : @Bornology.IsBounded _ dP.toPseudoMetricSpace.toBornology Set.univ)
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ m, 0 < f m) (hf_mono : Monotone f)
    (hf_lip : ∀ m₁ m₂ : Set.Ioi (0 : ℝ),
      |f m₁ - f m₂| * @Metric.diam _ dP.toPseudoMetricSpace Set.univ ≤ |(m₁ : ℝ) - m₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) :
    (boundedProbWithZeroMetricSpace dP hP f hf_pos hf_mono hf_lip hf_zero).dist 0 0 = 0 :=
  (boundedProbWithZeroMetricSpace dP hP f hf_pos hf_mono hf_lip hf_zero).dist_self 0

/-- Distance from `0` to `m • μ` under `boundedProbWithZeroMetricSpace` equals `(m : ℝ)`. -/
@[simp]
theorem boundedProbWithZeroMetricSpace_dist_zero_smulPos
    (dP : MetricSpace (CompactSupportProbabilityMeasure X))
    (hP : @Bornology.IsBounded _ dP.toPseudoMetricSpace.toBornology Set.univ)
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ m, 0 < f m) (hf_mono : Monotone f)
    (hf_lip : ∀ m₁ m₂ : Set.Ioi (0 : ℝ),
      |f m₁ - f m₂| * @Metric.diam _ dP.toPseudoMetricSpace Set.univ ≤ |(m₁ : ℝ) - m₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (m : Set.Ioi (0 : ℝ)) (μ : CompactSupportProbabilityMeasure X) :
    (boundedProbWithZeroMetricSpace dP hP f hf_pos hf_mono hf_lip hf_zero).dist 0
        ((μ.smulPos m : PosCompactSupportMeasure X) : CompactSupportMeasure X) = (m : ℝ) := by
  let _ : MetricSpace (CompactSupportProbabilityMeasure X) := dP
  change (minScalingProdWithZeroMetricSpace hP f hf_pos hf_mono hf_lip hf_zero).dist
    (CompactSupportMeasure.optionPolarEquiv 0)
    (CompactSupportMeasure.optionPolarEquiv
      ((μ.smulPos m : PosCompactSupportMeasure X) : CompactSupportMeasure X)) = (m : ℝ)
  rw [CompactSupportMeasure.optionPolarEquiv_zero, CompactSupportMeasure.optionPolarEquiv_smulPos,
    minScalingProdWithZeroMetricSpace_dist_none_some]

/-- Distance from `m • μ` to `0` under `boundedProbWithZeroMetricSpace` equals `(m : ℝ)`. -/
@[simp]
theorem boundedProbWithZeroMetricSpace_dist_smulPos_zero
    (dP : MetricSpace (CompactSupportProbabilityMeasure X))
    (hP : @Bornology.IsBounded _ dP.toPseudoMetricSpace.toBornology Set.univ)
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ m, 0 < f m) (hf_mono : Monotone f)
    (hf_lip : ∀ m₁ m₂ : Set.Ioi (0 : ℝ),
      |f m₁ - f m₂| * @Metric.diam _ dP.toPseudoMetricSpace Set.univ ≤ |(m₁ : ℝ) - m₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (m : Set.Ioi (0 : ℝ)) (μ : CompactSupportProbabilityMeasure X) :
    (boundedProbWithZeroMetricSpace dP hP f hf_pos hf_mono hf_lip hf_zero).dist
        ((μ.smulPos m : PosCompactSupportMeasure X) : CompactSupportMeasure X) 0 = (m : ℝ) := by
  let _ : MetricSpace (CompactSupportProbabilityMeasure X) := dP
  change (minScalingProdWithZeroMetricSpace hP f hf_pos hf_mono hf_lip hf_zero).dist
    (CompactSupportMeasure.optionPolarEquiv
      ((μ.smulPos m : PosCompactSupportMeasure X) : CompactSupportMeasure X))
    (CompactSupportMeasure.optionPolarEquiv 0) = (m : ℝ)
  rw [CompactSupportMeasure.optionPolarEquiv_smulPos, CompactSupportMeasure.optionPolarEquiv_zero,
    minScalingProdWithZeroMetricSpace_dist_some_none]

/-- Distance between two positive-mass measures `m₁ • μ₁` and `m₂ • μ₂` under
`boundedProbWithZeroMetricSpace` equals `|(m₁ : ℝ) - m₂| + min (f m₁) (f m₂) * dP.dist μ₁ μ₂`. -/
@[simp]
theorem boundedProbWithZeroMetricSpace_dist_smulPos_smulPos
    (dP : MetricSpace (CompactSupportProbabilityMeasure X))
    (hP : @Bornology.IsBounded _ dP.toPseudoMetricSpace.toBornology Set.univ)
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ m, 0 < f m) (hf_mono : Monotone f)
    (hf_lip : ∀ m₁ m₂ : Set.Ioi (0 : ℝ),
      |f m₁ - f m₂| * @Metric.diam _ dP.toPseudoMetricSpace Set.univ ≤ |(m₁ : ℝ) - m₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (m₁ m₂ : Set.Ioi (0 : ℝ)) (μ₁ μ₂ : CompactSupportProbabilityMeasure X) :
    (boundedProbWithZeroMetricSpace dP hP f hf_pos hf_mono hf_lip hf_zero).dist
        ((μ₁.smulPos m₁ : PosCompactSupportMeasure X) : CompactSupportMeasure X)
        ((μ₂.smulPos m₂ : PosCompactSupportMeasure X) : CompactSupportMeasure X) =
      |(m₁ : ℝ) - m₂| + min (f m₁) (f m₂) * dP.dist μ₁ μ₂ := by
  let _ : MetricSpace (CompactSupportProbabilityMeasure X) := dP
  change (minScalingProdWithZeroMetricSpace hP f hf_pos hf_mono hf_lip hf_zero).dist
    (CompactSupportMeasure.optionPolarEquiv
      ((μ₁.smulPos m₁ : PosCompactSupportMeasure X) : CompactSupportMeasure X))
    (CompactSupportMeasure.optionPolarEquiv
      ((μ₂.smulPos m₂ : PosCompactSupportMeasure X) : CompactSupportMeasure X)) =
      |(m₁ : ℝ) - m₂| + min (f m₁) (f m₂) * dP.dist μ₁ μ₂
  rw [CompactSupportMeasure.optionPolarEquiv_smulPos,
    CompactSupportMeasure.optionPolarEquiv_smulPos,
    minScalingProdWithZeroMetricSpace_dist_some_some, minScalingProdDist_def]

/-- On every constant-mass fiber `{m • μ : μ ∈ P_c(X)}`, `boundedProbWithZeroMetricSpace` scales
the probability metric `dP` by `f m`. -/
theorem boundedProbWithZeroMetricSpace_fiber
    (dP : MetricSpace (CompactSupportProbabilityMeasure X))
    (hP : @Bornology.IsBounded _ dP.toPseudoMetricSpace.toBornology Set.univ)
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ m, 0 < f m) (hf_mono : Monotone f)
    (hf_lip : ∀ m₁ m₂ : Set.Ioi (0 : ℝ),
      |f m₁ - f m₂| * @Metric.diam _ dP.toPseudoMetricSpace Set.univ ≤ |(m₁ : ℝ) - m₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (m : Set.Ioi (0 : ℝ)) (μ₁ μ₂ : CompactSupportProbabilityMeasure X) :
    (boundedProbWithZeroMetricSpace dP hP f hf_pos hf_mono hf_lip hf_zero).dist
        ((μ₁.smulPos m : PosCompactSupportMeasure X) : CompactSupportMeasure X)
        ((μ₂.smulPos m : PosCompactSupportMeasure X) : CompactSupportMeasure X) =
      f m * dP.dist μ₁ μ₂ := by
  simp

/-- Along any ray `m ↦ m • μ` (`m : ℝ≥0`, including `m = 0`), `boundedProbWithZeroMetricSpace`
equals the exact mass difference `|(m₁ : ℝ) - m₂|` uniformly in `μ`. -/
theorem boundedProbWithZeroMetricSpace_vertical
    (dP : MetricSpace (CompactSupportProbabilityMeasure X))
    (hP : @Bornology.IsBounded _ dP.toPseudoMetricSpace.toBornology Set.univ)
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ m, 0 < f m) (hf_mono : Monotone f)
    (hf_lip : ∀ m₁ m₂ : Set.Ioi (0 : ℝ),
      |f m₁ - f m₂| * @Metric.diam _ dP.toPseudoMetricSpace Set.univ ≤ |(m₁ : ℝ) - m₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (m₁ m₂ : ℝ≥0) (μ : CompactSupportProbabilityMeasure X) :
    (boundedProbWithZeroMetricSpace dP hP f hf_pos hf_mono hf_lip hf_zero).dist
        (CompactSupportMeasure.smulNNReal m₁ μ.toCompactSupportMeasure)
        (CompactSupportMeasure.smulNNReal m₂ μ.toCompactSupportMeasure) =
      |(m₁ : ℝ) - m₂| := by
  rcases eq_or_ne m₁ 0 with rfl | hm₁
  · rcases eq_or_ne m₂ 0 with rfl | hm₂
    · simp
    · have h2 : 0 < (m₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hm₂)
      rw [CompactSupportMeasure.smulNNReal_zero_left,
        smulNNReal_toCompactSupportMeasure_eq_smulPos h2 μ,
        boundedProbWithZeroMetricSpace_dist_zero_smulPos]
      simp [abs_of_pos h2]
  · have h1 : 0 < (m₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hm₁)
    rcases eq_or_ne m₂ 0 with rfl | hm₂
    · rw [CompactSupportMeasure.smulNNReal_zero_left,
        smulNNReal_toCompactSupportMeasure_eq_smulPos h1 μ,
        boundedProbWithZeroMetricSpace_dist_smulPos_zero]
      simp [abs_of_pos h1]
    · have h2 : 0 < (m₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hm₂)
      rw [smulNNReal_toCompactSupportMeasure_eq_smulPos h1 μ,
        smulNNReal_toCompactSupportMeasure_eq_smulPos h2 μ,
        boundedProbWithZeroMetricSpace_dist_smulPos_smulPos, dP.dist_self, mul_zero, add_zero]

/-- For every compactly supported probability measure `μ`, the distance from `0` to `m • μ` under
`boundedProbWithZeroMetricSpace` converges to `0` as `m ↘ 0`. -/
theorem boundedProbWithZeroMetricSpace_tendsto_zero
    (dP : MetricSpace (CompactSupportProbabilityMeasure X))
    (hP : @Bornology.IsBounded _ dP.toPseudoMetricSpace.toBornology Set.univ)
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ m, 0 < f m) (hf_mono : Monotone f)
    (hf_lip : ∀ m₁ m₂ : Set.Ioi (0 : ℝ),
      |f m₁ - f m₂| * @Metric.diam _ dP.toPseudoMetricSpace Set.univ ≤ |(m₁ : ℝ) - m₂|)
    (hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0))
    (μ : CompactSupportProbabilityMeasure X) :
    Filter.Tendsto
      (fun m : Set.Ioi (0 : ℝ) ↦
        (boundedProbWithZeroMetricSpace dP hP f hf_pos hf_mono hf_lip hf_zero).dist 0
          ((μ.smulPos m : PosCompactSupportMeasure X) : CompactSupportMeasure X))
      (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  simp only [boundedProbWithZeroMetricSpace_dist_zero_smulPos]
  exact Filter.tendsto_comap.mono_right nhdsWithin_le_nhds

end BoundedWithZero

/-! ### 5. Concrete non-vacuity witness on `[0, 1]` -/

/-- Concrete intended-domain witness on the bounded Polish space `Set.Icc (0 : ℝ) 1` with the
`1`-Wasserstein metric: `f(m) = m / (1 + m)` yields a metric on
`CompactSupportMeasure (Set.Icc (0 : ℝ) 1)` with strictly non-constant `W₁` fiber scaling, exact
vertical distance `|m₁ - m₂|`, and convergence `m • μ → 0` as `m ↘ 0`. -/
theorem exists_nonconst_boundedProbWithZeroMetricSpace_Icc :
    ∃ (dM0 : MetricSpace (CompactSupportMeasure (Set.Icc (0 : ℝ) 1)))
      (f : Set.Ioi (0 : ℝ) → ℝ),
      (∀ m, 0 < f m) ∧
      (∀ (m : Set.Ioi (0 : ℝ))
          (μ₁ μ₂ : CompactSupportProbabilityMeasure (Set.Icc (0 : ℝ) 1)),
        dM0.dist ((μ₁.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _)
          ((μ₂.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _) =
          f m * CompactSupportProbabilityMeasure.wassersteinDist 1 μ₁ μ₂) ∧
      (∀ (m₁ m₂ : ℝ≥0) (μ : CompactSupportProbabilityMeasure (Set.Icc (0 : ℝ) 1)),
        dM0.dist (CompactSupportMeasure.smulNNReal m₁ μ.toCompactSupportMeasure)
          (CompactSupportMeasure.smulNNReal m₂ μ.toCompactSupportMeasure) =
          |(m₁ : ℝ) - m₂|) ∧
      (∀ μ : CompactSupportProbabilityMeasure (Set.Icc (0 : ℝ) 1),
        Filter.Tendsto (fun m : Set.Ioi (0 : ℝ) ↦
          dM0.dist 0 ((μ.smulPos m : PosCompactSupportMeasure _) : CompactSupportMeasure _))
          (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0)) ∧
      ¬ ∃ lam : ℝ, ∀ m : Set.Ioi (0 : ℝ), f m = lam := by
  let _ : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  let dP : MetricSpace (CompactSupportProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :=
    CompactSupportProbabilityMeasure.wassersteinMetricSpace 1 le_rfl
  let _ : MetricSpace (CompactSupportProbabilityMeasure (Set.Icc (0 : ℝ) 1)) := dP
  have h_w1_le : ∀ μ ν : CompactSupportProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      dP.dist μ ν ≤ 1 := by
    intro μ ν
    rw [CompactSupportProbabilityMeasure.wassersteinMetricSpace_dist 1 le_rfl,
      CompactSupportProbabilityMeasure.wassersteinDist_def]
    let μ' : Measure (Set.Icc (0 : ℝ) 1) :=
      (μ.toProbabilityMeasure : Measure (Set.Icc (0 : ℝ) 1))
    let ν' : Measure (Set.Icc (0 : ℝ) 1) :=
      (ν.toProbabilityMeasure : Measure (Set.Icc (0 : ℝ) 1))
    have h_edist_le : ∀ z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, edist z.1 z.2 ≤ 1 := by
      intro z
      rw [edist_dist]
      have hdist : dist z.1 z.2 ≤ 1 := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_le]
        constructor <;> linarith [z.1.2.1, z.1.2.2, z.2.2.1, z.2.2.2]
      exact (ENNReal.ofReal_le_ofReal hdist).trans_eq ENNReal.ofReal_one
    have h_wedist : TauCeti.wassersteinEDist 1 μ' ν' ≤ 1 := by
      calc TauCeti.wassersteinEDist 1 μ' ν'
          ≤ eLpNorm (fun z : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ edist z.1 z.2) 1
              (μ'.prod ν') :=
            TauCeti.wassersteinEDist_le (TauCeti.isCoupling_prod μ' ν') 1
        _ = ∫⁻ z, edist z.1 z.2 ∂(μ'.prod ν') := by
            rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
            simp_rw [eNorm_eq_self]
        _ ≤ ∫⁻ _z, (1 : ℝ≥0∞) ∂(μ'.prod ν') := lintegral_mono h_edist_le
        _ = 1 := by simp
    exact (ENNReal.toReal_mono ENNReal.one_ne_top h_wedist).trans_eq ENNReal.toReal_one
  have hP : @Bornology.IsBounded _ dP.toPseudoMetricSpace.toBornology Set.univ :=
    Metric.isBounded_iff.mpr ⟨1, fun μ _ ν _ ↦ h_w1_le μ ν⟩
  have hdiam : @Metric.diam _ dP.toPseudoMetricSpace Set.univ ≤ 1 :=
    Metric.diam_le_of_forall_dist_le zero_le_one (fun μ _ ν _ ↦ h_w1_le μ ν)
  let f : Set.Ioi (0 : ℝ) → ℝ := fun m ↦ (m : ℝ) / (1 + (m : ℝ))
  have hf_pos : ∀ m, 0 < f m := fun m ↦ div_pos m.2 (by linarith [Set.mem_Ioi.mp m.2])
  have hf_mono : Monotone f := by
    intro m₁ m₂ hle
    have h1 : 0 < 1 + (m₁ : ℝ) := by linarith [Set.mem_Ioi.mp m₁.2]
    have h2 : 0 < 1 + (m₂ : ℝ) := by linarith [Set.mem_Ioi.mp m₂.2]
    change (m₁ : ℝ) / (1 + (m₁ : ℝ)) ≤ (m₂ : ℝ) / (1 + (m₂ : ℝ))
    rw [div_le_div_iff₀ h1 h2]
    have hm : (m₁ : ℝ) ≤ m₂ := hle
    nlinarith
  have hf_lip : ∀ m₁ m₂ : Set.Ioi (0 : ℝ),
      |f m₁ - f m₂| * @Metric.diam _ dP.toPseudoMetricSpace Set.univ ≤ |(m₁ : ℝ) - m₂| := by
    intro m₁ m₂
    have h1 : 0 < 1 + (m₁ : ℝ) := by linarith [Set.mem_Ioi.mp m₁.2]
    have h2 : 0 < 1 + (m₂ : ℝ) := by linarith [Set.mem_Ioi.mp m₂.2]
    have h12 : 1 ≤ (1 + (m₁ : ℝ)) * (1 + (m₂ : ℝ)) := by
      nlinarith [Set.mem_Ioi.mp m₁.2, Set.mem_Ioi.mp m₂.2]
    have hdiff : f m₁ - f m₂ = ((m₁ : ℝ) - m₂) / ((1 + (m₁ : ℝ)) * (1 + (m₂ : ℝ))) := by
      change (m₁ : ℝ) / (1 + (m₁ : ℝ)) - (m₂ : ℝ) / (1 + (m₂ : ℝ)) = _
      field_simp [h1.ne', h2.ne']
      ring
    have habs_le : |f m₁ - f m₂| ≤ |(m₁ : ℝ) - m₂| := by
      rw [hdiff, abs_div, abs_of_pos (mul_pos h1 h2)]
      exact div_le_self (abs_nonneg _) h12
    calc |f m₁ - f m₂| * @Metric.diam _ dP.toPseudoMetricSpace Set.univ
        ≤ |f m₁ - f m₂| * 1 := mul_le_mul_of_nonneg_left hdiam (abs_nonneg _)
      _ = |f m₁ - f m₂| := mul_one _
      _ ≤ |(m₁ : ℝ) - m₂| := habs_le
  have hf_zero : Filter.Tendsto f (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    have hval : Filter.Tendsto (fun m : Set.Ioi (0 : ℝ) ↦ (m : ℝ))
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
      Filter.tendsto_comap.mono_right nhdsWithin_le_nhds
    have hdenom : Filter.Tendsto (fun m : Set.Ioi (0 : ℝ) ↦ 1 + (m : ℝ))
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hval
    have hdiv : Filter.Tendsto f
        (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (0 / (1 + 0))) :=
      hval.div hdenom (by norm_num)
    simpa only [add_zero, zero_div] using hdiv
  refine ⟨boundedProbWithZeroMetricSpace dP hP f hf_pos hf_mono hf_lip hf_zero, f, hf_pos,
    fun m μ₁ μ₂ ↦ ?_,
    boundedProbWithZeroMetricSpace_vertical dP hP f hf_pos hf_mono hf_lip hf_zero,
    boundedProbWithZeroMetricSpace_tendsto_zero dP hP f hf_pos hf_mono hf_lip hf_zero, ?_⟩
  · rw [boundedProbWithZeroMetricSpace_fiber dP hP f hf_pos hf_mono hf_lip hf_zero,
      CompactSupportProbabilityMeasure.wassersteinMetricSpace_dist 1 le_rfl]
  · rintro ⟨lam, hlam⟩
    have h1 : f ⟨1, by norm_num⟩ = lam := hlam ⟨1, by norm_num⟩
    have h2 : f ⟨2, by norm_num⟩ = lam := hlam ⟨2, by norm_num⟩
    have h12 : f ⟨1, by norm_num⟩ = f ⟨2, by norm_num⟩ := h1.trans h2.symm
    norm_num [f] at h12

end Papers.arxiv_2112_04763
