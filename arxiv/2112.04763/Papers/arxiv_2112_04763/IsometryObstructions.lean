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
# Isometry-Invariance Obstructions for Wasserstein Extensions

This file formalizes the isometry-invariance obstruction results of Section 3 (`last_Sect`) of
Luca Lombardini and Francesco Rossi, *Obstructions to extension of Wasserstein distances for
variable masses* (`arXiv:2112.04763`), on compactly supported Borel measures over
`EuclideanSpace ℝ (Fin n)` with `n ≥ 1`.

1. **Translation pushforwards and Euclidean unboundedness**: right translations
   `τ_x(y) = y + x` on `EuclideanSpace ℝ (Fin n)` are isometries fixing the zero measure and
   sending `δ_0` to `δ_x` and `m δ_0` to `m δ_x`; for `[NeZero n]`, the ambient Euclidean space
   is unbounded with extended diameter `⊤`.
2. **Single-fiber obstruction with the zero measure**: no isometry-invariant metric on
   `CompactSupportMeasure (EuclideanSpace ℝ (Fin n))` can coincide with a positive multiple of the
   `p`-Wasserstein distance (`1 ≤ p ≤ ∞`) even on a single fixed-mass fiber `{m₀} × P_c(ℝ^n)`.
3. **Scaling rigidity on positive measures**: any isometry-invariant metric on
   `PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))` that scales each mass fiber by `f(m) > 0`
   and satisfies `d(m μ, m₀ μ) → 0` as `m → m₀` must have constant scaling `f ≡ λ` for some
   `λ > 0`.

## Main declarations

- `Papers.arxiv_2112_04763.map_add_right_zero_compactSupportMeasure`: translation pushforward fixes
  the zero compactly supported measure.
- `Papers.arxiv_2112_04763.map_add_right_dirac_zero`: translation by `x` pushes `δ_0` forward to
  `δ_x`.
- `Papers.arxiv_2112_04763.map_add_right_smulPos_dirac_zero`: translation by `x` pushes `m δ_0`
  forward to `m δ_x` in `PosCompactSupportMeasure`.
- `Papers.arxiv_2112_04763.map_add_right_coe_smulPos_dirac_zero`: translation by `x` pushes
  `m δ_0` forward to `m δ_x` as elements of `CompactSupportMeasure`.
- `Papers.arxiv_2112_04763.not_isBounded_univ_euclideanSpace_fin`: `EuclideanSpace ℝ (Fin n)` is
  unbounded for `[NeZero n]`.
- `Papers.arxiv_2112_04763.ediam_univ_euclideanSpace_fin`: `EuclideanSpace ℝ (Fin n)` has extended
  diameter `⊤` for `[NeZero n]`.
- `Papers.arxiv_2112_04763.no_isometry_invariant_metric_with_zero_single_fiber`: nonexistence of an
  isometry-invariant metric on `CompactSupportMeasure (EuclideanSpace ℝ (Fin n))` scaling a single
  fiber `m₀` by `lam₀ * W_p`.
- `Papers.arxiv_2112_04763.no_isometry_invariant_metric_with_zero_mass_eq`: equivalent
  mass-equality formulation matching the normalized-measure condition `|μ₁| = |μ₂| = m₀`.
- `Papers.arxiv_2112_04763.exists_const_scaling_of_isometry_invariant_continuous`: constancy of the
  fiber scaling function `f : Set.Ioi (0 : ℝ) → ℝ_{>0}` under isometry invariance and mass
  continuity.

## Source correspondence

- `\label{isom_inv_dist_prop}`:
  `Papers.arxiv_2112_04763.no_isometry_invariant_metric_with_zero_single_fiber`,
  `Papers.arxiv_2112_04763.no_isometry_invariant_metric_with_zero_mass_eq`
- `\label{final_prop}`:
  `Papers.arxiv_2112_04763.exists_const_scaling_of_isometry_invariant_continuous`
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2112_04763

public section

/-! ### Private injectivity helper -/

private lemma dirac_injective {X : Type*} [TopologicalSpace X] [T1Space X] [MeasurableSpace X]
    [MeasurableSingletonClass X] :
    Function.Injective (CompactSupportProbabilityMeasure.dirac (X := X)) := by
  intro x y h
  have hm : Measure.dirac x = Measure.dirac y := by
    simpa only [CompactSupportProbabilityMeasure.toMeasure_dirac] using
      congrArg CompactSupportProbabilityMeasure.toMeasure h
  have h1 : Measure.dirac x ({x} : Set X) = Measure.dirac y ({x} : Set X) :=
    congrArg (fun μ ↦ μ {x}) hm
  rw [Measure.dirac_apply' _ (measurableSet_singleton x),
    Measure.dirac_apply' _ (measurableSet_singleton x),
    Set.indicator_of_mem (Set.mem_singleton x)] at h1
  by_contra hne
  rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hne))] at h1
  exact one_ne_zero h1

/-! ### Translation isometries and unboundedness of Euclidean space -/

section TranslationHelpers

/-- Right translation by `x` on `EuclideanSpace ℝ (Fin n)` fixes the zero compactly supported
measure. -/
theorem map_add_right_zero_compactSupportMeasure {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (0 : CompactSupportMeasure (EuclideanSpace ℝ (Fin n))).map (· + x)
      (isometry_add_right x).continuous = 0 :=
  CompactSupportMeasure.map_zero (· + x) (isometry_add_right x).continuous

/-- Right translation by `x` on `EuclideanSpace ℝ (Fin n)` pushes `δ_0` forward to `δ_x`. -/
theorem map_add_right_dirac_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (CompactSupportProbabilityMeasure.dirac (0 : EuclideanSpace ℝ (Fin n))).map (· + x)
      (isometry_add_right x).continuous =
      CompactSupportProbabilityMeasure.dirac x := by
  simp only [CompactSupportProbabilityMeasure.map_dirac, zero_add]

/-- Right translation by `x` on `EuclideanSpace ℝ (Fin n)` pushes `m δ_0` forward to `m δ_x` in
`PosCompactSupportMeasure`. -/
theorem map_add_right_smulPos_dirac_zero {n : ℕ} (m : Set.Ioi (0 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    (CompactSupportProbabilityMeasure.smulPos m
      (CompactSupportProbabilityMeasure.dirac (0 : EuclideanSpace ℝ (Fin n)))).map (· + x)
      (isometry_add_right x).continuous =
      CompactSupportProbabilityMeasure.smulPos m (CompactSupportProbabilityMeasure.dirac x) := by
  rw [CompactSupportProbabilityMeasure.map_smulPos, map_add_right_dirac_zero]

/-- Right translation by `x` on `EuclideanSpace ℝ (Fin n)` pushes `m δ_0` forward to `m δ_x` as
elements of `CompactSupportMeasure`. -/
theorem map_add_right_coe_smulPos_dirac_zero {n : ℕ} (m : Set.Ioi (0 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ((CompactSupportProbabilityMeasure.smulPos m
        (CompactSupportProbabilityMeasure.dirac (0 : EuclideanSpace ℝ (Fin n))) :
      PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
      CompactSupportMeasure (EuclideanSpace ℝ (Fin n))).map (· + x)
      (isometry_add_right x).continuous =
      ((CompactSupportProbabilityMeasure.smulPos m
          (CompactSupportProbabilityMeasure.dirac x) :
        PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))) :
        CompactSupportMeasure (EuclideanSpace ℝ (Fin n))) := by
  rw [← PosCompactSupportMeasure.toCompactSupportMeasure_map, map_add_right_smulPos_dirac_zero]

/-- For every nonzero dimension `n`, the ambient space `EuclideanSpace ℝ (Fin n)` is unbounded. -/
theorem not_isBounded_univ_euclideanSpace_fin (n : ℕ) [NeZero n] :
    ¬ Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro hbdd
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let t : ℝ := max C 0 + 1
  have ht_pos : 0 < t := by positivity
  have hle : dist (t • e) 0 ≤ C := hC (Set.mem_univ (t • e)) (Set.mem_univ 0)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he, mul_one] at hle
  linarith [le_max_left C 0]

/-- For every nonzero dimension `n`, `EuclideanSpace ℝ (Fin n)` has extended diameter `⊤`. -/
theorem ediam_univ_euclideanSpace_fin (n : ℕ) [NeZero n] :
    Metric.ediam (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = ⊤ := by
  by_contra hne
  exact not_isBounded_univ_euclideanSpace_fin n (Metric.isBounded_iff_ediam_ne_top.mpr hne)

end TranslationHelpers

/-! ### Single-fiber obstruction with the zero measure under isometry invariance -/

section SingleFiberObstruction

/-- For `n ≥ 1`, `1 ≤ p ≤ ∞`, `m₀ > 0`, and `lam₀ > 0`, there is no isometry-invariant metric on
`CompactSupportMeasure (EuclideanSpace ℝ (Fin n))` that coincides with `lam₀ * W_p` on the single
fixed-mass fiber `{m₀} × P_c(ℝ^n)`. -/
theorem no_isometry_invariant_metric_with_zero_single_fiber
    (n : ℕ) [NeZero n] (p : ℝ≥0∞) (hp : 1 ≤ p)
    (m₀ : Set.Ioi (0 : ℝ)) (lam₀ : ℝ) (hlam₀ : 0 < lam₀) :
    ¬∃ d : MetricSpace (CompactSupportMeasure (EuclideanSpace ℝ (Fin n))),
      (∀ μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n)),
        d.dist
          (CompactSupportProbabilityMeasure.smulPos m₀ μ₁ :
            CompactSupportMeasure (EuclideanSpace ℝ (Fin n)))
          (CompactSupportProbabilityMeasure.smulPos m₀ μ₂ :
            CompactSupportMeasure (EuclideanSpace ℝ (Fin n))) =
          lam₀ * CompactSupportProbabilityMeasure.wassersteinDist p μ₁ μ₂) ∧
      (∀ (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hT : Isometry T)
        (μ₁ μ₂ : CompactSupportMeasure (EuclideanSpace ℝ (Fin n))),
        d.dist (μ₁.map T hT.continuous) (μ₂.map T hT.continuous) = d.dist μ₁ μ₂) := by
  rintro ⟨d, h_fiber, h_inv⟩
  let ι : Option (Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin n)) →
      CompactSupportMeasure (EuclideanSpace ℝ (Fin n))
    | none => 0
    | some (m, x) =>
        (CompactSupportProbabilityMeasure.smulPos m
          (CompactSupportProbabilityMeasure.dirac x) :
          CompactSupportMeasure (EuclideanSpace ℝ (Fin n)))
  have hι_inj : Function.Injective ι := by
    rintro (_ | ⟨m₁, x₁⟩) (_ | ⟨m₂, x₂⟩) h
    · rfl
    · exact absurd h.symm (CompactSupportProbabilityMeasure.smulPos m₂ _).ne_zero
    · exact absurd h (CompactSupportProbabilityMeasure.smulPos m₁ _).ne_zero
    · have hpos :
          CompactSupportProbabilityMeasure.smulPos m₁
            (CompactSupportProbabilityMeasure.dirac x₁) =
          CompactSupportProbabilityMeasure.smulPos m₂
            (CompactSupportProbabilityMeasure.dirac x₂) :=
        PosCompactSupportMeasure.toCompactSupportMeasure_injective h
      obtain ⟨hm, hd⟩ := CompactSupportProbabilityMeasure.smulPos_inj.mp hpos
      exact congrArg some (Prod.ext hm (dirac_injective hd))
  let dM0 : MetricSpace (Option (Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin n))) :=
    MetricSpace.induced ι hι_inj d
  have hp_ne : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have h_fiber_dirac : ∀ x y : EuclideanSpace ℝ (Fin n),
      dM0.dist (some (m₀, x)) (some (m₀, y)) = lam₀ * dist x y := by
    intro x y
    change d.dist
      (CompactSupportProbabilityMeasure.smulPos m₀ (CompactSupportProbabilityMeasure.dirac x) :
        CompactSupportMeasure (EuclideanSpace ℝ (Fin n)))
      (CompactSupportProbabilityMeasure.smulPos m₀ (CompactSupportProbabilityMeasure.dirac y) :
        CompactSupportMeasure (EuclideanSpace ℝ (Fin n))) =
      lam₀ * dist x y
    rw [h_fiber (CompactSupportProbabilityMeasure.dirac x)
      (CompactSupportProbabilityMeasure.dirac y),
      CompactSupportProbabilityMeasure.wassersteinDist_dirac_dirac hp_ne]
  let Λ : ℝ :=
    d.dist
      (CompactSupportProbabilityMeasure.smulPos m₀
        (CompactSupportProbabilityMeasure.dirac (0 : EuclideanSpace ℝ (Fin n))) :
        CompactSupportMeasure (EuclideanSpace ℝ (Fin n)))
      0
  have hΛ : ∀ x : EuclideanSpace ℝ (Fin n), dM0.dist (some (m₀, x)) none ≤ Λ := by
    intro x
    change d.dist
      (CompactSupportProbabilityMeasure.smulPos m₀ (CompactSupportProbabilityMeasure.dirac x) :
        CompactSupportMeasure (EuclideanSpace ℝ (Fin n)))
      0 ≤ Λ
    have heq :
        d.dist
          (CompactSupportProbabilityMeasure.smulPos m₀ (CompactSupportProbabilityMeasure.dirac x) :
            CompactSupportMeasure (EuclideanSpace ℝ (Fin n)))
          0 = Λ := by
      rw [← map_add_right_coe_smulPos_dirac_zero m₀ x,
        ← map_add_right_zero_compactSupportMeasure x]
      exact h_inv (· + x) (isometry_add_right x) _ _
    exact heq.le
  have hediam_lt : Metric.ediam (Set.univ : Set (EuclideanSpace ℝ (Fin n))) < ⊤ :=
    (ediam_lt_top_and_diam_le_of_fiber_and_bounded_zero dM0 m₀ lam₀ hlam₀
      h_fiber_dirac Λ hΛ).1
  rw [ediam_univ_euclideanSpace_fin n] at hediam_lt
  exact lt_irrefl _ hediam_lt

/-- Mass-equality formulation of `no_isometry_invariant_metric_with_zero_single_fiber`: for
`n ≥ 1`, `1 ≤ p ≤ ∞`, `m₀ > 0`, and `lam₀ > 0`, there is no isometry-invariant metric on
`CompactSupportMeasure (EuclideanSpace ℝ (Fin n))` satisfying
`d(μ₁, μ₂) = lam₀ * W_p(μ₁.normalize, μ₂.normalize)` whenever `μ₁.mass = μ₂.mass = m₀`. -/
theorem no_isometry_invariant_metric_with_zero_mass_eq
    (n : ℕ) [NeZero n] (p : ℝ≥0∞) (hp : 1 ≤ p)
    (m₀ : Set.Ioi (0 : ℝ)) (lam₀ : ℝ) (hlam₀ : 0 < lam₀) :
    ¬∃ d : MetricSpace (CompactSupportMeasure (EuclideanSpace ℝ (Fin n))),
      (∀ μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n)),
        μ₁.mass = (m₀ : ℝ) → μ₂.mass = (m₀ : ℝ) →
        d.dist
          (μ₁ : CompactSupportMeasure (EuclideanSpace ℝ (Fin n)))
          (μ₂ : CompactSupportMeasure (EuclideanSpace ℝ (Fin n))) =
          lam₀ * CompactSupportProbabilityMeasure.wassersteinDist p μ₁.normalize μ₂.normalize) ∧
      (∀ (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hT : Isometry T)
        (μ₁ μ₂ : CompactSupportMeasure (EuclideanSpace ℝ (Fin n))),
        d.dist (μ₁.map T hT.continuous) (μ₂.map T hT.continuous) = d.dist μ₁ μ₂) := by
  rintro ⟨d, h_mass, h_inv⟩
  refine no_isometry_invariant_metric_with_zero_single_fiber n p hp m₀ lam₀ hlam₀
    ⟨d, fun μ₁ μ₂ ↦ ?_, h_inv⟩
  simpa only [PosCompactSupportMeasure.normalize_smulPos] using
    h_mass (CompactSupportProbabilityMeasure.smulPos m₀ μ₁)
      (CompactSupportProbabilityMeasure.smulPos m₀ μ₂)
      (CompactSupportProbabilityMeasure.smulPos_mass m₀ μ₁)
      (CompactSupportProbabilityMeasure.smulPos_mass m₀ μ₂)

end SingleFiberObstruction

/-! ### Rigidity on nonzero measures under isometry invariance and mass continuity -/

section PositiveMeasureRigidity

/-- On `PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))` with `n ≥ 1` and `1 ≤ p ≤ ∞`, any
isometry-invariant metric that scales each fixed-mass fiber by `f m * W_p` (with `f m > 0`) and
satisfies `dM (m μ) (m₀ μ) → 0` as `m → m₀` must have a constant scaling factor `f ≡ lam` for
some `lam > 0`. -/
theorem exists_const_scaling_of_isometry_invariant_continuous
    {n : ℕ} [NeZero n] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (dM : MetricSpace (PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))))
    (f : Set.Ioi (0 : ℝ) → ℝ) (hf_pos : ∀ m, 0 < f m)
    (h_fiber : ∀ (m : Set.Ioi (0 : ℝ))
      (μ₁ μ₂ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      dM.dist (CompactSupportProbabilityMeasure.smulPos m μ₁)
        (CompactSupportProbabilityMeasure.smulPos m μ₂) =
        f m * CompactSupportProbabilityMeasure.wassersteinDist p μ₁ μ₂)
    (h_inv : ∀ (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hT : Isometry T)
      (μ₁ μ₂ : PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n))),
      dM.dist (μ₁.map T hT.continuous) (μ₂.map T hT.continuous) = dM.dist μ₁ μ₂)
    (h_cont : ∀ (m₀ : Set.Ioi (0 : ℝ))
      (μ : CompactSupportProbabilityMeasure (EuclideanSpace ℝ (Fin n))),
      Filter.Tendsto
        (fun m : Set.Ioi (0 : ℝ) ↦
          dM.dist (CompactSupportProbabilityMeasure.smulPos m μ)
            (CompactSupportProbabilityMeasure.smulPos m₀ μ))
        (𝓝 m₀) (𝓝 0)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ m : Set.Ioi (0 : ℝ), f m = lam := by
  let ι : Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin n) →
      PosCompactSupportMeasure (EuclideanSpace ℝ (Fin n)) :=
    fun q ↦ CompactSupportProbabilityMeasure.smulPos q.1
      (CompactSupportProbabilityMeasure.dirac q.2)
  have hι_inj : Function.Injective ι := by
    rintro ⟨m₁, x₁⟩ ⟨m₂, x₂⟩ h
    obtain ⟨hm, hd⟩ := CompactSupportProbabilityMeasure.smulPos_inj.mp h
    exact Prod.ext hm (dirac_injective hd)
  let dProd : MetricSpace (Set.Ioi (0 : ℝ) × EuclideanSpace ℝ (Fin n)) :=
    MetricSpace.induced ι hι_inj dM
  have hp_ne : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have h_fiber_prod : ∀ (m : Set.Ioi (0 : ℝ)) (x y : EuclideanSpace ℝ (Fin n)),
      dProd.dist (m, x) (m, y) = f m * dist x y := by
    intro m x y
    change dM.dist
      (CompactSupportProbabilityMeasure.smulPos m (CompactSupportProbabilityMeasure.dirac x))
      (CompactSupportProbabilityMeasure.smulPos m (CompactSupportProbabilityMeasure.dirac y)) =
      f m * dist x y
    rw [h_fiber m (CompactSupportProbabilityMeasure.dirac x)
      (CompactSupportProbabilityMeasure.dirac y),
      CompactSupportProbabilityMeasure.wassersteinDist_dirac_dirac hp_ne]
  have h_unif : ∀ m₀ : Set.Ioi (0 : ℝ), ∃ r > 0, ∃ C > 0,
      ∀ m ∈ Metric.ball m₀ r, ∀ x : EuclideanSpace ℝ (Fin n),
        dProd.dist (m₀, x) (m, x) ≤ C := by
    intro m₀
    have h_ev : ∀ᶠ m : Set.Ioi (0 : ℝ) in 𝓝 m₀,
        dM.dist
          (CompactSupportProbabilityMeasure.smulPos m
            (CompactSupportProbabilityMeasure.dirac (0 : EuclideanSpace ℝ (Fin n))))
          (CompactSupportProbabilityMeasure.smulPos m₀
            (CompactSupportProbabilityMeasure.dirac (0 : EuclideanSpace ℝ (Fin n)))) < 1 :=
      (h_cont m₀ (CompactSupportProbabilityMeasure.dirac 0)).eventually (Iio_mem_nhds one_pos)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h_ev
    refine ⟨r, hr, 1, one_pos, fun m hm x ↦ ?_⟩
    change dM.dist
      (CompactSupportProbabilityMeasure.smulPos m₀ (CompactSupportProbabilityMeasure.dirac x))
      (CompactSupportProbabilityMeasure.smulPos m (CompactSupportProbabilityMeasure.dirac x)) ≤ 1
    rw [← map_add_right_smulPos_dirac_zero m₀ x, ← map_add_right_smulPos_dirac_zero m x,
      h_inv (· + x) (isometry_add_right x), dM.dist_comm]
    exact (hball m hm).le
  have _ : PreconnectedSpace (Set.Ioi (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  exact exists_const_scaling_of_fiber_metric_unbounded dProd f hf_pos h_fiber_prod h_unif
    (ediam_univ_euclideanSpace_fin n)

end PositiveMeasureRigidity

end

end Papers.arxiv_2112_04763
