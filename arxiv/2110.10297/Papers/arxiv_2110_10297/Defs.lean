module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Danielyan, Spyros Pasias, "On a
   boundary property of Blaschke products", arXiv:2110.10297, https://arxiv.org/abs/2110.10297.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BoundaryLimits.Measurable
public import PaperLib.Analysis.Complex.InnerFunction.BoundaryExtension
public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Mathlib.MeasureTheory.Group.Circle

import PaperLib.Analysis.Complex.BoundaryLimits.Lindelof
import PaperLib.Analysis.Complex.InnerFunction.Radial
import PaperLib.Analysis.Complex.InnerFunction.Singularity
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import PaperLib.Dynamics.Ergodic.ConservativeRecurrence

/-!
# Boundary Limit Definitions and Classical Introduction Theorems on the Unit Circle

This module establishes the foundational boundary-limit carriers and classical introductory
results of Section 1 of Arthur A. Danielyan and Spyros Pasias, *On a boundary property of Blaschke
products* (`arXiv:2110.10297`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_10297.circleLebesgueMeasure`: normalized Lebesgue measure $m$ on the unit
  circle $T = \mathrm{Circle}$, bridged to `Complex.unitCircleMeasure` and Haar measure on
  `UnitAddCircle`.
* `Papers.arxiv_2110_10297.HasCircleRadialLimitAt`,
  `Papers.arxiv_2110_10297.HasCircleAngularLimitAt`,
  `Papers.arxiv_2110_10297.HasCircleUnrestrictedLimitAt`,
  `Papers.arxiv_2110_10297.HasBoundaryBehaviorOn`, and
  `Papers.arxiv_2110_10297.ExtendsAnalyticallyToCircleSet`: boundary limit, boundary-behavior,
  and analytic-continuation predicates for $H^\infty(\Delta)$ on $T = \mathrm{Circle}$, together
  with continuous boundary extension (`exists_continuousOn_extension_of_unrestricted`).
* `Papers.arxiv_2110_10297.lindelof_angular_iff_radial` and
  `Papers.arxiv_2110_10297.exists_radial_not_unrestricted_hInfty`: Lindelöf's equivalence between
  radial and angular limits in $H^\infty(\Delta)$ and the singular-inner counterexample showing
  radial convergence does not imply unrestricted convergence.
* `Papers.arxiv_2110_10297.theorem_A_ae`, `Papers.arxiv_2110_10297.theorem_A`,
  `Papers.arxiv_2110_10297.theorem_B`, and
  `Papers.arxiv_2110_10297.isBoldfaceSigma0_three_not_radialLimit`: Fatou's Theorem A, F. Riesz's
  Theorem B, and the $G_{\delta\sigma}$ ($\boldsymbol{\Sigma}^0_3$) Borel class of the radial
  divergence set.

## Source correspondence

Corresponds to `main.tex`:
- Section 1, lines 50–61: `circleLebesgueMeasure`, `HasCircleRadialLimitAt`,
  `HasCircleAngularLimitAt`, `HasCircleUnrestrictedLimitAt`, `HasBoundaryBehaviorOn`.
- Section 1, lines 62–64: `lindelof_angular_iff_radial`, `exists_radial_not_unrestricted_hInfty`.
- Section 1, lines 70 & 79: `theorem_A_ae`, `theorem_A`, `theorem_B`.
- Section 1, line 85: `isBoldfaceSigma0_three_not_radialLimit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_10297

open Complex Filter MeasureTheory Metric PaperLib Set Topology

/-! ### Normalized Lebesgue measure on $T = \mathrm{Circle}$ -/

/-- Normalized Lebesgue (Haar) measure $m$ on the unit circle $T = \mathrm{Circle}$, defined as the
pushforward of `volume` on `UnitAddCircle` along `AddCircle.toCircle`. -/
noncomputable def circleLebesgueMeasure : Measure Circle :=
  Measure.map AddCircle.toCircle (volume : Measure UnitAddCircle)

/-- Explicit pushforward formula for `circleLebesgueMeasure`. -/
theorem circleLebesgueMeasure_def :
    circleLebesgueMeasure = Measure.map AddCircle.toCircle (volume : Measure UnitAddCircle) := by
  rfl

private def circleCoe (z : Circle) : ℂ := (z : ℂ)

private lemma measurableEmbedding_circleCoe : MeasurableEmbedding circleCoe := by
  have hrange : Set.range circleCoe = Metric.sphere (0 : ℂ) 1 := by
    ext w; exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ z.2, fun hw ↦ ⟨⟨w, hw⟩, rfl⟩⟩
  have hce : Topology.IsClosedEmbedding circleCoe :=
    ⟨Topology.IsEmbedding.subtypeVal, hrange ▸ isClosed_sphere⟩
  exact hce.measurableEmbedding

private lemma measurableEmbedding_toCircle :
    MeasurableEmbedding (AddCircle.toCircle : UnitAddCircle → Circle) := by
  have heq : (AddCircle.toCircle : UnitAddCircle → Circle) =
      AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0) := by
    funext t; simp [AddCircle.homeomorphCircle_apply]
  rw [heq]
  exact (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).measurableEmbedding

/-- Pushing `circleLebesgueMeasure` forward along `(z : Circle) ↦ (z : ℂ)` recovers
`Complex.unitCircleMeasure`. -/
theorem map_coe_circleLebesgueMeasure :
    Measure.map (fun z : Circle ↦ (z : ℂ)) circleLebesgueMeasure = Complex.unitCircleMeasure := by
  rw [circleLebesgueMeasure_def,
    Measure.map_map Circle.measurable_coe AddCircle.continuous_toCircle.measurable]
  exact Complex.map_toCircle_volume_eq_unitCircleMeasure

/-- `circleLebesgueMeasure` is a probability measure on `Circle`. -/
instance instIsProbabilityMeasureCircleLebesgue : IsProbabilityMeasure circleLebesgueMeasure :=
  (Measure.isProbabilityMeasure_map_iff measurableEmbedding_circleCoe.measurable.aemeasurable).mp
    (map_coe_circleLebesgueMeasure.symm ▸ Complex.isProbabilityMeasure_unitCircleMeasure)

/-- For every subset `E : Set Circle` (without measurability assumptions), the planar unit-circle
measure of `(↑) '' E` equals `circleLebesgueMeasure E`. -/
@[simp, grind =]
theorem unitCircleMeasure_image_coe (E : Set Circle) :
    Complex.unitCircleMeasure (((↑) : Circle → ℂ) '' E) = circleLebesgueMeasure E := by
  change Complex.unitCircleMeasure (circleCoe '' E) = circleLebesgueMeasure E
  have hmap : Measure.map circleCoe circleLebesgueMeasure = Complex.unitCircleMeasure :=
    map_coe_circleLebesgueMeasure
  have hinj : Function.Injective circleCoe := Subtype.val_injective
  rw [← hmap, measurableEmbedding_circleCoe.map_apply, Set.preimage_image_eq E hinj]

/-- Almost-everywhere equivalence between `circleLebesgueMeasure` on `Circle` and `volume` on
`UnitAddCircle`. -/
theorem ae_circleLebesgueMeasure_iff_ae_unitAddCircle {P : Circle → Prop} :
    (∀ᵐ z₀ ∂circleLebesgueMeasure, P z₀) ↔
      ∀ᵐ t : UnitAddCircle ∂volume, P (AddCircle.toCircle t) := by
  rw [ae_iff, ae_iff, circleLebesgueMeasure_def, measurableEmbedding_toCircle.map_apply]; rfl

/-- Every neighborhood of a point `z₀ : Circle` has strictly positive `circleLebesgueMeasure`. -/
theorem circleLebesgueMeasure_nhds_pos (z₀ : Circle) {U : Set Circle} (hU : U ∈ 𝓝 z₀) :
    0 < circleLebesgueMeasure U := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hmap : Measure.map circleCoe circleLebesgueMeasure = Complex.unitCircleMeasure :=
    map_coe_circleLebesgueMeasure
  have hball_eq : circleLebesgueMeasure (Metric.ball z₀ ρ) =
      Complex.unitCircleMeasure (Metric.ball (z₀ : ℂ) ρ) := by
    rw [← hmap, measurableEmbedding_circleCoe.map_apply]; rfl
  exact (hball_eq.symm ▸ Complex.unitCircleMeasure_ball_pos z₀.2 hρ).trans_le (measure_mono hball)

/-- Open nonempty subsets of `Circle` have strictly positive `circleLebesgueMeasure`. -/
instance instIsOpenPosMeasureCircleLebesgue : circleLebesgueMeasure.IsOpenPosMeasure :=
  ⟨fun _ hU ⟨z₀, hz₀⟩ ↦ (circleLebesgueMeasure_nhds_pos z₀ (hU.mem_nhds hz₀)).ne'⟩

/-- Every singleton on `Circle` has `circleLebesgueMeasure` zero. -/
theorem circleLebesgueMeasure_singleton (z₀ : Circle) : circleLebesgueMeasure {z₀} = 0 := by
  rw [← unitCircleMeasure_image_coe]
  change Complex.unitCircleMeasure (circleCoe '' {z₀}) = 0
  rw [Set.image_singleton]
  exact Complex.unitCircleMeasure_singleton (z₀ : ℂ)

/-- `circleLebesgueMeasure` assigns measure zero to every singleton. -/
instance instNullSingletonClassCircleLebesgue : NullSingletonClass circleLebesgueMeasure :=
  ⟨circleLebesgueMeasure_singleton⟩

/-- Every countable subset of `Circle` has `circleLebesgueMeasure` zero. -/
theorem circleLebesgueMeasure_countable {E : Set Circle} (hE : E.Countable) :
    circleLebesgueMeasure E = 0 :=
  hE.measure_zero circleLebesgueMeasure

/-! ### Boundary limit and analytic continuation predicates on $T = \mathrm{Circle}$ -/

private lemma ofReal_mul_coe_circle_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (z₀ : Circle) :
    (r : ℂ) * (z₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe,
    mul_one]
  exact hr1

private lemma nhdsWithin_ball_neBot_circle (z₀ : Circle) :
    (𝓝[Metric.ball (0 : ℂ) 1] (z₀ : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball (0 : ℂ) one_ne_zero]
  exact sphere_subset_closedBall z₀.2

/-- An element `f ∈ H^\infty(\Delta)` has radial limit `L` at `z₀ ∈ T` if `f(r z₀) → L` as
`r → 1⁻`. -/
def HasCircleRadialLimitAt (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (z₀ : Circle) (L : ℂ) : Prop :=
  Complex.HasFiniteRadialLimitAt (Complex.bcfZeroExtend f.1) (z₀ : ℂ) L

/-- Explicit propositional formula for `HasCircleRadialLimitAt`. -/
theorem hasCircleRadialLimitAt_def (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (z₀ : Circle) (L : ℂ) :
    HasCircleRadialLimitAt f z₀ L =
      Complex.HasFiniteRadialLimitAt (Complex.bcfZeroExtend f.1) (z₀ : ℂ) L := by rfl

/-- Definitional characterization of `HasCircleRadialLimitAt`. -/
@[simp, grind =] theorem hasCircleRadialLimitAt_iff
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle} {L : ℂ} :
    HasCircleRadialLimitAt f z₀ L ↔
      Complex.HasFiniteRadialLimitAt (Complex.bcfZeroExtend f.1) (z₀ : ℂ) L := by rfl

/-- Filter-tendsto characterization of `HasCircleRadialLimitAt`. -/
theorem hasCircleRadialLimitAt_tendsto_iff {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    {z₀ : Circle} {L : ℂ} :
    HasCircleRadialLimitAt f z₀ L ↔
      Filter.Tendsto (fun r : ℝ ↦ Complex.bcfZeroExtend f.1 ((r : ℂ) * (z₀ : ℂ)))
        (𝓝[<] (1 : ℝ)) (𝓝 L) := by
  rw [hasCircleRadialLimitAt_iff, Complex.hasFiniteRadialLimitAt_iff]

/-- Uniqueness of radial limits on `Circle`. -/
theorem HasCircleRadialLimitAt.unique {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    {z₀ : Circle} {L₁ L₂ : ℂ}
    (h₁ : HasCircleRadialLimitAt f z₀ L₁) (h₂ : HasCircleRadialLimitAt f z₀ L₂) : L₁ = L₂ :=
  Complex.HasFiniteRadialLimitAt.unique h₁ h₂

/-- Constant functions in `HInftyBanachAlg` have radial limit equal to their constant value. -/
theorem HasCircleRadialLimitAt.const (c : ℂ) (z₀ : Circle) :
    HasCircleRadialLimitAt
      (algebraMap ℂ (Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) c) z₀ c := by
  refine (Complex.HasFiniteRadialLimitAt.const (z₀ : ℂ) c).congr_ball z₀.2 fun z hz ↦ ?_
  rw [Complex.bcfZeroExtend_of_mem _ hz]; simp [Algebra.algebraMap_eq_smul_one]

/-- Addition in `HInftyBanachAlg` preserves radial limits on `Circle`. -/
theorem HasCircleRadialLimitAt.add {f g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    {z₀ : Circle} {L₁ L₂ : ℂ}
    (hf : HasCircleRadialLimitAt f z₀ L₁) (hg : HasCircleRadialLimitAt g z₀ L₂) :
    HasCircleRadialLimitAt (f + g) z₀ (L₁ + L₂) :=
  (Complex.HasFiniteRadialLimitAt.add hf hg).congr_ball z₀.2 fun _ hz ↦
    (Complex.bcfZeroExtend_add_of_mem f g hz).symm

/-- Scalar multiplication in `HInftyBanachAlg` preserves radial limits on `Circle`. -/
theorem HasCircleRadialLimitAt.smul (c : ℂ)
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle} {L : ℂ}
    (hf : HasCircleRadialLimitAt f z₀ L) :
    HasCircleRadialLimitAt (c • f) z₀ (c * L) :=
  (Complex.HasFiniteRadialLimitAt.smul c hf).congr_ball z₀.2 fun _ hz ↦
    (Complex.bcfZeroExtend_smul_of_mem c f hz).symm

/-- Subtraction in `HInftyBanachAlg` preserves radial limits on `Circle`. -/
theorem HasCircleRadialLimitAt.sub {f g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    {z₀ : Circle} {L₁ L₂ : ℂ}
    (hf : HasCircleRadialLimitAt f z₀ L₁) (hg : HasCircleRadialLimitAt g z₀ L₂) :
    HasCircleRadialLimitAt (f - g) z₀ (L₁ - L₂) := by
  have hneg : HasCircleRadialLimitAt (-g) z₀ (-L₂) := by simpa using hg.smul (-1 : ℂ)
  simpa [sub_eq_add_neg] using hf.add hneg

/-- Multiplication in `HInftyBanachAlg` preserves radial limits on `Circle`. -/
theorem HasCircleRadialLimitAt.mul {f g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    {z₀ : Circle} {L₁ L₂ : ℂ}
    (hf : HasCircleRadialLimitAt f z₀ L₁) (hg : HasCircleRadialLimitAt g z₀ L₂) :
    HasCircleRadialLimitAt (f * g) z₀ (L₁ * L₂) :=
  (Complex.HasFiniteRadialLimitAt.mul hf hg).congr_ball z₀.2 fun _ hz ↦
    (Complex.bcfZeroExtend_mul_of_mem f g hz).symm

/-- Equivalence between `HasCircleRadialLimitAt (f - g) z₀ L` and `Complex.HasFiniteRadialLimitAt`
of the pointwise difference of `bcfZeroExtend`. -/
theorem hasCircleRadialLimitAt_sub_iff_hasFiniteRadialLimitAt
    {f g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle} {L : ℂ} :
    HasCircleRadialLimitAt (f - g) z₀ L ↔
      Complex.HasFiniteRadialLimitAt
        (fun z ↦ Complex.bcfZeroExtend f.1 z - Complex.bcfZeroExtend g.1 z) (z₀ : ℂ) L := by
  have hEq : Set.EqOn (Complex.bcfZeroExtend (f - g).1)
      (fun z ↦ Complex.bcfZeroExtend f.1 z - Complex.bcfZeroExtend g.1 z)
      (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    dsimp only
    rw [Complex.bcfZeroExtend_of_mem (f - g).1 hz, Complex.bcfZeroExtend_of_mem f.1 hz,
      Complex.bcfZeroExtend_of_mem g.1 hz]; rfl
  exact ⟨fun h ↦ h.congr_ball z₀.2 hEq, fun h ↦ h.congr_ball z₀.2 hEq.symm⟩

/-- If `f - g` has radial limit `0` at `z₀`, then `f` and `g` share the exact same radial limits
at `z₀`. -/
theorem hasCircleRadialLimitAt_sub_zero_iff
    {f g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle} {L : ℂ}
    (hdiff : HasCircleRadialLimitAt (f - g) z₀ 0) :
    HasCircleRadialLimitAt f z₀ L ↔ HasCircleRadialLimitAt g z₀ L :=
  Complex.hasFiniteRadialLimitAt_sub_zero_iff
    (hasCircleRadialLimitAt_sub_iff_hasFiniteRadialLimitAt.mp hdiff)

/-- An element `f ∈ H^\infty(\Delta)` possesses some finite radial limit at `z₀ ∈ T`. -/
def HasSomeCircleRadialLimitAt (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (z₀ : Circle) : Prop :=
  ∃ L : ℂ, HasCircleRadialLimitAt f z₀ L

/-- Explicit existential formula for `HasSomeCircleRadialLimitAt`. -/
theorem hasSomeCircleRadialLimitAt_def (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (z₀ : Circle) :
    HasSomeCircleRadialLimitAt f z₀ = ∃ L : ℂ, HasCircleRadialLimitAt f z₀ L := by rfl

/-- Definitional characterization of `HasSomeCircleRadialLimitAt`. -/
@[simp, grind =] theorem hasSomeCircleRadialLimitAt_iff
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle} :
    HasSomeCircleRadialLimitAt f z₀ ↔ ∃ L : ℂ, HasCircleRadialLimitAt f z₀ L := by rfl

/-- If `f - g` has radial limit `0` at `z₀` and `g` has no radial limit at `z₀`, then `f` also has
no radial limit at `z₀`. -/
theorem not_hasSomeCircleRadialLimitAt_of_sub_zero
    {f g : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle}
    (hdiff : HasCircleRadialLimitAt (f - g) z₀ 0) (hg : ¬ HasSomeCircleRadialLimitAt g z₀) :
    ¬ HasSomeCircleRadialLimitAt f z₀ :=
  fun ⟨L, hf⟩ ↦ hg ⟨L, (hasCircleRadialLimitAt_sub_zero_iff hdiff).mp hf⟩

/-- An element `f ∈ H^\infty(\Delta)` has non-tangential (angular) limit `L` at `z₀ ∈ T` if `f(z)`
converges to `L` within every Stolz angle at `z₀`. -/
def HasCircleAngularLimitAt (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (z₀ : Circle) (L : ℂ) : Prop :=
  Complex.HasAngularLimitAt (fun z ↦ (Complex.bcfZeroExtend f.1 z : OnePoint ℂ))
    (z₀ : ℂ) (L : OnePoint ℂ)

/-- Explicit propositional formula for `HasCircleAngularLimitAt`. -/
theorem hasCircleAngularLimitAt_def (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (z₀ : Circle) (L : ℂ) :
    HasCircleAngularLimitAt f z₀ L =
      Complex.HasAngularLimitAt (fun z ↦ (Complex.bcfZeroExtend f.1 z : OnePoint ℂ))
        (z₀ : ℂ) (L : OnePoint ℂ) := by rfl

/-- Definitional characterization of `HasCircleAngularLimitAt`. -/
@[simp, grind =] theorem hasCircleAngularLimitAt_iff
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle} {L : ℂ} :
    HasCircleAngularLimitAt f z₀ L ↔
      Complex.HasAngularLimitAt (fun z ↦ (Complex.bcfZeroExtend f.1 z : OnePoint ℂ))
        (z₀ : ℂ) (L : OnePoint ℂ) := by rfl

/-- An element `f ∈ H^\infty(\Delta)` has unrestricted limit `L` at `z₀ ∈ T` if `f(z) → L` as
`z ∈ \Delta` approaches `z₀` arbitrarily. -/
def HasCircleUnrestrictedLimitAt (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (z₀ : Circle) (L : ℂ) : Prop :=
  Complex.HasUnrestrictedDiskLimitAt (Complex.bcfZeroExtend f.1) (z₀ : ℂ) L

/-- Explicit propositional formula for `HasCircleUnrestrictedLimitAt`. -/
theorem hasCircleUnrestrictedLimitAt_def (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (z₀ : Circle) (L : ℂ) :
    HasCircleUnrestrictedLimitAt f z₀ L =
      Complex.HasUnrestrictedDiskLimitAt (Complex.bcfZeroExtend f.1) (z₀ : ℂ) L := by rfl

/-- Definitional characterization of `HasCircleUnrestrictedLimitAt`. -/
@[simp, grind =] theorem hasCircleUnrestrictedLimitAt_iff
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle} {L : ℂ} :
    HasCircleUnrestrictedLimitAt f z₀ L ↔
      Complex.HasUnrestrictedDiskLimitAt (Complex.bcfZeroExtend f.1) (z₀ : ℂ) L := by rfl

/-- Filter-tendsto characterization of `HasCircleUnrestrictedLimitAt`. -/
theorem hasCircleUnrestrictedLimitAt_tendsto_iff
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle} {L : ℂ} :
    HasCircleUnrestrictedLimitAt f z₀ L ↔
      Filter.Tendsto (Complex.bcfZeroExtend f.1)
        (𝓝[Metric.ball (0 : ℂ) 1] (z₀ : ℂ)) (𝓝 L) := by
  rw [hasCircleUnrestrictedLimitAt_iff, Complex.hasUnrestrictedDiskLimitAt_iff]

/-- Uniqueness of unrestricted boundary limits on `Circle`. -/
theorem HasCircleUnrestrictedLimitAt.unique {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    {z₀ : Circle} {L₁ L₂ : ℂ}
    (h₁ : HasCircleUnrestrictedLimitAt f z₀ L₁) (h₂ : HasCircleUnrestrictedLimitAt f z₀ L₂) :
    L₁ = L₂ :=
  Complex.HasUnrestrictedDiskLimitAt.unique z₀.2 h₁ h₂

/-- Every unrestricted limit at `z₀ ∈ T` implies the same radial limit at `z₀`. -/
theorem HasCircleUnrestrictedLimitAt.hasCircleRadialLimitAt
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle} {L : ℂ}
    (h : HasCircleUnrestrictedLimitAt f z₀ L) : HasCircleRadialLimitAt f z₀ L :=
  Complex.HasUnrestrictedDiskLimitAt.hasFiniteRadialLimitAt z₀.2 h

/-- Scalar multiplication in `HInftyBanachAlg` preserves unrestricted limits on `Circle`. -/
theorem HasCircleUnrestrictedLimitAt.smul (c : ℂ)
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle} {L : ℂ}
    (h : HasCircleUnrestrictedLimitAt f z₀ L) :
    HasCircleUnrestrictedLimitAt (c • f) z₀ (c * L) :=
  (Complex.HasUnrestrictedDiskLimitAt.smul c h).congr_ball fun _ hz ↦
    (Complex.bcfZeroExtend_smul_of_mem c f hz).symm

/-- An element `f ∈ H^\infty(\Delta)` possesses some unrestricted limit at `z₀ ∈ T`. -/
def HasSomeCircleUnrestrictedLimitAt (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (z₀ : Circle) : Prop :=
  ∃ L : ℂ, HasCircleUnrestrictedLimitAt f z₀ L

/-- Explicit existential formula for `HasSomeCircleUnrestrictedLimitAt`. -/
theorem hasSomeCircleUnrestrictedLimitAt_def (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (z₀ : Circle) :
    HasSomeCircleUnrestrictedLimitAt f z₀ = ∃ L : ℂ, HasCircleUnrestrictedLimitAt f z₀ L := by rfl

/-- Definitional characterization of `HasSomeCircleUnrestrictedLimitAt`. -/
@[simp, grind =] theorem hasSomeCircleUnrestrictedLimitAt_iff
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle} :
    HasSomeCircleUnrestrictedLimitAt f z₀ ↔ ∃ L : ℂ, HasCircleUnrestrictedLimitAt f z₀ L := by rfl

/-- Existence of an unrestricted limit at `z₀ ∈ T` implies existence of a radial limit at `z₀`. -/
theorem HasSomeCircleUnrestrictedLimitAt.hasSomeCircleRadialLimitAt
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {z₀ : Circle}
    (h : HasSomeCircleUnrestrictedLimitAt f z₀) : HasSomeCircleRadialLimitAt f z₀ :=
  let ⟨L, hL⟩ := h; ⟨L, hL.hasCircleRadialLimitAt⟩

/-- The Danielyan–Pasias boundary-behavior property on `E ⊆ T`: `f` has no radial limit at any
point of `E` and possesses an unrestricted limit at every point of `T \ E`. -/
def HasBoundaryBehaviorOn (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (E : Set Circle) : Prop :=
  (∀ z₀ ∈ E, ¬ HasSomeCircleRadialLimitAt f z₀) ∧
    (∀ z₀ ∈ Eᶜ, HasSomeCircleUnrestrictedLimitAt f z₀)

/-- Explicit propositional formula for `HasBoundaryBehaviorOn`. -/
theorem hasBoundaryBehaviorOn_def (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (E : Set Circle) :
    HasBoundaryBehaviorOn f E =
      ((∀ z₀ ∈ E, ¬ HasSomeCircleRadialLimitAt f z₀) ∧
        (∀ z₀ ∈ Eᶜ, HasSomeCircleUnrestrictedLimitAt f z₀)) := by rfl

/-- Definitional characterization of `HasBoundaryBehaviorOn`. -/
@[simp, grind =] theorem hasBoundaryBehaviorOn_iff
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {E : Set Circle} :
    HasBoundaryBehaviorOn f E ↔
      (∀ z₀ ∈ E, ¬ HasSomeCircleRadialLimitAt f z₀) ∧
        (∀ z₀ ∈ Eᶜ, HasSomeCircleUnrestrictedLimitAt f z₀) := by rfl

/-- Scaling by any nonzero complex constant `c ≠ 0` preserves `HasBoundaryBehaviorOn`. -/
theorem HasBoundaryBehaviorOn.smul_of_ne_zero {c : ℂ} (hc : c ≠ 0)
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {E : Set Circle}
    (hf : HasBoundaryBehaviorOn f E) : HasBoundaryBehaviorOn (c • f) E := by
  refine ⟨fun z₀ hz₀ ⟨L, hL⟩ ↦ hf.1 z₀ hz₀ ?_, fun z₀ hz₀ ↦ ?_⟩
  · refine ⟨c⁻¹ * L, ?_⟩
    have hsmul := hL.smul c⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul
  · obtain ⟨L, hL⟩ := hf.2 z₀ hz₀; exact ⟨c * L, hL.smul c⟩

/-- An element `f ∈ H^\infty(\Delta)` extends analytically across a boundary set `A ⊆ T` if
`bcfZeroExtend f.1` extends holomorphically to an open neighborhood of `\Delta ∪ A`. -/
def ExtendsAnalyticallyToCircleSet (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (A : Set Circle) : Prop :=
  Complex.ExtendsAnalyticallyAcross (Complex.bcfZeroExtend f.1) (((↑) : Circle → ℂ) '' A)

/-- Explicit propositional formula for `ExtendsAnalyticallyToCircleSet`. -/
theorem extendsAnalyticallyToCircleSet_def (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1))
    (A : Set Circle) :
    ExtendsAnalyticallyToCircleSet f A =
      Complex.ExtendsAnalyticallyAcross (Complex.bcfZeroExtend f.1) (((↑) : Circle → ℂ) '' A) := by
  rfl

/-- Definitional characterization of `ExtendsAnalyticallyToCircleSet`. -/
@[simp, grind =] theorem extendsAnalyticallyToCircleSet_iff
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {A : Set Circle} :
    ExtendsAnalyticallyToCircleSet f A ↔
      Complex.ExtendsAnalyticallyAcross (Complex.bcfZeroExtend f.1) (((↑) : Circle → ℂ) '' A) := by
  rfl

/-- Analytic continuation to `B ⊆ T` implies analytic continuation to any subset `A ⊆ B`. -/
theorem ExtendsAnalyticallyToCircleSet.mono {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    {A B : Set Circle} (h : ExtendsAnalyticallyToCircleSet f B) (hAB : A ⊆ B) :
    ExtendsAnalyticallyToCircleSet f A :=
  Complex.ExtendsAnalyticallyAcross.mono h (Set.image_mono hAB)

/-- Analytic continuation across `A ⊆ T` implies unrestricted limits at every point of `A`. -/
theorem ExtendsAnalyticallyToCircleSet.hasSomeCircleUnrestrictedLimitAt
    {f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)} {A : Set Circle}
    (h : ExtendsAnalyticallyToCircleSet f A) {z₀ : Circle} (hz₀ : z₀ ∈ A) :
    HasSomeCircleUnrestrictedLimitAt f z₀ :=
  Complex.ExtendsAnalyticallyAcross.exists_hasUnrestrictedDiskLimitAt h ⟨z₀, hz₀, rfl⟩

/-- If `f ∈ H^\infty(\Delta)` possesses an unrestricted limit at every point of `A ⊆ T`, then `f`
extends continuously to `\Delta ∪ A` via those boundary limits. -/
theorem exists_continuousOn_extension_of_unrestricted
    (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (A : Set Circle)
    (h : ∀ z₀ ∈ A, HasSomeCircleUnrestrictedLimitAt f z₀) :
    ∃ F : ℂ → ℂ,
      Set.EqOn F (Complex.bcfZeroExtend f.1) (Metric.ball (0 : ℂ) 1) ∧
      ContinuousOn F (Metric.ball (0 : ℂ) 1 ∪ ((↑) : Circle → ℂ) '' A) ∧
      ∀ z₀ ∈ A, HasCircleUnrestrictedLimitAt f z₀ (F (z₀ : ℂ)) := by
  classical
  have hexL : ∀ z₀ : Circle, ∃ w : ℂ, z₀ ∈ A → HasCircleUnrestrictedLimitAt f z₀ w := by
    intro z₀
    by_cases hz₀ : z₀ ∈ A
    · obtain ⟨w, hw⟩ := h z₀ hz₀
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h' ↦ False.elim (hz₀ h')⟩
  choose L hL using hexL
  let F : ℂ → ℂ := fun z ↦
    if hz : z ∈ Metric.sphere (0 : ℂ) 1 then L ⟨z, hz⟩ else Complex.bcfZeroExtend f.1 z
  have hF_ball : Set.EqOn F (Complex.bcfZeroExtend f.1) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    dsimp only [F]
    split_ifs with hzs
    · exfalso
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hzs] at hz
      exact lt_irrefl _ hz
    · rfl
  have hF_circle : ∀ z₀ : Circle, F (z₀ : ℂ) = L z₀ := by
    intro z₀
    dsimp only [F]
    split_ifs with hzs
    · rfl
    · exact False.elim (hzs z₀.2)
  have hF_lim : ∀ z₀ ∈ A, HasCircleUnrestrictedLimitAt f z₀ (F (z₀ : ℂ)) := by
    intro z₀ hz₀
    rw [hF_circle z₀]
    exact hL z₀ hz₀
  refine ⟨F, hF_ball, ?_, hF_lim⟩
  intro w hw
  rcases hw with hw_ball | ⟨z₀, hz₀, rfl⟩
  · have hcat : ContinuousAt (Complex.bcfZeroExtend f.1) w :=
      (f.2.differentiableAt (isOpen_ball.mem_nhds hw_ball)).continuousAt
    have hev : F =ᶠ[𝓝 w] Complex.bcfZeroExtend f.1 := by
      filter_upwards [isOpen_ball.mem_nhds hw_ball] with z hz
      exact hF_ball hz
    exact (hcat.congr hev.symm).continuousWithinAt
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hclose₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (hasCircleUnrestrictedLimitAt_tendsto_iff.mp (hF_lim z₀ hz₀)) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun z hzS hdist ↦ ?_⟩
    rcases hzS with hz_ball | ⟨z₁, hz₁, rfl⟩
    · rw [hF_ball hz_ball]
      exact (hclose₀ hz_ball hdist).trans (half_lt_self hε)
    · have hne : (𝓝[Metric.ball (0 : ℂ) 1] (z₁ : ℂ)).NeBot := nhdsWithin_ball_neBot_circle z₁
      have hmem₁ : (Metric.ball (0 : ℂ) 1 ∩ Metric.ball (z₀ : ℂ) δ) ∩
          Complex.bcfZeroExtend f.1 ⁻¹' Metric.ball (F (z₁ : ℂ)) (ε / 2) ∈
          𝓝[Metric.ball (0 : ℂ) 1] (z₁ : ℂ) :=
        inter_mem
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hdist)))
          ((hasCircleUnrestrictedLimitAt_tendsto_iff.mp (hF_lim z₁ hz₁))
            (Metric.ball_mem_nhds _ (half_pos hε)))
      obtain ⟨u, ⟨hu_ball, hu_δ⟩, hu_close₁⟩ := Filter.nonempty_of_mem hmem₁
      have hu_close₁' : dist (Complex.bcfZeroExtend f.1 u) (F (z₁ : ℂ)) < ε / 2 :=
        Metric.mem_ball.mp hu_close₁
      have hu_close₀ : dist (Complex.bcfZeroExtend f.1 u) (F (z₀ : ℂ)) < ε / 2 :=
        hclose₀ hu_ball hu_δ
      calc dist (F (z₁ : ℂ)) (F (z₀ : ℂ))
          ≤ dist (F (z₁ : ℂ)) (Complex.bcfZeroExtend f.1 u) +
              dist (Complex.bcfZeroExtend f.1 u) (F (z₀ : ℂ)) := dist_triangle _ _ _
        _ = dist (Complex.bcfZeroExtend f.1 u) (F (z₁ : ℂ)) +
              dist (Complex.bcfZeroExtend f.1 u) (F (z₀ : ℂ)) := by rw [dist_comm (F (z₁ : ℂ))]
        _ < ε / 2 + ε / 2 := add_lt_add hu_close₁' hu_close₀
        _ = ε := add_halves ε

/-! ### Section 1 Classical Results: Lindelöf, Counterexample, Theorems A & B, $G_{\delta\sigma}$ -/

/-- **Lindelöf's Theorem**: for any `f ∈ H^\infty(\Delta)` and `z₀ ∈ T`, `f` has radial limit `L`
at `z₀` if and only if `f` has non-tangential (angular) limit `L` at `z₀`. -/
theorem lindelof_angular_iff_radial
    (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (z₀ : Circle) (L : ℂ) :
    HasCircleRadialLimitAt f z₀ L ↔ HasCircleAngularLimitAt f z₀ L := by
  constructor
  · intro hrad
    have hγ_cont : Continuous (fun r : ℝ ↦ (r : ℂ) * (z₀ : ℂ)) :=
      Complex.continuous_ofReal.mul continuous_const
    exact Complex.hasAngularLimitAt_of_bounded_of_tendsto_curve
      f.2 (fun z _ ↦ Complex.norm_bcfZeroExtend_le_norm f z) z₀.2
      hγ_cont.continuousOn (fun r hr ↦ ofReal_mul_coe_circle_mem_ball hr.1 hr.2 z₀)
      (by simpa using (hγ_cont.tendsto 1).mono_left nhdsWithin_le_nhds)
      (hasCircleRadialLimitAt_tendsto_iff.mp hrad)
  · intro hang
    have hrad_onePt := Complex.HasAngularLimitAt.hasRadialLimitAt z₀.2 hang
    rw [Complex.hasRadialLimitAt_iff] at hrad_onePt; rw [hasCircleRadialLimitAt_tendsto_iff]
    exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.mpr hrad_onePt

/-- Existence of a function `f ∈ H^\infty(\Delta)` and a boundary point `z₀ ∈ T` at which the
radial limit of `f` exists while the unrestricted limit of `f` fails to exist. -/
theorem exists_radial_not_unrestricted_hInfty :
    ∃ (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (z₀ : Circle),
      HasSomeCircleRadialLimitAt f z₀ ∧ ¬ HasSomeCircleUnrestrictedLimitAt f z₀ := by
  let f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) :=
    Complex.isInnerFunction_atomicSingular.toHInfty
  have hEq : Set.EqOn (Complex.bcfZeroExtend f.1) Complex.atomicSingularInner
      (Metric.ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [Complex.bcfZeroExtend_of_mem _ hz, Complex.IsInnerFunction.coe_toHInfty_apply]
  have hf_inner : Complex.IsInnerElement f :=
    ((Complex.isInnerFunction_bcfZeroExtend_iff f).mp
      (Complex.isInnerFunction_atomicSingular.congr_ball hEq.symm)).1
  have hrad0 : HasCircleRadialLimitAt f (1 : Circle) 0 := by
    rw [hasCircleRadialLimitAt_tendsto_iff, tendsto_zero_iff_norm_tendsto_zero]
    have htop : Tendsto (fun r : ℝ ↦ (r + 1) / (r - 1)) (𝓝[<] (1 : ℝ)) atBot := by
      rw [tendsto_atBot]; intro b
      let ε : ℝ := min (1 / 2) (1 / (|b| + 1))
      have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
      filter_upwards [Ioo_mem_nhdsLT (show 1 - ε < 1 by linarith)] with t ht
      have hle_b : -(1 / ε) ≤ b := by
        have hdiv : |b| + 1 ≤ 1 / ε := by
          simpa [one_div_div] using div_le_div_of_nonneg_left zero_le_one hε0 (min_le_right _ _)
        linarith [neg_abs_le b]
      have hdiv_ge : 1 / ε ≤ (t + 1) / (-(t - 1)) := by
        rw [div_le_div_iff₀ hε0 (by linarith [ht.2])]
        nlinarith [ht.1, min_le_left (1 / 2) (1 / (|b| + 1))]
      have hneg_eq : (t + 1) / (t - 1) = -((t + 1) / (-(t - 1))) := by rw [div_neg, neg_neg]
      linarith
    refine (Real.tendsto_exp_atBot.comp htop).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    dsimp only [Function.comp_apply]
    have hmem : (r : ℂ) * ((1 : Circle) : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
      ofReal_mul_coe_circle_mem_ball hr.1.le hr.2 1
    have hcast : (((r : ℂ) + 1) / ((r : ℂ) - 1)).re = (r + 1) / (r - 1) := by
      have hc : ((r : ℂ) + 1) / ((r : ℂ) - 1) = (((r + 1) / (r - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.ofReal_re]
    rw [hEq hmem, Circle.coe_one, mul_one, Complex.atomicSingularInner_def, Complex.norm_exp, hcast]
  refine ⟨f, 1, ⟨0, hrad0⟩, fun ⟨d, hd⟩ ↦ ?_⟩
  have hd0 : d = 0 := hd.hasCircleRadialLimitAt.unique hrad0
  have hd1 : ‖d‖ = 1 := hf_inner.norm_eq_one_of_hasUnrestrictedDiskLimitAt (1 : Circle).2 hd
  rw [hd0, norm_zero] at hd1; exact zero_ne_one hd1

/-- **Theorem A** (Fatou's theorem, almost-everywhere form): every `f ∈ H^\infty(\Delta)` possesses
a finite radial limit at `circleLebesgueMeasure`-almost every point of `T`. -/
theorem theorem_A_ae (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ∀ᵐ z₀ ∂circleLebesgueMeasure, HasSomeCircleRadialLimitAt f z₀ := by
  rw [ae_circleLebesgueMeasure_iff_ae_unitAddCircle]
  filter_upwards [Complex.fatouRadialLimitProperty f] with t ⟨L, hL⟩
  exact ⟨L, Complex.hasRadialBoundaryLimitAt_iff_hasFiniteRadialLimitAt.mp hL⟩

/-- **Theorem A** (Fatou's theorem, null exceptional-set form): for every `f ∈ H^\infty(\Delta)`,
there exists a subset `E ⊆ T` with `circleLebesgueMeasure E = 0` such that `f` has a finite radial
limit at every point of `T \ E`. -/
theorem theorem_A (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    ∃ E : Set Circle, circleLebesgueMeasure E = 0 ∧ ∀ z₀ ∈ Eᶜ, HasSomeCircleRadialLimitAt f z₀ :=
  ⟨{z₀ : Circle | ¬ HasSomeCircleRadialLimitAt f z₀}, ae_iff.mp (theorem_A_ae f),
    fun _ hz₀ ↦ not_not.mp hz₀⟩

/-- **Theorem B** (F. Riesz's theorem): for every Blaschke product `B`, the radial limit of `B`
exists and has modulus equal to `1` at `circleLebesgueMeasure`-almost every point of `T`. -/
theorem theorem_B {B : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hB : Complex.IsBlaschkeElement B) :
    ∀ᵐ z₀ ∂circleLebesgueMeasure, ∃ L : ℂ, HasCircleRadialLimitAt B z₀ L ∧ ‖L‖ = 1 := by
  rw [ae_circleLebesgueMeasure_iff_ae_unitAddCircle]
  filter_upwards [(Complex.isInnerElement_iff.mp hB.isInnerElement).2] with t ⟨L, hL, hnorm⟩
  exact ⟨L, Complex.hasRadialBoundaryLimitAt_iff_hasFiniteRadialLimitAt.mp hL, hnorm⟩

/-- The set of boundary points on `T = Circle` at which `f ∈ H^\infty(\Delta)` fails to possess a
finite radial limit is a $G_{\delta\sigma}$ ($\boldsymbol{\Sigma}^0_3$) set. -/
theorem isBoldfaceSigma0_three_not_radialLimit
    (f : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) :
    Descriptive.IsBoldfaceSigma0 3 {z₀ : Circle | ¬ HasSomeCircleRadialLimitAt f z₀} := by
  let F : ℂ → ℂ := Complex.bcfZeroExtend f.1
  let QInterval : ℕ → Type := fun m ↦ {q : ℚ // (q : ℝ) ∈ Ioo (1 - 1 / ((m : ℝ) + 2)) 1}
  let V : ℕ → ℕ → Set Circle := fun k m ↦
    ⋃ p : QInterval m, ⋃ q : QInterval m,
      {z₀ : Circle | 1 / ((k : ℝ) + 1) <
        dist (F (((p.1 : ℝ) : ℂ) * (z₀ : ℂ))) (F (((q.1 : ℝ) : ℂ) * (z₀ : ℂ)))}
  have h0_lt : ∀ m : ℕ, (0 : ℝ) < 1 - 1 / ((m : ℝ) + 2) := fun m ↦ by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ m + 2)]
  have hV_open : ∀ k m : ℕ, IsOpen (V k m) := fun k m ↦ by
    refine isOpen_iUnion fun p ↦ isOpen_iUnion fun q ↦ ?_
    have hcont_r : ∀ (r : ℝ), 0 ≤ r → r < 1 →
        Continuous (fun z₀ : Circle ↦ F ((r : ℂ) * (z₀ : ℂ))) :=
      fun r hr0 hr1 ↦ f.2.continuousOn.comp_continuous (continuous_const.mul continuous_subtype_val)
        fun z₀ ↦ ofReal_mul_coe_circle_mem_ball hr0 hr1 z₀
    exact isOpen_lt continuous_const
      ((hcont_r p.1 ((h0_lt m).le.trans p.2.1.le) p.2.2).dist
        (hcont_r q.1 ((h0_lt m).le.trans q.2.1.le) q.2.2))
  have hEq : {z₀ : Circle | ¬ HasSomeCircleRadialLimitAt f z₀} = ⋃ k : ℕ, ⋂ m : ℕ, V k m := by
    ext z₀; simp only [Set.mem_ofPred, mem_iUnion, mem_iInter, V]
    constructor
    · intro hnot; by_contra hno_osc; push Not at hno_osc
      have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot (1 : ℝ)
      have hlim_ex : ∃ L : ℂ,
          Tendsto (fun r : ℝ ↦ F ((r : ℂ) * (z₀ : ℂ))) (𝓝[<] (1 : ℝ)) (𝓝 L) := by
        refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨Filter.map_neBot, ?_⟩)
        intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
        obtain ⟨m, hm⟩ := hno_osc k
        let a : ℝ := 1 - 1 / ((m : ℝ) + 2)
        have ha1 : a < 1 := by
          dsimp only [a]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
        refine ⟨(fun r : ℝ ↦ F ((r : ℂ) * (z₀ : ℂ))) '' Ioo a 1,
          Filter.image_mem_map (Ioo_mem_nhdsLT ha1), ?_⟩
        have happrox : ∀ r ∈ Ioo a 1, ∃ q : QInterval m,
            dist (F (((q.1 : ℝ) : ℂ) * (z₀ : ℂ))) (F ((r : ℂ) * (z₀ : ℂ))) < ε / 4 := by
          intro r hr
          have hmem_ball : (r : ℂ) * (z₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
            ofReal_mul_coe_circle_mem_ball ((h0_lt m).trans hr.1).le hr.2 z₀
          have hrad_c : Continuous (fun s : ℝ ↦ (s : ℂ) * (z₀ : ℂ)) :=
            Complex.continuous_ofReal.mul continuous_const
          have hcat : ContinuousAt (fun s : ℝ ↦ F ((s : ℂ) * (z₀ : ℂ))) r :=
            ContinuousAt.comp (g := F) (f := fun s : ℝ ↦ (s : ℂ) * (z₀ : ℂ))
              (f.2.differentiableAt (isOpen_ball.mem_nhds hmem_ball)).continuousAt
              hrad_c.continuousAt
          obtain ⟨δ, hδ, hδ_close⟩ := Metric.continuousAt_iff.mp hcat (ε / 4) (by positivity)
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max a (r - δ) < min 1 (r + δ) from
            max_lt (lt_min ha1 (by linarith [hr.1, hδ]))
              (lt_min (by linarith [hr.2, hδ]) (by linarith [hδ])))
          refine ⟨⟨q, lt_of_le_of_lt (le_max_left _ _) hq1,
            lt_of_lt_of_le hq2 (min_le_left _ _)⟩, hδ_close ?_⟩
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right a (r - δ)], by linarith [min_le_right 1 (r + δ)]⟩
        rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
        obtain ⟨p, hp⟩ := happrox r₁ hr₁; obtain ⟨q, hq⟩ := happrox r₂ hr₂
        calc dist (F ((r₁ : ℂ) * (z₀ : ℂ))) (F ((r₂ : ℂ) * (z₀ : ℂ)))
            ≤ dist (F ((r₁ : ℂ) * (z₀ : ℂ))) (F (((p.1 : ℝ) : ℂ) * (z₀ : ℂ))) +
                dist (F (((p.1 : ℝ) : ℂ) * (z₀ : ℂ))) (F (((q.1 : ℝ) : ℂ) * (z₀ : ℂ))) +
                dist (F (((q.1 : ℝ) : ℂ) * (z₀ : ℂ))) (F ((r₂ : ℂ) * (z₀ : ℂ))) :=
              dist_triangle4 _ _ _ _
          _ < ε / 4 + ε / 2 + ε / 4 := by
              rw [dist_comm (F ((r₁ : ℂ) * (z₀ : ℂ)))]; linarith [hp, hq, hm p q, hk]
          _ = ε := by ring
      obtain ⟨L, hL⟩ := hlim_ex; exact hnot ⟨L, hasCircleRadialLimitAt_tendsto_iff.mpr hL⟩
    · rintro ⟨k, hk⟩ ⟨L, hL⟩
      obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (hasCircleRadialLimitAt_tendsto_iff.mp hL) _
        (show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      obtain ⟨p, q, hpq⟩ := hk m
      have hsub_δ : ∀ r ∈ Ioo (1 - 1 / ((m : ℝ) + 2)) 1, dist r 1 < δ := fun r hr ↦ by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
        have hle : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith [hr.1]
      have hp_close := hclose (show (p.1 : ℝ) ∈ Iio 1 from p.2.2) (hsub_δ p.1 p.2)
      have hq_close := hclose (show (q.1 : ℝ) ∈ Iio 1 from q.2.2) (hsub_δ q.1 q.2)
      have hsum : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
        field_simp; ring
      linarith [dist_triangle_right
        (F (((p.1 : ℝ) : ℂ) * (z₀ : ℂ))) (F (((q.1 : ℝ) : ℂ) * (z₀ : ℂ))) L]
  rw [hEq]
  refine Descriptive.IsBoldfaceSigma0.iUnion_nat fun k ↦ ?_
  exact (Descriptive.isBoldfacePi0_two_iff_isGδ.mpr
    (IsGδ.iInter fun m ↦ (hV_open k m).isGδ)).isBoldfaceSigma0_succ

end Papers.arxiv_2110_10297

end
