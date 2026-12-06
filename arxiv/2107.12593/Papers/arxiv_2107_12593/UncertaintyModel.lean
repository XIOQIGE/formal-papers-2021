module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang He, Zheng Zhang, "PoBO: A
   Polynomial Bounding Method for Chance-Constrained Yield-Aware Optimization of Photonic ICs",
   arXiv:2107.12593v2, https://arxiv.org/abs/2107.12593. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Mixture.Basic

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases

/-!
# Box Domains and Truncated Multivariate Gaussian Mixtures

This module formalizes the design-space boxes and truncated non-Gaussian correlated uncertainty
models used in Sections 4.1, 5.1–5.3, and Appendix B of He and Zhang (*PoBO*,
`arXiv:2107.12593v2`):

1. **Box domains** (`implementation.tex` §4.1): `euclideanBox` for general closed boxes
   `∏ i, [a i, b i]` in `EuclideanSpace ℝ (Fin d)` and `uniformBox` for `[a, b]^d`, together
   with compactness, closedness, measurability, nonemptiness, and positive Lebesgue volume.
2. **Truncated multivariate normal laws and mixtures** (`numerical_result.tex` §5.1,
   `appendix.tex` App. B): `truncMultiNormal` as `ProbabilityTheory.cond` of
   `ProbabilityTheory.multivariateGaussian` on `euclideanBox`, and `truncNormalMixture` via
   `TauCeti.Probability.finiteMixtureMeasure`, proving normalization (`IsProbabilityMeasure`),
   almost-sure compact box support, `L^p` membership, and Bochner integrability of continuous
   functions.
3. **Benchmark uncertainty models**: explicit parameterizations, `Matrix.PosDef` proofs for the
   correlated covariance matrices, and `IsProbabilityMeasure` proofs for the two-component
   truncated Gaussian mixtures of the 2D synthetic function (§5.1), the 3D Mach–Zehnder
   interferometer (App. B), and the 4D microring add–drop filter (App. B).

## Main declarations

- `Papers.arxiv_2107_12593.euclideanBox`, `Papers.arxiv_2107_12593.uniformBox`,
  `Papers.arxiv_2107_12593.isCompact_euclideanBox`,
  `Papers.arxiv_2107_12593.nonempty_euclideanBox_iff`,
  `Papers.arxiv_2107_12593.measurableSet_euclideanBox`,
  `Papers.arxiv_2107_12593.volume_pos_euclideanBox`.
- `Papers.arxiv_2107_12593.truncMultiNormal`,
  `Papers.arxiv_2107_12593.isProbabilityMeasure_truncMultiNormal`,
  `Papers.arxiv_2107_12593.truncMultiNormal_ae_mem_box`,
  `Papers.arxiv_2107_12593.memLp_truncMultiNormal`,
  `Papers.arxiv_2107_12593.integrable_truncMultiNormal_of_continuousOn`.
- `Papers.arxiv_2107_12593.truncNormalMixture`,
  `Papers.arxiv_2107_12593.isProbabilityMeasure_truncNormalMixture`,
  `Papers.arxiv_2107_12593.memLp_truncNormalMixture_of_continuous`,
  `Papers.arxiv_2107_12593.ae_mem_iUnion_euclideanBox_truncNormalMixture`.
- `Papers.arxiv_2107_12593.synCov`, `Papers.arxiv_2107_12593.posDef_synCov`,
  `Papers.arxiv_2107_12593.synUncertaintyMeasure`,
  `Papers.arxiv_2107_12593.isProbabilityMeasure_synUncertaintyMeasure`.
- `Papers.arxiv_2107_12593.mziCov`, `Papers.arxiv_2107_12593.posDef_mziCov`,
  `Papers.arxiv_2107_12593.mziUncertaintyMeasure`,
  `Papers.arxiv_2107_12593.isProbabilityMeasure_mziUncertaintyMeasure`.
- `Papers.arxiv_2107_12593.ringCov`, `Papers.arxiv_2107_12593.posDef_ringCov`,
  `Papers.arxiv_2107_12593.ringUncertaintyMeasure`,
  `Papers.arxiv_2107_12593.isProbabilityMeasure_ringUncertaintyMeasure`.

## Source correspondence

- `implementation.tex` (§4.1): `uniformBox`, `euclideanBox`.
- `numerical_result.tex` (§5.1–5.3):
  `truncMultiNormal`, `truncNormalMixture`, `synDesignBox`, `synUncertaintyMeasure`,
  `mziDesignBox`, `ringDesignBox`.
- `appendix.tex` (Appendix B, Eq. (21)):
  `mziUncertaintyMeasure`, `ringUncertaintyMeasure`, covariance `PosDef` and probability proofs.
-/

@[expose] public section

open Convexity MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2107_12593

/-! ### Box domains in Euclidean space -/

section Boxes

/-- Closed coordinate box `∏ i, [a i, b i]` in `EuclideanSpace ℝ (Fin d)`. -/
def euclideanBox {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

/-- Definitional characterization of `euclideanBox`. -/
theorem euclideanBox_def {d : ℕ} (a b : Fin d → ℝ) :
    euclideanBox a b = {x | ∀ i, x i ∈ Set.Icc (a i) (b i)} := rfl

/-- Membership characterization for `euclideanBox`. -/
@[simp, grind =]
theorem mem_euclideanBox_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanBox a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := Iff.rfl

/-- Uniform closed hypercube `[a, b]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def uniformBox {d : ℕ} (a b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  euclideanBox (fun _ ↦ a) (fun _ ↦ b)

/-- Definitional characterization of `uniformBox`. -/
theorem uniformBox_def {d : ℕ} (a b : ℝ) :
    uniformBox (d := d) a b = euclideanBox (fun _ ↦ a) (fun _ ↦ b) := rfl

/-- Membership characterization for `uniformBox`. -/
@[simp, grind =]
theorem mem_uniformBox_iff {d : ℕ} {a b : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ uniformBox (d := d) a b ↔ ∀ i, a ≤ x i ∧ x i ≤ b := Iff.rfl

/-- `euclideanBox a b` as the preimage of a coordinate product of intervals under `WithLp.equiv`. -/
theorem euclideanBox_eq_preimage_pi {d : ℕ} (a b : Fin d → ℝ) :
    euclideanBox a b =
      (WithLp.equiv 2 (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) := by
  ext x
  simp only [mem_euclideanBox_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
    WithLp.equiv_apply]
  rfl

/-- `euclideanBox a b` as the preimage of `Set.Icc a b` under `WithLp.equiv 2 (Fin d → ℝ)`. -/
theorem euclideanBox_eq_preimage_Icc {d : ℕ} (a b : Fin d → ℝ) :
    euclideanBox a b = (WithLp.equiv 2 (Fin d → ℝ)) ⁻¹' Set.Icc a b := by
  ext x
  simp only [mem_euclideanBox_iff, Set.mem_preimage, WithLp.equiv_apply, Set.mem_Icc, Pi.le_def,
    forall_and]

/-- Every `euclideanBox a b` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_euclideanBox {d : ℕ} (a b : Fin d → ℝ) : IsCompact (euclideanBox a b) := by
  rw [euclideanBox_eq_preimage_pi]
  exact (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun i ↦ isCompact_Icc)

/-- Every `uniformBox a b` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_uniformBox {d : ℕ} (a b : ℝ) : IsCompact (uniformBox (d := d) a b) :=
  isCompact_euclideanBox (fun _ ↦ a) (fun _ ↦ b)

/-- Every `euclideanBox a b` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_euclideanBox {d : ℕ} (a b : Fin d → ℝ) : IsClosed (euclideanBox a b) :=
  (isCompact_euclideanBox a b).isClosed

/-- Every `uniformBox a b` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_uniformBox {d : ℕ} (a b : ℝ) : IsClosed (uniformBox (d := d) a b) :=
  (isCompact_uniformBox a b).isClosed

/-- Every `euclideanBox a b` is Borel measurable. -/
theorem measurableSet_euclideanBox {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet (euclideanBox a b) :=
  (isClosed_euclideanBox a b).measurableSet

/-- Every `uniformBox a b` is Borel measurable. -/
theorem measurableSet_uniformBox {d : ℕ} (a b : ℝ) :
    MeasurableSet (uniformBox (d := d) a b) :=
  (isClosed_uniformBox a b).measurableSet

/-- Nonemptiness characterization for `euclideanBox a b`. -/
theorem nonempty_euclideanBox_iff {d : ℕ} (a b : Fin d → ℝ) :
    (euclideanBox a b).Nonempty ↔ ∀ i, a i ≤ b i := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact (hx i).1.trans (hx i).2
  · intro hab
    exact ⟨WithLp.toLp 2 a, fun i ↦ ⟨le_rfl, hab i⟩⟩

/-- A `uniformBox a b` is nonempty whenever `a ≤ b`. -/
theorem nonempty_uniformBox_of_le {d : ℕ} {a b : ℝ} (h : a ≤ b) :
    (uniformBox (d := d) a b).Nonempty :=
  (nonempty_euclideanBox_iff (fun _ ↦ a) (fun _ ↦ b)).mpr fun _ ↦ h

/-- Nonemptiness characterization for `uniformBox` in positive dimension `d`. -/
theorem nonempty_uniformBox_iff {d : ℕ} [NeZero d] (a b : ℝ) :
    (uniformBox (d := d) a b).Nonempty ↔ a ≤ b := by
  rw [uniformBox_def, nonempty_euclideanBox_iff]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- Exact Lebesgue volume of `euclideanBox a b` in `EuclideanSpace ℝ (Fin d)`. -/
theorem volume_euclideanBox {d : ℕ} (a b : Fin d → ℝ) :
    volume (euclideanBox a b) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' euclideanBox a b = Set.Icc a b := by
    ext y
    simp [mem_euclideanBox_iff, Set.mem_Icc, Pi.le_def, forall_and]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_euclideanBox a b).nullMeasurableSet, hpre, Real.volume_Icc_pi]

/-- A nondegenerate coordinate box `∀ i, a i < b i` has strictly positive Lebesgue volume. -/
theorem volume_pos_euclideanBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    0 < volume (euclideanBox a b) := by
  rw [volume_euclideanBox, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab i))).ne'

/-- A nondegenerate uniform cube `a < b` has strictly positive Lebesgue volume. -/
theorem volume_pos_uniformBox {d : ℕ} {a b : ℝ} (hab : a < b) :
    0 < volume (uniformBox (d := d) a b) :=
  volume_pos_euclideanBox fun _ ↦ hab

end Boxes

/-! ### Truncated multivariate normal distribution -/

section TruncMultiNormal

/-- Multivariate normal distribution `N(μ, S)` truncated to the closed box `euclideanBox a b`. -/
noncomputable def truncMultiNormal {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.cond (ProbabilityTheory.multivariateGaussian μ S) (euclideanBox a b)

/-- Definitional formula for `truncMultiNormal`. -/
theorem truncMultiNormal_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) :
    truncMultiNormal μ S a b =
      ProbabilityTheory.cond (ProbabilityTheory.multivariateGaussian μ S) (euclideanBox a b) :=
  rfl

/-- Conditional probability evaluation formula for `truncMultiNormal`. -/
theorem truncMultiNormal_apply {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    truncMultiNormal μ S a b s =
      (ProbabilityTheory.multivariateGaussian μ S (euclideanBox a b))⁻¹ *
        ProbabilityTheory.multivariateGaussian μ S (euclideanBox a b ∩ s) :=
  ProbabilityTheory.cond_apply (measurableSet_euclideanBox a b) _ s

/-- `truncMultiNormal` is always a zero or probability measure (hence a finite measure). -/
instance isZeroOrProbabilityMeasure_truncMultiNormal {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) :
    IsZeroOrProbabilityMeasure (truncMultiNormal μ S a b) := by
  rw [truncMultiNormal_def]
  infer_instance

/-- A nondegenerate multivariate Gaussian assigns strictly positive mass to every nondegenerate
closed box `euclideanBox a b`. -/
theorem multivariateGaussian_euclideanBox_pos {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) :
    0 < ProbabilityTheory.multivariateGaussian μ S (euclideanBox a b) := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ,
    withDensity_apply _ (measurableSet_euclideanBox a b),
    setLIntegral_pos_iff (TauCeti.Probability.measurable_multivariateGaussianPDF μ S)]
  have hsupp : Function.support (TauCeti.Probability.multivariateGaussianPDF μ S) = Set.univ := by
    ext x
    simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq]
    exact (TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos μ x).ne'
  rw [hsupp, Set.univ_inter]
  exact volume_pos_euclideanBox hab

/-- When `S` is positive definite and `∀ i, a i < b i`, `truncMultiNormal μ S a b` is a
probability measure. -/
theorem isProbabilityMeasure_truncMultiNormal {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) :
    IsProbabilityMeasure (truncMultiNormal μ S a b) :=
  ProbabilityTheory.cond_isProbabilityMeasure
    (multivariateGaussian_euclideanBox_pos μ hS hab).ne'

/-- `truncMultiNormal μ S a b` is almost surely supported on `euclideanBox a b`. -/
theorem truncMultiNormal_ae_mem_box {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ) :
    ∀ᵐ ξ ∂(truncMultiNormal μ S a b), ξ ∈ euclideanBox a b :=
  ProbabilityTheory.ae_cond_mem (measurableSet_euclideanBox a b)

/-- A nondegenerate `truncMultiNormal` measure is absolutely continuous with respect to Lebesgue
volume. -/
theorem truncMultiNormal_absolutelyContinuous {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (a b : Fin d → ℝ) :
    truncMultiNormal μ S a b ≪ volume := by
  refine ProbabilityTheory.cond_absolutelyContinuous.trans ?_
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ]
  exact withDensity_absolutelyContinuous _ _

/-- Any function continuous on `euclideanBox a b` belongs to `L^k` for `truncMultiNormal μ S a b`
and every `k : ℝ≥0∞`. -/
theorem memLp_truncMultiNormal_of_continuousOn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ)
    {p : EuclideanSpace ℝ (Fin d) → E} (hp : ContinuousOn p (euclideanBox a b)) (k : ℝ≥0∞) :
    MemLp p k (truncMultiNormal μ S a b) := by
  have haesm : AEStronglyMeasurable p (truncMultiNormal μ S a b) := by
    rw [truncMultiNormal_def, ProbabilityTheory.cond]
    exact (hp.aestronglyMeasurable (measurableSet_euclideanBox a b)).smul_measure _
  obtain ⟨C, hC⟩ := ((isCompact_euclideanBox a b).image_of_continuousOn hp.norm).bddAbove
  refine MemLp.of_bound haesm C ?_
  filter_upwards [truncMultiNormal_ae_mem_box μ S a b] with ξ hξ
  exact hC ⟨ξ, hξ, rfl⟩

/-- Any globally continuous function belongs to `L^k` for `truncMultiNormal μ S a b` and every
`k : ℝ≥0∞`. -/
theorem memLp_truncMultiNormal {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ)
    {p : EuclideanSpace ℝ (Fin d) → E} (hp : Continuous p) (k : ℝ≥0∞) :
    MemLp p k (truncMultiNormal μ S a b) :=
  memLp_truncMultiNormal_of_continuousOn μ S a b hp.continuousOn k

/-- Any function continuous on `euclideanBox a b` is Bochner integrable under
`truncMultiNormal μ S a b`. -/
theorem integrable_truncMultiNormal_of_continuousOn {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ)
    {p : EuclideanSpace ℝ (Fin d) → E} (hp : ContinuousOn p (euclideanBox a b)) :
    Integrable p (truncMultiNormal μ S a b) :=
  memLp_one_iff_integrable.mp (memLp_truncMultiNormal_of_continuousOn μ S a b hp 1)

/-- Any globally continuous function is Bochner integrable under `truncMultiNormal μ S a b`. -/
theorem integrable_truncMultiNormal {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d → ℝ)
    {p : EuclideanSpace ℝ (Fin d) → E} (hp : Continuous p) :
    Integrable p (truncMultiNormal μ S a b) :=
  integrable_truncMultiNormal_of_continuousOn μ S a b hp.continuousOn

end TruncMultiNormal

/-! ### Finite mixtures of truncated multivariate normals -/

section TruncNormalMixture

/-- Finite mixture of truncated multivariate normal distributions with simplex weights `w`. -/
noncomputable def truncNormalMixture {κ : Type*} [Fintype κ] {d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ (Fin d))
    (S : κ → Matrix (Fin d) (Fin d) ℝ) (a b : κ → Fin d → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.Probability.finiteMixtureMeasure w fun k ↦ truncMultiNormal (μ k) (S k) (a k) (b k)

/-- Definitional formula for `truncNormalMixture`. -/
theorem truncNormalMixture_def {κ : Type*} [Fintype κ] {d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ (Fin d))
    (S : κ → Matrix (Fin d) (Fin d) ℝ) (a b : κ → Fin d → ℝ) :
    truncNormalMixture w μ S a b =
      TauCeti.Probability.finiteMixtureMeasure w
        (fun k ↦ truncMultiNormal (μ k) (S k) (a k) (b k)) :=
  rfl

/-- Expansion of `truncNormalMixture` as a weighted finite sum of component measures. -/
theorem truncNormalMixture_eq_sum {κ : Type*} [Fintype κ] {d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ (Fin d))
    (S : κ → Matrix (Fin d) (Fin d) ℝ) (a b : κ → Fin d → ℝ) :
    truncNormalMixture w μ S a b =
      ∑ k : κ, (w.weights k : ℝ≥0∞) • truncMultiNormal (μ k) (S k) (a k) (b k) :=
  TauCeti.Probability.finiteMixtureMeasure_def w _

/-- Every `truncNormalMixture` is a finite measure. -/
instance isFiniteMeasure_truncNormalMixture {κ : Type*} [Fintype κ] {d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ (Fin d))
    (S : κ → Matrix (Fin d) (Fin d) ℝ) (a b : κ → Fin d → ℝ) :
    IsFiniteMeasure (truncNormalMixture w μ S a b) := by
  refine ⟨?_⟩
  rw [truncNormalMixture_eq_sum, _root_.sum_apply]
  refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

/-- A `truncNormalMixture` is a probability measure whenever every positive-weight component has
a positive-definite covariance and a nondegenerate box `∀ i, a k i < b k i`. -/
theorem isProbabilityMeasure_truncNormalMixture {κ : Type*} [Fintype κ] {d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ (Fin d))
    (S : κ → Matrix (Fin d) (Fin d) ℝ) (a b : κ → Fin d → ℝ)
    (hpos : ∀ k, 0 < w.weights k → (S k).PosDef ∧ ∀ i, a k i < b k i) :
    IsProbabilityMeasure (truncNormalMixture w μ S a b) := by
  constructor
  rw [truncNormalMixture_eq_sum, _root_.sum_apply]
  have hterm : ∀ k : κ,
      ((w.weights k : ℝ≥0∞) • truncMultiNormal (μ k) (S k) (a k) (b k)) Set.univ =
        (w.weights k : ℝ≥0∞) := by
    intro k
    rw [_root_.smul_apply, smul_eq_mul]
    by_cases hk : w.weights k = 0
    · simp [hk]
    · have hkpos := pos_iff_ne_zero.mpr hk
      have hprob := isProbabilityMeasure_truncMultiNormal (μ k) (hpos k hkpos).1 (hpos k hkpos).2
      rw [hprob.measure_univ, mul_one]
  simp_rw [hterm]
  exact_mod_cast w.total_of_fintype

/-- The finite union of component boxes is compact. -/
theorem isCompact_iUnion_euclideanBox {κ : Type*} [Finite κ] {d : ℕ} (a b : κ → Fin d → ℝ) :
    IsCompact (⋃ k : κ, euclideanBox (a k) (b k)) :=
  isCompact_iUnion fun k ↦ isCompact_euclideanBox (a k) (b k)

/-- The finite union of component boxes is Borel measurable. -/
theorem measurableSet_iUnion_euclideanBox {κ : Type*} [Countable κ] {d : ℕ}
    (a b : κ → Fin d → ℝ) :
    MeasurableSet (⋃ k : κ, euclideanBox (a k) (b k)) :=
  MeasurableSet.iUnion fun k ↦ measurableSet_euclideanBox (a k) (b k)

/-- Every `truncNormalMixture` is almost surely supported on the finite union of its component
boxes `⋃ k, euclideanBox (a k) (b k)`. -/
theorem ae_mem_iUnion_euclideanBox_truncNormalMixture {κ : Type*} [Fintype κ] {d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ (Fin d))
    (S : κ → Matrix (Fin d) (Fin d) ℝ) (a b : κ → Fin d → ℝ) :
    ∀ᵐ ξ ∂(truncNormalMixture w μ S a b), ξ ∈ ⋃ k : κ, euclideanBox (a k) (b k) := by
  rw [ae_iff, truncNormalMixture_eq_sum, _root_.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul]
  have hcomp : truncMultiNormal (μ k) (S k) (a k) (b k)
      {ξ | ξ ∉ ⋃ j : κ, euclideanBox (a j) (b j)} = 0 :=
    measure_mono_null (t := {ξ | ξ ∉ euclideanBox (a k) (b k)})
      (fun ξ hξ hk ↦ hξ (Set.mem_iUnion.mpr ⟨k, hk⟩))
      (ae_iff.mp (truncMultiNormal_ae_mem_box (μ k) (S k) (a k) (b k)))
  rw [hcomp, mul_zero]

/-- Any function continuous on each positive-weight component box belongs to `L^q` under
`truncNormalMixture`. -/
theorem memLp_truncNormalMixture_of_continuousOn {κ : Type*} [Fintype κ] {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] (w : Convexity.StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ (Fin d))
    (S : κ → Matrix (Fin d) (Fin d) ℝ) (a b : κ → Fin d → ℝ)
    {p : EuclideanSpace ℝ (Fin d) → E}
    (hp : ∀ k, 0 < w.weights k → ContinuousOn p (euclideanBox (a k) (b k))) (q : ℝ≥0∞) :
    MemLp p q (truncNormalMixture w μ S a b) := by
  rw [truncNormalMixture_def]
  exact TauCeti.Probability.memLp_finiteMixtureMeasure fun k hk ↦
    memLp_truncMultiNormal_of_continuousOn (μ k) (S k) (a k) (b k) (hp k hk) q

/-- Any globally continuous function belongs to `L^q` under `truncNormalMixture` for every
`q : ℝ≥0∞`. -/
theorem memLp_truncNormalMixture_of_continuous {κ : Type*} [Fintype κ] {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] (w : Convexity.StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ (Fin d))
    (S : κ → Matrix (Fin d) (Fin d) ℝ) (a b : κ → Fin d → ℝ)
    {p : EuclideanSpace ℝ (Fin d) → E} (hp : Continuous p) (q : ℝ≥0∞) :
    MemLp p q (truncNormalMixture w μ S a b) :=
  memLp_truncNormalMixture_of_continuousOn w μ S a b (fun _ _ ↦ hp.continuousOn) q

/-- Any function continuous on each positive-weight component box is Bochner integrable under
`truncNormalMixture`. -/
theorem integrable_truncNormalMixture_of_continuousOn {κ : Type*} [Fintype κ] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] (w : Convexity.StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ (Fin d)) (S : κ → Matrix (Fin d) (Fin d) ℝ)
    (a b : κ → Fin d → ℝ) {p : EuclideanSpace ℝ (Fin d) → E}
    (hp : ∀ k, 0 < w.weights k → ContinuousOn p (euclideanBox (a k) (b k))) :
    Integrable p (truncNormalMixture w μ S a b) :=
  memLp_one_iff_integrable.mp (memLp_truncNormalMixture_of_continuousOn w μ S a b hp 1)

/-- Any globally continuous function is Bochner integrable under `truncNormalMixture`. -/
theorem integrable_truncNormalMixture_of_continuous {κ : Type*} [Fintype κ] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] (w : Convexity.StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ (Fin d)) (S : κ → Matrix (Fin d) (Fin d) ℝ)
    (a b : κ → Fin d → ℝ) {p : EuclideanSpace ℝ (Fin d) → E} (hp : Continuous p) :
    Integrable p (truncNormalMixture w μ S a b) :=
  integrable_truncNormalMixture_of_continuousOn w μ S a b (fun _ _ ↦ hp.continuousOn)

/-- When every positive-weight component covariance is positive definite, `truncNormalMixture` is
absolutely continuous with respect to Lebesgue volume. -/
theorem truncNormalMixture_absolutelyContinuous {κ : Type*} [Fintype κ] {d : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 κ) (μ : κ → EuclideanSpace ℝ (Fin d))
    (S : κ → Matrix (Fin d) (Fin d) ℝ) (a b : κ → Fin d → ℝ)
    (hS : ∀ k, 0 < w.weights k → (S k).PosDef) :
    truncNormalMixture w μ S a b ≪ volume := by
  intro s hs
  rw [truncNormalMixture_eq_sum, _root_.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [_root_.smul_apply, smul_eq_mul]
  by_cases hk : w.weights k = 0
  · simp [hk]
  · have h0 : truncMultiNormal (μ k) (S k) (a k) (b k) s = 0 :=
      (truncMultiNormal_absolutelyContinuous (μ k) (hS k (pos_iff_ne_zero.mpr hk)) (a k) (b k)) hs
    rw [h0, mul_zero]

/-- Integrability under `truncNormalMixture` is integrability under every positive-weight
component. -/
theorem integrable_truncNormalMixture_iff {κ : Type*} [Fintype κ] {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {w : Convexity.StdSimplex ℝ≥0 κ} {μ : κ → EuclideanSpace ℝ (Fin d)}
    {S : κ → Matrix (Fin d) (Fin d) ℝ} {a b : κ → Fin d → ℝ}
    {p : EuclideanSpace ℝ (Fin d) → E} :
    Integrable p (truncNormalMixture w μ S a b) ↔
      ∀ k, 0 < w.weights k → Integrable p (truncMultiNormal (μ k) (S k) (a k) (b k)) :=
  TauCeti.Probability.integrable_finiteMixtureMeasure_iff

/-- The expectation under `truncNormalMixture` equals the weighted sum of component expectations. -/
theorem integral_truncNormalMixture {κ : Type*} [Fintype κ] {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (w : Convexity.StdSimplex ℝ≥0 κ)
    (μ : κ → EuclideanSpace ℝ (Fin d)) (S : κ → Matrix (Fin d) (Fin d) ℝ)
    (a b : κ → Fin d → ℝ) {p : EuclideanSpace ℝ (Fin d) → E}
    (hp : Integrable p (truncNormalMixture w μ S a b)) :
    ∫ ξ, p ξ ∂(truncNormalMixture w μ S a b) =
      ∑ k : κ, (w.weights k : ℝ) • ∫ ξ, p ξ ∂(truncMultiNormal (μ k) (S k) (a k) (b k)) := by
  rw [truncNormalMixture_def] at hp ⊢
  exact TauCeti.Probability.integral_finiteMixtureMeasure hp

end TruncNormalMixture

/-! ### Shared weights and quadratic-form helper -/

/-- Equal two-component simplex weights `(1/2, 1/2)`. -/
noncomputable def halfTwoSimplex : Convexity.StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0)
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_two]
    norm_num

/-- Each component of `halfTwoSimplex` has weight `1 / 2`. -/
@[simp]
theorem halfTwoSimplex_weights (k : Fin 2) : halfTwoSimplex.weights k = (1 / 2 : ℝ≥0) := rfl

private lemma sum_sq_pos_of_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < ∑ i : Fin d, x i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-! ### Benchmark 1: Synthetic Function (§5.1) -/

section SyntheticBenchmark

/-- Design space `[-1, 1]^2` for the synthetic chance-constrained benchmark. -/
def synDesignBox : Set (EuclideanSpace ℝ (Fin 2)) := uniformBox (-1) 1

/-- Definitional formula for `synDesignBox`. -/
theorem synDesignBox_def : synDesignBox = uniformBox (-1) 1 := rfl

/-- Membership characterization for `synDesignBox`. -/
@[simp, grind =]
theorem mem_synDesignBox_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ synDesignBox ↔ ∀ i, -1 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- First component mean `(0.1, -0.1)` of the synthetic uncertainty mixture. -/
noncomputable def synMean₁ : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 10, -(1 / 10)]

/-- Second component mean `(-0.1, 0.1)` of the synthetic uncertainty mixture. -/
noncomputable def synMean₂ : EuclideanSpace ℝ (Fin 2) := -synMean₁

/-- Component mean family for the synthetic uncertainty mixture. -/
noncomputable def synMeans : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![synMean₁, synMean₂]

@[simp] theorem synMean₁_zero : synMean₁ 0 = (1 / 10 : ℝ) := rfl
@[simp] theorem synMean₁_one : synMean₁ 1 = -(1 / 10 : ℝ) := rfl
@[simp] theorem synMean₂_apply (i : Fin 2) : synMean₂ i = -synMean₁ i := rfl
@[simp] theorem synMeans_zero : synMeans 0 = synMean₁ := rfl
@[simp] theorem synMeans_one : synMeans 1 = synMean₂ := rfl

/-- Base correlation matrix `[[1, -0.75], [-0.75, 1]]` for the synthetic benchmark. -/
noncomputable def synCorrMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else -(3 / 4 : ℝ)

/-- Covariance matrix `10^{-2} * [[1, -0.75], [-0.75, 1]]` for the synthetic benchmark. -/
noncomputable def synCov : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • synCorrMatrix

/-- Component covariance family for the synthetic uncertainty mixture. -/
noncomputable def synCovs : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ synCov

/-- Definitional formula for `synCov`. -/
theorem synCov_def : synCov = (1 / 100 : ℝ) • synCorrMatrix := rfl

@[simp] theorem synCovs_apply (k : Fin 2) : synCovs k = synCov := rfl

/-- Lower box bound `[-0.2, -0.4]` of the first synthetic component. -/
noncomputable def synLower₁ : Fin 2 → ℝ := ![-(1 / 5), -(2 / 5)]

/-- Upper box bound `[0.4, 0.2]` of the first synthetic component. -/
noncomputable def synUpper₁ : Fin 2 → ℝ := ![2 / 5, 1 / 5]

/-- Lower box bound `[-0.4, -0.2]` of the second synthetic component. -/
noncomputable def synLower₂ : Fin 2 → ℝ := ![-(2 / 5), -(1 / 5)]

/-- Upper box bound `[0.2, 0.4]` of the second synthetic component. -/
noncomputable def synUpper₂ : Fin 2 → ℝ := ![1 / 5, 2 / 5]

/-- Component lower-bound family for the synthetic uncertainty mixture. -/
noncomputable def synLowers : Fin 2 → Fin 2 → ℝ := ![synLower₁, synLower₂]

/-- Component upper-bound family for the synthetic uncertainty mixture. -/
noncomputable def synUppers : Fin 2 → Fin 2 → ℝ := ![synUpper₁, synUpper₂]

@[simp] theorem synLower₁_zero : synLower₁ 0 = -(1 / 5 : ℝ) := rfl
@[simp] theorem synLower₁_one : synLower₁ 1 = -(2 / 5 : ℝ) := rfl
@[simp] theorem synUpper₁_zero : synUpper₁ 0 = (2 / 5 : ℝ) := rfl
@[simp] theorem synUpper₁_one : synUpper₁ 1 = (1 / 5 : ℝ) := rfl
@[simp] theorem synLower₂_zero : synLower₂ 0 = -(2 / 5 : ℝ) := rfl
@[simp] theorem synLower₂_one : synLower₂ 1 = -(1 / 5 : ℝ) := rfl
@[simp] theorem synUpper₂_zero : synUpper₂ 0 = (1 / 5 : ℝ) := rfl
@[simp] theorem synUpper₂_one : synUpper₂ 1 = (2 / 5 : ℝ) := rfl
@[simp] theorem synLowers_zero : synLowers 0 = synLower₁ := rfl
@[simp] theorem synLowers_one : synLowers 1 = synLower₂ := rfl
@[simp] theorem synUppers_zero : synUppers 0 = synUpper₁ := rfl
@[simp] theorem synUppers_one : synUppers 1 = synUpper₂ := rfl

/-- Two-component truncated Gaussian mixture modeling uncertainty in the synthetic benchmark. -/
noncomputable def synUncertaintyMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  truncNormalMixture halfTwoSimplex synMeans synCovs synLowers synUppers

/-- Definitional formula for `synUncertaintyMeasure`. -/
theorem synUncertaintyMeasure_def :
    synUncertaintyMeasure =
      truncNormalMixture halfTwoSimplex synMeans synCovs synLowers synUppers := rfl

/-- Positive definiteness of the synthetic correlation matrix `synCorrMatrix`. -/
theorem posDef_synCorrMatrix : synCorrMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [synCorrMatrix]
  · have hquad : star x ⬝ᵥ (synCorrMatrix *ᵥ x) =
        (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) + (3 / 4 : ℝ) * (x 0 - x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, synCorrMatrix,
        Matrix.of_apply]
      norm_num
      ring
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      simpa only [Fin.sum_univ_two] using sum_sq_pos_of_ne_zero hx
    rw [hquad]
    have hsq : 0 ≤ (3 / 4 : ℝ) * (x 0 - x 1) ^ 2 := by positivity
    linarith

/-- The synthetic covariance matrix `synCov` is positive definite. -/
theorem posDef_synCov : synCov.PosDef :=
  posDef_synCorrMatrix.smul (by norm_num)

/-- Off-diagonal entry `synCov 0 1` is nonzero, witnessing correlated uncertainty components. -/
theorem synCov_offDiag_ne_zero : synCov 0 1 ≠ 0 := by
  simp [synCov, synCorrMatrix]

/-- Every component box of the synthetic uncertainty mixture is strictly nondegenerate. -/
theorem synLower_lt_synUpper : ∀ k : Fin 2, ∀ i : Fin 2, synLowers k i < synUppers k i := by
  intro k i
  fin_cases k <;> fin_cases i <;>
    simp [synLowers, synUppers, synLower₁, synUpper₁, synLower₂, synUpper₂] <;> norm_num

/-- The synthetic uncertainty distribution `synUncertaintyMeasure` is a probability measure. -/
theorem isProbabilityMeasure_synUncertaintyMeasure :
    IsProbabilityMeasure synUncertaintyMeasure :=
  isProbabilityMeasure_truncNormalMixture halfTwoSimplex synMeans synCovs synLowers synUppers
    fun k _ ↦ ⟨posDef_synCov, synLower_lt_synUpper k⟩

/-- The synthetic design box `synDesignBox` is compact and nonempty. -/
theorem isCompact_synDesignBox_and_nonempty :
    IsCompact synDesignBox ∧ synDesignBox.Nonempty :=
  ⟨isCompact_uniformBox (-1) 1, nonempty_uniformBox_of_le (by norm_num)⟩

end SyntheticBenchmark

/-! ### Benchmark 2: Mach–Zehnder Interferometer (Appendix B) -/

section MZIBenchmark

/-- Design space `[100, 300]^3` for the Mach–Zehnder interferometer benchmark. -/
def mziDesignBox : Set (EuclideanSpace ℝ (Fin 3)) := uniformBox 100 300

/-- Definitional formula for `mziDesignBox`. -/
theorem mziDesignBox_def : mziDesignBox = uniformBox 100 300 := rfl

/-- Membership characterization for `mziDesignBox`. -/
@[simp, grind =]
theorem mem_mziDesignBox_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ mziDesignBox ↔ ∀ i, 100 ≤ x i ∧ x i ≤ 300 := Iff.rfl

/-- First component mean `(3, 3, 3)` of the MZI uncertainty mixture. -/
noncomputable def mziMean₁ : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun _ ↦ (3 : ℝ)

/-- Second component mean `(-3, -3, -3)` of the MZI uncertainty mixture. -/
noncomputable def mziMean₂ : EuclideanSpace ℝ (Fin 3) := -mziMean₁

/-- Component mean family for the MZI uncertainty mixture. -/
noncomputable def mziMeans : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![mziMean₁, mziMean₂]

@[simp] theorem mziMean₁_apply (i : Fin 3) : mziMean₁ i = (3 : ℝ) := rfl
@[simp] theorem mziMean₂_apply (i : Fin 3) : mziMean₂ i = (-3 : ℝ) := rfl
@[simp] theorem mziMeans_zero : mziMeans 0 = mziMean₁ := rfl
@[simp] theorem mziMeans_one : mziMeans 1 = mziMean₂ := rfl

/-- Base correlation matrix for the 3D MZI uncertainty model. -/
noncomputable def mziCorrMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (1 / 10 : ℝ)
    else (2 / 5 : ℝ)

/-- Covariance matrix `3^2 * mziCorrMatrix` for the MZI uncertainty model. -/
noncomputable def mziCov : Matrix (Fin 3) (Fin 3) ℝ := (9 : ℝ) • mziCorrMatrix

/-- Component covariance family for the MZI uncertainty mixture. -/
noncomputable def mziCovs : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ mziCov

/-- Definitional formula for `mziCov`. -/
theorem mziCov_def : mziCov = (9 : ℝ) • mziCorrMatrix := rfl

@[simp] theorem mziCovs_apply (k : Fin 2) : mziCovs k = mziCov := rfl

/-- Lower box bound `(-6, -6, -6)` of the first MZI component. -/
def mziLower₁ : Fin 3 → ℝ := fun _ ↦ -6

/-- Upper box bound `(12, 12, 12)` of the first MZI component. -/
def mziUpper₁ : Fin 3 → ℝ := fun _ ↦ 12

/-- Lower box bound `(-12, -12, -12)` of the second MZI component. -/
def mziLower₂ : Fin 3 → ℝ := fun _ ↦ -12

/-- Upper box bound `(6, 6, 6)` of the second MZI component. -/
def mziUpper₂ : Fin 3 → ℝ := fun _ ↦ 6

/-- Component lower-bound family for the MZI uncertainty mixture. -/
def mziLowers : Fin 2 → Fin 3 → ℝ := ![mziLower₁, mziLower₂]

/-- Component upper-bound family for the MZI uncertainty mixture. -/
def mziUppers : Fin 2 → Fin 3 → ℝ := ![mziUpper₁, mziUpper₂]

@[simp] theorem mziLower₁_apply (i : Fin 3) : mziLower₁ i = -6 := rfl
@[simp] theorem mziUpper₁_apply (i : Fin 3) : mziUpper₁ i = 12 := rfl
@[simp] theorem mziLower₂_apply (i : Fin 3) : mziLower₂ i = -12 := rfl
@[simp] theorem mziUpper₂_apply (i : Fin 3) : mziUpper₂ i = 6 := rfl
@[simp] theorem mziLowers_zero : mziLowers 0 = mziLower₁ := rfl
@[simp] theorem mziLowers_one : mziLowers 1 = mziLower₂ := rfl
@[simp] theorem mziUppers_zero : mziUppers 0 = mziUpper₁ := rfl
@[simp] theorem mziUppers_one : mziUppers 1 = mziUpper₂ := rfl

/-- Two-component truncated Gaussian mixture modeling uncertainty in the MZI benchmark. -/
noncomputable def mziUncertaintyMeasure : Measure (EuclideanSpace ℝ (Fin 3)) :=
  truncNormalMixture halfTwoSimplex mziMeans mziCovs mziLowers mziUppers

/-- Definitional formula for `mziUncertaintyMeasure`. -/
theorem mziUncertaintyMeasure_def :
    mziUncertaintyMeasure =
      truncNormalMixture halfTwoSimplex mziMeans mziCovs mziLowers mziUppers := rfl

/-- Positive definiteness of the 3×3 MZI correlation matrix `mziCorrMatrix`. -/
theorem posDef_mziCorrMatrix : mziCorrMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [mziCorrMatrix]
  · have hquad : star x ⬝ᵥ (mziCorrMatrix *ᵥ x) =
        (1 / 5 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
          (4 / 5 : ℝ) * (x 0 + 1 / 2 * x 1 + 1 / 8 * x 2) ^ 2 +
          (3 / 5 : ℝ) * (x 1 + 7 / 12 * x 2) ^ 2 +
          (7 / 12 : ℝ) * x 2 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, mziCorrMatrix,
        Matrix.of_apply]
      norm_num
      ring
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simpa only [Fin.sum_univ_three] using sum_sq_pos_of_ne_zero hx
    rw [hquad]
    have hsq : 0 ≤ (4 / 5 : ℝ) * (x 0 + 1 / 2 * x 1 + 1 / 8 * x 2) ^ 2 +
        (3 / 5 : ℝ) * (x 1 + 7 / 12 * x 2) ^ 2 + (7 / 12 : ℝ) * x 2 ^ 2 := by positivity
    linarith

/-- The MZI covariance matrix `mziCov` is positive definite. -/
theorem posDef_mziCov : mziCov.PosDef :=
  posDef_mziCorrMatrix.smul (by norm_num)

/-- Off-diagonal entries of `mziCov` are nonzero, witnessing correlated MZI variations. -/
theorem mziCov_offDiag_ne_zero : mziCov 0 1 ≠ 0 ∧ mziCov 0 2 ≠ 0 ∧ mziCov 1 2 ≠ 0 := by
  simp [mziCov, mziCorrMatrix]

/-- Every component box of the MZI uncertainty mixture is strictly nondegenerate. -/
theorem mziLower_lt_mziUpper : ∀ k : Fin 2, ∀ i : Fin 3, mziLowers k i < mziUppers k i := by
  intro k i
  fin_cases k <;> simp [mziLowers, mziUppers, mziLower₁, mziUpper₁, mziLower₂, mziUpper₂] <;>
    norm_num

/-- The MZI uncertainty distribution `mziUncertaintyMeasure` is a probability measure. -/
theorem isProbabilityMeasure_mziUncertaintyMeasure :
    IsProbabilityMeasure mziUncertaintyMeasure :=
  isProbabilityMeasure_truncNormalMixture halfTwoSimplex mziMeans mziCovs mziLowers mziUppers
    fun k _ ↦ ⟨posDef_mziCov, mziLower_lt_mziUpper k⟩

/-- The MZI design box `mziDesignBox` is compact and nonempty. -/
theorem isCompact_mziDesignBox_and_nonempty :
    IsCompact mziDesignBox ∧ mziDesignBox.Nonempty :=
  ⟨isCompact_uniformBox 100 300, nonempty_uniformBox_of_le (by norm_num)⟩

end MZIBenchmark

/-! ### Benchmark 3: Microring Add–Drop Filter (Appendix B) -/

section MicroringBenchmark

/-- Design space `[0.3, 0.6]^4` for the microring add–drop filter benchmark. -/
noncomputable def ringDesignBox : Set (EuclideanSpace ℝ (Fin 4)) :=
  uniformBox (3 / 10) (3 / 5)

/-- Definitional formula for `ringDesignBox`. -/
theorem ringDesignBox_def : ringDesignBox = uniformBox (3 / 10) (3 / 5) := rfl

/-- Membership characterization for `ringDesignBox`. -/
@[simp, grind =]
theorem mem_ringDesignBox_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ ringDesignBox ↔ ∀ i, (3 / 10 : ℝ) ≤ x i ∧ x i ≤ (3 / 5 : ℝ) := Iff.rfl

/-- First component mean `(0.03, 0.03, 0.03, 0.03)` of the microring uncertainty mixture. -/
noncomputable def ringMean₁ : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun _ ↦ (3 / 100 : ℝ)

/-- Second component mean `(-0.03, -0.03, -0.03, -0.03)` of the microring uncertainty mixture. -/
noncomputable def ringMean₂ : EuclideanSpace ℝ (Fin 4) := -ringMean₁

/-- Component mean family for the microring uncertainty mixture. -/
noncomputable def ringMeans : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![ringMean₁, ringMean₂]

@[simp] theorem ringMean₁_apply (i : Fin 4) : ringMean₁ i = (3 / 100 : ℝ) := rfl
@[simp] theorem ringMean₂_apply (i : Fin 4) : ringMean₂ i = -(3 / 100 : ℝ) := rfl
@[simp] theorem ringMeans_zero : ringMeans 0 = ringMean₁ := rfl
@[simp] theorem ringMeans_one : ringMeans 1 = ringMean₂ := rfl

/-- Circulant base correlation matrix for the 4D microring uncertainty model. -/
noncomputable def ringCorrMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i.val % 2 = j.val % 2 then (1 / 10 : ℝ)
    else (2 / 5 : ℝ)

/-- Covariance matrix `0.03^2 * ringCorrMatrix` for the microring uncertainty model. -/
noncomputable def ringCov : Matrix (Fin 4) (Fin 4) ℝ :=
  ((3 / 100 : ℝ) ^ 2) • ringCorrMatrix

/-- Component covariance family for the microring uncertainty mixture. -/
noncomputable def ringCovs : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ ringCov

/-- Definitional formula for `ringCov`. -/
theorem ringCov_def : ringCov = ((3 / 100 : ℝ) ^ 2) • ringCorrMatrix := rfl

@[simp] theorem ringCovs_apply (k : Fin 2) : ringCovs k = ringCov := rfl

/-- Lower box bound `(-0.06, -0.06, -0.06, -0.06)` of the first microring component. -/
noncomputable def ringLower₁ : Fin 4 → ℝ := fun _ ↦ -(3 / 50)

/-- Upper box bound `(0.12, 0.12, 0.12, 0.12)` of the first microring component. -/
noncomputable def ringUpper₁ : Fin 4 → ℝ := fun _ ↦ 3 / 25

/-- Lower box bound `(-0.12, -0.12, -0.12, -0.12)` of the second microring component. -/
noncomputable def ringLower₂ : Fin 4 → ℝ := fun _ ↦ -(3 / 25)

/-- Upper box bound `(0.06, 0.06, 0.06, 0.06)` of the second microring component. -/
noncomputable def ringUpper₂ : Fin 4 → ℝ := fun _ ↦ 3 / 50

/-- Component lower-bound family for the microring uncertainty mixture. -/
noncomputable def ringLowers : Fin 2 → Fin 4 → ℝ := ![ringLower₁, ringLower₂]

/-- Component upper-bound family for the microring uncertainty mixture. -/
noncomputable def ringUppers : Fin 2 → Fin 4 → ℝ := ![ringUpper₁, ringUpper₂]

@[simp] theorem ringLower₁_apply (i : Fin 4) : ringLower₁ i = -(3 / 50 : ℝ) := rfl
@[simp] theorem ringUpper₁_apply (i : Fin 4) : ringUpper₁ i = (3 / 25 : ℝ) := rfl
@[simp] theorem ringLower₂_apply (i : Fin 4) : ringLower₂ i = -(3 / 25 : ℝ) := rfl
@[simp] theorem ringUpper₂_apply (i : Fin 4) : ringUpper₂ i = (3 / 50 : ℝ) := rfl
@[simp] theorem ringLowers_zero : ringLowers 0 = ringLower₁ := rfl
@[simp] theorem ringLowers_one : ringLowers 1 = ringLower₂ := rfl
@[simp] theorem ringUppers_zero : ringUppers 0 = ringUpper₁ := rfl
@[simp] theorem ringUppers_one : ringUppers 1 = ringUpper₂ := rfl

/-- Two-component truncated Gaussian mixture modeling uncertainty in the microring benchmark. -/
noncomputable def ringUncertaintyMeasure : Measure (EuclideanSpace ℝ (Fin 4)) :=
  truncNormalMixture halfTwoSimplex ringMeans ringCovs ringLowers ringUppers

/-- Definitional formula for `ringUncertaintyMeasure`. -/
theorem ringUncertaintyMeasure_def :
    ringUncertaintyMeasure =
      truncNormalMixture halfTwoSimplex ringMeans ringCovs ringLowers ringUppers := rfl

/-- Positive definiteness of the 4×4 circulant microring correlation matrix `ringCorrMatrix`. -/
theorem posDef_ringCorrMatrix : ringCorrMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ringCorrMatrix]
  · have hquad : star x ⬝ᵥ (ringCorrMatrix *ᵥ x) =
        (3 / 10 : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) +
          (2 / 5 : ℝ) * (x 0 + x 1 + x 2 + x 3) ^ 2 +
          (3 / 10 : ℝ) * ((x 0 - x 2) ^ 2 + (x 1 - x 3) ^ 2) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_four, ringCorrMatrix,
        Matrix.of_apply]
      norm_num
      ring
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
      simpa only [Fin.sum_univ_four] using sum_sq_pos_of_ne_zero hx
    rw [hquad]
    have hsq : 0 ≤ (2 / 5 : ℝ) * (x 0 + x 1 + x 2 + x 3) ^ 2 +
        (3 / 10 : ℝ) * ((x 0 - x 2) ^ 2 + (x 1 - x 3) ^ 2) := by positivity
    linarith

/-- The microring covariance matrix `ringCov` is positive definite. -/
theorem posDef_ringCov : ringCov.PosDef :=
  posDef_ringCorrMatrix.smul (by norm_num)

/-- Off-diagonal entries of `ringCov` are nonzero, witnessing correlated microring variations. -/
theorem ringCov_offDiag_ne_zero :
    ringCov 0 1 ≠ 0 ∧ ringCov 0 2 ≠ 0 ∧ ringCov 0 3 ≠ 0 := by
  simp [ringCov, ringCorrMatrix]

/-- Every component box of the microring uncertainty mixture is strictly nondegenerate. -/
theorem ringLower_lt_ringUpper : ∀ k : Fin 2, ∀ i : Fin 4, ringLowers k i < ringUppers k i := by
  intro k i
  fin_cases k <;> simp [ringLowers, ringUppers, ringLower₁, ringUpper₁, ringLower₂, ringUpper₂] <;>
    norm_num

/-- The microring uncertainty distribution `ringUncertaintyMeasure` is a probability measure. -/
theorem isProbabilityMeasure_ringUncertaintyMeasure :
    IsProbabilityMeasure ringUncertaintyMeasure :=
  isProbabilityMeasure_truncNormalMixture halfTwoSimplex ringMeans ringCovs ringLowers ringUppers
    fun k _ ↦ ⟨posDef_ringCov, ringLower_lt_ringUpper k⟩

/-- The microring design box `ringDesignBox` is compact and nonempty. -/
theorem isCompact_ringDesignBox_and_nonempty :
    IsCompact ringDesignBox ∧ ringDesignBox.Nonempty :=
  ⟨isCompact_uniformBox (3 / 10) (3 / 5), nonempty_uniformBox_of_le (by norm_num)⟩

end MicroringBenchmark

end Papers.arxiv_2107_12593
