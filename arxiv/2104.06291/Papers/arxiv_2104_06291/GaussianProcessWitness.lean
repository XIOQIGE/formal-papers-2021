module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akil Narayan, Liang Yan, Tao Zhou, "Optimal
   design for kernel interpolation: applications to uncertainty quantification",
   arXiv:2104.06291, https://arxiv.org/abs/2104.06291. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06291.GaussianProcess

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Concrete Stationary Gaussian Process Witnesses (Appendices A and B)

This module provides concrete non-vacuity and positive-definiteness witnesses on the canonical
two-dimensional standard Gaussian probability space $(\mathbb{R}^2, \mathcal{N}(0, 1)^{\otimes 2})$
for the simple kriging, radial basis function equivalence, and gradient-enhanced Gaussian process
covariance theorems formalized in `Papers.arxiv_2104_06291.GaussianProcess`.

## Main declarations

* `bivariateStdGaussian`, `bivariateStdGaussian_def`: product Gaussian probability measure
  $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ on $\mathbb{R} \times \mathbb{R}$.
* `TrigonometricGaussianWitness.instMeasureSpaceProdReal`,
  `TrigonometricGaussianWitness.instIsProbabilityMeasureProdReal`: scoped probability space
  instances on $\mathbb{R} \times \mathbb{R}$.
* `memLp_fst_bivariate`, `memLp_snd_bivariate`: square-integrability of coordinate projections.
* `trigGaussianFieldFun`, `trigGaussianFieldFun_def`, `trigGaussianField`,
  `trigGaussianField_Y`, `fieldCov_trigGaussianField`: the trigonometric Gaussian random field
  $Y(z, (\xi, \eta)) = \xi \cos(z_0) + \eta \sin(z_0)$ with stationary cosine covariance
  $K(x, y) = \cos(x_0 - y_0)$.
* `isGaussianProcess_trigGaussianField`, `isMeanCovGaussianProcess_trigGaussianField`:
  verification of `ProbabilityTheory.IsGaussianProcess` and
  `ProbabilityTheory.IsMeanCovGaussianProcess` for `trigGaussianFieldFun`.
* `simpleKriging_trigGaussianField_posDef_witness`: concrete two-node positive-definite simple
  kriging and RBF interpolation equivalence witness on `trigGaussianField`.
* `gegpCovMatrix_trigGaussianField_entries`, `gegpCovMatrix_trigGaussianField_posDef_witness`:
  entrywise verification, symmetry, positive semidefiniteness, and strict positive definiteness
  of the gradient-enhanced GP covariance matrix $\mathbf{K}$ for $\phi(r) = \cos(r_0)$.

## Source correspondence

`main-arxiv.tex` (`arXiv:2104.06291`):
* Appendix A (`\label{app: GP}`, lines 590–615): `trigGaussianField`,
  `isGaussianProcess_trigGaussianField`, `isMeanCovGaussianProcess_trigGaussianField`,
  `simpleKriging_trigGaussianField_posDef_witness`.
* Appendix B (`\label{app: ge-GP}`, lines 621–650): `gegpCovMatrix_trigGaussianField_entries`,
  `gegpCovMatrix_trigGaussianField_posDef_witness`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Topology InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2104_06291

/-! ### Concrete Stationary Gaussian Random Field Witness -/

section ConcreteGaussianWitness

/-- Standard two-dimensional Gaussian product probability measure
$\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ on $\mathbb{R} \times \mathbb{R}$. -/
@[expose] noncomputable def bivariateStdGaussian : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Definitional unfolding of `bivariateStdGaussian`. -/
theorem bivariateStdGaussian_def :
    bivariateStdGaussian = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
  rfl

namespace TrigonometricGaussianWitness

/-- Scoped `MeasureSpace` equipping $\mathbb{R} \times \mathbb{R}$ with
`bivariateStdGaussian`. -/
noncomputable scoped instance instMeasureSpaceProdReal : MeasureSpace (ℝ × ℝ) where
  volume := bivariateStdGaussian

/-- Scoped `IsProbabilityMeasure` witness for `bivariateStdGaussian`. -/
noncomputable scoped instance instIsProbabilityMeasureProdReal :
    IsProbabilityMeasure (ℙ : Measure (ℝ × ℝ)) := by
  change IsProbabilityMeasure ((gaussianReal 0 1).prod (gaussianReal 0 1))
  infer_instance

end TrigonometricGaussianWitness

open scoped TrigonometricGaussianWitness

private theorem integral_sq_stdGaussian :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa using hvar

/-- First coordinate projection on $(\mathbb{R}^2, \mathcal{N}(0, 1)^2)$ belongs to $L^2$. -/
theorem memLp_fst_bivariate :
    MemLp (fun ω : ℝ × ℝ ↦ ω.1) 2 (ℙ : Measure (ℝ × ℝ)) := by
  have h1 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 2 (by simp)
  have hmp : MeasurePreserving Prod.fst (ℙ : Measure (ℝ × ℝ)) (gaussianReal 0 1) :=
    measurePreserving_fst
  exact h1.comp_measurePreserving hmp

/-- Second coordinate projection on $(\mathbb{R}^2, \mathcal{N}(0, 1)^2)$ belongs to $L^2$. -/
theorem memLp_snd_bivariate :
    MemLp (fun ω : ℝ × ℝ ↦ ω.2) 2 (ℙ : Measure (ℝ × ℝ)) := by
  have h2 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 2 (by simp)
  have hmp : MeasurePreserving Prod.snd (ℙ : Measure (ℝ × ℝ)) (gaussianReal 0 1) :=
    measurePreserving_snd
  exact h2.comp_measurePreserving hmp

private theorem integral_fst_bivariate :
    ∫ ω : ℝ × ℝ, ω.1 ∂(ℙ : Measure (ℝ × ℝ)) = 0 := by
  have hmp : MeasurePreserving Prod.fst (ℙ : Measure (ℝ × ℝ)) (gaussianReal 0 1) :=
    measurePreserving_fst
  have hcomp := integral_map (μ := (ℙ : Measure (ℝ × ℝ))) (φ := Prod.fst)
    measurable_fst.aemeasurable (f := id) continuous_id.aestronglyMeasurable
  rw [hmp.map_eq] at hcomp
  exact hcomp.symm.trans integral_id_gaussianReal

private theorem integral_snd_bivariate :
    ∫ ω : ℝ × ℝ, ω.2 ∂(ℙ : Measure (ℝ × ℝ)) = 0 := by
  have hmp : MeasurePreserving Prod.snd (ℙ : Measure (ℝ × ℝ)) (gaussianReal 0 1) :=
    measurePreserving_snd
  have hcomp := integral_map (μ := (ℙ : Measure (ℝ × ℝ))) (φ := Prod.snd)
    measurable_snd.aemeasurable (f := id) continuous_id.aestronglyMeasurable
  rw [hmp.map_eq] at hcomp
  exact hcomp.symm.trans integral_id_gaussianReal

private theorem integral_fst_sq_bivariate :
    ∫ ω : ℝ × ℝ, ω.1 * ω.1 ∂(ℙ : Measure (ℝ × ℝ)) = 1 := by
  have hmp : MeasurePreserving Prod.fst (ℙ : Measure (ℝ × ℝ)) (gaussianReal 0 1) :=
    measurePreserving_fst
  have hsq : (fun ω : ℝ × ℝ ↦ ω.1 * ω.1) = fun ω : ℝ × ℝ ↦ (Prod.fst ω) ^ 2 := by
    ext ω
    ring
  rw [hsq, ← integral_map measurable_fst.aemeasurable (continuous_pow 2).aestronglyMeasurable,
    hmp.map_eq]
  exact integral_sq_stdGaussian

private theorem integral_snd_sq_bivariate :
    ∫ ω : ℝ × ℝ, ω.2 * ω.2 ∂(ℙ : Measure (ℝ × ℝ)) = 1 := by
  have hmp : MeasurePreserving Prod.snd (ℙ : Measure (ℝ × ℝ)) (gaussianReal 0 1) :=
    measurePreserving_snd
  have hsq : (fun ω : ℝ × ℝ ↦ ω.2 * ω.2) = fun ω : ℝ × ℝ ↦ (Prod.snd ω) ^ 2 := by
    ext ω
    ring
  rw [hsq, ← integral_map measurable_snd.aemeasurable (continuous_pow 2).aestronglyMeasurable,
    hmp.map_eq]
  exact integral_sq_stdGaussian

private theorem integral_fst_mul_snd_bivariate :
    ∫ ω : ℝ × ℝ, ω.1 * ω.2 ∂(ℙ : Measure (ℝ × ℝ)) = 0 := by
  change ∫ ω : ℝ × ℝ, (fun x : ℝ ↦ x) ω.1 * (fun y : ℝ ↦ y) ω.2
    ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0
  exact (integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)).trans (by simp [integral_id_gaussianReal])

/-- Concrete stationary Gaussian random field
$Y(z, (\xi, \eta)) = \xi \cos(z_0) + \eta \sin(z_0)$ on $\mathbb{R}^1$ over
$(\mathbb{R}^2, \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1))$. -/
@[expose] noncomputable def trigGaussianFieldFun (z : EuclideanSpace ℝ (Fin 1)) (ω : ℝ × ℝ) : ℝ :=
  ω.1 * Real.cos (z 0) + ω.2 * Real.sin (z 0)

/-- Definitional unfolding of `trigGaussianFieldFun`. -/
theorem trigGaussianFieldFun_def (z : EuclideanSpace ℝ (Fin 1)) (ω : ℝ × ℝ) :
    trigGaussianFieldFun z ω = ω.1 * Real.cos (z 0) + ω.2 * Real.sin (z 0) :=
  rfl

/-- The trigonometric Gaussian process `trigGaussianFieldFun` bundled as a
`ZeroMeanSecondOrderField` over $(\mathbb{R}^2, \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1))$. -/
@[expose] noncomputable def trigGaussianField :
    ZeroMeanSecondOrderField (EuclideanSpace ℝ (Fin 1)) (ℝ × ℝ) where
  Y := trigGaussianFieldFun
  memLp z :=
    (memLp_fst_bivariate.mul_const (Real.cos (z 0))).add
      (memLp_snd_bivariate.mul_const (Real.sin (z 0)))
  mean_zero z := by
    simp only [trigGaussianFieldFun]
    rw [integral_add
      ((memLp_fst_bivariate.integrable (by norm_num)).mul_const _)
      ((memLp_snd_bivariate.integrable (by norm_num)).mul_const _),
      integral_mul_const, integral_mul_const,
      integral_fst_bivariate, integral_snd_bivariate]
    ring

/-- Underlying random field function of `trigGaussianField`. -/
theorem trigGaussianField_Y :
    trigGaussianField.Y = trigGaussianFieldFun :=
  rfl

/-- **Stationary cosine covariance of `trigGaussianField`**:
$K(x, y) = \mathbb{E}[Y(x) Y(y)] = \cos(x_0 - y_0)$. -/
theorem fieldCov_trigGaussianField (x y : EuclideanSpace ℝ (Fin 1)) :
    fieldCov trigGaussianField x y = Real.cos ((x - y) 0) := by
  let g1 : ℝ × ℝ → ℝ := fun ω ↦ (Real.cos (x 0) * Real.cos (y 0)) * (ω.1 * ω.1)
  let g2 : ℝ × ℝ → ℝ := fun ω ↦
    (Real.cos (x 0) * Real.sin (y 0) + Real.sin (x 0) * Real.cos (y 0)) * (ω.1 * ω.2)
  let g3 : ℝ × ℝ → ℝ := fun ω ↦ (Real.sin (x 0) * Real.sin (y 0)) * (ω.2 * ω.2)
  have h11 : Integrable (fun ω : ℝ × ℝ ↦ ω.1 * ω.1) (ℙ : Measure (ℝ × ℝ)) :=
    memLp_fst_bivariate.integrable_mul memLp_fst_bivariate
  have h12 : Integrable (fun ω : ℝ × ℝ ↦ ω.1 * ω.2) (ℙ : Measure (ℝ × ℝ)) :=
    memLp_fst_bivariate.integrable_mul memLp_snd_bivariate
  have h22 : Integrable (fun ω : ℝ × ℝ ↦ ω.2 * ω.2) (ℙ : Measure (ℝ × ℝ)) :=
    memLp_snd_bivariate.integrable_mul memLp_snd_bivariate
  have hexpand : (fun ω : ℝ × ℝ ↦ trigGaussianField x ω * trigGaussianField y ω) =
      fun ω : ℝ × ℝ ↦ g1 ω + (g2 ω + g3 ω) := by
    ext ω
    simp only [g1, g2, g3, trigGaussianField, trigGaussianFieldFun]
    ring
  rw [fieldCov_def, hexpand,
    integral_add (f := g1) (g := fun ω ↦ g2 ω + g3 ω)
      (h11.const_mul _) ((h12.const_mul _).add (h22.const_mul _)),
    integral_add (f := g2) (g := g3) (h12.const_mul _) (h22.const_mul _)]
  dsimp only [g1, g2, g3]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_fst_sq_bivariate, integral_fst_mul_snd_bivariate, integral_snd_sq_bivariate,
    PiLp.sub_apply, Real.cos_sub]
  ring

private theorem hasGaussianLaw_id_bivariate :
    HasGaussianLaw (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) (ℙ : Measure (ℝ × ℝ)) := by
  have hfst_law : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) (ℙ : Measure (ℝ × ℝ)) :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hsnd_law : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) (ℙ : Measure (ℝ × ℝ)) :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (ℙ : Measure (ℝ × ℝ)) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
        measurable_fst.aemeasurable measurable_snd.aemeasurable,
      hfst_law.map_eq, hsnd_law.map_eq]
    have hid : (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id := funext fun _ ↦ rfl
    rw [hid, Measure.map_id]
    rfl
  exact hindep.hasGaussianLaw hfst_law.hasGaussianLaw hsnd_law.hasGaussianLaw

/-- `trigGaussianFieldFun` is a Gaussian process in the canonical Mathlib sense
`ProbabilityTheory.IsGaussianProcess`. -/
theorem isGaussianProcess_trigGaussianField :
    ProbabilityTheory.IsGaussianProcess trigGaussianFieldFun (ℙ : Measure (ℝ × ℝ)) := by
  refine ProbabilityTheory.IsGaussianProcess.mk fun I ↦ ?_
  let L : (ℝ × ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun i : I ↦
      Real.cos (i.1 0) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.sin (i.1 0) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have heq : (fun ω : ℝ × ℝ ↦ I.restrict fun x ↦ trigGaussianFieldFun x ω) =
      fun ω : ℝ × ℝ ↦ L (ω.1, ω.2) := by
    ext ω i
    simp only [Finset.restrict_def, trigGaussianFieldFun_def, ContinuousLinearMap.pi_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, L]
    ring
  rw [heq]
  exact hasGaussianLaw_id_bivariate.map_fun L

/-- `trigGaussianFieldFun` is a zero-mean Gaussian process with stationary cosine covariance
`fun x y ↦ Real.cos ((x - y) 0)` in the sense of `ProbabilityTheory.IsMeanCovGaussianProcess`. -/
theorem isMeanCovGaussianProcess_trigGaussianField :
    ProbabilityTheory.IsMeanCovGaussianProcess trigGaussianFieldFun 0
      (fun x y ↦ Real.cos ((x - y) 0)) (ℙ : Measure (ℝ × ℝ)) := by
  rw [ProbabilityTheory.isMeanCovGaussianProcess_iff]
  refine ⟨isGaussianProcess_trigGaussianField, fun z ↦ trigGaussianField.mean_zero z, ?_⟩
  intro x y
  exact (fieldCov_eq_covariance trigGaussianField x y).symm.trans (fieldCov_trigGaussianField x y)

/-- **Concrete two-node positive-definite simple kriging witness** on `trigGaussianField` with
nodes $z = (0, \pi / 2)$ and target $Z = \pi / 4$: the sample covariance matrix is the $2 \times 2$
identity $I_2 \succ 0$, the field covariance equals `rbfKernel Real.cos 1`, simple kriging
weights minimize MSPE across all $w \in \mathbb{R}^2$, and the simple kriging predictor equals the
cosine RBF interpolant for every data vector $u \in \mathbb{R}^2$. -/
theorem simpleKriging_trigGaussianField_posDef_witness :
    let z : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![0, EuclideanSpace.single 0 (Real.pi / 2)]
    let Z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.pi / 4)
    (Matrix.of fun i j ↦ fieldCov trigGaussianField (z i) (z j)) = 1 ∧
      (Matrix.of fun i j ↦ fieldCov trigGaussianField (z i) (z j)).PosDef ∧
      (∀ x y : EuclideanSpace ℝ (Fin 1), fieldCov trigGaussianField x y =
        rbfKernel Real.cos 1 x y) ∧
      (∀ w : Fin 2 → ℝ,
        krigingMSPE trigGaussianField z Z
          (simpleKrigingWeights (Matrix.of fun i j ↦ fieldCov trigGaussianField (z i) (z j))
            (fun i ↦ fieldCov trigGaussianField Z (z i))) ≤
          krigingMSPE trigGaussianField z Z w) ∧
      (∀ u : Fin 2 → ℝ,
        simpleKrigingPredictor (Matrix.of fun i j ↦ fieldCov trigGaussianField (z i) (z j))
          (fun i ↦ fieldCov trigGaussianField Z (z i)) u =
          rbfInterpolant Real.cos 1 z (rbfInterpCoeffs Real.cos 1 z u) Z) := by
  intro z Z
  have hC1 : (Matrix.of fun i j ↦ fieldCov trigGaussianField (z i) (z j)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [z, fieldCov_trigGaussianField, Real.cos_pi_div_two]
  have hC_posDef : (Matrix.of fun i j ↦ fieldCov trigGaussianField (z i) (z j)).PosDef := by
    rw [hC1]
    exact Matrix.PosDef.one
  have hcov : ∀ x y : EuclideanSpace ℝ (Fin 1),
      fieldCov trigGaussianField x y = rbfKernel Real.cos 1 x y := by
    intro x y
    rw [fieldCov_trigGaussianField, rbfKernel_def, one_mul, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs,
      sq_abs, Finset.sum_singleton]
    rw [Real.sqrt_sq_eq_abs, Real.cos_abs]
  exact ⟨hC1, hC_posDef, hcov,
    fun w ↦ simpleKrigingWeights_mspe_le trigGaussianField z Z hC_posDef w,
    fun u ↦ simpleKrigingPredictor_field_eq_rbfInterpolant trigGaussianField Real.cos 1 hcov z Z u⟩

private noncomputable def coordZeroCLM1D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private theorem hasFDerivAt_trigGaussianField (ω : ℝ × ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ trigGaussianField u ω)
      ((-ω.1 * Real.sin (z 0) + ω.2 * Real.cos (z 0)) • coordZeroCLM1D) z := by
  have hd : HasDerivAt (fun t : ℝ ↦ ω.1 * Real.cos t + ω.2 * Real.sin t)
      (-ω.1 * Real.sin (z 0) + ω.2 * Real.cos (z 0)) (z 0) := by
    have h1 := (Real.hasDerivAt_cos (z 0)).const_mul ω.1
    have h2 := (Real.hasDerivAt_sin (z 0)).const_mul ω.2
    convert h1.add h2 using 1
    ring
  change HasFDerivAt ((fun t : ℝ ↦ ω.1 * Real.cos t + ω.2 * Real.sin t) ∘ ⇑coordZeroCLM1D)
    ((-ω.1 * Real.sin (z 0) + ω.2 * Real.cos (z 0)) • coordZeroCLM1D) z
  exact hd.comp_hasFDerivAt z coordZeroCLM1D.hasFDerivAt

private theorem hasLocGradDomination_trigGaussianField :
    HasLocGradDomination trigGaussianField := by
  intro x₀ v
  refine ⟨1, zero_lt_one, fun ω : ℝ × ℝ ↦ (|ω.1| + |ω.2|) * |v 0|, ?_, ?_⟩
  · exact (memLp_fst_bivariate.norm.add memLp_snd_bivariate.norm).mul_const |v 0|
  · filter_upwards with ω t _
    rw [(hasFDerivAt_trigGaussianField ω (x₀ + t • v)).fderiv, smul_apply, smul_eq_mul]
    change |(-ω.1 * Real.sin ((x₀ + t • v) 0) + ω.2 * Real.cos ((x₀ + t • v) 0)) * v 0| ≤
      (|ω.1| + |ω.2|) * |v 0|
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |-ω.1 * Real.sin ((x₀ + t • v) 0) + ω.2 * Real.cos ((x₀ + t • v) 0)|
        ≤ |-ω.1 * Real.sin ((x₀ + t • v) 0)| + |ω.2 * Real.cos ((x₀ + t • v) 0)| :=
          abs_add_le _ _
      _ = |ω.1| * |Real.sin ((x₀ + t • v) 0)| + |ω.2| * |Real.cos ((x₀ + t • v) 0)| := by
          rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |ω.1| * 1 + |ω.2| * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ = |ω.1| + |ω.2| := by ring

private theorem contDiff_cosCov1D :
    ContDiff ℝ 2 (fun r : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (r 0)) := by
  have heq : (fun r : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (r 0)) =
      fun r ↦ Real.cos (coordZeroCLM1D r) := rfl
  rw [heq]
  exact coordZeroCLM1D.contDiff.cos

private theorem fderiv_cosCov1D (r : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (u 0)) r
      (EuclideanSpace.single 0 1) = -Real.sin (r 0) := by
  have hcomp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (u 0))
      ((-Real.sin (r 0)) • coordZeroCLM1D) r := by
    change HasFDerivAt (Real.cos ∘ ⇑coordZeroCLM1D) ((-Real.sin (r 0)) • coordZeroCLM1D) r
    exact (Real.hasDerivAt_cos (r 0)).comp_hasFDerivAt r coordZeroCLM1D.hasFDerivAt
  rw [hcomp.fderiv, smul_apply, smul_eq_mul]
  change -Real.sin (r 0) * (1 : ℝ) = -Real.sin (r 0)
  ring

private theorem snd_fderiv_cosCov1D (r : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun u : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (w 0)) u
        (EuclideanSpace.single 0 1)) r (EuclideanSpace.single 0 1) = -Real.cos (r 0) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin 1) ↦
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (w 0)) u
        (EuclideanSpace.single 0 1)) = (fun t : ℝ ↦ -Real.sin t) ∘ ⇑coordZeroCLM1D := by
    ext u
    exact fderiv_cosCov1D u
  have hd : HasDerivAt (fun t : ℝ ↦ -Real.sin t) (-Real.cos (r 0)) (r 0) :=
    (Real.hasDerivAt_sin (r 0)).neg
  have hcomp := hd.comp_hasFDerivAt r coordZeroCLM1D.hasFDerivAt
  rw [heq, hcomp.fderiv, smul_apply, smul_eq_mul]
  change -Real.cos (r 0) * (1 : ℝ) = -Real.cos (r 0)
  ring

/-- **Concrete verification of the gradient-enhanced GP covariance matrix and derivative
covariances** for `trigGaussianField` with covariance $\phi(r) = \cos(r_0)$:
* $\mathbb{E}[Y(z_i) Y(z_j)] = \mathbf{K}_{(0, i), (0, j)} = \cos((z_i - z_j)_0)$,
* $\mathbb{E}[Y(z_i) \partial_0 Y(z_j)] = \mathbf{K}_{(0, i), (1, j)} = \sin((z_i - z_j)_0)$,
* $\mathbb{E}[\partial_0 Y(z_i) Y(z_j)] = \mathbf{K}_{(1, i), (0, j)} = -\sin((z_i - z_j)_0)$,
* $\mathbb{E}[\partial_0 Y(z_i) \partial_0 Y(z_j)] = \mathbf{K}_{(1, i), (1, j)} =
  \cos((z_i - z_j)_0)$,
and $\mathbf{K}$ is symmetric and positive semidefinite. -/
theorem gegpCovMatrix_trigGaussianField_entries {N : ℕ}
    (z : Fin N → EuclideanSpace ℝ (Fin 1)) (i j : Fin N) :
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun r ↦ Real.cos (r 0)
    (gegpCovMatrix φ z (0, i) (0, j) = Real.cos ((z i - z j) 0) ∧
      gegpCovMatrix φ z (0, i) ((0 : Fin 1).succ, j) = Real.sin ((z i - z j) 0) ∧
      gegpCovMatrix φ z ((0 : Fin 1).succ, i) (0, j) = -Real.sin ((z i - z j) 0) ∧
      gegpCovMatrix φ z ((0 : Fin 1).succ, i) ((0 : Fin 1).succ, j) =
        Real.cos ((z i - z j) 0)) ∧
      (gegpCovMatrix φ z).IsSymm ∧
      (gegpCovMatrix φ z).PosSemidef := by
  intro φ
  have hdiff : ∀ ω : ℝ × ℝ, Differentiable ℝ (fun u ↦ trigGaussianField u ω) := fun ω u ↦
    (hasFDerivAt_trigGaussianField ω u).differentiableAt
  have heven : ∀ r : EuclideanSpace ℝ (Fin 1), φ (-r) = φ r := fun r ↦ by
    simp [φ, Real.cos_neg]
  refine ⟨⟨?_, ?_, ?_, ?_⟩,
    gegpCovMatrix_isSymm contDiff_cosCov1D heven z,
    gegpCovMatrix_posSemidef_of_stationary trigGaussianField hdiff
      hasLocGradDomination_trigGaussianField φ contDiff_cosCov1D fieldCov_trigGaussianField z⟩
  · simp [gegpCovMatrix_apply, φ]
  · simp only [gegpCovMatrix_apply, gegpCovBlock_zero_succ]
    dsimp only [φ]
    rw [fderiv_cosCov1D, neg_neg]
  · simp only [gegpCovMatrix_apply, gegpCovBlock_succ_zero]
    dsimp only [φ]
    rw [fderiv_cosCov1D]
  · simp only [gegpCovMatrix_apply, gegpCovBlock_succ_succ]
    dsimp only [φ]
    rw [snd_fderiv_cosCov1D, neg_neg]

/-- **Strict positive definiteness witness for `gegpCovMatrix`** on `trigGaussianField` at a
single node $z = (0)$: the $2 \times 2$ gradient-enhanced GP covariance matrix $\mathbf{K}$
for $\phi(r) = \cos(r_0)$ equals the identity matrix $I_2 \succ 0$. -/
theorem gegpCovMatrix_trigGaussianField_posDef_witness :
    let z : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![0]
    gegpCovMatrix (fun r : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (r 0)) z = 1 ∧
      (gegpCovMatrix (fun r : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (r 0)) z).PosDef := by
  intro z
  have hent := gegpCovMatrix_trigGaussianField_entries z 0 0
  have hK1 : gegpCovMatrix (fun r : EuclideanSpace ℝ (Fin 1) ↦ Real.cos (r 0)) z = 1 := by
    ext ⟨k, i⟩ ⟨l, j⟩
    fin_cases k <;> fin_cases l <;> fin_cases i <;> fin_cases j
    · simpa [z] using hent.1.1
    · simpa [z] using hent.1.2.1
    · simpa [z] using hent.1.2.2.1
    · simpa [z] using hent.1.2.2.2
  exact ⟨hK1, hK1 ▸ Matrix.PosDef.one⟩

end ConcreteGaussianWitness

end Papers.arxiv_2104_06291
