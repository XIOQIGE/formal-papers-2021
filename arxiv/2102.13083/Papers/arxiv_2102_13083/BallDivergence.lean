module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2102_13083.Superharmonic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Density

/-!
# Vector Divergence, Ball Divergence Theorem, and Baranchik Shift Bounds

This module formalizes Euclidean vector divergence, the ball divergence theorem, Lemma A.3
(`` from Fourdrinier, Strawderman, and Wells 2018) for `C¹` vector fields (see
`Papers.arxiv_2102_13083.WeakBallDivergence` for weakly differentiable vector fields), the exact
divergence of the Baranchik shift vector, and the regularized Baranchik sphere-to-ball inequality
for `manuscrit.tex`.

## Main declarations

* `Papers.arxiv_2102_13083.vectorDiv`, `Papers.arxiv_2102_13083.vectorDiv_def`,
  `Papers.arxiv_2102_13083.vectorDiv_zero`, `Papers.arxiv_2102_13083.vectorDiv_const`,
  `Papers.arxiv_2102_13083.vectorDiv_id`,
  `Papers.arxiv_2102_13083.vectorDiv_eq_sum_orthonormalBasis`,
  `Papers.arxiv_2102_13083.vectorDiv_add`, `Papers.arxiv_2102_13083.vectorDiv_neg`,
  `Papers.arxiv_2102_13083.vectorDiv_sub`, `Papers.arxiv_2102_13083.vectorDiv_const_smul`,
  `Papers.arxiv_2102_13083.vectorDiv_fun_smul`,
  `Papers.arxiv_2102_13083.vectorDiv_comp_add_left`,
  `Papers.arxiv_2102_13083.continuous_vectorDiv`,
  `Papers.arxiv_2102_13083.integral_vectorDiv_eq_zero_of_hasCompactSupport`
* `Papers.arxiv_2102_13083.sphereAverage_inner_eq_ballAverage_vectorDiv`,
  `Papers.arxiv_2102_13083.integral_withDensity_norm_sq_eq_integral_Ioi_sphereAverage`,
  `Papers.arxiv_2102_13083.integral_inner_sub_eq_radial_ballAverage_vectorDiv`
* `Papers.arxiv_2102_13083.vectorDiv_baranchikShift`,
  `Papers.arxiv_2102_13083.vectorDiv_baranchikShift_le`,
  `Papers.arxiv_2102_13083.sphereAverage_inner_baranchikShift_le_ballAverage`

## Source correspondence

* `manuscrit.tex`: `` and the shrinkage divergence
  calculation on lines 274–276.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Vector divergence, Ball Divergence Theorem, and Lemma A.3 -/

section VectorDiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Euclidean divergence of a vector field `g : E → E` at `x : E`, defined as the trace of
its Fréchet derivative in the standard orthonormal basis. -/
def vectorDiv (g : E → E) (x : E) : ℝ :=
  ∑ i, ⟪fderiv ℝ g x (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫_ℝ

/-- Unfolding identity for `vectorDiv`. -/
theorem vectorDiv_def (g : E → E) (x : E) :
    vectorDiv g x =
      ∑ i, ⟪fderiv ℝ g x (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫_ℝ := by
  rw [vectorDiv]

@[simp, grind =]
theorem vectorDiv_zero (x : E) : vectorDiv (0 : E → E) x = 0 := by
  simp [vectorDiv_def]

@[simp]
theorem vectorDiv_const (c : E) (x : E) : vectorDiv (fun _ : E ↦ c) x = 0 := by
  simp [vectorDiv_def]

@[simp, grind =]
theorem vectorDiv_id (x : E) : vectorDiv (id : E → E) x = (Module.finrank ℝ E : ℝ) := by
  simp [vectorDiv_def, (stdOrthonormalBasis ℝ E).norm_eq_one]

/-- Basis independence of `vectorDiv`: the sum `∑ i, ⟪Df(x)(v i), v i⟫` is independent of the
choice of orthonormal basis `v`. -/
theorem vectorDiv_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) (g : E → E) (x : E) :
    vectorDiv g x = ∑ i, ⟪fderiv ℝ g x (v i), v i⟫_ℝ := by
  set b := stdOrthonormalBasis ℝ E
  set L : E →L[ℝ] E := fderiv ℝ g x
  rw [vectorDiv_def]
  calc ∑ i, ⟪L (b i), b i⟫_ℝ
      = ∑ i, ⟪L (∑ j, ⟪v j, b i⟫_ℝ • v j), b i⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [v.sum_repr' (b i)]
    _ = ∑ i, ∑ j, ⟪v j, b i⟫_ℝ * ⟪L (v j), b i⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [map_sum, map_smul, sum_inner, real_inner_smul_left]
    _ = ∑ j, ∑ i, ⟪v j, b i⟫_ℝ * ⟪L (v j), b i⟫_ℝ := Finset.sum_comm
    _ = ∑ j, ⟪v j, L (v j)⟫_ℝ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← b.sum_inner_mul_inner (v j) (L (v j))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm (L (v j)) (b i)]
    _ = ∑ j, ⟪L (v j), v j⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ real_inner_comm _ _

/-- Additivity of `vectorDiv` for differentiable vector fields. -/
theorem vectorDiv_add {g₁ g₂ : E → E} {x : E} (hg₁ : DifferentiableAt ℝ g₁ x)
    (hg₂ : DifferentiableAt ℝ g₂ x) :
    vectorDiv (fun y ↦ g₁ y + g₂ y) x = vectorDiv g₁ x + vectorDiv g₂ x := by
  simp only [vectorDiv_def, fderiv_fun_add hg₁ hg₂, add_apply, inner_add_left,
    Finset.sum_add_distrib]

@[simp, grind =]
theorem vectorDiv_neg (g : E → E) (x : E) :
    vectorDiv (-g) x = -vectorDiv g x := by
  simp [vectorDiv_def, fderiv_neg, Finset.sum_neg_distrib]

/-- Linearity of `vectorDiv` under subtraction of differentiable vector fields. -/
theorem vectorDiv_sub {g₁ g₂ : E → E} {x : E} (hg₁ : DifferentiableAt ℝ g₁ x)
    (hg₂ : DifferentiableAt ℝ g₂ x) :
    vectorDiv (fun y ↦ g₁ y - g₂ y) x = vectorDiv g₁ x - vectorDiv g₂ x := by
  simp only [vectorDiv_def, fderiv_fun_sub hg₁ hg₂, sub_apply, inner_sub_left,
    Finset.sum_sub_distrib]

/-- Scalar multiplication rule for `vectorDiv`. -/
theorem vectorDiv_const_smul (c : ℝ) {g : E → E} {x : E} (hg : DifferentiableAt ℝ g x) :
    vectorDiv (fun y ↦ c • g y) x = c * vectorDiv g x := by
  have hdf : fderiv ℝ (fun y ↦ c • g y) x = c • fderiv ℝ g x :=
    (hg.hasFDerivAt.const_smul c).fderiv
  rw [vectorDiv_def, vectorDiv_def]
  simp_rw [hdf, smul_apply, real_inner_smul_left, ← Finset.mul_sum]

/-- Product rule for `vectorDiv`: `div (χ • g) = χ * div g + ⟪∇ χ, g⟫`. -/
theorem vectorDiv_fun_smul {χ : E → ℝ} {g : E → E} {x : E} (hχ : DifferentiableAt ℝ χ x)
    (hg : DifferentiableAt ℝ g x) :
    vectorDiv (fun y ↦ χ y • g y) x = χ x * vectorDiv g x + ⟪∇ χ x, g x⟫_ℝ := by
  set b := stdOrthonormalBasis ℝ E
  rw [vectorDiv_def, fderiv_fun_smul hχ hg]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
    real_inner_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum, ← vectorDiv_def]
  congr 1
  rw [← b.sum_inner_mul_inner (∇ χ x) (g x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_gradient_left, real_inner_comm (g x)]

/-- Translation covariance of `vectorDiv`. -/
theorem vectorDiv_comp_add_left (g : E → E) (θ x : E) :
    vectorDiv (fun y ↦ g (θ + y)) x = vectorDiv g (θ + x) := by
  simp only [vectorDiv_def, fderiv_comp_add_left]

/-- The divergence of a `C¹` vector field is continuous. -/
theorem continuous_vectorDiv {g : E → E} (hg : ContDiff ℝ 1 g) :
    Continuous (vectorDiv g) := by
  simp only [funext (vectorDiv_def g)]
  exact continuous_finsetSum _ fun i _ ↦
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner continuous_const

/-- **Divergence theorem on all of `E`**: the integral of the divergence of a compactly supported
`C¹` vector field vanishes. -/
theorem integral_vectorDiv_eq_zero_of_hasCompactSupport [MeasurableSpace E] [BorelSpace E]
    {g : E → E} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ x, vectorDiv g x = 0 := by
  set b := stdOrthonormalBasis ℝ E
  have hint_i : ∀ i, Integrable (fun x ↦ ⟪fderiv ℝ g x (b i), b i⟫_ℝ) := fun i ↦
    (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
      continuous_const).integrable_of_hasCompactSupport
      (((hc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] E ↦ L (b i)) rfl).comp_left
        (g := fun y ↦ ⟪y, b i⟫_ℝ) (inner_zero_left _))
  simp_rw [funext (vectorDiv_def g)]
  rw [integral_finsetSum _ fun i _ ↦ hint_i i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  set h : E → ℝ := fun x ↦ ⟪g x, b i⟫_ℝ
  have hh_cd : ContDiff ℝ 1 h := hg.inner ℝ contDiff_const
  have hh_int : Integrable h := hh_cd.continuous.integrable_of_hasCompactSupport
    (hc.comp_left (g := fun y ↦ ⟪y, b i⟫_ℝ) (inner_zero_left _))
  have hder : ∀ x, fderiv ℝ h x (b i) = ⟪fderiv ℝ g x (b i), b i⟫_ℝ := fun x ↦ by
    rw [fderiv_inner_apply ℝ (hg.differentiable one_ne_zero x) (differentiableAt_const (b i)) (b i),
      fderiv_const_apply, zero_apply, inner_zero_right, zero_add]
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := fun _ : E ↦ (1 : ℝ)) (g := h) (v := b i)
    (by simp) (by simpa [hder] using hint_i i) (by simpa using hh_int)
    (fun x _ ↦ differentiableAt_const _) (fun x _ ↦ hh_cd.differentiable one_ne_zero x)
  simp at hibp
  simpa [hder] using hibp

end VectorDiv

section BallDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Radial test function `x ↦ φ ‖x‖` for a smooth `φ` compactly supported in `(0, R)` is
smooth and compactly supported on `E`. -/
private lemma radial_bump_contDiff_and_compactSupport {R : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo 0 R) :
    ContDiff ℝ ∞ (fun x : E ↦ φ ‖x‖) ∧ HasCompactSupport (fun x : E ↦ φ ‖x‖) ∧
      ∀ x : E, x ≠ 0 → ∇ (fun y : E ↦ φ ‖y‖) x = (deriv φ ‖x‖ / ‖x‖) • x := by
  have hφ0 : φ =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hφs h).1.ne rfl
  have hχ_cd : ContDiff ℝ ∞ (fun x : E ↦ φ ‖x‖) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((continuous_norm.tendsto' 0 0 norm_zero).eventually hφ0)
    · exact hφ.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  have hχ_supp : HasCompactSupport (fun x : E ↦ φ ‖x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (max R 0)) ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    exact (hφs (subset_tsupport φ (Function.mem_support.mp hx))).2.le.trans (le_max_left R 0)
  have hgrad : ∀ x : E, x ≠ 0 → ∇ (fun y : E ↦ φ ‖y‖) x = (deriv φ ‖x‖ / ‖x‖) • x := by
    intro x hx
    have hnorm_sq : HasFDerivAt (fun y : E ↦ √(‖y‖ ^ 2)) (‖x‖⁻¹ • innerSL ℝ x) x := by
      have hs := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).sqrt
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
      refine hs.congr_fderiv ?_
      ext y
      simp only [Real.sqrt_sq (norm_nonneg x), smul_apply, innerSL_apply_apply,
        nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, one_div, mul_inv_rev]
      field_simp [norm_ne_zero_iff.mpr hx]
    rw [show (fun y : E ↦ √(‖y‖ ^ 2)) = (norm : E → ℝ) from
      funext fun y ↦ Real.sqrt_sq (norm_nonneg y)] at hnorm_sq
    have hcomp := (hφ.differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt x hnorm_sq
    change HasFDerivAt (fun y : E ↦ φ ‖y‖) (deriv φ ‖x‖ • ‖x‖⁻¹ • innerSL ℝ x) x at hcomp
    apply ext_inner_right ℝ; intro y
    rw [inner_gradient_left, hcomp.fderiv, smul_apply, smul_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_assoc]
  exact ⟨hχ_cd, hχ_supp, hgrad⟩

/-- Continuity of spherical surface integrals of a continuous `(s, x) ↦ K (s, x)` kernel. -/
private lemma continuous_integral_toSphere_of_continuous {K : ℝ × E → ℝ} (hK : Continuous K) :
    Continuous
      (fun s : ℝ ↦ ∫ u : sphere (0 : E) 1, K (s, (u : E)) ∂(volume : Measure E).toSphere) :=
  continuous_iff_continuousAt.mpr fun _ ↦ by
    simpa using TauCeti.continuousAt_integral_smul_of_continuousOn
      (μ := (volume : Measure E).toSphere) (g := fun _ ↦ (1 : ℝ))
      (ι := (Subtype.val : sphere (0 : E) 1 → E)) (integrable_const (1 : ℝ))
      continuous_subtype_val isOpen_univ hK.continuousOn (fun _ ↦ mem_univ _)

/-- Integration by parts on `ℝ` for `deriv φ` against a `C¹` function `H` with
`tsupport φ ⊆ Ioo 0 R`. -/
private lemma integral_deriv_mul_eq_neg_integral_mul_deriv {R : ℝ} (hR : 0 < R)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo 0 R)
    {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H) :
    ∫ s : ℝ, deriv φ s * H s = -∫ s : ℝ, φ s * deriv H s := by
  have hφ0 : ∀ s, s ∉ Ioo 0 R → φ s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hφs h)
  have hφ'0 : ∀ s, s ∉ Ioo 0 R → deriv φ s = 0 := fun s hs ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hs (hφs (tsupport_deriv_subset h))
  have h1 : ∫ s : ℝ, deriv φ s * H s = ∫ s in (0 : ℝ)..R, deriv φ s * H s := by
    rw [intervalIntegral.integral_of_le hR.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun s hs ↦ by simp [hφ'0 s fun h ↦ hs ⟨h.1, h.2.le⟩]
  have h2 : ∫ s : ℝ, φ s * deriv H s = ∫ s in (0 : ℝ)..R, φ s * deriv H s := by
    rw [intervalIntegral.integral_of_le hR.le, setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun s hs ↦ by simp [hφ0 s fun h ↦ hs ⟨h.1, h.2.le⟩]
  have hc1 : Continuous fun s ↦ φ s * deriv H s := hφ.continuous.smul (hH.continuous_deriv le_rfl)
  have hc2 : Continuous fun s ↦ deriv φ s * H s :=
    (hφ.continuous_deriv (by simp)).smul hH.continuous
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ φ t * H t)
    (fun s _ ↦ ((hφ.differentiable (by simp) s).hasDerivAt).mul
      ((hH.differentiable one_ne_zero s).hasDerivAt))
    ((hc2.add hc1).intervalIntegrable 0 R)
  have hsplit : ∫ s in (0 : ℝ)..R, (deriv φ s * H s + φ s * deriv H s) =
      (∫ s in (0 : ℝ)..R, deriv φ s * H s) + ∫ s in (0 : ℝ)..R, φ s * deriv H s :=
    intervalIntegral.integral_add (hc2.intervalIntegrable 0 R) (hc1.intervalIntegrable 0 R)
  rw [hsplit, hφ0 R (by simp), hφ0 0 (by simp), zero_mul, zero_mul, sub_zero, add_comm] at hftc
  rw [h1, h2]
  exact eq_neg_of_add_eq_zero_right hftc

omit [MeasurableSpace E] [BorelSpace E] in
/-- Integral of `s ^ (dim_ℝ E - 1)` over `(0, r)` equals `r ^ dim_ℝ E / dim_ℝ E`. -/
private lemma integral_Ioo_pow_finrank_sub_one' [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    ∫ s in Ioo (0 : ℝ) r, s ^ (Module.finrank ℝ E - 1) =
      r ^ Module.finrank ℝ E / Module.finrank ℝ E := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast Nat.sub_add_cancel hd
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le, integral_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.sub_add_cancel hd, hd_cast]

/-- **Ball Divergence Theorem**: for a `C¹` vector field `g : E → E` on a nontrivial space `E`,
the spherical average of `⟪r • u, g (θ + r • u)⟫` over `sphere (0 : E) 1` equals
`(r ^ 2 / dim_ℝ E)` times the uniform ball average of `vectorDiv g` on `ball θ r`. -/
theorem sphereAverage_inner_eq_ballAverage_vectorDiv [Nontrivial E] {g : E → E}
    (hg : ContDiff ℝ 1 g) (θ : E) {r : ℝ} (hr : 0 < r) :
    ∫ u : sphere (0 : E) 1, ⟪r • (u : E), g (θ + r • (u : E))⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E =
      (r ^ 2 / (Module.finrank ℝ E : ℝ)) *
        ∫ x, vectorDiv g x ∂TauCeti.Probability.uniformBallMeasure θ r := by
  suffices h0 : ∀ g' : E → E, ContDiff ℝ 1 g' →
      ∫ u : sphere (0 : E) 1, ⟪r • (u : E), g' (r • (u : E))⟫_ℝ
          ∂TauCeti.Probability.uniformSphereMeasure E =
        (r ^ 2 / (Module.finrank ℝ E : ℝ)) *
          ∫ x, vectorDiv g' x ∂TauCeti.Probability.uniformBallMeasure 0 r by
    have htr := h0 (fun y ↦ g (θ + y)) (hg.comp (contDiff_const.add contDiff_id))
    rw [htr]
    congr 1
    rw [TauCeti.Probability.uniformBallMeasure_eq_map_const_add θ r,
      integral_map (by fun_prop) (continuous_vectorDiv hg).aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun y ↦ vectorDiv_comp_add_left g θ y)
  clear g hg θ
  intro g hg
  set d := Module.finrank ℝ E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  set F : ℝ → ℝ := fun s ↦ s ^ (d - 1) *
    ∫ u : sphere (0 : E) 1, ⟪(u : E), g (s • (u : E))⟫_ℝ ∂(volume : Measure E).toSphere
  set h : ℝ → ℝ := fun s ↦ s ^ (d - 1) *
    ∫ u : sphere (0 : E) 1, vectorDiv g (s • (u : E)) ∂(volume : Measure E).toSphere
  set H : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, h t
  have hFc : Continuous F := (continuous_pow (d - 1)).mul
    (continuous_integral_toSphere_of_continuous (K := fun p : ℝ × E ↦ ⟪p.2, g (p.1 • p.2)⟫_ℝ)
      (continuous_snd.inner (hg.continuous.comp (continuous_fst.smul continuous_snd))))
  have hhc : Continuous h := (continuous_pow (d - 1)).mul
    (continuous_integral_toSphere_of_continuous (K := fun p : ℝ × E ↦ vectorDiv g (p.1 • p.2))
      ((continuous_vectorDiv hg).comp (continuous_fst.smul continuous_snd)))
  have hHderiv : ∀ s, HasDerivAt H (h s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hhc.intervalIntegrable 0 s)
      (hhc.stronglyMeasurableAtFilter _ _) hhc.continuousAt
  have hderivH : deriv H = h := funext fun s ↦ (hHderiv s).deriv
  have hH1 : ContDiff ℝ 1 H :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hHderiv s).differentiableAt, hderivH ▸ hhc⟩
  set R : ℝ := r + 1
  have hR : 0 < R := by linarith
  have hconst_Ioo : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo 0 R →
      ∫ s, deriv φ s • (F s - H s) = 0 := by
    intro φ hφ hφs
    obtain ⟨hχ_cd, hχ_supp, hχ_grad⟩ :=
      radial_bump_contDiff_and_compactSupport (E := E) hφ hφs
    set χ : E → ℝ := fun x ↦ φ ‖x‖
    have hdiv0 := integral_vectorDiv_eq_zero_of_hasCompactSupport
      ((hχ_cd.of_le (by simp)).smul hg) hχ_supp.smul_right
    change ∫ x, vectorDiv (fun y ↦ χ y • g y) x = 0 at hdiv0
    have hprod : ∀ x, vectorDiv (fun y ↦ χ y • g y) x =
        χ x * vectorDiv g x + ⟪∇ χ x, g x⟫_ℝ := fun x ↦
      vectorDiv_fun_smul (hχ_cd.differentiable (by simp) x) (hg.differentiable one_ne_zero x)
    simp_rw [hprod] at hdiv0
    have hi1 : Integrable (fun x ↦ χ x * vectorDiv g x) :=
      (hχ_cd.continuous.mul (continuous_vectorDiv hg)).integrable_of_hasCompactSupport
        hχ_supp.mul_right
    have hgrad_cont : Continuous (∇ χ) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hχ_cd.continuous_fderiv (by simp))
    have hgrad_supp : HasCompactSupport (∇ χ) := (hχ_supp.fderiv ℝ).comp_left (map_zero _)
    have hi2 : Integrable (fun x ↦ ⟪∇ χ x, g x⟫_ℝ) :=
      (hgrad_cont.inner hg.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hgrad_supp fun x hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport hx])
    rw [integral_add hi1 hi2] at hdiv0
    have hp1 : ∫ x, χ x * vectorDiv g x = ∫ s, φ s * h s := by
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hi1]
      have hinner : ∀ s ∈ Ioi (0 : ℝ), s ^ (d - 1) • ∫ u : sphere (0 : E) 1,
          χ (s • (u : E)) * vectorDiv g (s • (u : E)) ∂(volume : Measure E).toSphere =
          φ s * h s := by
        intro s (hs : 0 < s)
        have hnorm : ∀ u : sphere (0 : E) 1, ‖s • (u : E)‖ = s := fun u ↦ by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs.le]
        simp_rw [χ, hnorm, integral_const_mul, smul_eq_mul, h]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hinner,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro s hs
      simp [image_eq_zero_of_notMem_tsupport fun h' ↦ hs (hφs h').1]
    have hp2 : ∫ x, ⟪∇ χ x, g x⟫_ℝ = ∫ s, deriv φ s * F s := by
      rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hi2]
      have hinner : ∀ s ∈ Ioi (0 : ℝ), s ^ (d - 1) • ∫ u : sphere (0 : E) 1,
          ⟪∇ χ (s • (u : E)), g (s • (u : E))⟫_ℝ ∂(volume : Measure E).toSphere =
          deriv φ s * F s := by
        intro s (hs : 0 < s)
        have hnorm : ∀ u : sphere (0 : E) 1, ‖s • (u : E)‖ = s := fun u ↦ by
          rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs.le]
        have hgr : ∀ u : sphere (0 : E) 1,
            ⟪∇ χ (s • (u : E)), g (s • (u : E))⟫_ℝ =
              deriv φ s * ⟪(u : E), g (s • (u : E))⟫_ℝ := fun u ↦ by
          rw [hχ_grad _ (smul_ne_zero hs.ne' (ne_zero_of_mem_sphere one_ne_zero u)), hnorm u,
            smul_smul, div_mul_cancel₀ _ hs.ne', real_inner_smul_left]
        simp_rw [hgr, integral_const_mul, smul_eq_mul, F]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hinner,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro s hs
      simp [image_eq_zero_of_notMem_tsupport fun h' ↦ hs (hφs (tsupport_deriv_subset h')).1]
    rw [hp1, hp2] at hdiv0
    have hibp := integral_deriv_mul_eq_neg_integral_mul_deriv hR hφ hφs hH1
    rw [hderivH] at hibp
    have hφ'c : HasCompactSupport (deriv φ) :=
      HasCompactSupport.intro
        ((isCompact_Icc (a := (0 : ℝ)) (b := R)).of_isClosed_subset (isClosed_tsupport _)
          (hφs.trans Ioo_subset_Icc_self))
        fun s hs ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hs (tsupport_deriv_subset h')
    have hiF : Integrable (fun s ↦ deriv φ s * F s) :=
      ((hφ.continuous_deriv (by simp)).mul hFc).integrable_of_hasCompactSupport hφ'c.mul_right
    have hiH : Integrable (fun s ↦ deriv φ s * H s) :=
      ((hφ.continuous_deriv (by simp)).mul hH1.continuous).integrable_of_hasCompactSupport
        hφ'c.mul_right
    simp_rw [smul_eq_mul, mul_sub]
    rw [integral_sub hiF hiH, hibp]
    linarith
  obtain ⟨c, hc⟩ :=
    (hFc.sub hH1.continuous).continuousOn.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero
      hconst_Ioo
  have hIcc : EqOn (F - H) (fun _ ↦ c) (Icc 0 R) :=
    hc.of_subset_closure (hFc.sub hH1.continuous).continuousOn continuousOn_const
      Ioo_subset_Icc_self (by rw [closure_Ioo hR.ne])
  have hF0 : F 0 = 0 := by
    rcases eq_or_ne (d - 1) 0 with hd0 | hd0
    · simp only [F, hd0, pow_zero, one_mul, zero_smul]
      have hint_u : Integrable (fun u : sphere (0 : E) 1 ↦ (u : E)) (volume : Measure E).toSphere :=
        continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_inner : ∫ u : sphere (0 : E) 1, ⟪(u : E), g 0⟫_ℝ ∂(volume : Measure E).toSphere =
          ⟪∫ u : sphere (0 : E) 1, (u : E) ∂(volume : Measure E).toSphere, g 0⟫_ℝ := by
        have hcomp := (innerSL ℝ (g 0)).integral_comp_comm hint_u
        simp only [innerSL_apply_apply] at hcomp
        rw [real_inner_comm, ← hcomp]
        exact integral_congr_ae (ae_of_all _ fun u ↦ real_inner_comm _ _)
      have hzero_u : ∫ u : sphere (0 : E) 1, (u : E) ∂(volume : Measure E).toSphere = 0 := by
        have h := TauCeti.Probability.integral_coe_uniformSphereMeasure (E := E)
        rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
          ENNReal.toReal_inv] at h
        have hne : ((volume : Measure E).toSphere.real univ)⁻¹ ≠ 0 := by
          have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
          exact inv_ne_zero measureReal_univ_ne_zero
        exact (smul_eq_zero.mp h).resolve_left hne
      rw [hint_inner, hzero_u, inner_zero_left]
    · simp [F, zero_pow hd0]
  have hc0 : c = 0 := by
    have h0 := hIcc ⟨le_rfl, hR.le⟩
    simp only [Pi.sub_apply, hF0, show H 0 = 0 from intervalIntegral.integral_same, sub_zero] at h0
    exact h0.symm
  have hFr : F r = H r := sub_eq_zero.mp (hc0 ▸ hIcc ⟨hr.le, by linarith⟩)
  have hsph_pos : (volume : Measure E).toSphere.real univ ≠ 0 := by
    have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
    exact measureReal_univ_ne_zero
  have hLHS : ∫ u : sphere (0 : E) 1, ⟪r • (u : E), g (r • (u : E))⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E =
      (r / (r ^ (d - 1) * (volume : Measure E).toSphere.real univ)) * F r := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
      Measure.real, smul_eq_mul]
    have hnorm : ∫ u : sphere (0 : E) 1, ⟪r • (u : E), g (r • (u : E))⟫_ℝ
          ∂(volume : Measure E).toSphere =
        r * ∫ u : sphere (0 : E) 1, ⟪(u : E), g (r • (u : E))⟫_ℝ
          ∂(volume : Measure E).toSphere := by
      simp_rw [real_inner_smul_left, integral_const_mul]
    rw [hnorm]
    have hrpow : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hr.ne'
    dsimp only [F]
    rw [Measure.real] at hsph_pos
    field_simp [hsph_pos, hrpow]
  have hRHS : H r = (r ^ d / d) * (volume : Measure E).toSphere.real univ *
      ∫ x, vectorDiv g x ∂TauCeti.Probability.uniformBallMeasure 0 r := by
    have hball_int : IntegrableOn (vectorDiv g) (ball (0 : E) r) volume :=
      ((continuous_vectorDiv hg).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
    have hH_eq : H r = ∫ x in ball (0 : E) r, vectorDiv g x ∂volume := by
      dsimp only [H, h]
      rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
      simpa [d, smul_eq_mul] using (TauCeti.setIntegral_ball_zero_eq_integral_Ioo hball_int).symm
    have hvol_eq : (volume : Measure E).real (ball (0 : E) r) =
        (r ^ d / d) * (volume : Measure E).toSphere.real univ := by
      rw [← TauCeti.integral_Ioo_pow_mul_toSphere_real_univ,
        integral_Ioo_pow_finrank_sub_one' hr]
    rw [hH_eq, TauCeti.Probability.uniformBallMeasure_of_ne_zero hr.ne', ProbabilityTheory.cond,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← Measure.real, hvol_eq]
    have hball_pos : (r ^ d / d) * (volume : Measure E).toSphere.real univ ≠ 0 :=
      (by positivity : 0 < (r ^ d / d) * (volume : Measure E).toSphere.real univ).ne'
    field_simp [hball_pos]
  rw [hLHS, hFr, hRHS, show r ^ d = r ^ (d - 1) * r by rw [← pow_succ, Nat.sub_add_cancel hd_pos]]
  have hrpow_ne : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hr.ne'
  field_simp [hsph_pos, hrpow_ne, hd_real.ne']

/-- **Radial-sphere polar decomposition for a radial Lebesgue density**: if `f : ℝ → ℝ` is
measurable and nonnegative on `[0, ∞)` and `h : E → ℝ` is integrable with respect to the
radial-density measure `volume.withDensity (fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2)))`, then
its expectation decomposes into a radial integral over `(0, ∞)` of spherical averages. -/
theorem integral_withDensity_norm_sq_eq_integral_Ioi_sphereAverage [Nontrivial E]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    {h : E → ℝ} (θ : E)
    (hint : Integrable h
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2)))) :
    ∫ x, h x ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))) =
      ∫ r in Ioi (0 : ℝ),
        ((volume : Measure E).toSphere.real univ * r ^ (Module.finrank ℝ E - 1) * f (r ^ 2)) *
          ∫ u : sphere (0 : E) 1, h (θ + r • (u : E))
            ∂TauCeti.Probability.uniformSphereMeasure E := by
  have hf_meas_E : Measurable (fun x : E ↦ f (‖x - θ‖ ^ 2)) :=
    hf_meas.comp (by fun_prop : Measurable fun x : E ↦ ‖x - θ‖ ^ 2)
  have hf_nn_E : 0 ≤ᵐ[(volume : Measure E)] fun x : E ↦ f (‖x - θ‖ ^ 2) :=
    ae_of_all _ fun x ↦ hf_nn _ (sq_nonneg _)
  have hint_vol : Integrable (fun x : E ↦ f (‖x - θ‖ ^ 2) * h x) volume := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas_E.aemeasurable
        hf_nn_E).mp hint
  have hint_shift : Integrable (fun y : E ↦ f (‖y‖ ^ 2) * h (θ + y)) volume := by
    have htr := ((measurePreserving_add_left (volume : Measure E) θ).integrable_comp_emb
      (MeasurableEquiv.addLeft θ).measurableEmbedding).mpr hint_vol
    simpa [Function.comp_def, add_sub_cancel_left] using htr
  rw [TauCeti.Probability.integral_withDensity_ofReal hf_meas_E.aemeasurable hf_nn_E]
  simp_rw [smul_eq_mul]
  have htr_eq : ∫ x : E, f (‖x - θ‖ ^ 2) * h x = ∫ y : E, f (‖y‖ ^ 2) * h (θ + y) := by
    simpa [add_sub_cancel_left] using
      (integral_add_left_eq_self (fun x : E ↦ f (‖x - θ‖ ^ 2) * h x) θ).symm
  rw [htr_eq, TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_shift]
  have hsph_pos : (volume : Measure E).toSphere.real univ ≠ 0 := by
    have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
    exact measureReal_univ_ne_zero
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hnorm : ∀ u : sphere (0 : E) 1, ‖r • (u : E)‖ ^ 2 = r ^ 2 := fun u ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
  simp_rw [hnorm, integral_const_mul, smul_eq_mul]
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    Measure.real, smul_eq_mul]
  rw [Measure.real] at hsph_pos
  field_simp [hsph_pos]

/-- **Lemma A.3 (``)**: for a `C¹` vector field `g : E → E` and a radial density
`x ↦ f (‖x - θ‖ ^ 2)` against Lebesgue measure on a nontrivial space `E`,
`∫ x, ⟪x - θ, g x⟫ ∂μ` equals the radial integral of
`(r ^ 2 / dim_ℝ E) * ∫ y, vectorDiv g y ∂uniformBallMeasure θ r`. -/
theorem integral_inner_sub_eq_radial_ballAverage_vectorDiv [Nontrivial E]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    {g : E → E} (hg : ContDiff ℝ 1 g) (θ : E)
    (hint : Integrable (fun x ↦ ⟪x - θ, g x⟫_ℝ)
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2)))) :
    ∫ x, ⟪x - θ, g x⟫_ℝ
        ∂((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (f (‖x - θ‖ ^ 2))) =
      ∫ r in Ioi (0 : ℝ),
        ((volume : Measure E).toSphere.real univ * r ^ (Module.finrank ℝ E - 1) * f (r ^ 2)) *
          ((r ^ 2 / (Module.finrank ℝ E : ℝ)) *
            ∫ y, vectorDiv g y ∂TauCeti.Probability.uniformBallMeasure θ r) := by
  rw [integral_withDensity_norm_sq_eq_integral_Ioi_sphereAverage hf_meas hf_nn θ hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  simp_rw [add_sub_cancel_left]
  rw [sphereAverage_inner_eq_ballAverage_vectorDiv hg θ hr]

end BallDivergence

/-! ### Baranchik shift divergence and sphere-to-ball inequality -/

section BaranchikDivergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Unified divergence formula for the (regularized) Baranchik shift
`y ↦ -(a * (s (‖y‖ ^ 2 + c) / (‖y‖ ^ 2 + c))) • y` wherever `0 < ‖x‖ ^ 2 + c` and `s` is
differentiable at `‖x‖ ^ 2 + c`. -/
private lemma vectorDiv_baranchikShift_add_const {a c : ℝ} {s : ℝ → ℝ} {x : E}
    (hc : 0 < ‖x‖ ^ 2 + c) (hs : DifferentiableAt ℝ s (‖x‖ ^ 2 + c)) :
    vectorDiv (fun y : E ↦ -(a * (s (‖y‖ ^ 2 + c) / (‖y‖ ^ 2 + c))) • y) x =
      -2 * a * (‖x‖ ^ 2 / (‖x‖ ^ 2 + c)) * deriv s (‖x‖ ^ 2 + c) -
        a * (((Module.finrank ℝ E : ℝ) - 2) * (‖x‖ ^ 2 + c) + 2 * c) /
          (‖x‖ ^ 2 + c) ^ 2 * s (‖x‖ ^ 2 + c) := by
  set u : ℝ := ‖x‖ ^ 2 + c
  have hu : u ≠ 0 := hc.ne'
  set χ : E → ℝ := fun y ↦ -(a * (s (‖y‖ ^ 2 + c) / (‖y‖ ^ 2 + c)))
  have hF_deriv : HasDerivAt (fun t : ℝ ↦ -(a * (s t / t)))
      (-(a * ((deriv s u * u - s u * 1) / u ^ 2))) u :=
    ((hs.hasDerivAt.fun_div (hasDerivAt_id u) hu).const_mul a).neg
  have hq_fderiv : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 + c) ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const c
  have hχ_fderiv : HasFDerivAt χ
      ((-(a * ((deriv s u * u - s u * 1) / u ^ 2))) • ((2 : ℝ) • innerSL ℝ x)) x := by
    change HasFDerivAt ((fun t : ℝ ↦ -(a * (s t / t))) ∘ fun y : E ↦ ‖y‖ ^ 2 + c) _ x
    exact hF_deriv.comp_hasFDerivAt x hq_fderiv
  have hgrad : ∇ χ x = (-2 * a * (u * deriv s u - s u) / u ^ 2) • x := by
    apply ext_inner_right ℝ; intro y
    rw [inner_gradient_left, hχ_fderiv.fderiv, smul_apply, smul_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul, smul_eq_mul]
    ring
  have hdiv := vectorDiv_fun_smul hχ_fderiv.differentiableAt (differentiableAt_id (𝕜 := ℝ))
  have hfun_eq : (fun y : E ↦ -(a * (s (‖y‖ ^ 2 + c) / (‖y‖ ^ 2 + c))) • y) =
      fun y : E ↦ χ y • (id y) := funext fun y ↦ by simp [χ, neg_smul]
  rw [hfun_eq, hdiv, vectorDiv_id, hgrad, real_inner_smul_left,
    show id x = x from rfl, real_inner_self_eq_norm_sq]
  dsimp only [χ, id_eq]
  change -(a * (s u / u)) * (Module.finrank ℝ E : ℝ) +
      (-2 * a * (u * deriv s u - s u) / u ^ 2) * ‖x‖ ^ 2 =
    -2 * a * (‖x‖ ^ 2 / u) * deriv s u -
      a * (((Module.finrank ℝ E : ℝ) - 2) * u + 2 * c) / u ^ 2 * s u
  have huc : ‖x‖ ^ 2 = u - c := by dsimp [u]; ring
  field_simp [hu]
  linarith [mul_comm (‖x‖ ^ 2) (deriv s u), huc]

/-- **Exact divergence of the Baranchik shift**: at any `x ≠ 0` where `s` is differentiable at
`‖x‖ ^ 2`,
`vectorDiv (fun y ↦ -(a * (s (‖y‖ ^ 2) / ‖y‖ ^ 2)) • y) x = -2 * a * deriv s (‖x‖ ^ 2) -
a * (dim_ℝ E - 2) * (s (‖x‖ ^ 2) / ‖x‖ ^ 2)`. -/
theorem vectorDiv_baranchikShift {a : ℝ} {s : ℝ → ℝ} {x : E} (hx : x ≠ 0)
    (hs : DifferentiableAt ℝ s (‖x‖ ^ 2)) :
    vectorDiv (fun y : E ↦ -(a * (s (‖y‖ ^ 2) / ‖y‖ ^ 2)) • y) x =
      -2 * a * deriv s (‖x‖ ^ 2) -
        a * ((Module.finrank ℝ E : ℝ) - 2) * (s (‖x‖ ^ 2) / ‖x‖ ^ 2) := by
  have hpos : 0 < ‖x‖ ^ 2 + 0 := by positivity
  have h := vectorDiv_baranchikShift_add_const (a := a) (c := 0) hpos (by simpa using hs)
  simp only [add_zero, mul_zero] at h
  rw [h]
  field_simp [(sq_pos_of_pos (norm_pos_iff.mpr hx)).ne']

/-- Upper bound for the divergence of the Baranchik shift when `0 < a` and
`0 ≤ deriv s (‖x‖ ^ 2)`. -/
theorem vectorDiv_baranchikShift_le {a : ℝ} (ha : 0 < a) {s : ℝ → ℝ} {x : E} (hx : x ≠ 0)
    (hs : DifferentiableAt ℝ s (‖x‖ ^ 2)) (hs' : 0 ≤ deriv s (‖x‖ ^ 2)) :
    vectorDiv (fun y : E ↦ -(a * (s (‖y‖ ^ 2) / ‖y‖ ^ 2)) • y) x ≤
      -a * ((Module.finrank ℝ E : ℝ) - 2) * radialShrinkageKernel s x := by
  rw [vectorDiv_baranchikShift hx hs, radialShrinkageKernel_def]
  have hterm : 0 ≤ 2 * a * deriv s (‖x‖ ^ 2) := by positivity
  linarith

/-- Pointwise divergence upper bound for the regularized Baranchik shift everywhere on `E`. -/
private lemma vectorDiv_baranchikShift_add_le (hd : 2 ≤ Module.finrank ℝ E) {a ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) {s : ℝ → ℝ} (hs_cd : ContDiffOn ℝ 2 s (Ioi 0))
    (hs_mono : MonotoneOn s (Ici 0)) (hs_nn : ∀ t ≥ 0, 0 ≤ s t) (x : E) :
    vectorDiv (fun y : E ↦ -(a * (s (‖y‖ ^ 2 + ε) / (‖y‖ ^ 2 + ε))) • y) x ≤
      -a * ((Module.finrank ℝ E : ℝ) - 2) * (s (‖x‖ ^ 2 + ε) / (‖x‖ ^ 2 + ε)) := by
  have hpos : 0 < ‖x‖ ^ 2 + ε := by positivity
  have hs_diff : DifferentiableAt ℝ s (‖x‖ ^ 2 + ε) :=
    (hs_cd.contDiffAt (isOpen_Ioi.mem_nhds hpos)).differentiableAt (by simp)
  rw [vectorDiv_baranchikShift_add_const hpos hs_diff]
  have hs'_nn : 0 ≤ deriv s (‖x‖ ^ 2 + ε) := by
    rw [← derivWithin_of_isOpen isOpen_Ioi hpos]
    exact (hs_mono.mono Ioi_subset_Ici_self).derivWithin_nonneg
  have ht1 : -2 * a * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε)) * deriv s (‖x‖ ^ 2 + ε) ≤ 0 := by
    have : 0 ≤ 2 * a * (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε)) * deriv s (‖x‖ ^ 2 + ε) := by positivity
    linarith
  have hd2 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 2 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    linarith
  have hcoeff : ((Module.finrank ℝ E : ℝ) - 2) / (‖x‖ ^ 2 + ε) ≤
      (((Module.finrank ℝ E : ℝ) - 2) * (‖x‖ ^ 2 + ε) + 2 * ε) / (‖x‖ ^ 2 + ε) ^ 2 := by
    rw [div_le_div_iff₀ hpos (pow_pos hpos 2)]
    nlinarith [sq_nonneg (‖x‖ ^ 2 + ε)]
  have hmul := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg ha.le (hs_nn _ hpos.le))
  linarith [show a * (((Module.finrank ℝ E : ℝ) - 2) * (‖x‖ ^ 2 + ε) + 2 * ε) /
      (‖x‖ ^ 2 + ε) ^ 2 * s (‖x‖ ^ 2 + ε) =
    ((((Module.finrank ℝ E : ℝ) - 2) * (‖x‖ ^ 2 + ε) + 2 * ε) / (‖x‖ ^ 2 + ε) ^ 2) *
      (a * s (‖x‖ ^ 2 + ε)) by ring,
    show a * ((Module.finrank ℝ E : ℝ) - 2) * (s (‖x‖ ^ 2 + ε) / (‖x‖ ^ 2 + ε)) =
      (((Module.finrank ℝ E : ℝ) - 2) / (‖x‖ ^ 2 + ε)) * (a * s (‖x‖ ^ 2 + ε)) by ring]

/-- `C²` version of the Baranchik sphere-to-ball inequality. -/
private lemma sphereAverage_inner_baranchikShift_le_ballAverage_of_contDiff
    [MeasurableSpace E] [BorelSpace E] (hd : 4 ≤ Module.finrank ℝ E) (θ : E) {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a) {s : ℝ → ℝ} (hs_cd : ContDiffOn ℝ 2 s (Ioi 0))
    (hs_mono : MonotoneOn s (Ici 0)) (hs_bounds : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1) :
    ∫ u : sphere (0 : E) 1,
        ⟪r • (u : E), -(a * (s (‖θ + r • (u : E)‖ ^ 2) / ‖θ + r • (u : E)‖ ^ 2)) •
          (θ + r • (u : E))⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E ≤
      -(a * ((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) * r ^ 2 *
        ∫ x, radialShrinkageKernel s x ∂TauCeti.Probability.uniformBallMeasure θ r := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set d := Module.finrank ℝ E
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  set g : ℕ → E → E := fun n y ↦
    -(a * (s (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) / (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹))) • y
  have hstep : ∀ n : ℕ,
      ∫ u : sphere (0 : E) 1, ⟪r • (u : E), g n (θ + r • (u : E))⟫_ℝ
          ∂TauCeti.Probability.uniformSphereMeasure E ≤
        -(a * ((d : ℝ) - 2) / (d : ℝ)) * r ^ 2 *
          ∫ x, s (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) / (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹)
            ∂TauCeti.Probability.uniformBallMeasure θ r := by
    intro n
    set ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := inv_pos.mpr (by positivity)
    have hker_cd : ContDiff ℝ 2 (fun y : E ↦ s (‖y‖ ^ 2 + ε) / (‖y‖ ^ 2 + ε)) :=
      contDiff_radialShrinkageKernel_add hs_cd hε
    have hg_cd : ContDiff ℝ 1 (g n) :=
      ((contDiff_const.mul (hker_cd.of_le (by norm_num))).neg).smul contDiff_id
    have hint_mono := integral_mono
      (integrable_uniformBallMeasure_of_continuous (continuous_vectorDiv hg_cd) θ r)
      ((integrable_uniformBallMeasure_of_continuous hker_cd.continuous θ r).const_mul
        (-a * ((d : ℝ) - 2)))
      fun x ↦ by
        have hle := vectorDiv_baranchikShift_add_le (by omega) ha hε hs_cd hs_mono
          (fun t ht ↦ (hs_bounds t ht).1) x
        dsimp only [g, ε]; linarith
    rw [integral_const_mul] at hint_mono
    rw [sphereAverage_inner_eq_ballAverage_vectorDiv hg_cd θ hr]
    calc (r ^ 2 / (d : ℝ)) * ∫ x, vectorDiv (g n) x ∂TauCeti.Probability.uniformBallMeasure θ r
        ≤ (r ^ 2 / (d : ℝ)) * ((-a * ((d : ℝ) - 2)) *
            ∫ x, s (‖x‖ ^ 2 + ε) / (‖x‖ ^ 2 + ε)
              ∂TauCeti.Probability.uniformBallMeasure θ r) :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
      _ = -(a * ((d : ℝ) - 2) / (d : ℝ)) * r ^ 2 *
            ∫ x, s (‖x‖ ^ 2 + ε) / (‖x‖ ^ 2 + ε)
              ∂TauCeti.Probability.uniformBallMeasure θ r := by ring
  have hRHS_lim : Tendsto
      (fun n : ℕ ↦ -(a * ((d : ℝ) - 2) / (d : ℝ)) * r ^ 2 *
        ∫ x, s (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹) / (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹)
          ∂TauCeti.Probability.uniformBallMeasure θ r)
      atTop (𝓝 (-(a * ((d : ℝ) - 2) / (d : ℝ)) * r ^ 2 *
        ∫ x, radialShrinkageKernel s x ∂TauCeti.Probability.uniformBallMeasure θ r)) :=
    tendsto_const_nhds.mul
      (tendsto_ballAverage_radialShrinkageKernel_add (by omega) hs_cd hs_bounds θ hr)
  have hLHS_lim : Tendsto
      (fun n : ℕ ↦ ∫ u : sphere (0 : E) 1, ⟪r • (u : E), g n (θ + r • (u : E))⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E)
      atTop (𝓝 (∫ u : sphere (0 : E) 1,
        ⟪r • (u : E), -(a * (s (‖θ + r • (u : E)‖ ^ 2) / ‖θ + r • (u : E)‖ ^ 2)) •
          (θ + r • (u : E))⟫_ℝ ∂TauCeti.Probability.uniformSphereMeasure E)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun u : sphere (0 : E) 1 ↦ r * a * (1 + (‖θ + r • (u : E)‖ ^ 2)⁻¹)) ?_ ?_ ?_ ?_
    · intro n
      have hker_cont := (contDiff_radialShrinkageKernel_add (E := E) hs_cd
        (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))).continuous
      have hg_cont : Continuous (g n) := ((continuous_const.mul hker_cont).neg).smul continuous_id
      exact ((continuous_const.smul continuous_subtype_val).inner (hg_cont.comp
        (continuous_const.add (continuous_const.smul continuous_subtype_val)))).aestronglyMeasurable
    · exact ((integrable_const (1 : ℝ)).add
        (integrable_inv_norm_sq_uniformSphereMeasure hd θ hr)).const_mul (r * a)
    · refine fun n ↦ ae_of_all _ fun u ↦ ?_
      set y : E := θ + r • (u : E); set ε : ℝ := ((n : ℝ) + 1)⁻¹
      have hε : 0 < ε := inv_pos.mpr (by positivity)
      have hru : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
      have hcs := abs_real_inner_le_norm (r • (u : E)) (g n y)
      rw [← Real.norm_eq_abs, hru] at hcs
      have hgn : ‖g n y‖ ≤ a * (1 + (‖y‖ ^ 2)⁻¹) := by
        rcases eq_or_ne y 0 with hy0 | hy0
        · simp only [g, hy0, smul_zero, norm_zero]
          positivity
        · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          have hpos : 0 < ‖y‖ ^ 2 + ε := by positivity
          obtain ⟨hs0, hs1⟩ := hs_bounds (‖y‖ ^ 2 + ε) hpos.le
          have hnorm_g : ‖g n y‖ = a * (s (‖y‖ ^ 2 + ε) / (‖y‖ ^ 2 + ε)) * ‖y‖ := by
            dsimp only [g, ε]
            rw [norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_nonneg (mul_nonneg ha.le (div_nonneg hs0 hpos.le)), mul_assoc]
          have hdiv_le : ‖y‖ / (‖y‖ ^ 2 + ε) ≤ 1 + (‖y‖ ^ 2)⁻¹ := by
            have h1 : ‖y‖ / (‖y‖ ^ 2 + ε) ≤ ‖y‖ / ‖y‖ ^ 2 :=
              div_le_div_of_nonneg_left hypos.le (sq_pos_of_pos hypos) (by linarith)
            have h2 : ‖y‖ / ‖y‖ ^ 2 = ‖y‖⁻¹ := by rw [sq, div_mul_cancel_left₀ hypos.ne']
            have h3 : ‖y‖⁻¹ ≤ 1 + (‖y‖ ^ 2)⁻¹ := by
              rcases le_or_gt 1 ‖y‖ with hge | hlt
              · exact (inv_le_one_of_one_le₀ hge).trans (le_add_of_nonneg_right (by positivity))
              · have hsq_le : ‖y‖ ^ 2 ≤ ‖y‖ := by
                  simpa [sq] using mul_le_mul_of_nonneg_left hlt.le hypos.le
                exact (inv_anti₀ (sq_pos_of_pos hypos) hsq_le).trans
                  (le_add_of_nonneg_left zero_le_one)
            linarith
          have hmul_le : s (‖y‖ ^ 2 + ε) / (‖y‖ ^ 2 + ε) * ‖y‖ ≤ 1 + (‖y‖ ^ 2)⁻¹ := by
            calc s (‖y‖ ^ 2 + ε) / (‖y‖ ^ 2 + ε) * ‖y‖
                = s (‖y‖ ^ 2 + ε) * (‖y‖ / (‖y‖ ^ 2 + ε)) := by ring
              _ ≤ 1 * (1 + (‖y‖ ^ 2)⁻¹) := mul_le_mul hs1 hdiv_le (by positivity) zero_le_one
              _ = 1 + (‖y‖ ^ 2)⁻¹ := one_mul _
          rw [hnorm_g, mul_assoc]
          exact mul_le_mul_of_nonneg_left hmul_le ha.le
      exact hcs.trans ((mul_le_mul_of_nonneg_left hgn hr.le).trans_eq (by ring))
    · refine ae_of_all _ fun u ↦ ?_
      set y : E := θ + r • (u : E)
      rcases eq_or_ne y 0 with hy0 | hy0
      · simp [g, hy0]
      · have hlim_ker := tendsto_radialShrinkageKernel_add hs_cd.continuousOn hy0
        rw [radialShrinkageKernel_def] at hlim_ker
        exact tendsto_const_nhds.inner
          (((tendsto_const_nhds.mul hlim_ker).neg).smul tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall hstep)

/-- **Baranchik sphere-to-ball inequality**: in dimension `dim_ℝ E ≥ 4`, for `0 < r`, `0 < a`,
`s` continuous on `(0, ∞)` and monotone on `[0, ∞)` with `0 ≤ s t ≤ 1` for `t ≥ 0`, the
spherical average of `⟪r • u, -(a * (s ‖θ + r • u‖² / ‖θ + r • u‖²)) • (θ + r • u)⟫` is at most
`-(a * (dim_ℝ E - 2) / dim_ℝ E) * r ^ 2 * ∫ x, radialShrinkageKernel s x ∂uniformBallMeasure θ r`.
-/
theorem sphereAverage_inner_baranchikShift_le_ballAverage [MeasurableSpace E] [BorelSpace E]
    (hd : 4 ≤ Module.finrank ℝ E) (θ : E) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    {s : ℝ → ℝ} (hs_cont : ContinuousOn s (Ioi 0)) (hs_mono : MonotoneOn s (Ici 0))
    (hs_bounds : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1) :
    ∫ u : sphere (0 : E) 1,
        ⟪r • (u : E), -(a * (s (‖θ + r • (u : E)‖ ^ 2) / ‖θ + r • (u : E)‖ ^ 2)) •
          (θ + r • (u : E))⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E ≤
      -(a * ((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) * r ^ 2 *
        ∫ x, radialShrinkageKernel s x ∂TauCeti.Probability.uniformBallMeasure θ r := by
  obtain ⟨s_seq, hs_cd, hs_b, hs_m, _, hs_lim⟩ :=
    exists_smooth_baranchik_approx hs_cont hs_bounds
  have hstep : ∀ n : ℕ,
      ∫ u : sphere (0 : E) 1,
          ⟪r • (u : E), -(a * (s_seq n (‖θ + r • (u : E)‖ ^ 2) /
            ‖θ + r • (u : E)‖ ^ 2)) • (θ + r • (u : E))⟫_ℝ
          ∂TauCeti.Probability.uniformSphereMeasure E ≤
        -(a * ((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) * r ^ 2 *
          ∫ x, radialShrinkageKernel (s_seq n) x ∂TauCeti.Probability.uniformBallMeasure θ r :=
    fun n ↦ sphereAverage_inner_baranchikShift_le_ballAverage_of_contDiff hd θ hr ha
      (hs_cd n).contDiffOn (hs_m hs_mono n) (hs_b n)
  have hRHS_lim : Tendsto
      (fun n : ℕ ↦ -(a * ((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) * r ^ 2 *
        ∫ x, radialShrinkageKernel (s_seq n) x ∂TauCeti.Probability.uniformBallMeasure θ r)
      atTop (𝓝 (-(a * ((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) * r ^ 2 *
        ∫ x, radialShrinkageKernel s x ∂TauCeti.Probability.uniformBallMeasure θ r)) :=
    tendsto_const_nhds.mul (tendsto_ballAverage_radialShrinkageKernel (by omega)
      (fun n ↦ (hs_cd n).continuous.continuousOn) hs_b hs_lim θ hr)
  have hLHS_lim : Tendsto
      (fun n : ℕ ↦ ∫ u : sphere (0 : E) 1,
        ⟪r • (u : E), -(a * (s_seq n (‖θ + r • (u : E)‖ ^ 2) /
          ‖θ + r • (u : E)‖ ^ 2)) • (θ + r • (u : E))⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E)
      atTop (𝓝 (∫ u : sphere (0 : E) 1,
        ⟪r • (u : E), -(a * (s (‖θ + r • (u : E)‖ ^ 2) /
          ‖θ + r • (u : E)‖ ^ 2)) • (θ + r • (u : E))⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun u : sphere (0 : E) 1 ↦ (1 + (‖θ + r • (u : E)‖ ^ 2)⁻¹) * r * a) ?_ ?_ ?_ ?_
    · intro n
      have hm_ker : Measurable (radialShrinkageKernel (s_seq n) : E → ℝ) :=
        measurable_radialShrinkageKernel (hs_cd n).continuous.continuousOn
      have hm_g : Measurable fun y : E ↦ -(a * (s_seq n (‖y‖ ^ 2) / ‖y‖ ^ 2)) • y := by
        have heq : (fun y : E ↦ -(a * (s_seq n (‖y‖ ^ 2) / ‖y‖ ^ 2)) • y) =
            fun y : E ↦ -(a * radialShrinkageKernel (s_seq n) y) • y :=
          funext fun y ↦ by rw [radialShrinkageKernel_def]
        rw [heq]
        exact ((measurable_const.mul hm_ker).neg).smul measurable_id
      exact (continuous_inner.measurable.comp
        ((measurable_const.smul continuous_subtype_val.measurable).prodMk
          (hm_g.comp (measurable_const.add
            (measurable_const.smul continuous_subtype_val.measurable))))).aestronglyMeasurable
    · exact (((integrable_const (1 : ℝ)).add
        (integrable_inv_norm_sq_uniformSphereMeasure hd θ hr)).mul_const r).mul_const a
    · refine fun n ↦ ae_of_all _ fun u ↦ ?_
      set y : E := θ + r • (u : E)
      have hru : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
      have hcs := abs_real_inner_le_norm (r • (u : E))
        (-(a * (s_seq n (‖y‖ ^ 2) / ‖y‖ ^ 2)) • y)
      rw [← Real.norm_eq_abs, hru] at hcs
      have hgn : ‖-(a * (s_seq n (‖y‖ ^ 2) / ‖y‖ ^ 2)) • y‖ ≤
          a * (1 + (‖y‖ ^ 2)⁻¹) := by
        rcases eq_or_ne y 0 with hy0 | hy0
        · simp only [hy0, smul_zero, norm_zero]
          positivity
        · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
          obtain ⟨hs0, hs1⟩ := hs_b n (‖y‖ ^ 2) (sq_nonneg _)
          have hnorm_g : ‖-(a * (s_seq n (‖y‖ ^ 2) / ‖y‖ ^ 2)) • y‖ =
              a * (s_seq n (‖y‖ ^ 2) / ‖y‖ ^ 2) * ‖y‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_nonneg (mul_nonneg ha.le (div_nonneg hs0 (sq_nonneg _))), mul_assoc]
          have hdiv_le : ‖y‖ / ‖y‖ ^ 2 ≤ 1 + (‖y‖ ^ 2)⁻¹ := by
            rw [show ‖y‖ / ‖y‖ ^ 2 = ‖y‖⁻¹ by rw [sq, div_mul_cancel_left₀ hypos.ne']]
            rcases le_or_gt 1 ‖y‖ with hge | hlt
            · exact (inv_le_one_of_one_le₀ hge).trans (le_add_of_nonneg_right (by positivity))
            · have hsq_le : ‖y‖ ^ 2 ≤ ‖y‖ := by
                simpa [sq] using mul_le_mul_of_nonneg_left hlt.le hypos.le
              exact (inv_anti₀ (sq_pos_of_pos hypos) hsq_le).trans
                (le_add_of_nonneg_left zero_le_one)
          have hmul_le : s_seq n (‖y‖ ^ 2) / ‖y‖ ^ 2 * ‖y‖ ≤ 1 + (‖y‖ ^ 2)⁻¹ := by
            calc s_seq n (‖y‖ ^ 2) / ‖y‖ ^ 2 * ‖y‖
                = s_seq n (‖y‖ ^ 2) * (‖y‖ / ‖y‖ ^ 2) := by ring
              _ ≤ 1 * (1 + (‖y‖ ^ 2)⁻¹) := mul_le_mul hs1 hdiv_le (by positivity) zero_le_one
              _ = 1 + (‖y‖ ^ 2)⁻¹ := one_mul _
          rw [hnorm_g, mul_assoc]
          exact mul_le_mul_of_nonneg_left hmul_le ha.le
      exact hcs.trans ((mul_le_mul_of_nonneg_left hgn hr.le).trans_eq (by ring))
    · refine ae_of_all _ fun u ↦ ?_
      set y : E := θ + r • (u : E)
      rcases eq_or_ne y 0 with hy0 | hy0
      · simp [hy0]
      · have hsq : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy0)
        have hlim_ker : Tendsto (fun n : ℕ ↦ s_seq n (‖y‖ ^ 2) / ‖y‖ ^ 2)
            atTop (𝓝 (s (‖y‖ ^ 2) / ‖y‖ ^ 2)) :=
          (hs_lim _ hsq).div_const _
        exact tendsto_const_nhds.inner
          (((tendsto_const_nhds.mul hlim_ker).neg).smul tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall hstep)

end BaranchikDivergence

end Papers.arxiv_2102_13083
