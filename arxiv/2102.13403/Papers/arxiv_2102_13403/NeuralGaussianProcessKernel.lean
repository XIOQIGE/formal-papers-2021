module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwu Guo, Andrea Manzoni, Maurice Amendt,
   Paolo Conti, Jan S. Hesthaven, "Multi-fidelity regression using artificial neural networks:
   efficient approximation of parameter-dependent output quantities",
   arXiv:2102.13403 (v1), https://arxiv.org/abs/2102.13403,
   DOI: https://doi.org/10.1016/j.cma.2021.114378. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Neural-Network Gaussian Process Recursive Kernels

Formalization of the recursive neural-network Gaussian process (NNGP) kernel hierarchy from
Section 2.3 of Mengwu Guo, Andrea Manzoni, Maurice Amendt, Paolo Conti, and Jan S. Hesthaven,
*Multi-fidelity regression using artificial neural networks: efficient approximation of
parameter-dependent output quantities* (`arXiv:2102.13403v1`), proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.nngpBaseKernel`, `ProbabilityTheory.isCovarianceKernel_nngpBaseKernel`,
  `ProbabilityTheory.kernelPairMatrix`, `ProbabilityTheory.posSemidef_kernelPairMatrix`,
  `ProbabilityTheory.nngpKernelStep`, `ProbabilityTheory.nngpLayerKernel`,
  `ProbabilityTheory.hasLaw_pair_multivariateGaussian_kernelPairMatrix`,
  `ProbabilityTheory.map_pair_eq_multivariateGaussian_kernelPairMatrix`,
  `ProbabilityTheory.nngpKernelStep_eq_integral_of_isGaussianProcess`,
  `ProbabilityTheory.integrable_and_nngpKernelStep_eq_integral_of_isGaussianProcess`,
  `ProbabilityTheory.nngpLayerKernel_succ_eq_integral_gaussianProcessLaw`,
  `ProbabilityTheory.isCovarianceKernel_secondMoment`,
  `ProbabilityTheory.memLp_two_comp_of_linear_growth`,
  `ProbabilityTheory.measurable_and_linear_growth_tanh`,
  `ProbabilityTheory.measurable_and_linear_growth_relu`,
  `ProbabilityTheory.measurable_and_linear_growth_id`,
  `ProbabilityTheory.isCovarianceKernel_nngpKernelStep`,
  `ProbabilityTheory.isCovarianceKernel_nngpLayerKernel`,
  `ProbabilityTheory.isGaussianProcess_eval_nngpLayerKernel`.

## Source correspondence

From `main.tex` (`arXiv:2102.13403v1`, Section 2.3, lines 222 &
225–228, `\label{rckernel}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_13403

open Filter Finset Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private lemma hasLaw_multivariateGaussian_zero_of_hasGaussianLaw {ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {V : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hV : HasGaussianLaw V P) (hm : ∫ ω, V ω ∂P = 0)
    (hcov : ∀ p q : ι, cov[fun ω ↦ V ω p, fun ω ↦ V ω q; P] = S p q) :
    HasLaw V (multivariateGaussian 0 S) P := by
  refine ⟨hV.aemeasurable, ?_⟩
  have : IsGaussian (P.map V) := hV.isGaussian_map
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [integral_map hV.aemeasurable (f := fun u : EuclideanSpace ℝ ι ↦ u) (by fun_prop),
      integral_id_multivariateGaussian, hm]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun p q ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS,
      covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
        (Measurable.aestronglyMeasurable (by fun_prop)) hV.aemeasurable]
    have hproj (r : ι) : (fun u : EuclideanSpace ℝ ι ↦
        ⟪(EuclideanSpace.basisFun ι ℝ).toBasis r, u⟫) ∘ V = fun ω ↦ V ω r := by
      ext ω; simp [PiLp.inner_apply]
    rw [hproj p, hproj q, hcov p q]; simp
private lemma abs_tanh_le_one (u : ℝ) : |Real.tanh u| ≤ 1 := by
  have hcosh : 0 < Real.cosh u := Real.cosh_pos u
  have hsq : |Real.sinh u| ≤ Real.cosh u := by
    have h1 := Real.sqrt_le_sqrt (by linarith [Real.cosh_sq_sub_sinh_sq u] :
      Real.sinh u ^ 2 ≤ Real.cosh u ^ 2)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hcosh.le] at h1
  rwa [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hcosh, div_le_one hcosh]

/-! ### 1. Recursive NNGP Covariance Kernels and Gaussian-Process Expectation Identity -/

section RecursiveKernel

/-- First-layer neural-network Gaussian-process covariance kernel on `Fin d → ℝ`, assigning to
inputs `x` and `x'` the bias variance `σb ^ 2` plus `(σw ^ 2 / d) * (x ⬝ᵥ x')` when `d ≠ 0`
(and `σb ^ 2` when `d = 0`). -/
noncomputable def nngpBaseKernel (σb σw : ℝ) {d : ℕ} (x x' : Fin d → ℝ) : ℝ :=
  σb ^ 2 + (if d = 0 then 0 else (σw ^ 2 / (d : ℝ)) * dotProduct x x')

theorem nngpBaseKernel_def (σb σw : ℝ) {d : ℕ} (x x' : Fin d → ℝ) :
    nngpBaseKernel σb σw x x' =
      σb ^ 2 + (if d = 0 then 0 else (σw ^ 2 / (d : ℝ)) * dotProduct x x') := rfl
@[simp, grind =] theorem nngpBaseKernel_zero_dim (σb σw : ℝ) (x x' : Fin 0 → ℝ) :
    nngpBaseKernel σb σw x x' = σb ^ 2 := by simp [nngpBaseKernel]
theorem nngpBaseKernel_of_pos (σb σw : ℝ) {d : ℕ} (hd : 0 < d) (x x' : Fin d → ℝ) :
    nngpBaseKernel σb σw x x' = σb ^ 2 + (σw ^ 2 / (d : ℝ)) * dotProduct x x' := by
  simp [nngpBaseKernel, hd.ne']
theorem nngpBaseKernel_symm (σb σw : ℝ) {d : ℕ} (x x' : Fin d → ℝ) :
    nngpBaseKernel σb σw x x' = nngpBaseKernel σb σw x' x := by
  simp only [nngpBaseKernel, dotProduct_comm]
/-- For all bias and weight scales `σb, σw : ℝ` and every input dimension `d : ℕ`,
`nngpBaseKernel σb σw` is a symmetric positive-semidefinite covariance kernel on `Fin d → ℝ`. -/
theorem isCovarianceKernel_nngpBaseKernel (σb σw : ℝ) {d : ℕ} :
    IsCovarianceKernel (nngpBaseKernel σb σw (d := d)) := by
  have hconst : IsCovarianceKernel (fun _ _ : Fin d → ℝ ↦ σb ^ 2) :=
    isCovarianceKernel_const (sq_nonneg σb)
  by_cases hd : d = 0
  · subst hd; exact (show nngpBaseKernel σb σw (d := 0) = fun _ _ ↦ σb ^ 2 from
      by ext; simp [nngpBaseKernel]) ▸ hconst
  · have hdot : IsCovarianceKernel (fun x x' : Fin d → ℝ ↦ dotProduct x x') :=
      (show (fun x x' : Fin d → ℝ ↦ dotProduct x x') = fun x x' ↦ ⟪toLp 2 x, toLp 2 x'⟫ from
        by ext x x'; simp [PiLp.inner_apply, dotProduct, mul_comm]) ▸
          isCovarianceKernel_inner (fun x : Fin d → ℝ ↦ toLp 2 x)
    exact (show nngpBaseKernel σb σw (d := d) = fun x x' ↦ σb ^ 2 +
        (σw ^ 2 / (d : ℝ)) * dotProduct x x' from by ext x x'; simp [nngpBaseKernel, hd]) ▸
      hconst.add (hdot.smul (div_nonneg (sq_nonneg σw) (Nat.cast_nonneg d)))

/-- Two-by-two Gram matrix `[[K x x, K x x'], [K x' x, K x' x']]` of a kernel `K : T → T → ℝ` at a
pair of inputs `(x, x')`. -/
def kernelPairMatrix {T : Type*} (K : T → T → ℝ) (x x' : T) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r s ↦ K (Fin.cases x (fun _ ↦ x') r) (Fin.cases x (fun _ ↦ x') s)
theorem kernelPairMatrix_def {T : Type*} (K : T → T → ℝ) (x x' : T) :
    kernelPairMatrix K x x' =
      Matrix.of fun r s ↦ K (Fin.cases x (fun _ ↦ x') r) (Fin.cases x (fun _ ↦ x') s) := rfl
@[simp, grind =] theorem kernelPairMatrix_apply {T : Type*} (K : T → T → ℝ) (x x' : T)
    (r s : Fin 2) : kernelPairMatrix K x x' r s =
      K (Fin.cases x (fun _ ↦ x') r) (Fin.cases x (fun _ ↦ x') s) := rfl
theorem kernelPairMatrix_zero_zero {T : Type*} (K : T → T → ℝ) (x x' : T) :
    kernelPairMatrix K x x' 0 0 = K x x := rfl
theorem kernelPairMatrix_zero_one {T : Type*} (K : T → T → ℝ) (x x' : T) :
    kernelPairMatrix K x x' 0 1 = K x x' := rfl
theorem kernelPairMatrix_one_zero {T : Type*} (K : T → T → ℝ) (x x' : T) :
    kernelPairMatrix K x x' 1 0 = K x' x := rfl
theorem kernelPairMatrix_one_one {T : Type*} (K : T → T → ℝ) (x x' : T) :
    kernelPairMatrix K x x' 1 1 = K x' x' := rfl
/-- For every covariance kernel `K : T → T → ℝ` and every pair of inputs `x, x' : T`, the
two-by-two Gram matrix `kernelPairMatrix K x x'` is positive semidefinite. -/
theorem posSemidef_kernelPairMatrix {T : Type*} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (x x' : T) : (kernelPairMatrix K x x').PosSemidef := by
  let f : Fin 2 → T := Fin.cases x (fun _ ↦ x')
  have h := ((hK.comp f) Finset.univ).submatrix (fun r : Fin 2 ↦ ⟨r, Finset.mem_univ r⟩)
  have heq : ((Matrix.of fun i j : ↥(Finset.univ : Finset (Fin 2)) ↦ K (f i.1) (f j.1)).submatrix
      (fun r : Fin 2 ↦ ⟨r, Finset.mem_univ r⟩)
      (fun r : Fin 2 ↦ ⟨r, Finset.mem_univ r⟩)) = kernelPairMatrix K x x' := by ext; rfl
  rwa [heq] at h
/-- Single-layer recursive NNGP kernel map sending a prior kernel `K : T → T → ℝ` to
`(x, x') ↦ σb ^ 2 + σw ^ 2 * ∫ z, ϕ (z 0) * ϕ (z 1) ∂N(0, kernelPairMatrix K x x')`. -/
noncomputable def nngpKernelStep (σb σw : ℝ) (ϕ : ℝ → ℝ) {T : Type*} (K : T → T → ℝ)
    (x x' : T) : ℝ :=
  σb ^ 2 + σw ^ 2 *
    ∫ z : EuclideanSpace ℝ (Fin 2), ϕ (z 0) * ϕ (z 1)
      ∂(multivariateGaussian 0 (kernelPairMatrix K x x'))
theorem nngpKernelStep_def (σb σw : ℝ) (ϕ : ℝ → ℝ) {T : Type*} (K : T → T → ℝ) (x x' : T) :
    nngpKernelStep σb σw ϕ K x x' = σb ^ 2 + σw ^ 2 *
      ∫ z : EuclideanSpace ℝ (Fin 2), ϕ (z 0) * ϕ (z 1)
        ∂(multivariateGaussian 0 (kernelPairMatrix K x x')) := rfl
/-- Depth-indexed neural-network Gaussian-process covariance kernel on `Fin d → ℝ` using 1-based
layer indexing (`0` and `1` return `nngpBaseKernel σb σw`, and `l + 2` applies `nngpKernelStep` to
layer `l + 1`).

**Section 2.3 $l = 2$ Gaussian-$W^1$ convention**: In `main.tex` (line 220, Assumption (II)),
weights $W^l_{ij}$ may be drawn from any zero-mean distribution with variance
$\sigma_w^2 / M_{l-1}$. Because the input dimension $d$ is finite, the first-layer
pre-activation $z^1_i$ is a zero-mean Gaussian process with covariance `nngpBaseKernel σb σw` when
the first-layer weights $W^1_{ij}$ are Gaussian (whereas for non-Gaussian zero-mean $L^2$ weights
$W^1_{ij}$, the wide-$M_1$ layer-$2$ limiting covariance is
$\sigma_b^2 + \sigma_w^2 \mathbb{E}[\phi(z^1_i(x))\phi(z^1_i(x'))]$ under the exact non-Gaussian
law of $z^1_i$). For $l \ge 3$, $z^{l-1}_i$ is already the wide-layer Gaussian process limit by
the central limit theorem, so Eq. (9) holds unconditionally for $l \ge 3$ and for $l = 2$ when
$W^1_{ij}$ is Gaussian. -/
noncomputable def nngpLayerKernel (σb σw : ℝ) (ϕ : ℝ → ℝ) {d : ℕ} :
    ℕ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ
  | 0 => nngpBaseKernel σb σw
  | 1 => nngpBaseKernel σb σw
  | l + 2 => nngpKernelStep σb σw ϕ (nngpLayerKernel σb σw ϕ (l + 1))
@[simp, grind =] theorem nngpLayerKernel_zero (σb σw : ℝ) (ϕ : ℝ → ℝ) {d : ℕ} :
    nngpLayerKernel σb σw ϕ (d := d) 0 = nngpBaseKernel σb σw := rfl
@[simp, grind =] theorem nngpLayerKernel_one (σb σw : ℝ) (ϕ : ℝ → ℝ) {d : ℕ} :
    nngpLayerKernel σb σw ϕ (d := d) 1 = nngpBaseKernel σb σw := rfl
@[simp, grind =] theorem nngpLayerKernel_add_two (σb σw : ℝ) (ϕ : ℝ → ℝ) {d : ℕ} (l : ℕ) :
    nngpLayerKernel σb σw ϕ (d := d) (l + 2) =
      nngpKernelStep σb σw ϕ (nngpLayerKernel σb σw ϕ (l + 1)) := rfl
/-- For every 1-based layer index `l ≥ 1`, `nngpLayerKernel` at layer `l + 1` equals
`nngpKernelStep` applied to layer `l`. -/
theorem nngpLayerKernel_succ_of_one_le (σb σw : ℝ) (ϕ : ℝ → ℝ) {d l : ℕ} (hl : 1 ≤ l) :
    nngpLayerKernel σb σw ϕ (d := d) (l + 1) =
      nngpKernelStep σb σw ϕ (nngpLayerKernel σb σw ϕ l) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hl; rfl

private lemma fin_cases_apply_comm {T Ω : Type*} (z : T → Ω → ℝ) (x x' : T) (ω : Ω) (r : Fin 2) :
    Fin.cases (z x ω) (fun _ ↦ z x' ω) r = z (Fin.cases x (fun _ ↦ x') r) ω := by
  fin_cases r <;> rfl
/-- `HasLaw` identification of the two-point marginal of a zero-mean Gaussian process `z` with
`multivariateGaussian 0 (kernelPairMatrix K x x')`. -/
theorem hasLaw_pair_multivariateGaussian_kernelPairMatrix {T Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : T → Ω → ℝ} {K : T → T → ℝ}
    (hz : IsGaussianProcess z P) (hm : ∀ t, ∫ ω, z t ω ∂P = 0)
    (hcov : ∀ s t, cov[z s, z t; P] = K s t) (x x' : T) :
    HasLaw (fun ω ↦ toLp 2 (Fin.cases (z x ω) (fun _ ↦ z x' ω)))
      (multivariateGaussian 0 (kernelPairMatrix K x x')) P := by
  have : IsProbabilityMeasure P := hz.isProbabilityMeasure
  have hK : IsCovarianceKernel K :=
    (show K = fun s t ↦ cov[z s, z t; P] from by ext s t; exact (hcov s t).symm) ▸
      isCovarianceKernel_covariance P fun t ↦ (hz.hasGaussianLaw_eval t).memLp_two
  let f : Fin 2 → T := Fin.cases x (fun _ ↦ x')
  let L : (↥(Finset.univ : Finset (Fin 2)) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun r : Fin 2 ↦ ContinuousLinearMap.proj (R := ℝ)
        (⟨r, Finset.mem_univ r⟩ : ↥(Finset.univ : Finset (Fin 2))))
  have hpair_eq :
      (fun ω ↦ (toLp 2 (Fin.cases (z x ω) (fun _ ↦ z x' ω)) : EuclideanSpace ℝ (Fin 2))) =
        L ∘ (fun ω ↦ (Finset.univ : Finset (Fin 2)).restrict ((z ∘ f) · ω)) := by
    ext ω r; exact fin_cases_apply_comm z x x' ω r
  have hgauss : HasGaussianLaw
      (fun ω ↦ (toLp 2 (Fin.cases (z x ω) (fun _ ↦ z x' ω)) : EuclideanSpace ℝ (Fin 2))) P := by
    rw [hpair_eq]; exact ((hz.comp_right f).hasGaussianLaw Finset.univ).map L
  refine hasLaw_multivariateGaussian_zero_of_hasGaussianLaw (posSemidef_kernelPairMatrix hK x x')
    hgauss ?_ fun r s ↦ ?_
  · rw [hpair_eq]
    have hres_eq : (fun ω ↦ (Finset.univ : Finset (Fin 2)).restrict ((z ∘ f) · ω)) =
        fun ω (q : ↥(Finset.univ : Finset (Fin 2))) ↦ z (f q.1) ω := rfl
    change ∫ ω, L ((Finset.univ : Finset (Fin 2)).restrict ((z ∘ f) · ω)) ∂P = 0
    rw [L.integral_comp_comm ((hz.comp_right f).hasGaussianLaw Finset.univ).integrable, hres_eq]
    have hzero : ∫ ω, (fun q : ↥(Finset.univ : Finset (Fin 2)) ↦ z (f q.1) ω) ∂P = 0 := by
      ext q
      rw [eval_integral (fun s : ↥(Finset.univ : Finset (Fin 2)) ↦
        (hz.hasGaussianLaw_eval (f s.1)).integrable), hm (f q.1), Pi.zero_apply]
    rw [hzero, map_zero]
  · simp only [fin_cases_apply_comm, hcov (f r) (f s), kernelPairMatrix_apply, f]

/-- If `z : T → Ω → ℝ` is a zero-mean Gaussian process under `P` with covariance `K`, then for
every pair of inputs `x, x' : T`, the pushforward of `P` under
`ω ↦ toLp 2 (Fin.cases (z x ω) (fun _ ↦ z x' ω))` is
`multivariateGaussian 0 (kernelPairMatrix K x x')`. -/
theorem map_pair_eq_multivariateGaussian_kernelPairMatrix {T Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : T → Ω → ℝ} {K : T → T → ℝ}
    (hz : IsGaussianProcess z P) (hm : ∀ t, ∫ ω, z t ω ∂P = 0)
    (hcov : ∀ s t, cov[z s, z t; P] = K s t) (x x' : T) :
    P.map (fun ω ↦ toLp 2 (Fin.cases (z x ω) (fun _ ↦ z x' ω))) =
      multivariateGaussian 0 (kernelPairMatrix K x x') :=
  (hasLaw_pair_multivariateGaussian_kernelPairMatrix hz hm hcov x x').map_eq

/-- **Gaussian-process expectation identity for `nngpKernelStep`**: for any zero-mean Gaussian
process `z : T → Ω → ℝ` with covariance `K` and any Borel measurable activation `ϕ : ℝ → ℝ`,
`nngpKernelStep σb σw ϕ K x x'` equals `σb ^ 2 + σw ^ 2 * ∫ ω, ϕ (z x ω) * ϕ (z x' ω) ∂P`. -/
theorem nngpKernelStep_eq_integral_of_isGaussianProcess {T Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : T → Ω → ℝ} {K : T → T → ℝ} (σb σw : ℝ) {ϕ : ℝ → ℝ}
    (hz : IsGaussianProcess z P) (hm : ∀ t, ∫ ω, z t ω ∂P = 0)
    (hcov : ∀ s t, cov[z s, z t; P] = K s t) (hϕ : Measurable ϕ) (x x' : T) :
    nngpKernelStep σb σw ϕ K x x' = σb ^ 2 + σw ^ 2 * ∫ ω, ϕ (z x ω) * ϕ (z x' ω) ∂P := by
  have hlaw := hasLaw_pair_multivariateGaussian_kernelPairMatrix hz hm hcov x x'
  have hg_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦ ϕ (u 0) * ϕ (u 1)) :=
    (hϕ.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable).mul
      (hϕ.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable)
  rw [nngpKernelStep_def, ← hlaw.integral_comp hg_meas.aestronglyMeasurable]; rfl

/-- Square-integrable version of `nngpKernelStep_eq_integral_of_isGaussianProcess`: when
`ω ↦ ϕ (z x ω)` and `ω ↦ ϕ (z x' ω)` belong to `L²(P)`, both product integrands are genuinely
Bochner integrable and `nngpKernelStep σb σw ϕ K x x'` equals
`σb ^ 2 + σw ^ 2 * ∫ ω, ϕ (z x ω) * ϕ (z x' ω) ∂P`. -/
theorem integrable_and_nngpKernelStep_eq_integral_of_isGaussianProcess
    {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {z : T → Ω → ℝ} {K : T → T → ℝ}
    (σb σw : ℝ) {ϕ : ℝ → ℝ}
    (hz : IsGaussianProcess z P) (hm : ∀ t, ∫ ω, z t ω ∂P = 0)
    (hcov : ∀ s t, cov[z s, z t; P] = K s t) (hϕ : Measurable ϕ)
    {x x' : T} (hϕx : MemLp (fun ω ↦ ϕ (z x ω)) 2 P)
    (hϕx' : MemLp (fun ω ↦ ϕ (z x' ω)) 2 P) :
    Integrable (fun ω ↦ ϕ (z x ω) * ϕ (z x' ω)) P ∧
      Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦ ϕ (u 0) * ϕ (u 1))
        (multivariateGaussian 0 (kernelPairMatrix K x x')) ∧
      nngpKernelStep σb σw ϕ K x x' = σb ^ 2 + σw ^ 2 * ∫ ω, ϕ (z x ω) * ϕ (z x' ω) ∂P := by
  have hintP : Integrable (fun ω ↦ ϕ (z x ω) * ϕ (z x' ω)) P := hϕx.integrable_mul hϕx'
  have hlaw := hasLaw_pair_multivariateGaussian_kernelPairMatrix hz hm hcov x x'
  have hg_meas : Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦ ϕ (u 0) * ϕ (u 1)) :=
    (hϕ.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable).mul
      (hϕ.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable)
  have hintG : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦ ϕ (u 0) * ϕ (u 1))
      (multivariateGaussian 0 (kernelPairMatrix K x x')) := by
    rw [← hlaw.map_eq]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hlaw.aemeasurable).mpr hintP
  exact ⟨hintP, hintG, nngpKernelStep_eq_integral_of_isGaussianProcess σb σw hz hm hcov hϕ x x'⟩

/-- The raw second-moment kernel `(s, t) ↦ ∫ ω, Y s ω * Y t ω ∂P` of any `L²(P)` family
`Y : T → Ω → ℝ` is a symmetric positive-semidefinite covariance kernel. -/
theorem isCovarianceKernel_secondMoment {T Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Y : T → Ω → ℝ} (hY : ∀ t, MemLp (Y t) 2 P) :
    IsCovarianceKernel (fun s t ↦ ∫ ω, Y s ω * Y t ω ∂P) := fun I ↦ by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j ↦ by
    simp only [Matrix.of_apply, star_trivial, mul_comm (Y j.1 _)]) fun c ↦ ?_
  have hp (i j : I) : Integrable (fun ω ↦ c i * c j * (Y i.1 ω * Y j.1 ω)) P :=
    ((hY i.1).integrable_mul (hY j.1)).const_mul (c i * c j)
  have hq : star c ⬝ᵥ ((Matrix.of fun i j : I ↦ ∫ ω, Y i.1 ω * Y j.1 ω ∂P) *ᵥ c) =
      ∫ ω, (∑ i : I, c i * Y i.1 ω) ^ 2 ∂P := by
    have hpt (ω : Ω) : (∑ i : I, c i * Y i.1 ω) ^ 2 =
        ∑ i : I, ∑ j : I, c i * c j * (Y i.1 ω * Y j.1 ω) := by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hpt]; rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hp i j]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, integral_finsetSum Finset.univ fun j _ ↦ hp i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  exact hq ▸ integral_nonneg fun _ ↦ sq_nonneg _
/-- Any measurable function `ϕ : ℝ → ℝ` of at most linear growth maps every Gaussian random
variable `Z : Ω → ℝ` into `L²(P)`. -/
theorem memLp_two_comp_of_linear_growth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) {ϕ : ℝ → ℝ} (hϕ_meas : Measurable ϕ)
    (hϕ_growth : ∃ C ≥ 0, ∀ u, |ϕ u| ≤ C * (1 + |u|)) : MemLp (fun ω ↦ ϕ (Z ω)) 2 P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  obtain ⟨C, _, hC⟩ := hϕ_growth
  exact (((memLp_const (1 : ℝ)).add hZ.memLp_two.norm).const_mul C).mono'
    (hϕ_meas.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
    (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (hC (Z ω)))

/-- `Real.tanh` is Borel measurable and satisfies `|Real.tanh u| ≤ 1 * (1 + |u|)`. -/
theorem measurable_and_linear_growth_tanh :
    Measurable Real.tanh ∧ ∃ C ≥ 0, ∀ u : ℝ, |Real.tanh u| ≤ C * (1 + |u|) :=
  ⟨(NeuralNetwork.contDiff_tanh (k := 0)).continuous.measurable, 1, zero_le_one,
    fun u ↦ by linarith [abs_tanh_le_one u, abs_nonneg u]⟩
/-- `NeuralNetwork.relu` is Borel measurable and satisfies
`|NeuralNetwork.relu u| ≤ 1 * (1 + |u|)`. -/
theorem measurable_and_linear_growth_relu :
    Measurable NeuralNetwork.relu ∧
      ∃ C ≥ 0, ∀ u : ℝ, |NeuralNetwork.relu u| ≤ C * (1 + |u|) := by
  refine ⟨NeuralNetwork.measurable_relu, 1, zero_le_one, fun u ↦ ?_⟩
  rw [NeuralNetwork.relu_def]
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu, abs_of_nonneg hu]; linarith
  · rw [max_eq_right hu, abs_zero]; linarith [abs_nonneg u]
/-- `id : ℝ → ℝ` is Borel measurable and satisfies `|id u| ≤ 1 * (1 + |u|)`. -/
theorem measurable_and_linear_growth_id :
    Measurable (id : ℝ → ℝ) ∧ ∃ C ≥ 0, ∀ u : ℝ, |(id : ℝ → ℝ) u| ≤ C * (1 + |u|) :=
  ⟨measurable_id, 1, zero_le_one, fun u ↦ by simp⟩
/-- **Covariance-kernel preservation under `nngpKernelStep`**: if `K : T → T → ℝ` is a covariance
kernel and `ϕ : ℝ → ℝ` is Borel measurable with at most linear growth, then
`nngpKernelStep σb σw ϕ K` is also a covariance kernel on `T`. -/
theorem isCovarianceKernel_nngpKernelStep {T : Type*} (σb σw : ℝ) {ϕ : ℝ → ℝ}
    (hϕ_meas : Measurable ϕ) (hϕ_growth : ∃ C ≥ 0, ∀ u, |ϕ u| ≤ C * (1 + |u|))
    {K : T → T → ℝ} (hK : IsCovarianceKernel K) :
    IsCovarianceKernel (nngpKernelStep σb σw ϕ K) := by
  let P := gaussianProcessLaw 0 K hK
  have hz := isGaussianProcess_eval_gaussianProcessLaw 0 K hK
  have hY : ∀ t : T, MemLp (fun ω : T → ℝ ↦ ϕ (ω t)) 2 P := fun t ↦
    memLp_two_comp_of_linear_growth (hz.hasGaussianLaw_eval t) hϕ_meas hϕ_growth
  have heq : nngpKernelStep σb σw ϕ K =
      fun x x' : T ↦ σb ^ 2 + σw ^ 2 * ∫ ω, ϕ (ω x) * ϕ (ω x') ∂P := by
    ext x x'
    exact nngpKernelStep_eq_integral_of_isGaussianProcess σb σw hz
      (integral_eval_gaussianProcessLaw 0 K hK) (covariance_eval_gaussianProcessLaw 0 K hK)
      hϕ_meas x x'
  exact heq ▸ (isCovarianceKernel_const (sq_nonneg σb)).add
    ((isCovarianceKernel_secondMoment P hY).smul (sq_nonneg σw))
/-- **Covariance-kernel preservation across all network depths**: for any measurable activation
`ϕ : ℝ → ℝ` of at most linear growth, `nngpLayerKernel σb σw ϕ l` is a covariance kernel on
`Fin d → ℝ` for every layer index `l : ℕ`. -/
theorem isCovarianceKernel_nngpLayerKernel (σb σw : ℝ) {ϕ : ℝ → ℝ}
    (hϕ_meas : Measurable ϕ) (hϕ_growth : ∃ C ≥ 0, ∀ u, |ϕ u| ≤ C * (1 + |u|))
    {d : ℕ} (l : ℕ) : IsCovarianceKernel (nngpLayerKernel σb σw ϕ (d := d) l) := by
  induction l with
  | zero => exact isCovarianceKernel_nngpBaseKernel σb σw
  | succ n ih =>
    cases n with
    | zero => exact isCovarianceKernel_nngpBaseKernel σb σw
    | succ _ => exact isCovarianceKernel_nngpKernelStep σb σw hϕ_meas hϕ_growth ih
/-- At every depth `l : ℕ`, the canonical coordinate process under
`gaussianProcessLaw 0 (nngpLayerKernel σb σw ϕ l)` is a zero-mean Gaussian process with covariance
kernel `nngpLayerKernel σb σw ϕ l`. -/
theorem isGaussianProcess_eval_nngpLayerKernel (σb σw : ℝ) {ϕ : ℝ → ℝ}
    (hϕ_meas : Measurable ϕ) (hϕ_growth : ∃ C ≥ 0, ∀ u, |ϕ u| ≤ C * (1 + |u|))
    {d : ℕ} (l : ℕ) :
    IsGaussianProcess (fun (x : Fin d → ℝ) (ω : (Fin d → ℝ) → ℝ) ↦ ω x)
      (gaussianProcessLaw 0 (nngpLayerKernel σb σw ϕ (d := d) l)
        (isCovarianceKernel_nngpLayerKernel σb σw hϕ_meas hϕ_growth l)) :=
  isGaussianProcess_eval_gaussianProcessLaw 0 (nngpLayerKernel σb σw ϕ l)
    (isCovarianceKernel_nngpLayerKernel σb σw hϕ_meas hϕ_growth l)
/-- **Recursive Gaussian-process kernel equation**: for every 1-based layer depth `l ≥ 1` and
measurable linear-growth activation `ϕ`, `nngpLayerKernel σb σw ϕ (l + 1) x x'` equals
`σb ^ 2 + σw ^ 2 * E_{z ~ GP(0, K^l)}[ϕ(z(x)) ϕ(z(x'))]` with genuinely integrable product
integrand. -/
theorem nngpLayerKernel_succ_eq_integral_gaussianProcessLaw (σb σw : ℝ) {ϕ : ℝ → ℝ}
    (hϕ_meas : Measurable ϕ) (hϕ_growth : ∃ C ≥ 0, ∀ u, |ϕ u| ≤ C * (1 + |u|))
    {d l : ℕ} (hl : 1 ≤ l) (x x' : Fin d → ℝ) :
    let hKl := isCovarianceKernel_nngpLayerKernel σb σw hϕ_meas hϕ_growth (d := d) l
    let Pl := gaussianProcessLaw 0 (nngpLayerKernel σb σw ϕ (d := d) l) hKl
    Integrable (fun ω : (Fin d → ℝ) → ℝ ↦ ϕ (ω x) * ϕ (ω x')) Pl ∧
      nngpLayerKernel σb σw ϕ (d := d) (l + 1) x x' =
        σb ^ 2 + σw ^ 2 * ∫ ω, ϕ (ω x) * ϕ (ω x') ∂Pl := by
  intro hKl Pl
  have hz := isGaussianProcess_eval_gaussianProcessLaw 0 _ hKl
  obtain ⟨hint, -, heq⟩ :=
    integrable_and_nngpKernelStep_eq_integral_of_isGaussianProcess σb σw hz
      (integral_eval_gaussianProcessLaw 0 _ hKl) (covariance_eval_gaussianProcessLaw 0 _ hKl)
      hϕ_meas
      (memLp_two_comp_of_linear_growth (hz.hasGaussianLaw_eval x) hϕ_meas hϕ_growth)
      (memLp_two_comp_of_linear_growth (hz.hasGaussianLaw_eval x') hϕ_meas hϕ_growth)
  exact ⟨hint, (congrFun (congrFun (nngpLayerKernel_succ_of_one_le σb σw ϕ hl) x) x').trans heq⟩

end RecursiveKernel

end ProbabilityTheory

end Papers.arxiv_2102_13403
