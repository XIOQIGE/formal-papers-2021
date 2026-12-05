module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyal Amir Awan, Renato L. G. Cavalcante,
   Zoran Utkovski, Slawomir Stanczak, "Set-Theoretic Learning for Detection in Cell-Less C-RAN
   Systems", arXiv:2103.11456 (v1), https://arxiv.org/abs/2103.11456. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BoundedRegularity
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Gaussian Kernel Subspace, Gram Matrix, and Closed-Form Convex Projections

Formalizes the finite-dimensional Gaussian kernel Hilbert subspace
`\mathcal{G} \subset L^2(\mathbb{R})`, its Gram matrix `\mathbf{G}`, the normal-equation
formula for orthogonal projection `P_{\mathcal{G}}`, and the three families of closed convex
constraint sets `C_q` (sample-interval probability slabs), `C_{Q+1}` (bounded-support
normalization hyperplane), and `C_{Q+2}` (non-negative Gaussian weight cone), together with their
closed-form orthogonal projections and the quadratic program characterization of `P_{C_{Q+2}}`.

## Main declarations

- `Papers.arxiv_2103_11456.L2Real`: the real Hilbert space `L^2(\mathbb{R}, \mathrm{vol})`.
- `Papers.arxiv_2103_11456.gaussianKernelVal`,
  `Papers.arxiv_2103_11456.gaussianKernelVal_eq`, and
  `Papers.arxiv_2103_11456.continuous_gaussianKernelVal`: explicit pointwise evaluation
  `\kappa(x, c) = (2\pi\sigma^2)^{-1/2} \exp(-(x - c)^2 / (2\sigma^2))`, positivity, upper bound,
  and continuity of the Gaussian kernel.
- `Papers.arxiv_2103_11456.gaussianAtom`: the `L^2(\mathbb{R})` element representing the
  Gaussian kernel `\kappa(\cdot, c)` with bandwidth `\sigma > 0`.
- `Papers.arxiv_2103_11456.inner_gaussianAtom`: closed-form Gaussian inner product
  `\langle \kappa(\cdot, c_1), \kappa(\cdot, c_2) \rangle_{L^2} =
  (4\pi\sigma^2)^{-1/2} \exp(-(c_1 - c_2)^2 / (4\sigma^2))`.
- `Papers.arxiv_2103_11456.gaussianSubspace` and
  `Papers.arxiv_2103_11456.isClosed_gaussianSubspace`: finite-dimensional closed subspace
  `\mathcal{G} = \mathrm{span}\{\kappa(\cdot, x_1), \dots, \kappa(\cdot, x_N)\} \subset
  L^2(\mathbb{R})` and its closedness in `L^2(\mathbb{R})`.
- `Papers.arxiv_2103_11456.gaussianSubspaceEval`,
  `Papers.arxiv_2103_11456.continuous_gaussianSubspaceEval`,
  `Papers.arxiv_2103_11456.gaussianSubspaceEval_eq_of_eq`,
  `Papers.arxiv_2103_11456.exists_uniform_bound_gaussianSubspaceEval`, and
  `Papers.arxiv_2103_11456.tendsto_gaussianSubspaceEval_of_tendsto`: canonical continuous
  pointwise evaluation `\varphi(t) = \sum_{i=1}^N w_i \kappa(t, x_i)` on `\mathcal{G}`,
  uniqueness independent of weight representation, uniform norm-to-supremum bound, and pointwise
  convergence from `\mathcal{G}`-norm convergence.
- `Papers.arxiv_2103_11456.gramMatrix`, `Papers.arxiv_2103_11456.gramMatrix_nonneg`,
  `Papers.arxiv_2103_11456.gramMatrix_posSemidef`,
  `Papers.arxiv_2103_11456.projGaussianSubspace_eq_sum_of_gramMatrix_mulVec`, and
  `Papers.arxiv_2103_11456.exists_gramMatrix_mulVec_eq_projGaussianSubspace`: entrywise
  non-negative positive semidefinite Gram matrix
  `\mathbf{G} \in \mathbb{R}_{\ge 0}^{N \times N}` and normal-equation formula for
  `P_{\mathcal{G}}(h)`.
- `Papers.arxiv_2103_11456.sampleIntervalSet`,
  `Papers.arxiv_2103_11456.inner_projGaussianSubspace_intervalIndicatorL2`,
  `Papers.arxiv_2103_11456.
    inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval`,
  `Papers.arxiv_2103_11456.projGaussianSubspace_intervalIndicatorL2_ne_zero`, and
  `Papers.arxiv_2103_11456.nearestPointProj_sampleIntervalSet`: closed convex sample-interval
  slab `C_q`, its Lebesgue integral representation, nondegeneracy, and closed-form projection.
- `Papers.arxiv_2103_11456.normalizationSet`,
  `Papers.arxiv_2103_11456.inner_projGaussianSubspace_supportIndicatorL2`,
  `Papers.arxiv_2103_11456.
    inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval`,
  and `Papers.arxiv_2103_11456.nearestPointProj_normalizationSet`: closed convex normalization
  hyperplane `C_{Q+1}`, its set-integral representation, and its closed-form orthogonal projection.

## Source correspondence

Anchored to `daniyal_globalSip_two.tex` (`arXiv:2103.11456v1`):

- ``: `Papers.arxiv_2103_11456.L2Real`,
  `Papers.arxiv_2103_11456.gaussianKernelVal`, `Papers.arxiv_2103_11456.gaussianKernelVal_eq`,
  `Papers.arxiv_2103_11456.continuous_gaussianKernelVal`,
  `Papers.arxiv_2103_11456.gaussianAtom`, `Papers.arxiv_2103_11456.inner_gaussianAtom`,
  `Papers.arxiv_2103_11456.gaussianSubspace`,
  `Papers.arxiv_2103_11456.isClosed_gaussianSubspace`,
  `Papers.arxiv_2103_11456.gaussianSubspaceEval`,
  `Papers.arxiv_2103_11456.continuous_gaussianSubspaceEval`,
  `Papers.arxiv_2103_11456.gaussianSubspaceEval_eq_of_eq`,
  `Papers.arxiv_2103_11456.exists_uniform_bound_gaussianSubspaceEval`,
  `Papers.arxiv_2103_11456.tendsto_gaussianSubspaceEval_of_tendsto`,
  `Papers.arxiv_2103_11456.gramMatrix`, `Papers.arxiv_2103_11456.gramMatrix_nonneg`,
  `Papers.arxiv_2103_11456.gramMatrix_posSemidef`,
  `Papers.arxiv_2103_11456.projGaussianSubspace_eq_sum_of_gramMatrix_mulVec`,
  `Papers.arxiv_2103_11456.exists_gramMatrix_mulVec_eq_projGaussianSubspace`.
- ``: `Papers.arxiv_2103_11456.intervalIndicatorL2`,
  `Papers.arxiv_2103_11456.inner_projGaussianSubspace_intervalIndicatorL2`,
  `Papers.arxiv_2103_11456.
    inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval`,
  `Papers.arxiv_2103_11456.projGaussianSubspace_intervalIndicatorL2_ne_zero`,
  `Papers.arxiv_2103_11456.sampleIntervalSet`,
  `Papers.arxiv_2103_11456.nearestPointProj_sampleIntervalSet`.
- ``: `Papers.arxiv_2103_11456.supportIndicatorL2`,
  `Papers.arxiv_2103_11456.inner_projGaussianSubspace_supportIndicatorL2`,
  `Papers.arxiv_2103_11456.
    inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval`,
  `Papers.arxiv_2103_11456.normalizationSet`,
  `Papers.arxiv_2103_11456.nearestPointProj_normalizationSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11456

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Ambient Hilbert Space `L²(ℝ)` and Gaussian Kernel Atoms -/

/-- The real Hilbert space `L²(ℝ)` with respect to Lebesgue measure. -/
abbrev L2Real : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)

/-- Non-negative variance parameter `σ² : ℝ≥0` associated with bandwidth `σ : ℝ`. -/
noncomputable def gaussianVar (σ : ℝ) : ℝ≥0 :=
  Real.toNNReal (σ ^ 2)

/-- Definitional unfolding for `gaussianVar`. -/
theorem gaussianVar_def (σ : ℝ) : gaussianVar σ = Real.toNNReal (σ ^ 2) :=
  rfl

/-- `gaussianVar σ` is nonzero whenever `0 < σ`. -/
theorem gaussianVar_ne_zero {σ : ℝ} (hσ : 0 < σ) : gaussianVar σ ≠ 0 := by
  rw [gaussianVar_def, ne_eq, Real.toNNReal_eq_zero]
  exact not_le.mpr (sq_pos_of_pos hσ)

/-- Every real Gaussian PDF `gaussianPDFReal μ v` belongs to `L²(ℝ)`. -/
theorem memLp_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) :
    MemLp (gaussianPDFReal μ v) 2 volume := by
  rw [memLp_two_iff_integrable_sq
    (stronglyMeasurable_gaussianPDFReal μ v).aestronglyMeasurable]
  have hbound : ∀ x : ℝ,
      ‖gaussianPDFReal μ v x ^ 2‖ ≤ (√(2 * π * v))⁻¹ * gaussianPDFReal μ v x := by
    intro x
    have hnn : 0 ≤ gaussianPDFReal μ v x := gaussianPDFReal_nonneg μ v x
    have hle : gaussianPDFReal μ v x ≤ (√(2 * π * v))⁻¹ := by
      rw [gaussianPDFReal_def]
      have hexp : rexp (-(x - μ) ^ 2 / (2 * v)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      calc (√(2 * π * v))⁻¹ * rexp (-(x - μ) ^ 2 / (2 * v))
          ≤ (√(2 * π * v))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = (√(2 * π * v))⁻¹ := mul_one _
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hle hnn
  exact ((integrable_gaussianPDFReal μ v).const_mul (√(2 * π * v))⁻¹).mono'
    ((stronglyMeasurable_gaussianPDFReal μ v).pow 2).aestronglyMeasurable
    (ae_of_all _ hbound)

/-- Gaussian kernel function `κ(·, c)` with bandwidth `σ` viewed as an element of `L²(ℝ)`. -/
noncomputable def gaussianAtom (σ : ℝ) (c : ℝ) : L2Real :=
  (memLp_gaussianPDFReal c (gaussianVar σ)).toLp (gaussianPDFReal c (gaussianVar σ))

/-- Almost-everywhere equality between `gaussianAtom σ c` and
`gaussianPDFReal c (gaussianVar σ)`. -/
theorem coeFn_gaussianAtom (σ : ℝ) (c : ℝ) :
    (gaussianAtom σ c : ℝ → ℝ) =ᵐ[volume] gaussianPDFReal c (gaussianVar σ) :=
  MemLp.coeFn_toLp _

/-- Explicit pointwise Gaussian kernel evaluation `κ(x, c)` with bandwidth `σ`. -/
noncomputable def gaussianKernelVal (σ c x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal c (gaussianVar σ) x

/-- Pointwise definitional unfolding for `gaussianKernelVal`. -/
@[simp]
theorem gaussianKernelVal_def (σ c x : ℝ) :
    gaussianKernelVal σ c x = ProbabilityTheory.gaussianPDFReal c (gaussianVar σ) x :=
  rfl

/-- Closed-form formula `κ(x, c) = (2πσ²)^{-1/2} exp(-(x - c)² / (2σ²))` for `0 < σ`. -/
theorem gaussianKernelVal_eq {σ : ℝ} (hσ : 0 < σ) (c x : ℝ) :
    gaussianKernelVal σ c x =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - c) ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianKernelVal_def, gaussianPDFReal_def, gaussianVar_def,
    Real.coe_toNNReal _ (sq_pos_of_pos hσ).le]

/-- Strict positivity of `gaussianKernelVal σ c x` whenever `0 < σ`. -/
theorem gaussianKernelVal_pos {σ : ℝ} (hσ : 0 < σ) (c x : ℝ) :
    0 < gaussianKernelVal σ c x :=
  gaussianPDFReal_pos c (gaussianVar σ) x (gaussianVar_ne_zero hσ)

/-- Non-negativity of `gaussianKernelVal σ c x`. -/
theorem gaussianKernelVal_nonneg (σ c x : ℝ) : 0 ≤ gaussianKernelVal σ c x :=
  gaussianPDFReal_nonneg c (gaussianVar σ) x

/-- Uniform upper bound `κ(x, c) ≤ (2π σ²)^{-1/2}` on `gaussianKernelVal`. -/
theorem gaussianKernelVal_le (σ c x : ℝ) :
    gaussianKernelVal σ c x ≤ (Real.sqrt (2 * Real.pi * (gaussianVar σ : ℝ)))⁻¹ := by
  rw [gaussianKernelVal_def, gaussianPDFReal_def]
  have hexp : Real.exp (-(x - c) ^ 2 / (2 * (gaussianVar σ : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  exact (mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq
    (mul_one _)

/-- Continuity of `x ↦ gaussianKernelVal σ c x`. -/
theorem continuous_gaussianKernelVal (σ c : ℝ) : Continuous (gaussianKernelVal σ c) := by
  have hfn : gaussianKernelVal σ c = fun x : ℝ ↦
      (Real.sqrt (2 * Real.pi * (gaussianVar σ : ℝ)))⁻¹ *
        Real.exp (-(x - c) ^ 2 / (2 * (gaussianVar σ : ℝ))) := by
    ext x
    rw [gaussianKernelVal_def, gaussianPDFReal_def]
  rw [hfn]
  exact continuous_const.mul
    (Real.continuous_exp.comp (((continuous_id.sub continuous_const).pow 2).neg.div_const _))

private lemma gaussianPDFReal_mul_gaussianPDFReal {σ : ℝ} (hσ : 0 < σ) (c₁ c₂ x : ℝ) :
    gaussianPDFReal c₁ (gaussianVar σ) x * gaussianPDFReal c₂ (gaussianVar σ) x =
      gaussianPDFReal c₂ (Real.toNNReal (2 * σ ^ 2)) c₁ *
        gaussianPDFReal ((c₁ + c₂) / 2) (Real.toNNReal (σ ^ 2 / 2)) x := by
  simp only [gaussianPDFReal, gaussianVar, Real.coe_toNNReal _ (by positivity : 0 ≤ σ ^ 2),
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * σ ^ 2),
    Real.coe_toNNReal _ (by positivity : 0 ≤ σ ^ 2 / 2)]
  have hpi : 0 < π := Real.pi_pos
  have hsqrt1 : √(2 * π * σ ^ 2) * √(2 * π * σ ^ 2) = 2 * π * σ ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  have hsqrt2 : √(2 * π * (2 * σ ^ 2)) * √(2 * π * (σ ^ 2 / 2)) = 2 * π * σ ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : (2 * π * (2 * σ ^ 2)) * (2 * π * (σ ^ 2 / 2)) = (2 * π * σ ^ 2) ^ 2 := by ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  have hpref :
      (√(2 * π * σ ^ 2))⁻¹ * (√(2 * π * σ ^ 2))⁻¹ =
        (√(2 * π * (2 * σ ^ 2)))⁻¹ * (√(2 * π * (σ ^ 2 / 2)))⁻¹ := by
    rw [← mul_inv, ← mul_inv, hsqrt1, hsqrt2]
  have hexp_eq :
      -(x - c₁) ^ 2 / (2 * σ ^ 2) + -(x - c₂) ^ 2 / (2 * σ ^ 2) =
        -(c₁ - c₂) ^ 2 / (2 * (2 * σ ^ 2)) + -(x - (c₁ + c₂) / 2) ^ 2 / (2 * (σ ^ 2 / 2)) := by
    field_simp
    ring
  calc (√(2 * π * σ ^ 2))⁻¹ * rexp (-(x - c₁) ^ 2 / (2 * σ ^ 2)) *
        ((√(2 * π * σ ^ 2))⁻¹ * rexp (-(x - c₂) ^ 2 / (2 * σ ^ 2)))
      = ((√(2 * π * σ ^ 2))⁻¹ * (√(2 * π * σ ^ 2))⁻¹) *
          (rexp (-(x - c₁) ^ 2 / (2 * σ ^ 2)) * rexp (-(x - c₂) ^ 2 / (2 * σ ^ 2))) := by ring
    _ = ((√(2 * π * (2 * σ ^ 2)))⁻¹ * (√(2 * π * (σ ^ 2 / 2)))⁻¹) *
          rexp (-(x - c₁) ^ 2 / (2 * σ ^ 2) + -(x - c₂) ^ 2 / (2 * σ ^ 2)) := by
          rw [hpref, ← Real.exp_add]
    _ = ((√(2 * π * (2 * σ ^ 2)))⁻¹ * (√(2 * π * (σ ^ 2 / 2)))⁻¹) *
          (rexp (-(c₁ - c₂) ^ 2 / (2 * (2 * σ ^ 2))) *
            rexp (-(x - (c₁ + c₂) / 2) ^ 2 / (2 * (σ ^ 2 / 2)))) := by
          rw [hexp_eq, Real.exp_add]
    _ = (√(2 * π * (2 * σ ^ 2)))⁻¹ * rexp (-(c₁ - c₂) ^ 2 / (2 * (2 * σ ^ 2))) *
          ((√(2 * π * (σ ^ 2 / 2)))⁻¹ *
            rexp (-(x - (c₁ + c₂) / 2) ^ 2 / (2 * (σ ^ 2 / 2)))) := by ring

/-- Closed-form `L²(ℝ)` inner product of two Gaussian kernel atoms with bandwidth `σ > 0`:
`⟪κ(·, c₁), κ(·, c₂)⟫ = gaussianPDFReal c₂ (2σ²) c₁`. -/
theorem inner_gaussianAtom {σ : ℝ} (hσ : 0 < σ) (c₁ c₂ : ℝ) :
    ⟪gaussianAtom σ c₁, gaussianAtom σ c₂⟫_ℝ =
      gaussianPDFReal c₂ (Real.toNNReal (2 * σ ^ 2)) c₁ := by
  rw [L2.inner_def]
  have hae :
      (fun x : ℝ ↦ ⟪(gaussianAtom σ c₁ : ℝ → ℝ) x, (gaussianAtom σ c₂ : ℝ → ℝ) x⟫_ℝ) =ᵐ[volume]
        fun x : ℝ ↦ gaussianPDFReal c₁ (gaussianVar σ) x *
          gaussianPDFReal c₂ (gaussianVar σ) x := by
    filter_upwards [coeFn_gaussianAtom σ c₁, coeFn_gaussianAtom σ c₂] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae]
  simp_rw [gaussianPDFReal_mul_gaussianPDFReal hσ c₁ c₂]
  have hv_ne : Real.toNNReal (σ ^ 2 / 2) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr (by positivity)
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one ((c₁ + c₂) / 2) hv_ne, mul_one]

/-- Every inner product of two Gaussian kernel atoms with `σ > 0` is strictly positive. -/
theorem inner_gaussianAtom_pos {σ : ℝ} (hσ : 0 < σ) (c₁ c₂ : ℝ) :
    0 < ⟪gaussianAtom σ c₁, gaussianAtom σ c₂⟫_ℝ := by
  rw [inner_gaussianAtom hσ c₁ c₂]
  refine gaussianPDFReal_pos c₂ _ c₁ ?_
  rw [ne_eq, Real.toNNReal_eq_zero]
  exact not_le.mpr (by positivity)

/-! ### Finite-Dimensional Gaussian Subspace `𝒢` and Gram Matrix `G` -/

/-- Closed finite-dimensional Gaussian kernel subspace
`𝒢 = span {κ(·, x₁), ..., κ(·, x_N)} ⊂ L²(ℝ)`. -/
noncomputable def gaussianSubspace {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) : Submodule ℝ L2Real :=
  Submodule.span ℝ (Set.range fun i : Fin N ↦ gaussianAtom σ (x i))

/-- Definitional unfolding for `gaussianSubspace`. -/
theorem gaussianSubspace_def {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) :
    gaussianSubspace σ x =
      Submodule.span ℝ (Set.range fun i : Fin N ↦ gaussianAtom σ (x i)) :=
  rfl

/-- `gaussianSubspace σ x` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalGaussianSubspace {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) :
    FiniteDimensional ℝ (gaussianSubspace σ x) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- `gaussianSubspace σ x` is a closed subspace of `L²(ℝ)`. -/
theorem isClosed_gaussianSubspace {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) :
    IsClosed ((gaussianSubspace σ x : Submodule ℝ L2Real) : Set L2Real) :=
  (gaussianSubspace σ x).isClosed_of_finiteDimensional

/-- Each generator `gaussianAtom σ (x i)` lies in `gaussianSubspace σ x`. -/
theorem gaussianAtom_mem_gaussianSubspace {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    gaussianAtom σ (x i) ∈ gaussianSubspace σ x :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Each generator `gaussianAtom σ (x i)` viewed as an element of `gaussianSubspace σ x`. -/
noncomputable def gaussianSubspaceGenerator {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    gaussianSubspace σ x :=
  ⟨gaussianAtom σ (x i), gaussianAtom_mem_gaussianSubspace σ x i⟩

/-- Orthogonal projection `P_𝒢 : L²(ℝ) →L[ℝ] 𝒢` onto the finite-dimensional Gaussian subspace. -/
noncomputable def projGaussianSubspace {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) :
    L2Real →L[ℝ] gaussianSubspace σ x :=
  (gaussianSubspace σ x).orthogonalProjectionOnto

/-- Definitional unfolding for `projGaussianSubspace`. -/
theorem projGaussianSubspace_def {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) :
    projGaussianSubspace σ x = (gaussianSubspace σ x).orthogonalProjectionOnto :=
  rfl

private lemma inner_projGaussianSubspace_eq {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (h : L2Real) (φ : gaussianSubspace σ x) :
    ⟪projGaussianSubspace σ x h, φ⟫_ℝ = ⟪h, (φ : L2Real)⟫_ℝ := by
  have horth := (gaussianSubspace σ x).starProjection_inner_eq_zero h (φ : L2Real) φ.2
  rw [Submodule.starProjection_apply, ← projGaussianSubspace_def, inner_sub_left,
    sub_eq_zero] at horth
  exact horth.symm

/-- Gram matrix `G ∈ ℝ^{N × N}` with entries `G_{i,j} = ⟪κ(·, x_i), κ(·, x_j)⟫_{L²}`. -/
noncomputable def gramMatrix {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪gaussianAtom σ (x i), gaussianAtom σ (x j)⟫_ℝ

/-- Entrywise evaluation of `gramMatrix`. -/
@[simp]
theorem gramMatrix_apply {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    gramMatrix σ x i j = ⟪gaussianAtom σ (x i), gaussianAtom σ (x j)⟫_ℝ :=
  rfl

/-- Closed-form entry of `gramMatrix` when `0 < σ`. -/
theorem gramMatrix_eq_gaussianPDFReal {N : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ)
    (i j : Fin N) :
    gramMatrix σ x i j = gaussianPDFReal (x j) (Real.toNNReal (2 * σ ^ 2)) (x i) :=
  inner_gaussianAtom hσ (x i) (x j)

/-- Every entry of `gramMatrix σ x` is strictly positive when `0 < σ`. -/
theorem gramMatrix_pos {N : ℕ} {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ) (i j : Fin N) :
    0 < gramMatrix σ x i j :=
  inner_gaussianAtom_pos hσ (x i) (x j)

/-- Every entry of `gramMatrix σ x` is non-negative for all `σ : ℝ`. -/
theorem gramMatrix_nonneg {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    0 ≤ gramMatrix σ x i j := by
  rw [gramMatrix_apply, L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [coeFn_gaussianAtom σ (x i), coeFn_gaussianAtom σ (x j)] with t ht₁ ht₂
  rw [ht₁, ht₂, RCLike.inner_apply, conj_trivial]
  exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

/-- Symmetry of `gramMatrix σ x`. -/
theorem gramMatrix_isSymm {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) : (gramMatrix σ x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gramMatrix_apply]
  exact real_inner_comm (gaussianAtom σ (x i)) (gaussianAtom σ (x j))

/-- Quadratic form identity `w ⬝ᵥ (G *ᵥ w) = ‖∑ i, w i • κ(·, x_i)‖_{L²}²`. -/
theorem dotProduct_gramMatrix_mulVec {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (w : Fin N → ℝ) :
    dotProduct w (Matrix.mulVec (gramMatrix σ x) w) =
      ‖∑ i : Fin N, w i • gaussianAtom σ (x i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (∑ i : Fin N, w i • gaussianAtom σ (x i)), sum_inner]
  simp only [dotProduct, Matrix.mulVec, gramMatrix_apply, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `gramMatrix σ x` is symmetric positive semidefinite. -/
theorem gramMatrix_posSemidef {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) :
    (gramMatrix σ x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨gramMatrix_isSymm σ x, fun w ↦ ?_⟩
  rw [star_trivial, dotProduct_gramMatrix_mulVec]
  exact sq_nonneg _

/-- Any solution `ζ : Fin N → ℝ` to the Gram normal equations
`G *ᵥ ζ = [⟪h, κ(·, x_i)⟫]_i` represents `P_𝒢(h)` as `∑ i, ζ i • κ(·, x_i)`. -/
theorem projGaussianSubspace_eq_sum_of_gramMatrix_mulVec {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (h : L2Real) (ζ : Fin N → ℝ)
    (hζ : Matrix.mulVec (gramMatrix σ x) ζ = fun i : Fin N ↦ ⟪h, gaussianAtom σ (x i)⟫_ℝ) :
    ((projGaussianSubspace σ x h : gaussianSubspace σ x) : L2Real) =
      ∑ i : Fin N, ζ i • gaussianAtom σ (x i) := by
  set ψ : L2Real := ∑ i : Fin N, ζ i • gaussianAtom σ (x i)
  have hψ_mem : ψ ∈ gaussianSubspace σ x :=
    Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (gaussianAtom_mem_gaussianSubspace σ x i)
  have horth : ∀ y ∈ gaussianSubspace σ x, ⟪h - ψ, y⟫_ℝ = 0 := by
    intro y hy
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
      (fun a u _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hy
    rcases hz with ⟨j, rfl⟩
    have hj : Matrix.mulVec (gramMatrix σ x) ζ j = ⟪h, gaussianAtom σ (x j)⟫_ℝ :=
      congr_fun hζ j
    rw [inner_sub_left, sub_eq_zero]
    symm
    calc ⟪ψ, gaussianAtom σ (x j)⟫_ℝ
        = ∑ i : Fin N, ζ i * ⟪gaussianAtom σ (x i), gaussianAtom σ (x j)⟫_ℝ := by
            simp only [ψ, sum_inner, inner_smul_left, RCLike.conj_to_real]
      _ = ∑ i : Fin N, gramMatrix σ x j i * ζ i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [gramMatrix_apply, real_inner_comm]
            ring
      _ = Matrix.mulVec (gramMatrix σ x) ζ j := rfl
      _ = ⟪h, gaussianAtom σ (x j)⟫_ℝ := hj
  have hstar :=
    (gaussianSubspace σ x).eq_starProjection_of_mem_of_inner_eq_zero hψ_mem horth
  rw [Submodule.starProjection_apply, ← projGaussianSubspace_def] at hstar
  exact hstar

/-- For every `h ∈ L²(ℝ)`, there exists a coefficient vector `ζ : Fin N → ℝ` solving the
Gram normal equations `G *ᵥ ζ = [⟪h, κ(·, x_i)⟫]_i` and representing `P_𝒢(h)`. -/
theorem exists_gramMatrix_mulVec_eq_projGaussianSubspace {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (h : L2Real) :
    ∃ ζ : Fin N → ℝ,
      Matrix.mulVec (gramMatrix σ x) ζ = (fun i : Fin N ↦ ⟪h, gaussianAtom σ (x i)⟫_ℝ) ∧
        ((projGaussianSubspace σ x h : gaussianSubspace σ x) : L2Real) =
          ∑ i : Fin N, ζ i • gaussianAtom σ (x i) := by
  have hmem : ((projGaussianSubspace σ x h : gaussianSubspace σ x) : L2Real) ∈
      Submodule.span ℝ (Set.range fun i : Fin N ↦ gaussianAtom σ (x i)) :=
    (projGaussianSubspace σ x h).2
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  rcases hmem with ⟨c, hc⟩
  have hsum_eq : (c.sum fun i a ↦ a • gaussianAtom σ (x i)) =
      ∑ i : Fin N, c i • gaussianAtom σ (x i) :=
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_smul _ _)
  refine ⟨fun i ↦ c i, ?_, ?_⟩
  · ext j
    have horth := inner_projGaussianSubspace_eq σ x h (gaussianSubspaceGenerator σ x j)
    calc Matrix.mulVec (gramMatrix σ x) (fun i ↦ c i) j
        = ∑ i : Fin N, ⟪gaussianAtom σ (x j), gaussianAtom σ (x i)⟫_ℝ * c i := rfl
      _ = ∑ i : Fin N, c i * ⟪gaussianAtom σ (x i), gaussianAtom σ (x j)⟫_ℝ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_comm, mul_comm]
      _ = ⟪∑ i : Fin N, c i • gaussianAtom σ (x i), gaussianAtom σ (x j)⟫_ℝ := by
            simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
      _ = ⟪((projGaussianSubspace σ x h : gaussianSubspace σ x) : L2Real),
            gaussianAtom σ (x j)⟫_ℝ := by
            rw [← hsum_eq, hc]
      _ = ⟪h, gaussianAtom σ (x j)⟫_ℝ := horth
  · rw [← hsum_eq, hc]

/-! ### Sample-Interval Slabs `C_q` and Normalization Hyperplane `C_{Q+1}` -/

/-- Indicator function `1_{[a, b]}` viewed in `L²(ℝ)`. -/
noncomputable def intervalIndicatorL2 (a b : ℝ) : L2Real :=
  (memLp_indicator_const (2 : ℝ≥0∞) measurableSet_Icc.nullMeasurableSet (1 : ℝ)
    (Or.inr measure_Icc_lt_top.ne)).toLp
    (Set.indicator (Set.Icc a b) fun _ : ℝ ↦ (1 : ℝ))

/-- Indicator function `1_S` of a bounded measurable support set `S ⊂ ℝ` viewed in `L²(ℝ)`. -/
noncomputable def supportIndicatorL2 (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) : L2Real :=
  (memLp_indicator_const (2 : ℝ≥0∞) hS_meas.nullMeasurableSet (1 : ℝ)
    (Or.inr hS_bdd.measure_lt_top.ne)).toLp
    (Set.indicator S fun _ : ℝ ↦ (1 : ℝ))

/-- For any `φ ∈ 𝒢` and `a ≤ b`, the inner product `⟪P_𝒢(1_{[a, b]}), φ⟫` equals the interval
integral `∫ t in a..b, (φ : ℝ → ℝ) t`. -/
theorem inner_projGaussianSubspace_intervalIndicatorL2 {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    {a b : ℝ} (hab : a ≤ b) (φ : gaussianSubspace σ x) :
    ⟪projGaussianSubspace σ x (intervalIndicatorL2 a b), φ⟫_ℝ =
      ∫ t in a..b, ((φ : L2Real) : ℝ → ℝ) t := by
  rw [inner_projGaussianSubspace_eq, L2.inner_def]
  have hae :
      (fun t : ℝ ↦ ⟪(intervalIndicatorL2 a b : ℝ → ℝ) t, ((φ : L2Real) : ℝ → ℝ) t⟫_ℝ) =ᵐ[volume]
        (Set.Icc a b).indicator fun t : ℝ ↦ ((φ : L2Real) : ℝ → ℝ) t := by
    filter_upwards [MemLp.coeFn_toLp
      (memLp_indicator_const (2 : ℝ≥0∞) measurableSet_Icc.nullMeasurableSet (1 : ℝ)
        (Or.inr measure_Icc_lt_top.ne))] with t ht
    simp only [intervalIndicatorL2]
    rw [ht, RCLike.inner_apply, conj_trivial]
    by_cases htIcc : t ∈ Set.Icc a b <;> simp [htIcc]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-- For any `φ ∈ 𝒢` and bounded measurable support `S ⊂ ℝ`, the inner product `⟪P_𝒢(1_S), φ⟫`
equals the set integral `∫ t in S, (φ : ℝ → ℝ) t`. -/
theorem inner_projGaussianSubspace_supportIndicatorL2 {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (S : Set ℝ) (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S)
    (φ : gaussianSubspace σ x) :
    ⟪projGaussianSubspace σ x (supportIndicatorL2 S hS_meas hS_bdd), φ⟫_ℝ =
      ∫ t in S, ((φ : L2Real) : ℝ → ℝ) t := by
  rw [inner_projGaussianSubspace_eq, L2.inner_def]
  have hae :
      (fun t : ℝ ↦ ⟪(supportIndicatorL2 S hS_meas hS_bdd : ℝ → ℝ) t,
        ((φ : L2Real) : ℝ → ℝ) t⟫_ℝ) =ᵐ[volume]
        S.indicator fun t : ℝ ↦ ((φ : L2Real) : ℝ → ℝ) t := by
    filter_upwards [MemLp.coeFn_toLp
      (memLp_indicator_const (2 : ℝ≥0∞) hS_meas.nullMeasurableSet (1 : ℝ)
        (Or.inr hS_bdd.measure_lt_top.ne))] with t ht
    simp only [supportIndicatorL2]
    rw [ht, RCLike.inner_apply, conj_trivial]
    by_cases htS : t ∈ S <;> simp [htS]
  rw [integral_congr_ae hae, integral_indicator hS_meas]

/-- Sample-interval convex constraint set
`C_q = {φ ∈ 𝒢 | P_q^L ≤ ⟪P_𝒢(1_{[a, b]}), φ⟫_𝒢 ≤ P_q^H}`. -/
def sampleIntervalSet {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (a b pL pH : ℝ) :
    Set (gaussianSubspace σ x) :=
  {φ | ⟪projGaussianSubspace σ x (intervalIndicatorL2 a b), φ⟫_ℝ ∈ Set.Icc pL pH}

/-- Characterization of membership in `sampleIntervalSet`. -/
@[simp, grind =]
theorem mem_sampleIntervalSet_iff {N : ℕ} {σ : ℝ} {x : Fin N → ℝ} {a b pL pH : ℝ}
    {φ : gaussianSubspace σ x} :
    φ ∈ sampleIntervalSet σ x a b pL pH ↔
      pL ≤ ⟪projGaussianSubspace σ x (intervalIndicatorL2 a b), φ⟫_ℝ ∧
        ⟪projGaussianSubspace σ x (intervalIndicatorL2 a b), φ⟫_ℝ ≤ pH :=
  Iff.rfl

/-- Each sample-interval set `C_q` is closed in `𝒢`. -/
theorem isClosed_sampleIntervalSet {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (a b pL pH : ℝ) :
    IsClosed (sampleIntervalSet σ x a b pL pH) :=
  isClosed_Icc.preimage (continuous_const.inner continuous_id)

/-- Each sample-interval set `C_q` is convex in `𝒢`. -/
theorem convex_sampleIntervalSet {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (a b pL pH : ℝ) :
    Convex ℝ (sampleIntervalSet σ x a b pL pH) := by
  intro φ₁ hφ₁ φ₂ hφ₂ c₁ c₂ hc₁ hc₂ hsum
  simp only [mem_sampleIntervalSet_iff] at hφ₁ hφ₂ ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  refine ⟨?_, ?_⟩
  · calc pL = c₁ * pL + c₂ * pL := by linear_combination -pL * hsum
      _ ≤ c₁ * ⟪projGaussianSubspace σ x (intervalIndicatorL2 a b), φ₁⟫_ℝ +
            c₂ * ⟪projGaussianSubspace σ x (intervalIndicatorL2 a b), φ₂⟫_ℝ := by
          gcongr
          · exact hφ₁.1
          · exact hφ₂.1
  · calc c₁ * ⟪projGaussianSubspace σ x (intervalIndicatorL2 a b), φ₁⟫_ℝ +
            c₂ * ⟪projGaussianSubspace σ x (intervalIndicatorL2 a b), φ₂⟫_ℝ
        ≤ c₁ * pH + c₂ * pH := by
          gcongr
          · exact hφ₁.2
          · exact hφ₂.2
      _ = pH := by linear_combination pH * hsum

/-- Nonemptiness of `C_q` whenever `pL ≤ pH` and `P_𝒢(1_{[a, b]}) ≠ 0`. -/
theorem nonempty_sampleIntervalSet {N : ℕ} {σ : ℝ} {x : Fin N → ℝ} {a b pL pH : ℝ}
    (hp : pL ≤ pH) (hu : projGaussianSubspace σ x (intervalIndicatorL2 a b) ≠ 0) :
    (sampleIntervalSet σ x a b pL pH).Nonempty := by
  set u := projGaussianSubspace σ x (intervalIndicatorL2 a b)
  refine ⟨(pL / ‖u‖ ^ 2) • u, ?_⟩
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  change ⟪u, (pL / ‖u‖ ^ 2) • u⟫_ℝ ∈ Set.Icc pL pH
  rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2]
  exact ⟨le_rfl, hp⟩

/-- Closed-form orthogonal projection `P_{C_q}(φ)` onto the sample-interval slab `C_q`
when `P_𝒢(1_{[a, b]}) ≠ 0` and `pL ≤ pH`. -/
theorem nearestPointProj_sampleIntervalSet {N : ℕ} {σ : ℝ} {x : Fin N → ℝ} {a b pL pH : ℝ}
    (hp : pL ≤ pH) (hu : projGaussianSubspace σ x (intervalIndicatorL2 a b) ≠ 0)
    (φ : gaussianSubspace σ x) :
    Metric.nearestPointProj (sampleIntervalSet σ x a b pL pH) φ =
      let u := projGaussianSubspace σ x (intervalIndicatorL2 a b)
      let qVal := ⟪u, φ⟫_ℝ
      if 0 < qVal - pH then φ - ((qVal - pH) / ‖u‖ ^ 2) • u
      else if qVal - pL < 0 then φ - ((qVal - pL) / ‖u‖ ^ 2) • u
      else φ := by
  set u := projGaussianSubspace σ x (intervalIndicatorL2 a b)
  set qVal := ⟪u, φ⟫_ℝ
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hu2_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hunp : φ ∈ Metric.unpSet (sampleIntervalSet σ x a b pL pH) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_sampleIntervalSet hp hu)
      (isClosed_sampleIntervalSet σ x a b pL pH) (convex_sampleIntervalSet σ x a b pL pH)]
    exact mem_univ φ
  symm
  refine Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_
  rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_sampleIntervalSet σ x a b pL pH)]
  dsimp only
  split_ifs with hgt hlt
  · refine ⟨?_, fun y hy ↦ ?_⟩
    · change ⟪u, φ - ((qVal - pH) / ‖u‖ ^ 2) • u⟫_ℝ ∈ Set.Icc pL pH
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2]
      have heq : qVal - (qVal - pH) = pH := by ring
      rw [heq]
      exact ⟨hp, le_rfl⟩
    · have hy' : pL ≤ ⟪u, y⟫_ℝ ∧ ⟪u, y⟫_ℝ ≤ pH := hy
      have hdiff : φ - (φ - ((qVal - pH) / ‖u‖ ^ 2) • u) = ((qVal - pH) / ‖u‖ ^ 2) • u := by abel
      rw [hdiff, inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_sub_right,
        inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2]
      have hpos : 0 ≤ (qVal - pH) / ‖u‖ ^ 2 := div_nonneg hgt.le hu2_pos.le
      have hle : ⟪u, y⟫_ℝ - (qVal - (qVal - pH)) ≤ 0 := by linarith [hy'.2]
      exact mul_nonpos_of_nonneg_of_nonpos hpos hle
  · refine ⟨?_, fun y hy ↦ ?_⟩
    · change ⟪u, φ - ((qVal - pL) / ‖u‖ ^ 2) • u⟫_ℝ ∈ Set.Icc pL pH
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2]
      have heq : qVal - (qVal - pL) = pL := by ring
      rw [heq]
      exact ⟨le_rfl, hp⟩
    · have hy' : pL ≤ ⟪u, y⟫_ℝ ∧ ⟪u, y⟫_ℝ ≤ pH := hy
      have hdiff : φ - (φ - ((qVal - pL) / ‖u‖ ^ 2) • u) = ((qVal - pL) / ‖u‖ ^ 2) • u := by abel
      rw [hdiff, inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_sub_right,
        inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2]
      have hneg : (qVal - pL) / ‖u‖ ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlt.le hu2_pos.le
      have hge : 0 ≤ ⟪u, y⟫_ℝ - (qVal - (qVal - pL)) := by linarith [hy'.1]
      exact mul_nonpos_of_nonpos_of_nonneg hneg hge
  · refine ⟨?_, fun y _ ↦ ?_⟩
    · change ⟪u, φ⟫_ℝ ∈ Set.Icc pL pH
      exact ⟨by linarith, by linarith⟩
    · simp only [sub_self, inner_zero_left, le_rfl]

/-- Normalization hyperplane `C_{Q+1} = {φ ∈ 𝒢 | ⟪P_𝒢(1_S), φ⟫_𝒢 = 1}` for bounded support `S`. -/
def normalizationSet {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (S : Set ℝ)
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) :
    Set (gaussianSubspace σ x) :=
  {φ | ⟪projGaussianSubspace σ x (supportIndicatorL2 S hS_meas hS_bdd), φ⟫_ℝ = 1}

/-- Characterization of membership in `normalizationSet`. -/
@[simp, grind =]
theorem mem_normalizationSet_iff {N : ℕ} {σ : ℝ} {x : Fin N → ℝ} {S : Set ℝ}
    {hS_meas : MeasurableSet S} {hS_bdd : Bornology.IsBounded S}
    {φ : gaussianSubspace σ x} :
    φ ∈ normalizationSet σ x S hS_meas hS_bdd ↔
      ⟪projGaussianSubspace σ x (supportIndicatorL2 S hS_meas hS_bdd), φ⟫_ℝ = 1 :=
  Iff.rfl

/-- The normalization set `C_{Q+1}` is closed in `𝒢`. -/
theorem isClosed_normalizationSet {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (S : Set ℝ)
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) :
    IsClosed (normalizationSet σ x S hS_meas hS_bdd) :=
  isClosed_singleton.preimage (continuous_const.inner continuous_id)

/-- The normalization set `C_{Q+1}` is convex in `𝒢`. -/
theorem convex_normalizationSet {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (S : Set ℝ)
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) :
    Convex ℝ (normalizationSet σ x S hS_meas hS_bdd) := by
  intro φ₁ hφ₁ φ₂ hφ₂ c₁ c₂ _ _ hsum
  simp only [mem_normalizationSet_iff] at hφ₁ hφ₂ ⊢
  rw [inner_add_right, inner_smul_right, inner_smul_right, hφ₁, hφ₂]
  linarith

/-- Nonemptiness of `C_{Q+1}` whenever `P_𝒢(1_S) ≠ 0`. -/
theorem nonempty_normalizationSet {N : ℕ} {σ : ℝ} {x : Fin N → ℝ} {S : Set ℝ}
    {hS_meas : MeasurableSet S} {hS_bdd : Bornology.IsBounded S}
    (hu : projGaussianSubspace σ x (supportIndicatorL2 S hS_meas hS_bdd) ≠ 0) :
    (normalizationSet σ x S hS_meas hS_bdd).Nonempty := by
  set u := projGaussianSubspace σ x (supportIndicatorL2 S hS_meas hS_bdd)
  refine ⟨(1 / ‖u‖ ^ 2) • u, ?_⟩
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  change ⟪u, (1 / ‖u‖ ^ 2) • u⟫_ℝ = 1
  rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2]

/-- Closed-form orthogonal projection `P_{C_{Q+1}}(φ)` onto the normalization hyperplane
when `P_𝒢(1_S) ≠ 0`. -/
theorem nearestPointProj_normalizationSet {N : ℕ} {σ : ℝ} {x : Fin N → ℝ} {S : Set ℝ}
    {hS_meas : MeasurableSet S} {hS_bdd : Bornology.IsBounded S}
    (hu : projGaussianSubspace σ x (supportIndicatorL2 S hS_meas hS_bdd) ≠ 0)
    (φ : gaussianSubspace σ x) :
    Metric.nearestPointProj (normalizationSet σ x S hS_meas hS_bdd) φ =
      let u := projGaussianSubspace σ x (supportIndicatorL2 S hS_meas hS_bdd)
      φ - ((⟪u, φ⟫_ℝ - 1) / ‖u‖ ^ 2) • u := by
  set u := projGaussianSubspace σ x (supportIndicatorL2 S hS_meas hS_bdd)
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hunp : φ ∈ Metric.unpSet (normalizationSet σ x S hS_meas hS_bdd) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex (nonempty_normalizationSet hu)
      (isClosed_normalizationSet σ x S hS_meas hS_bdd)
      (convex_normalizationSet σ x S hS_meas hS_bdd)]
    exact mem_univ φ
  symm
  refine Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_
  rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_normalizationSet σ x S hS_meas hS_bdd)]
  dsimp only
  refine ⟨?_, fun y hy ↦ ?_⟩
  · change ⟪u, φ - ((⟪u, φ⟫_ℝ - 1) / ‖u‖ ^ 2) • u⟫_ℝ = 1
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2]
    ring
  · have hy' : ⟪u, y⟫_ℝ = 1 := hy
    have hdiff : φ - (φ - ((⟪u, φ⟫_ℝ - 1) / ‖u‖ ^ 2) • u) =
        ((⟪u, φ⟫_ℝ - 1) / ‖u‖ ^ 2) • u := by abel
    rw [hdiff, inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2, hy']
    have hzero : (1 : ℝ) - (⟪u, φ⟫_ℝ - (⟪u, φ⟫_ℝ - 1)) = 0 := by ring
    rw [hzero, mul_zero]

/-- Whenever `0 < σ`, `0 < N`, and `0 < volume S`, `P_𝒢(1_S)` is nonzero because its inner
product with the first Gaussian atom is strictly positive. -/
theorem projGaussianSubspace_supportIndicatorL2_ne_zero {N : ℕ} (hN : 0 < N)
    {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ) (S : Set ℝ)
    (hS_meas : MeasurableSet S) (hS_bdd : Bornology.IsBounded S) (hS_vol : 0 < volume S) :
    projGaussianSubspace σ x (supportIndicatorL2 S hS_meas hS_bdd) ≠ 0 := by
  intro hzero
  let i₀ : Fin N := ⟨0, hN⟩
  have hinner :
      ⟪projGaussianSubspace σ x (supportIndicatorL2 S hS_meas hS_bdd),
        gaussianSubspaceGenerator σ x i₀⟫_ℝ = 0 := by
    rw [hzero, inner_zero_left]
  rw [inner_projGaussianSubspace_eq] at hinner
  have hgen_val : ((gaussianSubspaceGenerator σ x i₀ : gaussianSubspace σ x) : L2Real) =
      gaussianAtom σ (x i₀) := rfl
  rw [hgen_val, L2.inner_def] at hinner
  have hae :
      (fun t : ℝ ↦ ⟪(supportIndicatorL2 S hS_meas hS_bdd : ℝ → ℝ) t,
        (gaussianAtom σ (x i₀) : ℝ → ℝ) t⟫_ℝ) =ᵐ[volume]
        S.indicator (gaussianPDFReal (x i₀) (gaussianVar σ)) := by
    filter_upwards [MemLp.coeFn_toLp
      (memLp_indicator_const (2 : ℝ≥0∞) hS_meas.nullMeasurableSet (1 : ℝ)
        (Or.inr hS_bdd.measure_lt_top.ne)),
      coeFn_gaussianAtom σ (x i₀)] with t ht₁ ht₂
    simp only [supportIndicatorL2]
    rw [ht₁, ht₂, RCLike.inner_apply, conj_trivial]
    by_cases htS : t ∈ S <;> simp [htS]
  rw [integral_congr_ae hae, integral_indicator hS_meas] at hinner
  have hsupp : Function.support (gaussianPDFReal (x i₀) (gaussianVar σ)) = Set.univ := by
    ext t
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (gaussianPDFReal_pos (x i₀) (gaussianVar σ) t (gaussianVar_ne_zero hσ)).ne'
  have hint_pos :
      0 < ∫ t in S, gaussianPDFReal (x i₀) (gaussianVar σ) t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun t ↦ gaussianPDFReal_nonneg (x i₀) (gaussianVar σ) t)
      (integrable_gaussianPDFReal (x i₀) (gaussianVar σ)).integrableOn, hsupp, univ_inter]
    exact hS_vol
  linarith

/-- Whenever `0 < σ`, `0 < N`, and `a < b`, `P_𝒢(1_{[a, b]})` is nonzero. -/
theorem projGaussianSubspace_intervalIndicatorL2_ne_zero {N : ℕ} (hN : 0 < N)
    {σ : ℝ} (hσ : 0 < σ) (x : Fin N → ℝ) {a b : ℝ} (hab : a < b) :
    projGaussianSubspace σ x (intervalIndicatorL2 a b) ≠ 0 := by
  have hvol : 0 < volume (Set.Icc a b) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  simpa [intervalIndicatorL2, supportIndicatorL2] using
    projGaussianSubspace_supportIndicatorL2_ne_zero hN hσ x (Set.Icc a b)
      measurableSet_Icc (Metric.isBounded_Icc a b) hvol

/-! ### Canonical Continuous Pointwise Evaluation on `𝒢` -/

/-- Every element `φ ∈ 𝒢` admits a finite linear-combination weight vector `w : Fin N → ℝ`
with `φ = ∑ i, w i • gaussianSubspaceGenerator σ x i`. -/
theorem exists_weights_eq_gaussianSubspace {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (φ : gaussianSubspace σ x) :
    ∃ w : Fin N → ℝ, φ = ∑ i : Fin N, w i • gaussianSubspaceGenerator σ x i := by
  have hmem : (φ : L2Real) ∈ Submodule.span ℝ (Set.range fun i : Fin N ↦ gaussianAtom σ (x i)) :=
    φ.2
  rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hmem
  rcases hmem with ⟨w, hw⟩
  refine ⟨w, Subtype.ext ?_⟩
  rw [← hw, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- Canonical continuous pointwise evaluation of `φ ∈ 𝒢` at `t : ℝ`, given by
`∑ i : Fin N, w i * κ(t, x_i)` for any weight representation `φ = ∑ i, w i • κ(·, x_i)`. -/
noncomputable def gaussianSubspaceEval {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (φ : gaussianSubspace σ x) (t : ℝ) : ℝ :=
  ∑ i : Fin N,
    Classical.choose (exists_weights_eq_gaussianSubspace σ x φ) i *
      gaussianKernelVal σ (x i) t

private lemma coeFn_sum_generators_ae {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (w : Fin N → ℝ) :
    (((∑ i : Fin N, w i • gaussianSubspaceGenerator σ x i : gaussianSubspace σ x) : L2Real) :
      ℝ → ℝ) =ᵐ[volume] fun t : ℝ ↦ ∑ i : Fin N, w i * gaussianKernelVal σ (x i) t := by
  have hcoe :
      ((∑ i : Fin N, w i • gaussianSubspaceGenerator σ x i : gaussianSubspace σ x) : L2Real) =
        ∑ i : Fin N, w i • gaussianAtom σ (x i) := by
    rw [Submodule.coe_sum]
    rfl
  rw [hcoe]
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 volume
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (w a • gaussianAtom σ (x a))
        (∑ i ∈ s, w i • gaussianAtom σ (x i)),
      Lp.coeFn_smul (w a) (gaussianAtom σ (x a)),
      coeFn_gaussianAtom σ (x a), ih] with t hadd hsmul hatom hs
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hatom, ← gaussianKernelVal_def, hs]

/-- Almost-everywhere equality between the `L²(ℝ)` function `φ` and its canonical continuous
pointwise representative `gaussianSubspaceEval σ x φ`. -/
theorem coeFn_eq_gaussianSubspaceEval {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (φ : gaussianSubspace σ x) :
    ((φ : L2Real) : ℝ → ℝ) =ᵐ[volume] gaussianSubspaceEval σ x φ := by
  have hspec := Classical.choose_spec (exists_weights_eq_gaussianSubspace σ x φ)
  have hae := coeFn_sum_generators_ae σ x
    (Classical.choose (exists_weights_eq_gaussianSubspace σ x φ))
  rw [← hspec] at hae
  exact hae

private lemma continuous_sum_gaussianKernelVal {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (w : Fin N → ℝ) :
    Continuous fun t : ℝ ↦ ∑ i : Fin N, w i * gaussianKernelVal σ (x i) t := by
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((continuous_gaussianKernelVal σ (x a)).const_mul (w a)).add ih

/-- Continuity of the canonical pointwise evaluation map `t ↦ gaussianSubspaceEval σ x φ t`. -/
theorem continuous_gaussianSubspaceEval {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (φ : gaussianSubspace σ x) :
    Continuous (gaussianSubspaceEval σ x φ) :=
  continuous_sum_gaussianKernelVal σ x _

/-- Uniqueness of pointwise evaluation: for any weight representation
`φ = ∑ i, w i • gaussianSubspaceGenerator σ x i`, `gaussianSubspaceEval σ x φ t` equals
`∑ i, w i * gaussianKernelVal σ (x i) t` for every `t : ℝ`. -/
theorem gaussianSubspaceEval_eq_of_eq {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (φ : gaussianSubspace σ x) (w : Fin N → ℝ)
    (hw : φ = ∑ i : Fin N, w i • gaussianSubspaceGenerator σ x i) (t : ℝ) :
    gaussianSubspaceEval σ x φ t = ∑ i : Fin N, w i * gaussianKernelVal σ (x i) t := by
  have hae₁ : gaussianSubspaceEval σ x φ =ᵐ[volume] ((φ : L2Real) : ℝ → ℝ) :=
    (coeFn_eq_gaussianSubspaceEval σ x φ).symm
  have hae₂ : ((φ : L2Real) : ℝ → ℝ) =ᵐ[volume]
      fun s : ℝ ↦ ∑ i : Fin N, w i * gaussianKernelVal σ (x i) s := by
    rw [hw]
    exact coeFn_sum_generators_ae σ x w
  have heq : gaussianSubspaceEval σ x φ =
      fun s : ℝ ↦ ∑ i : Fin N, w i * gaussianKernelVal σ (x i) s :=
    (Continuous.ae_eq_iff_eq volume (continuous_gaussianSubspaceEval σ x φ)
      (continuous_sum_gaussianKernelVal σ x w)).mp (hae₁.trans hae₂)
  exact congr_fun heq t

/-- Pointwise evaluation of `0 ∈ 𝒢` vanishes everywhere. -/
@[simp]
theorem gaussianSubspaceEval_zero {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) (t : ℝ) :
    gaussianSubspaceEval σ x (0 : gaussianSubspace σ x) t = 0 := by
  have hw : (0 : gaussianSubspace σ x) =
      ∑ i : Fin N, (0 : ℝ) • gaussianSubspaceGenerator σ x i := by
    simp
  rw [gaussianSubspaceEval_eq_of_eq σ x 0 (fun _ ↦ 0) hw t]
  simp

/-- Pointwise evaluation on `𝒢` is additive. -/
theorem gaussianSubspaceEval_add {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (φ ψ : gaussianSubspace σ x) (t : ℝ) :
    gaussianSubspaceEval σ x (φ + ψ) t =
      gaussianSubspaceEval σ x φ t + gaussianSubspaceEval σ x ψ t := by
  obtain ⟨u, hu⟩ := exists_weights_eq_gaussianSubspace σ x φ
  obtain ⟨v, hv⟩ := exists_weights_eq_gaussianSubspace σ x ψ
  have huv : φ + ψ = ∑ i : Fin N, (u i + v i) • gaussianSubspaceGenerator σ x i := by
    rw [hu, hv, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_smul]
  rw [gaussianSubspaceEval_eq_of_eq σ x (φ + ψ) (fun i ↦ u i + v i) huv t,
    gaussianSubspaceEval_eq_of_eq σ x φ u hu t,
    gaussianSubspaceEval_eq_of_eq σ x ψ v hv t, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Pointwise evaluation on `𝒢` is homogeneous under scalar multiplication. -/
theorem gaussianSubspaceEval_smul {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (c : ℝ) (φ : gaussianSubspace σ x) (t : ℝ) :
    gaussianSubspaceEval σ x (c • φ) t = c * gaussianSubspaceEval σ x φ t := by
  obtain ⟨w, hw⟩ := exists_weights_eq_gaussianSubspace σ x φ
  have hcw : c • φ = ∑ i : Fin N, (c * w i) • gaussianSubspaceGenerator σ x i := by
    rw [hw, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
  rw [gaussianSubspaceEval_eq_of_eq σ x (c • φ) (fun i ↦ c * w i) hcw t,
    gaussianSubspaceEval_eq_of_eq σ x φ w hw t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Pointwise evaluation on `𝒢` respects subtraction. -/
theorem gaussianSubspaceEval_sub {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    (φ ψ : gaussianSubspace σ x) (t : ℝ) :
    gaussianSubspaceEval σ x (φ - ψ) t =
      gaussianSubspaceEval σ x φ t - gaussianSubspaceEval σ x ψ t := by
  have hsub : φ - ψ = φ + (-1 : ℝ) • ψ := by
    rw [neg_one_smul, ← sub_eq_add_neg]
  rw [hsub, gaussianSubspaceEval_add, gaussianSubspaceEval_smul]
  ring

/-- Interval-integral representation of `⟪P_𝒢(1_{[a, b]}), φ⟫` using the canonical continuous
pointwise evaluation `gaussianSubspaceEval σ x φ`. -/
theorem inner_projGaussianSubspace_intervalIndicatorL2_eq_integral_gaussianEval {N : ℕ}
    (σ : ℝ) (x : Fin N → ℝ) {a b : ℝ} (hab : a ≤ b) (φ : gaussianSubspace σ x) :
    ⟪projGaussianSubspace σ x (intervalIndicatorL2 a b), φ⟫_ℝ =
      ∫ t in a..b, gaussianSubspaceEval σ x φ t := by
  rw [inner_projGaussianSubspace_intervalIndicatorL2 σ x hab φ]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [coeFn_eq_gaussianSubspaceEval σ x φ] with t ht _
  exact ht

/-- Set-integral representation of `⟪P_𝒢(1_S), φ⟫` using the canonical continuous pointwise
evaluation `gaussianSubspaceEval σ x φ`. -/
theorem inner_projGaussianSubspace_supportIndicatorL2_eq_integral_gaussianEval {N : ℕ}
    (σ : ℝ) (x : Fin N → ℝ) (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) (φ : gaussianSubspace σ x) :
    ⟪projGaussianSubspace σ x (supportIndicatorL2 S hS_meas hS_bdd), φ⟫_ℝ =
      ∫ t in S, gaussianSubspaceEval σ x φ t := by
  rw [inner_projGaussianSubspace_supportIndicatorL2 σ x S hS_meas hS_bdd φ]
  refine setIntegral_congr_ae hS_meas ?_
  filter_upwards [coeFn_eq_gaussianSubspaceEval σ x φ] with t ht _
  exact ht

/-- Uniform supremum-norm bound: there exists `C ≥ 0` such that `|φ(t)| ≤ C * ‖φ‖` for all
`φ ∈ 𝒢` and all `t : ℝ`. -/
theorem exists_uniform_bound_gaussianSubspaceEval {N : ℕ} (σ : ℝ) (x : Fin N → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : gaussianSubspace σ x) (t : ℝ),
      |gaussianSubspaceEval σ x φ t| ≤ C * ‖φ‖ := by
  let b := stdOrthonormalBasis ℝ (gaussianSubspace σ x)
  let M : ℝ := ∑ k : Fin (Module.finrank ℝ (gaussianSubspace σ x)),
    ∑ i : Fin N,
      |Classical.choose (exists_weights_eq_gaussianSubspace σ x (b k)) i| *
        (Real.sqrt (2 * Real.pi * (gaussianVar σ : ℝ)))⁻¹
  have hM_nn : 0 ≤ M := by
    refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine ⟨M, hM_nn, fun φ t ↦ ?_⟩
  have hrepr : φ = ∑ k, (b.repr φ).ofLp k • b k := (b.sum_repr φ).symm
  have heval_repr :
      gaussianSubspaceEval σ x φ t =
        ∑ k, (b.repr φ).ofLp k * gaussianSubspaceEval σ x (b k) t := by
    conv_lhs => rw [hrepr]
    induction (Finset.univ : Finset (Fin (Module.finrank ℝ (gaussianSubspace σ x)))) using
        Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      rw [gaussianSubspaceEval_add, gaussianSubspaceEval_smul, ih]
  have hbk_bound : ∀ k,
      |gaussianSubspaceEval σ x (b k) t| ≤
        ∑ i : Fin N,
          |Classical.choose (exists_weights_eq_gaussianSubspace σ x (b k)) i| *
            (Real.sqrt (2 * Real.pi * (gaussianVar σ : ℝ)))⁻¹ := by
    intro k
    have hspec := Classical.choose_spec (exists_weights_eq_gaussianSubspace σ x (b k))
    rw [gaussianSubspaceEval_eq_of_eq σ x (b k) _ hspec t]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (gaussianKernelVal_nonneg σ (x i) t)]
    exact mul_le_mul_of_nonneg_left (gaussianKernelVal_le σ (x i) t) (abs_nonneg _)
  have hcoeff_bound : ∀ k, |(b.repr φ).ofLp k| ≤ ‖φ‖ := by
    intro k
    rw [b.repr_apply_apply]
    calc |⟪b k, φ⟫_ℝ|
        ≤ ‖b k‖ * ‖φ‖ := abs_real_inner_le_norm (b k) φ
      _ = 1 * ‖φ‖ := by rw [b.orthonormal.norm_eq_one k]
      _ = ‖φ‖ := one_mul _
  rw [heval_repr]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |(b.repr φ).ofLp k * gaussianSubspaceEval σ x (b k) t|
      = ∑ k, |(b.repr φ).ofLp k| * |gaussianSubspaceEval σ x (b k) t| := by
          refine Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
    _ ≤ ∑ k, ‖φ‖ *
          (∑ i : Fin N,
            |Classical.choose (exists_weights_eq_gaussianSubspace σ x (b k)) i| *
              (Real.sqrt (2 * Real.pi * (gaussianVar σ : ℝ)))⁻¹) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul (hcoeff_bound k) (hbk_bound k) (abs_nonneg _) (norm_nonneg _)
    _ = M * ‖φ‖ := by
          rw [← Finset.mul_sum]
          ring

/-- Norm convergence `φ_{(n)} → φ^*` in `𝒢` implies pointwise convergence
`φ_{(n)}(t) → φ^*(t)` for every `t : ℝ`. -/
theorem tendsto_gaussianSubspaceEval_of_tendsto {N : ℕ} (σ : ℝ) (x : Fin N → ℝ)
    {φSeq : ℕ → gaussianSubspace σ x} {φStar : gaussianSubspace σ x}
    (htend : Filter.Tendsto φSeq Filter.atTop (nhds φStar)) (t : ℝ) :
    Filter.Tendsto (fun n ↦ gaussianSubspaceEval σ x (φSeq n) t) Filter.atTop
      (nhds (gaussianSubspaceEval σ x φStar t)) := by
  obtain ⟨C, hC_nn, hbound⟩ := exists_uniform_bound_gaussianSubspaceEval σ x
  rw [← tendsto_sub_nhds_zero_iff]
  have hnorm : Filter.Tendsto (fun n ↦ C * ‖φSeq n - φStar‖) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n ↦ ‖φSeq n - φStar‖) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp htend
    simpa only [mul_zero] using h0.const_mul C
  refine squeeze_zero_norm (fun n ↦ ?_) hnorm
  rw [Real.norm_eq_abs, ← gaussianSubspaceEval_sub]
  exact hbound (φSeq n - φStar) t

end Papers.arxiv_2103_11456
