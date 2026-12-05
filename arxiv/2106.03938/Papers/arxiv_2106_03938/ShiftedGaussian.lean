module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoyu Dai, Yang Liu, Yifei Pan, "$L^2$
   estimate for polynomials of the Laplace operator with Gaussian measure", arXiv:2106.03938,
   https://arxiv.org/abs/2106.03938. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2106_03938.GaussianCommutator
public import Papers.arxiv_2106_03938.WeightedAdjoint

import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Gaussian Coercivity Estimate and Bounded Right Inverse for the Shifted Laplacian

This module establishes the global weighted $L^2(\mathbb{R}^n, e^{-\|x\|^2})$ a priori coercivity
estimate, global weak solvability, and explicit bounded $\mathbb{C}$-linear right inverse for the
shifted Laplace operator $\Delta + \xi$ on `EuclideanSpace ℝ (Fin n)` ($n \ge 1$) under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2106.03938».weightedInner_gaussian_commutator_eq`,
  `Papers.«arxiv-2106.03938».re_weightedInner_gaussian_commutator_eq`,
  `Papers.«arxiv-2106.03938».weightedNorm_sq_weightedShiftedLaplacianAdj_gaussian`,
  `Papers.«arxiv-2106.03938».eight_mul_weightedNorm_sq_le_weightedShiftedLaplacianAdj_gaussian`:
  Gaussian commutator identity in terms of `weightedInner`, `weightedNorm`, and
  `complexGradNormSq`, together with the coercivity bound
  $8n \|\phi\|_\varphi^2 \le \|(\Delta + \xi)_\varphi^* \phi\|_\varphi^2$ for
  $\varphi(x) = \|x\|^2$ and $\phi \in C_0^\infty(\mathbb{R}^n)$.
* `Papers.«arxiv-2106.03938».exists_weakShiftedLaplacian_gaussian_weightedNorm`,
  `Papers.«arxiv-2106.03938».exists_weakShiftedLaplacian_gaussian`: existence of a global weak
  solution $u \in L^2(\mathbb{R}^n, e^{-\|x\|^2})$ to $\Delta u + \xi u = f$ satisfying
  $\int_{\mathbb{R}^n} |u|^2 e^{-\|x\|^2}\,dx \le \frac{1}{8n}
  \int_{\mathbb{R}^n} |f|^2 e^{-\|x\|^2}\,dx$ for $n \ge 1$.
* `Papers.«arxiv-2106.03938».shiftedLaplacianRightInverse`,
  `Papers.«arxiv-2106.03938».norm_shiftedLaplacianRightInverse_le`,
  `Papers.«arxiv-2106.03938».hasWeakShiftedLaplacian_shiftedLaplacianRightInverse`,
  `Papers.«arxiv-2106.03938».norm_shiftedLaplacianRightInverse_apply_sq_le`: canonical continuous
  $\mathbb{C}$-linear right inverse on
  `Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))` for $\Delta + \xi$, with operator
  norm at most $1 / \sqrt{8n}$.

## Source correspondence

* Lemma 2.4 (`\label{lemmak}`, `main.tex`, lines 266--270):
  `weightedInner_gaussian_commutator_eq` and `re_weightedInner_gaussian_commutator_eq`.
* Equation `(\ref{34})` and proof of Lemma 2.1 (`\label{lemma1.1}`, lines 129--134, 345--377):
  `weightedNorm_sq_weightedShiftedLaplacianAdj_gaussian`,
  `eight_mul_weightedNorm_sq_le_weightedShiftedLaplacianAdj_gaussian`,
  `exists_weakShiftedLaplacian_gaussian_weightedNorm`,
  `exists_weakShiftedLaplacian_gaussian`, `shiftedLaplacianRightInverse`,
  `norm_shiftedLaplacianRightInverse_le`,
  `hasWeakShiftedLaplacian_shiftedLaplacianRightInverse`, and
  `norm_shiftedLaplacianRightInverse_apply_sq_le`.

## Formalization notes

None.
-/

public section

open ComplexConjugate Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff Topology

namespace Papers.arxiv_2106_03938

private lemma continuous_gaussianWeight (n : ℕ) : Continuous (gaussianWeight n) :=
  (contDiff_gaussianWeight n (k := ∞)).continuous

private lemma measurable_gaussianWeight (n : ℕ) : Measurable (gaussianWeight n) :=
  (continuous_gaussianWeight n).measurable

/-! ### 1. Gaussian Commutator Bridge and A Priori Coercivity Inequality -/

section GaussianCoercivity

/-- Expression of the Gaussian commutator identity directly in terms of `weightedInner` and
`weightedNorm` for the weight $\varphi(x) = \|x\|^2$ on $\mathbb{R}^n$:
$\langle \phi, \Delta(\Delta_\varphi^* \phi) - \Delta_\varphi^*(\Delta \phi) \rangle_\varphi =
8n \|\phi\|_\varphi^2 + 8 \int_{\mathbb{R}^n} |\nabla \phi(x)|^2 e^{-\|x\|^2}\,dx$. -/
theorem weightedInner_gaussian_commutator_eq {n : ℕ}
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ) :
    weightedInner (gaussianWeight n) ϕ
      (fun x ↦ Δ (weightedLaplacianAdj (gaussianWeight n) ϕ) x -
        weightedLaplacianAdj (gaussianWeight n) (Δ ϕ) x) =
      (((8 * (n : ℝ) * weightedNorm (gaussianWeight n) ϕ ^ 2 +
          8 * ∫ x, complexGradNormSq ϕ x *
            Real.exp (-gaussianWeight n x)) : ℝ) : ℂ) := by
  have hadj_fn : weightedLaplacianAdj (gaussianWeight n) ϕ =
      fun y ↦ conj ((Real.exp (gaussianWeight n y) : ℂ) *
        Δ (fun z ↦ conj (ϕ z) * (Real.exp (-gaussianWeight n z) : ℂ)) y) :=
    funext (weightedLaplacianAdj_def (gaussianWeight n) ϕ)
  rw [weightedInner_def, weightedNorm_sq_eq_integral]
  simp_rw [hadj_fn, weightedLaplacianAdj_def (gaussianWeight n) (Δ ϕ)]
  exact integral_gaussian_commutator_eq hϕ hϕc

/-- Real-part formulation of `weightedInner_gaussian_commutator_eq`. -/
theorem re_weightedInner_gaussian_commutator_eq {n : ℕ}
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ) :
    (weightedInner (gaussianWeight n) ϕ
      (fun x ↦ Δ (weightedLaplacianAdj (gaussianWeight n) ϕ) x -
        weightedLaplacianAdj (gaussianWeight n) (Δ ϕ) x)).re =
      8 * (n : ℝ) * weightedNorm (gaussianWeight n) ϕ ^ 2 +
        8 * ∫ x, complexGradNormSq ϕ x * Real.exp (-gaussianWeight n x) := by
  rw [weightedInner_gaussian_commutator_eq hϕ hϕc, Complex.ofReal_re]

/-- Exact Gaussian norm-square decomposition for $(\Delta + \xi)_\varphi^* \phi$ with
$\varphi(x) = \|x\|^2$:
$\|(\Delta + \xi)_\varphi^* \phi\|_\varphi^2 = \|(\Delta + \xi)\phi\|_\varphi^2 +
8n \|\phi\|_\varphi^2 + 8 \int_{\mathbb{R}^n} |\nabla \phi(x)|^2 e^{-\|x\|^2}\,dx$. -/
theorem weightedNorm_sq_weightedShiftedLaplacianAdj_gaussian {n : ℕ} (ξ : ℂ)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ) :
    weightedNorm (gaussianWeight n) (weightedShiftedLaplacianAdj (gaussianWeight n) ξ ϕ) ^ 2 =
      weightedNorm (gaussianWeight n) (fun x ↦ Δ ϕ x + ξ * ϕ x) ^ 2 +
        8 * (n : ℝ) * weightedNorm (gaussianWeight n) ϕ ^ 2 +
        8 * ∫ x, complexGradNormSq ϕ x * Real.exp (-gaussianWeight n x) := by
  rw [weightedNorm_sq_weightedShiftedLaplacianAdj (contDiff_gaussianWeight n) ξ hϕ hϕc,
    re_weightedInner_gaussian_commutator_eq hϕ hϕc]
  ring

/-- Gaussian a priori coercivity inequality for $(\Delta + \xi)_\varphi^*$ on
$C_0^\infty(\mathbb{R}^n)$:
$8n \|\phi\|_\varphi^2 \le \|(\Delta + \xi)_\varphi^* \phi\|_\varphi^2$ for
$\varphi(x) = \|x\|^2$. -/
theorem eight_mul_weightedNorm_sq_le_weightedShiftedLaplacianAdj_gaussian {n : ℕ} (ξ : ℂ)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ) :
    8 * (n : ℝ) * weightedNorm (gaussianWeight n) ϕ ^ 2 ≤
      weightedNorm (gaussianWeight n) (weightedShiftedLaplacianAdj (gaussianWeight n) ξ ϕ) ^ 2 := by
  rw [weightedNorm_sq_weightedShiftedLaplacianAdj_gaussian ξ hϕ hϕc]
  have hnorm := sq_nonneg (weightedNorm (gaussianWeight n) (fun x ↦ Δ ϕ x + ξ * ϕ x))
  have hgrad := integral_complexGradNormSq_mul_exp_neg_gaussianWeight_nonneg ϕ
  linarith

end GaussianCoercivity

/-! ### 2. Global Weak Solvability and Bounded Linear Right Inverse for $\Delta + \xi$ -/

section ShiftedLaplacianSolvability

/-- Weighted-norm formulation of global solvability for $\Delta u + \xi u = f$ in
$L^2(\mathbb{R}^n, e^{-\|x\|^2})$ ($n \ge 1$) with
$\|u\|_\varphi^2 \le \frac{1}{8n} \|f\|_\varphi^2$. -/
theorem exists_weakShiftedLaplacian_gaussian_weightedNorm {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp u 2 (Complex.expWeightMeasure volume (gaussianWeight n)) ∧
      HasWeakShiftedLaplacian ξ u f ∧
      weightedNorm (gaussianWeight n) u ^ 2 ≤
        (1 / (8 * (n : ℝ))) * weightedNorm (gaussianWeight n) f ^ 2 := by
  have hn_pos : (0 : ℝ) < 8 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hc_nonneg : 0 ≤ (1 / (8 * (n : ℝ))) * weightedNorm (gaussianWeight n) f ^ 2 :=
    mul_nonneg (div_nonneg zero_le_one hn_pos.le) (sq_nonneg _)
  rw [exists_weakShiftedLaplacian_le_iff_of_nonneg (contDiff_gaussianWeight n) ξ hf hc_nonneg]
  intro ϕ hϕ hϕc
  have hcs := norm_weightedInner_sq_le (contDiff_gaussianWeight n (k := ∞)).continuous.measurable hf
    (Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (contDiff_gaussianWeight n (k := ∞)).continuous hϕ.continuous hϕc)
  have hcoerc := eight_mul_weightedNorm_sq_le_weightedShiftedLaplacianAdj_gaussian ξ hϕ hϕc
  calc ‖weightedInner (gaussianWeight n) f ϕ‖ ^ 2
      ≤ weightedNorm (gaussianWeight n) f ^ 2 * weightedNorm (gaussianWeight n) ϕ ^ 2 := hcs
    _ = ((1 / (8 * (n : ℝ))) * weightedNorm (gaussianWeight n) f ^ 2) *
          (8 * (n : ℝ) * weightedNorm (gaussianWeight n) ϕ ^ 2) := by
        field_simp [hn_pos.ne']
    _ ≤ ((1 / (8 * (n : ℝ))) * weightedNorm (gaussianWeight n) f ^ 2) *
          weightedNorm (gaussianWeight n)
            (weightedShiftedLaplacianAdj (gaussianWeight n) ξ ϕ) ^ 2 :=
        mul_le_mul_of_nonneg_left hcoerc hc_nonneg

/-- Global weak solvability of $\Delta u + \xi u = f$ in $L^2(\mathbb{R}^n, e^{-\|x\|^2})$
($n \ge 1$) with the explicit Gaussian $L^2$ norm estimate
$\int_{\mathbb{R}^n} |u(x)|^2 e^{-\|x\|^2}\,dx \le
\frac{1}{8n} \int_{\mathbb{R}^n} |f(x)|^2 e^{-\|x\|^2}\,dx$. -/
theorem exists_weakShiftedLaplacian_gaussian {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp u 2 (Complex.expWeightMeasure volume (gaussianWeight n)) ∧
      HasWeakShiftedLaplacian ξ u f ∧
      ∫ x, ‖u x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) ≤
        (1 / (8 * (n : ℝ))) * ∫ x, ‖f x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) := by
  obtain ⟨u, hu_mem, hu_weak, hu_norm⟩ :=
    exists_weakShiftedLaplacian_gaussian_weightedNorm hn ξ hf
  rw [weightedNorm_sq_eq_integral, weightedNorm_sq_eq_integral] at hu_norm
  simp_rw [gaussianWeight_apply] at hu_norm
  exact ⟨u, hu_mem, hu_weak, hu_norm⟩

private def smoothCompactSubmodule (n : ℕ) : Submodule ℂ (EuclideanSpace ℝ (Fin n) → ℂ) where
  carrier := {ϕ | ContDiff ℝ ∞ ϕ ∧ HasCompactSupport ϕ}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, h.2.smul_left⟩

private noncomputable def gaussianTestToLpLinearMap (n : ℕ) :
    smoothCompactSubmodule n →ₗ[ℂ]
      Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) where
  toFun ϕ := (Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
    (μ := volume) (contDiff_gaussianWeight n (k := ∞)).continuous
    ϕ.2.1.continuous ϕ.2.2).toLp ϕ.1
  map_add' ϕ₁ ϕ₂ := by
    refine Lp.ext ?_
    have hcont := (contDiff_gaussianWeight n (k := ∞)).continuous
    have hm1 := Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (μ := volume) hcont ϕ₁.2.1.continuous ϕ₁.2.2
    have hm2 := Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (μ := volume) hcont ϕ₂.2.1.continuous ϕ₂.2.2
    have hm12 := Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (μ := volume) hcont (ϕ₁ + ϕ₂).2.1.continuous (ϕ₁ + ϕ₂).2.2
    filter_upwards [hm12.coeFn_toLp, Lp.coeFn_add (hm1.toLp ϕ₁.1) (hm2.toLp ϕ₂.1),
      hm1.coeFn_toLp, hm2.coeFn_toLp] with x h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]
    rfl
  map_smul' c ϕ := by
    refine Lp.ext ?_
    have hcont := (contDiff_gaussianWeight n (k := ∞)).continuous
    have hm := Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (μ := volume) hcont ϕ.2.1.continuous ϕ.2.2
    have hmc := Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (μ := volume) hcont (c • ϕ).2.1.continuous (c • ϕ).2.2
    filter_upwards [hmc.coeFn_toLp, Lp.coeFn_smul c (hm.toLp ϕ.1), hm.coeFn_toLp] with x hc hsm h1
    rw [hc, RingHom.id_apply, hsm, Pi.smul_apply, h1]
    rfl

private noncomputable def gaussianShiftedAdjToLpLinearMap (n : ℕ) (ξ : ℂ) :
    smoothCompactSubmodule n →ₗ[ℂ]
      Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) where
  toFun ϕ :=
    (memLp_weightedShiftedLaplacianAdj (contDiff_gaussianWeight n) ξ ϕ.2.1 ϕ.2.2).toLp _
  map_add' ϕ₁ ϕ₂ := by
    refine Lp.ext ?_
    have hφ := contDiff_gaussianWeight n (k := ∞)
    filter_upwards [(memLp_weightedShiftedLaplacianAdj hφ ξ (ϕ₁ + ϕ₂).2.1
      (ϕ₁ + ϕ₂).2.2).coeFn_toLp,
      Lp.coeFn_add ((memLp_weightedShiftedLaplacianAdj hφ ξ ϕ₁.2.1 ϕ₁.2.2).toLp _)
        ((memLp_weightedShiftedLaplacianAdj hφ ξ ϕ₂.2.1 ϕ₂.2.2).toLp _),
      (memLp_weightedShiftedLaplacianAdj hφ ξ ϕ₁.2.1 ϕ₁.2.2).coeFn_toLp,
      (memLp_weightedShiftedLaplacianAdj hφ ξ ϕ₂.2.1 ϕ₂.2.2).coeFn_toLp] with x h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]
    exact weightedShiftedLaplacianAdj_add ξ (contDiff_gaussianWeight n).contDiffAt
      (ϕ₁.2.1.of_le (by simp)).contDiffAt (ϕ₂.2.1.of_le (by simp)).contDiffAt
  map_smul' c ϕ := by
    refine Lp.ext ?_
    have hφ := contDiff_gaussianWeight n (k := ∞)
    filter_upwards [(memLp_weightedShiftedLaplacianAdj hφ ξ (c • ϕ).2.1 (c • ϕ).2.2).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_weightedShiftedLaplacianAdj hφ ξ ϕ.2.1 ϕ.2.2).toLp _),
      (memLp_weightedShiftedLaplacianAdj hφ ξ ϕ.2.1 ϕ.2.2).coeFn_toLp] with x hc hsm h1
    rw [hc, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, h1]
    exact weightedShiftedLaplacianAdj_const_smul ξ c (contDiff_gaussianWeight n).contDiffAt
      (ϕ.2.1.of_le (by simp)).contDiffAt

private noncomputable def gaussianShiftedClosureSubmodule (n : ℕ) (ξ : ℂ) :
    Submodule ℂ (Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :=
  (LinearMap.range (gaussianShiftedAdjToLpLinearMap n ξ)).topologicalClosure

private instance (n : ℕ) (ξ : ℂ) : CompleteSpace (gaussianShiftedClosureSubmodule n ξ) :=
  (LinearMap.range (gaussianShiftedAdjToLpLinearMap n ξ)).isClosed_topologicalClosure
    |>.completeSpace_coe

private noncomputable def gaussianShiftedDenseMap (n : ℕ) (ξ : ℂ) :
    smoothCompactSubmodule n →ₗ[ℂ] gaussianShiftedClosureSubmodule n ξ :=
  (gaussianShiftedAdjToLpLinearMap n ξ).codRestrict (gaussianShiftedClosureSubmodule n ξ)
    fun ϕ ↦ (LinearMap.range (gaussianShiftedAdjToLpLinearMap n ξ)).le_topologicalClosure
      (LinearMap.mem_range_self _ ϕ)

private lemma denseRange_gaussianShiftedDenseMap (n : ℕ) (ξ : ℂ) :
    DenseRange (gaussianShiftedDenseMap n ξ) := fun y ↦
  mem_closure_iff_nhds.2 fun U hU ↦ by
    rw [nhds_induced] at hU
    obtain ⟨W, hW_nhds, hWU⟩ := hU
    obtain ⟨_, hw_W, ϕ, rfl⟩ := mem_closure_iff_nhds.1 y.2 W hW_nhds
    exact ⟨gaussianShiftedDenseMap n ξ ϕ, hWU hw_W, ⟨ϕ, rfl⟩⟩

private lemma norm_gaussianTestToLp_le {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ)
    (ϕ : smoothCompactSubmodule n) :
    ‖gaussianTestToLpLinearMap n ϕ‖ ≤
      (1 / √(8 * (n : ℝ))) * ‖gaussianShiftedDenseMap n ξ ϕ‖ := by
  have hmeas := measurable_gaussianWeight n
  have hn_pos : (0 : ℝ) < 8 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hlhs : ‖gaussianTestToLpLinearMap n ϕ‖ = weightedNorm (gaussianWeight n) ϕ.1 :=
    norm_toLp_eq_weightedNorm hmeas
      (Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
        (μ := volume) (continuous_gaussianWeight n) ϕ.2.1.continuous ϕ.2.2)
  have hrhs : ‖gaussianShiftedDenseMap n ξ ϕ‖ =
      weightedNorm (gaussianWeight n)
        (weightedShiftedLaplacianAdj (gaussianWeight n) ξ ϕ.1) :=
    norm_toLp_eq_weightedNorm hmeas
      (memLp_weightedShiftedLaplacianAdj (contDiff_gaussianWeight n) ξ ϕ.2.1 ϕ.2.2)
  rw [hlhs, hrhs, ← Real.sqrt_sq (weightedNorm_nonneg _ _),
    ← Real.sqrt_sq (mul_nonneg (by positivity) (weightedNorm_nonneg _ _))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, one_div_pow, Real.sq_sqrt hn_pos.le]
  have hcoerc := eight_mul_weightedNorm_sq_le_weightedShiftedLaplacianAdj_gaussian ξ ϕ.2.1 ϕ.2.2
  calc weightedNorm (gaussianWeight n) ϕ.1 ^ 2
      = (1 / (8 * (n : ℝ))) * (8 * (n : ℝ) * weightedNorm (gaussianWeight n) ϕ.1 ^ 2) := by
        field_simp [hn_pos.ne']
    _ ≤ (1 / (8 * (n : ℝ))) * weightedNorm (gaussianWeight n)
          (weightedShiftedLaplacianAdj (gaussianWeight n) ξ ϕ.1) ^ 2 :=
        mul_le_mul_of_nonneg_left hcoerc (by positivity)

private noncomputable def gaussianShiftedLeftInverseOnRangeLinear {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ) :
    LinearMap.range (gaussianShiftedDenseMap n ξ) →ₗ[ℂ]
      Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) :=
  have hker : LinearMap.ker (gaussianShiftedDenseMap n ξ) ≤
      LinearMap.ker (gaussianTestToLpLinearMap n) := fun ϕ hϕ ↦ by
    have he0 : gaussianShiftedDenseMap n ξ ϕ = 0 := hϕ
    have hb := norm_gaussianTestToLp_le hn ξ ϕ
    rw [he0, norm_zero, mul_zero] at hb
    exact norm_le_zero_iff.mp hb
  ((LinearMap.ker (gaussianShiftedDenseMap n ξ)).liftQ (gaussianTestToLpLinearMap n) hker).comp
    (gaussianShiftedDenseMap n ξ).quotKerEquivRange.symm.toLinearMap

private lemma gaussianShiftedLeftInverseOnRangeLinear_apply {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ)
    (ϕ : smoothCompactSubmodule n) :
    gaussianShiftedLeftInverseOnRangeLinear hn ξ
        ⟨gaussianShiftedDenseMap n ξ ϕ, LinearMap.mem_range_self _ ϕ⟩ =
      gaussianTestToLpLinearMap n ϕ := by
  simp only [gaussianShiftedLeftInverseOnRangeLinear, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply]
  exact Submodule.liftQ_apply _ _ ϕ

private noncomputable def gaussianShiftedLeftInverseOnRange {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ) :
    LinearMap.range (gaussianShiftedDenseMap n ξ) →L[ℂ]
      Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) :=
  (gaussianShiftedLeftInverseOnRangeLinear hn ξ).mkContinuous (1 / √(8 * (n : ℝ))) fun x ↦ by
    obtain ⟨ϕ, hϕ⟩ := x.2
    have hx : x = ⟨gaussianShiftedDenseMap n ξ ϕ, LinearMap.mem_range_self _ ϕ⟩ :=
      Subtype.ext hϕ.symm
    rw [hx, gaussianShiftedLeftInverseOnRangeLinear_apply]
    exact norm_gaussianTestToLp_le hn ξ ϕ

private noncomputable def gaussianShiftedLeftInverseOnClosure {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ) :
    gaussianShiftedClosureSubmodule n ξ →L[ℂ]
      Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) :=
  (gaussianShiftedLeftInverseOnRange hn ξ).extend
    (LinearMap.range (gaussianShiftedDenseMap n ξ)).subtypeL

private lemma gaussianShiftedLeftInverseOnClosure_apply_dense {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ)
    (ϕ : smoothCompactSubmodule n) :
    gaussianShiftedLeftInverseOnClosure hn ξ (gaussianShiftedDenseMap n ξ ϕ) =
      gaussianTestToLpLinearMap n ϕ := by
  have hd : DenseRange (LinearMap.range (gaussianShiftedDenseMap n ξ)).subtypeL := by
    rw [DenseRange, Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_coe]
    exact denseRange_gaussianShiftedDenseMap n ξ
  have hext := (gaussianShiftedLeftInverseOnRange hn ξ).extend_eq hd
    isUniformEmbedding_subtype_val.isUniformInducing
    ⟨gaussianShiftedDenseMap n ξ ϕ, LinearMap.mem_range_self _ ϕ⟩
  rw [Submodule.subtypeL_apply] at hext
  rw [gaussianShiftedLeftInverseOnClosure, hext]
  change gaussianShiftedLeftInverseOnRangeLinear hn ξ
      ⟨gaussianShiftedDenseMap n ξ ϕ, LinearMap.mem_range_self _ ϕ⟩ =
    gaussianTestToLpLinearMap n ϕ
  exact gaussianShiftedLeftInverseOnRangeLinear_apply hn ξ ϕ

private lemma norm_gaussianShiftedLeftInverseOnClosure_le {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ) :
    ‖gaussianShiftedLeftInverseOnClosure hn ξ‖ ≤ 1 / √(8 * (n : ℝ)) := by
  let A := gaussianShiftedLeftInverseOnClosure hn ξ
  refine A.opNorm_le_bound (by positivity) fun x ↦ ?_
  refine (denseRange_gaussianShiftedDenseMap n ξ).induction_on x
    (isClosed_le A.continuous.norm (continuous_const.mul continuous_norm)) fun ϕ ↦ ?_
  rw [gaussianShiftedLeftInverseOnClosure_apply_dense hn ξ ϕ]
  exact norm_gaussianTestToLp_le hn ξ ϕ

/-- Canonical bounded $\mathbb{C}$-linear right inverse
$R_\xi : L^2(\mathbb{R}^n, e^{-\|x\|^2}) \to L^2(\mathbb{R}^n, e^{-\|x\|^2})$ of the shifted
Laplacian $\Delta + \xi$ for $n \ge 1$, constructed via Riesz representation on the closure of
$\{(\Delta + \xi)_\varphi^* \phi : \phi \in C_0^\infty(\mathbb{R}^n)\}$. -/
noncomputable def shiftedLaplacianRightInverse {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ) :
    Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) →L[ℂ]
      Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n)) :=
  (gaussianShiftedClosureSubmodule n ξ).subtypeL.comp
    (ContinuousLinearMap.adjoint (gaussianShiftedLeftInverseOnClosure hn ξ))

private lemma weightedShiftedLaplacianAdj_conj_mul_exp_gaussian {n : ℕ}
    {ξ : ℂ} {ψ : EuclideanSpace ℝ (Fin n) → ℂ} (x : EuclideanSpace ℝ (Fin n)) :
    weightedShiftedLaplacianAdj (gaussianWeight n) ξ
      (fun y ↦ conj (ψ y) * (Real.exp (gaussianWeight n y) : ℂ)) x =
      (Real.exp (gaussianWeight n x) : ℂ) * conj (Δ ψ x + ξ * ψ x) := by
  have hinner : (fun y ↦ conj (conj (ψ y) * (Real.exp (gaussianWeight n y) : ℂ)) *
      (Real.exp (-gaussianWeight n y) : ℂ)) = ψ := by
    ext y
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    have hexp : (Real.exp (gaussianWeight n y) : ℂ) *
        (Real.exp (-gaussianWeight n y) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    linear_combination ψ y * hexp
  rw [weightedShiftedLaplacianAdj_def, weightedLaplacianAdj_def, hinner]
  simp only [map_add, map_mul, Complex.conj_ofReal]
  ring

/-- Operator norm bound $\|R_\xi\| \le \frac{1}{\sqrt{8n}}$ for
`shiftedLaplacianRightInverse`. -/
theorem norm_shiftedLaplacianRightInverse_le {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ) :
    ‖shiftedLaplacianRightInverse hn ξ‖ ≤ 1 / √(8 * (n : ℝ)) := by
  let Vbar := gaussianShiftedClosureSubmodule n ξ
  let A := gaussianShiftedLeftInverseOnClosure hn ξ
  have hA_norm := norm_gaussianShiftedLeftInverseOnClosure_le hn ξ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  change ‖Vbar.subtypeL ((ContinuousLinearMap.adjoint A) f)‖ ≤ (1 / √(8 * (n : ℝ))) * ‖f‖
  rw [Submodule.subtypeL_apply, Submodule.norm_coe]
  calc ‖(ContinuousLinearMap.adjoint A) f‖
      ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖A‖ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ (1 / √(8 * (n : ℝ))) * ‖f‖ := mul_le_mul_of_nonneg_right hA_norm (norm_nonneg f)

/-- Every $f \in L^2(\mathbb{R}^n, e^{-\|x\|^2})$ satisfies the weak shifted Laplace equation
$(\Delta + \xi)(R_\xi f) = f$ under `shiftedLaplacianRightInverse`. -/
theorem hasWeakShiftedLaplacian_shiftedLaplacianRightInverse {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ)
    (f : Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    HasWeakShiftedLaplacian ξ (shiftedLaplacianRightInverse hn ξ f) f := by
  let A := gaussianShiftedLeftInverseOnClosure hn ξ
  let u_lp := shiftedLaplacianRightInverse hn ξ f
  have hφ := contDiff_gaussianWeight n (k := ∞)
  have hmeas := measurable_gaussianWeight n
  have hu_mem : MemLp u_lp 2 (Complex.expWeightMeasure volume (gaussianWeight n)) := Lp.memLp u_lp
  have hf_mem : MemLp f 2 (Complex.expWeightMeasure volume (gaussianWeight n)) := Lp.memLp f
  have hu_toLp : u_lp = hu_mem.toLp u_lp := Lp.ext hu_mem.coeFn_toLp.symm
  have hf_toLp : f = hf_mem.toLp f := Lp.ext hf_mem.coeFn_toLp.symm
  have hpair (ϕ : smoothCompactSubmodule n) :
      weightedInner (gaussianWeight n) u_lp
        (weightedShiftedLaplacianAdj (gaussianWeight n) ξ ϕ.1) =
      weightedInner (gaussianWeight n) f ϕ.1 := by
    have hinner : ⟪(ContinuousLinearMap.adjoint A) f, gaussianShiftedDenseMap n ξ ϕ⟫_ℂ =
        ⟪f, gaussianTestToLpLinearMap n ϕ⟫_ℂ := by
      rw [ContinuousLinearMap.adjoint_inner_left,
        gaussianShiftedLeftInverseOnClosure_apply_dense hn ξ ϕ]
    have hlhs : ⟪(ContinuousLinearMap.adjoint A) f, gaussianShiftedDenseMap n ξ ϕ⟫_ℂ =
        weightedInner (gaussianWeight n) u_lp
          (weightedShiftedLaplacianAdj (gaussianWeight n) ξ ϕ.1) := by
      have hm_adj := memLp_weightedShiftedLaplacianAdj hφ ξ ϕ.2.1 ϕ.2.2
      change ⟪u_lp, hm_adj.toLp _⟫_ℂ = _
      rw [← inner_toLp_eq_weightedInner hmeas hu_mem hm_adj, ← hu_toLp]
    have hrhs : ⟪f, gaussianTestToLpLinearMap n ϕ⟫_ℂ =
        weightedInner (gaussianWeight n) f ϕ.1 := by
      have hm_ϕ := Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
        (μ := volume) hφ.continuous ϕ.2.1.continuous ϕ.2.2
      change ⟪f, hm_ϕ.toLp ϕ.1⟫_ℂ = _
      rw [← inner_toLp_eq_weightedInner hmeas hf_mem hm_ϕ, ← hf_toLp]
    exact hlhs.symm.trans (hinner.trans hrhs)
  rw [hasWeakShiftedLaplacian_iff]
  refine ⟨memLpLoc_of_memLp_expWeightMeasure hφ.continuous hu_mem,
    memLpLoc_of_memLp_expWeightMeasure hφ.continuous hf_mem, fun ψ hψ hψc ↦ ?_⟩
  let ϕ_fn : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun x ↦ conj (ψ x) * (Real.exp (gaussianWeight n x) : ℂ)
  have hϕ_mem : ϕ_fn ∈ smoothCompactSubmodule n :=
    ⟨(Complex.conjCLE.contDiff.comp hψ).mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ)),
      (hψc.comp_left (map_zero _)).mul_right⟩
  have hid := congrArg conj (hpair ⟨ϕ_fn, hϕ_mem⟩)
  have hlhs : conj (weightedInner (gaussianWeight n) u_lp
      (weightedShiftedLaplacianAdj (gaussianWeight n) ξ ϕ_fn)) =
      ∫ x, u_lp x * (Δ ψ x + ξ * ψ x) := by
    rw [weightedInner_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [ϕ_fn]
    rw [weightedShiftedLaplacianAdj_conj_mul_exp_gaussian]
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    have hexp : (Real.exp (gaussianWeight n x) : ℂ) *
        (Real.exp (-gaussianWeight n x) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    linear_combination u_lp x * (Δ ψ x + ξ * ψ x) * hexp
  have hrhs : conj (weightedInner (gaussianWeight n) f ϕ_fn) = ∫ x, f x * ψ x := by
    rw [weightedInner_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [ϕ_fn]
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    have hexp : (Real.exp (gaussianWeight n x) : ℂ) *
        (Real.exp (-gaussianWeight n x) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    linear_combination f x * ψ x * hexp
  exact hlhs.symm.trans (hid.trans hrhs)

/-- Pointwise squared `Lp` norm estimate
$\|R_\xi f\|_{L^2(e^{-\|x\|^2})}^2 \le \frac{1}{8n} \|f\|_{L^2(e^{-\|x\|^2})}^2$. -/
theorem norm_shiftedLaplacianRightInverse_apply_sq_le {n : ℕ} (hn : 1 ≤ n) (ξ : ℂ)
    (f : Lp ℂ 2 (Complex.expWeightMeasure volume (gaussianWeight n))) :
    ‖shiftedLaplacianRightInverse hn ξ f‖ ^ 2 ≤ (1 / (8 * (n : ℝ))) * ‖f‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < 8 * (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hle : ‖shiftedLaplacianRightInverse hn ξ f‖ ≤ (1 / √(8 * (n : ℝ))) * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (norm_shiftedLaplacianRightInverse_le hn ξ) (norm_nonneg f))
  calc ‖shiftedLaplacianRightInverse hn ξ f‖ ^ 2
      ≤ ((1 / √(8 * (n : ℝ))) * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (1 / (8 * (n : ℝ))) * ‖f‖ ^ 2 := by
        rw [mul_pow, one_div_pow, Real.sq_sqrt hn_pos.le]

end ShiftedLaplacianSolvability

end Papers.arxiv_2106_03938
