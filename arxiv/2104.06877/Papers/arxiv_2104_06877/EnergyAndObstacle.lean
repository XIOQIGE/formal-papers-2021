/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhi Li, Hongyu Liu, Lan Tang, Jiangwen
   Wang, "Boundary homogenization of a class of obstacle problems", arXiv:2104.06877v1,
   https://arxiv.org/abs/2104.06877. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.EllipticObstacle

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Boundary Obstacle Energy Functionals, Perforated Geometry, and Minimizer Existence

Variational setup and well-posedness for the boundary homogenization of elliptic obstacle problems
on bounded $C^{1,\alpha}$ domains $D \subseteq \mathbb{R}^n$ ($n \ge 3$) with separated boundary
partition $\partial D = \Gamma \cup \Sigma$:

1. **Smooth restriction and perforated boundary geometry**:
   `sobolevOfContDiff`, `perforatedRadius` ($r_{\epsilon, k} = \tilde{r}_{\epsilon, k}
   \epsilon^{(n-1)/(n-2)}$), `interiorPerforationSet` ($T_\epsilon$), `boundaryPerforationSet`
   ($S_\epsilon$), `perforationDensity` ($\mu_\epsilon$), and `metricTensorOfEllipticField`
   ($g = (\det(\gamma^T \gamma))^{1/(n-2)} (\gamma^T \gamma)^{-1}$ satisfying $|g|^{1/2} g^{-1} =
   \gamma^T \gamma$).
2. **Microscopic and homogenized obstacle admissible sets & energy functionals**:
   `obstacleAdmissibleSet` ($K_\epsilon$), `homogenizedAdmissibleSet` ($\widetilde{K}$),
   `microEnergy` ($J$), and `homogenizedEnergy` ($J_\mu$ with $c_n = 1$).
3. **Existence and uniqueness of minimizers & ball-packing bounds**:
   `existsUnique_microMinimizer`, `existsUnique_homogenizedMinimizer`, and
   `card_separatedCenters_le`.

## Main declarations

* `Papers.arxiv_2104_06877.sobolevOfContDiff`
* `Papers.arxiv_2104_06877.perforatedRadius`
* `Papers.arxiv_2104_06877.interiorPerforationSet`
* `Papers.arxiv_2104_06877.boundaryPerforationSet`
* `Papers.arxiv_2104_06877.perforationDensity`
* `Papers.arxiv_2104_06877.metricTensorOfEllipticField`
* `Papers.arxiv_2104_06877.obstacleAdmissibleSet`
* `Papers.arxiv_2104_06877.homogenizedAdmissibleSet`
* `Papers.arxiv_2104_06877.microEnergy`
* `Papers.arxiv_2104_06877.homogenizedEnergy`
* `Papers.arxiv_2104_06877.existsUnique_microMinimizer`
* `Papers.arxiv_2104_06877.continuous_homogenizedEnergy`
* `Papers.arxiv_2104_06877.strictConvexOn_homogenizedEnergy`
* `Papers.arxiv_2104_06877.isNormCoerciveOn_homogenizedEnergy`
* `Papers.arxiv_2104_06877.existsUnique_homogenizedMinimizer`

## Source correspondence

* `main.tex` (`arXiv:2104.06877v1`, Section 1 & Section 3):
  domain and boundary partition ``, variational obstacle problem `` and
  ``, perforated boundary sets ``, density ``,
  homogenized energy functional in ``, and metric tensor $g$ in ``.

## Formalization Notes

* In `` (`main.tex:315`), the homogenized energy is written with an undefined constant
  $c_n$, whereas the abstract (`main.tex:246`), `` (`main.tex:372`), and Step (ii) of
  `` (`main.tex:481`) fix $c_n = 1$; `homogenizedEnergy` uses $c_n = 1$.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2104_06877

open EllipticPDE TauCeti TauCeti.PDE

/-! ### 1. Smooth Functions in $W^{1,2}(D)$ -/

section SmoothRestriction

variable {n : ℕ}

private noncomputable def closureCutoffTestFunction
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n)))) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
  let hKcpt : IsCompact (closure (D : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isBoundedLipschitzDomain_iff.mp hD).1.isCompact_closure
  let h := hKcpt.exists_contDiff_cutoff_with_bounds isOpen_univ (subset_univ _)
  let hSpec := Classical.choose_spec (Classical.choose_spec h)
  { toFun := Classical.choose h
    contDiff' := hSpec.1
    hasCompactSupport' := hSpec.2.2.2.1
    tsupport_subset' := subset_univ _ }

private lemma closureCutoffTestFunction_eq_one_on_closure
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closure (D : Set (EuclideanSpace ℝ (Fin n)))) :
    closureCutoffTestFunction hD x = 1 := by
  let hKcpt : IsCompact (closure (D : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isBoundedLipschitzDomain_iff.mp hD).1.isCompact_closure
  let h := hKcpt.exists_contDiff_cutoff_with_bounds isOpen_univ (subset_univ _)
  exact interior_subset ((Classical.choose_spec (Classical.choose_spec h)).2.2.1 hx)

private noncomputable def mulClosureCutoffTestFunction
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
  { toFun := fun x ↦ closureCutoffTestFunction hD x * f x
    contDiff' := (closureCutoffTestFunction hD).contDiff.mul hf
    hasCompactSupport' := (closureCutoffTestFunction hD).hasCompactSupport.mul_right
    tsupport_subset' := subset_univ _ }

/-- Restriction of a smooth function `f ∈ C^∞(ℝ^n)` to `W^{1,2}(D)` on a bounded Lipschitz
domain `D ⊆ ℝ^n`, obtained by multiplying `f` by a smooth cutoff equal to `1` on `closure D`. -/
def sobolevOfContDiff {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) : W1p volume D 2 :=
  W1p.restrictL (le_top : D ≤ ⊤)
    (W1p.ofTestFunctionₗ volume ⊤ 2 (mulClosureCutoffTestFunction hD hf))

/-- Pointwise a.e. equality `W1p.value (sobolevOfContDiff hD hf) = f` on `D`. -/
theorem value_sobolevOfContDiff_ae {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) :
    W1p.value (sobolevOfContDiff hD hf) =ᵐ[
      volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] f := by
  dsimp only [sobolevOfContDiff]
  have h1 := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) (le_top : D ≤ ⊤)
    (mulClosureCutoffTestFunction hD hf)
  have h2 : (mulClosureCutoffTestFunction hD hf : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] f := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    change closureCutoffTestFunction hD x * f x = f x
    rw [closureCutoffTestFunction_eq_one_on_closure hD (subset_closure hx), one_mul]
  exact h1.trans h2

/-- Euclidean frontier trace of `sobolevOfContDiff hD hf` equals `f` `σ_∂`-a.e. -/
theorem frontierTraceEuclidL_sobolevOfContDiff_ae (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) :
    frontierTraceEuclidL hd hD (sobolevOfContDiff hD hf) =ᵐ[
      euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))] f :=
  frontierTraceEuclidL_ae_eq_of_continuousOn hd hD hf.continuous.continuousOn
    (value_sobolevOfContDiff_ae hD hf)

/-- Weak gradient `W1p.gradient (sobolevOfContDiff hD hf)` agrees a.e. on `D` with `gradient f`. -/
theorem gradient_sobolevOfContDiff_ae {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) :
    (W1p.gradient (sobolevOfContDiff hD hf) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] gradient f := by
  dsimp only [sobolevOfContDiff]
  have h1 := W1p.gradient_restrictL_ae (mu := volume) (p := 2) (le_top : D ≤ ⊤)
    (W1p.ofTestFunctionₗ volume ⊤ 2 (mulClosureCutoffTestFunction hD hf))
  have h2 : (W1p.gradient (W1p.ofTestFunctionₗ volume (⊤ : Opens _) (2 : ℝ≥0∞)
      (mulClosureCutoffTestFunction hD hf)) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      gradient (mulClosureCutoffTestFunction hD hf : EuclideanSpace ℝ (Fin n) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    have hg := gradientTestFunctionLp_apply_ae (mu := volume) (2 : ℝ≥0∞)
      (mulClosureCutoffTestFunction hD hf)
    simp only [Opens.coe_top, Measure.restrict_univ] at hg
    exact ae_restrict_of_ae hg
  have h3 : gradient (mulClosureCutoffTestFunction hD hf : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] gradient f := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    have hev : (mulClosureCutoffTestFunction hD hf : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] f := by
      filter_upwards [D.isOpen.mem_nhds hx] with y hy
      change closureCutoffTestFunction hD y * f y = f y
      rw [closureCutoffTestFunction_eq_one_on_closure hD (subset_closure hy), one_mul]
    exact hev.gradient_eq
  exact h1.trans (h2.trans h3)

end SmoothRestriction

/-! ### 2. Perforated Boundary Geometry, Density $\mu_\epsilon$, and Metric Tensor $g$ -/

section PerforatedGeometry

variable {n : ℕ}

/-- Perforated ball radius $r_{\epsilon, k} = \tilde{r}_{\epsilon, k} \epsilon^{(n-1)/(n-2)}$. -/
@[expose] def perforatedRadius (n : ℕ) (ε rTilde : ℝ) : ℝ :=
  rTilde * ε ^ (((n : ℝ) - 1) / ((n : ℝ) - 2))

/-- Definitional unfolding of `perforatedRadius`. -/
theorem perforatedRadius_def (n : ℕ) (ε rTilde : ℝ) :
    perforatedRadius n ε rTilde = rTilde * ε ^ (((n : ℝ) - 1) / ((n : ℝ) - 2)) := rfl

/-- Positivity of `perforatedRadius n ε rTilde` when `0 < ε` and `0 < rTilde`. -/
theorem perforatedRadius_pos {ε rTilde : ℝ} (hε : 0 < ε) (hr : 0 < rTilde) :
    0 < perforatedRadius n ε rTilde :=
  mul_pos hr (Real.rpow_pos_of_pos hε _)

/-- For `n ≥ 3`, `0 < c₁ ≤ rTilde ≤ c₂`, and sufficiently small `ε > 0`,
`perforatedRadius n ε rTilde < ε`. -/
theorem perforatedRadius_lt_self (hn : 3 ≤ n) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ⦃ε rTilde : ℝ⦄, 0 < ε → ε < ε₀ → rTilde ≤ c₂ →
      perforatedRadius n ε rTilde < ε := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hexp : (0 : ℝ) < 1 / ((n : ℝ) - 2) := div_pos zero_lt_one hn2
  let ε₀ : ℝ := min 1 ((2 * c₂)⁻¹ ^ ((n : ℝ) - 2))
  refine ⟨ε₀, lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _),
    fun ε rTilde hε hε_lt hr ↦ ?_⟩
  have hε2 : ε < (2 * c₂)⁻¹ ^ ((n : ℝ) - 2) := hε_lt.trans_le (min_le_right _ _)
  have hsplit : ((n : ℝ) - 1) / ((n : ℝ) - 2) = 1 + 1 / ((n : ℝ) - 2) := by
    field_simp; ring
  rw [perforatedRadius_def, hsplit, Real.rpow_add hε, Real.rpow_one]
  have hrpow_lt : ε ^ (1 / ((n : ℝ) - 2)) < (2 * c₂)⁻¹ := by
    calc ε ^ (1 / ((n : ℝ) - 2))
        < ((2 * c₂)⁻¹ ^ ((n : ℝ) - 2)) ^ (1 / ((n : ℝ) - 2)) :=
          Real.rpow_lt_rpow hε.le hε2 hexp
      _ = (2 * c₂)⁻¹ := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hn2.ne', Real.rpow_one]
  have hmul : rTilde * (ε * ε ^ (1 / ((n : ℝ) - 2))) ≤ c₂ * (ε * ε ^ (1 / ((n : ℝ) - 2))) :=
    mul_le_mul_of_nonneg_right hr (by positivity)
  have hlt : c₂ * (ε * ε ^ (1 / ((n : ℝ) - 2))) < c₂ * (ε * (2 * c₂)⁻¹) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hrpow_lt hε) hc₂
  have hhalf : c₂ * (ε * (2 * c₂)⁻¹) = ε / 2 := by field_simp
  linarith

/-- Interior perforated region $T_\epsilon = (\bigcup_k B_{r_{\epsilon, k}}(x_{\epsilon, k}))
\cap D$. -/
@[expose] def interiorPerforationSet {ι : Type*} (D : Opens (EuclideanSpace ℝ (Fin n)))
    (x₀ : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (⋃ k, Metric.ball (x₀ k) (r k)) ∩ (D : Set (EuclideanSpace ℝ (Fin n)))

/-- Boundary perforated region $S_\epsilon = (\bigcup_k B_{r_{\epsilon, k}}(x_{\epsilon, k}))
\cap \Sigma$. -/
@[expose] def boundaryPerforationSet {ι : Type*} (Sigma : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (⋃ k, Metric.ball (x₀ k) (r k)) ∩ Sigma

/-- Definitional unfolding of `interiorPerforationSet`. -/
theorem interiorPerforationSet_def {ι : Type*} (D : Opens (EuclideanSpace ℝ (Fin n)))
    (x₀ : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ) :
    interiorPerforationSet D x₀ r =
      (⋃ k, Metric.ball (x₀ k) (r k)) ∩ (D : Set (EuclideanSpace ℝ (Fin n))) := rfl

/-- Definitional unfolding of `boundaryPerforationSet`. -/
theorem boundaryPerforationSet_def {ι : Type*} (Sigma : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ : ι → EuclideanSpace ℝ (Fin n)) (r : ι → ℝ) :
    boundaryPerforationSet Sigma x₀ r = (⋃ k, Metric.ball (x₀ k) (r k)) ∩ Sigma := rfl

/-- Perforation density function $\mu_\epsilon(x)$, parameterized by the series coefficients
`cSeries k = ∑' i, C̃_{i+1} ε^i` and divergence field `divTerm x = ∇·(γᵀγ x)`. -/
def perforationDensity {ι : Type*} [Fintype ι] (ε : ℝ)
    (x₀ : ι → EuclideanSpace ℝ (Fin n)) (rTilde : ι → ℝ)
    (cSeries : ι → ℝ) (divTerm : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : ι,
    (cSeries k * (rTilde k) ^ (n - 2)) / (ε * (rTilde k) ^ (n - 2) - 1) *
      divTerm x * (1 / ε) * (Metric.ball (x₀ k) ε).indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `perforationDensity`. -/
theorem perforationDensity_def {ι : Type*} [Fintype ι] (ε : ℝ)
    (x₀ : ι → EuclideanSpace ℝ (Fin n)) (rTilde : ι → ℝ)
    (cSeries : ι → ℝ) (divTerm : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    perforationDensity ε x₀ rTilde cSeries divTerm x =
      ∑ k : ι,
        (cSeries k * (rTilde k) ^ (n - 2)) / (ε * (rTilde k) ^ (n - 2) - 1) *
          divTerm x * (1 / ε) * (Metric.ball (x₀ k) ε).indicator (fun _ ↦ (1 : ℝ)) x := by
  dsimp only [perforationDensity]

/-- Riemannian metric matrix $g(x) = (\det(\gamma(x)^T \gamma(x)))^{\frac{1}{n-2}}
(\gamma(x)^T \gamma(x))^{-1}$ satisfying $|g(x)|^{1/2} g(x)^{-1} = \gamma(x)^T \gamma(x)$ in
dimension $n \ge 3$. -/
def metricTensorOfEllipticField (n : ℕ)
    (γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let A := (γ x)ᵀ * γ x
  (A.det ^ ((1 : ℝ) / ((n : ℝ) - 2))) • A⁻¹

/-- Definitional unfolding of `metricTensorOfEllipticField`. -/
theorem metricTensorOfEllipticField_def (n : ℕ)
    (γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    metricTensorOfEllipticField n γ x =
      (((γ x)ᵀ * γ x).det ^ ((1 : ℝ) / ((n : ℝ) - 2))) • ((γ x)ᵀ * γ x)⁻¹ := by
  dsimp only [metricTensorOfEllipticField]

private lemma inner_toEuclideanCLM_one (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪ξ, Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) ξ⟫_ℝ = ‖ξ‖ ^ 2 := by
  have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) ξ = ξ := by
    rw [Matrix.toEuclideanCLM_apply]
    ext i
    simp [Matrix.toEuclideanLin]
  rw [h1, real_inner_self_eq_norm_sq]

/-- For a uniformly positive symmetric matrix field `γ` in dimension `n ≥ 3`, the induced
metric tensor `g = metricTensorOfEllipticField n γ x` is symmetric and satisfies
`|g.det|^(1/2) • g⁻¹ = (γ x)ᵀ * γ x`. -/
theorem det_metricTensorOfEllipticField_rpow_smul_inv (hn : 3 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin n))}
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn s γ a b)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ s) :
    let g := metricTensorOfEllipticField n γ x
    g.IsSymm ∧ (|g.det| ^ ((1 : ℝ) / 2)) • g⁻¹ = (γ x)ᵀ * γ x := by
  dsimp only [metricTensorOfEllipticField]
  have hsq : IsUniformlyPositiveSymmetricOn s (fun y ↦ (γ y)ᵀ * γ y) (a ^ 2) (b ^ 2) := hγ.sq
  set A := (γ x)ᵀ * γ x
  have hA_symm : A.IsSymm := hsq.isSymm hx
  have hA_det_ne : A.det ≠ 0 := hsq.det_ne_zero hx
  have hA_det_pos : 0 < A.det := by
    rcases lt_or_gt_of_ne hA_det_ne with hneg | hpos
    · exfalso
      have h_ev : ∃ t ∈ Icc (0 : ℝ) 1, ((1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • A).det = 0 :=
        intermediate_value_Icc' zero_le_one
          (Continuous.continuousOn (by fun_prop))
          ⟨by simpa using hneg.le, by simp⟩
      obtain ⟨t, ht, hdet0⟩ := h_ev
      have hcomb : IsUniformlyPositiveSymmetricOn s
          (fun y ↦ (1 - t) • (1 : Matrix (Fin n) (Fin n) ℝ) + t • ((γ y)ᵀ * γ y))
          ((1 - t) * 1 + t * a ^ 2) ((1 - t) * 1 + t * b ^ 2) := by
        have ha2 : 0 < a ^ 2 := sq_pos_of_pos hγ.pos
        have hlow_c : 0 < (1 - t) * 1 + t * a ^ 2 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · norm_num
          · nlinarith [ht.2, mul_pos ht_pos ha2]
        refine ⟨hlow_c, by nlinarith [ht.1, ht.2, hsq.le], fun y hy ↦ ⟨?_, fun ξ ↦ ⟨?_, ?_⟩⟩⟩
        · exact (Matrix.isSymm_one.smul (1 - t)).add ((hsq.isSymm hy).smul t)
        · simp only [map_add, map_smul, add_apply, smul_apply, inner_add_right,
            inner_smul_right, inner_toEuclideanCLM_one]
          nlinarith [ht.1, ht.2, hsq.lower_bound hy ξ]
        · simp only [map_add, map_smul, add_apply, smul_apply, inner_add_right,
            inner_smul_right, inner_toEuclideanCLM_one]
          nlinarith [ht.1, ht.2, hsq.upper_bound hy ξ]
      exact hcomb.det_ne_zero hx hdet0
    · exact hpos
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  set c : ℝ := A.det ^ ((1 : ℝ) / ((n : ℝ) - 2))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hA_det_pos _
  have hg_symm : (c • A⁻¹).IsSymm := (hA_symm.inv).smul c
  refine ⟨hg_symm, ?_⟩
  have hg_det : (c • A⁻¹).det = c ^ n * A.det⁻¹ := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hg_det_pos : 0 < (c • A⁻¹).det := by
    rw [hg_det]
    exact mul_pos (pow_pos hc_pos n) (inv_pos.mpr hA_det_pos)
  have hg_inv : (c • A⁻¹)⁻¹ = c⁻¹ • A := by
    have hunit_det : IsUnit A.det := Ne.isUnit hA_det_ne
    have hmul : (c • A⁻¹) * (c⁻¹ • A) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul,
        Matrix.nonsing_inv_mul A hunit_det]
    exact Matrix.inv_eq_right_inv hmul
  rw [abs_of_pos hg_det_pos, hg_det, hg_inv, smul_smul]
  have hpow_eq : (c ^ n * A.det⁻¹) ^ ((1 : ℝ) / 2) * c⁻¹ = 1 := by
    have hcn : c ^ n = A.det ^ ((n : ℝ) / ((n : ℝ) - 2)) := by
      rw [← Real.rpow_natCast c n, ← Real.rpow_mul hA_det_pos.le, one_div_mul_eq_div]
    have hAinv : A.det⁻¹ = A.det ^ (-1 : ℝ) := Real.rpow_neg_one A.det |>.symm
    rw [hcn, hAinv, ← Real.rpow_add hA_det_pos, ← Real.rpow_mul hA_det_pos.le]
    have hcinv : c⁻¹ = A.det ^ (-((1 : ℝ) / ((n : ℝ) - 2))) := by
      rw [← Real.rpow_neg hA_det_pos.le]
    rw [hcinv, ← Real.rpow_add hA_det_pos]
    have hexp0 :
        ((n : ℝ) / ((n : ℝ) - 2) + -1) * ((1 : ℝ) / 2) + -((1 : ℝ) / ((n : ℝ) - 2)) = 0 := by
      field_simp; ring
    rw [hexp0, Real.rpow_zero]
  rw [hpow_eq, one_smul]

/-- Euclidean volume-packing bound on pairwise `2ε`-separated centers `x₀ : ι → ℝ^n` inside
a bounded set `Sigma`: `Fintype.card ι ≤ (2 * R / ε) ^ n` whenever `Sigma ⊆ closedBall 0 R`
and `ε ≤ R`. -/
theorem card_separatedCenters_le {ι : Type*} [Fintype ι] (hd : 0 < n)
    {Sigma : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hR : 0 < R)
    (hSigma_ball : Sigma ⊆ Metric.closedBall 0 R)
    {x₀ : ι → EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ k, x₀ k ∈ Sigma)
    {ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hsep : ∀ ⦃k₁ k₂ : ι⦄, k₁ ≠ k₂ → 2 * ε ≤ dist (x₀ k₁) (x₀ k₂)) :
    (Fintype.card ι : ℝ) ≤ (2 * R / ε) ^ n := by
  have : Nonempty (Fin n) := ⟨⟨0, hd⟩⟩
  have hdisj : (univ : Set ι).PairwiseDisjoint fun k ↦ Metric.ball (x₀ k) ε := by
    intro k₁ _ k₂ _ hne
    exact Metric.ball_disjoint_ball (by linarith [hsep hne])
  have hsub : (⋃ k : ι, Metric.ball (x₀ k) ε) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R) := by
    intro y hy
    rw [mem_iUnion] at hy
    obtain ⟨k, hyk⟩ := hy
    rw [mem_ball] at hyk ⊢
    have hxk : dist (x₀ k) 0 ≤ R := by simpa [mem_closedBall] using hSigma_ball (hx₀ k)
    calc dist y 0 ≤ dist y (x₀ k) + dist (x₀ k) 0 := dist_triangle y (x₀ k) 0
      _ < ε + R := add_lt_add_of_lt_of_le hyk hxk
      _ ≤ 2 * R := by linarith
  have hvol_le : volume (⋃ k : ι, Metric.ball (x₀ k) ε) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) :=
    measure_mono hsub
  have hunion_eq : (⋃ k : ι, Metric.ball (x₀ k) ε) =
      ⋃ k ∈ (Finset.univ : Finset ι), Metric.ball (x₀ k) ε := by
    ext y; simp
  rw [hunion_eq, measure_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hdisj (mem_univ k₁) (mem_univ k₂) hne)
    (fun _ _ ↦ isOpen_ball.measurableSet)] at hvol_le
  simp_rw [EuclideanSpace.volume_ball, Fintype.card_fin] at hvol_le
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hvol_le
  have hgamma_pos : 0 < √Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n) (Real.Gamma_pos_of_pos (by positivity))
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top) hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal hgamma_pos.le,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hgamma_pos.le, ← mul_assoc] at hreal
  have hreal' : (Fintype.card ι : ℝ) * ε ^ n ≤ (2 * R) ^ n :=
    le_of_mul_le_mul_right hreal hgamma_pos
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hε n)).mpr hreal'

end PerforatedGeometry

/-! ### 3. Admissible Sets, Energies, and Existence/Uniqueness of Minimizers -/

section VariationalWellPosedness

variable {n : ℕ}

/-- Microscopic obstacle admissible set $K_\epsilon = \{ v \in H^1(D) : v|_{\Gamma} = \psi
\text{ and } v|_{S_\epsilon} \ge \varphi \}$. -/
@[expose] def obstacleAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (ψ φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (S_ε : Set (EuclideanSpace ℝ (Fin n))) :
    Set (W1p volume D 2) :=
  {v | v - sobolevOfContDiff hD hψ ∈ scalarMixedDirichletSubmodule hd hD Γ ∧
    ∀ᵐ x ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ S_ε → φ x ≤ frontierTraceEuclidL hd hD v x}

/-- Homogenized admissible set $\widetilde{K} = \{ v \in H^1(D) : v|_{\Gamma} = \psi \}$. -/
@[expose] def homogenizedAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) : Set (W1p volume D 2) :=
  {v | v - sobolevOfContDiff hD hψ ∈ scalarMixedDirichletSubmodule hd hD Γ}

/-- Microscopic Dirichlet energy $J(v) = \int_D |\gamma \nabla v|^2 \, dx$. -/
@[expose] def microEnergy (γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (D : Opens (EuclideanSpace ℝ (Fin n))) (v : W1p volume D 2) : ℝ :=
  symMatrixEnergy γ D v

/-- Homogenized energy functional $J_\mu(v) = \int_D |\gamma \nabla v|^2 \, dx +
\int_\Sigma (v - \varphi)_-^2 \mu(x) \, dS_x$ (with $c_n = 1$). -/
@[expose] def homogenizedEnergy (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Set (EuclideanSpace ℝ (Fin n))) (φ μ : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : W1p volume D 2) : ℝ :=
  symMatrixEnergy γ D v +
    ∫ x in Sigma, (max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x
      ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `microEnergy`. -/
theorem microEnergy_def (γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (D : Opens (EuclideanSpace ℝ (Fin n))) (v : W1p volume D 2) :
    microEnergy γ D v = symMatrixEnergy γ D v := rfl

/-- Definitional unfolding of `homogenizedEnergy`. -/
theorem homogenizedEnergy_def (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Set (EuclideanSpace ℝ (Fin n))) (φ μ : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : W1p volume D 2) :
    homogenizedEnergy hd hD γ Sigma φ μ v =
      symMatrixEnergy γ D v +
        ∫ x in Sigma, (max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x
          ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) := rfl

/-- Membership characterization for `homogenizedAdmissibleSet`. -/
@[simp]
theorem mem_homogenizedAdmissibleSet_iff (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {hψ : ContDiff ℝ ∞ ψ} {v : W1p volume D 2} :
    v ∈ homogenizedAdmissibleSet hd hD Γ ψ hψ ↔
      v - sobolevOfContDiff hD hψ ∈ scalarMixedDirichletSubmodule hd hD Γ := Iff.rfl

/-- Membership characterization for `obstacleAdmissibleSet`. -/
@[simp]
theorem mem_obstacleAdmissibleSet_iff (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {ψ φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {hψ : ContDiff ℝ ∞ ψ} {S_ε : Set (EuclideanSpace ℝ (Fin n))} {v : W1p volume D 2} :
    v ∈ obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε ↔
      v ∈ homogenizedAdmissibleSet hd hD Γ ψ hψ ∧
        ∀ᵐ x ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))),
          x ∈ S_ε → φ x ≤ frontierTraceEuclidL hd hD v x := Iff.rfl

/-- `homogenizedAdmissibleSet` is convex. -/
theorem convex_homogenizedAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) :
    Convex ℝ (homogenizedAdmissibleSet hd hD Γ ψ hψ) := by
  have heq : homogenizedAdmissibleSet hd hD Γ ψ hψ =
      (fun v : W1p volume D 2 ↦ sobolevOfContDiff hD hψ + v) ''
        (scalarMixedDirichletSubmodule hd hD Γ : Set (W1p volume D 2)) := by
    ext v
    simp only [mem_homogenizedAdmissibleSet_iff, SetLike.mem_coe, mem_image]
    exact ⟨fun hv ↦ ⟨v - sobolevOfContDiff hD hψ, hv, add_sub_cancel _ _⟩,
      fun ⟨w, hw, hvw⟩ ↦ by simpa [← hvw] using hw⟩
  rw [heq]
  exact (scalarMixedDirichletSubmodule hd hD Γ).convex.translate (sobolevOfContDiff hD hψ)

/-- `homogenizedAdmissibleSet` is norm-closed in `W^{1,2}(D)`. -/
theorem isClosed_homogenizedAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) :
    IsClosed (homogenizedAdmissibleSet hd hD Γ ψ hψ) := by
  have hpre : homogenizedAdmissibleSet hd hD Γ ψ hψ =
      (fun v : W1p volume D 2 ↦ partialBoundaryTraceL hd hD Γ (v - sobolevOfContDiff hD hψ)) ⁻¹'
        {0} := by
    ext v
    simp only [mem_homogenizedAdmissibleSet_iff, mem_preimage, mem_singleton_iff,
      mem_scalarMixedDirichletSubmodule_iff]
  rw [hpre]
  exact isClosed_singleton.preimage
    ((partialBoundaryTraceL hd hD Γ).continuous.comp (continuous_id.sub continuous_const))

/-- `homogenizedAdmissibleSet` is weakly sequentially closed in `W^{1,2}(D)`. -/
theorem isWeakSeqClosed_homogenizedAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) :
    IsWeakSeqClosed (homogenizedAdmissibleSet hd hD Γ ψ hψ) :=
  IsClosed.isWeakSeqClosed_of_convex
    (isClosed_homogenizedAdmissibleSet hd hD Γ ψ hψ)
    (convex_homogenizedAdmissibleSet hd hD Γ ψ hψ)

/-- `obstacleAdmissibleSet` is convex. -/
theorem convex_obstacleAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (ψ φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (S_ε : Set (EuclideanSpace ℝ (Fin n))) :
    Convex ℝ (obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε) := by
  intro u hu v hv s t hs ht hst
  rw [mem_obstacleAdmissibleSet_iff] at hu hv ⊢
  refine ⟨convex_homogenizedAdmissibleSet hd hD Γ ψ hψ hu.1 hv.1 hs ht hst, ?_⟩
  have hlin : (frontierTraceEuclidL hd hD (s • u + t • v) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ s * frontierTraceEuclidL hd hD u x + t * frontierTraceEuclidL hd hD v x := by
    rw [map_add, map_smul, map_smul]
    filter_upwards [Lp.coeFn_add (s • frontierTraceEuclidL hd hD u)
        (t • frontierTraceEuclidL hd hD v),
      Lp.coeFn_smul s (frontierTraceEuclidL hd hD u),
      Lp.coeFn_smul t (frontierTraceEuclidL hd hD v)] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  filter_upwards [hu.2, hv.2, hlin] with x hxu hxv hxlin hxS
  rw [hxlin]
  calc φ x = s * φ x + t * φ x := by linear_combination -φ x * hst
    _ ≤ s * frontierTraceEuclidL hd hD u x + t * frontierTraceEuclidL hd hD v x :=
      add_le_add (mul_le_mul_of_nonneg_left (hxu hxS) hs)
        (mul_le_mul_of_nonneg_left (hxv hxS) ht)

/-- `obstacleAdmissibleSet` is norm-closed in `W^{1,2}(D)`. -/
theorem isClosed_obstacleAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (ψ φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (S_ε : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε) := by
  refine IsSeqClosed.isClosed fun u l hu hlim ↦ ?_
  rw [mem_obstacleAdmissibleSet_iff]
  refine ⟨(isClosed_homogenizedAdmissibleSet hd hD Γ ψ hψ).isSeqClosed
    (fun k ↦ (hu k).1) hlim, ?_⟩
  have htr_lim : Tendsto (fun k ↦ frontierTraceEuclidL hd hD (u k)) atTop
      (𝓝 (frontierTraceEuclidL hd hD l)) :=
    ((frontierTraceEuclidL hd hD).continuous.tendsto l).comp hlim
  obtain ⟨sub, _, hsub_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htr_lim).exists_seq_tendsto_ae
  have h_all : ∀ᵐ x ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))),
      ∀ k, x ∈ S_ε → φ x ≤ frontierTraceEuclidL hd hD (u (sub k)) x :=
    ae_all_iff.mpr fun k ↦ (hu (sub k)).2
  filter_upwards [hsub_ae, h_all] with x hx_lim hx_ge hxS
  exact ge_of_tendsto' hx_lim fun k ↦ hx_ge k hxS

/-- `obstacleAdmissibleSet` is weakly sequentially closed in `W^{1,2}(D)`. -/
theorem isWeakSeqClosed_obstacleAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (ψ φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (S_ε : Set (EuclideanSpace ℝ (Fin n))) :
    IsWeakSeqClosed (obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε) :=
  IsClosed.isWeakSeqClosed_of_convex
    (isClosed_obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε)
    (convex_obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε)

private lemma strictConvex_half_implies_general {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {f : E → ℝ} (hf : ConvexOn ℝ S f)
    (hmid : ∀ u v : E, u ∈ S → v ∈ S → u ≠ v →
      f ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) < (1 / 2 : ℝ) * f u + (1 / 2 : ℝ) * f v) :
    StrictConvexOn ℝ S f := by
  refine ⟨hS, fun u hu v hv huv s t hs ht hst ↦ ?_⟩
  by_cases hst_half : s = 1 / 2
  · have ht_half : t = 1 / 2 := by linarith
    rw [hst_half, ht_half]
    exact hmid u v hu hv huv
  · wlog hlt : s < 1 / 2 generalizing u v s t
    · have ht_lt : t < 1 / 2 := by
        have hgt : 1 / 2 < s := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hst_half)
        linarith
      have hres := this v hv u hu huv.symm t s ht hs (by linarith) (by linarith) ht_lt
      dsimp only [smul_eq_mul] at hres ⊢
      rw [add_comm (t • v), add_comm (t * f v)] at hres
      exact hres
    · have hmid_pt : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ S :=
        hS hu hv (by positivity) (by positivity) (by norm_num)
      have hdecomp : s • u + t • v =
          (2 * s) • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) + (t - s) • v := by
        have hsu : (2 * s) * (1 / 2 : ℝ) = s := by ring
        calc s • u + t • v
            = s • u + (s + (t - s)) • v := by rw [add_sub_cancel]
          _ = s • u + (s • v + (t - s) • v) := by rw [add_smul]
          _ = (2 * s) • ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) + (t - s) • v := by
              rw [smul_add, smul_smul, smul_smul, hsu]
              exact (add_assoc _ _ _).symm
      rw [hdecomp]
      have h1 := hf.2 hmid_pt hv (by positivity : (0 : ℝ) ≤ 2 * s)
        (by linarith : (0 : ℝ) ≤ t - s) (by linarith : 2 * s + (t - s) = 1)
      have h2 := mul_lt_mul_of_pos_left (hmid u v hu hv huv) (by linarith : 0 < 2 * s)
      dsimp only [smul_eq_mul] at h1 h2 ⊢
      linarith

/-- Strict convexity of `symMatrixEnergy γ D` on `homogenizedAdmissibleSet` when `D` is
preconnected and `σ_{∂D}(Γ) > 0`. -/
theorem strictConvexOn_symMatrixEnergy_homogenizedAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsPreconnected (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ_pos : 0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) Γ)
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    StrictConvexOn ℝ (homogenizedAdmissibleSet hd hD Γ ψ hψ) (symMatrixEnergy γ D) := by
  have hconv_dom : ConvexOn ℝ (homogenizedAdmissibleSet hd hD Γ ψ hψ) (symMatrixEnergy γ D) :=
    ⟨convex_homogenizedAdmissibleSet hd hD Γ ψ hψ,
      fun x _ y _ s t hs ht hst ↦ (convexOn_symMatrixEnergy hγ hγ_meas).2 trivial trivial hs ht hst⟩
  refine strictConvex_half_implies_general
    (convex_homogenizedAdmissibleSet hd hD Γ ψ hψ)
    hconv_dom
    fun u v hu hv huv ↦ ?_
  obtain ⟨c, hc_pos, hpoin⟩ := isCoercive_zeroTraceForm_partialTraceQuot hd hD Γ hconn hΓ_pos
  have hdiff_mem : u - v ∈ scalarMixedDirichletSubmodule hd hD Γ := by
    have heq : u - v = (u - sobolevOfContDiff hD hψ) - (v - sobolevOfContDiff hD hψ) := by abel
    rw [heq]
    exact (scalarMixedDirichletSubmodule hd hD Γ).sub_mem hu hv
  have hquot_zero : u - v ∈ (partialTraceQuotL hd hD Γ).ker := by
    rw [ker_partialTraceQuotL]
    exact hdiff_mem
  have hnorm_pos : 0 < ‖(⟨u - v, hquot_zero⟩ : (partialTraceQuotL hd hD Γ).ker)‖ := by
    change 0 < ‖u - v‖
    exact norm_pos_iff.mpr (sub_ne_zero.mpr huv)
  have hdir_pos : 0 < ‖W1p.gradient (u - v)‖ ^ 2 := by
    have h1 := hpoin ⟨u - v, hquot_zero⟩
    simp only [ContinuousLinearMap.zeroTraceForm_apply, dirichletEnergyForm_self] at h1
    exact lt_of_lt_of_le (mul_pos (mul_pos hc_pos hnorm_pos) hnorm_pos) h1
  have hhalf_pos : 0 < symMatrixEnergy γ D ((1 / 2 : ℝ) • (u - v)) := by
    have hlow := mul_norm_gradient_sq_le_symMatrixEnergy hγ hγ_meas ((1 / 2 : ℝ) • (u - v))
    have hgrad_smul : ‖W1p.gradient ((1 / 2 : ℝ) • (u - v))‖ ^ 2 =
        (1 / 4 : ℝ) * ‖W1p.gradient (u - v)‖ ^ 2 := by
      have hsub_eq : W1p.gradient ((1 / 2 : ℝ) • (u - v)) =
          (1 / 2 : ℝ) • W1p.gradient (u - v) := by
        rw [← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    rw [hgrad_smul] at hlow
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos hγ.pos) (mul_pos (by positivity) hdir_pos)) hlow
  have hmid := symMatrixEnergy_midpoint_identity hγ hγ_meas u v
  linarith

private lemma norm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have h2 : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h1
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma norm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h1
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private lemma coercive_scalar_bound {a c nv nd nu₀ ngv ngd ngu₀ Jv : ℝ}
    (hc : 0 ≤ c)
    (h1 : c * nd ^ 2 ≤ ngd ^ 2)
    (hlow : a ^ 2 * ngv ^ 2 ≤ Jv)
    (hgrad_tri : ngd ^ 2 ≤ 2 * ngv ^ 2 + 2 * ngu₀ ^ 2)
    (hu₀_le : ngu₀ ^ 2 ≤ nu₀ ^ 2)
    (hnorm_v : nv ^ 2 ≤ 2 * nd ^ 2 + 2 * nu₀ ^ 2) :
    (a ^ 2 * c / 4) * nv ^ 2 - a ^ 2 * (1 + c / 2) * nu₀ ^ 2 ≤ Jv := by
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have h_step1 : (a ^ 2 * c / 4) * nv ^ 2 ≤
      (a ^ 2 / 2) * (c * nd ^ 2) + (a ^ 2 * c / 2) * nu₀ ^ 2 := by
    have hmul : (a ^ 2 * c / 4) * nv ^ 2 ≤ (a ^ 2 * c / 4) * (2 * nd ^ 2 + 2 * nu₀ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm_v (by positivity)
    linarith
  have h_step2 : (a ^ 2 / 2) * (c * nd ^ 2) ≤ (a ^ 2 / 2) * ngd ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h_step3 : (a ^ 2 / 2) * ngd ^ 2 ≤ a ^ 2 * ngv ^ 2 + a ^ 2 * nu₀ ^ 2 := by
    have hgrad_le : ngd ^ 2 ≤ 2 * ngv ^ 2 + 2 * nu₀ ^ 2 := by linarith
    have hmul : (a ^ 2 / 2) * ngd ^ 2 ≤ (a ^ 2 / 2) * (2 * ngv ^ 2 + 2 * nu₀ ^ 2) :=
      mul_le_mul_of_nonneg_left hgrad_le (by positivity)
    linarith
  linarith

private lemma isNormCoerciveOn_symMatrixEnergy_translate (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsPreconnected (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ_pos : 0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) Γ)
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (u₀ : W1p volume D 2) :
    IsNormCoerciveOn (fun v ↦ (symMatrixEnergy γ D v : EReal))
      {v | v - u₀ ∈ scalarMixedDirichletSubmodule hd hD Γ} := by
  obtain ⟨c, hc_pos, hpoin⟩ := isCoercive_zeroTraceForm_partialTraceQuot hd hD Γ hconn hΓ_pos
  have ha_pos : 0 < a := hγ.pos
  have hκ_pos : 0 < a ^ 2 * c / 4 := by positivity
  refine isNormCoerciveOn_of_rpow_norm_le (α := a ^ 2 * c / 4) (p := (2 : ℝ))
    (β := a ^ 2 * (1 + c / 2) * ‖u₀‖ ^ 2) hκ_pos one_le_two fun v hv ↦ ?_
  rw [EReal.coe_le_coe_iff, Real.rpow_two]
  have hquot : v - u₀ ∈ (partialTraceQuotL hd hD Γ).ker := by
    rw [ker_partialTraceQuotL]
    exact hv
  have h1 : c * ‖v - u₀‖ ^ 2 ≤ ‖W1p.gradient (v - u₀)‖ ^ 2 := by
    have hp := hpoin ⟨v - u₀, hquot⟩
    simp only [ContinuousLinearMap.zeroTraceForm_apply, dirichletEnergyForm_self] at hp
    change c * ‖v - u₀‖ * ‖v - u₀‖ ≤ ‖W1p.gradient (v - u₀)‖ ^ 2 at hp
    rwa [mul_assoc, ← sq] at hp
  have hlow : a ^ 2 * ‖W1p.gradient v‖ ^ 2 ≤ symMatrixEnergy γ D v :=
    mul_norm_gradient_sq_le_symMatrixEnergy hγ hγ_meas v
  have hgrad_tri : ‖W1p.gradient (v - u₀)‖ ^ 2 ≤
      2 * ‖W1p.gradient v‖ ^ 2 + 2 * ‖W1p.gradient u₀‖ ^ 2 := by
    rw [W1p.gradient_sub]
    exact norm_sub_sq_le (W1p.gradient v) (W1p.gradient u₀)
  have hu₀_grad_le : ‖W1p.gradient u₀‖ ^ 2 ≤ ‖u₀‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (W1p.norm_gradient_le u₀)
  have hnorm_v : ‖v‖ ^ 2 ≤ 2 * ‖v - u₀‖ ^ 2 + 2 * ‖u₀‖ ^ 2 := by
    simpa only [sub_add_cancel] using norm_add_sq_le (v - u₀) u₀
  exact coercive_scalar_bound hc_pos.le h1 hlow hgrad_tri hu₀_grad_le hnorm_v

/-- Norm coercivity of `symMatrixEnergy γ D` on `homogenizedAdmissibleSet` when `D` is
preconnected and `σ_{∂D}(Γ) > 0`. -/
theorem isNormCoerciveOn_symMatrixEnergy_homogenizedAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsPreconnected (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ_pos : 0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) Γ)
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    IsNormCoerciveOn (fun v ↦ (symMatrixEnergy γ D v : EReal))
      (homogenizedAdmissibleSet hd hD Γ ψ hψ) :=
  isNormCoerciveOn_symMatrixEnergy_translate hd hD hconn hΓ_pos hγ hγ_meas
    (sobolevOfContDiff hD hψ)

/-- Existence and uniqueness of the microscopic obstacle energy minimizer
$u^\epsilon \in K_\epsilon$ whenever $K_\epsilon$ is nonempty on a preconnected $C^{1,\alpha}$
domain with nonempty Dirichlet boundary $\Gamma$. -/
theorem existsUnique_microMinimizer (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsPreconnected (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ_pos : 0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) Γ)
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    {ψ φ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {S_ε : Set (EuclideanSpace ℝ (Fin n))}
    (hne : (obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε).Nonempty) :
    ∃! u_ε ∈ obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε,
      IsMinOn (microEnergy γ D) (obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε) u_ε := by
  have hsc :=
    strictConvexOn_symMatrixEnergy_homogenizedAdmissibleSet hd hD hconn hΓ_pos hγ hγ_meas ψ hψ
  have hco := isNormCoerciveOn_symMatrixEnergy_homogenizedAdmissibleSet hd hD hconn hΓ_pos
    hγ hγ_meas ψ hψ
  have hco_sub : IsNormCoerciveOn (fun x ↦ (microEnergy γ D x : EReal))
      (obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε) := by
    rw [isNormCoerciveOn_iff] at hco ⊢
    intro t
    exact (hco t).subset fun x hx ↦ ⟨hx.1.1, hx.2⟩
  exact existsUnique_isMinOn_of_strictConvexOn
    surjective_inclusionInDoubleDual_of_innerProductSpace
    hne
    (isClosed_obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε)
    ⟨convex_obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε,
      fun u hu v hv huv s t hs ht hst ↦ hsc.2 hu.1 hv.1 huv hs ht hst⟩
    (continuous_symMatrixEnergy hγ hγ_meas).continuousOn.lowerSemicontinuousOn
    (Or.inr hco_sub)

private lemma exists_abs_le_on_closure {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (closure (D : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closure (D : Set (EuclideanSpace ℝ (Fin n))), |φ x| ≤ M := by
  have hKcpt : IsCompact (closure (D : Set (EuclideanSpace ℝ (Fin n)))) :=
    (isBoundedLipschitzDomain_iff.mp hD).1.isCompact_closure
  obtain ⟨R, hR⟩ := (hKcpt.image_of_continuousOn hφ).isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun x hx ↦ ?_⟩
  have hxR : |φ x| ≤ R := by
    simpa [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR (mem_image_of_mem φ hx)
  exact hxR.trans (le_max_left R 0)

private lemma integrable_frontierTrace_sq (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (v : W1p volume D 2) :
    Integrable (fun x ↦ (frontierTraceEuclidL hd hD v x) ^ 2)
      (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hint : Integrable (fun x ↦ ‖frontierTraceEuclidL hd hD v x‖ ^ 2)
      (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  simpa [Real.norm_eq_abs, sq_abs] using hint

private lemma integral_frontierTrace_sub_sq_eq (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (u v : W1p volume D 2) :
    ∫ x, (frontierTraceEuclidL hd hD u x - frontierTraceEuclidL hd hD v x) ^ 2
        ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) =
      ‖frontierTraceEuclidL hd hD u - frontierTraceEuclidL hd hD v‖ ^ 2 := by
  set T := frontierTraceEuclidL hd hD
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (T u) (T v)] with x hx
  rw [hx, Pi.sub_apply, real_inner_eq_re_inner, RCLike.re_to_real, real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, sq_abs]

private lemma ae_mem_closure_euclideanSurfaceMeasure
    {D : Opens (EuclideanSpace ℝ (Fin n))} :
    ∀ᵐ x ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ closure (D : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [euclideanSurfaceMeasure_def]
  exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ hx ↦
    frontier_subset_closure hx

private lemma frontierTrace_add_smul_ae (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (s t : ℝ) (u v : W1p volume D 2) :
    (frontierTraceEuclidL hd hD (s • u + t • v) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ s * frontierTraceEuclidL hd hD u x + t * frontierTraceEuclidL hd hD v x := by
  rw [map_add, map_smul, map_smul]
  filter_upwards [Lp.coeFn_add (s • frontierTraceEuclidL hd hD u)
      (t • frontierTraceEuclidL hd hD v),
    Lp.coeFn_smul s (frontierTraceEuclidL hd hD u),
    Lp.coeFn_smul t (frontierTraceEuclidL hd hD v)] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

private lemma boundaryPenalty_integrand_bound {a φx μx M_φ C_μ : ℝ}
    (hM_φ : |φx| ≤ M_φ) (hμ : |μx| ≤ C_μ) :
    ‖(max (-(a - φx)) 0) ^ 2 * μx‖ ≤ C_μ * (2 * a ^ 2 + 2 * M_φ ^ 2) := by
  have hM0 : 0 ≤ M_φ := (abs_nonneg _).trans hM_φ
  have hmax_le : max (-(a - φx)) 0 ≤ |a| + M_φ :=
    max_le (by linarith [neg_le_abs a, le_abs_self φx, hM_φ])
      (add_nonneg (abs_nonneg _) hM0)
  have hsq1 : (max (-(a - φx)) 0) ^ 2 ≤ (|a| + M_φ) ^ 2 :=
    (sq_le_sq₀ (le_max_right _ _) (add_nonneg (abs_nonneg _) hM0)).mpr hmax_le
  have hsq2 : (|a| + M_φ) ^ 2 ≤ 2 * a ^ 2 + 2 * M_φ ^ 2 := by
    nlinarith [sq_nonneg (|a| - M_φ), sq_abs a]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm C_μ]
  exact mul_le_mul (hsq1.trans hsq2) hμ (abs_nonneg _) (by positivity)

private lemma boundaryPenalty_diff_bound {tu tv φx μx M_φ C_μ t : ℝ}
    (ht : 0 < t) (hφ : |φx| ≤ M_φ) (hC_μ : 0 ≤ C_μ) (hμ : |μx| ≤ C_μ) :
    ‖(max (-(tu - φx)) 0) ^ 2 * μx - (max (-(tv - φx)) 0) ^ 2 * μx‖ ≤
      C_μ * ((1 / (2 * t)) * (tu - tv) ^ 2 +
        (t / 2) * (3 * tu ^ 2 + 3 * tv ^ 2 + 12 * M_φ ^ 2)) := by
  have hM0 : 0 ≤ M_φ := (abs_nonneg _).trans hφ
  set a₁ : ℝ := max (-(tu - φx)) 0
  set a₂ : ℝ := max (-(tv - φx)) 0
  have ha1_nn : 0 ≤ a₁ := le_max_right _ _
  have ha2_nn : 0 ≤ a₂ := le_max_right _ _
  have ha_diff : |a₁ - a₂| ≤ |tu - tv| := by
    rw [abs_le]
    have hsub1 : -(tu - φx) ≤ -(tv - φx) + |tu - tv| := by linarith [neg_le_abs (tu - tv)]
    have hsub2 : -(tv - φx) ≤ -(tu - φx) + |tu - tv| := by linarith [le_abs_self (tu - tv)]
    constructor
    · have h2 : a₂ ≤ a₁ + |tu - tv| :=
        max_le (hsub2.trans (add_le_add (le_max_left _ _) le_rfl))
          (add_nonneg ha1_nn (abs_nonneg _))
      linarith
    · have h1 : a₁ ≤ a₂ + |tu - tv| :=
        max_le (hsub1.trans (add_le_add (le_max_left _ _) le_rfl))
          (add_nonneg ha2_nn (abs_nonneg _))
      linarith
  have ha_sum : a₁ + a₂ ≤ |tu| + |tv| + 2 * M_φ := by
    have h1 : a₁ ≤ |tu| + M_φ := max_le
      (by linarith [neg_le_abs tu, le_abs_self φx, hφ]) (add_nonneg (abs_nonneg _) hM0)
    have h2 : a₂ ≤ |tv| + M_φ := max_le
      (by linarith [neg_le_abs tv, le_abs_self φx, hφ]) (add_nonneg (abs_nonneg _) hM0)
    linarith
  have hsq_diff : |a₁ ^ 2 - a₂ ^ 2| ≤ |tu - tv| * (|tu| + |tv| + 2 * M_φ) := by
    have heq : a₁ ^ 2 - a₂ ^ 2 = (a₁ - a₂) * (a₁ + a₂) := by ring
    rw [heq, abs_mul, abs_of_nonneg (add_nonneg ha1_nn ha2_nn)]
    exact mul_le_mul ha_diff ha_sum (add_nonneg ha1_nn ha2_nn) (abs_nonneg _)
  have ham : |tu - tv| * (|tu| + |tv| + 2 * M_φ) ≤
      (1 / (2 * t)) * (tu - tv) ^ 2 + (t / 2) * (|tu| + |tv| + 2 * M_φ) ^ 2 := by
    have hsq0 : 0 ≤ (|tu - tv| - t * (|tu| + |tv| + 2 * M_φ)) ^ 2 := sq_nonneg _
    have h1 : 2 * t * (|tu - tv| * (|tu| + |tv| + 2 * M_φ)) ≤
        (|tu - tv|) ^ 2 + t ^ 2 * (|tu| + |tv| + 2 * M_φ) ^ 2 := by nlinarith
    rw [sq_abs] at h1
    have hdiv := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 2 * t)
    have hL : 2 * t * (|tu - tv| * (|tu| + |tv| + 2 * M_φ)) / (2 * t) =
        |tu - tv| * (|tu| + |tv| + 2 * M_φ) := by field_simp
    have hR : ((tu - tv) ^ 2 + t ^ 2 * (|tu| + |tv| + 2 * M_φ) ^ 2) / (2 * t) =
        (1 / (2 * t)) * (tu - tv) ^ 2 + (t / 2) * (|tu| + |tv| + 2 * M_φ) ^ 2 := by field_simp
    linarith
  have hsum3 : (|tu| + |tv| + 2 * M_φ) ^ 2 ≤ 3 * tu ^ 2 + 3 * tv ^ 2 + 12 * M_φ ^ 2 := by
    nlinarith [sq_nonneg (|tu| - |tv|), sq_nonneg (|tu| - 2 * M_φ),
      sq_nonneg (|tv| - 2 * M_φ), sq_abs tu, sq_abs tv]
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm C_μ]
  calc |a₁ ^ 2 - a₂ ^ 2| * |μx|
      ≤ ((1 / (2 * t)) * (tu - tv) ^ 2 +
          (t / 2) * (|tu| + |tv| + 2 * M_φ) ^ 2) * C_μ :=
        mul_le_mul (hsq_diff.trans ham) hμ (abs_nonneg _) (by positivity)
    _ ≤ ((1 / (2 * t)) * (tu - tv) ^ 2 +
          (t / 2) * (3 * tu ^ 2 + 3 * tv ^ 2 + 12 * M_φ ^ 2)) * C_μ := by gcongr

private lemma boundaryPenalty_convex_ptwise {tu tv φx μx s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (hμ : 0 ≤ μx) :
    (max (-((s * tu + t * tv) - φx)) 0) ^ 2 * μx ≤
      s * ((max (-(tu - φx)) 0) ^ 2 * μx) + t * ((max (-(tv - φx)) 0) ^ 2 * μx) := by
  have hsplit : -((s * tu + t * tv) - φx) = s * (-(tu - φx)) + t * (-(tv - φx)) := by
    linear_combination -φx * hst
  have hmax_le : max (-((s * tu + t * tv) - φx)) 0 ≤
      s * max (-(tu - φx)) 0 + t * max (-(tv - φx)) 0 := by
    rw [hsplit]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht))
      (add_nonneg (mul_nonneg hs (le_max_right _ _)) (mul_nonneg ht (le_max_right _ _)))
  have hsq1 : (max (-((s * tu + t * tv) - φx)) 0) ^ 2 ≤
      (s * max (-(tu - φx)) 0 + t * max (-(tv - φx)) 0) ^ 2 :=
    (sq_le_sq₀ (le_max_right _ _)
      (add_nonneg (mul_nonneg hs (le_max_right _ _)) (mul_nonneg ht (le_max_right _ _)))).mpr
      hmax_le
  set A := max (-(tu - φx)) 0
  set B := max (-(tv - φx)) 0
  have hsq2 : (s * A + t * B) ^ 2 ≤ s * A ^ 2 + t * B ^ 2 := by
    have hst_sq : s * A ^ 2 + t * B ^ 2 - (s * A + t * B) ^ 2 = s * t * (A - B) ^ 2 := by
      have hs1 : s - s ^ 2 = s * t := by
        calc s - s ^ 2 = s * (s + t) - s ^ 2 := by rw [hst, mul_one]
          _ = s * t := by ring
      have ht1 : t - t ^ 2 = s * t := by
        calc t - t ^ 2 = t * (s + t) - t ^ 2 := by rw [hst, mul_one]
          _ = s * t := by ring
      linear_combination A ^ 2 * hs1 + B ^ 2 * ht1
    linarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (A - B))]
  have hfin := mul_le_mul_of_nonneg_right (hsq1.trans hsq2) hμ
  linarith

/-- Integrability of the homogenized boundary obstacle penalty integrand
`(v - φ)_-^2 * μ` over `Σ` for bounded measurable `μ` and continuous `φ` on `closure D`. -/
theorem integrableOn_boundaryPenalty (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {Sigma : Set (EuclideanSpace ℝ (Fin n))}
    {φ μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (closure (D : Set (EuclideanSpace ℝ (Fin n)))))
    (hμ_meas : AEStronglyMeasurable μ
      ((euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma))
    {C_μ : ℝ}
    (hμ_bd : ∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma,
      |μ x| ≤ C_μ)
    (v : W1p volume D 2) :
    IntegrableOn (fun x ↦ (max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x)
      Sigma (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))) := by
  let σ := euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))
  have _ : IsFiniteMeasure σ :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hD
  obtain ⟨M_φ, _, hM_φ⟩ := exists_abs_le_on_closure hD hφ
  have hfr : ∀ᵐ x ∂σ.restrict Sigma, x ∈ closure (D : Set (EuclideanSpace ℝ (Fin n))) :=
    ae_restrict_of_ae ae_mem_closure_euclideanSurfaceMeasure
  have htr_meas :
      AEStronglyMeasurable (fun x ↦ frontierTraceEuclidL hd hD v x) (σ.restrict Sigma) :=
    (Lp.aestronglyMeasurable _).mono_measure Measure.restrict_le_self
  have hφ_meas : AEStronglyMeasurable φ (σ.restrict Sigma) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hfr]
    exact hφ.aestronglyMeasurable isClosed_closure.measurableSet
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x)
      (σ.restrict Sigma) :=
    ((((htr_meas.sub hφ_meas).neg.sup aestronglyMeasurable_const).pow 2).mul hμ_meas)
  have hdom : Integrable (fun x ↦ C_μ * (2 * (frontierTraceEuclidL hd hD v x) ^ 2 + 2 * M_φ ^ 2))
      (σ.restrict Sigma) :=
    (((integrable_frontierTrace_sq hd hD v).mono_measure Measure.restrict_le_self).const_mul
      2 |>.add (integrable_const _)).const_mul C_μ
  refine hdom.mono' hmeas ?_
  filter_upwards [hμ_bd, hfr] with x hxμ hxcl
  exact boundaryPenalty_integrand_bound (hM_φ x hxcl) hxμ

private lemma integral_frontierTrace_sq_eq (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p volume D 2) :
    ∫ x, (frontierTraceEuclidL hd hD u x) ^ 2
        ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) =
      ‖frontierTraceEuclidL hd hD u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma integrable_frontierTrace_sub_sq (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (u v : W1p volume D 2) :
    Integrable (fun x ↦ (frontierTraceEuclidL hd hD u x - frontierTraceEuclidL hd hD v x) ^ 2)
      (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hae : (fun x ↦ (frontierTraceEuclidL hd hD u x - frontierTraceEuclidL hd hD v x) ^ 2) =ᵐ[
      euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ (frontierTraceEuclidL hd hD (u - v) x) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (frontierTraceEuclidL hd hD u)
      (frontierTraceEuclidL hd hD v)] with x hx
    rw [map_sub, hx, Pi.sub_apply]
  exact (integrable_frontierTrace_sq hd hD (u - v)).congr hae.symm

private lemma integral_bound_linear {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {f g h : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hh : Integrable h ν) (C a b d : ℝ) :
    ∫ x, C * (a * f x + b * (3 * g x + 3 * h x + d)) ∂ν =
      C * (a * (∫ x, f x ∂ν) +
        b * (3 * (∫ x, g x ∂ν) + 3 * (∫ x, h x ∂ν) + d * ν.real univ)) := by
  have hg3 : Integrable (fun x ↦ 3 * g x) ν := hg.const_mul 3
  have hh3 : Integrable (fun x ↦ 3 * h x) ν := hh.const_mul 3
  have hgh : Integrable (fun x ↦ 3 * g x + 3 * h x) ν := hg3.add hh3
  have hd : Integrable (fun _ : α ↦ d) ν := integrable_const d
  have hghd : Integrable (fun x ↦ 3 * g x + 3 * h x + d) ν := hgh.add hd
  have hint1 : ∫ x, a * f x ∂ν = a * ∫ x, f x ∂ν := integral_const_mul a f
  have hint2 : ∫ x, b * (3 * g x + 3 * h x + d) ∂ν =
      b * (3 * (∫ x, g x ∂ν) + 3 * (∫ x, h x ∂ν) + d * ν.real univ) := by
    rw [integral_const_mul, integral_add hgh hd, integral_add hg3 hh3,
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul, mul_comm (ν.real univ)]
  rw [integral_const_mul, integral_add (hf.const_mul a) (hghd.const_mul b), hint1, hint2]

private lemma integral_boundaryPenalty_bound_eq (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {t M_φ C_μ : ℝ} (u v : W1p volume D 2) :
    ∫ x, C_μ * ((1 / (2 * t)) * (frontierTraceEuclidL hd hD u x -
          frontierTraceEuclidL hd hD v x) ^ 2 +
        (t / 2) * (3 * (frontierTraceEuclidL hd hD u x) ^ 2 +
          3 * (frontierTraceEuclidL hd hD v x) ^ 2 + 12 * M_φ ^ 2))
        ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) =
      C_μ * ((1 / (2 * t)) * ‖frontierTraceEuclidL hd hD u - frontierTraceEuclidL hd hD v‖ ^ 2 +
        (t / 2) * (3 * ‖frontierTraceEuclidL hd hD u‖ ^ 2 +
          3 * ‖frontierTraceEuclidL hd hD v‖ ^ 2 +
          12 * M_φ ^ 2 *
            (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).real univ)) := by
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hD
  rw [integral_bound_linear (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))))
      (integrable_frontierTrace_sub_sq hd hD u v)
      (integrable_frontierTrace_sq hd hD u)
      (integrable_frontierTrace_sq hd hD v)
      C_μ (1 / (2 * t)) (t / 2) (12 * M_φ ^ 2),
    integral_frontierTrace_sub_sq_eq hd hD u v,
    integral_frontierTrace_sq_eq hd hD u,
    integral_frontierTrace_sq_eq hd hD v]

private lemma continuous_boundaryPenalty (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {Sigma : Set (EuclideanSpace ℝ (Fin n))}
    {φ μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (closure (D : Set (EuclideanSpace ℝ (Fin n)))))
    (hμ_meas : AEStronglyMeasurable μ
      ((euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma))
    {C_μ : ℝ} (hC_μ : 0 ≤ C_μ)
    (hμ_bd : ∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma,
      |μ x| ≤ C_μ) :
    Continuous (fun v : W1p volume D 2 ↦
      ∫ x in Sigma, (max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x
        ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))) := by
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain hD
  obtain ⟨M_φ, _, hM_φ⟩ := exists_abs_le_on_closure hD hφ
  rw [Metric.continuous_iff]
  intro v ε hε
  let K : ℝ := C_μ * (3 * (2 * ‖frontierTraceEuclidL hd hD v‖ + 2) ^ 2 +
    12 * M_φ ^ 2 * (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).real univ + 1) + 1
  have hK_pos : 0 < K := by positivity
  let t : ℝ := ε / (2 * K)
  have ht_pos : 0 < t := by positivity
  let δ₀ : ℝ := min 1 (Real.sqrt (ε * t / (C_μ + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuous_iff.mp (frontierTraceEuclidL hd hD).continuous v δ₀ hδ₀_pos
  refine ⟨δ, hδ_pos, fun {u} huv ↦ ?_⟩
  have hTu_norm : ‖frontierTraceEuclidL hd hD u - frontierTraceEuclidL hd hD v‖ < δ₀ := by
    simpa [dist_eq_norm] using hδ u huv
  have hTu_le : ‖frontierTraceEuclidL hd hD u‖ ≤ ‖frontierTraceEuclidL hd hD v‖ + 1 := by
    calc ‖frontierTraceEuclidL hd hD u‖
        ≤ ‖frontierTraceEuclidL hd hD u - frontierTraceEuclidL hd hD v‖ +
            ‖frontierTraceEuclidL hd hD v‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + ‖frontierTraceEuclidL hd hD v‖ :=
          add_le_add (hTu_norm.le.trans (min_le_left _ _)) le_rfl
      _ = ‖frontierTraceEuclidL hd hD v‖ + 1 := add_comm _ _
  have hint_u := integrableOn_boundaryPenalty hd hD hφ hμ_meas hμ_bd u
  have hint_v := integrableOn_boundaryPenalty hd hD hφ hμ_meas hμ_bd v
  have hdiff_eq :
      |(∫ x in Sigma, (max (-(frontierTraceEuclidL hd hD u x - φ x)) 0) ^ 2 * μ x
          ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))) -
        (∫ x in Sigma, (max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x
          ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))))| =
      |∫ x in Sigma,
        ((max (-(frontierTraceEuclidL hd hD u x - φ x)) 0) ^ 2 * μ x -
          (max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x)
          ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))| := by
    rw [← integral_sub hint_u hint_v]
  have hfr : ∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma,
      x ∈ closure (D : Set (EuclideanSpace ℝ (Fin n))) :=
    ae_restrict_of_ae ae_mem_closure_euclideanSurfaceMeasure
  have hbound_int_all : Integrable (fun x ↦ C_μ * ((1 / (2 * t)) *
      (frontierTraceEuclidL hd hD u x - frontierTraceEuclidL hd hD v x) ^ 2 +
        (t / 2) * (3 * (frontierTraceEuclidL hd hD u x) ^ 2 +
          3 * (frontierTraceEuclidL hd hD v x) ^ 2 + 12 * M_φ ^ 2)))
      (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))) := by
    have h1 := integrable_frontierTrace_sub_sq hd hD u v
    have h2 := (((integrable_frontierTrace_sq hd hD u).const_mul 3).add
      ((integrable_frontierTrace_sq hd hD v).const_mul 3)).add (integrable_const (12 * M_φ ^ 2))
    exact ((h1.const_mul (1 / (2 * t))).add (h2.const_mul (t / 2))).const_mul C_μ
  have hpt_le : ∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma,
      ‖(max (-(frontierTraceEuclidL hd hD u x - φ x)) 0) ^ 2 * μ x -
        (max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x‖ ≤
      C_μ * ((1 / (2 * t)) * (frontierTraceEuclidL hd hD u x - frontierTraceEuclidL hd hD v x) ^ 2 +
        (t / 2) * (3 * (frontierTraceEuclidL hd hD u x) ^ 2 +
          3 * (frontierTraceEuclidL hd hD v x) ^ 2 + 12 * M_φ ^ 2)) := by
    filter_upwards [hμ_bd, hfr] with x hxμ hxcl
    exact boundaryPenalty_diff_bound ht_pos (hM_φ x hxcl) hC_μ hxμ
  have hint_le :
      |(∫ x in Sigma, (max (-(frontierTraceEuclidL hd hD u x - φ x)) 0) ^ 2 * μ x
          ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))) -
        (∫ x in Sigma, (max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x
          ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))))| ≤
      C_μ * ((1 / (2 * t)) * ‖frontierTraceEuclidL hd hD u - frontierTraceEuclidL hd hD v‖ ^ 2 +
        (t / 2) * (3 * ‖frontierTraceEuclidL hd hD u‖ ^ 2 +
          3 * ‖frontierTraceEuclidL hd hD v‖ ^ 2 +
          12 * M_φ ^ 2 *
            (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).real univ)) := by
    rw [hdiff_eq]
    have h1 := (norm_integral_le_integral_norm _).trans (integral_mono_ae
      ((hint_u.sub hint_v).norm) (hbound_int_all.mono_measure Measure.restrict_le_self) hpt_le)
    have h2 := setIntegral_le_integral (s := Sigma) hbound_int_all
      (Eventually.of_forall fun x ↦ by positivity)
    exact (h1.trans h2).trans_eq (integral_boundaryPenalty_bound_eq hd hD u v)
  have hterm1 : C_μ * ((1 / (2 * t)) *
      ‖frontierTraceEuclidL hd hD u - frontierTraceEuclidL hd hD v‖ ^ 2) < ε / 2 := by
    have hsq_lt :
        ‖frontierTraceEuclidL hd hD u - frontierTraceEuclidL hd hD v‖ ^ 2 < ε * t / (C_μ + 1) := by
      have hlt1 : ‖frontierTraceEuclidL hd hD u - frontierTraceEuclidL hd hD v‖ <
          Real.sqrt (ε * t / (C_μ + 1)) :=
        hTu_norm.trans_le (min_le_right _ _)
      have hsq := (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hlt1
      rwa [Real.sq_sqrt (by positivity)] at hsq
    calc C_μ * ((1 / (2 * t)) * ‖frontierTraceEuclidL hd hD u - frontierTraceEuclidL hd hD v‖ ^ 2)
        ≤ (C_μ + 1) * ((1 / (2 * t)) *
            ‖frontierTraceEuclidL hd hD u - frontierTraceEuclidL hd hD v‖ ^ 2) := by
          gcongr; linarith
      _ < (C_μ + 1) * ((1 / (2 * t)) * (ε * t / (C_μ + 1))) := by gcongr
      _ = ε / 2 := by field_simp
  have hterm2 : C_μ * ((t / 2) * (3 * ‖frontierTraceEuclidL hd hD u‖ ^ 2 +
      3 * ‖frontierTraceEuclidL hd hD v‖ ^ 2 +
      12 * M_φ ^ 2 *
        (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).real univ)) < ε / 2 := by
    have hsum_le : 3 * ‖frontierTraceEuclidL hd hD u‖ ^ 2 +
        3 * ‖frontierTraceEuclidL hd hD v‖ ^ 2 ≤
        3 * (2 * ‖frontierTraceEuclidL hd hD v‖ + 2) ^ 2 := by
      have hu2 : ‖frontierTraceEuclidL hd hD u‖ ^ 2 ≤
          (‖frontierTraceEuclidL hd hD v‖ + 1) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hTu_le
      nlinarith [norm_nonneg (frontierTraceEuclidL hd hD v)]
    have hK_lt : C_μ * (3 * ‖frontierTraceEuclidL hd hD u‖ ^ 2 +
        3 * ‖frontierTraceEuclidL hd hD v‖ ^ 2 +
        12 * M_φ ^ 2 *
          (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).real univ) < K := by
      dsimp only [K]
      nlinarith [hC_μ]
    calc C_μ * ((t / 2) * (3 * ‖frontierTraceEuclidL hd hD u‖ ^ 2 +
            3 * ‖frontierTraceEuclidL hd hD v‖ ^ 2 +
            12 * M_φ ^ 2 *
              (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).real univ))
        = (t / 2) * (C_μ * (3 * ‖frontierTraceEuclidL hd hD u‖ ^ 2 +
            3 * ‖frontierTraceEuclidL hd hD v‖ ^ 2 +
            12 * M_φ ^ 2 *
              (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).real univ)) := by ring
      _ < (t / 2) * K := mul_lt_mul_of_pos_left hK_lt (by positivity)
      _ = ε / 4 := by dsimp only [t]; field_simp; norm_num
      _ < ε / 2 := by linarith
  rw [mul_add] at hint_le
  exact (hint_le.trans_lt (add_lt_add hterm1 hterm2)).trans_eq (add_halves ε)

private lemma convexOn_boundaryPenalty (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {Sigma : Set (EuclideanSpace ℝ (Fin n))}
    {φ μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (closure (D : Set (EuclideanSpace ℝ (Fin n)))))
    (hμ_meas : AEStronglyMeasurable μ
      ((euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma))
    (hμ_nonneg :
      ∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma,
        0 ≤ μ x)
    {C_μ : ℝ}
    (hμ_bd : ∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma,
      |μ x| ≤ C_μ) :
    ConvexOn ℝ univ (fun v : W1p volume D 2 ↦
      ∫ x in Sigma, (max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x
        ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
  have hint_u := integrableOn_boundaryPenalty hd hD hφ hμ_meas hμ_bd u
  have hint_v := integrableOn_boundaryPenalty hd hD hφ hμ_meas hμ_bd v
  have hint_st := integrableOn_boundaryPenalty hd hD hφ hμ_meas hμ_bd (s • u + t • v)
  have hlin : (frontierTraceEuclidL hd hD (s • u + t • v) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma]
      fun x ↦ s * frontierTraceEuclidL hd hD u x + t * frontierTraceEuclidL hd hD v x :=
    ae_restrict_of_ae (frontierTrace_add_smul_ae hd hD s t u v)
  have hmono :
      ∫ x in Sigma, (max (-(frontierTraceEuclidL hd hD (s • u + t • v) x - φ x)) 0) ^ 2 * μ x
          ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) ≤
        ∫ x in Sigma,
          (s * ((max (-(frontierTraceEuclidL hd hD u x - φ x)) 0) ^ 2 * μ x) +
            t * ((max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x))
          ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) := by
    refine integral_mono_ae hint_st ((hint_u.const_mul s).add (hint_v.const_mul t)) ?_
    filter_upwards [hlin, hμ_nonneg] with x hxlin hxμ
    rw [hxlin]
    exact boundaryPenalty_convex_ptwise hs ht hst hxμ
  have hrhs :
      ∫ x in Sigma,
          (s * ((max (-(frontierTraceEuclidL hd hD u x - φ x)) 0) ^ 2 * μ x) +
            t * ((max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x))
          ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) =
        s * ∫ x in Sigma, (max (-(frontierTraceEuclidL hd hD u x - φ x)) 0) ^ 2 * μ x
          ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) +
        t * ∫ x in Sigma, (max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x
          ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [integral_add (hint_u.const_mul s) (hint_v.const_mul t), integral_const_mul,
      integral_const_mul]
  dsimp only [smul_eq_mul]
  exact hmono.trans_eq hrhs

/-- Norm continuity of `homogenizedEnergy` on `W^{1,2}(D)` under bounded measurable `μ` and
continuous `φ` on `closure D`. -/
theorem continuous_homogenizedEnergy (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (Sigma : Set (EuclideanSpace ℝ (Fin n)))
    {φ μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (closure (D : Set (EuclideanSpace ℝ (Fin n)))))
    (hμ_meas : AEStronglyMeasurable μ
      ((euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma))
    {C_μ : ℝ} (hC_μ : 0 ≤ C_μ)
    (hμ_bd : ∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma,
      |μ x| ≤ C_μ) :
    Continuous (homogenizedEnergy hd hD γ Sigma φ μ) :=
  (continuous_symMatrixEnergy hγ hγ_meas).add
    (continuous_boundaryPenalty hd hD hφ hμ_meas hC_μ hμ_bd)

/-- Strict convexity of `homogenizedEnergy` on `homogenizedAdmissibleSet` when `D` is
preconnected, `σ_{∂D}(Γ) > 0`, and `μ ≥ 0` is bounded measurable on `Σ`. -/
theorem strictConvexOn_homogenizedEnergy (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsPreconnected (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ Sigma : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ_pos : 0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) Γ)
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    {φ μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContinuousOn φ (closure (D : Set (EuclideanSpace ℝ (Fin n)))))
    (hμ_meas : AEStronglyMeasurable μ
      ((euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma))
    (hμ_nonneg :
      ∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma,
        0 ≤ μ x)
    {C_μ : ℝ}
    (hμ_bd : ∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma,
      |μ x| ≤ C_μ) :
    StrictConvexOn ℝ (homogenizedAdmissibleSet hd hD Γ ψ hψ)
      (homogenizedEnergy hd hD γ Sigma φ μ) := by
  have hsc :=
    strictConvexOn_symMatrixEnergy_homogenizedAdmissibleSet hd hD hconn hΓ_pos hγ hγ_meas ψ hψ
  have hconv := convexOn_boundaryPenalty hd hD hφ hμ_meas hμ_nonneg hμ_bd
  refine ⟨hsc.1, fun u hu v hv huv s t hs ht hst ↦ ?_⟩
  have h1 := hsc.2 hu hv huv hs ht hst
  have h2 := hconv.2 (mem_univ u) (mem_univ v) hs.le ht.le hst
  dsimp only [homogenizedEnergy, smul_eq_mul] at h1 h2 ⊢
  linarith

/-- Norm coercivity of `homogenizedEnergy` on `homogenizedAdmissibleSet` when `μ ≥ 0` on `Σ`. -/
theorem isNormCoerciveOn_homogenizedEnergy (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsPreconnected (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ Sigma : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ_pos : 0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) Γ)
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    {μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_nonneg :
      ∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma,
        0 ≤ μ x) :
    IsNormCoerciveOn (fun v ↦ (homogenizedEnergy hd hD γ Sigma φ μ v : EReal))
      (homogenizedAdmissibleSet hd hD Γ ψ hψ) := by
  refine (isNormCoerciveOn_symMatrixEnergy_homogenizedAdmissibleSet
    hd hD hconn hΓ_pos hγ hγ_meas ψ hψ).mono fun v _ ↦ ?_
  rw [EReal.coe_le_coe_iff]
  dsimp only [homogenizedEnergy]
  have hnn : 0 ≤ ∫ x in Sigma, (max (-(frontierTraceEuclidL hd hD v x - φ x)) 0) ^ 2 * μ x
      ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) :=
    integral_nonneg_of_ae (hμ_nonneg.mono fun _ hx ↦ mul_nonneg (sq_nonneg _) hx)
  linarith

/-- Existence and uniqueness of the homogenized variational minimizer
$\widetilde{u} \in \widetilde{K}$ of $J_\mu$ for nonnegative bounded measurable $\mu$ on $\Sigma$
and continuous $\varphi$ on $\overline{D}$. -/
theorem existsUnique_homogenizedMinimizer (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsPreconnected (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ Sigma : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ_pos : 0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) Γ)
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    {ψ φ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hφ : ContinuousOn φ (closure (D : Set (EuclideanSpace ℝ (Fin n)))))
    {μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ
      ((euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma))
    (hμ_nonneg :
      ∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma,
        0 ≤ μ x)
    {C_μ : ℝ} (hC_μ : 0 ≤ C_μ)
    (hμ_bd : ∀ᵐ x ∂(euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))).restrict Sigma,
      |μ x| ≤ C_μ) :
    ∃! u_tilde ∈ homogenizedAdmissibleSet hd hD Γ ψ hψ,
      IsMinOn (homogenizedEnergy hd hD γ Sigma φ μ)
        (homogenizedAdmissibleSet hd hD Γ ψ hψ) u_tilde := by
  have hne : (homogenizedAdmissibleSet hd hD Γ ψ hψ).Nonempty :=
    ⟨sobolevOfContDiff hD hψ, by
      rw [mem_homogenizedAdmissibleSet_iff, sub_self]
      exact (scalarMixedDirichletSubmodule hd hD Γ).zero_mem⟩
  exact existsUnique_isMinOn_of_strictConvexOn
    surjective_inclusionInDoubleDual_of_innerProductSpace
    hne
    (isClosed_homogenizedAdmissibleSet hd hD Γ ψ hψ)
    (strictConvexOn_homogenizedEnergy hd hD hconn hΓ_pos hγ hγ_meas ψ hψ hφ
      hμ_meas hμ_nonneg hμ_bd)
    (continuous_homogenizedEnergy hd hD hγ hγ_meas Sigma hφ
      hμ_meas hC_μ hμ_bd).continuousOn.lowerSemicontinuousOn
    (Or.inr (isNormCoerciveOn_homogenizedEnergy hd hD hconn hΓ_pos hγ hγ_meas ψ hψ φ hμ_nonneg))

end VariationalWellPosedness

end Papers.arxiv_2104_06877
