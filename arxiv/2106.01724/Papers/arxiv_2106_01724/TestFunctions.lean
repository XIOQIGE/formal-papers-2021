module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadong Zheng, "Liouville theorems to system
   of elliptic differential inequalities on the Heisenberg group", arXiv:2106.01724,
   https://arxiv.org/abs/2106.01724. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01724.SubLaplacianCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Quartic Radial Cutoff Test Functions and Scaling Estimates

This module defines the weighted sub-Laplacian and horizontal-gradient test integrals
(`subLaplacianTestIntegral`, `gradTestIntegral`) from Lemma 2.2 of `arXiv:2106.01724`,
constructs the smooth quartic radial cutoff family $\varphi_R$ (`\eqref{1-2}`), establishes its
admissibility (`isAdmissibleTest_quarticCutoff`), proves the pointwise bounds
$|\nabla_{\mathrm{H}} \varphi_R| \lesssim R^{-1}$ (`\eqref{2-3}`) and
$|\Delta_{\mathrm{H}} \varphi_R| \lesssim R^{-2}$ (`\eqref{1-3}`), and derives the integral
scaling estimates on $\Omega_1 = \mathbf{H}_N$ (`\eqref{1-4}`), horizontal half-spaces
(`\eqref{2-2}`, `\eqref{2-4}`), and vertical/tilted half-spaces (`\eqref{2-7}`, `\eqref{2-8}`).

## Main declarations

- **Weighted test integrals & volume helper**: `subLaplacianTestIntegral` ($K_{i,j}$),
  `gradTestIntegral` ($L_{i,j}$), `unitKoranyiBallVol_toReal_pos`.
- **Smooth 1D cutoff & quartic radial cutoff (`\eqref{1-2}`)**: `unitCutoff`, `quarticGauge`,
  `quarticCutoff`, `contDiff_quarticCutoff`, `isAdmissibleTest_quarticCutoff`,
  `exists_horizGradNorm_quarticCutoff_le` (`\eqref{2-3}`),
  `exists_abs_subLaplacian_quarticCutoff_le` (`\eqref{1-3}`).
- **Integral scaling bounds**: `quarticCutoff_K1_le` (`\eqref{1-4}`),
  `quarticCutoff_K2_le` (`\eqref{2-2}`), `quarticCutoff_L2_le` (`\eqref{2-4}`),
  `quarticCutoff_K3_le` (`\eqref{2-7}`), `quarticCutoff_L3_le` (`\eqref{2-8}`).

## Source correspondence

* `main.tex` (`arXiv:2106.01724`):
  * Section 2, Lemma 2.2: `subLaplacianTestIntegral` ($K_{i,j}$), `gradTestIntegral` ($L_{i,j}$).
  * Section 3 (`\eqref{1-2}`–`\eqref{1-4}`): `quarticCutoff`,
    `exists_abs_subLaplacian_quarticCutoff_le`, `quarticCutoff_K1_le`.
  * Section 4 (`\eqref{2-2}`–`\eqref{2-4}`, `\eqref{2-7}`–`\eqref{2-8}`):
    `exists_horizGradNorm_quarticCutoff_le`, `quarticCutoff_K2_le`, `quarticCutoff_L2_le`,
    `quarticCutoff_K3_le`, `quarticCutoff_L3_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Test Integrals, Curve Helpers, and Annulus Measure Bounds -/

section TestIntegrals

variable {N : ℕ}

/-- Weighted sub-Laplacian test integral
$$K(\Omega, f, \gamma, \lambda, \varphi) =
\left(\int_\Omega |\eta|_{\mathrm{H}}^{(1 - \lambda)\gamma} f(\eta)
|\Delta_{\mathrm{H}} \varphi(\eta)|^\lambda \, d\eta\right)^{1/\lambda}.$$ -/
noncomputable def subLaplacianTestIntegral (Ω : Set (HeisenbergGroupN N))
    (f : HeisenbergGroupN N → ℝ) (γ lam : ℝ) (φ : HeisenbergGroupN N → ℝ) : ℝ :=
  (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * f η *
    |HeisenbergGroupN.subLaplacian φ η| ^ lam) ^ (1 / lam)

/-- Definitional unfolding of `subLaplacianTestIntegral`. -/
theorem subLaplacianTestIntegral_def (Ω : Set (HeisenbergGroupN N))
    (f : HeisenbergGroupN N → ℝ) (γ lam : ℝ) (φ : HeisenbergGroupN N → ℝ) :
    subLaplacianTestIntegral Ω f γ lam φ =
      (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * f η *
        |HeisenbergGroupN.subLaplacian φ η| ^ lam) ^ (1 / lam) := rfl

/-- Nonnegativity of `subLaplacianTestIntegral` when `0 ≤ f`. -/
theorem subLaplacianTestIntegral_nonneg (Ω : Set (HeisenbergGroupN N))
    {f : HeisenbergGroupN N → ℝ} (hf : ∀ η, 0 ≤ f η) (γ lam : ℝ)
    (φ : HeisenbergGroupN N → ℝ) :
    0 ≤ subLaplacianTestIntegral Ω f γ lam φ :=
  Real.rpow_nonneg (integral_nonneg fun η ↦ mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _) (hf η))
    (Real.rpow_nonneg (abs_nonneg _) _)) _

/-- Weighted horizontal-gradient test integral
$$L(\Omega, f, \gamma, \lambda, \varphi) =
\left(\int_\Omega |\eta|_{\mathrm{H}}^{(1 - \lambda)\gamma} f(\eta)^{1 - \lambda}
|\nabla_{\mathrm{H}} f(\eta)|^\lambda |\nabla_{\mathrm{H}} \varphi(\eta)|^\lambda
\, d\eta\right)^{1/\lambda}.$$ -/
noncomputable def gradTestIntegral (Ω : Set (HeisenbergGroupN N))
    (f : HeisenbergGroupN N → ℝ) (γ lam : ℝ) (φ : HeisenbergGroupN N → ℝ) : ℝ :=
  (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * f η ^ (1 - lam) *
    horizGradNorm f η ^ lam * horizGradNorm φ η ^ lam) ^ (1 / lam)

/-- Definitional unfolding of `gradTestIntegral`. -/
theorem gradTestIntegral_def (Ω : Set (HeisenbergGroupN N))
    (f : HeisenbergGroupN N → ℝ) (γ lam : ℝ) (φ : HeisenbergGroupN N → ℝ) :
    gradTestIntegral Ω f γ lam φ =
      (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * f η ^ (1 - lam) *
        horizGradNorm f η ^ lam * horizGradNorm φ η ^ lam) ^ (1 / lam) := rfl

/-- Nonnegativity of `gradTestIntegral` when `0 ≤ f`. -/
theorem gradTestIntegral_nonneg (Ω : Set (HeisenbergGroupN N))
    {f : HeisenbergGroupN N → ℝ} (hf : ∀ η, 0 ≤ f η) (γ lam : ℝ)
    (φ : HeisenbergGroupN N → ℝ) :
    0 ≤ gradTestIntegral Ω f γ lam φ :=
  Real.rpow_nonneg (integral_nonneg fun η ↦ mul_nonneg (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      (Real.rpow_nonneg (hf η) _))
    (Real.rpow_nonneg (horizGradNorm_nonneg f η) _))
    (Real.rpow_nonneg (horizGradNorm_nonneg φ η) _)) _

/-- Weighted squared horizontal-gradient test integral
$$M(\Omega, f, \gamma, \lambda, \varphi) =
\left(\int_\Omega |\eta|_{\mathrm{H}}^{(1 - \lambda)\gamma} f(\eta)
(|\nabla_{\mathrm{H}} \varphi(\eta)|^2)^\lambda \, d\eta\right)^{1/\lambda}.$$ -/
noncomputable def gradSqTestIntegral (Ω : Set (HeisenbergGroupN N))
    (f : HeisenbergGroupN N → ℝ) (γ lam : ℝ) (φ : HeisenbergGroupN N → ℝ) : ℝ :=
  (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * f η *
    horizGradNormSq φ η ^ lam) ^ (1 / lam)

/-- Definitional unfolding of `gradSqTestIntegral`. -/
theorem gradSqTestIntegral_def (Ω : Set (HeisenbergGroupN N))
    (f : HeisenbergGroupN N → ℝ) (γ lam : ℝ) (φ : HeisenbergGroupN N → ℝ) :
    gradSqTestIntegral Ω f γ lam φ =
      (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * f η *
        horizGradNormSq φ η ^ lam) ^ (1 / lam) := rfl

/-- Nonnegativity of `gradSqTestIntegral` when `0 ≤ f`. -/
theorem gradSqTestIntegral_nonneg (Ω : Set (HeisenbergGroupN N))
    {f : HeisenbergGroupN N → ℝ} (hf : ∀ η, 0 ≤ f η) (γ lam : ℝ)
    (φ : HeisenbergGroupN N → ℝ) :
    0 ≤ gradSqTestIntegral Ω f γ lam φ :=
  Real.rpow_nonneg (integral_nonneg fun η ↦ mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _) (hf η))
    (Real.rpow_nonneg (horizGradNormSq_nonneg φ η) _)) _

private abbrev ProdSpace (N : ℕ) := EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ

/-- Continuity of the Korányi gauge $|\cdot|_{\mathrm{H}}$ on `HeisenbergGroupN N`. -/
theorem continuous_koranyiNorm {N : ℕ} :
    Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) := by
  have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) =
      (fun p : ProdSpace N ↦
        Real.sqrt (Real.sqrt ((‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2) ^ 2 + p.2.2 ^ 2))) ∘
        HeisenbergGroupN.homeomorphProd := by
    ext η; rfl
  rw [heq]
  exact (by fun_prop : Continuous fun p : ProdSpace N ↦
    Real.sqrt (Real.sqrt ((‖p.1‖ ^ 2 + ‖p.2.1‖ ^ 2) ^ 2 + p.2.2 ^ 2))).comp
    HeisenbergGroupN.homeomorphProd.continuous

/-- Sub-Laplacian of a constant function vanishes everywhere. -/
theorem subLaplacian_const (c : ℝ) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.subLaplacian (fun _ ↦ c) η = 0 := by
  simp [HeisenbergGroupN.subLaplacian_def, HeisenbergGroupN.leftFieldX_def,
    HeisenbergGroupN.leftFieldY_def]

/-- Product-coordinate formula for the horizontal $X_j$ flow curve. -/
theorem curveX_eq_prod (η : HeisenbergGroupN N) (j : Fin N) :
    (fun s : ℝ ↦
        HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
      fun s : ℝ ↦ (η.x + s • EuclideanSpace.single j 1, η.y, η.τ - 2 * (s * η.y j)) := by
  ext s
  · simp
  · simp
  · simp only [HeisenbergGroupN.equivProd_apply, HeisenbergGroupN.mul_τ,
      inner_zero_right, zero_sub, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp; ring

/-- Product-coordinate formula for the horizontal $Y_j$ flow curve. -/
theorem curveY_eq_prod (η : HeisenbergGroupN N) (j : Fin N) :
    (fun s : ℝ ↦
        HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
      fun s : ℝ ↦ (η.x, η.y + s • EuclideanSpace.single j 1, η.τ + 2 * (s * η.x j)) := by
  ext s
  · simp
  · simp
  · simp only [HeisenbergGroupN.equivProd_apply, HeisenbergGroupN.mul_τ,
      inner_zero_left, sub_zero, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp

/-- Continuity limit of the horizontal $X_j$ flow curve at $s = 0$. -/
theorem tendsto_curveX (η : HeisenbergGroupN N) (j : Fin N) :
    Tendsto (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) (𝓝 (0 : ℝ)) (𝓝 η) := by
  have hc : Continuous (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) :=
    HeisenbergGroupN.homeomorphProd.comp_continuous_iff.mp <| by
      change Continuous fun s : ℝ ↦ HeisenbergGroupN.equivProd (η * _)
      rw [curveX_eq_prod]; fun_prop
  have h0 : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
  have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto
  rwa [h0] at ht

/-- Continuity limit of the horizontal $Y_j$ flow curve at $s = 0$. -/
theorem tendsto_curveY (η : HeisenbergGroupN N) (j : Fin N) :
    Tendsto (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) (𝓝 (0 : ℝ)) (𝓝 η) := by
  have hc : Continuous (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) :=
    HeisenbergGroupN.homeomorphProd.comp_continuous_iff.mp <| by
      change Continuous fun s : ℝ ↦ HeisenbergGroupN.equivProd (η * _)
      rw [curveY_eq_prod]; fun_prop
  have h0 : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
  have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto
  rwa [h0] at ht

/-- Differentiability of a Euclidean-$C^1$ function along the horizontal $X_j$ flow curve at $0$. -/
theorem differentiableAt_curveX {f : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hf : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (j : Fin N) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0 := by
  have h0 : HeisenbergGroupN.equivProd (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩) =
      HeisenbergGroupN.equivProd η := by ext <;> simp
  have hc : DifferentiableAt ℝ (fun s : ℝ ↦
      HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0 := by
    rw [curveX_eq_prod]; fun_prop
  let F := f ∘ HeisenbergGroupN.equivProd.symm
  let γ : ℝ → ProdSpace N :=
    fun s ↦ HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)
  have hf' : DifferentiableAt ℝ F (γ 0) := by
    change DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩))
    rwa [h0]
  exact hf'.comp (0 : ℝ) hc

/-- Differentiability of a Euclidean-$C^1$ function along the horizontal $Y_j$ flow curve at $0$. -/
theorem differentiableAt_curveY {f : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hf : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (j : Fin N) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0 := by
  have h0 : HeisenbergGroupN.equivProd (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩) =
      HeisenbergGroupN.equivProd η := by ext <;> simp
  have hc : DifferentiableAt ℝ (fun s : ℝ ↦
      HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0 := by
    rw [curveY_eq_prod]; fun_prop
  let F := f ∘ HeisenbergGroupN.equivProd.symm
  let γ : ℝ → ProdSpace N :=
    fun s ↦ HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)
  have hf' : DifferentiableAt ℝ F (γ 0) := by
    change DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩))
    rwa [h0]
  exact hf'.comp (0 : ℝ) hc

/-- Compactness of closed Korányi balls $\overline{B}(1, r) \subseteq \mathbf{H}_N$. -/
theorem isCompact_closedBall_one (r : ℝ) :
    IsCompact (Metric.closedBall (1 : HeisenbergGroupN N) r) := by
  let r₀ := max r 0
  refine (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) r₀).prod
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) r₀).prod
      (isCompact_closedBall (0 : ℝ) (r₀ ^ 2)))).image
    HeisenbergGroupN.homeomorphProd.symm.continuous).of_isClosed_subset isClosed_closedBall
    fun η hη ↦ ?_
  have hnorm : HeisenbergGroupN.koranyiNorm η ≤ r₀ :=
    (by simpa [Metric.mem_closedBall] using hη : HeisenbergGroupN.koranyiNorm η ≤ r).trans
      (le_max_left r 0)
  refine ⟨HeisenbergGroupN.homeomorphProd η, ⟨?_, ?_, ?_⟩,
    HeisenbergGroupN.homeomorphProd.symm_apply_apply η⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (HeisenbergGroupN.norm_x_le_koranyiNorm η).trans hnorm
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (HeisenbergGroupN.norm_y_le_koranyiNorm η).trans hnorm
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (HeisenbergGroupN.abs_τ_le_koranyiNorm_sq η).trans
      (by nlinarith [HeisenbergGroupN.koranyiNorm_nonneg η])

/-- Positivity of the real-valued unit Korányi ball volume. -/
theorem unitKoranyiBallVol_toReal_pos (N : ℕ) :
    0 < (HeisenbergGroupN.unitKoranyiBallVol N).toReal :=
  ENNReal.toReal_pos (HeisenbergGroupN.unitKoranyiBallVol_pos N).ne'
    (HeisenbergGroupN.unitKoranyiBallVol_lt_top N).ne

/-- Real-valued Haar measure of the closed Korányi ball $\overline{B}(1, r)$ ($r \ge 0$). -/
theorem volume_closedBall_one_toReal {r : ℝ} (hr : 0 ≤ r) :
    (MeasureTheory.volume (Metric.closedBall (1 : HeisenbergGroupN N) r)).toReal =
      (HeisenbergGroupN.unitKoranyiBallVol N).toReal * r ^ homDim N := by
  rw [HeisenbergGroupN.volume_closedBall_eq 1 hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _), homDim_def, Real.rpow_natCast]

/-- Pointwise bound on $|\eta|_{\mathrm{H}}^s$ across the annulus
$r_1 \le |\eta|_{\mathrm{H}} \le r_2$. -/
theorem rpow_koranyiNorm_le_of_bounds {r₁ r₂ s : ℝ} (hr₁ : 0 < r₁)
    {η : HeisenbergGroupN N} (h₁ : r₁ ≤ HeisenbergGroupN.koranyiNorm η)
    (h₂ : HeisenbergGroupN.koranyiNorm η ≤ r₂) :
    HeisenbergGroupN.koranyiNorm η ^ s ≤ max 1 ((r₂ / r₁) ^ s) * r₁ ^ s := by
  set ρ := HeisenbergGroupN.koranyiNorm η
  have hρ_pos : 0 < ρ := hr₁.trans_le h₁
  have hq : (ρ / r₁) ^ s ≤ max 1 ((r₂ / r₁) ^ s) := by
    rcases le_total 0 s with hs | hs
    · exact (Real.rpow_le_rpow (div_nonneg hρ_pos.le hr₁.le)
        (div_le_div_of_nonneg_right h₂ hr₁.le) hs).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one ((one_le_div hr₁).mpr h₁) hs).trans (by simp)
  rw [show ρ ^ s = (ρ / r₁) ^ s * r₁ ^ s by
    rw [← Real.mul_rpow (div_nonneg hρ_pos.le hr₁.le) hr₁.le, div_mul_cancel₀ ρ hr₁.ne']]
  exact mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hr₁.le s)

/-- Integrability of a constant function on $\overline{B}(1, r)$ ($r \ge 0$). -/
theorem integrableOn_closedBall_const {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    IntegrableOn (fun _ : HeisenbergGroupN N ↦ c) (Metric.closedBall 1 r) MeasureTheory.volume := by
  refine integrableOn_const ?_
  rw [HeisenbergGroupN.volume_closedBall_eq 1 hr]
  exact ENNReal.mul_ne_top (HeisenbergGroupN.unitKoranyiBallVol_lt_top N).ne ENNReal.ofReal_ne_top

/-- Integrability of a continuous function on a closed bounded subset of $\mathbf{H}_N$. -/
theorem integrableOn_of_continuousOn_closedSubset {E : Set (HeisenbergGroupN N)}
    (hcl : IsClosed E) {r : ℝ} (hsub : E ⊆ Metric.closedBall 1 r)
    {g : HeisenbergGroupN N → ℝ} (hcont : ContinuousOn g E) :
    IntegrableOn g E MeasureTheory.volume := by
  rcases E.eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; exact integrableOn_empty
  · obtain ⟨η₀, _, hmax⟩ :=
      ((isCompact_closedBall_one r).of_isClosed_subset hcl hsub).exists_isMaxOn hne hcont.norm
    exact ((integrableOn_closedBall_const (le_max_right r 0) ‖g η₀‖).mono_set
      (hsub.trans (Metric.closedBall_subset_closedBall (le_max_left r 0)))).mono'
      (hcont.aestronglyMeasurable hcl.measurableSet)
      (ae_restrict_of_forall_mem hcl.measurableSet fun η hη ↦ hmax hη)

/-- Integrability of a finite sum of integrable functions on $\mathbf{H}_N$. -/
theorem integrable_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → HeisenbergGroupN N → ℝ} (hf : ∀ i ∈ s, Integrable (f i) MeasureTheory.volume) :
    Integrable (fun η ↦ ∑ i ∈ s, f i η) MeasureTheory.volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of the Bochner integral over a finite sum on $\mathbf{H}_N$. -/
theorem integral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → HeisenbergGroupN N → ℝ} (hf : ∀ i ∈ s, Integrable (f i) MeasureTheory.volume) :
    ∫ η, ∑ i ∈ s, f i η = ∑ i ∈ s, ∫ η, f i η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem setIntegral_le_of_support_closedBall {S : Set (HeisenbergGroupN N)}
    (hS : MeasurableSet S) {g : HeisenbergGroupN N → ℝ}
    {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hg_le : ∀ η ∈ S, g η ≤ M)
    (hg_zero : ∀ η ∈ S, η ∉ Metric.closedBall (1 : HeisenbergGroupN N) r → g η = 0) :
    ∫ η in S, g η ≤ M * ((HeisenbergGroupN.unitKoranyiBallVol N).toReal * r ^ homDim N) := by
  let B := Metric.closedBall (1 : HeisenbergGroupN N) r
  let ind : HeisenbergGroupN N → ℝ := B.indicator fun _ ↦ M
  have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
  have hind_int : Integrable ind MeasureTheory.volume :=
    (integrableOn_closedBall_const hr M).integrable_indicator hB_meas
  have hmono : ∫ η in S, g η ≤ ∫ η in S, ind η := by
    by_cases hint : IntegrableOn g S MeasureTheory.volume
    · refine setIntegral_mono_on_ae hint hind_int.integrableOn hS (ae_of_all _ fun η hη ↦ ?_)
      by_cases hηB : η ∈ B
      · simp [ind, hηB, hg_le η hη]
      · simp [ind, hηB, hg_zero η hη hηB]
    · rw [integral_undef hint]
      exact setIntegral_nonneg hS fun ξ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hM) ξ
  have hind_eq : ∫ η, ind η =
      M * ((HeisenbergGroupN.unitKoranyiBallVol N).toReal * r ^ homDim N) := by
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm,
      Measure.real, volume_closedBall_one_toReal hr]
  linarith [setIntegral_le_integral (s := S) hind_int
    (ae_of_all _ fun η ↦ Set.indicator_nonneg (fun _ _ ↦ hM) η), hind_eq]

/-- Product inequality for three nonnegative real factors. -/
theorem mul_three_le {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₀ : 0 ≤ a₁) (hb₀ : 0 ≤ b₁) (hc₀ : 0 ≤ a₃)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : a₃ ≤ b₃) :
    a₁ * b₁ * a₃ ≤ a₂ * b₂ * b₃ :=
  mul_le_mul (mul_le_mul ha hb hb₀ (ha₀.trans ha)) hc hc₀
    (mul_nonneg (ha₀.trans ha) (hb₀.trans hb))

/-- Product inequality for four nonnegative real factors. -/
theorem mul_four_le {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha₀ : 0 ≤ a₁) (hb₀ : 0 ≤ b₁) (hc₀ : 0 ≤ c₁) (hd₀ : 0 ≤ d₁)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    a₁ * b₁ * c₁ * d₁ ≤ a₂ * b₂ * c₂ * d₂ :=
  mul_le_mul (mul_three_le ha₀ hb₀ hc₀ ha hb hc) hd hd₀
    (mul_nonneg (mul_nonneg (ha₀.trans ha) (hb₀.trans hb)) (hc₀.trans hc))

/-- Integrability of $|\eta|_{\mathrm{H}}^s$ on a closed Korányi annulus
$r_1 \le |\eta|_{\mathrm{H}} \le r_2$ ($r_1 > 0$). -/
theorem integrableOn_rpow_koranyiNorm_annulus {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (s : ℝ) :
    IntegrableOn (fun η : HeisenbergGroupN N ↦ HeisenbergGroupN.koranyiNorm η ^ s)
      {η | r₁ ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ r₂} :=
  integrableOn_of_continuousOn_closedSubset
    ((isClosed_le continuous_const continuous_koranyiNorm).inter
      (isClosed_le continuous_koranyiNorm continuous_const))
    (fun η hη ↦ by simpa [Metric.mem_closedBall] using hη.2)
    (fun η (hη : r₁ ≤ _ ∧ _ ≤ r₂) ↦
      (continuous_koranyiNorm.continuousAt.rpow_const
        (Or.inl (hr₁.trans_le hη.1).ne')).continuousWithinAt)

/-- Dyadic annulus integral bound for $|\eta|_{\mathrm{H}}^s$ when $s + Q < 0$. -/
theorem setIntegral_annulus_rpow_le {s r₁ r₂ : ℝ} (hs : s + homDim N < 0)
    (hr₁ : 0 < r₁) :
    ∫ η in {η : HeisenbergGroupN N |
        r₁ ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ r₂},
      HeisenbergGroupN.koranyiNorm η ^ s ≤
      (max 1 ((2 : ℝ) ^ s) * (HeisenbergGroupN.unitKoranyiBallVol N).toReal *
        (2 : ℝ) ^ homDim N / (1 - (2 : ℝ) ^ (s + homDim N))) * r₁ ^ (s + homDim N) := by
  let E := {η : HeisenbergGroupN N |
    r₁ ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ r₂}
  let A : ℕ → Set (HeisenbergGroupN N) := fun m ↦
    {η | (2 : ℝ) ^ m * r₁ ≤ HeisenbergGroupN.koranyiNorm η ∧
      HeisenbergGroupN.koranyiNorm η ≤ (2 : ℝ) ^ (m + 1) * r₁}
  let f : HeisenbergGroupN N → ℝ := fun η ↦ HeisenbergGroupN.koranyiNorm η ^ s
  have hmeas : ∀ a b : ℝ, MeasurableSet {η : HeisenbergGroupN N |
      a ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ b} := fun _ _ ↦
    ((isClosed_le continuous_const continuous_koranyiNorm).inter
      (isClosed_le continuous_koranyiNorm continuous_const)).measurableSet
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (r₂ / r₁) one_lt_two
  let M := M₀ + 1
  have hM_le : r₂ ≤ (2 : ℝ) ^ M * r₁ :=
    ((div_le_iff₀ hr₁).mp hM₀.le).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ M₀)) hr₁.le)
  have hcov_aux : ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r₁ ≤ r → r ≤ (2 : ℝ) ^ n * r₁ →
      ∃ m ∈ Finset.range n, (2 : ℝ) ^ m * r₁ ≤ r ∧ r ≤ (2 : ℝ) ^ (m + 1) * r₁ := by
    intro n; induction n with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ r hr1 hr2
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact ⟨0, Finset.self_mem_range_succ 0, by simpa using hr1, by simpa using hr2⟩
      · by_cases hk : r ≤ (2 : ℝ) ^ k * r₁
        · obtain ⟨m, hm, h1, h2⟩ := ih hk_pos r hr1 hk
          exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm)), h1, h2⟩
        · exact ⟨k, Finset.self_mem_range_succ k, le_of_not_ge hk, hr2⟩
  have hpt : ∀ η, E.indicator f η ≤ ∑ m ∈ Finset.range M, (A m).indicator f η := fun η ↦ by
    have hnn : ∀ m : ℕ, 0 ≤ (A m).indicator f η := fun _ ↦
      Set.indicator_nonneg (fun ξ _ ↦ Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg ξ) s) η
    by_cases hηE : η ∈ E
    · obtain ⟨m₀, hm₀, hm₀A⟩ := hcov_aux M (Nat.le_add_left 1 M₀) _ hηE.1 (hηE.2.trans hM_le)
      rw [Set.indicator_of_mem hηE]
      exact (le_of_eq (Set.indicator_of_mem hm₀A f).symm).trans
        (Finset.single_le_sum (fun m _ ↦ hnn m) hm₀)
    · rw [Set.indicator_of_notMem hηE]; exact Finset.sum_nonneg fun m _ ↦ hnn m
  have hf_int_A : ∀ m : ℕ, IntegrableOn f (A m) := fun m ↦
    integrableOn_rpow_koranyiNorm_annulus (mul_pos (pow_pos zero_lt_two m) hr₁) s
  have hstep1 : ∫ η in E, f η ≤ ∑ m ∈ Finset.range M, ∫ η in A m, f η := by
    rw [← integral_indicator (hmeas _ _),
      ← Finset.sum_congr rfl fun m _ ↦ integral_indicator (hmeas _ _),
      ← integral_finset_sum_aux _ fun m _ ↦ (hf_int_A m).integrable_indicator (hmeas _ _)]
    exact integral_mono
      ((integrableOn_rpow_koranyiNorm_annulus hr₁ s).integrable_indicator (hmeas _ _))
      (integrable_finset_sum_aux _ fun m _ ↦ (hf_int_A m).integrable_indicator (hmeas _ _)) hpt
  let C₀ := max 1 ((2 : ℝ) ^ s) * (HeisenbergGroupN.unitKoranyiBallVol N).toReal *
    (2 : ℝ) ^ homDim N
  let q := (2 : ℝ) ^ (s + homDim N)
  have hq_lt_one : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs
  have hterm : ∀ m : ℕ, ∫ η in A m, f η ≤ C₀ * r₁ ^ (s + homDim N) * q ^ m := fun m ↦ by
    let rm₁ := (2 : ℝ) ^ m * r₁
    let rm₂ := (2 : ℝ) ^ (m + 1) * r₁
    have hrm₁_pos : 0 < rm₁ := mul_pos (pow_pos zero_lt_two m) hr₁
    have hratio : rm₂ / rm₁ = 2 := by
      dsimp only [rm₁, rm₂]
      calc (2 : ℝ) ^ (m + 1) * r₁ / ((2 : ℝ) ^ m * r₁)
          = 2 * ((2 : ℝ) ^ m * r₁) / ((2 : ℝ) ^ m * r₁) := by rw [pow_succ]; ring
        _ = 2 := mul_div_cancel_right₀ 2 (mul_pos (pow_pos zero_lt_two m) hr₁).ne'
    have hle_Am := setIntegral_le_of_support_closedBall (r := rm₂) (hmeas _ _) (by positivity)
      (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hrm₁_pos.le s))
      (fun η hη ↦ by simpa [hratio] using rpow_koranyiNorm_le_of_bounds hrm₁_pos hη.1 hη.2)
      (fun η hη hnot ↦ (hnot (by simpa [Metric.mem_closedBall] using hη.2)).elim)
    have hrm₁_pow : rm₁ ^ s = ((2 : ℝ) ^ s) ^ m * r₁ ^ s := by
      dsimp only [rm₁]
      rw [Real.mul_rpow (pow_nonneg zero_le_two m) hr₁.le, ← Real.rpow_natCast (2 : ℝ) m,
        ← Real.rpow_mul zero_le_two, mul_comm ((m : ℝ)) s, Real.rpow_mul zero_le_two,
        Real.rpow_natCast]
    have hrm₂_pow : rm₂ ^ homDim N =
        (2 : ℝ) ^ homDim N * ((2 : ℝ) ^ homDim N) ^ m * r₁ ^ homDim N := by
      dsimp only [rm₂]
      rw [Real.mul_rpow (pow_nonneg zero_le_two (m + 1)) hr₁.le, pow_succ',
        Real.mul_rpow zero_le_two (pow_nonneg zero_le_two m),
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
        mul_comm ((m : ℝ)) (homDim N), Real.rpow_mul zero_le_two, Real.rpow_natCast]
    dsimp only [A, f, rm₁, rm₂] at hle_Am ⊢
    refine hle_Am.trans_eq ?_
    dsimp only [C₀, q]
    rw [hratio, hrm₁_pow, hrm₂_pow, Real.rpow_add zero_lt_two, mul_pow, Real.rpow_add hr₁ s _]
    ring
  have hgeom : ∑ m ∈ Finset.range M, q ^ m ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq_lt_one.ne, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
    exact div_le_div_of_nonneg_right
      (sub_le_self 1 (pow_nonneg (Real.rpow_nonneg zero_le_two _) M)) (by linarith)
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity [unitKoranyiBallVol_toReal_pos N]
  calc ∫ η in E, f η
      ≤ ∑ m ∈ Finset.range M, C₀ * r₁ ^ (s + homDim N) * q ^ m :=
        hstep1.trans (Finset.sum_le_sum fun m _ ↦ hterm m)
    _ = C₀ * r₁ ^ (s + homDim N) * ∑ m ∈ Finset.range M, q ^ m := by rw [Finset.mul_sum]
    _ ≤ C₀ * r₁ ^ (s + homDim N) * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = (C₀ / (1 - q)) * r₁ ^ (s + homDim N) := by rw [div_eq_mul_inv]; ring

end TestIntegrals

/-! ### 2. Smooth 1D Cutoff and Quartic Radial Cutoff (Test Function 1) -/

section TestFunction1

variable {N : ℕ}

/-- Smooth 1D cutoff function $\phi \in C^\infty(\mathbb{R})$ satisfying $0 \le \phi \le 1$,
$\phi(t) = 1$ for $t \le 1$, and $\phi(t) = 0$ for $t \ge 2$ (`\eqref{1-2}`). -/
noncomputable def unitCutoff (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : ℝ)) t

/-- `unitCutoff` is globally $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_unitCutoff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) unitCutoff := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  rw [contDiff_iff_contDiffAt]; intro t
  rcases lt_or_ge t 1 with ht1 | ht1
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht1] with s hs
    by_cases hs0 : s ≤ 0
    · simp [unitCutoff, hs0]
    · push Not at hs0
      simp only [unitCutoff, hs0.not_ge, ↓reduceIte]
      exact b.one_of_mem_closedBall
        (by simpa [Real.dist_eq, abs_of_pos hs0] using (mem_Iio.mp hs).le)
  · refine (b.contDiff (n := (⊤ : ℕ∞))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by linarith : 0 < t)] with s hs
    simp [unitCutoff, (mem_Ioi.mp hs).not_ge, b]

/-- Nonnegativity `0 ≤ unitCutoff t`. -/
theorem unitCutoff_nonneg (t : ℝ) : 0 ≤ unitCutoff t := by
  dsimp only [unitCutoff]; split_ifs
  · exact zero_le_one
  · exact ContDiffBump.nonneg _

/-- Upper bound `unitCutoff t ≤ 1`. -/
theorem unitCutoff_le_one (t : ℝ) : unitCutoff t ≤ 1 := by
  dsimp only [unitCutoff]; split_ifs
  · exact le_rfl
  · exact ContDiffBump.le_one _

/-- `unitCutoff t = 1` whenever $t \le 1$. -/
theorem unitCutoff_eq_one {t : ℝ} (ht : t ≤ 1) : unitCutoff t = 1 := by
  by_cases ht0 : t ≤ 0
  · simp [unitCutoff, ht0]
  · push Not at ht0
    simp only [unitCutoff, ht0.not_ge, ↓reduceIte]
    exact ContDiffBump.one_of_mem_closedBall _ (by simpa [Real.dist_eq, abs_of_pos ht0] using ht)

/-- `unitCutoff t = 0` whenever $2 \le t$. -/
theorem unitCutoff_eq_zero {t : ℝ} (ht : 2 ≤ t) : unitCutoff t = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have ht0 : ¬ t ≤ 0 := by linarith
  simp only [unitCutoff, ht0, ↓reduceIte]
  exact Function.notMem_support.mp (by
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)

/-- Quartic anisotropic gauge polynomial $P(x, y, \tau) = \|x\|^4 + \|y\|^4 + \tau^2$. -/
noncomputable def quarticGauge (η : HeisenbergGroupN N) : ℝ :=
  ‖η.x‖ ^ 4 + ‖η.y‖ ^ 4 + η.τ ^ 2

/-- Quartic radial cutoff test function
$\varphi_R(\eta) = \phi((\|x\|^4 + \|y\|^4 + \tau^2)/R^4)$ (`\eqref{1-2}`). -/
noncomputable def quarticCutoff (R : ℝ) (η : HeisenbergGroupN N) : ℝ :=
  unitCutoff (quarticGauge η / R ^ 4)

private theorem quarticGauge_le_koranyiNorm_pow_four (η : HeisenbergGroupN N) :
    quarticGauge η ≤ HeisenbergGroupN.koranyiNorm η ^ 4 := by
  rw [HeisenbergGroupN.koranyiNorm_pow_four]; dsimp only [quarticGauge]
  have hnn : 0 ≤ 2 * ‖η.x‖ ^ 2 * ‖η.y‖ ^ 2 := by positivity
  nlinarith

private theorem koranyiNorm_pow_four_le_two_mul_quarticGauge (η : HeisenbergGroupN N) :
    HeisenbergGroupN.koranyiNorm η ^ 4 ≤ 2 * quarticGauge η := by
  rw [HeisenbergGroupN.koranyiNorm_pow_four]; dsimp only [quarticGauge]
  nlinarith [sq_nonneg (‖η.x‖ ^ 2 - ‖η.y‖ ^ 2), sq_nonneg η.τ]

private theorem quarticGauge_dilation (r : ℝ) (η : HeisenbergGroupN N) :
    quarticGauge (HeisenbergGroupN.dilation r η) = r ^ 4 * quarticGauge η := by
  have h4 : |r| ^ 4 = r ^ 4 := by
    calc |r| ^ 4 = (|r| ^ 2) ^ 2 := by ring
      _ = (r ^ 2) ^ 2 := by rw [sq_abs]
      _ = r ^ 4 := by ring
  simp only [quarticGauge, HeisenbergGroupN.dilation_x, HeisenbergGroupN.dilation_y,
    HeisenbergGroupN.dilation_τ, norm_smul, Real.norm_eq_abs, mul_pow, h4]
  ring

/-- Dilation invariance `quarticCutoff R η = quarticCutoff 1 (dilation R⁻¹ η)` for $R > 0$. -/
theorem quarticCutoff_eq_comp_dilation {R : ℝ} (hR : 0 < R) (η : HeisenbergGroupN N) :
    quarticCutoff R η = quarticCutoff 1 (HeisenbergGroupN.dilation R⁻¹ η) := by
  have _ := hR
  simp only [quarticCutoff, quarticGauge_dilation, one_pow, div_one, inv_pow]; ring_nf

private theorem contDiff_quarticGauge :
    ContDiff ℝ 2 (quarticGauge ∘ HeisenbergGroupN.equivProd.symm : ProdSpace N → ℝ) := by
  have hx2 : ContDiff ℝ 2 (fun p : ProdSpace N ↦ ‖p.1‖ ^ 2) := by
    have heq : (fun p : ProdSpace N ↦ ‖p.1‖ ^ 2) = fun p ↦ inner ℝ p.1 p.1 :=
      funext fun p ↦ (real_inner_self_eq_norm_sq p.1).symm
    rw [heq]; exact ContDiff.inner (𝕜 := ℝ) contDiff_fst contDiff_fst
  have hy2 : ContDiff ℝ 2 (fun p : ProdSpace N ↦ ‖p.2.1‖ ^ 2) := by
    have heq : (fun p : ProdSpace N ↦ ‖p.2.1‖ ^ 2) = fun p ↦ inner ℝ p.2.1 p.2.1 :=
      funext fun p ↦ (real_inner_self_eq_norm_sq p.2.1).symm
    rw [heq]
    exact ContDiff.inner (𝕜 := ℝ) (contDiff_fst.comp contDiff_snd) (contDiff_fst.comp contDiff_snd)
  have hcomp : (quarticGauge ∘ HeisenbergGroupN.equivProd.symm : ProdSpace N → ℝ) =
      fun p ↦ (‖p.1‖ ^ 2) ^ 2 + (‖p.2.1‖ ^ 2) ^ 2 + p.2.2 ^ 2 := by
    ext p; simp [quarticGauge]; ring
  rw [hcomp]
  exact ((hx2.pow 2).add (hy2.pow 2)).add ((contDiff_snd.comp contDiff_snd).pow 2)

/-- `quarticCutoff R` is globally $C^2$ on $\mathbf{H}_N$ for every $R \in \mathbb{R}$. -/
theorem contDiff_quarticCutoff {N : ℕ} (R : ℝ) :
    ContDiff ℝ 2 (quarticCutoff (N := N) R ∘ HeisenbergGroupN.equivProd.symm) :=
  (contDiff_unitCutoff.of_le (by simp)).comp
    (ContDiff.div_const contDiff_quarticGauge (R ^ 4))

/-- Nonnegativity `0 ≤ quarticCutoff R η`. -/
theorem quarticCutoff_nonneg (R : ℝ) (η : HeisenbergGroupN N) : 0 ≤ quarticCutoff R η :=
  unitCutoff_nonneg _

/-- Upper bound `quarticCutoff R η ≤ 1`. -/
theorem quarticCutoff_le_one (R : ℝ) (η : HeisenbergGroupN N) : quarticCutoff R η ≤ 1 :=
  unitCutoff_le_one _

/-- `quarticCutoff R η = 1` on the closed Korányi ball $\overline{B}(1, R)$ for $R > 0$. -/
theorem quarticCutoff_eq_one_of_mem_closedBall {R : ℝ} (hR : 0 < R)
    {η : HeisenbergGroupN N} (hη : η ∈ Metric.closedBall (1 : HeisenbergGroupN N) R) :
    quarticCutoff R η = 1 := by
  have hnorm : HeisenbergGroupN.koranyiNorm η ≤ R := by simpa [Metric.mem_closedBall] using hη
  exact unitCutoff_eq_one ((div_le_one (pow_pos hR 4)).mpr
    ((quarticGauge_le_koranyiNorm_pow_four η).trans
      (pow_le_pow_left₀ (HeisenbergGroupN.koranyiNorm_nonneg η) hnorm 4)))

/-- `quarticCutoff R η = 0` whenever $|\eta|_{\mathrm{H}} \ge 2R$ ($R > 0$). -/
theorem quarticCutoff_eq_zero_of_two_mul_le {R : ℝ} (hR : 0 < R)
    {η : HeisenbergGroupN N} (hη : 2 * R ≤ HeisenbergGroupN.koranyiNorm η) :
    quarticCutoff R η = 0 := by
  have h4 : 16 * R ^ 4 ≤ 2 * quarticGauge η := by
    calc 16 * R ^ 4 = (2 * R) ^ 4 := by ring
      _ ≤ HeisenbergGroupN.koranyiNorm η ^ 4 := pow_le_pow_left₀ (by positivity) hη 4
      _ ≤ 2 * quarticGauge η := koranyiNorm_pow_four_le_two_mul_quarticGauge η
  exact unitCutoff_eq_zero ((le_div_iff₀ (pow_pos hR 4)).mpr (by linarith [pow_pos hR 4]))

/-- Topological support of `quarticCutoff R` lies inside $\overline{B}(1, 2R)$ ($R > 0$). -/
theorem tsupport_quarticCutoff_subset {R : ℝ} (hR : 0 < R) :
    tsupport (quarticCutoff (N := N) R) ⊆ Metric.closedBall (1 : HeisenbergGroupN N) (2 * R) := by
  refine closure_minimal (fun η hη ↦ ?_) isClosed_closedBall
  by_contra hnot
  exact hη (quarticCutoff_eq_zero_of_two_mul_le hR
    (by simpa [Metric.mem_closedBall] using hnot : 2 * R < HeisenbergGroupN.koranyiNorm η).le)

/-- `quarticCutoff R` has compact support for every $R > 0$. -/
theorem hasCompactSupport_quarticCutoff {N : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (quarticCutoff (N := N) R) :=
  (isCompact_closedBall_one (2 * R)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_quarticCutoff_subset hR)

/-- `quarticCutoff R` is an admissible test function on $\Omega_1 = \mathbf{H}_N$ for $R > 0$. -/
theorem isAdmissibleTest_quarticCutoff {R : ℝ} (hR : 0 < R) :
    IsAdmissibleTest (wholeDomain N) (quarticCutoff R) :=
  isAdmissibleTest_of_contDiff_tsupport_subset (isOpen_wholeDomain N)
    (contDiff_quarticCutoff R) (quarticCutoff_nonneg R)
    (hasCompactSupport_quarticCutoff hR) (Set.subset_univ _)

private theorem quarticCutoff_eventually_const_of_notMem_halfOpenAnnulus {R : ℝ} (hR : 0 < R)
    {η : HeisenbergGroupN N}
    (hη : ¬(R ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η < 2 * R)) :
    ∃ c : ℝ, quarticCutoff R =ᶠ[𝓝 η] fun _ ↦ c := by
  by_cases hlt : HeisenbergGroupN.koranyiNorm η < R
  · refine ⟨1, ?_⟩
    filter_upwards [(continuous_koranyiNorm.continuousAt (x := η)).eventually (Iio_mem_nhds hlt)]
      with ξ hξ
    exact quarticCutoff_eq_one_of_mem_closedBall hR
      (by simpa [Metric.mem_closedBall] using (mem_Iio.mp hξ).le)
  · push Not at hlt
    have hge : 2 * R ≤ HeisenbergGroupN.koranyiNorm η := by
      by_contra hlt2; exact hη ⟨hlt, by linarith⟩
    have h4 : 8 * R ^ 4 ≤ quarticGauge η := by
      have h1 : 16 * R ^ 4 ≤ 2 * quarticGauge η := by
        calc 16 * R ^ 4 = (2 * R) ^ 4 := by ring
          _ ≤ HeisenbergGroupN.koranyiNorm η ^ 4 := pow_le_pow_left₀ (by positivity) hge 4
          _ ≤ 2 * quarticGauge η := koranyiNorm_pow_four_le_two_mul_quarticGauge η
      linarith
    have hcont_g : Continuous (fun ξ : HeisenbergGroupN N ↦ quarticGauge ξ / R ^ 4) :=
      (contDiff_quarticGauge.continuous.comp
        HeisenbergGroupN.homeomorphProd.continuous).div_const (R ^ 4)
    refine ⟨0, ?_⟩
    filter_upwards [(hcont_g.continuousAt (x := η)).eventually
      (Ioi_mem_nhds (((lt_div_iff₀ (pow_pos hR 4)).mpr
        (by linarith [h4, pow_pos hR 4])) : 2 < quarticGauge η / R ^ 4))]
      with ξ hξ
    exact unitCutoff_eq_zero (mem_Ioi.mp hξ).le

/-- Horizontal gradient norm of `quarticCutoff R` vanishes outside the half-open annulus
$R \le |\eta|_{\mathrm{H}} < 2R$ ($R > 0$). -/
theorem horizGradNorm_quarticCutoff_eq_zero_of_notMem_halfOpenAnnulus {R : ℝ} (hR : 0 < R)
    {η : HeisenbergGroupN N}
    (hη : ¬(R ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η < 2 * R)) :
    horizGradNorm (quarticCutoff R) η = 0 := by
  obtain ⟨c, hev⟩ := quarticCutoff_eventually_const_of_notMem_halfOpenAnnulus hR hη
  rw [horizGradNorm_def, horizGradNormSq_def]
  have hsq : ∑ j : Fin N,
      (HeisenbergGroupN.leftFieldX j (quarticCutoff R) η ^ 2 +
        HeisenbergGroupN.leftFieldY j (quarticCutoff R) η ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hevX : (fun s : ℝ ↦ quarticCutoff R (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[
        𝓝 (0 : ℝ)] fun _ ↦ c := (tendsto_curveX η j).eventually hev
    have hevY : (fun s : ℝ ↦ quarticCutoff R (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[
        𝓝 (0 : ℝ)] fun _ ↦ c := (tendsto_curveY η j).eventually hev
    rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def,
      hevX.deriv_eq, hevY.deriv_eq]
    simp
  rw [hsq, Real.sqrt_zero]

/-- Horizontal gradient norm of `quarticCutoff R` vanishes outside the annulus
$R \le |\eta|_{\mathrm{H}} \le 2R$ ($R > 0$). -/
theorem horizGradNorm_quarticCutoff_eq_zero_of_notMem_annulus {R : ℝ} (hR : 0 < R)
    {η : HeisenbergGroupN N}
    (hη : ¬(R ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * R)) :
    horizGradNorm (quarticCutoff R) η = 0 :=
  horizGradNorm_quarticCutoff_eq_zero_of_notMem_halfOpenAnnulus hR fun h ↦ hη ⟨h.1, h.2.le⟩

/-- Sub-Laplacian of `quarticCutoff R` vanishes outside the half-open annulus
$R \le |\eta|_{\mathrm{H}} < 2R$ ($R > 0$). -/
theorem subLaplacian_quarticCutoff_eq_zero_of_notMem_halfOpenAnnulus {R : ℝ} (hR : 0 < R)
    {η : HeisenbergGroupN N}
    (hη : ¬(R ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η < 2 * R)) :
    HeisenbergGroupN.subLaplacian (quarticCutoff R) η = 0 := by
  obtain ⟨c, hev⟩ := quarticCutoff_eventually_const_of_notMem_halfOpenAnnulus hR hη
  rcases _root_.eventually_nhds_iff.mp hev with ⟨U, hU_eq, hU_op, hηU⟩
  rw [HeisenbergGroupN.subLaplacian_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hX_ev : HeisenbergGroupN.leftFieldX j (quarticCutoff R) =ᶠ[𝓝 η] 0 := by
    filter_upwards [hU_op.mem_nhds hηU] with ξ hξ
    have hevξ : (fun s : ℝ ↦ quarticCutoff R (ξ * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[
        𝓝 (0 : ℝ)] fun _ ↦ c :=
      (tendsto_curveX ξ j).eventually (Filter.eventuallyEq_of_mem (hU_op.mem_nhds hξ) hU_eq)
    rw [HeisenbergGroupN.leftFieldX_def, hevξ.deriv_eq]; simp
  have hY_ev : HeisenbergGroupN.leftFieldY j (quarticCutoff R) =ᶠ[𝓝 η] 0 := by
    filter_upwards [hU_op.mem_nhds hηU] with ξ hξ
    have hevξ : (fun s : ℝ ↦ quarticCutoff R (ξ * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[
        𝓝 (0 : ℝ)] fun _ ↦ c :=
      (tendsto_curveY ξ j).eventually (Filter.eventuallyEq_of_mem (hU_op.mem_nhds hξ) hU_eq)
    rw [HeisenbergGroupN.leftFieldY_def, hevξ.deriv_eq]; simp
  have hevX0 : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldX j (quarticCutoff R)
      (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 :=
    (tendsto_curveX η j).eventually hX_ev
  have hevY0 : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldY j (quarticCutoff R)
      (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 :=
    (tendsto_curveY η j).eventually hY_ev
  rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def,
    hevX0.deriv_eq, hevY0.deriv_eq]
  simp

/-- Sub-Laplacian of `quarticCutoff R` vanishes outside the closed annulus
$R \le |\eta|_{\mathrm{H}} \le 2R$ ($R > 0$). -/
theorem subLaplacian_quarticCutoff_eq_zero_of_notMem_annulus {R : ℝ} (hR : 0 < R)
    {η : HeisenbergGroupN N}
    (hη : ¬(R ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * R)) :
    HeisenbergGroupN.subLaplacian (quarticCutoff R) η = 0 :=
  subLaplacian_quarticCutoff_eq_zero_of_notMem_halfOpenAnnulus hR fun h ↦ hη ⟨h.1, h.2.le⟩

/-- Continuity of the horizontal gradient norm of a Euclidean-$C^2$ function. -/
theorem continuous_horizGradNorm_of_contDiff {φ : HeisenbergGroupN N → ℝ}
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm)) :
    Continuous (horizGradNorm φ) := by
  let F := φ ∘ HeisenbergGroupN.equivProd.symm
  have hev : Continuous (fun η : HeisenbergGroupN N ↦ fderiv ℝ F (HeisenbergGroupN.equivProd η)) :=
    (hφ.fderiv_right (m := 0) (by norm_num)).continuous.comp
      HeisenbergGroupN.homeomorphProd.continuous
  have happly : ∀ v, Continuous (fun η : HeisenbergGroupN N ↦
      fderiv ℝ F (HeisenbergGroupN.equivProd η) v) := fun v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp hev
  have hxj : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦ η.x j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp
      (continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous)
  have hyj : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦ η.y j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp
      (continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous))
  have hdiff : ∀ η, DifferentiableAt ℝ F (HeisenbergGroupN.equivProd η) :=
    fun η ↦ (hφ.differentiable two_ne_zero).differentiableAt
  have hterm : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
      HeisenbergGroupN.leftFieldX j φ η ^ 2 + HeisenbergGroupN.leftFieldY j φ η ^ 2) := fun j ↦ by
    have hX : Continuous (fun η : HeisenbergGroupN N ↦ HeisenbergGroupN.leftFieldX j φ η) := by
      have hXeq : (fun η : HeisenbergGroupN N ↦ HeisenbergGroupN.leftFieldX j φ η) =
          fun η ↦ fderiv ℝ F (HeisenbergGroupN.equivProd η) (EuclideanSpace.single j 1, 0, 0) -
            2 * η.y j * fderiv ℝ F (HeisenbergGroupN.equivProd η) (0, 0, 1) := funext fun η ↦ by
        rw [HeisenbergGroupN.leftFieldX_eq_fderiv j (hdiff η),
          HeisenbergGroupN.centralDeriv_eq_fderiv (hdiff η)]
      rw [hXeq]
      exact (happly _).sub ((continuous_const.mul (hyj j)).mul (happly _))
    have hY : Continuous (fun η : HeisenbergGroupN N ↦ HeisenbergGroupN.leftFieldY j φ η) := by
      have hYeq : (fun η : HeisenbergGroupN N ↦ HeisenbergGroupN.leftFieldY j φ η) =
          fun η ↦ fderiv ℝ F (HeisenbergGroupN.equivProd η) (0, EuclideanSpace.single j 1, 0) +
            2 * η.x j * fderiv ℝ F (HeisenbergGroupN.equivProd η) (0, 0, 1) := funext fun η ↦ by
        rw [HeisenbergGroupN.leftFieldY_eq_fderiv j (hdiff η),
          HeisenbergGroupN.centralDeriv_eq_fderiv (hdiff η)]
      rw [hYeq]
      exact (happly _).add ((continuous_const.mul (hxj j)).mul (happly _))
    exact (hX.pow 2).add (hY.pow 2)
  have hsum : ∀ s : Finset (Fin N), Continuous (fun η : HeisenbergGroupN N ↦
      ∑ j ∈ s, (HeisenbergGroupN.leftFieldX j φ η ^ 2 +
        HeisenbergGroupN.leftFieldY j φ η ^ 2)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hterm j).add ih
  change Continuous fun η ↦ Real.sqrt (horizGradNormSq φ η)
  exact (hsum Finset.univ).sqrt

/-- Continuity of the sub-Laplacian of a Euclidean-$C^2$ function. -/
theorem continuous_subLaplacian_of_contDiff {φ : HeisenbergGroupN N → ℝ}
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm)) :
    Continuous (HeisenbergGroupN.subLaplacian φ) := by
  let F := φ ∘ HeisenbergGroupN.equivProd.symm
  have hev : Continuous (fun η : HeisenbergGroupN N ↦
      fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)) :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous.comp
      HeisenbergGroupN.homeomorphProd.continuous
  have happly : ∀ u v, Continuous (fun η : HeisenbergGroupN N ↦
      fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) u v) := fun u v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp
      (((ContinuousLinearMap.apply ℝ _ u).continuous).comp hev)
  have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
    continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
  have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
    continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have hxj : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦ η.x j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hx
  have hyj : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦ η.y j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hy
  have hterm1 : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
      fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0)) := fun j ↦
    (happly _ _).add (happly _ _)
  have hterm2 : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
      η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
        η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (EuclideanSpace.single j 1, 0, 0) (0, 0, 1)) := fun j ↦
    ((hxj j).mul (happly _ _)).sub ((hyj j).mul (happly _ _))
  have hsum1 : ∀ s : Finset (Fin N), Continuous (fun η : HeisenbergGroupN N ↦
      ∑ j ∈ s, (fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (hterm1 j).add ih
  have hsum2 : ∀ s : Finset (Fin N), Continuous (fun η : HeisenbergGroupN N ↦
      ∑ j ∈ s, (η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
        η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (EuclideanSpace.single j 1, 0, 0) (0, 0, 1))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert j s hj ih => simp only [Finset.sum_insert hj]; exact (hterm2 j).add ih
  have heq : HeisenbergGroupN.subLaplacian φ = fun η : HeisenbergGroupN N ↦
      (∑ j : Fin N,
        (fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
          fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))) +
      4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) *
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) (0, 0, 1) (0, 0, 1) +
      4 * ∑ j : Fin N,
        (η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
          η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (EuclideanSpace.single j 1, 0, 0) (0, 0, 1)) :=
    funext fun η ↦ HeisenbergGroupN.subLaplacian_eq_fderiv hφ.contDiffAt
  rw [heq]
  exact ((hsum1 Finset.univ).add
    ((continuous_const.mul ((hx.norm.pow 2).add (hy.norm.pow 2))).mul (happly _ _))).add
    (continuous_const.mul (hsum2 Finset.univ))

private theorem exists_bound_of_continuous_of_zero_outside_ball2 {f : HeisenbergGroupN N → ℝ}
    (hf_cont : Continuous f)
    (hf_zero : ∀ ξ, ¬(1 ≤ HeisenbergGroupN.koranyiNorm ξ ∧ HeisenbergGroupN.koranyiNorm ξ ≤ 2 * 1) →
      f ξ = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, f ξ ≤ C := by
  obtain ⟨η₀, _, hmax⟩ := (isCompact_closedBall_one 2).exists_isMaxOn
    ⟨1, Metric.mem_closedBall_self zero_le_two⟩ hf_cont.continuousOn
  refine ⟨max (f η₀) 1, by positivity, fun ξ ↦ ?_⟩
  by_cases hmem : ξ ∈ Metric.closedBall (1 : HeisenbergGroupN N) 2
  · exact (hmax hmem).trans (le_max_left _ _)
  · rw [hf_zero ξ fun h ↦
      hmem (by rw [Metric.mem_closedBall, HeisenbergGroupN.dist_one_right]; linarith [h.2])]
    positivity

/-- Pointwise horizontal gradient bound $|\nabla_{\mathrm{H}} \varphi_R(\eta)| \le C_1 R^{-1}$
for all $R > 0$ and $\eta \in \mathbf{H}_N$ (`\eqref{2-3}`). -/
theorem exists_horizGradNorm_quarticCutoff_le (N : ℕ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {R : ℝ}, 0 < R → ∀ η : HeisenbergGroupN N,
      horizGradNorm (quarticCutoff R) η ≤ C₁ * R⁻¹ := by
  obtain ⟨C₁, hC₁, hbnd⟩ := exists_bound_of_continuous_of_zero_outside_ball2
    (continuous_horizGradNorm_of_contDiff (contDiff_quarticCutoff (N := N) 1))
    (fun _ h ↦ horizGradNorm_quarticCutoff_eq_zero_of_notMem_annulus zero_lt_one h)
  refine ⟨C₁, hC₁, fun {R} hR η ↦ ?_⟩
  have hsq : horizGradNormSq (quarticCutoff R) η =
      (R⁻¹) ^ 2 * horizGradNormSq (quarticCutoff 1) (HeisenbergGroupN.dilation R⁻¹ η) := by
    rw [horizGradNormSq_def, horizGradNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (quarticCutoff R : HeisenbergGroupN N → ℝ) =
        fun ξ ↦ quarticCutoff 1 (HeisenbergGroupN.dilation R⁻¹ ξ) from
          funext (quarticCutoff_eq_comp_dilation hR),
      HeisenbergGroupN.leftFieldX_comp_dilation, HeisenbergGroupN.leftFieldY_comp_dilation]
    ring
  rw [horizGradNorm_def, hsq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr hR.le), mul_comm, ← horizGradNorm_def]
  exact mul_le_mul_of_nonneg_right (hbnd _) (inv_nonneg.mpr hR.le)

/-- Pointwise sub-Laplacian bound $|\Delta_{\mathrm{H}} \varphi_R(\eta)| \le C_2 R^{-2}$
for all $R > 0$ and $\eta \in \mathbf{H}_N$ (`\eqref{1-3}`). -/
theorem exists_abs_subLaplacian_quarticCutoff_le (N : ℕ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {R : ℝ}, 0 < R → ∀ η : HeisenbergGroupN N,
      |HeisenbergGroupN.subLaplacian (quarticCutoff R) η| ≤ C₂ * R ^ (-2 : ℝ) := by
  obtain ⟨C₂, hC₂, hbnd⟩ := exists_bound_of_continuous_of_zero_outside_ball2
    (continuous_subLaplacian_of_contDiff (contDiff_quarticCutoff (N := N) 1)).abs
    (fun _ h ↦ by rw [subLaplacian_quarticCutoff_eq_zero_of_notMem_annulus zero_lt_one h, abs_zero])
  refine ⟨C₂, hC₂, fun {R} hR η ↦ ?_⟩
  rw [show (quarticCutoff R : HeisenbergGroupN N → ℝ) =
      fun ξ ↦ quarticCutoff 1 (HeisenbergGroupN.dilation R⁻¹ ξ) from
        funext (quarticCutoff_eq_comp_dilation hR),
    HeisenbergGroupN.subLaplacian_comp_dilation, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm,
    show (R⁻¹) ^ 2 = R ^ (-2 : ℝ) by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le,
        Real.rpow_natCast, inv_pow]]
  exact mul_le_mul_of_nonneg_right (hbnd _) (Real.rpow_nonneg hR.le _)

private theorem quarticCutoff_annulus_rpow_bound {Ω : Set (HeisenbergGroupN N)}
    (hΩ : MeasurableSet Ω) {g : ℝ → HeisenbergGroupN N → ℝ} {lam p_exp C_pt : ℝ}
    (hlam : 0 < lam) (hC_pt : 0 ≤ C_pt)
    (hg_nonneg : ∀ {R : ℝ}, 1 ≤ R → ∀ η, 0 ≤ g R η)
    (hg_zero : ∀ {R : ℝ}, 1 ≤ R → ∀ η,
      ¬(R ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * R) →
      g R η = 0)
    (hg_bound : ∀ {R : ℝ}, 1 ≤ R → ∀ η ∈ Ω,
      R ≤ HeisenbergGroupN.koranyiNorm η → HeisenbergGroupN.koranyiNorm η ≤ 2 * R →
      g R η ≤ C_pt * R ^ p_exp) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      (∫ η in Ω, g R η) ^ (1 / lam) ≤ C * R ^ ((p_exp + homDim N) / lam) := by
  let M₀ := (C_pt + 1) * ((HeisenbergGroupN.unitKoranyiBallVol N).toReal * (2 : ℝ) ^ homDim N)
  have hM₀_pos : 0 < M₀ :=
    mul_pos (by linarith)
      (mul_pos (unitKoranyiBallVol_toReal_pos N) (Real.rpow_pos_of_pos zero_lt_two (homDim N)))
  refine ⟨M₀ ^ (1 / lam), Real.rpow_pos_of_pos hM₀_pos _, fun {R} hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  let M := (C_pt + 1) * R ^ p_exp
  have hM_nn : 0 ≤ M := mul_nonneg (by linarith) (Real.rpow_nonneg hR_pos.le _)
  have hint_le : ∫ η in Ω, g R η ≤
      M * ((HeisenbergGroupN.unitKoranyiBallVol N).toReal * (2 * R) ^ homDim N) := by
    refine setIntegral_le_of_support_closedBall hΩ (by positivity) hM_nn (fun η hηΩ ↦ ?_)
      (fun η _ hηB ↦ hg_zero hR η fun h ↦ hηB (by simpa [Metric.mem_closedBall] using h.2))
    by_cases hann : R ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * R
    · exact (hg_bound hR η hηΩ hann.1 hann.2).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hR_pos.le _))
    · rw [hg_zero hR η hann]; exact hM_nn
  have halg : M * ((HeisenbergGroupN.unitKoranyiBallVol N).toReal * (2 * R) ^ homDim N) =
      M₀ * R ^ (p_exp + homDim N) := by
    calc M * ((HeisenbergGroupN.unitKoranyiBallVol N).toReal * (2 * R) ^ homDim N)
        = (C_pt + 1) * R ^ p_exp *
            ((HeisenbergGroupN.unitKoranyiBallVol N).toReal *
              ((2 : ℝ) ^ homDim N * R ^ homDim N)) := by
            dsimp only [M]; rw [Real.mul_rpow zero_le_two hR_pos.le]
      _ = M₀ * (R ^ p_exp * R ^ homDim N) := by dsimp only [M₀]; ring
      _ = M₀ * R ^ (p_exp + homDim N) := by rw [← Real.rpow_add hR_pos]
  calc (∫ η in Ω, g R η) ^ (1 / lam)
      ≤ (M₀ * R ^ (p_exp + homDim N)) ^ (1 / lam) :=
        Real.rpow_le_rpow (setIntegral_nonneg hΩ fun η _ ↦ hg_nonneg hR η)
          (halg ▸ hint_le) (one_div_nonneg.mpr hlam.le)
    _ = M₀ ^ (1 / lam) * R ^ ((p_exp + homDim N) / lam) := by
        rw [Real.mul_rpow hM₀_pos.le (Real.rpow_nonneg hR_pos.le _),
          ← Real.rpow_mul hR_pos.le, mul_one_div]

private theorem affineWeight_horiz_abs_le (a b : EuclideanSpace ℝ (Fin N)) (d : ℝ)
    {R : ℝ} (hR : 1 ≤ R) {η : HeisenbergGroupN N}
    (hη : HeisenbergGroupN.koranyiNorm η ≤ 2 * R) :
    |affineWeight a b 0 d η| ≤ (2 * ‖a‖ + 2 * ‖b‖ + |d| + 1) * R := by
  have hx := (abs_real_inner_le_norm a η.x).trans (mul_le_mul_of_nonneg_left
    ((HeisenbergGroupN.norm_x_le_koranyiNorm η).trans hη) (norm_nonneg _))
  have hy := (abs_real_inner_le_norm b η.y).trans (mul_le_mul_of_nonneg_left
    ((HeisenbergGroupN.norm_y_le_koranyiNorm η).trans hη) (norm_nonneg _))
  have h1 : |affineWeight a b 0 d η| ≤ |inner ℝ a η.x| + |inner ℝ b η.y| + |d| := by
    rw [affineWeight_def, zero_mul, add_zero]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg d]

private theorem affineWeight_vert_abs_le (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    {R : ℝ} (hR : 1 ≤ R) {η : HeisenbergGroupN N}
    (hη : HeisenbergGroupN.koranyiNorm η ≤ 2 * R) :
    |affineWeight a b c d η| ≤ (2 * ‖a‖ + 2 * ‖b‖ + 4 * |c| + |d| + 1) * R ^ 2 := by
  have hR_le_sq : R ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
  have h2R : 2 * R ≤ 2 * R ^ 2 := by linarith
  have hx := (abs_real_inner_le_norm a η.x).trans (mul_le_mul_of_nonneg_left
    ((HeisenbergGroupN.norm_x_le_koranyiNorm η).trans (hη.trans h2R)) (norm_nonneg _))
  have hy := (abs_real_inner_le_norm b η.y).trans (mul_le_mul_of_nonneg_left
    ((HeisenbergGroupN.norm_y_le_koranyiNorm η).trans (hη.trans h2R)) (norm_nonneg _))
  have hτ : |c * η.τ| ≤ |c| * (4 * R ^ 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      ((HeisenbergGroupN.abs_τ_le_koranyiNorm_sq η).trans
        ((pow_le_pow_left₀ (HeisenbergGroupN.koranyiNorm_nonneg η) hη 2).trans_eq (by ring)))
      (abs_nonneg _)
  have h1 : |affineWeight a b c d η| ≤ |inner ℝ a η.x| + |inner ℝ b η.y| + |c * η.τ| + |d| := by
    rw [affineWeight_def]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg c, abs_nonneg d]

private theorem horizGradNorm_affineWeight_horiz_le (a b : EuclideanSpace ℝ (Fin N)) (d : ℝ)
    (η : HeisenbergGroupN N) :
    horizGradNorm (affineWeight a b 0 d) η ≤ ‖a‖ + ‖b‖ := by
  have hsq : horizGradNormSq (affineWeight a b 0 d) η = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [horizGradNormSq_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [leftFieldX_affineWeight, leftFieldY_affineWeight, Real.norm_eq_abs, sq_abs]
  rw [horizGradNorm_def, hsq]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg a, norm_nonneg b]⟩

private theorem horizGradNorm_affineWeight_vert_le (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    {R : ℝ} (hR : 1 ≤ R) {η : HeisenbergGroupN N}
    (hη : HeisenbergGroupN.koranyiNorm η ≤ 2 * R) :
    horizGradNorm (affineWeight a b c d) η ≤ (2 * ‖a‖ + 2 * ‖b‖ + 8 * |c| + 1) * R := by
  have hsq : horizGradNormSq (affineWeight a b c d) η ≤
      2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) + 8 * c ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) := by
    rw [horizGradNormSq_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_add, mul_add,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [leftFieldX_affineWeight, leftFieldY_affineWeight]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (a j + 2 * c * η.y j), sq_nonneg (b j - 2 * c * η.x j)]
  have hxy : ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 ≤ (2 * R) ^ 2 :=
    (HeisenbergGroupN.norm_sq_add_norm_sq_le_koranyiNorm_sq η).trans
      (pow_le_pow_left₀ (HeisenbergGroupN.koranyiNorm_nonneg η) hη 2)
  rw [horizGradNorm_def]; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h1 : 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ (2 * ‖a‖ + 2 * ‖b‖) ^ 2 * R ^ 2 :=
    (by nlinarith [norm_nonneg a, norm_nonneg b] :
      2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ (2 * ‖a‖ + 2 * ‖b‖) ^ 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hR))
  have h2 : 8 * c ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ≤ (8 * |c|) ^ 2 * R ^ 2 := by
    rw [← sq_abs c]
    nlinarith [sq_nonneg |c|, sq_nonneg R]
  have h3 : (2 * ‖a‖ + 2 * ‖b‖) ^ 2 + (8 * |c|) ^ 2 ≤
      (2 * ‖a‖ + 2 * ‖b‖ + 8 * |c| + 1) ^ 2 := by
    nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg c]
  calc horizGradNormSq (affineWeight a b c d) η
      ≤ (2 * ‖a‖ + 2 * ‖b‖) ^ 2 * R ^ 2 + (8 * |c|) ^ 2 * R ^ 2 := by linarith
    _ = ((2 * ‖a‖ + 2 * ‖b‖) ^ 2 + (8 * |c|) ^ 2) * R ^ 2 := by ring
    _ ≤ (2 * ‖a‖ + 2 * ‖b‖ + 8 * |c| + 1) ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (sq_nonneg R)
    _ = ((2 * ‖a‖ + 2 * ‖b‖ + 8 * |c| + 1) * R) ^ 2 := by ring

private theorem affinePowerWeight_grad_rewrite {α lam : ℝ} (hα : 0 < α)
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) {η : HeisenbergGroupN N}
    (hη : η ∈ affineHalfSpace a b c d) :
    affinePowerWeight α a b c d η ^ (1 - lam) *
      horizGradNorm (affinePowerWeight α a b c d) η ^ lam =
      α ^ lam * affineWeight a b c d η ^ (α - lam) *
        horizGradNorm (affineWeight a b c d) η ^ lam := by
  have hw_pos : 0 < affineWeight a b c d η := hη
  rw [horizGradNorm_affinePowerWeight hα a b c d hη]
  rw [affinePowerWeight_def, max_eq_left hw_pos.le]
  calc (affineWeight a b c d η ^ α) ^ (1 - lam) *
          (α * affineWeight a b c d η ^ (α - 1) * horizGradNorm (affineWeight a b c d) η) ^ lam
      = affineWeight a b c d η ^ (α * (1 - lam)) *
          (α ^ lam * affineWeight a b c d η ^ ((α - 1) * lam) *
            horizGradNorm (affineWeight a b c d) η ^ lam) := by
          rw [Real.mul_rpow (mul_nonneg hα.le (Real.rpow_nonneg hw_pos.le _))
              (horizGradNorm_nonneg _ _),
            Real.mul_rpow hα.le (Real.rpow_nonneg hw_pos.le _),
            ← Real.rpow_mul hw_pos.le, ← Real.rpow_mul hw_pos.le]
    _ = α ^ lam * (affineWeight a b c d η ^ (α * (1 - lam)) *
          affineWeight a b c d η ^ ((α - 1) * lam)) *
          horizGradNorm (affineWeight a b c d) η ^ lam := by ring
    _ = α ^ lam * affineWeight a b c d η ^ (α - lam) *
          horizGradNorm (affineWeight a b c d) η ^ lam := by
          rw [← Real.rpow_add hw_pos,
            show α * (1 - lam) + (α - 1) * lam = α - lam by ring]

private theorem subLaplacian_quarticCutoff_rpow_le {C₂ lam : ℝ} (hC₂_pos : 0 < C₂) (hlam : 0 < lam)
    (hC₂ : ∀ {R : ℝ}, 0 < R → ∀ η : HeisenbergGroupN N,
      |HeisenbergGroupN.subLaplacian (quarticCutoff R) η| ≤ C₂ * R ^ (-2 : ℝ))
    {R : ℝ} (hR_pos : 0 < R) (η : HeisenbergGroupN N) :
    |HeisenbergGroupN.subLaplacian (quarticCutoff R) η| ^ lam ≤ C₂ ^ lam * R ^ (-2 * lam) :=
  (Real.rpow_le_rpow (abs_nonneg _) (hC₂ hR_pos η) hlam.le).trans_eq <| by
    rw [Real.mul_rpow hC₂_pos.le (Real.rpow_nonneg hR_pos.le _), ← Real.rpow_mul hR_pos.le]

private theorem horizGradNorm_quarticCutoff_rpow_le {C₁ lam : ℝ} (hC₁_pos : 0 < C₁) (hlam : 0 < lam)
    (hC₁ : ∀ {R : ℝ}, 0 < R → ∀ η : HeisenbergGroupN N,
      horizGradNorm (quarticCutoff R) η ≤ C₁ * R⁻¹)
    {R : ℝ} (hR_pos : 0 < R) (η : HeisenbergGroupN N) :
    horizGradNorm (quarticCutoff R) η ^ lam ≤ C₁ ^ lam * R ^ (-lam) :=
  (Real.rpow_le_rpow (horizGradNorm_nonneg _ _) (hC₁ hR_pos η) hlam.le).trans_eq <| by
    rw [Real.mul_rpow hC₁_pos.le (inv_nonneg.mpr hR_pos.le),
      Real.inv_rpow hR_pos.le, ← Real.rpow_neg hR_pos.le]

/-- Integral scaling bound for $K_{1,j}(\varphi_R)$ on $\Omega_1 = \mathbf{H}_N$ (`\eqref{1-4}`):
for $R \ge 1$ and $\lambda > 0$,
$K(\mathbf{H}_N, 1, \gamma, \lambda, \varphi_R) \le C R^{((1 - \lambda)\gamma + Q)/\lambda - 2}$. -/
theorem quarticCutoff_K1_le {lam : ℝ} (hlam : 0 < lam) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      subLaplacianTestIntegral (wholeDomain N) (fun _ ↦ 1) γ lam (quarticCutoff R) ≤
        C * R ^ (((1 - lam) * γ + homDim N) / lam - 2) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_abs_subLaplacian_quarticCutoff_le N
  let s := (1 - lam) * γ
  obtain ⟨C, hC_pos, hC⟩ := quarticCutoff_annulus_rpow_bound (N := N) MeasurableSet.univ
    (g := fun R η ↦ HeisenbergGroupN.koranyiNorm η ^ s * (1 : ℝ) *
      |HeisenbergGroupN.subLaplacian (quarticCutoff R) η| ^ lam)
    (lam := lam) (p_exp := s - 2 * lam) (C_pt := max 1 ((2 : ℝ) ^ s) * C₂ ^ lam)
    hlam (by positivity)
    (fun _ η ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      zero_le_one) (Real.rpow_nonneg (abs_nonneg _) _))
    (fun {R} hR η hann ↦ by
      rw [subLaplacian_quarticCutoff_eq_zero_of_notMem_annulus (by linarith) hann, abs_zero,
        Real.zero_rpow hlam.ne', mul_zero])
    (fun {R} hR η _ h₁ h₂ ↦ by
      have hR_pos : 0 < R := by linarith
      have h1 := rpow_koranyiNorm_le_of_bounds (s := s) hR_pos h₁ h₂
      rw [mul_div_cancel_right₀ (2 : ℝ) hR_pos.ne'] at h1
      refine (mul_three_le (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
        zero_le_one (Real.rpow_nonneg (abs_nonneg _) _) h1 le_rfl
        (subLaplacian_quarticCutoff_rpow_le hC₂_pos hlam hC₂ hR_pos η)).trans_eq ?_
      calc max 1 (2 ^ s) * R ^ s * 1 * (C₂ ^ lam * R ^ (-2 * lam))
          = max 1 (2 ^ s) * C₂ ^ lam * (R ^ s * R ^ (-2 * lam)) := by ring
        _ = max 1 (2 ^ s) * C₂ ^ lam * R ^ (s - 2 * lam) := by
            rw [← Real.rpow_add hR_pos]; congr 2; ring)
  refine ⟨C, hC_pos, fun {R} hR ↦ ?_⟩
  rw [subLaplacianTestIntegral_def]
  have hexp : (s - 2 * lam + homDim N) / lam = ((1 - lam) * γ + homDim N) / lam - 2 := by
    dsimp only [s]; field_simp; ring
  rw [← hexp]; exact hC hR

/-- Integral scaling bound for the squared horizontal-gradient test integral of $\varphi_R$ on
$\Omega_1 = \mathbf{H}_N$: for $R \ge 1$ and $\lambda > 0$,
$M(\mathbf{H}_N, 1, \gamma, \lambda, \varphi_R) \le C R^{((1 - \lambda)\gamma + Q)/\lambda - 2}$. -/
theorem quarticCutoff_M1_le {lam : ℝ} (hlam : 0 < lam) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      gradSqTestIntegral (wholeDomain N) (fun _ ↦ 1) γ lam (quarticCutoff R) ≤
        C * R ^ (((1 - lam) * γ + homDim N) / lam - 2) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_horizGradNorm_quarticCutoff_le N
  let s := (1 - lam) * γ
  have h2lam : 0 < 2 * lam := by linarith
  obtain ⟨C, hC_pos, hC⟩ := quarticCutoff_annulus_rpow_bound (N := N) MeasurableSet.univ
    (g := fun R η ↦ HeisenbergGroupN.koranyiNorm η ^ s * (1 : ℝ) *
      horizGradNormSq (quarticCutoff R) η ^ lam)
    (lam := lam) (p_exp := s - 2 * lam) (C_pt := max 1 ((2 : ℝ) ^ s) * C₁ ^ (2 * lam))
    hlam (by positivity)
    (fun _ η ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      zero_le_one) (Real.rpow_nonneg (horizGradNormSq_nonneg _ _) _))
    (fun {R} hR η hann ↦ by
      have hg0 := horizGradNorm_quarticCutoff_eq_zero_of_notMem_annulus (by linarith) hann
      rw [← horizGradNorm_sq, hg0, zero_pow two_ne_zero, Real.zero_rpow hlam.ne', mul_zero])
    (fun {R} hR η _ h₁ h₂ ↦ by
      have hR_pos : 0 < R := by linarith
      have h1 := rpow_koranyiNorm_le_of_bounds (s := s) hR_pos h₁ h₂
      rw [mul_div_cancel_right₀ (2 : ℝ) hR_pos.ne'] at h1
      have hsq_le : horizGradNormSq (quarticCutoff R) η ^ lam ≤
          C₁ ^ (2 * lam) * R ^ (-2 * lam) := by
        rw [← horizGradNorm_sq, ← Real.rpow_natCast,
          ← Real.rpow_mul (horizGradNorm_nonneg _ _), Nat.cast_ofNat]
        simpa [neg_mul] using horizGradNorm_quarticCutoff_rpow_le hC₁_pos h2lam hC₁ hR_pos η
      refine (mul_three_le (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
        zero_le_one (Real.rpow_nonneg (horizGradNormSq_nonneg _ _) _) h1 le_rfl hsq_le).trans_eq ?_
      calc max 1 (2 ^ s) * R ^ s * 1 * (C₁ ^ (2 * lam) * R ^ (-2 * lam))
          = max 1 (2 ^ s) * C₁ ^ (2 * lam) * (R ^ s * R ^ (-2 * lam)) := by ring
        _ = max 1 (2 ^ s) * C₁ ^ (2 * lam) * R ^ (s - 2 * lam) := by
            rw [← Real.rpow_add hR_pos]; congr 2; ring)
  refine ⟨C, hC_pos, fun {R} hR ↦ ?_⟩
  rw [gradSqTestIntegral_def]
  have hexp : (s - 2 * lam + homDim N) / lam = ((1 - lam) * γ + homDim N) / lam - 2 := by
    dsimp only [s]; field_simp; ring
  rw [← hexp]; exact hC hR

private theorem quarticCutoff_halfSpace_K_le (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    {α lam m : ℝ} (hα : 0 < α) (hlam : 0 < lam) (γ Mw : ℝ) (hMw_pos : 0 < Mw)
    (hw_bnd : ∀ {R : ℝ}, 1 ≤ R → ∀ {η : HeisenbergGroupN N},
      HeisenbergGroupN.koranyiNorm η ≤ 2 * R → |affineWeight a b c d η| ≤ Mw * R ^ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      subLaplacianTestIntegral (affineHalfSpace a b c d)
        (affinePowerWeight α a b c d) γ lam (quarticCutoff R) ≤
        C * R ^ (((1 - lam) * γ + m * α + homDim N) / lam - 2) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_abs_subLaplacian_quarticCutoff_le N
  let s := (1 - lam) * γ
  obtain ⟨C, hC_pos, hC⟩ := quarticCutoff_annulus_rpow_bound (N := N)
    (isOpen_affineHalfSpace a b c d).measurableSet
    (g := fun R η ↦ HeisenbergGroupN.koranyiNorm η ^ s * affinePowerWeight α a b c d η *
      |HeisenbergGroupN.subLaplacian (quarticCutoff R) η| ^ lam)
    (lam := lam) (p_exp := s + m * α - 2 * lam) (C_pt := max 1 ((2 : ℝ) ^ s) * Mw ^ α * C₂ ^ lam)
    hlam (by positivity)
    (fun _ η ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      (Real.rpow_nonneg (le_max_of_le_right (le_refl (0 : ℝ))) _))
      (Real.rpow_nonneg (abs_nonneg _) _))
    (fun {R} hR η hann ↦ by
      rw [subLaplacian_quarticCutoff_eq_zero_of_notMem_annulus (by linarith) hann, abs_zero,
        Real.zero_rpow hlam.ne', mul_zero])
    (fun {R} hR η hηΩ h₁ h₂ ↦ by
      have hR_pos : 0 < R := by linarith
      have hw_pos : 0 < affineWeight a b c d η := hηΩ
      have h1 := rpow_koranyiNorm_le_of_bounds (s := s) hR_pos h₁ h₂
      rw [mul_div_cancel_right₀ (2 : ℝ) hR_pos.ne'] at h1
      have hf_le : affinePowerWeight α a b c d η ≤ Mw ^ α * R ^ (m * α) := by
        rw [affinePowerWeight_def, max_eq_left hw_pos.le]
        exact (Real.rpow_le_rpow hw_pos.le
          ((abs_of_pos hw_pos) ▸ hw_bnd hR h₂) hα.le).trans_eq <| by
            rw [Real.mul_rpow hMw_pos.le (Real.rpow_nonneg hR_pos.le _), ← Real.rpow_mul hR_pos.le]
      refine (mul_three_le (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
        (Real.rpow_nonneg (le_max_of_le_right (le_refl (0 : ℝ))) _)
        (Real.rpow_nonneg (abs_nonneg _) _)
        h1 hf_le (subLaplacian_quarticCutoff_rpow_le hC₂_pos hlam hC₂ hR_pos η)).trans_eq ?_
      calc max 1 (2 ^ s) * R ^ s * (Mw ^ α * R ^ (m * α)) * (C₂ ^ lam * R ^ (-2 * lam))
          = max 1 (2 ^ s) * Mw ^ α * C₂ ^ lam * (R ^ s * R ^ (m * α) * R ^ (-2 * lam)) := by ring
        _ = max 1 (2 ^ s) * Mw ^ α * C₂ ^ lam * R ^ (s + m * α - 2 * lam) := by
            rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 2; ring)
  refine ⟨C, hC_pos, fun {R} hR ↦ ?_⟩
  rw [subLaplacianTestIntegral_def]
  have hexp : (s + m * α - 2 * lam + homDim N) / lam =
      ((1 - lam) * γ + m * α + homDim N) / lam - 2 := by dsimp only [s]; field_simp; ring
  rw [← hexp]; exact hC hR

private theorem quarticCutoff_halfSpace_L_le (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    {α lam m_w m_g : ℝ} (hlam : 0 < lam) (hα : lam ≤ α) (γ Mw Mg : ℝ)
    (hMw_pos : 0 < Mw) (hMg_pos : 0 < Mg)
    (hw_bnd : ∀ {R : ℝ}, 1 ≤ R → ∀ {η : HeisenbergGroupN N},
      HeisenbergGroupN.koranyiNorm η ≤ 2 * R → |affineWeight a b c d η| ≤ Mw * R ^ m_w)
    (hg_bnd : ∀ {R : ℝ}, 1 ≤ R → ∀ {η : HeisenbergGroupN N},
      HeisenbergGroupN.koranyiNorm η ≤ 2 * R →
      horizGradNorm (affineWeight a b c d) η ≤ Mg * R ^ m_g) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      gradTestIntegral (affineHalfSpace a b c d)
        (affinePowerWeight α a b c d) γ lam (quarticCutoff R) ≤
        C * R ^ (((1 - lam) * γ + m_w * α + (m_g - m_w + 1) * lam + homDim N) / lam - 2) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_horizGradNorm_quarticCutoff_le N
  have hα_pos : 0 < α := hlam.trans_le hα
  let s := (1 - lam) * γ
  let p_exp := s + m_w * α + (m_g - m_w) * lam - lam
  obtain ⟨C, hC_pos, hC⟩ := quarticCutoff_annulus_rpow_bound (N := N)
    (isOpen_affineHalfSpace a b c d).measurableSet
    (g := fun R η ↦ HeisenbergGroupN.koranyiNorm η ^ s * affinePowerWeight α a b c d η ^ (1 - lam) *
      horizGradNorm (affinePowerWeight α a b c d) η ^ lam *
      horizGradNorm (quarticCutoff R) η ^ lam)
    (lam := lam) (p_exp := p_exp)
    (C_pt := max 1 ((2 : ℝ) ^ s) * α ^ lam * Mw ^ (α - lam) * Mg ^ lam * C₁ ^ lam)
    hlam (by positivity)
    (fun _ η ↦ mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      (Real.rpow_nonneg (Real.rpow_nonneg (le_max_right (affineWeight a b c d η) 0) α) (1 - lam)))
      (Real.rpow_nonneg (horizGradNorm_nonneg _ _) _))
      (Real.rpow_nonneg (horizGradNorm_nonneg _ _) _))
    (fun {R} hR η hann ↦ by
      rw [horizGradNorm_quarticCutoff_eq_zero_of_notMem_annulus (by linarith) hann,
        Real.zero_rpow hlam.ne', mul_zero])
    (fun {R} hR η hηΩ h₁ h₂ ↦ by
      have hR_pos : 0 < R := by linarith
      have hw_pos : 0 < affineWeight a b c d η := hηΩ
      have h1 := rpow_koranyiNorm_le_of_bounds (s := s) hR_pos h₁ h₂
      rw [mul_div_cancel_right₀ (2 : ℝ) hR_pos.ne'] at h1
      have hw_pow : affineWeight a b c d η ^ (α - lam) ≤
          Mw ^ (α - lam) * R ^ (m_w * (α - lam)) :=
        (Real.rpow_le_rpow hw_pos.le
          ((abs_of_pos hw_pos) ▸ hw_bnd hR h₂) (sub_nonneg.mpr hα)).trans_eq <| by
            rw [Real.mul_rpow hMw_pos.le (Real.rpow_nonneg hR_pos.le _), ← Real.rpow_mul hR_pos.le]
      have hgw_pow : horizGradNorm (affineWeight a b c d) η ^ lam ≤
          Mg ^ lam * R ^ (m_g * lam) :=
        (Real.rpow_le_rpow (horizGradNorm_nonneg _ _) (hg_bnd hR h₂) hlam.le).trans_eq <| by
          rw [Real.mul_rpow hMg_pos.le (Real.rpow_nonneg hR_pos.le _), ← Real.rpow_mul hR_pos.le]
      have h1234 := mul_four_le (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
        (Real.rpow_nonneg hw_pos.le _) (Real.rpow_nonneg (horizGradNorm_nonneg _ _) _)
        (Real.rpow_nonneg (horizGradNorm_nonneg _ _) _)
        h1 hw_pow hgw_pow (horizGradNorm_quarticCutoff_rpow_le hC₁_pos hlam hC₁ hR_pos η)
      rw [show HeisenbergGroupN.koranyiNorm η ^ s * affinePowerWeight α a b c d η ^ (1 - lam) *
            horizGradNorm (affinePowerWeight α a b c d) η ^ lam *
            horizGradNorm (quarticCutoff R) η ^ lam =
            α ^ lam * (HeisenbergGroupN.koranyiNorm η ^ s * affineWeight a b c d η ^ (α - lam) *
              horizGradNorm (affineWeight a b c d) η ^ lam *
              horizGradNorm (quarticCutoff R) η ^ lam) by
          calc _ = HeisenbergGroupN.koranyiNorm η ^ s *
                (affinePowerWeight α a b c d η ^ (1 - lam) *
                  horizGradNorm (affinePowerWeight α a b c d) η ^ lam) *
                horizGradNorm (quarticCutoff R) η ^ lam := by ring
            _ = _ := by rw [affinePowerWeight_grad_rewrite hα_pos a b c d hηΩ]; ring]
      refine (mul_le_mul_of_nonneg_left h1234 (Real.rpow_nonneg hα_pos.le _)).trans_eq ?_
      calc α ^ lam * ((max 1 ((2 : ℝ) ^ s) * R ^ s) *
              (Mw ^ (α - lam) * R ^ (m_w * (α - lam))) *
              (Mg ^ lam * R ^ (m_g * lam)) * (C₁ ^ lam * R ^ (-lam)))
          = (max 1 ((2 : ℝ) ^ s) * α ^ lam * Mw ^ (α - lam) * Mg ^ lam * C₁ ^ lam) *
              (R ^ s * R ^ (m_w * (α - lam)) * R ^ (m_g * lam) * R ^ (-lam)) := by ring
        _ = (max 1 ((2 : ℝ) ^ s) * α ^ lam * Mw ^ (α - lam) * Mg ^ lam * C₁ ^ lam) *
              R ^ p_exp := by
            rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
            congr 2; dsimp [p_exp]; ring)
  refine ⟨C, hC_pos, fun {R} hR ↦ ?_⟩
  rw [gradTestIntegral_def]
  have hexp : (p_exp + homDim N) / lam =
      ((1 - lam) * γ + m_w * α + (m_g - m_w + 1) * lam + homDim N) / lam - 2 := by
    dsimp [p_exp, s]; field_simp; ring
  rw [← hexp]; exact hC hR

/-- Integral scaling bound for $K_{2,j}(\varphi_R)$ on a horizontal half-space (`\eqref{2-2}`):
for $R \ge 1$, $\alpha > 0$, and $\lambda > 0$,
$K(\{w > 0\}, w_+^\alpha, \gamma, \lambda, \varphi_R) \le
C R^{((1 - \lambda)\gamma + \alpha + Q)/\lambda - 2}$. -/
theorem quarticCutoff_K2_le (a b : EuclideanSpace ℝ (Fin N)) (d : ℝ)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      subLaplacianTestIntegral (affineHalfSpace a b 0 d)
        (affinePowerWeight α a b 0 d) γ lam (quarticCutoff R) ≤
        C * R ^ (((1 - lam) * γ + α + homDim N) / lam - 2) := by
  obtain ⟨C, hC_pos, hC⟩ := quarticCutoff_halfSpace_K_le a b 0 d (m := 1) hα hlam γ
    (2 * ‖a‖ + 2 * ‖b‖ + |d| + 1) (by positivity)
    (fun {R} hR {η} hη ↦ by simpa using affineWeight_horiz_abs_le a b d hR hη)
  exact ⟨C, hC_pos, fun {R} hR ↦ by simpa using hC hR⟩

/-- Integral scaling bound for $L_{2,j}(\varphi_R)$ on a horizontal half-space (`\eqref{2-4}`):
for $R \ge 1$ and $0 < \lambda \le \alpha$,
$L(\{w > 0\}, w_+^\alpha, \gamma, \lambda, \varphi_R) \le
C R^{((1 - \lambda)\gamma + \alpha + Q)/\lambda - 2}$. -/
theorem quarticCutoff_L2_le (a b : EuclideanSpace ℝ (Fin N)) (d : ℝ)
    {α lam : ℝ} (hlam : 0 < lam) (hα : lam ≤ α) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      gradTestIntegral (affineHalfSpace a b 0 d)
        (affinePowerWeight α a b 0 d) γ lam (quarticCutoff R) ≤
        C * R ^ (((1 - lam) * γ + α + homDim N) / lam - 2) := by
  obtain ⟨C, hC_pos, hC⟩ := quarticCutoff_halfSpace_L_le a b 0 d (m_w := 1) (m_g := 0)
    hlam hα γ (2 * ‖a‖ + 2 * ‖b‖ + |d| + 1) (‖a‖ + ‖b‖ + 1) (by positivity) (by positivity)
    (fun {R} hR {η} hη ↦ by simpa using affineWeight_horiz_abs_le a b d hR hη)
    (fun {_} _ {η} _ ↦ by
      simpa using (horizGradNorm_affineWeight_horiz_le a b d η).trans (by linarith))
  refine ⟨C, hC_pos, fun {R} hR ↦ ?_⟩
  have hexp : ((1 - lam) * γ + 1 * α + (0 - 1 + 1) * lam + homDim N) / lam - 2 =
      ((1 - lam) * γ + α + homDim N) / lam - 2 := by ring_nf
  rw [← hexp]; exact hC hR

/-- Integral scaling bound for $K_{3,j}(\varphi_R)$ on a vertical/tilted half-space (`\eqref{2-7}`):
for $R \ge 1$, $\alpha > 0$, and $\lambda > 0$,
$K(\{w > 0\}, w_+^\alpha, \gamma, \lambda, \varphi_R) \le
C R^{((1 - \lambda)\gamma + 2\alpha + Q)/\lambda - 2}$. -/
theorem quarticCutoff_K3_le (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      subLaplacianTestIntegral (affineHalfSpace a b c d)
        (affinePowerWeight α a b c d) γ lam (quarticCutoff R) ≤
        C * R ^ (((1 - lam) * γ + 2 * α + homDim N) / lam - 2) := by
  obtain ⟨C, hC_pos, hC⟩ := quarticCutoff_halfSpace_K_le a b c d (m := 2) hα hlam γ
    (2 * ‖a‖ + 2 * ‖b‖ + 4 * |c| + |d| + 1) (by positivity)
    (fun {R} hR {η} hη ↦ by simpa using affineWeight_vert_abs_le a b c d hR hη)
  exact ⟨C, hC_pos, fun {R} hR ↦ by simpa using hC hR⟩

/-- Integral scaling bound for $L_{3,j}(\varphi_R)$ on a vertical/tilted half-space (`\eqref{2-8}`):
for $R \ge 1$ and $0 < \lambda \le \alpha$,
$L(\{w > 0\}, w_+^\alpha, \gamma, \lambda, \varphi_R) \le
C R^{((1 - \lambda)\gamma + 2\alpha + Q)/\lambda - 2}$. -/
theorem quarticCutoff_L3_le (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    {α lam : ℝ} (hlam : 0 < lam) (hα : lam ≤ α) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℝ}, 1 ≤ R →
      gradTestIntegral (affineHalfSpace a b c d)
        (affinePowerWeight α a b c d) γ lam (quarticCutoff R) ≤
        C * R ^ (((1 - lam) * γ + 2 * α + homDim N) / lam - 2) := by
  obtain ⟨C, hC_pos, hC⟩ := quarticCutoff_halfSpace_L_le a b c d (m_w := 2) (m_g := 1)
    hlam hα γ (2 * ‖a‖ + 2 * ‖b‖ + 4 * |c| + |d| + 1) (2 * ‖a‖ + 2 * ‖b‖ + 8 * |c| + 1)
    (by positivity) (by positivity)
    (fun {R} hR {η} hη ↦ by simpa using affineWeight_vert_abs_le a b c d hR hη)
    (fun {R} hR {η} hη ↦ by simpa using horizGradNorm_affineWeight_vert_le a b c d hR hη)
  refine ⟨C, hC_pos, fun {R} hR ↦ ?_⟩
  have hexp : ((1 - lam) * γ + 2 * α + (1 - 2 + 1) * lam + homDim N) / lam - 2 =
      ((1 - lam) * γ + 2 * α + homDim N) / lam - 2 := by ring_nf
  rw [← hexp]; exact hC hR

end TestFunction1

end Papers.arxiv_2106_01724
