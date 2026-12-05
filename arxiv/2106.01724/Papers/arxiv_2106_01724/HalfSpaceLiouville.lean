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

public import Papers.arxiv_2106_01724.APrioriEstimates
public import Papers.arxiv_2106_01724.ExhaustionTools
public import Papers.arxiv_2106_01724.HalfSpaceTestAdmissibility
public import Papers.arxiv_2106_01724.TestFunctions
public import Papers.arxiv_2106_01724.WholeSpaceLiouville

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Half-Space Liouville Theorems (Section 4, Theorems 1.2–1.3 and Remark 1.4)

This module proves Theorems 1.2 (`\label{thm2}`) and 1.3 (`\label{thm3}`) and Remark 1.4 of
`arXiv:2106.01724` on general horizontal and non-horizontal (tilted vertical) half-spaces of
$\mathbf{H}_N$, using the weighted test function $\psi(\eta) = w_+(\eta)^\alpha \varphi_R(\eta)^b$
with $\alpha = \max\{\lambda_1, \lambda_2\}$ and the quartic radial cutoff $\varphi_R$
(`\eqref{1-2}`, `\eqref{2-1}`–`\eqref{2-9}`).

## Main declarations

- **Half-space decoupled a priori bounds (`\eqref{2-1}`, `\eqref{2-6}`)**:
  `aPriori_affineHalfSpace`, `aPriori_firstCoordHalfSpace`, `aPriori_verticalHalfSpace`.
- **General horizontal half-spaces (Remark 1.4 / Theorem 1.2)**:
  `liouville_horizontalHalfSpace`, `liouville_horizontalHalfSpace_with_gamma_hyp`,
  `liouville_horizontalHalfSpace_of_continuous`.
- **Theorem 1.2 (`\label{thm2}`, $\Omega_2 = \{x_1 > 0\}$)**:
  `liouville_firstCoordHalfSpace`, `liouville_firstCoordHalfSpace_with_gamma_hyp`,
  `liouville_firstCoordHalfSpace_of_continuous`.
- **General non-horizontal half-spaces (Remark 1.4 / Theorem 1.3)**:
  `liouville_tiltedVerticalHalfSpace`, `liouville_tiltedVerticalHalfSpace_with_gamma_hyp`,
  `liouville_tiltedVerticalHalfSpace_of_continuous`.
- **Theorem 1.3 (`\label{thm3}`, $\Omega_3 = \{\tau > 0\}$)**:
  `liouville_verticalHalfSpace`, `liouville_verticalHalfSpace_with_gamma_hyp`,
  `liouville_verticalHalfSpace_of_continuous`.

## Source correspondence

* `main.tex` (`arXiv:2106.01724`):
  * Section 1 (`\label{thm2}`, `\label{thm3}`, `\eqref{Q-2}`, `\eqref{Q-3}`, Remark 1.4) and
    Section 4 (`\eqref{2-1}`–`\eqref{2-9}`): all theorems in this module.

## Formalization Notes

* Unlike Theorem 1.1 on $\mathbf{H}_N$, Theorems 1.2 and 1.3 on half-spaces are genuinely false for
  sign-changing weak solutions (`theorem1_2_sign_changing_counterexample` and
  `theorem1_3_sign_changing_counterexample` in `Examples.lean`, documented in
  `README.md#formalization-notes`), because
  the positive term $u^{m_1} \varphi^b \Delta_{\mathrm{H}} f_i$ flips sign when $u < 0$. Adding
  `hu_nonneg` and `hv_nonneg` restores Theorems 1.2–1.3 and Remark 1.4.
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section HalfSpaceProofs

variable {N : ℕ}

private theorem contDiffAt_affinePowerWeight_of_mem {α : ℝ}
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) {η : HeisenbergGroupN N}
    (hη : η ∈ affineHalfSpace a b c d) :
    ContDiffAt ℝ 2 (affinePowerWeight α a b c d ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) := by
  have hw_pos : 0 < (affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) := hη
  have hw_contDiff : ContDiff ℝ 2 (affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm) := by
    have ha : ContDiff ℝ 2
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ ↦ inner ℝ a p.1) :=
      (innerSL ℝ a).contDiff.comp contDiff_fst
    have hb : ContDiff ℝ 2
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ ↦ inner ℝ b p.2.1) :=
      (innerSL ℝ b).contDiff.comp (contDiff_fst.comp contDiff_snd)
    have hc : ContDiff ℝ 2
        (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ ↦ c * p.2.2) :=
      contDiff_const.mul (contDiff_snd.comp contDiff_snd)
    exact ((ha.add hb).add hc).add contDiff_const
  have hev : (affinePowerWeight α a b c d ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[
      𝓝 (HeisenbergGroupN.equivProd η)]
      fun q ↦ ((affineWeight a b c d ∘ HeisenbergGroupN.equivProd.symm) q) ^ α := by
    filter_upwards [(hw_contDiff.continuous.continuousAt.tendsto).eventually
      (Ioi_mem_nhds hw_pos)] with q hq
    have hq' : 0 < affineWeight a b c d (HeisenbergGroupN.equivProd.symm q) := hq
    dsimp only [Function.comp_apply]; rw [affinePowerWeight_def, max_eq_left hq'.le]
  exact ((Real.contDiffAt_rpow_const (Or.inl hw_pos.ne')).comp _
    hw_contDiff.contDiffAt).congr_of_eventuallyEq hev

private theorem affinePowerWeight_pos_of_mem {α : ℝ}
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) {η : HeisenbergGroupN N}
    (hη : η ∈ affineHalfSpace a b c d) : 0 < affinePowerWeight α a b c d η := by
  have hw : 0 < affineWeight a b c d η := hη
  rw [affinePowerWeight_def, max_eq_left hw.le]; exact Real.rpow_pos_of_pos hw α

/-- Specialized decoupled a priori bounds on a general affine half-space
$\{w(\eta) > 0\}$ with weight $f(\eta) = w_+(\eta)^\alpha$ ($\alpha \ge 1$). -/
theorem aPriori_affineHalfSpace
    (a b : EuclideanSpace ℝ (Fin N)) (c d α : ℝ) (hα : 1 ≤ α)
    {u v φ : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b_exp : ℝ}
    (hsol : IsWeakSolution (affineHalfSpace a b c d) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hb : max (conjugateExp1 p m₂) (conjugateExp2 q m₁) + 3 ≤ b_exp)
    (hu_nonneg : ∀ η ∈ affineHalfSpace a b c d, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ affineHalfSpace a b c d, 0 ≤ v η)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) (hφ_le_one : ∀ η, φ η ≤ 1)
    (hψ : IsAdmissibleTest (affineHalfSpace a b c d)
      (fun η ↦ affinePowerWeight α a b c d η * φ η ^ b_exp))
    (hK₁ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
      affinePowerWeight α a b c d η * |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp1 p m₂)
      (affineHalfSpace a b c d) volume)
    (hL₁ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
      affinePowerWeight α a b c d η ^ (1 - conjugateExp1 p m₂) *
      horizGradNorm (affinePowerWeight α a b c d) η ^ conjugateExp1 p m₂ *
      horizGradNorm φ η ^ conjugateExp1 p m₂) (affineHalfSpace a b c d) volume)
    (hK₂ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
      affinePowerWeight α a b c d η * |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp2 q m₁)
      (affineHalfSpace a b c d) volume)
    (hL₂ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
      affinePowerWeight α a b c d η ^ (1 - conjugateExp2 q m₁) *
      horizGradNorm (affinePowerWeight α a b c d) η ^ conjugateExp2 q m₁ *
      horizGradNorm φ η ^ conjugateExp2 q m₁) (affineHalfSpace a b c d) volume) :
    weightedSolutionIntegral (affineHalfSpace a b c d) p γ₁ v
        (affinePowerWeight α a b c d) φ b_exp ^ (1 - m₁ * m₂ / (p * q)) ≤
      (2 * b_exp) ^ (1 + m₁ / q) * (laplacianKernelNorm (affineHalfSpace a b c d)
          (conjugateExp1 p m₂) γ₁ (affinePowerWeight α a b c d) φ + gradKernelNorm
          (affineHalfSpace a b c d) (conjugateExp1 p m₂) γ₁ (affinePowerWeight α a b c d) φ) ^
          (m₁ / q) * (laplacianKernelNorm (affineHalfSpace a b c d) (conjugateExp2 q m₁) γ₂
          (affinePowerWeight α a b c d) φ + gradKernelNorm (affineHalfSpace a b c d)
          (conjugateExp2 q m₁) γ₂ (affinePowerWeight α a b c d) φ) ∧
      weightedSolutionIntegral (affineHalfSpace a b c d) q γ₂ u
        (affinePowerWeight α a b c d) φ b_exp ^ (1 - m₁ * m₂ / (p * q)) ≤
      (2 * b_exp) ^ (1 + m₂ / p) * (laplacianKernelNorm (affineHalfSpace a b c d)
          (conjugateExp1 p m₂) γ₁ (affinePowerWeight α a b c d) φ + gradKernelNorm
          (affineHalfSpace a b c d) (conjugateExp1 p m₂) γ₁ (affinePowerWeight α a b c d) φ) *
        (laplacianKernelNorm (affineHalfSpace a b c d) (conjugateExp2 q m₁) γ₂
          (affinePowerWeight α a b c d) φ + gradKernelNorm (affineHalfSpace a b c d)
          (conjugateExp2 q m₁) γ₂ (affinePowerWeight α a b c d) φ) ^ (m₂ / p) :=
  ⟨aPriori_decoupled_I (isOpen_affineHalfSpace a b c d) hsol hm₁ hq hm₂ hp hb
    hu_nonneg hv_nonneg (fun _ hη ↦ contDiffAt_affinePowerWeight_of_mem a b c d hη)
    (fun _ hη ↦ affinePowerWeight_pos_of_mem a b c d hη)
    (fun _ hη ↦ subLaplacian_affinePowerWeight_nonneg hα a b c d hη)
    hφ hφ_nonneg hφ_le_one hψ hK₁ hL₁ hK₂ hL₂,
   aPriori_decoupled_J (isOpen_affineHalfSpace a b c d) hsol hm₁ hq hm₂ hp hb
    hu_nonneg hv_nonneg (fun _ hη ↦ contDiffAt_affinePowerWeight_of_mem a b c d hη)
    (fun _ hη ↦ affinePowerWeight_pos_of_mem a b c d hη)
    (fun _ hη ↦ subLaplacian_affinePowerWeight_nonneg hα a b c d hη)
    hφ hφ_nonneg hφ_le_one hψ hK₁ hL₁ hK₂ hL₂⟩

/-- `affineHalfSpace` with $(a, b, c, d) = (e_1, 0, 0, 0)$ coincides with `firstCoordHalfSpace`. -/
theorem affineHalfSpace_firstCoord_eq (N : ℕ) (hN : 1 ≤ N) :
    affineHalfSpace (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0 = firstCoordHalfSpace N hN := by
  ext η
  simp [affineHalfSpace_def, affineWeight_def, firstCoordHalfSpace_def,
    EuclideanSpace.inner_single_left]

/-- `affineHalfSpace` with $(a, b, c, d) = (0, 0, 1, 0)$ coincides with `verticalHalfSpace`. -/
theorem affineHalfSpace_vertical_eq (N : ℕ) :
    affineHalfSpace 0 0 1 0 = verticalHalfSpace N := by
  ext η
  simp [affineHalfSpace_def, affineWeight_def, verticalHalfSpace_def]

/-- Specialized decoupled a priori bounds (`\eqref{2-1}`) on the first-coordinate half-space
$\Omega_2 = \{x_1 > 0\}$ with weight $f_2(\eta) = x_1^\alpha$. -/
theorem aPriori_firstCoordHalfSpace (hN : 1 ≤ N)
    {u v φ : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b_exp : ℝ}
    (hsol : IsWeakSolution (firstCoordHalfSpace N hN) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hb : max (conjugateExp1 p m₂) (conjugateExp2 q m₁) + 3 ≤ b_exp)
    (hu_nonneg : ∀ η ∈ firstCoordHalfSpace N hN, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ firstCoordHalfSpace N hN, 0 ≤ v η)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) (hφ_le_one : ∀ η, φ η ≤ 1)
    (hψ : IsAdmissibleTest (firstCoordHalfSpace N hN) (fun η ↦ affinePowerWeight
      (weightExp p q m₁ m₂) (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0 η * φ η ^ b_exp))
    (hK₁ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
      affinePowerWeight (weightExp p q m₁ m₂) (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0 η *
      |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp1 p m₂) (firstCoordHalfSpace N hN) volume)
    (hL₁ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
      affinePowerWeight (weightExp p q m₁ m₂) (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0 η ^
        (1 - conjugateExp1 p m₂) *
      horizGradNorm (affinePowerWeight (weightExp p q m₁ m₂)
        (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0) η ^ conjugateExp1 p m₂ *
      horizGradNorm φ η ^ conjugateExp1 p m₂) (firstCoordHalfSpace N hN) volume)
    (hK₂ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
      affinePowerWeight (weightExp p q m₁ m₂) (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0 η *
      |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp2 q m₁) (firstCoordHalfSpace N hN) volume)
    (hL₂ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
      affinePowerWeight (weightExp p q m₁ m₂) (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0 η ^
        (1 - conjugateExp2 q m₁) *
      horizGradNorm (affinePowerWeight (weightExp p q m₁ m₂)
        (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0) η ^ conjugateExp2 q m₁ *
      horizGradNorm φ η ^ conjugateExp2 q m₁) (firstCoordHalfSpace N hN) volume) :
    weightedSolutionIntegral (firstCoordHalfSpace N hN) p γ₁ v (affinePowerWeight
        (weightExp p q m₁ m₂) (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0) φ b_exp ^
        (1 - m₁ * m₂ / (p * q)) ≤
      (2 * b_exp) ^ (1 + m₁ / q) * (laplacianKernelNorm (firstCoordHalfSpace N hN)
          (conjugateExp1 p m₂) γ₁ (affinePowerWeight (weightExp p q m₁ m₂)
            (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0) φ + gradKernelNorm (firstCoordHalfSpace N hN)
          (conjugateExp1 p m₂) γ₁ (affinePowerWeight (weightExp p q m₁ m₂)
            (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0) φ) ^ (m₁ / q) *
        (laplacianKernelNorm (firstCoordHalfSpace N hN) (conjugateExp2 q m₁) γ₂
          (affinePowerWeight (weightExp p q m₁ m₂) (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0) φ +
        gradKernelNorm (firstCoordHalfSpace N hN) (conjugateExp2 q m₁) γ₂
          (affinePowerWeight (weightExp p q m₁ m₂) (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0) φ) ∧
      weightedSolutionIntegral (firstCoordHalfSpace N hN) q γ₂ u (affinePowerWeight
        (weightExp p q m₁ m₂) (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0) φ b_exp ^
        (1 - m₁ * m₂ / (p * q)) ≤
      (2 * b_exp) ^ (1 + m₂ / p) * (laplacianKernelNorm (firstCoordHalfSpace N hN)
          (conjugateExp1 p m₂) γ₁ (affinePowerWeight (weightExp p q m₁ m₂)
            (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0) φ + gradKernelNorm (firstCoordHalfSpace N hN)
          (conjugateExp1 p m₂) γ₁ (affinePowerWeight (weightExp p q m₁ m₂)
            (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0) φ) *
        (laplacianKernelNorm (firstCoordHalfSpace N hN) (conjugateExp2 q m₁) γ₂
          (affinePowerWeight (weightExp p q m₁ m₂) (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0) φ +
        gradKernelNorm (firstCoordHalfSpace N hN) (conjugateExp2 q m₁) γ₂
          (affinePowerWeight (weightExp p q m₁ m₂) (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0) φ) ^
          (m₂ / p) := by
  have hα : 1 ≤ weightExp p q m₁ m₂ := (one_lt_weightExp hm₁ hm₂ hp hq).le
  rw [← affineHalfSpace_firstCoord_eq N hN] at hsol hu_nonneg hv_nonneg hψ hK₁ hL₁ hK₂ hL₂ ⊢
  exact aPriori_affineHalfSpace (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 0
    (weightExp p q m₁ m₂) hα hsol hm₁ hq hm₂ hp hb hu_nonneg hv_nonneg
    hφ hφ_nonneg hφ_le_one hψ hK₁ hL₁ hK₂ hL₂

/-- Specialized decoupled a priori bounds (`\eqref{2-6}`) on the vertical half-space
$\Omega_3 = \{\tau > 0\}$ with weight $f_3(\eta) = \tau^\alpha$. -/
theorem aPriori_verticalHalfSpace
    {u v φ : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b_exp : ℝ}
    (hsol : IsWeakSolution (verticalHalfSpace N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hb : max (conjugateExp1 p m₂) (conjugateExp2 q m₁) + 3 ≤ b_exp)
    (hu_nonneg : ∀ η ∈ verticalHalfSpace N, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ verticalHalfSpace N, 0 ≤ v η)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) (hφ_le_one : ∀ η, φ η ≤ 1)
    (hψ : IsAdmissibleTest (verticalHalfSpace N)
      (fun η ↦ affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0 η * φ η ^ b_exp))
    (hK₁ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
      affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0 η *
      |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp1 p m₂) (verticalHalfSpace N) volume)
    (hL₁ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
      affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0 η ^ (1 - conjugateExp1 p m₂) *
      horizGradNorm (affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0) η ^ conjugateExp1 p m₂ *
      horizGradNorm φ η ^ conjugateExp1 p m₂) (verticalHalfSpace N) volume)
    (hK₂ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
      affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0 η *
      |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp2 q m₁) (verticalHalfSpace N) volume)
    (hL₂ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
      affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0 η ^ (1 - conjugateExp2 q m₁) *
      horizGradNorm (affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0) η ^ conjugateExp2 q m₁ *
      horizGradNorm φ η ^ conjugateExp2 q m₁) (verticalHalfSpace N) volume) :
    weightedSolutionIntegral (verticalHalfSpace N) p γ₁ v
        (affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0) φ b_exp ^ (1 - m₁ * m₂ / (p * q)) ≤
      (2 * b_exp) ^ (1 + m₁ / q) * (laplacianKernelNorm (verticalHalfSpace N)
          (conjugateExp1 p m₂) γ₁ (affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0) φ +
        gradKernelNorm (verticalHalfSpace N) (conjugateExp1 p m₂) γ₁
          (affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0) φ) ^ (m₁ / q) *
        (laplacianKernelNorm (verticalHalfSpace N) (conjugateExp2 q m₁) γ₂
          (affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0) φ + gradKernelNorm
          (verticalHalfSpace N) (conjugateExp2 q m₁) γ₂
          (affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0) φ) ∧
      weightedSolutionIntegral (verticalHalfSpace N) q γ₂ u
        (affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0) φ b_exp ^ (1 - m₁ * m₂ / (p * q)) ≤
      (2 * b_exp) ^ (1 + m₂ / p) * (laplacianKernelNorm (verticalHalfSpace N)
          (conjugateExp1 p m₂) γ₁ (affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0) φ +
        gradKernelNorm (verticalHalfSpace N) (conjugateExp1 p m₂) γ₁
          (affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0) φ) *
        (laplacianKernelNorm (verticalHalfSpace N) (conjugateExp2 q m₁) γ₂
          (affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0) φ + gradKernelNorm
          (verticalHalfSpace N) (conjugateExp2 q m₁) γ₂
          (affinePowerWeight (weightExp p q m₁ m₂) 0 0 1 0) φ) ^ (m₂ / p) := by
  have hα : 1 ≤ weightExp p q m₁ m₂ := (one_lt_weightExp hm₁ hm₂ hp hq).le
  rw [← affineHalfSpace_vertical_eq N] at hsol hu_nonneg hv_nonneg hψ hK₁ hL₁ hK₂ hL₂ ⊢
  exact aPriori_affineHalfSpace 0 0 1 0 (weightExp p q m₁ m₂) hα hsol hm₁ hq hm₂ hp hb
    hu_nonneg hv_nonneg hφ hφ_nonneg hφ_le_one hψ hK₁ hL₁ hK₂ hL₂

private theorem liouville_affineHalfSpace_sigmaI
    (a b : EuclideanSpace ℝ (Fin N)) (c d m : ℝ) (habc : (a, b, c) ≠ (0, 0, 0))
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (affineHalfSpace a b c d) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hKL₁ : ∃ C₁ > 0, ∀ {R : ℝ}, 1 ≤ R →
      laplacianKernelNorm (affineHalfSpace a b c d) (conjugateExp1 p m₂) γ₁
        (affinePowerWeight (weightExp p q m₁ m₂) a b c d) (quarticCutoff R) +
      gradKernelNorm (affineHalfSpace a b c d) (conjugateExp1 p m₂) γ₁
        (affinePowerWeight (weightExp p q m₁ m₂) a b c d) (quarticCutoff R) ≤
        C₁ * R ^ (((1 - conjugateExp1 p m₂) * γ₁ +
          m * weightExp p q m₁ m₂ + homDim N) / conjugateExp1 p m₂ - 2))
    (hKL₂ : ∃ C₂ > 0, ∀ {R : ℝ}, 1 ≤ R →
      laplacianKernelNorm (affineHalfSpace a b c d) (conjugateExp2 q m₁) γ₂
        (affinePowerWeight (weightExp p q m₁ m₂) a b c d) (quarticCutoff R) +
      gradKernelNorm (affineHalfSpace a b c d) (conjugateExp2 q m₁) γ₂
        (affinePowerWeight (weightExp p q m₁ m₂) a b c d) (quarticCutoff R) ≤
        C₂ * R ^ (((1 - conjugateExp2 q m₁) * γ₂ +
          m * weightExp p q m₁ m₂ + homDim N) / conjugateExp2 q m₁ - 2))
    (hsigma : sigmaI1 (m * weightExp p q m₁ m₂ + homDim N) p q m₁ m₂ γ₁ γ₂ ≤ 0)
    (hu_nonneg : ∀ η ∈ affineHalfSpace a b c d, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ affineHalfSpace a b c d, 0 ≤ v η) :
    u =ᵐ[volume.restrict (affineHalfSpace a b c d)] 0 ∧
      v =ᵐ[volume.restrict (affineHalfSpace a b c d)] 0 := by
  let Ω := affineHalfSpace a b c d
  let α := weightExp p q m₁ m₂
  let f := affinePowerWeight α a b c d
  let lam1 := conjugateExp1 p m₂
  let lam2 := conjugateExp2 q m₁
  have hΩ_open : IsOpen Ω := isOpen_affineHalfSpace a b c d
  have hΩ_meas : MeasurableSet Ω := hΩ_open.measurableSet
  have hα_gt1 : 1 < α := one_lt_weightExp hm₁ hm₂ hp hq
  have hα1 : 1 ≤ α := hα_gt1.le
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt1
  have hlam1_pos : 0 < lam1 := by linarith [one_lt_conjugateExp1 hm₂ hp]
  have hlam2_pos : 0 < lam2 := by linarith [one_lt_conjugateExp2 hm₁ hq]
  have hlam1_le_α : lam1 ≤ α := conjugateExp1_le_weightExp p q m₁ m₂
  have hlam2_le_α : lam2 ≤ α := conjugateExp2_le_weightExp p q m₁ m₂
  have hf_pos : ∀ η ∈ Ω, 0 < f η := by
    intro η hη
    have hw : 0 < affineWeight a b c d η := hη
    dsimp only [f]; rw [affinePowerWeight_def, max_eq_left hw.le]
    exact Real.rpow_pos_of_pos hw α
  have hf_nn : ∀ η ∈ Ω, 0 ≤ f η := fun η hη ↦ (hf_pos η hη).le
  have hf_cont : Continuous f := continuous_affinePowerWeight hα_pos.le a b c d
  have hkn_cont : Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) := by
    rw [show (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) = fun η ↦ dist η 1 from
      funext fun η ↦ (HeisenbergGroupN.dist_one_right η).symm]
    exact Continuous.dist continuous_id continuous_const
  let b_exp : ℝ := max lam1 lam2 + 3
  have hb : max lam1 lam2 + 3 ≤ b_exp := le_rfl
  have hb3 : 3 ≤ b_exp := by dsimp only [b_exp]; linarith [le_max_left lam1 lam2]
  have hb_pos : 0 < b_exp := by linarith
  obtain ⟨CK1, hCK1_pos, hCK1⟩ := hKL₁
  obtain ⟨CK2, hCK2_pos, hCK2⟩ := hKL₂
  let R : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  have hR_ge1 : ∀ n, 1 ≤ R n := fun _ ↦ one_le_pow₀ one_le_two
  have hR_pos : ∀ n, 0 < R n := fun _ ↦ pow_pos zero_lt_two _
  let φ_seq : ℕ → HeisenbergGroupN N → ℝ := fun n ↦ quarticCutoff (R n)
  let S : ℕ → Set (HeisenbergGroupN N) :=
    fun n ↦ {η | R n ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * R n}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    ((isClosed_le (continuous_const : Continuous fun _ : HeisenbergGroupN N ↦ R n) hkn_cont).inter
      (isClosed_le hkn_cont
        (continuous_const : Continuous fun _ : HeisenbergGroupN N ↦ 2 * R n))).measurableSet
  have hψ_adm : ∀ n, IsAdmissibleTest Ω (fun η ↦ f η * φ_seq n η ^ b_exp) := fun n ↦
    isAdmissibleTest_affinePowerWeight_mul_rpow hα_gt1 habc (contDiff_quarticCutoff (R n))
      (quarticCutoff_nonneg (R n)) (hasCompactSupport_quarticCutoff (hR_pos n)) hb3
  have hK₁_int : ∀ n, IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - lam1) * γ₁) * f η *
        |HeisenbergGroupN.subLaplacian (φ_seq n) η| ^ lam1)
      Ω volume := fun n ↦
    integrableOn_LaplacianKernel_of_compactSupport_outside_ball (f := f) hΩ_meas hf_cont
      (contDiff_quarticCutoff (R n)) (hasCompactSupport_quarticCutoff (hR_pos n))
      (hR_pos n) hlam1_pos
      (fun η hη ↦ quarticCutoff_eq_one_of_mem_closedBall (hR_pos n)
        (Metric.mem_closedBall.mpr hη.le))
      γ₁
  have hK₂_int : ∀ n, IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - lam2) * γ₂) * f η *
        |HeisenbergGroupN.subLaplacian (φ_seq n) η| ^ lam2)
      Ω volume := fun n ↦
    integrableOn_LaplacianKernel_of_compactSupport_outside_ball (f := f) hΩ_meas hf_cont
      (contDiff_quarticCutoff (R n)) (hasCompactSupport_quarticCutoff (hR_pos n))
      (hR_pos n) hlam2_pos
      (fun η hη ↦ quarticCutoff_eq_one_of_mem_closedBall (hR_pos n)
        (Metric.mem_closedBall.mpr hη.le))
      γ₂
  have hL₁_int : ∀ n, IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - lam1) * γ₁) *
        f η ^ (1 - lam1) * horizGradNorm f η ^ lam1 * horizGradNorm (φ_seq n) η ^ lam1)
      Ω volume := fun n ↦
    integrableOn_affineGradKernel_of_compactSupport_outside_ball a b c d hlam1_pos hlam1_le_α
      (contDiff_quarticCutoff (R n)) (hasCompactSupport_quarticCutoff (hR_pos n)) (hR_pos n)
      (fun η hη ↦ quarticCutoff_eq_one_of_mem_closedBall (hR_pos n)
        (Metric.mem_closedBall.mpr hη.le))
      γ₁
  have hL₂_int : ∀ n, IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - lam2) * γ₂) *
        f η ^ (1 - lam2) * horizGradNorm f η ^ lam2 * horizGradNorm (φ_seq n) η ^ lam2)
      Ω volume := fun n ↦
    integrableOn_affineGradKernel_of_compactSupport_outside_ball a b c d hlam2_pos hlam2_le_α
      (contDiff_quarticCutoff (R n)) (hasCompactSupport_quarticCutoff (hR_pos n)) (hR_pos n)
      (fun η hη ↦ quarticCutoff_eq_one_of_mem_closedBall (hR_pos n)
        (Metric.mem_closedBall.mpr hη.le))
      γ₂
  -- Uniform bound on I(φ_n) for all n
  let C_unif : ℝ :=
    ((2 * b_exp) ^ (1 + m₁ / q) * CK1 ^ (m₁ / q) * CK2) ^ (1 / (1 - m₁ * m₂ / (p * q)))
  have h_sub_pos : 0 < 1 - m₁ * m₂ / (p * q) := one_sub_mul_div_pos hm₁ hm₂ hp hq
  have hI_unif : ∀ n,
      weightedSolutionIntegral Ω p γ₁ v f (φ_seq n) b_exp ≤ C_unif := by
    intro n
    have hap := aPriori_affineHalfSpace a b c d α hα1 hsol hm₁ hq hm₂ hp hb
      hu_nonneg hv_nonneg (contDiff_quarticCutoff (R n))
      (quarticCutoff_nonneg (R n)) (quarticCutoff_le_one (R n))
      (hψ_adm n) (hK₁_int n) (hL₁_int n) (hK₂_int n) (hL₂_int n)
    have hKL₁_n := hCK1 (hR_ge1 n)
    have hKL₂_n := hCK2 (hR_ge1 n)
    have hpow1 := Real.rpow_le_rpow
      (add_nonneg (laplacianKernelNorm_nonneg hΩ_meas lam1 γ₁ hf_nn (φ_seq n))
        (gradKernelNorm_nonneg hΩ_meas lam1 γ₁ hf_nn (φ_seq n)))
      hKL₁_n (div_pos hm₁ (hm₁.trans hq)).le
    rw [Real.mul_rpow hCK1_pos.le (Real.rpow_nonneg (hR_pos n).le _),
      ← Real.rpow_mul (hR_pos n).le] at hpow1
    have hprod : (2 * b_exp) ^ (1 + m₁ / q) *
        (laplacianKernelNorm Ω lam1 γ₁ f (φ_seq n) +
          gradKernelNorm Ω lam1 γ₁ f (φ_seq n)) ^ (m₁ / q) *
        (laplacianKernelNorm Ω lam2 γ₂ f (φ_seq n) +
          gradKernelNorm Ω lam2 γ₂ f (φ_seq n)) ≤
        ((2 * b_exp) ^ (1 + m₁ / q) * CK1 ^ (m₁ / q) * CK2) *
          R n ^ sigmaI1 (m * α + homDim N) p q m₁ m₂ γ₁ γ₂ := by
      calc (2 * b_exp) ^ (1 + m₁ / q) *
              (laplacianKernelNorm Ω lam1 γ₁ f (φ_seq n) +
                gradKernelNorm Ω lam1 γ₁ f (φ_seq n)) ^ (m₁ / q) *
              (laplacianKernelNorm Ω lam2 γ₂ f (φ_seq n) +
                gradKernelNorm Ω lam2 γ₂ f (φ_seq n))
          ≤ (2 * b_exp) ^ (1 + m₁ / q) *
              (CK1 ^ (m₁ / q) * R n ^
                ((((1 - lam1) * γ₁ + m * α + homDim N) / lam1 - 2) * (m₁ / q))) *
              (CK2 * R n ^ (((1 - lam2) * γ₂ + m * α + homDim N) / lam2 - 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hKL₂_n
              (add_nonneg (laplacianKernelNorm_nonneg hΩ_meas lam2 γ₂ hf_nn _)
                (gradKernelNorm_nonneg hΩ_meas lam2 γ₂ hf_nn _))
              (by positivity)
        _ = ((2 * b_exp) ^ (1 + m₁ / q) * CK1 ^ (m₁ / q) * CK2) *
              (R n ^ ((((1 - lam1) * γ₁ + m * α + homDim N) / lam1 - 2) * (m₁ / q)) *
                R n ^ (((1 - lam2) * γ₂ + m * α + homDim N) / lam2 - 2)) := by ring
        _ = ((2 * b_exp) ^ (1 + m₁ / q) * CK1 ^ (m₁ / q) * CK2) *
              R n ^ sigmaI1 (m * α + homDim N) p q m₁ m₂ γ₁ γ₂ := by
            rw [← Real.rpow_add (hR_pos n),
              show lam1 = conjugateExp1 p m₂ from rfl, show lam2 = conjugateExp2 q m₁ from rfl,
              mul_comm _ (m₁ / q),
              add_assoc ((1 - conjugateExp1 p m₂) * γ₁) (m * α) (homDim N),
              add_assoc ((1 - conjugateExp2 q m₁) * γ₂) (m * α) (homDim N),
              scalingExponent_I1 (Q := m * α + homDim N) (γ₁ := γ₁) (γ₂ := γ₂) hm₁ hm₂ hp hq]
    have hR_sig : R n ^ sigmaI1 (m * α + homDim N) p q m₁ m₂ γ₁ γ₂ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hR_ge1 n) hsigma
    have hI_pow := hap.1.trans (hprod.trans (mul_le_of_le_one_right (by positivity) hR_sig))
    have hI_nn : 0 ≤ weightedSolutionIntegral Ω p γ₁ v f (φ_seq n) b_exp :=
      weightedSolutionIntegral_nonneg hΩ_meas p γ₁ v hf_nn
        (fun η _ ↦ quarticCutoff_nonneg (R n) η) b_exp
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hI_pow
      (one_div_nonneg.mpr h_sub_pos.le)
    rwa [← Real.rpow_mul hI_nn, mul_one_div_cancel h_sub_pos.ne', Real.rpow_one] at hrpow
  -- Exhaustion E_n = Ω ∩ B_H(1, 2^n) and integrability of W_v on Ω
  let E : ℕ → Set (HeisenbergGroupN N) := fun n ↦ Ω ∩ wholeBallExhaustion N n
  have hE_meas : ∀ n, MeasurableSet (E n) :=
    fun n ↦ hΩ_meas.inter (measurableSet_wholeBallExhaustion N n)
  have hE_sub : ∀ n, E n ⊆ Ω := fun _ ↦ Set.inter_subset_left
  have hE_mono : Monotone E :=
    fun _ _ hmn ↦ Set.inter_subset_inter_right Ω (monotone_wholeBallExhaustion N hmn)
  have hE_cov : ∀ η ∈ Ω, ∃ n, η ∈ E n := fun η hη ↦
    let ⟨n, hn⟩ := cov_wholeBallExhaustion η
    ⟨n, hη, hn⟩
  let W_v : HeisenbergGroupN N → ℝ := fun η ↦
    HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * f η
  have hWv_nn : ∀ η ∈ Ω, 0 ≤ W_v η := fun η hη ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) (hf_nn η hη)
  have hWv_meas : AEStronglyMeasurable W_v (volume.restrict Ω) := by
    have h1 : AEStronglyMeasurable (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ γ₁) (volume.restrict Ω) :=
      (hkn_cont.measurable.pow_const γ₁).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun η : HeisenbergGroupN N ↦ |v η| ^ p)
        (volume.restrict Ω) :=
      (hsol.v_mem.1.norm.aemeasurable.pow_const p).aestronglyMeasurable
    exact (h1.mul h2).mul hf_cont.measurable.aestronglyMeasurable
  have hWv_int : IntegrableOn W_v Ω volume := by
    refine integrableOn_of_monotone_exhaustion (C := C_unif) hΩ_meas hWv_nn hWv_meas
      hE_meas hE_sub hE_mono hE_cov
      (fun n ↦ integrableOn_weighted_v_of_cutoff_eq_one (hE_meas n) (hE_sub n) hsol (hψ_adm n)
        (fun η hη ↦ quarticCutoff_eq_one_of_mem_closedBall (hR_pos n) hη.2))
      zero_lt_one (fun n ↦ ?_)
    rw [one_mul]
    have h_int_all : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * f η * φ_seq n η ^ b_exp)
        Ω volume := by
      simpa only [mul_assoc] using hsol.integrableOn_v _ (hψ_adm n)
    have h_eq_En : ∫ η in E n, W_v η =
        ∫ η in E n,
          HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * f η * φ_seq n η ^ b_exp := by
      refine setIntegral_congr_fun (hE_meas n) fun η hη ↦ ?_
      have h1 : φ_seq n η = 1 := quarticCutoff_eq_one_of_mem_closedBall (hR_pos n) hη.2
      simp [W_v, h1, Real.one_rpow]
    rw [h_eq_En]
    exact (setIntegral_mono_set h_int_all
      ((ae_restrict_mem hΩ_meas).mono fun η hη ↦
        mul_nonneg (hWv_nn η hη) (Real.rpow_nonneg (quarticCutoff_nonneg _ _) _))
      (Eventually.of_forall (hE_sub n))).trans (by
        rw [← weightedSolutionIntegral_def]; exact hI_unif n)
  -- Annulus integral tends to 0 by DCT
  have hS_esc : ∀ η ∈ Ω, ∀ᶠ n in atTop, η ∉ S n := by
    intro η _
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (HeisenbergGroupN.koranyiNorm η)
    refine (eventually_gt_atTop n₀).mono fun n hn hηS ↦ ?_
    have h2n : (n : ℝ) < R n := by
      dsimp only [R]; exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hlt : (n₀ : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn
    linarith [hηS.1]
  have h_ann_lim := tendsto_annulus_integral_zero hΩ_meas hWv_nn hWv_int hS_meas hS_esc
  -- Coupled annulus refinement shows I(φ_n) → 0
  let C_coup : ℝ := (2 * b_exp) ^ (1 + m₁ / q) * CK1 ^ (m₁ / q) * CK2
  have hI_coup_le : ∀ n,
      weightedSolutionIntegral Ω p γ₁ v f (φ_seq n) b_exp ≤
        C_coup * (∫ η in Ω ∩ S n, W_v η) ^ (m₁ * m₂ / (p * q)) := by
    intro n
    have hI_c := aPriori_coupled_component_I hΩ_open (hS_meas n)
      hsol hm₁ hq hb hu_nonneg (fun _ hη ↦ contDiffAt_affinePowerWeight_of_mem a b c d hη)
      hf_pos (fun _ hη ↦ subLaplacian_affinePowerWeight_nonneg hα1 a b c d hη)
      (contDiff_quarticCutoff (R n)) (quarticCutoff_nonneg (R n)) (quarticCutoff_le_one (R n))
      (hψ_adm n)
      (fun η _ hg ↦ by
        by_contra hnot
        have hg0 : horizGradNorm (φ_seq n) η = 0 :=
          horizGradNorm_quarticCutoff_eq_zero_of_notMem_annulus (hR_pos n) hnot
        exact hg (by simp [φ_seq, hg0]))
      (fun η _ hl ↦ by
        by_contra hnot
        exact hl (subLaplacian_quarticCutoff_eq_zero_of_notMem_annulus (hR_pos n) hnot))
      (hK₂_int n) (hL₂_int n)
    have hJ_c := aPriori_coupled_component_J hΩ_open (hS_meas n)
      hsol hm₂ hp hb hv_nonneg (fun _ hη ↦ contDiffAt_affinePowerWeight_of_mem a b c d hη)
      hf_pos (fun _ hη ↦ subLaplacian_affinePowerWeight_nonneg hα1 a b c d hη)
      (contDiff_quarticCutoff (R n)) (quarticCutoff_nonneg (R n)) (quarticCutoff_le_one (R n))
      (hψ_adm n)
      (fun η _ hg ↦ by
        by_contra hnot
        have hg0 : horizGradNorm (φ_seq n) η = 0 :=
          horizGradNorm_quarticCutoff_eq_zero_of_notMem_annulus (hR_pos n) hnot
        exact hg (by simp [φ_seq, hg0]))
      (fun η _ hl ↦ by
        by_contra hnot
        exact hl (subLaplacian_quarticCutoff_eq_zero_of_notMem_annulus (hR_pos n) hnot))
      (hK₁_int n) (hL₁_int n)
    have hKL₁_n := hCK1 (hR_ge1 n)
    have hKL₂_n := hCK2 (hR_ge1 n)
    let I_Sn := weightedSolutionIntegral (Ω ∩ S n) p γ₁ v f (φ_seq n) b_exp
    have hISn_nn : 0 ≤ I_Sn :=
      weightedSolutionIntegral_nonneg (hΩ_meas.inter (hS_meas n)) p γ₁ v
        (fun η hη ↦ hf_nn η hη.1) (fun η _ ↦ quarticCutoff_nonneg (R n) η) b_exp
    have hISn_le_W : I_Sn ≤ ∫ η in Ω ∩ S n, W_v η := by
      dsimp only [I_Sn]; rw [weightedSolutionIntegral_def]
      have h_int_all : IntegrableOn
          (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * f η * φ_seq n η ^ b_exp)
          Ω volume := by
        simpa only [mul_assoc] using hsol.integrableOn_v _ (hψ_adm n)
      refine setIntegral_mono_on_ae (h_int_all.mono_set Set.inter_subset_left)
        (hWv_int.mono_set Set.inter_subset_left) (hΩ_meas.inter (hS_meas n))
        (ae_of_all _ fun η hη ↦ ?_)
      have hpow1 : φ_seq n η ^ b_exp ≤ 1 :=
        Real.rpow_le_one (quarticCutoff_nonneg (R n) η) (quarticCutoff_le_one (R n) η) hb_pos.le
      exact mul_le_of_le_one_right (hWv_nn η hη.1) hpow1
    have hJ_pow := Real.rpow_le_rpow
      (weightedSolutionIntegral_nonneg hΩ_meas q γ₂ u hf_nn
        (fun η _ ↦ quarticCutoff_nonneg (R n) η) b_exp)
      hJ_c (div_pos hm₁ (hm₁.trans hq)).le
    rw [Real.mul_rpow (by positivity)
        (add_nonneg (laplacianKernelNorm_nonneg hΩ_meas lam1 γ₁ hf_nn _)
          (gradKernelNorm_nonneg hΩ_meas lam1 γ₁ hf_nn _)),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hISn_nn _),
      ← Real.rpow_mul hISn_nn] at hJ_pow
    have hKL₁_pow := Real.rpow_le_rpow
      (add_nonneg (laplacianKernelNorm_nonneg hΩ_meas lam1 γ₁ hf_nn _)
        (gradKernelNorm_nonneg hΩ_meas lam1 γ₁ hf_nn _))
      hKL₁_n (div_pos hm₁ (hm₁.trans hq)).le
    rw [Real.mul_rpow hCK1_pos.le (Real.rpow_nonneg (hR_pos n).le _),
      ← Real.rpow_mul (hR_pos n).le] at hKL₁_pow
    have hJ_Sn_le : weightedSolutionIntegral (Ω ∩ S n) q γ₂ u f (φ_seq n) b_exp ≤
        weightedSolutionIntegral Ω q γ₂ u f (φ_seq n) b_exp := by
      rw [weightedSolutionIntegral_def, weightedSolutionIntegral_def]
      refine setIntegral_mono_set
        (by simpa only [mul_assoc] using hsol.integrableOn_u _ (hψ_adm n))
        ((ae_restrict_mem hΩ_meas).mono fun η hη ↦ mul_nonneg (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
          (Real.rpow_nonneg (abs_nonneg _) _)) (hf_nn η hη))
          (Real.rpow_nonneg (quarticCutoff_nonneg (R n) η) _))
        (Eventually.of_forall Set.inter_subset_left)
    have hJ_Sn_pow := Real.rpow_le_rpow
      (weightedSolutionIntegral_nonneg (hΩ_meas.inter (hS_meas n)) q γ₂ u
        (fun η hη ↦ hf_nn η hη.1) (fun η _ ↦ quarticCutoff_nonneg (R n) η) b_exp)
      hJ_Sn_le (div_pos hm₁ (hm₁.trans hq)).le
    have hISn_pow := Real.rpow_le_rpow hISn_nn hISn_le_W
      (div_pos (mul_pos hm₁ hm₂) (mul_pos (hm₂.trans hp) (hm₁.trans hq))).le
    have hR_sig : R n ^ sigmaI1 (m * α + homDim N) p q m₁ m₂ γ₁ γ₂ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (hR_ge1 n) hsigma
    calc weightedSolutionIntegral Ω p γ₁ v f (φ_seq n) b_exp
        ≤ 2 * b_exp * weightedSolutionIntegral Ω q γ₂ u f (φ_seq n) b_exp ^ (m₁ / q) *
            (laplacianKernelNorm Ω lam2 γ₂ f (φ_seq n) +
              gradKernelNorm Ω lam2 γ₂ f (φ_seq n)) :=
          hI_c.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hJ_Sn_pow (mul_nonneg zero_le_two hb_pos.le))
            (add_nonneg (laplacianKernelNorm_nonneg hΩ_meas lam2 γ₂ hf_nn _)
              (gradKernelNorm_nonneg hΩ_meas lam2 γ₂ hf_nn _)))
      _ ≤ 2 * b_exp * ((2 * b_exp) ^ (m₁ / q) * I_Sn ^ (m₂ / p * (m₁ / q)) *
            (laplacianKernelNorm Ω lam1 γ₁ f (φ_seq n) +
              gradKernelNorm Ω lam1 γ₁ f (φ_seq n)) ^ (m₁ / q)) *
            (CK2 * R n ^ (((1 - lam2) * γ₂ + m * α + homDim N) / lam2 - 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJ_pow (mul_nonneg zero_le_two hb_pos.le)) hKL₂_n
            (add_nonneg (laplacianKernelNorm_nonneg hΩ_meas lam2 γ₂ hf_nn _)
              (gradKernelNorm_nonneg hΩ_meas lam2 γ₂ hf_nn _))
            (mul_nonneg (mul_nonneg zero_le_two hb_pos.le)
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hb_pos.le) _)
                (Real.rpow_nonneg hISn_nn _))
                (Real.rpow_nonneg (add_nonneg
                  (laplacianKernelNorm_nonneg hΩ_meas lam1 γ₁ hf_nn _)
                  (gradKernelNorm_nonneg hΩ_meas lam1 γ₁ hf_nn _)) _)))
      _ ≤ 2 * b_exp * ((2 * b_exp) ^ (m₁ / q) * I_Sn ^ (m₂ / p * (m₁ / q)) *
            (CK1 ^ (m₁ / q) * R n ^
              ((((1 - lam1) * γ₁ + m * α + homDim N) / lam1 - 2) * (m₁ / q)))) *
            (CK2 * R n ^ (((1 - lam2) * γ₂ + m * α + homDim N) / lam2 - 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
            (mul_nonneg zero_le_two hb_pos.le)) (by positivity)
          exact mul_le_mul_of_nonneg_left hKL₁_pow (mul_nonneg
            (Real.rpow_nonneg (mul_nonneg zero_le_two hb_pos.le) _) (Real.rpow_nonneg hISn_nn _))
      _ = C_coup * I_Sn ^ (m₁ * m₂ / (p * q)) *
            R n ^ sigmaI1 (m * α + homDim N) p q m₁ m₂ γ₁ γ₂ := by
          have hexp_m : m₂ / p * (m₁ / q) = m₁ * m₂ / (p * q) := by ring
          rw [hexp_m]
          dsimp only [C_coup]
          calc 2 * b_exp * ((2 * b_exp) ^ (m₁ / q) * I_Sn ^ (m₁ * m₂ / (p * q)) *
                  (CK1 ^ (m₁ / q) * R n ^
                    ((((1 - lam1) * γ₁ + m * α + homDim N) / lam1 - 2) * (m₁ / q)))) *
                  (CK2 * R n ^ (((1 - lam2) * γ₂ + m * α + homDim N) / lam2 - 2))
              = ((2 * b_exp) * (2 * b_exp) ^ (m₁ / q)) * CK1 ^ (m₁ / q) * CK2 *
                  I_Sn ^ (m₁ * m₂ / (p * q)) *
                  (R n ^ ((((1 - lam1) * γ₁ + m * α + homDim N) / lam1 - 2) * (m₁ / q)) *
                    R n ^ (((1 - lam2) * γ₂ + m * α + homDim N) / lam2 - 2)) := by ring
            _ = (2 * b_exp) ^ (1 + m₁ / q) * CK1 ^ (m₁ / q) * CK2 *
                  I_Sn ^ (m₁ * m₂ / (p * q)) *
                  R n ^ sigmaI1 (m * α + homDim N) p q m₁ m₂ γ₁ γ₂ := by
                rw [Real.rpow_add (mul_pos zero_lt_two hb_pos), Real.rpow_one,
                  ← Real.rpow_add (hR_pos n),
                  show lam1 = conjugateExp1 p m₂ from rfl, show lam2 = conjugateExp2 q m₁ from rfl,
                  mul_comm _ (m₁ / q),
                  add_assoc ((1 - conjugateExp1 p m₂) * γ₁) (m * α) (homDim N),
                  add_assoc ((1 - conjugateExp2 q m₁) * γ₂) (m * α) (homDim N),
                  scalingExponent_I1 (Q := m * α + homDim N) (γ₁ := γ₁) (γ₂ := γ₂) hm₁ hm₂ hp hq]
      _ ≤ C_coup * I_Sn ^ (m₁ * m₂ / (p * q)) :=
          mul_le_of_le_one_right (by positivity) hR_sig
      _ ≤ C_coup * (∫ η in Ω ∩ S n, W_v η) ^ (m₁ * m₂ / (p * q)) :=
          mul_le_mul_of_nonneg_left hISn_pow (by positivity)
  have h_rhs_tendsto : Tendsto
      (fun n ↦ C_coup * (∫ η in Ω ∩ S n, W_v η) ^ (m₁ * m₂ / (p * q)))
      atTop (𝓝 0) := by
    have hp_pos : 0 < m₁ * m₂ / (p * q) :=
      div_pos (mul_pos hm₁ hm₂) (mul_pos (hm₂.trans hp) (hm₁.trans hq))
    have h0 : (0 : ℝ) = C_coup * (0 : ℝ) ^ (m₁ * m₂ / (p * q)) := by
      rw [Real.zero_rpow hp_pos.ne', mul_zero]
    rw [h0]
    exact (h_ann_lim.rpow_const (Or.inr hp_pos.le)).const_mul C_coup
  have hI_tendsto : Tendsto
      (fun n ↦ weightedSolutionIntegral Ω p γ₁ v f (φ_seq n) b_exp) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs_tendsto
      (fun n ↦ weightedSolutionIntegral_nonneg hΩ_meas p γ₁ v hf_nn
        (fun η _ ↦ quarticCutoff_nonneg (R n) η) b_exp)
      hI_coup_le
  have hWv_lim := tendsto_setIntegral_exhaustion hΩ_meas hWv_nn hWv_int
    hE_meas hE_sub hE_mono hE_cov
  have hEn_le_I : ∀ n, ∫ η in E n, W_v η ≤
      weightedSolutionIntegral Ω p γ₁ v f (φ_seq n) b_exp := by
    intro n
    rw [weightedSolutionIntegral_def]
    have h_int_all : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * f η * φ_seq n η ^ b_exp)
        Ω volume := by
      simpa only [mul_assoc] using hsol.integrableOn_v _ (hψ_adm n)
    have h_eq_En : ∫ η in E n, W_v η =
        ∫ η in E n,
          HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * f η * φ_seq n η ^ b_exp := by
      refine setIntegral_congr_fun (hE_meas n) fun η hη ↦ ?_
      have h1 : φ_seq n η = 1 := quarticCutoff_eq_one_of_mem_closedBall (hR_pos n) hη.2
      simp [W_v, h1, Real.one_rpow]
    rw [h_eq_En]
    exact setIntegral_mono_set h_int_all
      ((ae_restrict_mem hΩ_meas).mono fun η hη ↦
        mul_nonneg (hWv_nn η hη) (Real.rpow_nonneg (quarticCutoff_nonneg _ _) _))
      (Eventually.of_forall (hE_sub n))
  have hWv_zero : ∫ η in Ω, W_v η = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto hWv_lim hI_tendsto (Eventually.of_forall hEn_le_I))
      (setIntegral_nonneg hΩ_meas hWv_nn)
  have hv_ae : v =ᵐ[volume.restrict Ω] 0 :=
    ae_eq_zero_of_weighted_integral_eq_zero hΩ_meas (hm₂.trans hp) hf_pos hWv_int hWv_zero
  -- Deduce u =ᵐ 0 via (es-5) (`aPriori_coupled_component_J`)
  have hJ_zero : ∀ n, weightedSolutionIntegral Ω q γ₂ u f (φ_seq n) b_exp = 0 := by
    intro n
    have hJ_le := aPriori_coupled_component_J hΩ_open MeasurableSet.univ
      hsol hm₂ hp hb hv_nonneg (fun _ hη ↦ contDiffAt_affinePowerWeight_of_mem a b c d hη)
      hf_pos (fun _ hη ↦ subLaplacian_affinePowerWeight_nonneg hα1 a b c d hη)
      (contDiff_quarticCutoff (R n)) (quarticCutoff_nonneg (R n)) (quarticCutoff_le_one (R n))
      (hψ_adm n) (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (hK₁_int n) (hL₁_int n)
    have hI_n_zero : weightedSolutionIntegral (Ω ∩ Set.univ) p γ₁ v f (φ_seq n) b_exp = 0 := by
      rw [weightedSolutionIntegral_def, Set.inter_univ]
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      refine ((ae_restrict_iff' hΩ_meas).mp hv_ae).mono fun η hη hmem ↦ ?_
      simp [hη hmem, Real.zero_rpow (hm₂.trans hp).ne']
    rw [hI_n_zero, Real.zero_rpow (div_pos hm₂ (hm₂.trans hp)).ne', mul_zero, zero_mul] at hJ_le
    exact le_antisymm hJ_le
      (weightedSolutionIntegral_nonneg hΩ_meas q γ₂ u hf_nn
        (fun η _ ↦ quarticCutoff_nonneg (R n) η) b_exp)
  let W_u : HeisenbergGroupN N → ℝ := fun η ↦
    HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * f η
  have hWu_nn : ∀ η ∈ Ω, 0 ≤ W_u η := fun η hη ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      (Real.rpow_nonneg (abs_nonneg _) _)) (hf_nn η hη)
  have hWu_meas : AEStronglyMeasurable W_u (volume.restrict Ω) := by
    have h1 : AEStronglyMeasurable (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ γ₂) (volume.restrict Ω) :=
      (hkn_cont.measurable.pow_const γ₂).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun η : HeisenbergGroupN N ↦ |u η| ^ q)
        (volume.restrict Ω) :=
      (hsol.u_mem.1.norm.aemeasurable.pow_const q).aestronglyMeasurable
    exact (h1.mul h2).mul hf_cont.measurable.aestronglyMeasurable
  have hEn_u_zero : ∀ n, ∫ η in E n, W_u η = 0 := by
    intro n
    have h_int_all : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * f η * φ_seq n η ^ b_exp)
        Ω volume := by
      simpa only [mul_assoc] using hsol.integrableOn_u _ (hψ_adm n)
    have h_eq_En : ∫ η in E n, W_u η =
        ∫ η in E n,
          HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * f η * φ_seq n η ^ b_exp := by
      refine setIntegral_congr_fun (hE_meas n) fun η hη ↦ ?_
      have h1 : φ_seq n η = 1 := quarticCutoff_eq_one_of_mem_closedBall (hR_pos n) hη.2
      simp [W_u, h1, Real.one_rpow]
    rw [h_eq_En]
    refine le_antisymm ?_
      (setIntegral_nonneg (hE_meas n) fun η hη ↦
        mul_nonneg (hWu_nn η (hE_sub n hη)) (Real.rpow_nonneg (quarticCutoff_nonneg _ _) _))
    exact (setIntegral_mono_set h_int_all
      ((ae_restrict_mem hΩ_meas).mono fun η hη ↦
        mul_nonneg (hWu_nn η hη) (Real.rpow_nonneg (quarticCutoff_nonneg _ _) _))
      (Eventually.of_forall (hE_sub n))).trans_eq (by
        rw [← weightedSolutionIntegral_def]; exact hJ_zero n)
  have hWu_int : IntegrableOn W_u Ω volume :=
    integrableOn_of_monotone_exhaustion hΩ_meas hWu_nn hWu_meas
      hE_meas hE_sub hE_mono hE_cov
      (fun n ↦ integrableOn_weighted_u_of_cutoff_eq_one (hE_meas n) (hE_sub n) hsol (hψ_adm n)
        (fun η hη ↦ quarticCutoff_eq_one_of_mem_closedBall (hR_pos n) hη.2))
      zero_lt_one (fun n ↦ by rw [one_mul, hEn_u_zero n])
  have hWu_lim := tendsto_setIntegral_exhaustion hΩ_meas hWu_nn hWu_int
    hE_meas hE_sub hE_mono hE_cov
  have hWu_zero : ∫ η in Ω, W_u η = 0 :=
    tendsto_nhds_unique (hWu_lim.congr fun n ↦ hEn_u_zero n) tendsto_const_nhds
  exact ⟨ae_eq_zero_of_weighted_integral_eq_zero hΩ_meas (hm₁.trans hq) hf_pos hWu_int hWu_zero,
    hv_ae⟩

/-! ### Theorem 1.2 and Remark 1.4 (Horizontal Half-Spaces) -/

/-- **Theorem 1.2 / Remark 1.4 (General horizontal half-spaces, Section 4)**: Let $p > m_2 > 0$,
$q > m_1 > 0$, and $Q \le \Lambda - \alpha$. Then the quasilinear elliptic system admits no
non-trivial non-negative weak solution $(u, v)$ on any horizontal half-space
$\{(x, y, \tau) \in \mathbf{H}_N : \langle a, x \rangle + \langle b, y \rangle + d > 0\}$. -/
theorem liouville_horizontalHalfSpace
    (a b : EuclideanSpace ℝ (Fin N)) (d : ℝ)
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (horizontalHalfSpace N a b d) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - weightExp p q m₁ m₂)
    (hu_nonneg : ∀ η ∈ horizontalHalfSpace N a b d, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ horizontalHalfSpace N a b d, 0 ≤ v η) :
    u =ᵐ[volume.restrict (horizontalHalfSpace N a b d)] 0 ∧
      v =ᵐ[volume.restrict (horizontalHalfSpace N a b d)] 0 := by
  have hdom : horizontalHalfSpace N a b d = affineHalfSpace a b 0 d := by
    ext η; simp [horizontalHalfSpace_def, affineHalfSpace_def, affineWeight_def]
  rw [hdom] at hsol hu_nonneg hv_nonneg ⊢
  by_cases habc : (a, b, (0 : ℝ)) = (0, 0, 0)
  · have ha0 : a = 0 := congrArg Prod.fst habc
    have hb0 : b = 0 := congrArg (fun p ↦ p.2.1) habc
    rcases le_or_gt d 0 with hd | hd
    · have hemp : affineHalfSpace a b 0 d = ∅ := by
        ext η; simp [affineHalfSpace_def, affineWeight_def, ha0, hb0]; linarith
      rw [hemp]; simp [Filter.EventuallyEq]
    · have huniv : affineHalfSpace a b 0 d = wholeDomain N := by
        ext η; simp [affineHalfSpace_def, affineWeight_def, wholeDomain_def, ha0, hb0, hd]
      rw [huniv] at hsol ⊢
      have hα_pos : 0 < weightExp p q m₁ m₂ := zero_lt_one.trans (one_lt_weightExp hm₁ hm₂ hp hq)
      exact liouville_wholeDomain hsol hm₁ hq hm₂ hp (by linarith)
  have hKL : ∀ {p' q' m₁' m₂' γ₁' : ℝ},
      0 < m₁' → m₁' < q' → 0 < m₂' → m₂' < p' →
      weightExp p' q' m₁' m₂' = weightExp p q m₁ m₂ →
      ∃ C > 0, ∀ {R : ℝ}, 1 ≤ R →
        laplacianKernelNorm (affineHalfSpace a b 0 d) (conjugateExp1 p' m₂') γ₁'
          (affinePowerWeight (weightExp p q m₁ m₂) a b 0 d) (quarticCutoff R) +
        gradKernelNorm (affineHalfSpace a b 0 d) (conjugateExp1 p' m₂') γ₁'
          (affinePowerWeight (weightExp p q m₁ m₂) a b 0 d) (quarticCutoff R) ≤
          C * R ^ (((1 - conjugateExp1 p' m₂') * γ₁' +
            1 * weightExp p q m₁ m₂ + homDim N) / conjugateExp1 p' m₂' - 2) := by
    intro p' q' m₁' m₂' γ₁' _ _ hm₂' hp' hα_eq
    have hα_pos : 0 < weightExp p q m₁ m₂ := zero_lt_one.trans (one_lt_weightExp hm₁ hm₂ hp hq)
    have hlam_pos : 0 < conjugateExp1 p' m₂' := by linarith [one_lt_conjugateExp1 hm₂' hp']
    have hlam_le : conjugateExp1 p' m₂' ≤ weightExp p q m₁ m₂ :=
      hα_eq ▸ conjugateExp1_le_weightExp p' q' m₁' m₂'
    obtain ⟨CK, hCK_pos, hCK⟩ := quarticCutoff_K2_le (N := N) a b d hα_pos hlam_pos γ₁'
    obtain ⟨CL, hCL_pos, hCL⟩ := quarticCutoff_L2_le (N := N) a b d hlam_pos hlam_le γ₁'
    refine ⟨CK + CL, add_pos hCK_pos hCL_pos, fun {R} hR ↦ ?_⟩
    rw [laplacianKernelNorm_def, gradKernelNorm_def, one_mul]
    calc subLaplacianTestIntegral (affineHalfSpace a b 0 d)
            (affinePowerWeight (weightExp p q m₁ m₂) a b 0 d) γ₁'
            (conjugateExp1 p' m₂') (quarticCutoff R) +
          gradTestIntegral (affineHalfSpace a b 0 d)
            (affinePowerWeight (weightExp p q m₁ m₂) a b 0 d) γ₁'
            (conjugateExp1 p' m₂') (quarticCutoff R)
        ≤ CK * R ^ (((1 - conjugateExp1 p' m₂') * γ₁' +
              weightExp p q m₁ m₂ + homDim N) / conjugateExp1 p' m₂' - 2) +
            CL * R ^ (((1 - conjugateExp1 p' m₂') * γ₁' +
              weightExp p q m₁ m₂ + homDim N) / conjugateExp1 p' m₂' - 2) :=
          add_le_add (hCK hR) (hCL hR)
      _ = (CK + CL) * R ^ (((1 - conjugateExp1 p' m₂') * γ₁' +
            weightExp p q m₁ m₂ + homDim N) / conjugateExp1 p' m₂' - 2) := by ring
  rcases (sigmaI2_le_zero_or_sigmaJ2_le_zero_iff hm₁ hm₂ hp hq).mpr hQ with h1 | h2
  · have hsig : sigmaI1 (1 * weightExp p q m₁ m₂ + homDim N) p q m₁ m₂ γ₁ γ₂ ≤ 0 := by
      have hsig_eq : sigmaI1 (1 * weightExp p q m₁ m₂ + homDim N) p q m₁ m₂ γ₁ γ₂ =
          sigmaI2 (homDim N) p q m₁ m₂ γ₁ γ₂ := by
        simp only [sigmaI1_def, sigmaI2_def]; ring
      rw [hsig_eq]; exact h1
    exact liouville_affineHalfSpace_sigmaI a b 0 d 1 habc hsol hm₁ hq hm₂ hp
      (hKL hm₁ hq hm₂ hp rfl)
      (by
        have hswap_α : weightExp q p m₂ m₁ = weightExp p q m₁ m₂ := max_comm _ _
        change ∃ C₂ > 0, ∀ {R : ℝ}, 1 ≤ R →
          laplacianKernelNorm (affineHalfSpace a b 0 d) (conjugateExp1 q m₁) γ₂
            (affinePowerWeight (weightExp p q m₁ m₂) a b 0 d) (quarticCutoff R) +
          gradKernelNorm (affineHalfSpace a b 0 d) (conjugateExp1 q m₁) γ₂
            (affinePowerWeight (weightExp p q m₁ m₂) a b 0 d) (quarticCutoff R) ≤
            C₂ * R ^ (((1 - conjugateExp1 q m₁) * γ₂ +
              1 * weightExp p q m₁ m₂ + homDim N) / conjugateExp1 q m₁ - 2)
        exact hKL hm₂ hp hm₁ hq hswap_α)
      hsig hu_nonneg hv_nonneg
  · have hsol_swap : IsWeakSolution (affineHalfSpace a b 0 d) q p m₂ m₁ γ₂ γ₁ v u :=
      { u_mem := hsol.v_mem, v_mem := hsol.u_mem,
        integrableOn_v := hsol.integrableOn_u, integrableOn_u := hsol.integrableOn_v,
        integrableOn_um1 := hsol.integrableOn_vm2, integrableOn_vm2 := hsol.integrableOn_um1,
        ineq₁ := hsol.ineq₂, ineq₂ := hsol.ineq₁ }
    have hswap_α : weightExp q p m₂ m₁ = weightExp p q m₁ m₂ := max_comm _ _
    have hsig : sigmaI1 (1 * weightExp q p m₂ m₁ + homDim N) q p m₂ m₁ γ₂ γ₁ ≤ 0 := by
      rw [hswap_α]
      have hsig_eq : sigmaI1 (1 * weightExp p q m₁ m₂ + homDim N) q p m₂ m₁ γ₂ γ₁ =
          sigmaJ2 (homDim N) p q m₁ m₂ γ₁ γ₂ := by
        simp only [sigmaI1_def, sigmaJ2_def]; ring
      rw [hsig_eq]; exact h2
    obtain ⟨hv0, hu0⟩ := liouville_affineHalfSpace_sigmaI a b 0 d 1 habc hsol_swap hm₂ hp hm₁ hq
      (by simpa only [hswap_α] using hKL hm₂ hp hm₁ hq hswap_α)
      (by
        rw [hswap_α]
        change ∃ C₂ > 0, ∀ {R : ℝ}, 1 ≤ R →
          laplacianKernelNorm (affineHalfSpace a b 0 d) (conjugateExp1 p m₂) γ₁
            (affinePowerWeight (weightExp p q m₁ m₂) a b 0 d) (quarticCutoff R) +
          gradKernelNorm (affineHalfSpace a b 0 d) (conjugateExp1 p m₂) γ₁
            (affinePowerWeight (weightExp p q m₁ m₂) a b 0 d) (quarticCutoff R) ≤
            C₂ * R ^ (((1 - conjugateExp1 p m₂) * γ₁ +
              1 * weightExp p q m₁ m₂ + homDim N) / conjugateExp1 p m₂ - 2)
        exact hKL hm₁ hq hm₂ hp rfl)
      hsig hv_nonneg hu_nonneg
    exact ⟨hu0, hv0⟩

/-- Exact paper-hypothesis form of Remark 1.4 (horizontal half-spaces) including
$\gamma_1, \gamma_2 > -1$. -/
theorem liouville_horizontalHalfSpace_with_gamma_hyp
    (a b : EuclideanSpace ℝ (Fin N)) (d : ℝ)
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (horizontalHalfSpace N a b d) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (_hγ₁ : -1 < γ₁) (_hγ₂ : -1 < γ₂)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - weightExp p q m₁ m₂)
    (hu_nonneg : ∀ η ∈ horizontalHalfSpace N a b d, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ horizontalHalfSpace N a b d, 0 ≤ v η) :
    u =ᵐ[volume.restrict (horizontalHalfSpace N a b d)] 0 ∧
      v =ᵐ[volume.restrict (horizontalHalfSpace N a b d)] 0 :=
  liouville_horizontalHalfSpace a b d hsol hm₁ hq hm₂ hp hQ hu_nonneg hv_nonneg

/-- Pointwise corollary for continuous weak solutions on a horizontal half-space. -/
theorem liouville_horizontalHalfSpace_of_continuous
    (a b : EuclideanSpace ℝ (Fin N)) (d : ℝ)
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (horizontalHalfSpace N a b d) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - weightExp p q m₁ m₂)
    (hu_nonneg : ∀ η ∈ horizontalHalfSpace N a b d, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ horizontalHalfSpace N a b d, 0 ≤ v η)
    (hu_cont : ContinuousOn u (horizontalHalfSpace N a b d))
    (hv_cont : ContinuousOn v (horizontalHalfSpace N a b d)) :
    ∀ η ∈ horizontalHalfSpace N a b d, u η = 0 ∧ v η = 0 := by
  obtain ⟨hu0, hv0⟩ :=
    liouville_horizontalHalfSpace a b d hsol hm₁ hq hm₂ hp hQ hu_nonneg hv_nonneg
  intro η hη
  exact ⟨eqOn_zero_of_continuousOn_ae_eq_zero (isOpen_horizontalHalfSpace N a b d) hu_cont hu0 η hη,
    eqOn_zero_of_continuousOn_ae_eq_zero (isOpen_horizontalHalfSpace N a b d) hv_cont hv0 η hη⟩

/-- **Theorem 1.2 (`\label{thm2}`, `\eqref{Q-2}`)**: Let $p > m_2 > 0$, $q > m_1 > 0$, and
$Q \le \Lambda - \alpha$. Then the quasilinear elliptic system admits no non-trivial non-negative
weak solution $(u, v)$ on $\Omega_2 = \{(x, y, \tau) \in \mathbf{H}_N : x_1 > 0\}$. -/
theorem liouville_firstCoordHalfSpace (hN : 1 ≤ N)
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (firstCoordHalfSpace N hN) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - weightExp p q m₁ m₂)
    (hu_nonneg : ∀ η ∈ firstCoordHalfSpace N hN, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ firstCoordHalfSpace N hN, 0 ≤ v η) :
    u =ᵐ[volume.restrict (firstCoordHalfSpace N hN)] 0 ∧
      v =ᵐ[volume.restrict (firstCoordHalfSpace N hN)] 0 := by
  rw [← horizontalHalfSpace_single_zero_eq N hN] at hsol hu_nonneg hv_nonneg ⊢
  exact liouville_horizontalHalfSpace (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0
    hsol hm₁ hq hm₂ hp hQ hu_nonneg hv_nonneg

/-- Exact paper-hypothesis form of Theorem 1.2 (`\label{thm2}`, `\eqref{Q-2}`) including
$\gamma_1, \gamma_2 > -1$. -/
theorem liouville_firstCoordHalfSpace_with_gamma_hyp (hN : 1 ≤ N)
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (firstCoordHalfSpace N hN) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (_hγ₁ : -1 < γ₁) (_hγ₂ : -1 < γ₂)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - weightExp p q m₁ m₂)
    (hu_nonneg : ∀ η ∈ firstCoordHalfSpace N hN, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ firstCoordHalfSpace N hN, 0 ≤ v η) :
    u =ᵐ[volume.restrict (firstCoordHalfSpace N hN)] 0 ∧
      v =ᵐ[volume.restrict (firstCoordHalfSpace N hN)] 0 :=
  liouville_firstCoordHalfSpace hN hsol hm₁ hq hm₂ hp hQ hu_nonneg hv_nonneg

/-- Pointwise corollary of Theorem 1.2 for continuous weak solutions on $\Omega_2 = \{x_1 > 0\}$. -/
theorem liouville_firstCoordHalfSpace_of_continuous (hN : 1 ≤ N)
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (firstCoordHalfSpace N hN) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - weightExp p q m₁ m₂)
    (hu_nonneg : ∀ η ∈ firstCoordHalfSpace N hN, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ firstCoordHalfSpace N hN, 0 ≤ v η)
    (hu_cont : ContinuousOn u (firstCoordHalfSpace N hN))
    (hv_cont : ContinuousOn v (firstCoordHalfSpace N hN)) :
    ∀ η ∈ firstCoordHalfSpace N hN, u η = 0 ∧ v η = 0 := by
  obtain ⟨hu0, hv0⟩ :=
    liouville_firstCoordHalfSpace hN hsol hm₁ hq hm₂ hp hQ hu_nonneg hv_nonneg
  intro η hη
  exact ⟨eqOn_zero_of_continuousOn_ae_eq_zero (isOpen_firstCoordHalfSpace N hN) hu_cont hu0 η hη,
    eqOn_zero_of_continuousOn_ae_eq_zero (isOpen_firstCoordHalfSpace N hN) hv_cont hv0 η hη⟩

/-! ### Theorem 1.3 and Remark 1.4 (Non-Horizontal / Vertical Half-Spaces) -/

/-- **Theorem 1.3 / Remark 1.4 (General non-horizontal half-spaces, Section 4)**: Let $p > m_2 > 0$,
$q > m_1 > 0$, and $Q \le \Lambda - 2\alpha$. Then the quasilinear elliptic system admits no
non-trivial non-negative weak solution $(u, v)$ on any non-horizontal half-space
$\{(x, y, \tau) \in \mathbf{H}_N : \langle a, x \rangle + \langle b, y \rangle + c\tau + d > 0\}$.
-/
theorem liouville_tiltedVerticalHalfSpace
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (tiltedVerticalHalfSpace N a b c d) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - 2 * weightExp p q m₁ m₂)
    (hu_nonneg : ∀ η ∈ tiltedVerticalHalfSpace N a b c d, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ tiltedVerticalHalfSpace N a b c d, 0 ≤ v η) :
    u =ᵐ[volume.restrict (tiltedVerticalHalfSpace N a b c d)] 0 ∧
      v =ᵐ[volume.restrict (tiltedVerticalHalfSpace N a b c d)] 0 := by
  by_cases habc : (a, b, c) = (0, 0, 0)
  · have ha0 : a = 0 := congrArg Prod.fst habc
    have hb0 : b = 0 := congrArg (fun p ↦ p.2.1) habc
    have hc0 : c = 0 := congrArg (fun p ↦ p.2.2) habc
    rcases le_or_gt d 0 with hd | hd
    · have hemp : tiltedVerticalHalfSpace N a b c d = ∅ := by
        ext η; simp [tiltedVerticalHalfSpace_def, ha0, hb0, hc0]; linarith
      rw [hemp]; simp [Filter.EventuallyEq]
    · have huniv : tiltedVerticalHalfSpace N a b c d = wholeDomain N := by
        ext η; simp [tiltedVerticalHalfSpace_def, wholeDomain_def, ha0, hb0, hc0, hd]
      rw [huniv] at hsol ⊢
      have hα_pos : 0 < weightExp p q m₁ m₂ := zero_lt_one.trans (one_lt_weightExp hm₁ hm₂ hp hq)
      exact liouville_wholeDomain hsol hm₁ hq hm₂ hp (by linarith)
  have hKL : ∀ {p' q' m₁' m₂' γ₁' : ℝ},
      0 < m₁' → m₁' < q' → 0 < m₂' → m₂' < p' →
      weightExp p' q' m₁' m₂' = weightExp p q m₁ m₂ →
      ∃ C > 0, ∀ {R : ℝ}, 1 ≤ R →
        laplacianKernelNorm (affineHalfSpace a b c d) (conjugateExp1 p' m₂') γ₁'
          (affinePowerWeight (weightExp p q m₁ m₂) a b c d) (quarticCutoff R) +
        gradKernelNorm (affineHalfSpace a b c d) (conjugateExp1 p' m₂') γ₁'
          (affinePowerWeight (weightExp p q m₁ m₂) a b c d) (quarticCutoff R) ≤
          C * R ^ (((1 - conjugateExp1 p' m₂') * γ₁' +
            2 * weightExp p q m₁ m₂ + homDim N) / conjugateExp1 p' m₂' - 2) := by
    intro p' q' m₁' m₂' γ₁' _ _ hm₂' hp' hα_eq
    have hα_pos : 0 < weightExp p q m₁ m₂ := zero_lt_one.trans (one_lt_weightExp hm₁ hm₂ hp hq)
    have hlam_pos : 0 < conjugateExp1 p' m₂' := by linarith [one_lt_conjugateExp1 hm₂' hp']
    have hlam_le : conjugateExp1 p' m₂' ≤ weightExp p q m₁ m₂ :=
      hα_eq ▸ conjugateExp1_le_weightExp p' q' m₁' m₂'
    obtain ⟨CK, hCK_pos, hCK⟩ := quarticCutoff_K3_le (N := N) a b c d hα_pos hlam_pos γ₁'
    obtain ⟨CL, hCL_pos, hCL⟩ := quarticCutoff_L3_le (N := N) a b c d hlam_pos hlam_le γ₁'
    refine ⟨CK + CL, add_pos hCK_pos hCL_pos, fun {R} hR ↦ ?_⟩
    rw [laplacianKernelNorm_def, gradKernelNorm_def]
    calc subLaplacianTestIntegral (affineHalfSpace a b c d)
            (affinePowerWeight (weightExp p q m₁ m₂) a b c d) γ₁'
            (conjugateExp1 p' m₂') (quarticCutoff R) +
          gradTestIntegral (affineHalfSpace a b c d)
            (affinePowerWeight (weightExp p q m₁ m₂) a b c d) γ₁'
            (conjugateExp1 p' m₂') (quarticCutoff R)
        ≤ CK * R ^ (((1 - conjugateExp1 p' m₂') * γ₁' +
              2 * weightExp p q m₁ m₂ + homDim N) / conjugateExp1 p' m₂' - 2) +
            CL * R ^ (((1 - conjugateExp1 p' m₂') * γ₁' +
              2 * weightExp p q m₁ m₂ + homDim N) / conjugateExp1 p' m₂' - 2) :=
          add_le_add (hCK hR) (hCL hR)
      _ = (CK + CL) * R ^ (((1 - conjugateExp1 p' m₂') * γ₁' +
            2 * weightExp p q m₁ m₂ + homDim N) / conjugateExp1 p' m₂' - 2) := by ring
  rcases (sigmaI3_le_zero_or_sigmaJ3_le_zero_iff hm₁ hm₂ hp hq).mpr hQ with h1 | h2
  · have hsig : sigmaI1 (2 * weightExp p q m₁ m₂ + homDim N) p q m₁ m₂ γ₁ γ₂ ≤ 0 := by
      simp only [sigmaI1_def, sigmaI3_def] at h1 ⊢
      linarith
    exact liouville_affineHalfSpace_sigmaI a b c d 2 habc hsol hm₁ hq hm₂ hp
      (hKL hm₁ hq hm₂ hp rfl)
      (by
        have hswap_α : weightExp q p m₂ m₁ = weightExp p q m₁ m₂ := max_comm _ _
        change ∃ C₂ > 0, ∀ {R : ℝ}, 1 ≤ R →
          laplacianKernelNorm (affineHalfSpace a b c d) (conjugateExp1 q m₁) γ₂
            (affinePowerWeight (weightExp p q m₁ m₂) a b c d) (quarticCutoff R) +
          gradKernelNorm (affineHalfSpace a b c d) (conjugateExp1 q m₁) γ₂
            (affinePowerWeight (weightExp p q m₁ m₂) a b c d) (quarticCutoff R) ≤
            C₂ * R ^ (((1 - conjugateExp1 q m₁) * γ₂ +
              2 * weightExp p q m₁ m₂ + homDim N) / conjugateExp1 q m₁ - 2)
        exact hKL hm₂ hp hm₁ hq hswap_α)
      hsig hu_nonneg hv_nonneg
  · have hsol_swap : IsWeakSolution (affineHalfSpace a b c d) q p m₂ m₁ γ₂ γ₁ v u :=
      { u_mem := hsol.v_mem, v_mem := hsol.u_mem,
        integrableOn_v := hsol.integrableOn_u, integrableOn_u := hsol.integrableOn_v,
        integrableOn_um1 := hsol.integrableOn_vm2, integrableOn_vm2 := hsol.integrableOn_um1,
        ineq₁ := hsol.ineq₂, ineq₂ := hsol.ineq₁ }
    have hswap_α : weightExp q p m₂ m₁ = weightExp p q m₁ m₂ := max_comm _ _
    have hsig : sigmaI1 (2 * weightExp q p m₂ m₁ + homDim N) q p m₂ m₁ γ₂ γ₁ ≤ 0 := by
      rw [hswap_α]
      have hsig_eq : sigmaI1 (2 * weightExp p q m₁ m₂ + homDim N) q p m₂ m₁ γ₂ γ₁ =
          sigmaJ3 (homDim N) p q m₁ m₂ γ₁ γ₂ := by
        simp only [sigmaI1_def, sigmaJ3_def]; ring
      rw [hsig_eq]; exact h2
    obtain ⟨hv0, hu0⟩ := liouville_affineHalfSpace_sigmaI a b c d 2 habc hsol_swap hm₂ hp hm₁ hq
      (by simpa only [hswap_α] using hKL hm₂ hp hm₁ hq hswap_α)
      (by
        rw [hswap_α]
        change ∃ C₂ > 0, ∀ {R : ℝ}, 1 ≤ R →
          laplacianKernelNorm (affineHalfSpace a b c d) (conjugateExp1 p m₂) γ₁
            (affinePowerWeight (weightExp p q m₁ m₂) a b c d) (quarticCutoff R) +
          gradKernelNorm (affineHalfSpace a b c d) (conjugateExp1 p m₂) γ₁
            (affinePowerWeight (weightExp p q m₁ m₂) a b c d) (quarticCutoff R) ≤
            C₂ * R ^ (((1 - conjugateExp1 p m₂) * γ₁ +
              2 * weightExp p q m₁ m₂ + homDim N) / conjugateExp1 p m₂ - 2)
        exact hKL hm₁ hq hm₂ hp rfl)
      hsig hv_nonneg hu_nonneg
    exact ⟨hu0, hv0⟩

/-- Exact paper-hypothesis form of Remark 1.4 (non-horizontal half-spaces) including
$\gamma_1, \gamma_2 > 0$. -/
theorem liouville_tiltedVerticalHalfSpace_with_gamma_hyp
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (tiltedVerticalHalfSpace N a b c d) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (_hγ₁ : 0 < γ₁) (_hγ₂ : 0 < γ₂)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - 2 * weightExp p q m₁ m₂)
    (hu_nonneg : ∀ η ∈ tiltedVerticalHalfSpace N a b c d, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ tiltedVerticalHalfSpace N a b c d, 0 ≤ v η) :
    u =ᵐ[volume.restrict (tiltedVerticalHalfSpace N a b c d)] 0 ∧
      v =ᵐ[volume.restrict (tiltedVerticalHalfSpace N a b c d)] 0 :=
  liouville_tiltedVerticalHalfSpace a b c d hsol hm₁ hq hm₂ hp hQ hu_nonneg hv_nonneg

/-- Pointwise corollary for continuous weak solutions on a non-horizontal half-space. -/
theorem liouville_tiltedVerticalHalfSpace_of_continuous
    (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ)
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (tiltedVerticalHalfSpace N a b c d) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - 2 * weightExp p q m₁ m₂)
    (hu_nonneg : ∀ η ∈ tiltedVerticalHalfSpace N a b c d, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ tiltedVerticalHalfSpace N a b c d, 0 ≤ v η)
    (hu_cont : ContinuousOn u (tiltedVerticalHalfSpace N a b c d))
    (hv_cont : ContinuousOn v (tiltedVerticalHalfSpace N a b c d)) :
    ∀ η ∈ tiltedVerticalHalfSpace N a b c d, u η = 0 ∧ v η = 0 := by
  obtain ⟨hu0, hv0⟩ :=
    liouville_tiltedVerticalHalfSpace a b c d hsol hm₁ hq hm₂ hp hQ hu_nonneg hv_nonneg
  intro η hη
  exact ⟨eqOn_zero_of_continuousOn_ae_eq_zero
      (isOpen_tiltedVerticalHalfSpace N a b c d) hu_cont hu0 η hη,
    eqOn_zero_of_continuousOn_ae_eq_zero
      (isOpen_tiltedVerticalHalfSpace N a b c d) hv_cont hv0 η hη⟩

/-- **Theorem 1.3 (`\label{thm3}`, `\eqref{Q-3}`)**: Let $p > m_2 > 0$, $q > m_1 > 0$, and
$Q \le \Lambda - 2\alpha$. Then the quasilinear elliptic system admits no non-trivial non-negative
weak solution $(u, v)$ on $\Omega_3 = \{(x, y, \tau) \in \mathbf{H}_N : \tau > 0\}$. -/
theorem liouville_verticalHalfSpace
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (verticalHalfSpace N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - 2 * weightExp p q m₁ m₂)
    (hu_nonneg : ∀ η ∈ verticalHalfSpace N, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ verticalHalfSpace N, 0 ≤ v η) :
    u =ᵐ[volume.restrict (verticalHalfSpace N)] 0 ∧
      v =ᵐ[volume.restrict (verticalHalfSpace N)] 0 := by
  rw [← tiltedVerticalHalfSpace_vertical_eq N] at hsol hu_nonneg hv_nonneg ⊢
  exact liouville_tiltedVerticalHalfSpace 0 0 1 0 hsol hm₁ hq hm₂ hp hQ hu_nonneg hv_nonneg

/-- Exact paper-hypothesis form of Theorem 1.3 (`\label{thm3}`, `\eqref{Q-3}`) including
$\gamma_1, \gamma_2 > 0$. -/
theorem liouville_verticalHalfSpace_with_gamma_hyp
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (verticalHalfSpace N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (_hγ₁ : 0 < γ₁) (_hγ₂ : 0 < γ₂)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - 2 * weightExp p q m₁ m₂)
    (hu_nonneg : ∀ η ∈ verticalHalfSpace N, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ verticalHalfSpace N, 0 ≤ v η) :
    u =ᵐ[volume.restrict (verticalHalfSpace N)] 0 ∧
      v =ᵐ[volume.restrict (verticalHalfSpace N)] 0 :=
  liouville_verticalHalfSpace hsol hm₁ hq hm₂ hp hQ hu_nonneg hv_nonneg

/-- Pointwise corollary of Theorem 1.3 for continuous weak solutions on
$\Omega_3 = \{\tau > 0\}$. -/
theorem liouville_verticalHalfSpace_of_continuous
    {u v : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hsol : IsWeakSolution (verticalHalfSpace N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hQ : homDim N ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - 2 * weightExp p q m₁ m₂)
    (hu_nonneg : ∀ η ∈ verticalHalfSpace N, 0 ≤ u η)
    (hv_nonneg : ∀ η ∈ verticalHalfSpace N, 0 ≤ v η)
    (hu_cont : ContinuousOn u (verticalHalfSpace N))
    (hv_cont : ContinuousOn v (verticalHalfSpace N)) :
    ∀ η ∈ verticalHalfSpace N, u η = 0 ∧ v η = 0 := by
  obtain ⟨hu0, hv0⟩ :=
    liouville_verticalHalfSpace hsol hm₁ hq hm₂ hp hQ hu_nonneg hv_nonneg
  intro η hη
  exact ⟨eqOn_zero_of_continuousOn_ae_eq_zero (isOpen_verticalHalfSpace N) hu_cont hu0 η hη,
    eqOn_zero_of_continuousOn_ae_eq_zero (isOpen_verticalHalfSpace N) hv_cont hv0 η hη⟩

end HalfSpaceProofs

end Papers.arxiv_2106_01724
