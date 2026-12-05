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

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Weighted Hölder Bounds and Coupled A Priori Estimates (Lemma 2.2)

This module proves weighted Hölder inequalities on `HeisenbergGroupN N`, algebraic decoupling
for coupled power inequalities, and the fundamental coupled and decoupled a priori integral
estimates (Lemma 2.2) for weak solutions of the quasilinear sub-Laplacian system on
$\Omega_1 = \mathbf{H}_N$, general affine half-spaces, $\Omega_2 = \{x_1 > 0\}$, and
$\Omega_3 = \{\tau > 0\}$.

## Main declarations

- **Weighted integral functionals (Lemma 2.2)**:
  `weightedSolutionIntegral`, `laplacianKernelNorm`, `gradKernelNorm`, `gradSqKernelNorm`.
- **Weighted Hölder inequalities (`\eqref{es-4}`, `\eqref{es-5}`)**:
  `integral_weighted_rpow_mul_le`, `integral_rpow_mul_le_weighted`.
- **Algebraic coupled power decoupling**: `coupled_rpow_decoupling`.
- **Support vanishing & general a priori bounds (`\eqref{est-IJ}`)**:
  `subLaplacian_eq_zero_of_notMem_tsupport_horizGradNorm`,
  `aPriori_coupled_component_I`, `aPriori_coupled_component_J`,
  `aPriori_decoupled_I`, `aPriori_decoupled_J`.
- **Whole-space sign-changing specialization (`\eqref{1-1}`)**:
  `aPriori_wholeDomain_coupled_I`, `aPriori_wholeDomain_coupled_J`, `aPriori_wholeDomain`.

## Source correspondence

* `main.tex` (`arXiv:2106.01724`):
  * Section 2, Lemma 2.2 (`\eqref{es-4}`, `\eqref{es-5}`, `\eqref{est-IJ}`):
    `weightedSolutionIntegral`, `laplacianKernelNorm`, `gradKernelNorm`,
    `integral_weighted_rpow_mul_le`, `integral_rpow_mul_le_weighted`, `coupled_rpow_decoupling`,
    `aPriori_coupled_component_I`, `aPriori_coupled_component_J`, `aPriori_decoupled_I`,
    `aPriori_decoupled_J`.
  * Section 3 (`\eqref{1-1}`): `aPriori_wholeDomain_coupled_I`,
    `aPriori_wholeDomain_coupled_J`, `aPriori_wholeDomain` (sign-changing whole-space bounds).

## Formalization Notes

In `main.tex`, passing from `\eqref{es-1}`–`\eqref{es-3}` to the
upper bound `\eqref{es-4}` drops $b(b-1) f_i \varphi^{b-2} |\nabla_{\mathbb{H}}\varphi|^2 +
\varphi^b \Delta_{\mathbb{H}} f_i$ when multiplying by $-u^{m_1}$. On $\Omega_1 = \mathbf{H}_N$
($f_1 \equiv 1$, $\Delta_{\mathbb{H}} f_1 = 0$), keeping the
$b(b-1)\varphi^{b-2}|\nabla_{\mathbb{H}}\varphi|^2$ term (`gradSqKernelNorm`) with
$b \ge 2\max\{\lambda_1, \lambda_2\} + 3$ yields sign-changing bounds (`aPriori_wholeDomain`)
without any sign restriction on $(u, v)$. On half-spaces ($\Delta_{\mathbb{H}} f_i > 0$),
nonnegativity $u, v \ge 0$ is genuinely required (`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Weighted Integral Functionals and Weighted Hölder Inequalities -/

section WeightedHolder

/-- Weighted solution integral
$I = \int_\Omega |\eta|_{\mathbb{H}}^\gamma |v(\eta)|^p f(\eta) \varphi(\eta)^b \, d\eta$. -/
noncomputable def weightedSolutionIntegral {N : ℕ} (Ω : Set (HeisenbergGroupN N))
    (p γ : ℝ) (v f φ : HeisenbergGroupN N → ℝ) (b : ℝ) : ℝ :=
  ∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ γ * |v η| ^ p * f η * φ η ^ b

/-- Definitional unfolding of `weightedSolutionIntegral`. -/
theorem weightedSolutionIntegral_def {N : ℕ} (Ω : Set (HeisenbergGroupN N))
    (p γ : ℝ) (v f φ : HeisenbergGroupN N → ℝ) (b : ℝ) :
    weightedSolutionIntegral Ω p γ v f φ b =
      ∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ γ * |v η| ^ p * f η * φ η ^ b := rfl

/-- Nonnegativity of `weightedSolutionIntegral` when $f \ge 0$ and $\varphi \ge 0$ on $\Omega$. -/
theorem weightedSolutionIntegral_nonneg {N : ℕ} {Ω : Set (HeisenbergGroupN N)}
    (hΩ : MeasurableSet Ω) (p γ : ℝ) (v : HeisenbergGroupN N → ℝ)
    {f φ : HeisenbergGroupN N → ℝ} (hf : ∀ η ∈ Ω, 0 ≤ f η) (hφ : ∀ η ∈ Ω, 0 ≤ φ η) (b : ℝ) :
    0 ≤ weightedSolutionIntegral Ω p γ v f φ b :=
  setIntegral_nonneg hΩ fun η hη ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg
      (HeisenbergGroupN.koranyiNorm_nonneg η) _) (Real.rpow_nonneg (abs_nonneg _) _))
      (hf η hη)) (Real.rpow_nonneg (hφ η hη) _)

/-- Sub-Laplacian cutoff kernel norm
$K = \left(\int_\Omega |\eta|_{\mathbb{H}}^{(1 - \lambda)\gamma} f(\eta)
|\Delta_{\mathbb{H}}\varphi(\eta)|^\lambda \, d\eta\right)^{1/\lambda}$. -/
noncomputable def laplacianKernelNorm {N : ℕ} (Ω : Set (HeisenbergGroupN N))
    (lam γ : ℝ) (f φ : HeisenbergGroupN N → ℝ) : ℝ :=
  (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) *
    f η * |HeisenbergGroupN.subLaplacian φ η| ^ lam) ^ (1 / lam)

/-- Definitional unfolding of `laplacianKernelNorm`. -/
theorem laplacianKernelNorm_def {N : ℕ} (Ω : Set (HeisenbergGroupN N))
    (lam γ : ℝ) (f φ : HeisenbergGroupN N → ℝ) :
    laplacianKernelNorm Ω lam γ f φ =
      (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) *
        f η * |HeisenbergGroupN.subLaplacian φ η| ^ lam) ^ (1 / lam) := rfl

/-- Nonnegativity of `laplacianKernelNorm` when $f \ge 0$ on $\Omega$. -/
theorem laplacianKernelNorm_nonneg {N : ℕ} {Ω : Set (HeisenbergGroupN N)}
    (hΩ : MeasurableSet Ω) (lam γ : ℝ) {f : HeisenbergGroupN N → ℝ}
    (hf : ∀ η ∈ Ω, 0 ≤ f η) (φ : HeisenbergGroupN N → ℝ) :
    0 ≤ laplacianKernelNorm Ω lam γ f φ :=
  Real.rpow_nonneg (setIntegral_nonneg hΩ fun η hη ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      (hf η hη)) (Real.rpow_nonneg (abs_nonneg _) _)) _

/-- Horizontal gradient weight-cutoff kernel norm
$L = \left(\int_\Omega |\eta|_{\mathbb{H}}^{(1 - \lambda)\gamma} f(\eta)^{1 - \lambda}
|\nabla_{\mathbb{H}} f(\eta)|^\lambda |\nabla_{\mathbb{H}} \varphi(\eta)|^\lambda
\, d\eta\right)^{1/\lambda}$. -/
noncomputable def gradKernelNorm {N : ℕ} (Ω : Set (HeisenbergGroupN N))
    (lam γ : ℝ) (f φ : HeisenbergGroupN N → ℝ) : ℝ :=
  (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) *
    f η ^ (1 - lam) * horizGradNorm f η ^ lam * horizGradNorm φ η ^ lam) ^ (1 / lam)

/-- Definitional unfolding of `gradKernelNorm`. -/
theorem gradKernelNorm_def {N : ℕ} (Ω : Set (HeisenbergGroupN N))
    (lam γ : ℝ) (f φ : HeisenbergGroupN N → ℝ) :
    gradKernelNorm Ω lam γ f φ =
      (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) *
        f η ^ (1 - lam) * horizGradNorm f η ^ lam * horizGradNorm φ η ^ lam) ^ (1 / lam) := rfl

/-- Nonnegativity of `gradKernelNorm` when $f \ge 0$ on $\Omega$. -/
theorem gradKernelNorm_nonneg {N : ℕ} {Ω : Set (HeisenbergGroupN N)}
    (hΩ : MeasurableSet Ω) (lam γ : ℝ) {f : HeisenbergGroupN N → ℝ}
    (hf : ∀ η ∈ Ω, 0 ≤ f η) (φ : HeisenbergGroupN N → ℝ) :
    0 ≤ gradKernelNorm Ω lam γ f φ :=
  Real.rpow_nonneg (setIntegral_nonneg hΩ fun η hη ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg
      (HeisenbergGroupN.koranyiNorm_nonneg η) _) (Real.rpow_nonneg (hf η hη) _))
      (Real.rpow_nonneg (horizGradNorm_nonneg f η) _))
      (Real.rpow_nonneg (horizGradNorm_nonneg φ η) _)) _

/-- Squared horizontal-gradient cutoff kernel norm
$M = \left(\int_\Omega |\eta|_{\mathbb{H}}^{(1 - \lambda)\gamma} f(\eta)
(|\nabla_{\mathbb{H}} \varphi(\eta)|^2)^\lambda \, d\eta\right)^{1/\lambda}$. -/
noncomputable def gradSqKernelNorm {N : ℕ} (Ω : Set (HeisenbergGroupN N))
    (lam γ : ℝ) (f φ : HeisenbergGroupN N → ℝ) : ℝ :=
  (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) *
    f η * horizGradNormSq φ η ^ lam) ^ (1 / lam)

/-- Definitional unfolding of `gradSqKernelNorm`. -/
theorem gradSqKernelNorm_def {N : ℕ} (Ω : Set (HeisenbergGroupN N))
    (lam γ : ℝ) (f φ : HeisenbergGroupN N → ℝ) :
    gradSqKernelNorm Ω lam γ f φ =
      (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) *
        f η * horizGradNormSq φ η ^ lam) ^ (1 / lam) := rfl

/-- Nonnegativity of `gradSqKernelNorm` when $f \ge 0$ on $\Omega$. -/
theorem gradSqKernelNorm_nonneg {N : ℕ} {Ω : Set (HeisenbergGroupN N)}
    (hΩ : MeasurableSet Ω) (lam γ : ℝ) {f : HeisenbergGroupN N → ℝ}
    (hf : ∀ η ∈ Ω, 0 ≤ f η) (φ : HeisenbergGroupN N → ℝ) :
    0 ≤ gradSqKernelNorm Ω lam γ f φ :=
  Real.rpow_nonneg (setIntegral_nonneg hΩ fun η hη ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      (hf η hη)) (Real.rpow_nonneg (horizGradNormSq_nonneg φ η) _)) _

private theorem volume_singleton_one_eq_zero (N : ℕ) :
    (volume : Measure (HeisenbergGroupN N)) {(1 : HeisenbergGroupN N)} = 0 :=
  MeasureTheory.measure_singleton (1 : HeisenbergGroupN N)

private theorem ae_koranyiNorm_pos (N : ℕ) :
    ∀ᵐ η ∂(volume : Measure (HeisenbergGroupN N)), 0 < HeisenbergGroupN.koranyiNorm η := by
  have hcompl : ({(1 : HeisenbergGroupN N)} : Set (HeisenbergGroupN N))ᶜ ∈ ae volume := by
    rw [mem_ae_iff, compl_compl]; exact volume_singleton_one_eq_zero N
  filter_upwards [hcompl] with η hη
  refine lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg η) (Ne.symm fun h0 ↦ ?_)
  apply mem_compl_singleton_iff.mp hη
  rw [HeisenbergGroupN.koranyiNorm_def, Real.sqrt_eq_zero (Real.sqrt_nonneg _),
    Real.sqrt_eq_zero (by positivity)] at h0
  have hsum : ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2), sq_nonneg η.τ]
  have hx : η.x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg η.x, sq_nonneg ‖η.y‖])
  have hy : η.y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg η.y, sq_nonneg ‖η.x‖])
  have hτ : η.τ = 0 := by nlinarith [sq_nonneg (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)]
  ext <;> simp [hx, hy, hτ]

private theorem lintegral_weighted_rpow_mul_le {N : ℕ} {Ω S : Set (HeisenbergGroupN N)}
    (hΩ : MeasurableSet Ω) (hS : MeasurableSet S)
    {u f φ g : HeisenbergGroupN N → ℝ} {p m γ b r : ℝ}
    (hm : 0 < m) (hp : m < p) (hb : p / (p - m) ≤ b) (hr_nonneg : 0 ≤ r)
    (hf_nonneg : ∀ η ∈ Ω, 0 ≤ f η) (hf_pos : r = 0 → ∀ η ∈ Ω, 0 < f η)
    (hφ_nonneg : ∀ η ∈ Ω, 0 ≤ φ η) (hφ_le_one : ∀ η ∈ Ω, φ η ≤ 1)
    (hg_nonneg : ∀ η ∈ Ω, 0 ≤ g η) (hsupp : ∀ η ∈ Ω, g η ≠ 0 → η ∈ S)
    (hF1_meas : AEStronglyMeasurable
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * f η * φ η ^ b)
      (volume.restrict (Ω ∩ S)))
    (hF2_meas : AEStronglyMeasurable
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
        f η ^ (1 - p / (p - m) + r * (p / (p - m))) * g η ^ (p / (p - m)))
      (volume.restrict Ω)) :
    ∫⁻ η in Ω, ENNReal.ofReal (|u η| ^ m * f η ^ r * φ η ^ (b - 1) * g η) ≤
      (∫⁻ η in Ω ∩ S,
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * f η * φ η ^ b)) ^
          (m / p) *
      (∫⁻ η in Ω,
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
          f η ^ (1 - p / (p - m) + r * (p / (p - m))) * g η ^ (p / (p - m)))) ^
            (1 / (p / (p - m))) := by
  have hp_pos : 0 < p := hm.trans hp
  have hpm_pos : 0 < p - m := sub_pos.mpr hp
  let r₁ : ℝ := p / m
  let r₂ : ℝ := p / (p - m)
  have hr₁_gt : 1 < r₁ := (one_lt_div hm).mpr hp
  have hr₂_gt : 1 < r₂ := (one_lt_div hpm_pos).mpr (by linarith)
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt
  have hr₂_pos : 0 < r₂ := zero_lt_one.trans hr₂_gt
  have hconj : r₁.HolderConjugate r₂ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr₁_gt, ?_⟩
    dsimp only [r₁, r₂]; field_simp; ring
  let F₁ : HeisenbergGroupN N → ℝ := fun η ↦
    HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * f η * φ η ^ b
  let F₂ : HeisenbergGroupN N → ℝ := fun η ↦
    HeisenbergGroupN.koranyiNorm η ^ ((1 - r₂) * γ) *
      f η ^ (1 - r₂ + r * r₂) * g η ^ r₂
  let Φ₁ : HeisenbergGroupN N → ℝ≥0∞ := fun η ↦
    ENNReal.ofReal (((Ω ∩ S).indicator F₁ η) ^ (m / p))
  let Φ₂ : HeisenbergGroupN N → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (F₂ η ^ (1 / r₂))
  have hΦ₁_meas : AEMeasurable Φ₁ (volume.restrict Ω) := by
    have hind_vol : AEStronglyMeasurable ((Ω ∩ S).indicator F₁) volume :=
      (aestronglyMeasurable_indicator_iff (hΩ.inter hS)).mpr hF1_meas
    exact ((hind_vol.mono_measure Measure.restrict_le_self).aemeasurable.pow_const
      (m / p)).ennreal_ofReal
  have hΦ₂_meas : AEMeasurable Φ₂ (volume.restrict Ω) :=
    ((hF2_meas.aemeasurable.pow_const (1 / r₂)).ennreal_ofReal)
  have hpt : ∀ᵐ η ∂(volume.restrict Ω),
      ENNReal.ofReal (|u η| ^ m * f η ^ r * φ η ^ (b - 1) * g η) ≤ (Φ₁ * Φ₂) η := by
    have hρ_ae : ∀ᵐ η ∂(volume.restrict Ω), 0 < HeisenbergGroupN.koranyiNorm η :=
      ae_mono Measure.restrict_le_self (ae_koranyiNorm_pos N)
    filter_upwards [ae_restrict_mem hΩ, hρ_ae] with η hηΩ hρ
    by_cases hg0 : g η = 0
    · simp [hg0]
    · have hηS : η ∈ Ω ∩ S := ⟨hηΩ, hsupp η hηΩ hg0⟩
      have hg_pos : 0 < g η := lt_of_le_of_ne (hg_nonneg η hηΩ) (Ne.symm hg0)
      have hf_nn : 0 ≤ f η := hf_nonneg η hηΩ
      have hφ_nn : 0 ≤ φ η := hφ_nonneg η hηΩ
      have hφ_le : φ η ≤ 1 := hφ_le_one η hηΩ
      have hb_pos : 0 < b := hr₂_pos.trans_le hb
      have hb1_pos : 0 < b - 1 := by linarith [hr₂_gt.trans_le hb]
      have hF₁_nn : 0 ≤ F₁ η :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _)
          (Real.rpow_nonneg (abs_nonneg _) _)) hf_nn) (Real.rpow_nonneg hφ_nn _)
      have hF₂_nn : 0 ≤ F₂ η :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _)
          (Real.rpow_nonneg hf_nn _)) (Real.rpow_nonneg hg_pos.le _)
      have hΦ₁_eq : Φ₁ η = ENNReal.ofReal (F₁ η ^ (m / p)) := by
        simp [Φ₁, Set.indicator_of_mem hηS]
      rw [Pi.mul_apply, hΦ₁_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hF₁_nn _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hF₁_pow : F₁ η ^ (m / p) =
          HeisenbergGroupN.koranyiNorm η ^ (γ * (m / p)) * |u η| ^ m *
            f η ^ (m / p) * φ η ^ (b * (m / p)) := by
        dsimp only [F₁]
        rw [Real.mul_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _)
              (Real.rpow_nonneg (abs_nonneg _) _)) hf_nn) (Real.rpow_nonneg hφ_nn _),
          Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hρ.le _)
              (Real.rpow_nonneg (abs_nonneg _) _)) hf_nn,
          Real.mul_rpow (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul hρ.le, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hφ_nn,
          show p * (m / p) = m by field_simp]
      have hF₂_pow : F₂ η ^ (1 / r₂) =
          HeisenbergGroupN.koranyiNorm η ^ (((1 - r₂) * γ) * (1 / r₂)) *
            f η ^ ((1 - r₂ + r * r₂) * (1 / r₂)) * g η := by
        dsimp only [F₂]
        rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hf_nn _))
              (Real.rpow_nonneg hg_pos.le _),
          Real.mul_rpow (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hf_nn _),
          ← Real.rpow_mul hρ.le, ← Real.rpow_mul hf_nn, ← Real.rpow_mul hg_pos.le,
          mul_one_div_cancel hr₂_pos.ne', Real.rpow_one]
      rw [hF₁_pow, hF₂_pow]
      have hρ_comb : HeisenbergGroupN.koranyiNorm η ^ (γ * (m / p)) *
          HeisenbergGroupN.koranyiNorm η ^ (((1 - r₂) * γ) * (1 / r₂)) = 1 := by
        rw [← Real.rpow_add hρ,
          show γ * (m / p) + ((1 - r₂) * γ) * (1 / r₂) = 0 by dsimp only [r₂]; field_simp; ring,
          Real.rpow_zero]
      have hf_comb : f η ^ (m / p) * f η ^ ((1 - r₂ + r * r₂) * (1 / r₂)) = f η ^ r := by
        have hexp : m / p + (1 - r₂ + r * r₂) * (1 / r₂) = r := by
          dsimp only [r₂]; field_simp; ring
        rcases hf_nn.eq_or_lt with hf0 | hf_gt
        · rcases hr_nonneg.eq_or_lt with hr0 | hr_gt
          · exact absurd hf0.symm (hf_pos hr0.symm η hηΩ).ne'
          · rw [← hf0, Real.zero_rpow (div_pos hm hp_pos).ne', zero_mul,
              Real.zero_rpow hr_gt.ne']
        · rw [← Real.rpow_add hf_gt, hexp]
      have hφ_comb : φ η ^ (b - 1) ≤ φ η ^ (b * (m / p)) := by
        have hexp_le : b * (m / p) ≤ b - 1 := by
          have hsub_eq : b - 1 - b * (m / p) = (b - r₂) / r₂ := by
            dsimp only [r₂]; field_simp; ring
          linarith [div_nonneg (sub_nonneg.mpr hb) hr₂_pos.le]
        rcases hφ_nn.eq_or_lt with hφ0 | hφ_gt
        · rw [← hφ0, Real.zero_rpow hb1_pos.ne',
            Real.zero_rpow (mul_pos hb_pos (div_pos hm hp_pos)).ne']
        · exact Real.rpow_le_rpow_of_exponent_ge hφ_gt hφ_le hexp_le
      calc |u η| ^ m * f η ^ r * φ η ^ (b - 1) * g η
          ≤ |u η| ^ m * f η ^ r * φ η ^ (b * (m / p)) * g η := by gcongr
        _ = (HeisenbergGroupN.koranyiNorm η ^ (γ * (m / p)) *
              HeisenbergGroupN.koranyiNorm η ^ (((1 - r₂) * γ) * (1 / r₂))) *
              |u η| ^ m * (f η ^ (m / p) * f η ^ ((1 - r₂ + r * r₂) * (1 / r₂))) *
              φ η ^ (b * (m / p)) * g η := by rw [hρ_comb, hf_comb, one_mul]
        _ = (HeisenbergGroupN.koranyiNorm η ^ (γ * (m / p)) * |u η| ^ m *
              f η ^ (m / p) * φ η ^ (b * (m / p))) *
              (HeisenbergGroupN.koranyiNorm η ^ (((1 - r₂) * γ) * (1 / r₂)) *
              f η ^ ((1 - r₂ + r * r₂) * (1 / r₂)) * g η) := by ring
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Ω) hconj hΦ₁_meas hΦ₂_meas
  have h1_eq : (∫⁻ η in Ω, Φ₁ η ^ r₁) ^ (1 / r₁) =
      (∫⁻ η in Ω ∩ S, ENNReal.ofReal (F₁ η)) ^ (m / p) := by
    have hpow : ∀ η : HeisenbergGroupN N,
        Φ₁ η ^ r₁ = ENNReal.ofReal ((Ω ∩ S).indicator F₁ η) := fun η ↦ by
      by_cases hηS : η ∈ Ω ∩ S
      · have hF₁_nn : 0 ≤ F₁ η :=
          mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg
            (HeisenbergGroupN.koranyiNorm_nonneg η) _) (Real.rpow_nonneg (abs_nonneg _) _))
            (hf_nonneg η hηS.1)) (Real.rpow_nonneg (hφ_nonneg η hηS.1) _)
        simp only [Φ₁, Set.indicator_of_mem hηS]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hF₁_nn (m / p)) hr₁_pos.le,
          ← Real.rpow_mul hF₁_nn, show m / p * r₁ = 1 by dsimp only [r₁]; field_simp,
          Real.rpow_one]
      · have h0 : Φ₁ η = 0 := by
          simp [Φ₁, Set.indicator_of_notMem hηS, Real.zero_rpow (div_pos hm hp_pos).ne']
        rw [h0, ENNReal.zero_rpow_of_pos hr₁_pos]
        simp [Set.indicator_of_notMem hηS]
    simp_rw [hpow]
    have hset : ∫⁻ η in Ω, ENNReal.ofReal ((Ω ∩ S).indicator F₁ η) =
        ∫⁻ η in Ω ∩ S, ENNReal.ofReal (F₁ η) := by
      rw [← lintegral_indicator hΩ, ← lintegral_indicator (hΩ.inter hS)]
      refine lintegral_congr fun η ↦ ?_
      by_cases hηΩ : η ∈ Ω <;> by_cases hηS : η ∈ S <;> simp [hηΩ, hηS]
    rw [hset, show (1 : ℝ) / r₁ = m / p by dsimp only [r₁]; field_simp]
  have h2_eq : (∫⁻ η in Ω, Φ₂ η ^ r₂) ^ (1 / r₂) =
      (∫⁻ η in Ω, ENNReal.ofReal (F₂ η)) ^ (1 / r₂) := by
    congr 1
    refine setLIntegral_congr_fun hΩ fun η hηΩ ↦ ?_
    have hF₂_nn : 0 ≤ F₂ η :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
        (Real.rpow_nonneg (hf_nonneg η hηΩ) _)) (Real.rpow_nonneg (hg_nonneg η hηΩ) _)
    dsimp only [Φ₂]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hF₂_nn (1 / r₂)) hr₂_pos.le,
      ← Real.rpow_mul hF₂_nn, one_div_mul_cancel hr₂_pos.ne', Real.rpow_one]
  calc ∫⁻ η in Ω, ENNReal.ofReal (|u η| ^ m * f η ^ r * φ η ^ (b - 1) * g η)
      ≤ ∫⁻ η in Ω, (Φ₁ * Φ₂) η := lintegral_mono_ae hpt
    _ ≤ (∫⁻ η in Ω, Φ₁ η ^ r₁) ^ (1 / r₁) * (∫⁻ η in Ω, Φ₂ η ^ r₂) ^ (1 / r₂) := hholder
    _ = (∫⁻ η in Ω ∩ S, ENNReal.ofReal (F₁ η)) ^ (m / p) *
          (∫⁻ η in Ω, ENNReal.ofReal (F₂ η)) ^ (1 / r₂) := by rw [h1_eq, h2_eq]

private theorem integral_weighted_rpow_mul_le_aux {N : ℕ} {Ω S : Set (HeisenbergGroupN N)}
    (hΩ : MeasurableSet Ω) (hS : MeasurableSet S)
    {u f φ g : HeisenbergGroupN N → ℝ} {p m γ b r : ℝ}
    (hm : 0 < m) (hp : m < p) (hb : p / (p - m) ≤ b) (hr_nonneg : 0 ≤ r)
    (hf_nonneg : ∀ η ∈ Ω, 0 ≤ f η) (hf_pos : r = 0 → ∀ η ∈ Ω, 0 < f η)
    (hφ_nonneg : ∀ η ∈ Ω, 0 ≤ φ η) (hφ_le_one : ∀ η ∈ Ω, φ η ≤ 1)
    (hg_nonneg : ∀ η ∈ Ω, 0 ≤ g η) (hsupp : ∀ η ∈ Ω, g η ≠ 0 → η ∈ S)
    (hint1 : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * f η * φ η ^ b)
      (Ω ∩ S) volume)
    (hint2 : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
        f η ^ (1 - p / (p - m) + r * (p / (p - m))) * g η ^ (p / (p - m)))
      Ω volume) :
    ∫ η in Ω, |u η| ^ m * f η ^ r * φ η ^ (b - 1) * g η ≤
      weightedSolutionIntegral (Ω ∩ S) p γ u f φ b ^ (m / p) *
        (∫ η in Ω,
          HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
            f η ^ (1 - p / (p - m) + r * (p / (p - m))) * g η ^ (p / (p - m))) ^
              (1 / (p / (p - m))) := by
  have hp_pos : 0 < p := hm.trans hp
  have hr₂_nn : 0 ≤ 1 / (p / (p - m)) :=
    one_div_nonneg.mpr (div_nonneg hp_pos.le (sub_nonneg.mpr hp.le))
  let h : HeisenbergGroupN N → ℝ := fun η ↦ |u η| ^ m * f η ^ r * φ η ^ (b - 1) * g η
  let F₁ : HeisenbergGroupN N → ℝ := fun η ↦
    HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * f η * φ η ^ b
  let F₂ : HeisenbergGroupN N → ℝ := fun η ↦
    HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
      f η ^ (1 - p / (p - m) + r * (p / (p - m))) * g η ^ (p / (p - m))
  have hF₁_nn : 0 ≤ᵐ[volume.restrict (Ω ∩ S)] F₁ := by
    filter_upwards [ae_restrict_mem (hΩ.inter hS)] with η hη
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg
      (HeisenbergGroupN.koranyiNorm_nonneg η) _) (Real.rpow_nonneg (abs_nonneg _) _))
      (hf_nonneg η hη.1)) (Real.rpow_nonneg (hφ_nonneg η hη.1) _)
  have hF₂_nn : 0 ≤ᵐ[volume.restrict Ω] F₂ := by
    filter_upwards [ae_restrict_mem hΩ] with η hη
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg η) _)
      (Real.rpow_nonneg (hf_nonneg η hη) _)) (Real.rpow_nonneg (hg_nonneg η hη) _)
  have hI₁_eq : weightedSolutionIntegral (Ω ∩ S) p γ u f φ b =
      ENNReal.toReal (∫⁻ η in Ω ∩ S, ENNReal.ofReal (F₁ η)) :=
    integral_eq_lintegral_of_nonneg_ae hF₁_nn hint1.aestronglyMeasurable
  have hI₂_eq : ∫ η in Ω, F₂ η = ENNReal.toReal (∫⁻ η in Ω, ENNReal.ofReal (F₂ η)) :=
    integral_eq_lintegral_of_nonneg_ae hF₂_nn hint2.aestronglyMeasurable
  by_cases hh_int : IntegrableOn h Ω volume
  · have hh_nn : 0 ≤ᵐ[volume.restrict Ω] h := by
      filter_upwards [ae_restrict_mem hΩ] with η hη
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (hf_nonneg η hη) _)) (Real.rpow_nonneg (hφ_nonneg η hη) _))
        (hg_nonneg η hη)
    rw [integral_eq_lintegral_of_nonneg_ae hh_nn hh_int.aestronglyMeasurable, hI₁_eq, hI₂_eq]
    have hlin := lintegral_weighted_rpow_mul_le hΩ hS hm hp hb hr_nonneg hf_nonneg hf_pos
      hφ_nonneg hφ_le_one hg_nonneg hsupp hint1.aestronglyMeasurable hint2.aestronglyMeasurable
    have hfin1 : ∫⁻ η in Ω ∩ S, ENNReal.ofReal (F₁ η) < ⊤ :=
      lt_of_le_of_lt (setLIntegral_mono' (hΩ.inter hS) fun η hη ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg
          (HeisenbergGroupN.koranyiNorm_nonneg η) _) (Real.rpow_nonneg (abs_nonneg _) _))
          (hf_nonneg η hη.1)) (Real.rpow_nonneg (hφ_nonneg η hη.1) _))]) hint1.2
    have hfin2 : ∫⁻ η in Ω, ENNReal.ofReal (F₂ η) < ⊤ :=
      lt_of_le_of_lt (setLIntegral_mono' hΩ fun η hη ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (mul_nonneg (Real.rpow_nonneg
          (HeisenbergGroupN.koranyiNorm_nonneg η) _) (Real.rpow_nonneg (hf_nonneg η hη) _))
          (Real.rpow_nonneg (hg_nonneg η hη) _))]) hint2.2
    have hprod_ne_top : (∫⁻ η in Ω ∩ S, ENNReal.ofReal (F₁ η)) ^ (m / p) *
        (∫⁻ η in Ω, ENNReal.ofReal (F₂ η)) ^ (1 / (p / (p - m))) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (div_pos hm hp_pos).le hfin1.ne)
        (ENNReal.rpow_ne_top_of_nonneg hr₂_nn hfin2.ne)
    calc ENNReal.toReal (∫⁻ η in Ω, ENNReal.ofReal (h η))
        ≤ ENNReal.toReal ((∫⁻ η in Ω ∩ S, ENNReal.ofReal (F₁ η)) ^ (m / p) *
            (∫⁻ η in Ω, ENNReal.ofReal (F₂ η)) ^ (1 / (p / (p - m)))) :=
          ENNReal.toReal_mono hprod_ne_top hlin
      _ = (∫⁻ η in Ω ∩ S, ENNReal.ofReal (F₁ η)).toReal ^ (m / p) *
            (∫⁻ η in Ω, ENNReal.ofReal (F₂ η)).toReal ^ (1 / (p / (p - m))) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_rpow]
  · rw [integral_undef hh_int]
    exact mul_nonneg (Real.rpow_nonneg
      (weightedSolutionIntegral_nonneg (hΩ.inter hS) p γ u (fun η hη ↦ hf_nonneg η hη.1)
        (fun η hη ↦ hφ_nonneg η hη.1) b) _)
      (Real.rpow_nonneg (integral_nonneg_of_ae hF₂_nn) _)

private theorem integrableOn_weighted_rpow_mul {N : ℕ} {Ω S : Set (HeisenbergGroupN N)}
    (hΩ : MeasurableSet Ω) (hS : MeasurableSet S)
    {u f φ g : HeisenbergGroupN N → ℝ} {p m γ b r : ℝ}
    (hm : 0 < m) (hp : m < p) (hb : p / (p - m) ≤ b) (hr_nonneg : 0 ≤ r)
    (hf_nonneg : ∀ η ∈ Ω, 0 ≤ f η) (hf_pos : r = 0 → ∀ η ∈ Ω, 0 < f η)
    (hφ_nonneg : ∀ η ∈ Ω, 0 ≤ φ η) (hφ_le_one : ∀ η ∈ Ω, φ η ≤ 1)
    (hg_nonneg : ∀ η ∈ Ω, 0 ≤ g η) (hsupp : ∀ η ∈ Ω, g η ≠ 0 → η ∈ S)
    (haesm : AEStronglyMeasurable
      (fun η ↦ |u η| ^ m * f η ^ r * φ η ^ (b - 1) * g η) (volume.restrict Ω))
    (hint1 : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * f η * φ η ^ b)
      (Ω ∩ S) volume)
    (hint2 : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
        f η ^ (1 - p / (p - m) + r * (p / (p - m))) * g η ^ (p / (p - m)))
      Ω volume) :
    IntegrableOn (fun η ↦ |u η| ^ m * f η ^ r * φ η ^ (b - 1) * g η) Ω volume := by
  have hp_pos : 0 < p := hm.trans hp
  have hr₂_nn : 0 ≤ 1 / (p / (p - m)) :=
    one_div_nonneg.mpr (div_nonneg hp_pos.le (sub_nonneg.mpr hp.le))
  have hlin := lintegral_weighted_rpow_mul_le hΩ hS hm hp hb hr_nonneg hf_nonneg hf_pos
    hφ_nonneg hφ_le_one hg_nonneg hsupp hint1.aestronglyMeasurable hint2.aestronglyMeasurable
  have hfin1 : ∫⁻ η in Ω ∩ S, ENNReal.ofReal
      (HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * f η * φ η ^ b) < ⊤ :=
    lt_of_le_of_lt (setLIntegral_mono' (hΩ.inter hS) fun η hη ↦ by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg
        (HeisenbergGroupN.koranyiNorm_nonneg η) _) (Real.rpow_nonneg (abs_nonneg _) _))
        (hf_nonneg η hη.1)) (Real.rpow_nonneg (hφ_nonneg η hη.1) _))]) hint1.2
  have hfin2 : ∫⁻ η in Ω, ENNReal.ofReal
      (HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
        f η ^ (1 - p / (p - m) + r * (p / (p - m))) * g η ^ (p / (p - m))) < ⊤ :=
    lt_of_le_of_lt (setLIntegral_mono' hΩ fun η hη ↦ by
      rw [Real.eNorm_eq_ofReal (mul_nonneg (mul_nonneg (Real.rpow_nonneg
        (HeisenbergGroupN.koranyiNorm_nonneg η) _) (Real.rpow_nonneg (hf_nonneg η hη) _))
        (Real.rpow_nonneg (hg_nonneg η hη) _))]) hint2.2
  refine ⟨haesm, ?_⟩
  unfold HasFiniteIntegral
  rw [setLIntegral_congr_fun hΩ fun η hη ↦ Real.eNorm_eq_ofReal (mul_nonneg (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hf_nonneg η hη) _))
    (Real.rpow_nonneg (hφ_nonneg η hη) _)) (hg_nonneg η hη))]
  exact lt_of_le_of_lt hlin (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (div_pos hm hp_pos).le hfin1.ne)
    (ENNReal.rpow_lt_top_of_nonneg hr₂_nn hfin2.ne))

/-- Weighted Hölder inequality (`\eqref{es-4}`, `\eqref{es-5}` first term): for $0 < m < p$,
$\lambda = \frac{p}{p - m}$, $b \ge \lambda$, $0 \le \varphi \le 1$, and
$S \supseteq \{\eta \in \Omega \mid g(\eta) \ne 0\}$,
$$\int_\Omega |u|^m f \varphi^{b-1} g \, d\eta \le
  \left(\int_{\Omega \cap S} |\eta|_{\mathbb{H}}^\gamma |u|^p f \varphi^b \, d\eta\right)^{m/p}
  \left(\int_\Omega |\eta|_{\mathbb{H}}^{(1-\lambda)\gamma}
    f g^\lambda \, d\eta\right)^{1/\lambda}.$$ -/
theorem integral_weighted_rpow_mul_le {N : ℕ} {Ω S : Set (HeisenbergGroupN N)}
    (hΩ : MeasurableSet Ω) (hS : MeasurableSet S)
    {u f φ g : HeisenbergGroupN N → ℝ} {p m γ b : ℝ}
    (hm : 0 < m) (hp : m < p) (hb : p / (p - m) ≤ b)
    (hf_nonneg : ∀ η ∈ Ω, 0 ≤ f η)
    (hφ_nonneg : ∀ η ∈ Ω, 0 ≤ φ η) (hφ_le_one : ∀ η ∈ Ω, φ η ≤ 1)
    (hg_nonneg : ∀ η ∈ Ω, 0 ≤ g η) (hsupp : ∀ η ∈ Ω, g η ≠ 0 → η ∈ S)
    (hint1 : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * f η * φ η ^ b)
      (Ω ∩ S) volume)
    (hint2 : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
        f η * g η ^ (p / (p - m))) Ω volume) :
    ∫ η in Ω, |u η| ^ m * f η * φ η ^ (b - 1) * g η ≤
      weightedSolutionIntegral (Ω ∩ S) p γ u f φ b ^ (m / p) *
        (∫ η in Ω,
          HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
            f η * g η ^ (p / (p - m))) ^ (1 / (p / (p - m))) := by
  have hint2' : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
        f η ^ (1 - p / (p - m) + 1 * (p / (p - m))) * g η ^ (p / (p - m))) Ω volume := by
    convert hint2 using 2 with η; ring_nf; rw [Real.rpow_one]; ring
  simpa only [Real.rpow_one, one_mul, show 1 - p / (p - m) + p / (p - m) = 1 by ring] using
    integral_weighted_rpow_mul_le_aux hΩ hS hm hp hb zero_le_one hf_nonneg
      (fun h0 ↦ absurd h0 one_ne_zero) hφ_nonneg hφ_le_one hg_nonneg hsupp hint1 hint2'

/-- Weighted Hölder inequality (`\eqref{es-4}`, `\eqref{es-5}` second term): for $0 < m < p$,
$\lambda = \frac{p}{p - m}$, $b \ge \lambda$, $0 < f$ on $\Omega$, $0 \le \varphi \le 1$, and
$S \supseteq \{\eta \in \Omega \mid g(\eta) \ne 0\}$,
$$\int_\Omega |u|^m \varphi^{b-1} g \, d\eta \le
  \left(\int_{\Omega \cap S} |\eta|_{\mathbb{H}}^\gamma |u|^p f \varphi^b \, d\eta\right)^{m/p}
  \left(\int_\Omega |\eta|_{\mathbb{H}}^{(1-\lambda)\gamma}
    f^{1-\lambda} g^\lambda \, d\eta\right)^{1/\lambda}.$$ -/
theorem integral_rpow_mul_le_weighted {N : ℕ} {Ω S : Set (HeisenbergGroupN N)}
    (hΩ : MeasurableSet Ω) (hS : MeasurableSet S)
    {u f φ g : HeisenbergGroupN N → ℝ} {p m γ b : ℝ}
    (hm : 0 < m) (hp : m < p) (hb : p / (p - m) ≤ b)
    (hf_pos : ∀ η ∈ Ω, 0 < f η)
    (hφ_nonneg : ∀ η ∈ Ω, 0 ≤ φ η) (hφ_le_one : ∀ η ∈ Ω, φ η ≤ 1)
    (hg_nonneg : ∀ η ∈ Ω, 0 ≤ g η) (hsupp : ∀ η ∈ Ω, g η ≠ 0 → η ∈ S)
    (hint1 : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * f η * φ η ^ b)
      (Ω ∩ S) volume)
    (hint2 : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
        f η ^ (1 - p / (p - m)) * g η ^ (p / (p - m))) Ω volume) :
    ∫ η in Ω, |u η| ^ m * φ η ^ (b - 1) * g η ≤
      weightedSolutionIntegral (Ω ∩ S) p γ u f φ b ^ (m / p) *
        (∫ η in Ω,
          HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
            f η ^ (1 - p / (p - m)) * g η ^ (p / (p - m))) ^ (1 / (p / (p - m))) := by
  have hint2' : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - p / (p - m)) * γ) *
        f η ^ (1 - p / (p - m) + 0 * (p / (p - m))) * g η ^ (p / (p - m))) Ω volume := by
    simpa only [zero_mul, add_zero] using hint2
  simpa only [Real.rpow_zero, mul_one, zero_mul, add_zero] using
    integral_weighted_rpow_mul_le_aux hΩ hS hm hp hb le_rfl (fun η hη ↦ (hf_pos η hη).le)
      (fun _ ↦ hf_pos) hφ_nonneg hφ_le_one hg_nonneg hsupp hint1 hint2'

end WeightedHolder

/-! ### 2. Algebraic Coupled Power Decoupling -/

section CoupledDecoupling

private theorem coupled_rpow_decoupling_left {I J C₁ C₂ A₁ A₂ θ₁ θ₂ : ℝ}
    (hI : 0 ≤ I) (hJ : 0 ≤ J) (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) (hA1 : 0 ≤ A₁) (hA2 : 0 ≤ A₂)
    (hθ1 : 0 < θ₁) (hθ : θ₁ * θ₂ < 1)
    (hIJ : I ≤ C₁ * J ^ θ₁ * A₂) (hJI : J ≤ C₂ * I ^ θ₂ * A₁) :
    I ^ (1 - θ₁ * θ₂) ≤ C₁ * C₂ ^ θ₁ * A₁ ^ θ₁ * A₂ := by
  rcases hI.eq_or_lt with rfl | hI_pos
  · rw [Real.zero_rpow (by linarith : 1 - θ₁ * θ₂ ≠ 0)]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC1 (Real.rpow_nonneg hC2 _))
      (Real.rpow_nonneg hA1 _)) hA2
  · have hJ_pow : J ^ θ₁ ≤ (C₂ * I ^ θ₂ * A₁) ^ θ₁ := Real.rpow_le_rpow hJ hJI hθ1.le
    have hJ_expand : (C₂ * I ^ θ₂ * A₁) ^ θ₁ = C₂ ^ θ₁ * I ^ (θ₁ * θ₂) * A₁ ^ θ₁ := by
      rw [Real.mul_rpow (mul_nonneg hC2 (Real.rpow_nonneg hI_pos.le _)) hA1,
        Real.mul_rpow hC2 (Real.rpow_nonneg hI_pos.le _),
        ← Real.rpow_mul hI_pos.le, mul_comm θ₂ θ₁]
    have hI_le : I ≤ (C₁ * C₂ ^ θ₁ * A₁ ^ θ₁ * A₂) * I ^ (θ₁ * θ₂) := by
      calc I ≤ C₁ * J ^ θ₁ * A₂ := hIJ
        _ ≤ C₁ * (C₂ ^ θ₁ * I ^ (θ₁ * θ₂) * A₁ ^ θ₁) * A₂ := by rw [← hJ_expand]; gcongr
        _ = (C₁ * C₂ ^ θ₁ * A₁ ^ θ₁ * A₂) * I ^ (θ₁ * θ₂) := by ring
    have hI_split : I = I ^ (1 - θ₁ * θ₂) * I ^ (θ₁ * θ₂) := by
      conv_lhs =>
        rw [show I = I ^ (1 : ℝ) from (Real.rpow_one I).symm,
          show (1 : ℝ) = (1 - θ₁ * θ₂) + θ₁ * θ₂ by ring, Real.rpow_add hI_pos]
    conv_lhs at hI_le => rw [hI_split]
    exact le_of_mul_le_mul_right hI_le (Real.rpow_pos_of_pos hI_pos _)

/-- Algebraic decoupling of coupled power inequalities: if $0 \le I, J$,
$I \le C_1 J^{\theta_1} A_2$, and $J \le C_2 I^{\theta_2} A_1$ with $\theta_1, \theta_2 > 0$ and
$\theta_1 \theta_2 < 1$, then
$$I^{1 - \theta_1 \theta_2} \le C_1 C_2^{\theta_1} A_1^{\theta_1} A_2, \qquad
  J^{1 - \theta_1 \theta_2} \le C_1^{\theta_2} C_2 A_1 A_2^{\theta_2}.$$ -/
theorem coupled_rpow_decoupling {I J C₁ C₂ A₁ A₂ θ₁ θ₂ : ℝ}
    (hI : 0 ≤ I) (hJ : 0 ≤ J) (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂) (hA1 : 0 ≤ A₁) (hA2 : 0 ≤ A₂)
    (hθ1 : 0 < θ₁) (hθ2 : 0 < θ₂) (hθ : θ₁ * θ₂ < 1)
    (hIJ : I ≤ C₁ * J ^ θ₁ * A₂) (hJI : J ≤ C₂ * I ^ θ₂ * A₁) :
    I ^ (1 - θ₁ * θ₂) ≤ C₁ * C₂ ^ θ₁ * A₁ ^ θ₁ * A₂ ∧
      J ^ (1 - θ₁ * θ₂) ≤ C₁ ^ θ₂ * C₂ * A₁ * A₂ ^ θ₂ := by
  refine ⟨coupled_rpow_decoupling_left hI hJ hC1 hC2 hA1 hA2 hθ1 hθ hIJ hJI, ?_⟩
  have h2 := coupled_rpow_decoupling_left hJ hI hC2 hC1 hA2 hA1 hθ2 (by rwa [mul_comm]) hJI hIJ
  rw [mul_comm θ₂ θ₁] at h2
  convert h2 using 1
  ring

end CoupledDecoupling

/-! ### 3. General Coupled and Decoupled A Priori Estimates (Lemma 2.2) -/

section APrioriGeneral

/-- Outside the topological support of $|\nabla_{\mathrm{H}} \varphi|$, the sub-Laplacian
$\Delta_{\mathbb{H}} \varphi$ vanishes identically. -/
theorem subLaplacian_eq_zero_of_notMem_tsupport_horizGradNorm {N : ℕ}
    {φ : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hη : η ∉ tsupport (horizGradNorm φ)) :
    HeisenbergGroupN.subLaplacian φ η = 0 := by
  have hopen : IsOpen (tsupport (horizGradNorm φ))ᶜ := (isClosed_tsupport _).isOpen_compl
  have hzero_on : ∀ ζ ∈ (tsupport (horizGradNorm φ))ᶜ, horizGradNorm φ ζ = 0 := fun ζ hζ ↦ by
    by_contra hne; exact hζ (subset_tsupport _ hne)
  have hX_zero : ∀ ζ ∈ (tsupport (horizGradNorm φ))ᶜ, ∀ j : Fin N,
      HeisenbergGroupN.leftFieldX j φ ζ = 0 := fun ζ hζ j ↦ by
    have hsq0 : horizGradNormSq φ ζ = 0 := by
      rw [← horizGradNorm_sq, hzero_on ζ hζ, sq, zero_mul]
    have hle : HeisenbergGroupN.leftFieldX j φ ζ ^ 2 ≤ horizGradNormSq φ ζ := by
      rw [horizGradNormSq_def]
      exact (le_add_of_nonneg_right (sq_nonneg _)).trans
        (Finset.single_le_sum (f := fun i ↦ HeisenbergGroupN.leftFieldX i φ ζ ^ 2 +
          HeisenbergGroupN.leftFieldY i φ ζ ^ 2)
          (fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j))
    nlinarith
  have hY_zero : ∀ ζ ∈ (tsupport (horizGradNorm φ))ᶜ, ∀ j : Fin N,
      HeisenbergGroupN.leftFieldY j φ ζ = 0 := fun ζ hζ j ↦ by
    have hsq0 : horizGradNormSq φ ζ = 0 := by
      rw [← horizGradNorm_sq, hzero_on ζ hζ, sq, zero_mul]
    have hle : HeisenbergGroupN.leftFieldY j φ ζ ^ 2 ≤ horizGradNormSq φ ζ := by
      rw [horizGradNormSq_def]
      exact (le_add_of_nonneg_left (sq_nonneg _)).trans
        (Finset.single_le_sum (f := fun i ↦ HeisenbergGroupN.leftFieldX i φ ζ ^ 2 +
          HeisenbergGroupN.leftFieldY i φ ζ ^ 2)
          (fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j))
    nlinarith
  rw [HeisenbergGroupN.subLaplacian_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hXX : HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j φ) η = 0 := by
    rw [HeisenbergGroupN.leftFieldX_def]
    have hcont : Continuous (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) := by
      rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
      have hcomp : HeisenbergGroupN.homeomorphProd ∘
          (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
          fun s : ℝ ↦ (η.x + s • EuclideanSpace.single j 1, η.y,
            η.τ - 2 * inner ℝ (s • EuclideanSpace.single j 1) η.y) := by
        ext s <;>
          [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
            HeisenbergGroupN.mul_τ, inner_zero_right, zero_sub]; ring)]
      rw [hcomp]; fun_prop
    have h0 : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ ∈ (tsupport (horizGradNorm φ))ᶜ := by
      have hmul0 : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
      rwa [hmul0]
    have hev : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldX j φ
        (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [(hcont.continuousAt (x := (0 : ℝ))).eventually (hopen.mem_nhds h0)] with s hs
      exact hX_zero _ hs j
    rw [hev.deriv_eq]; simp
  have hYY : HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j φ) η = 0 := by
    rw [HeisenbergGroupN.leftFieldY_def]
    have hcont : Continuous (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) := by
      rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
      have hcomp : HeisenbergGroupN.homeomorphProd ∘
          (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
          fun s : ℝ ↦ (η.x, η.y + s • EuclideanSpace.single j 1,
            η.τ + 2 * inner ℝ η.x (s • EuclideanSpace.single j 1)) := by
        ext s <;>
          [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
            HeisenbergGroupN.mul_τ, inner_zero_left, sub_zero]; ring)]
      rw [hcomp]; fun_prop
    have h0 : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ ∈ (tsupport (horizGradNorm φ))ᶜ := by
      have hmul0 : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
      rwa [hmul0]
    have hev : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldY j φ
        (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [(hcont.continuousAt (x := (0 : ℝ))).eventually (hopen.mem_nhds h0)] with s hs
      exact hY_zero _ hs j
    rw [hev.deriv_eq]; simp
  rw [hXX, hYY, add_zero]

private abbrev CoordSpace (N : ℕ) :=
  EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ

private theorem leftFieldX_eq_coord {N : ℕ} {g : HeisenbergGroupN N → ℝ} {p : CoordSpace N}
    (hg : DifferentiableAt ℝ (g ∘ HeisenbergGroupN.equivProd.symm) p) (j : Fin N) :
    HeisenbergGroupN.leftFieldX j g (HeisenbergGroupN.equivProd.symm p) =
      fderiv ℝ (g ∘ HeisenbergGroupN.equivProd.symm) p (EuclideanSpace.single j 1, 0, 0) -
        2 * p.2.1 j * fderiv ℝ (g ∘ HeisenbergGroupN.equivProd.symm) p (0, 0, 1) := by
  have hξ : HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p) = p :=
    HeisenbergGroupN.equivProd.apply_symm_apply p
  have hg' : DifferentiableAt ℝ (g ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p)) := by rwa [hξ]
  rw [HeisenbergGroupN.leftFieldX_eq_fderiv j hg',
    HeisenbergGroupN.centralDeriv_eq_fderiv hg', hξ]
  rfl

private theorem leftFieldY_eq_coord {N : ℕ} {g : HeisenbergGroupN N → ℝ} {p : CoordSpace N}
    (hg : DifferentiableAt ℝ (g ∘ HeisenbergGroupN.equivProd.symm) p) (j : Fin N) :
    HeisenbergGroupN.leftFieldY j g (HeisenbergGroupN.equivProd.symm p) =
      fderiv ℝ (g ∘ HeisenbergGroupN.equivProd.symm) p (0, EuclideanSpace.single j 1, 0) +
        2 * p.1 j * fderiv ℝ (g ∘ HeisenbergGroupN.equivProd.symm) p (0, 0, 1) := by
  have hξ : HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p) = p :=
    HeisenbergGroupN.equivProd.apply_symm_apply p
  have hg' : DifferentiableAt ℝ (g ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p)) := by rwa [hξ]
  rw [HeisenbergGroupN.leftFieldY_eq_fderiv j hg',
    HeisenbergGroupN.centralDeriv_eq_fderiv hg', hξ]
  rfl

private theorem continuousAt_horizGradNorm_of_contDiffAt {N : ℕ} {g : HeisenbergGroupN N → ℝ}
    {η : HeisenbergGroupN N}
    (hg : ContDiffAt ℝ 2 (g ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η)) :
    ContinuousAt (horizGradNorm g) η := by
  let G := g ∘ HeisenbergGroupN.equivProd.symm
  obtain ⟨u, hu, h'u⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  rcases _root_.mem_nhds_iff.mp hu with ⟨v, hv, hv_open, hpv⟩
  have hG' : ContinuousAt (fderiv ℝ G) (HeisenbergGroupN.equivProd η) :=
    (hg.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hX_cont : ∀ j : Fin N, ContinuousAt (HeisenbergGroupN.leftFieldX j g) η := fun j ↦ by
    have hev : (HeisenbergGroupN.leftFieldX j g ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[
        𝓝 (HeisenbergGroupN.equivProd η)]
        fun p : CoordSpace N ↦
          fderiv ℝ G p (EuclideanSpace.single j 1, 0, 0) -
            2 * p.2.1 j * fderiv ℝ G p (0, 0, 1) := by
      filter_upwards [hv_open.mem_nhds hpv] with p hp
      exact leftFieldX_eq_coord
        (((h'u.mono hv p hp).contDiffAt (hv_open.mem_nhds hp)).differentiableAt two_ne_zero) j
    have hc : ContinuousAt (fun p : CoordSpace N ↦
        fderiv ℝ G p (EuclideanSpace.single j 1, 0, 0) -
          2 * p.2.1 j * fderiv ℝ G p (0, 0, 1)) (HeisenbergGroupN.equivProd η) :=
      (hG'.clm_apply continuousAt_const).sub
        ((continuousAt_const.mul ((EuclideanSpace.proj j).continuous.continuousAt.comp
          (continuous_fst.comp continuous_snd).continuousAt)).mul
          (hG'.clm_apply continuousAt_const))
    have hcomp : HeisenbergGroupN.leftFieldX j g =
        (HeisenbergGroupN.leftFieldX j g ∘ HeisenbergGroupN.equivProd.symm) ∘
          HeisenbergGroupN.homeomorphProd := by ext ξ; rfl
    rw [hcomp]
    exact (hc.congr hev.symm).comp HeisenbergGroupN.homeomorphProd.continuous.continuousAt
  have hY_cont : ∀ j : Fin N, ContinuousAt (HeisenbergGroupN.leftFieldY j g) η := fun j ↦ by
    have hev : (HeisenbergGroupN.leftFieldY j g ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[
        𝓝 (HeisenbergGroupN.equivProd η)]
        fun p : CoordSpace N ↦
          fderiv ℝ G p (0, EuclideanSpace.single j 1, 0) +
            2 * p.1 j * fderiv ℝ G p (0, 0, 1) := by
      filter_upwards [hv_open.mem_nhds hpv] with p hp
      exact leftFieldY_eq_coord
        (((h'u.mono hv p hp).contDiffAt (hv_open.mem_nhds hp)).differentiableAt two_ne_zero) j
    have hc : ContinuousAt (fun p : CoordSpace N ↦
        fderiv ℝ G p (0, EuclideanSpace.single j 1, 0) +
          2 * p.1 j * fderiv ℝ G p (0, 0, 1)) (HeisenbergGroupN.equivProd η) :=
      (hG'.clm_apply continuousAt_const).add
        ((continuousAt_const.mul ((EuclideanSpace.proj j).continuous.continuousAt.comp
          continuous_fst.continuousAt)).mul
          (hG'.clm_apply continuousAt_const))
    have hcomp : HeisenbergGroupN.leftFieldY j g =
        (HeisenbergGroupN.leftFieldY j g ∘ HeisenbergGroupN.equivProd.symm) ∘
          HeisenbergGroupN.homeomorphProd := by ext ξ; rfl
    rw [hcomp]
    exact (hc.congr hev.symm).comp HeisenbergGroupN.homeomorphProd.continuous.continuousAt
  change ContinuousAt (fun ξ ↦ horizGradNorm g ξ) η
  simp_rw [horizGradNorm_def, horizGradNormSq_def]
  refine Continuous.continuousAt Real.continuous_sqrt |>.comp ?_
  have hsum : ∀ s : Finset (Fin N), ContinuousAt
      (fun ξ ↦ ∑ j ∈ s, (HeisenbergGroupN.leftFieldX j g ξ ^ 2 +
        HeisenbergGroupN.leftFieldY j g ξ ^ 2)) η := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuousAt_const]
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (((hX_cont j).pow 2).add ((hY_cont j).pow 2)).add ih
  exact hsum Finset.univ

private theorem continuous_subLaplacian_of_contDiff {N : ℕ} {φ : HeisenbergGroupN N → ℝ}
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm)) :
    Continuous (HeisenbergGroupN.subLaplacian φ) := by
  let F := φ ∘ HeisenbergGroupN.equivProd.symm
  have hev : Continuous (fun η : HeisenbergGroupN N ↦
      fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)) :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous.comp
      HeisenbergGroupN.homeomorphProd.continuous
  have happ : ∀ u v, Continuous (fun η : HeisenbergGroupN N ↦
      fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) u v) := fun u v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp
      (((ContinuousLinearMap.apply ℝ _ u).continuous).comp hev)
  have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
    continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
  have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
    continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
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
  have h1 : Continuous (fun η : HeisenbergGroupN N ↦ ∑ j : Fin N,
      (fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))) := by
    have : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
          fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0)) :=
      fun _ ↦ (happ _ _).add (happ _ _)
    fun_prop
  have h3 : Continuous (fun η : HeisenbergGroupN N ↦ ∑ j : Fin N,
      (η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
        η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (EuclideanSpace.single j 1, 0, 0) (0, 0, 1))) := by
    have : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
        η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
          η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (EuclideanSpace.single j 1, 0, 0) (0, 0, 1)) := fun j ↦
      (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hx).mul (happ _ _)).sub
        (((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hy).mul (happ _ _))
    fun_prop
  exact (h1.add ((continuous_const.mul ((hx.norm.pow 2).add (hy.norm.pow 2))).mul
    (happ _ _))).add (continuous_const.mul h3)

/-- First coupled component bound (`\eqref{es-4}` of Lemma 2.2): testing the first weak
differential inequality against $\psi = f \varphi^b$ bounds $I$ in terms of $J_S^{m_1 / q}$ and
$K_2 + L_2$. -/
theorem aPriori_coupled_component_I {N : ℕ} {Ω S : Set (HeisenbergGroupN N)}
    (hΩ : IsOpen Ω) (hS_meas : MeasurableSet S)
    {u v f φ : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b : ℝ}
    (hsol : IsWeakSolution Ω p q m₁ m₂ γ₁ γ₂ u v) (hm₁ : 0 < m₁) (hq : m₁ < q)
    (hb : max (conjugateExp1 p m₂) (conjugateExp2 q m₁) + 3 ≤ b)
    (hu_nonneg : ∀ η ∈ Ω, 0 ≤ u η)
    (hf_contDiff : ∀ η ∈ Ω,
      ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (hf_pos : ∀ η ∈ Ω, 0 < f η) (hf_sub : ∀ η ∈ Ω, 0 ≤ HeisenbergGroupN.subLaplacian f η)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) (hφ_le_one : ∀ η, φ η ≤ 1)
    (hψ : IsAdmissibleTest Ω (fun η ↦ f η * φ η ^ b))
    (hS_grad : ∀ η ∈ Ω, horizGradNorm φ η ≠ 0 → η ∈ S)
    (hS_lap : ∀ η ∈ Ω, HeisenbergGroupN.subLaplacian φ η ≠ 0 → η ∈ S)
    (hK₂ : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
        f η * |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp2 q m₁) Ω volume)
    (hL₂ : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
        f η ^ (1 - conjugateExp2 q m₁) * horizGradNorm f η ^ conjugateExp2 q m₁ *
        horizGradNorm φ η ^ conjugateExp2 q m₁) Ω volume) :
    weightedSolutionIntegral Ω p γ₁ v f φ b ≤
      (2 * b) * weightedSolutionIntegral (Ω ∩ S) q γ₂ u f φ b ^ (m₁ / q) *
        (laplacianKernelNorm Ω (conjugateExp2 q m₁) γ₂ f φ +
          gradKernelNorm Ω (conjugateExp2 q m₁) γ₂ f φ) := by
  have hlam₂_gt : 1 < conjugateExp2 q m₁ := one_lt_conjugateExp2 hm₁ hq
  have hlam₂_le_b : conjugateExp2 q m₁ ≤ b := le_trans (le_max_right _ _) (by linarith)
  have hb_ge3 : 3 ≤ b := by
    have : 1 ≤ max (conjugateExp1 p m₂) (conjugateExp2 q m₁) :=
      le_trans hlam₂_gt.le (le_max_right _ _)
    linarith
  have hb_pos : 0 < b := by linarith
  let ψ : HeisenbergGroupN N → ℝ := fun η ↦ f η * φ η ^ b
  have hint_u_S : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * f η * φ η ^ b)
      (Ω ∩ S) volume := by
    have h1 : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * ψ η) (Ω ∩ S) volume :=
      (hsol.integrableOn_u ψ hψ).mono_set Set.inter_subset_left
    refine h1.congr_fun (fun η _ ↦ ?_) (hΩ.measurableSet.inter hS_meas)
    dsimp only [ψ]; ring
  let T₁ : HeisenbergGroupN N → ℝ := fun η ↦
    |u η| ^ m₁ * f η * φ η ^ (b - 1) * |HeisenbergGroupN.subLaplacian φ η|
  let T₂ : HeisenbergGroupN N → ℝ := fun η ↦
    |u η| ^ m₁ * φ η ^ (b - 1) * (horizGradNorm f η * horizGradNorm φ η)
  have hL₂' : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - q / (q - m₁)) * γ₂) *
        f η ^ (1 - q / (q - m₁)) *
        (horizGradNorm f η * horizGradNorm φ η) ^ (q / (q - m₁))) Ω volume := by
    refine hL₂.congr_fun (fun η _ ↦ ?_) hΩ.measurableSet
    dsimp only [conjugateExp2_def]
    rw [Real.mul_rpow (horizGradNorm_nonneg f η) (horizGradNorm_nonneg φ η)]; ring
  have hφ_cont : Continuous φ := by
    have hcomp : φ = (φ ∘ HeisenbergGroupN.equivProd.symm) ∘ HeisenbergGroupN.homeomorphProd := by
      ext ξ; rfl
    rw [hcomp]; exact hφ.continuous.comp HeisenbergGroupN.homeomorphProd.continuous
  have hT₁_int : IntegrableOn T₁ Ω volume := by
    have haesm : AEStronglyMeasurable
        (fun η ↦ |u η| ^ m₁ * f η ^ (1 : ℝ) * φ η ^ (b - 1) *
          |HeisenbergGroupN.subLaplacian φ η|) (volume.restrict Ω) := by
      have hu_m := (hsol.u_mem.1.norm.aemeasurable.pow_const m₁).aestronglyMeasurable
      have hf_cont : ContinuousOn f Ω := fun η hη ↦ by
        have hcomp : f = (f ∘ HeisenbergGroupN.equivProd.symm) ∘
            HeisenbergGroupN.homeomorphProd := by ext ξ; rfl
        rw [hcomp]
        exact (hf_contDiff η hη).continuousAt.continuousWithinAt.comp
          HeisenbergGroupN.homeomorphProd.continuous.continuousWithinAt
          (Set.mapsTo_image _ _)
      have hT₁_aesm : AEStronglyMeasurable T₁ (volume.restrict Ω) :=
        ((hu_m.mul (hf_cont.aestronglyMeasurable hΩ.measurableSet)).mul
          ((hφ_cont.measurable.pow_const (b - 1)).aestronglyMeasurable)).mul
          (continuous_subLaplacian_of_contDiff hφ).measurable.norm.aestronglyMeasurable
      simpa only [T₁, Real.rpow_one] using hT₁_aesm
    have hK₂' : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - q / (q - m₁)) * γ₂) *
          f η ^ (1 - q / (q - m₁) + 1 * (q / (q - m₁))) *
          |HeisenbergGroupN.subLaplacian φ η| ^ (q / (q - m₁))) Ω volume := by
      convert hK₂ using 2 with η
      dsimp only [conjugateExp2_def]; ring_nf; rw [Real.rpow_one]; ring
    simpa only [T₁, Real.rpow_one] using integrableOn_weighted_rpow_mul
      hΩ.measurableSet hS_meas hm₁ hq hlam₂_le_b zero_le_one
      (fun η hη ↦ (hf_pos η hη).le) (fun h0 ↦ absurd h0 one_ne_zero)
      (fun η _ ↦ hφ_nonneg η) (fun η _ ↦ hφ_le_one η) (fun η _ ↦ abs_nonneg _)
      (fun η hη hg ↦ hS_lap η hη (abs_ne_zero.mp hg)) haesm hint_u_S hK₂'
  have hT₂_int : IntegrableOn T₂ Ω volume := by
    have haesm : AEStronglyMeasurable
        (fun η ↦ |u η| ^ m₁ * f η ^ (0 : ℝ) * φ η ^ (b - 1) *
          (horizGradNorm f η * horizGradNorm φ η)) (volume.restrict Ω) := by
      have hu_m := (hsol.u_mem.1.norm.aemeasurable.pow_const m₁).aestronglyMeasurable
      have hgrad_f : AEStronglyMeasurable (horizGradNorm f) (volume.restrict Ω) :=
        ContinuousOn.aestronglyMeasurable (fun η hη ↦
          (continuousAt_horizGradNorm_of_contDiffAt (hf_contDiff η hη)).continuousWithinAt)
          hΩ.measurableSet
      have hgrad_φ : Measurable (horizGradNorm φ) :=
        (continuous_iff_continuousAt.mpr fun η ↦
          continuousAt_horizGradNorm_of_contDiffAt hφ.contDiffAt).measurable
      have hT₂_aesm : AEStronglyMeasurable T₂ (volume.restrict Ω) :=
        (hu_m.mul ((hφ_cont.measurable.pow_const (b - 1)).aestronglyMeasurable)).mul
          (hgrad_f.mul hgrad_φ.aestronglyMeasurable)
      simpa only [T₂, Real.rpow_zero, mul_one] using hT₂_aesm
    have hL₂'' : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - q / (q - m₁)) * γ₂) *
          f η ^ (1 - q / (q - m₁) + 0 * (q / (q - m₁))) *
          (horizGradNorm f η * horizGradNorm φ η) ^ (q / (q - m₁))) Ω volume := by
      simpa only [zero_mul, add_zero] using hL₂'
    simpa only [T₂, Real.rpow_zero, mul_one] using integrableOn_weighted_rpow_mul
      hΩ.measurableSet hS_meas hm₁ hq hlam₂_le_b le_rfl
      (fun η hη ↦ (hf_pos η hη).le) (fun _ ↦ hf_pos)
      (fun η _ ↦ hφ_nonneg η) (fun η _ ↦ hφ_le_one η)
      (fun η _ ↦ mul_nonneg (horizGradNorm_nonneg f η) (horizGradNorm_nonneg φ η))
      (fun η hη hg ↦ hS_grad η hη (right_ne_zero_of_mul hg)) haesm hint_u_S hL₂''
  have hpt_bound : ∀ η ∈ Ω,
      -(signedRpow (u η) m₁ * HeisenbergGroupN.subLaplacian ψ η) ≤ b * T₁ η + 2 * b * T₂ η := by
    intro η hη
    have hsr : signedRpow (u η) m₁ = |u η| ^ m₁ := by
      rw [signedRpow_of_nonneg (hu_nonneg η hη) hm₁, abs_of_nonneg (hu_nonneg η hη)]
    have hsub_ge := subLaplacian_mul_rpow_ge (hf_contDiff η hη) (hf_pos η hη).le (hf_sub η hη)
      hφ hφ_nonneg hb_ge3
    have hmul_le : |u η| ^ m₁ *
        (b * f η * φ η ^ (b - 1) * HeisenbergGroupN.subLaplacian φ η +
          2 * b * φ η ^ (b - 1) * horizGradInner f φ η) ≤
        signedRpow (u η) m₁ * HeisenbergGroupN.subLaplacian ψ η := by
      rw [hsr]; exact mul_le_mul_of_nonneg_left hsub_ge (Real.rpow_nonneg (abs_nonneg _) _)
    have hcs := neg_le_abs (horizGradInner f φ η) |>.trans (abs_horizGradInner_le f φ η)
    have hlap_neg : -HeisenbergGroupN.subLaplacian φ η ≤ |HeisenbergGroupN.subLaplacian φ η| :=
      neg_le_abs _
    have h1 : |u η| ^ m₁ * (b * f η * φ η ^ (b - 1) * (-HeisenbergGroupN.subLaplacian φ η)) ≤
        b * T₁ η := by
      have hnn : 0 ≤ b * (|u η| ^ m₁ * f η * φ η ^ (b - 1)) :=
        mul_nonneg hb_pos.le (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (hf_pos η hη).le) (Real.rpow_nonneg (hφ_nonneg η) _))
      calc |u η| ^ m₁ * (b * f η * φ η ^ (b - 1) * (-HeisenbergGroupN.subLaplacian φ η))
          = b * (|u η| ^ m₁ * f η * φ η ^ (b - 1)) * (-HeisenbergGroupN.subLaplacian φ η) := by
            ring
        _ ≤ b * (|u η| ^ m₁ * f η * φ η ^ (b - 1)) * |HeisenbergGroupN.subLaplacian φ η| :=
            mul_le_mul_of_nonneg_left hlap_neg hnn
        _ = b * T₁ η := by dsimp only [T₁]; ring
    have h2 : |u η| ^ m₁ * (2 * b * φ η ^ (b - 1) * (-horizGradInner f φ η)) ≤ 2 * b * T₂ η := by
      have hnn : 0 ≤ 2 * b * (|u η| ^ m₁ * φ η ^ (b - 1)) :=
        mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (hφ_nonneg η) _))
      calc |u η| ^ m₁ * (2 * b * φ η ^ (b - 1) * (-horizGradInner f φ η))
          = 2 * b * (|u η| ^ m₁ * φ η ^ (b - 1)) * (-horizGradInner f φ η) := by ring
        _ ≤ 2 * b * (|u η| ^ m₁ * φ η ^ (b - 1)) *
              (horizGradNorm f η * horizGradNorm φ η) :=
            mul_le_mul_of_nonneg_left hcs hnn
        _ = 2 * b * T₂ η := by dsimp only [T₂]; ring
    linarith
  have hstep1 : weightedSolutionIntegral Ω p γ₁ v f φ b ≤
      (b * ∫ η in Ω, T₁ η) + (2 * b * ∫ η in Ω, T₂ η) := by
    calc weightedSolutionIntegral Ω p γ₁ v f φ b
        ≤ -∫ η in Ω, signedRpow (u η) m₁ * HeisenbergGroupN.subLaplacian ψ η := by
          rw [weightedSolutionIntegral_def]; simpa only [ψ, mul_assoc] using hsol.ineq₁ ψ hψ
      _ = ∫ η in Ω, -(signedRpow (u η) m₁ * HeisenbergGroupN.subLaplacian ψ η) :=
          (integral_neg _).symm
      _ ≤ ∫ η in Ω, (b * T₁ η + 2 * b * T₂ η) :=
          setIntegral_mono_on (hsol.integrableOn_um1 ψ hψ).neg
            ((hT₁_int.const_mul b).add (hT₂_int.const_mul (2 * b))) hΩ.measurableSet hpt_bound
      _ = (b * ∫ η in Ω, T₁ η) + (2 * b * ∫ η in Ω, T₂ η) := by
          rw [integral_add (hT₁_int.const_mul b) (hT₂_int.const_mul (2 * b)),
            integral_const_mul, integral_const_mul]
  let J_S : ℝ := weightedSolutionIntegral (Ω ∩ S) q γ₂ u f φ b
  let K₂_val : ℝ := laplacianKernelNorm Ω (conjugateExp2 q m₁) γ₂ f φ
  let L₂_val : ℝ := gradKernelNorm Ω (conjugateExp2 q m₁) γ₂ f φ
  have hT₁_le : ∫ η in Ω, T₁ η ≤ J_S ^ (m₁ / q) * K₂_val :=
    integral_weighted_rpow_mul_le hΩ.measurableSet hS_meas hm₁ hq hlam₂_le_b
      (fun η hη ↦ (hf_pos η hη).le) (fun η _ ↦ hφ_nonneg η) (fun η _ ↦ hφ_le_one η)
      (fun η _ ↦ abs_nonneg _) (fun η hη hg ↦ hS_lap η hη (abs_ne_zero.mp hg))
      hint_u_S hK₂
  have hT₂_le : ∫ η in Ω, T₂ η ≤ J_S ^ (m₁ / q) * L₂_val := by
    have hraw := integral_rpow_mul_le_weighted hΩ.measurableSet hS_meas hm₁ hq hlam₂_le_b
      hf_pos (fun η _ ↦ hφ_nonneg η) (fun η _ ↦ hφ_le_one η)
      (fun η _ ↦ mul_nonneg (horizGradNorm_nonneg f η) (horizGradNorm_nonneg φ η))
      (fun η hη hg ↦ hS_grad η hη (right_ne_zero_of_mul hg)) hint_u_S hL₂'
    have hL₂_eq : (∫ η in Ω,
        HeisenbergGroupN.koranyiNorm η ^ ((1 - q / (q - m₁)) * γ₂) *
          f η ^ (1 - q / (q - m₁)) *
          (horizGradNorm f η * horizGradNorm φ η) ^ (q / (q - m₁))) ^
        (1 / (q / (q - m₁))) = L₂_val := by
      dsimp only [L₂_val]; rw [gradKernelNorm_def, conjugateExp2_def]; congr 1
      refine setIntegral_congr_fun hΩ.measurableSet fun η _ ↦ ?_
      rw [Real.mul_rpow (horizGradNorm_nonneg f η) (horizGradNorm_nonneg φ η)]; ring
    rwa [hL₂_eq] at hraw
  have hJ_nn : 0 ≤ J_S ^ (m₁ / q) := Real.rpow_nonneg
    (weightedSolutionIntegral_nonneg (hΩ.measurableSet.inter hS_meas) q γ₂ u
      (fun η hη ↦ (hf_pos η hη.1).le) (fun η _ ↦ hφ_nonneg η) b) _
  have hK₂_nn : 0 ≤ K₂_val :=
    laplacianKernelNorm_nonneg hΩ.measurableSet _ γ₂ (fun η hη ↦ (hf_pos η hη).le) φ
  have h1_mul := mul_le_mul_of_nonneg_left hT₁_le hb_pos.le
  have h2_mul := mul_le_mul_of_nonneg_left hT₂_le (by positivity : 0 ≤ 2 * b)
  calc weightedSolutionIntegral Ω p γ₁ v f φ b
      ≤ (b * ∫ η in Ω, T₁ η) + (2 * b * ∫ η in Ω, T₂ η) := hstep1
    _ ≤ b * (J_S ^ (m₁ / q) * K₂_val) + 2 * b * (J_S ^ (m₁ / q) * L₂_val) :=
        add_le_add h1_mul h2_mul
    _ ≤ 2 * b * (J_S ^ (m₁ / q) * K₂_val) + 2 * b * (J_S ^ (m₁ / q) * L₂_val) := by
        nlinarith [mul_nonneg hJ_nn hK₂_nn]
    _ = 2 * b * J_S ^ (m₁ / q) * (K₂_val + L₂_val) := by ring

/-- Second coupled component bound (`\eqref{es-5}` of Lemma 2.2): testing the second weak
differential inequality against $\psi = f \varphi^b$ bounds $J$ in terms of $I_S^{m_2 / p}$ and
$K_1 + L_1$. -/
theorem aPriori_coupled_component_J {N : ℕ} {Ω S : Set (HeisenbergGroupN N)}
    (hΩ : IsOpen Ω) (hS_meas : MeasurableSet S)
    {u v f φ : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b : ℝ}
    (hsol : IsWeakSolution Ω p q m₁ m₂ γ₁ γ₂ u v) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hb : max (conjugateExp1 p m₂) (conjugateExp2 q m₁) + 3 ≤ b)
    (hv_nonneg : ∀ η ∈ Ω, 0 ≤ v η)
    (hf_contDiff : ∀ η ∈ Ω,
      ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (hf_pos : ∀ η ∈ Ω, 0 < f η) (hf_sub : ∀ η ∈ Ω, 0 ≤ HeisenbergGroupN.subLaplacian f η)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) (hφ_le_one : ∀ η, φ η ≤ 1)
    (hψ : IsAdmissibleTest Ω (fun η ↦ f η * φ η ^ b))
    (hS_grad : ∀ η ∈ Ω, horizGradNorm φ η ≠ 0 → η ∈ S)
    (hS_lap : ∀ η ∈ Ω, HeisenbergGroupN.subLaplacian φ η ≠ 0 → η ∈ S)
    (hK₁ : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
        f η * |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp1 p m₂) Ω volume)
    (hL₁ : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
        f η ^ (1 - conjugateExp1 p m₂) * horizGradNorm f η ^ conjugateExp1 p m₂ *
        horizGradNorm φ η ^ conjugateExp1 p m₂) Ω volume) :
    weightedSolutionIntegral Ω q γ₂ u f φ b ≤
      (2 * b) * weightedSolutionIntegral (Ω ∩ S) p γ₁ v f φ b ^ (m₂ / p) *
        (laplacianKernelNorm Ω (conjugateExp1 p m₂) γ₁ f φ +
          gradKernelNorm Ω (conjugateExp1 p m₂) γ₁ f φ) := by
  have hsol_swap : IsWeakSolution Ω q p m₂ m₁ γ₂ γ₁ v u :=
    { u_mem := hsol.v_mem, v_mem := hsol.u_mem,
      integrableOn_v := hsol.integrableOn_u, integrableOn_u := hsol.integrableOn_v,
      integrableOn_um1 := hsol.integrableOn_vm2, integrableOn_vm2 := hsol.integrableOn_um1,
      ineq₁ := hsol.ineq₂, ineq₂ := hsol.ineq₁ }
  exact aPriori_coupled_component_I hΩ hS_meas hsol_swap hm₂ hp (by rwa [max_comm]) hv_nonneg
    hf_contDiff hf_pos hf_sub hφ hφ_nonneg hφ_le_one hψ hS_grad hS_lap hK₁ hL₁

/-- Decoupled first a priori bound (`\eqref{est-IJ}` first inequality of Lemma 2.2):
$$I^{1 - \frac{m_1 m_2}{pq}} \le (2b)^{1 + \frac{m_1}{q}}
  (K_1 + L_1)^{\frac{m_1}{q}} (K_2 + L_2).$$ -/
theorem aPriori_decoupled_I {N : ℕ} {Ω : Set (HeisenbergGroupN N)} (hΩ : IsOpen Ω)
    {u v f φ : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b : ℝ}
    (hsol : IsWeakSolution Ω p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hb : max (conjugateExp1 p m₂) (conjugateExp2 q m₁) + 3 ≤ b)
    (hu_nonneg : ∀ η ∈ Ω, 0 ≤ u η) (hv_nonneg : ∀ η ∈ Ω, 0 ≤ v η)
    (hf_contDiff : ∀ η ∈ Ω,
      ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (hf_pos : ∀ η ∈ Ω, 0 < f η) (hf_sub : ∀ η ∈ Ω, 0 ≤ HeisenbergGroupN.subLaplacian f η)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) (hφ_le_one : ∀ η, φ η ≤ 1)
    (hψ : IsAdmissibleTest Ω (fun η ↦ f η * φ η ^ b))
    (hK₁ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
      f η * |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp1 p m₂) Ω volume)
    (hL₁ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
      f η ^ (1 - conjugateExp1 p m₂) * horizGradNorm f η ^ conjugateExp1 p m₂ *
      horizGradNorm φ η ^ conjugateExp1 p m₂) Ω volume)
    (hK₂ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
      f η * |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp2 q m₁) Ω volume)
    (hL₂ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
      f η ^ (1 - conjugateExp2 q m₁) * horizGradNorm f η ^ conjugateExp2 q m₁ *
      horizGradNorm φ η ^ conjugateExp2 q m₁) Ω volume) :
    weightedSolutionIntegral Ω p γ₁ v f φ b ^ (1 - m₁ * m₂ / (p * q)) ≤
      (2 * b) ^ (1 + m₁ / q) * (laplacianKernelNorm Ω (conjugateExp1 p m₂) γ₁ f φ +
        gradKernelNorm Ω (conjugateExp1 p m₂) γ₁ f φ) ^ (m₁ / q) *
      (laplacianKernelNorm Ω (conjugateExp2 q m₁) γ₂ f φ +
        gradKernelNorm Ω (conjugateExp2 q m₁) γ₂ f φ) := by
  have hb_pos : 0 < b := by
    have : 1 < conjugateExp2 q m₁ := one_lt_conjugateExp2 hm₁ hq
    linarith [le_max_right (conjugateExp1 p m₂) (conjugateExp2 q m₁)]
  have hI_coup := aPriori_coupled_component_I hΩ MeasurableSet.univ hsol hm₁ hq hb hu_nonneg
    hf_contDiff hf_pos hf_sub hφ hφ_nonneg hφ_le_one hψ
    (fun _ _ _ ↦ Set.mem_univ _) (fun _ _ _ ↦ Set.mem_univ _) hK₂ hL₂
  have hJ_coup := aPriori_coupled_component_J hΩ MeasurableSet.univ hsol hm₂ hp hb hv_nonneg
    hf_contDiff hf_pos hf_sub hφ hφ_nonneg hφ_le_one hψ
    (fun _ _ _ ↦ Set.mem_univ _) (fun _ _ _ ↦ Set.mem_univ _) hK₁ hL₁
  simp only [Set.inter_univ] at hI_coup hJ_coup
  have hθ1 : 0 < m₁ / q := div_pos hm₁ (hm₁.trans hq)
  have hθ2 : 0 < m₂ / p := div_pos hm₂ (hm₂.trans hp)
  have hθ : (m₁ / q) * (m₂ / p) < 1 := by
    have h1 := one_sub_mul_div_pos hm₁ hm₂ hp hq
    have heq : (m₁ / q) * (m₂ / p) = m₁ * m₂ / (p * q) := by ring
    linarith
  have hdec := (coupled_rpow_decoupling
    (weightedSolutionIntegral_nonneg hΩ.measurableSet p γ₁ v
      (fun η hη ↦ (hf_pos η hη).le) (fun η _ ↦ hφ_nonneg η) b)
    (weightedSolutionIntegral_nonneg hΩ.measurableSet q γ₂ u
      (fun η hη ↦ (hf_pos η hη).le) (fun η _ ↦ hφ_nonneg η) b)
    (by positivity) (by positivity)
    (add_nonneg (laplacianKernelNorm_nonneg hΩ.measurableSet _ γ₁ (fun η hη ↦ (hf_pos η hη).le) φ)
      (gradKernelNorm_nonneg hΩ.measurableSet _ γ₁ (fun η hη ↦ (hf_pos η hη).le) φ))
    (add_nonneg (laplacianKernelNorm_nonneg hΩ.measurableSet _ γ₂ (fun η hη ↦ (hf_pos η hη).le) φ)
      (gradKernelNorm_nonneg hΩ.measurableSet _ γ₂ (fun η hη ↦ (hf_pos η hη).le) φ))
    hθ1 hθ2 hθ hI_coup hJ_coup).1
  have hexp_eq : (m₁ / q) * (m₂ / p) = m₁ * m₂ / (p * q) := by ring
  have hc_eq : 2 * b * (2 * b) ^ (m₁ / q) = (2 * b) ^ (1 + m₁ / q) := by
    rw [Real.rpow_add (by positivity : 0 < 2 * b), Real.rpow_one]
  rwa [hexp_eq, hc_eq] at hdec

/-- Decoupled second a priori bound (`\eqref{est-IJ}` second inequality of Lemma 2.2):
$$J^{1 - \frac{m_1 m_2}{pq}} \le (2b)^{1 + \frac{m_2}{p}}
  (K_1 + L_1) (K_2 + L_2)^{\frac{m_2}{p}}.$$ -/
theorem aPriori_decoupled_J {N : ℕ} {Ω : Set (HeisenbergGroupN N)} (hΩ : IsOpen Ω)
    {u v f φ : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b : ℝ}
    (hsol : IsWeakSolution Ω p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hb : max (conjugateExp1 p m₂) (conjugateExp2 q m₁) + 3 ≤ b)
    (hu_nonneg : ∀ η ∈ Ω, 0 ≤ u η) (hv_nonneg : ∀ η ∈ Ω, 0 ≤ v η)
    (hf_contDiff : ∀ η ∈ Ω,
      ContDiffAt ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (hf_pos : ∀ η ∈ Ω, 0 < f η) (hf_sub : ∀ η ∈ Ω, 0 ≤ HeisenbergGroupN.subLaplacian f η)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) (hφ_le_one : ∀ η, φ η ≤ 1)
    (hψ : IsAdmissibleTest Ω (fun η ↦ f η * φ η ^ b))
    (hK₁ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
      f η * |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp1 p m₂) Ω volume)
    (hL₁ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
      f η ^ (1 - conjugateExp1 p m₂) * horizGradNorm f η ^ conjugateExp1 p m₂ *
      horizGradNorm φ η ^ conjugateExp1 p m₂) Ω volume)
    (hK₂ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
      f η * |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp2 q m₁) Ω volume)
    (hL₂ : IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
      f η ^ (1 - conjugateExp2 q m₁) * horizGradNorm f η ^ conjugateExp2 q m₁ *
      horizGradNorm φ η ^ conjugateExp2 q m₁) Ω volume) :
    weightedSolutionIntegral Ω q γ₂ u f φ b ^ (1 - m₁ * m₂ / (p * q)) ≤
      (2 * b) ^ (1 + m₂ / p) * (laplacianKernelNorm Ω (conjugateExp1 p m₂) γ₁ f φ +
        gradKernelNorm Ω (conjugateExp1 p m₂) γ₁ f φ) *
      (laplacianKernelNorm Ω (conjugateExp2 q m₁) γ₂ f φ +
        gradKernelNorm Ω (conjugateExp2 q m₁) γ₂ f φ) ^ (m₂ / p) := by
  have hsol_swap : IsWeakSolution Ω q p m₂ m₁ γ₂ γ₁ v u :=
    { u_mem := hsol.v_mem, v_mem := hsol.u_mem,
      integrableOn_v := hsol.integrableOn_u, integrableOn_u := hsol.integrableOn_v,
      integrableOn_um1 := hsol.integrableOn_vm2, integrableOn_vm2 := hsol.integrableOn_um1,
      ineq₁ := hsol.ineq₂, ineq₂ := hsol.ineq₁ }
  have h := aPriori_decoupled_I hΩ hsol_swap hm₂ hp hm₁ hq (by rwa [max_comm])
    hv_nonneg hu_nonneg hf_contDiff hf_pos hf_sub hφ hφ_nonneg hφ_le_one hψ
    hK₂ hL₂ hK₁ hL₁
  have hconj1 : conjugateExp1 q m₁ = conjugateExp2 q m₁ := rfl
  have hconj2 : conjugateExp2 p m₂ = conjugateExp1 p m₂ := rfl
  rw [hconj1, hconj2] at h
  calc weightedSolutionIntegral Ω q γ₂ u f φ b ^ (1 - m₁ * m₂ / (p * q))
      = weightedSolutionIntegral Ω q γ₂ u f φ b ^ (1 - m₂ * m₁ / (q * p)) := by
          congr 1; ring
    _ ≤ (2 * b) ^ (1 + m₂ / p) *
          (laplacianKernelNorm Ω (conjugateExp2 q m₁) γ₂ f φ +
            gradKernelNorm Ω (conjugateExp2 q m₁) γ₂ f φ) ^ (m₂ / p) *
          (laplacianKernelNorm Ω (conjugateExp1 p m₂) γ₁ f φ +
            gradKernelNorm Ω (conjugateExp1 p m₂) γ₁ f φ) := h
    _ = (2 * b) ^ (1 + m₂ / p) *
          (laplacianKernelNorm Ω (conjugateExp1 p m₂) γ₁ f φ +
            gradKernelNorm Ω (conjugateExp1 p m₂) γ₁ f φ) *
          (laplacianKernelNorm Ω (conjugateExp2 q m₁) γ₂ f φ +
            gradKernelNorm Ω (conjugateExp2 q m₁) γ₂ f φ) ^ (m₂ / p) := by ring

end APrioriGeneral

/-! ### 4. Specializations to $\Omega_1 = \mathbf{H}_N$, Half-Spaces, $\Omega_2$, and $\Omega_3$ -/

section APrioriSpecializations

/-- First sign-changing coupled component bound on $\Omega_1 = \mathbf{H}_N$: testing the first
weak differential inequality against $\psi = \varphi^b$ ($b \ge 2\max\{\lambda_1, \lambda_2\} + 3$)
bounds $I$ in terms of $J_S^{m_1/q}$ and $K_2 + M_2$ without any sign restriction on $u$ or $v$. -/
theorem aPriori_wholeDomain_coupled_I {N : ℕ} {S : Set (HeisenbergGroupN N)}
    (hS_meas : MeasurableSet S)
    {u v φ : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q)
    (hb : 2 * max (conjugateExp1 p m₂) (conjugateExp2 q m₁) + 3 ≤ b)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) (hφ_le_one : ∀ η, φ η ≤ 1)
    (hψ : IsAdmissibleTest (wholeDomain N) (fun η ↦ (1 : ℝ) * φ η ^ b))
    (hS_grad : ∀ η, horizGradNorm φ η ≠ 0 → η ∈ S)
    (hS_lap : ∀ η, HeisenbergGroupN.subLaplacian φ η ≠ 0 → η ∈ S)
    (hK₂ : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
        |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp2 q m₁) (wholeDomain N) volume)
    (hM₂ : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
        horizGradNormSq φ η ^ conjugateExp2 q m₁) (wholeDomain N) volume) :
    weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) φ b ≤
      b ^ 2 * weightedSolutionIntegral (wholeDomain N ∩ S) q γ₂ u (fun _ ↦ 1) φ b ^ (m₁ / q) *
        (laplacianKernelNorm (wholeDomain N) (conjugateExp2 q m₁) γ₂ (fun _ ↦ 1) φ +
          gradSqKernelNorm (wholeDomain N) (conjugateExp2 q m₁) γ₂ (fun _ ↦ 1) φ) := by
  have hlam₂_gt : 1 < conjugateExp2 q m₁ := one_lt_conjugateExp2 hm₁ hq
  have hlam₂_le_max : conjugateExp2 q m₁ ≤ max (conjugateExp1 p m₂) (conjugateExp2 q m₁) :=
    le_max_right _ _
  have hb_ge3 : 3 ≤ b := by linarith
  have hb_pos : 0 < b := by linarith
  have hlam₂_le_b : q / (q - m₁) ≤ b := by rw [← conjugateExp2_def]; linarith
  have hlam₂_le_b2 : q / (q - m₁) ≤ b / 2 := by rw [← conjugateExp2_def]; linarith
  let ψ : HeisenbergGroupN N → ℝ := fun η ↦ (1 : ℝ) * φ η ^ b
  let Φ₂ : HeisenbergGroupN N → ℝ := fun η ↦ φ η ^ 2
  have hΦ₂_nn : ∀ η, 0 ≤ Φ₂ η := fun η ↦ sq_nonneg (φ η)
  have hΦ₂_le1 : ∀ η, Φ₂ η ≤ 1 := fun η ↦ by
    dsimp only [Φ₂]; nlinarith [hφ_nonneg η, hφ_le_one η]
  have hΦ₂_pow_b : ∀ η, Φ₂ η ^ (b / 2) = φ η ^ b := fun η ↦ by
    dsimp only [Φ₂]
    rw [← Real.rpow_natCast (φ η) 2, ← Real.rpow_mul (hφ_nonneg η), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero]
  have hΦ₂_pow_b2 : ∀ η, Φ₂ η ^ (b / 2 - 1) = φ η ^ (b - 2) := fun η ↦ by
    dsimp only [Φ₂]
    rw [← Real.rpow_natCast (φ η) 2, ← Real.rpow_mul (hφ_nonneg η), Nat.cast_ofNat,
      show (2 : ℝ) * (b / 2 - 1) = b - 2 by ring]
  have hint_u_S : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * 1 * φ η ^ b)
      (wholeDomain N ∩ S) volume := by
    refine ((hsol.integrableOn_u ψ hψ).mono_set Set.inter_subset_left).congr_fun (fun η _ ↦ ?_)
      (MeasurableSet.univ.inter hS_meas)
    dsimp only [ψ]; ring
  have hint_u_S2 : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * 1 * Φ₂ η ^ (b / 2))
      (wholeDomain N ∩ S) volume :=
    hint_u_S.congr_fun (fun η _ ↦ by rw [hΦ₂_pow_b η]) (MeasurableSet.univ.inter hS_meas)
  have hφ_cont : Continuous φ := by
    have hcomp : φ = (φ ∘ HeisenbergGroupN.equivProd.symm) ∘ HeisenbergGroupN.homeomorphProd :=
      rfl
    rw [hcomp]; exact hφ.continuous.comp HeisenbergGroupN.homeomorphProd.continuous
  have hsq_cont : Continuous (horizGradNormSq φ) := by
    have hg : Continuous (horizGradNorm φ) :=
      continuous_iff_continuousAt.mpr fun η ↦
        continuousAt_horizGradNorm_of_contDiffAt hφ.contDiffAt
    rw [show horizGradNormSq φ = fun η ↦ horizGradNorm φ η ^ 2 from
      funext fun η ↦ (horizGradNorm_sq φ η).symm]
    exact hg.pow 2
  let T₁ : HeisenbergGroupN N → ℝ := fun η ↦
    |u η| ^ m₁ * 1 * φ η ^ (b - 1) * |HeisenbergGroupN.subLaplacian φ η|
  let T₂ : HeisenbergGroupN N → ℝ := fun η ↦
    |u η| ^ m₁ * 1 * Φ₂ η ^ (b / 2 - 1) * horizGradNormSq φ η
  have hS_sq : ∀ η ∈ wholeDomain N, horizGradNormSq φ η ≠ 0 → η ∈ S := fun η _ hsq ↦
    hS_grad η fun hg0 ↦ hsq (by rw [← horizGradNorm_sq, hg0, zero_pow two_ne_zero])
  have hu_m : AEStronglyMeasurable (fun η ↦ |u η| ^ m₁) (volume.restrict (wholeDomain N)) :=
    (hsol.u_mem.1.norm.aemeasurable.pow_const m₁).aestronglyMeasurable
  have hK₂_one : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - q / (q - m₁)) * γ₂) *
        (1 : ℝ) * |HeisenbergGroupN.subLaplacian φ η| ^ (q / (q - m₁)))
      (wholeDomain N) volume := by
    simpa only [conjugateExp2_def, mul_one] using hK₂
  have hM₂_one : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - q / (q - m₁)) * γ₂) *
        (1 : ℝ) * horizGradNormSq φ η ^ (q / (q - m₁)))
      (wholeDomain N) volume := by
    simpa only [conjugateExp2_def, mul_one] using hM₂
  have hΦ₂_cont : Continuous Φ₂ := hφ_cont.pow 2
  have hT₁_int : IntegrableOn T₁ (wholeDomain N) volume := by
    have hT₁_aesm : AEStronglyMeasurable T₁ (volume.restrict (wholeDomain N)) :=
      ((hu_m.mul aestronglyMeasurable_const).mul
        ((hφ_cont.measurable.pow_const (b - 1)).aestronglyMeasurable)).mul
        (continuous_subLaplacian_of_contDiff hφ).measurable.norm.aestronglyMeasurable
    have haesm : AEStronglyMeasurable
        (fun η ↦ |u η| ^ m₁ * (1 : ℝ) ^ (1 : ℝ) * φ η ^ (b - 1) *
          |HeisenbergGroupN.subLaplacian φ η|) (volume.restrict (wholeDomain N)) := by
      simpa only [T₁, Real.rpow_one] using hT₁_aesm
    have hK₂' : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - q / (q - m₁)) * γ₂) *
          (1 : ℝ) ^ (1 - q / (q - m₁) + 1 * (q / (q - m₁))) *
          |HeisenbergGroupN.subLaplacian φ η| ^ (q / (q - m₁))) (wholeDomain N) volume := by
      simpa only [Real.one_rpow] using hK₂_one
    simpa only [T₁, Real.rpow_one] using
      integrableOn_weighted_rpow_mul (isOpen_wholeDomain N).measurableSet hS_meas hm₁ hq
        hlam₂_le_b zero_le_one (fun _ _ ↦ zero_le_one) (fun h0 ↦ absurd h0 one_ne_zero)
        (fun η _ ↦ hφ_nonneg η) (fun η _ ↦ hφ_le_one η) (fun _ _ ↦ abs_nonneg _)
        (fun η _ hg ↦ hS_lap η (abs_ne_zero.mp hg)) haesm hint_u_S hK₂'
  have hT₂_int : IntegrableOn T₂ (wholeDomain N) volume := by
    have hT₂_aesm : AEStronglyMeasurable T₂ (volume.restrict (wholeDomain N)) :=
      ((hu_m.mul aestronglyMeasurable_const).mul
        ((hΦ₂_cont.measurable.pow_const (b / 2 - 1)).aestronglyMeasurable)).mul
        hsq_cont.measurable.aestronglyMeasurable
    have haesm : AEStronglyMeasurable
        (fun η ↦ |u η| ^ m₁ * (1 : ℝ) ^ (1 : ℝ) * Φ₂ η ^ (b / 2 - 1) *
          horizGradNormSq φ η) (volume.restrict (wholeDomain N)) := by
      simpa only [T₂, Real.rpow_one] using hT₂_aesm
    have hM₂' : IntegrableOn
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - q / (q - m₁)) * γ₂) *
          (1 : ℝ) ^ (1 - q / (q - m₁) + 1 * (q / (q - m₁))) *
          horizGradNormSq φ η ^ (q / (q - m₁))) (wholeDomain N) volume := by
      simpa only [Real.one_rpow] using hM₂_one
    simpa only [T₂, Real.rpow_one] using
      integrableOn_weighted_rpow_mul (isOpen_wholeDomain N).measurableSet hS_meas hm₁ hq
        hlam₂_le_b2 zero_le_one (fun _ _ ↦ zero_le_one) (fun h0 ↦ absurd h0 one_ne_zero)
        (fun η _ ↦ hΦ₂_nn η) (fun η _ ↦ hΦ₂_le1 η) (fun η _ ↦ horizGradNormSq_nonneg φ η)
        hS_sq haesm hint_u_S2 hM₂'
  have hpt : ∀ η ∈ wholeDomain N,
      -(signedRpow (u η) m₁ * HeisenbergGroupN.subLaplacian ψ η) ≤
        b ^ 2 * T₁ η + b ^ 2 * T₂ η := by
    intro η _
    have hψ_eq : ψ = fun ξ ↦ φ ξ ^ b := by ext ξ; simp [ψ]
    have hlap : |HeisenbergGroupN.subLaplacian ψ η| ≤
        b * (b - 1) * φ η ^ (b - 2) * horizGradNormSq φ η +
          b * φ η ^ (b - 1) * |HeisenbergGroupN.subLaplacian φ η| := by
      rw [hψ_eq, subLaplacian_rpow hφ hφ_nonneg hb_ge3 η]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hb_pos.le (by linarith))
          (Real.rpow_nonneg (hφ_nonneg η) _)) (horizGradNormSq_nonneg φ η))]
      · rw [abs_mul, abs_of_nonneg (mul_nonneg hb_pos.le (Real.rpow_nonneg (hφ_nonneg η) _))]
    have h1 := (neg_le_abs (signedRpow (u η) m₁ * HeisenbergGroupN.subLaplacian ψ η)).trans_eq
      (by rw [abs_mul, abs_signedRpow hm₁])
    have h2 := mul_le_mul_of_nonneg_left hlap (Real.rpow_nonneg (abs_nonneg (u η)) m₁)
    have hT₁_nn : 0 ≤ T₁ η := mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one) (Real.rpow_nonneg (hφ_nonneg η) _))
      (abs_nonneg _)
    have hT₂_nn : 0 ≤ T₂ η := mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one) (Real.rpow_nonneg (hΦ₂_nn η) _))
      (horizGradNormSq_nonneg φ η)
    have h_ident : |u η| ^ m₁ * (b * (b - 1) * φ η ^ (b - 2) * horizGradNormSq φ η +
        b * φ η ^ (b - 1) * |HeisenbergGroupN.subLaplacian φ η|) =
        b * T₁ η + b * (b - 1) * T₂ η := by
      dsimp only [T₁, T₂]; rw [hΦ₂_pow_b2 η]; ring
    nlinarith [sq_nonneg (b - 2)]
  have hstep1 : weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) φ b ≤
      b ^ 2 * (∫ η in wholeDomain N, T₁ η) + b ^ 2 * (∫ η in wholeDomain N, T₂ η) := by
    have hsum_int : IntegrableOn (fun η ↦ b ^ 2 * T₁ η + b ^ 2 * T₂ η) (wholeDomain N) volume :=
      (hT₁_int.const_mul (b ^ 2)).add (hT₂_int.const_mul (b ^ 2))
    calc weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) φ b
        ≤ -∫ η in wholeDomain N, signedRpow (u η) m₁ * HeisenbergGroupN.subLaplacian ψ η := by
          rw [weightedSolutionIntegral_def]; simpa only [ψ, mul_assoc] using hsol.ineq₁ ψ hψ
      _ = ∫ η in wholeDomain N, -(signedRpow (u η) m₁ * HeisenbergGroupN.subLaplacian ψ η) :=
          (integral_neg _).symm
      _ ≤ ∫ η in wholeDomain N, (b ^ 2 * T₁ η + b ^ 2 * T₂ η) :=
          setIntegral_mono_on (hsol.integrableOn_um1 ψ hψ).neg hsum_int
            (isOpen_wholeDomain N).measurableSet hpt
      _ = b ^ 2 * (∫ η in wholeDomain N, T₁ η) + b ^ 2 * (∫ η in wholeDomain N, T₂ η) := by
          rw [integral_add (hT₁_int.const_mul _) (hT₂_int.const_mul _),
            integral_const_mul, integral_const_mul]
  let J_S := weightedSolutionIntegral (wholeDomain N ∩ S) q γ₂ u (fun _ ↦ 1) φ b
  have hJ_S_eq : weightedSolutionIntegral (wholeDomain N ∩ S) q γ₂ u (fun _ ↦ 1) Φ₂ (b / 2) =
      J_S := by
    dsimp only [J_S]; rw [weightedSolutionIntegral_def, weightedSolutionIntegral_def]
    exact setIntegral_congr_fun (MeasurableSet.univ.inter hS_meas) fun η _ ↦ by rw [hΦ₂_pow_b η]
  have hT₁_le : ∫ η in wholeDomain N, T₁ η ≤
      J_S ^ (m₁ / q) * laplacianKernelNorm (wholeDomain N) (conjugateExp2 q m₁) γ₂ (fun _ ↦ 1) φ :=
    integral_weighted_rpow_mul_le (isOpen_wholeDomain N).measurableSet hS_meas hm₁ hq hlam₂_le_b
      (fun _ _ ↦ zero_le_one) (fun η _ ↦ hφ_nonneg η) (fun η _ ↦ hφ_le_one η)
      (fun _ _ ↦ abs_nonneg _) (fun η _ hg ↦ hS_lap η (abs_ne_zero.mp hg))
      hint_u_S hK₂_one
  have hT₂_le : ∫ η in wholeDomain N, T₂ η ≤
      J_S ^ (m₁ / q) * gradSqKernelNorm (wholeDomain N) (conjugateExp2 q m₁) γ₂ (fun _ ↦ 1) φ := by
    have hraw := integral_weighted_rpow_mul_le (isOpen_wholeDomain N).measurableSet hS_meas
      hm₁ hq hlam₂_le_b2 (fun _ _ ↦ zero_le_one) (fun η _ ↦ hΦ₂_nn η) (fun η _ ↦ hΦ₂_le1 η)
      (fun η _ ↦ horizGradNormSq_nonneg φ η) hS_sq hint_u_S2 hM₂_one
    rwa [hJ_S_eq, ← conjugateExp2_def, ← gradSqKernelNorm_def] at hraw
  calc weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) φ b
      ≤ b ^ 2 * (J_S ^ (m₁ / q) *
          laplacianKernelNorm (wholeDomain N) (conjugateExp2 q m₁) γ₂ (fun _ ↦ 1) φ) +
        b ^ 2 * (J_S ^ (m₁ / q) *
          gradSqKernelNorm (wholeDomain N) (conjugateExp2 q m₁) γ₂ (fun _ ↦ 1) φ) :=
        hstep1.trans (add_le_add (mul_le_mul_of_nonneg_left hT₁_le (sq_nonneg b))
          (mul_le_mul_of_nonneg_left hT₂_le (sq_nonneg b)))
    _ = b ^ 2 * J_S ^ (m₁ / q) *
        (laplacianKernelNorm (wholeDomain N) (conjugateExp2 q m₁) γ₂ (fun _ ↦ 1) φ +
          gradSqKernelNorm (wholeDomain N) (conjugateExp2 q m₁) γ₂ (fun _ ↦ 1) φ) := by ring

/-- Second sign-changing coupled component bound on $\Omega_1 = \mathbf{H}_N$ without any sign
restriction on $u$ or $v$. -/
theorem aPriori_wholeDomain_coupled_J {N : ℕ} {S : Set (HeisenbergGroupN N)}
    (hS_meas : MeasurableSet S)
    {u v φ : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hb : 2 * max (conjugateExp1 p m₂) (conjugateExp2 q m₁) + 3 ≤ b)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) (hφ_le_one : ∀ η, φ η ≤ 1)
    (hψ : IsAdmissibleTest (wholeDomain N) (fun η ↦ (1 : ℝ) * φ η ^ b))
    (hS_grad : ∀ η, horizGradNorm φ η ≠ 0 → η ∈ S)
    (hS_lap : ∀ η, HeisenbergGroupN.subLaplacian φ η ≠ 0 → η ∈ S)
    (hK₁ : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
        |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp1 p m₂) (wholeDomain N) volume)
    (hM₁ : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
        horizGradNormSq φ η ^ conjugateExp1 p m₂) (wholeDomain N) volume) :
    weightedSolutionIntegral (wholeDomain N) q γ₂ u (fun _ ↦ 1) φ b ≤
      b ^ 2 * weightedSolutionIntegral (wholeDomain N ∩ S) p γ₁ v (fun _ ↦ 1) φ b ^ (m₂ / p) *
        (laplacianKernelNorm (wholeDomain N) (conjugateExp1 p m₂) γ₁ (fun _ ↦ 1) φ +
          gradSqKernelNorm (wholeDomain N) (conjugateExp1 p m₂) γ₁ (fun _ ↦ 1) φ) := by
  have hsol_swap : IsWeakSolution (wholeDomain N) q p m₂ m₁ γ₂ γ₁ v u :=
    { u_mem := hsol.v_mem, v_mem := hsol.u_mem,
      integrableOn_v := hsol.integrableOn_u, integrableOn_u := hsol.integrableOn_v,
      integrableOn_um1 := hsol.integrableOn_vm2, integrableOn_vm2 := hsol.integrableOn_um1,
      ineq₁ := hsol.ineq₂, ineq₂ := hsol.ineq₁ }
  exact aPriori_wholeDomain_coupled_I hS_meas hsol_swap hm₂ hp (by rwa [max_comm])
    hφ hφ_nonneg hφ_le_one hψ hS_grad hS_lap hK₁ hM₁

/-- Sign-changing decoupled a priori bounds (`\eqref{1-1}`) on the whole Heisenberg group
$\Omega_1 = \mathbf{H}_N$ ($f_1 = 1$, $L_{1, j} = 0$), holding without any nonnegativity
restriction on $(u, v)$. -/
theorem aPriori_wholeDomain {N : ℕ}
    {u v φ : HeisenbergGroupN N → ℝ} {p q m₁ m₂ γ₁ γ₂ b : ℝ}
    (hsol : IsWeakSolution (wholeDomain N) p q m₁ m₂ γ₁ γ₂ u v)
    (hm₁ : 0 < m₁) (hq : m₁ < q) (hm₂ : 0 < m₂) (hp : m₂ < p)
    (hb : 2 * max (conjugateExp1 p m₂) (conjugateExp2 q m₁) + 3 ≤ b)
    (hφ : ContDiff ℝ 2 (φ ∘ HeisenbergGroupN.equivProd.symm))
    (hφ_nonneg : ∀ η, 0 ≤ φ η) (hφ_le_one : ∀ η, φ η ≤ 1) (hφ_supp : HasCompactSupport φ)
    (hK₁ : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
        |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp1 p m₂) (wholeDomain N) volume)
    (hM₁ : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp1 p m₂) * γ₁) *
        horizGradNormSq φ η ^ conjugateExp1 p m₂) (wholeDomain N) volume)
    (hK₂ : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
        |HeisenbergGroupN.subLaplacian φ η| ^ conjugateExp2 q m₁) (wholeDomain N) volume)
    (hM₂ : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ ((1 - conjugateExp2 q m₁) * γ₂) *
        horizGradNormSq φ η ^ conjugateExp2 q m₁) (wholeDomain N) volume) :
    weightedSolutionIntegral (wholeDomain N) p γ₁ v (fun _ ↦ 1) φ b ^
        (1 - m₁ * m₂ / (p * q)) ≤
      (b ^ 2) ^ (1 + m₁ / q) *
        (laplacianKernelNorm (wholeDomain N) (conjugateExp1 p m₂) γ₁ (fun _ ↦ 1) φ +
          gradSqKernelNorm (wholeDomain N) (conjugateExp1 p m₂) γ₁ (fun _ ↦ 1) φ) ^ (m₁ / q) *
        (laplacianKernelNorm (wholeDomain N) (conjugateExp2 q m₁) γ₂ (fun _ ↦ 1) φ +
          gradSqKernelNorm (wholeDomain N) (conjugateExp2 q m₁) γ₂ (fun _ ↦ 1) φ) ∧
      weightedSolutionIntegral (wholeDomain N) q γ₂ u (fun _ ↦ 1) φ b ^
        (1 - m₁ * m₂ / (p * q)) ≤
      (b ^ 2) ^ (1 + m₂ / p) *
        (laplacianKernelNorm (wholeDomain N) (conjugateExp1 p m₂) γ₁ (fun _ ↦ 1) φ +
          gradSqKernelNorm (wholeDomain N) (conjugateExp1 p m₂) γ₁ (fun _ ↦ 1) φ) *
        (laplacianKernelNorm (wholeDomain N) (conjugateExp2 q m₁) γ₂ (fun _ ↦ 1) φ +
          gradSqKernelNorm (wholeDomain N) (conjugateExp2 q m₁) γ₂ (fun _ ↦ 1) φ) ^ (m₂ / p) := by
  have hlam₂_gt : 1 < conjugateExp2 q m₁ := one_lt_conjugateExp2 hm₁ hq
  have hb_ge3 : 3 ≤ b := by
    linarith [le_max_right (conjugateExp1 p m₂) (conjugateExp2 q m₁)]
  have hb_pos : 0 < b := by linarith
  have hψ : IsAdmissibleTest (wholeDomain N) (fun η ↦ (1 : ℝ) * φ η ^ b) := by
    simpa only [one_mul] using isAdmissibleTest_rpow_wholeDomain hφ hφ_nonneg hφ_supp hb_ge3
  have hI_coup := aPriori_wholeDomain_coupled_I MeasurableSet.univ hsol hm₁ hq hb
    hφ hφ_nonneg hφ_le_one hψ (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) hK₂ hM₂
  have hJ_coup := aPriori_wholeDomain_coupled_J MeasurableSet.univ hsol hm₂ hp hb
    hφ hφ_nonneg hφ_le_one hψ (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) hK₁ hM₁
  simp only [Set.inter_univ] at hI_coup hJ_coup
  have hθ1 : 0 < m₁ / q := div_pos hm₁ (hm₁.trans hq)
  have hθ2 : 0 < m₂ / p := div_pos hm₂ (hm₂.trans hp)
  have hθ : (m₁ / q) * (m₂ / p) < 1 := by
    have h1 := one_sub_mul_div_pos hm₁ hm₂ hp hq
    have heq : (m₁ / q) * (m₂ / p) = m₁ * m₂ / (p * q) := by ring
    linarith
  have hdec := coupled_rpow_decoupling
    (weightedSolutionIntegral_nonneg MeasurableSet.univ p γ₁ v
      (fun _ _ ↦ zero_le_one) (fun η _ ↦ hφ_nonneg η) b)
    (weightedSolutionIntegral_nonneg MeasurableSet.univ q γ₂ u
      (fun _ _ ↦ zero_le_one) (fun η _ ↦ hφ_nonneg η) b)
    (sq_nonneg b) (sq_nonneg b)
    (add_nonneg (laplacianKernelNorm_nonneg MeasurableSet.univ _ γ₁ (fun _ _ ↦ zero_le_one) φ)
      (gradSqKernelNorm_nonneg MeasurableSet.univ _ γ₁ (fun _ _ ↦ zero_le_one) φ))
    (add_nonneg (laplacianKernelNorm_nonneg MeasurableSet.univ _ γ₂ (fun _ _ ↦ zero_le_one) φ)
      (gradSqKernelNorm_nonneg MeasurableSet.univ _ γ₂ (fun _ _ ↦ zero_le_one) φ))
    hθ1 hθ2 hθ hI_coup hJ_coup
  have hexp_eq : (m₁ / q) * (m₂ / p) = m₁ * m₂ / (p * q) := by ring
  have hc1 : b ^ 2 * (b ^ 2) ^ (m₁ / q) = (b ^ 2) ^ (1 + m₁ / q) := by
    rw [Real.rpow_add (sq_pos_of_pos hb_pos), Real.rpow_one]
  have hc2 : (b ^ 2) ^ (m₂ / p) * b ^ 2 = (b ^ 2) ^ (1 + m₂ / p) := by
    rw [mul_comm, Real.rpow_add (sq_pos_of_pos hb_pos), Real.rpow_one]
  rw [hexp_eq, hc1] at hdec
  exact ⟨hdec.1, by rw [← hc2]; exact hdec.2⟩

end APrioriSpecializations

end Papers.arxiv_2106_01724
