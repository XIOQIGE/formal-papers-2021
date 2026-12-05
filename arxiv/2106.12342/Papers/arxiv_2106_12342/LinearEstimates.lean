/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaldi Said, "Pitt inequality for the
   linear structurally damped $\sigma$-evolution equations", arXiv:2106.12342,
   https://arxiv.org/abs/2106.12342. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: "Pitt inequality for the linear structurally damped σ-evolution equations"
- Author: Khaldi Said (Khaldi Saïd)
- Source: arXiv:2106.12342 (v1, 2021-06-23), https://arxiv.org/abs/2106.12342
- Copyright © 2021 Khaldi Said
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided as-is without warranties under Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 formalization is an AI-generated adapted work derived from
  the source preprint above; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2106_12342.CharacteristicRoots
public import Papers.arxiv_2106_12342.FrequencyBounds
public import Papers.arxiv_2106_12342.FrequencyEstimates
public import Papers.arxiv_2106_12342.LowFrequencyBounds
public import Papers.arxiv_2106_12342.Preliminaries

/-!
# Time-Decay Estimates for Linear Structurally Damped $\sigma$-Evolution Equations

This module constructs the physical-space $L^2(\mathbb{R}^n)$ solution `evolutionSol` and its
time derivative `evolutionSolDeriv` for the homogeneous Cauchy problem (Equation (1.1)):
$$\partial_t^2 u + (-\Delta)^\sigma u + (-\Delta)^\delta \partial_t u = 0, \qquad
  u(0, x) = u_0(x), \quad \partial_t u(0, x) = u_1(x),$$
and proves all main linear time-decay theorems of Section 1 of Khaldi Saïd, *Pitt inequality for
the linear structurally damped $\sigma$-evolution equations* (`arXiv:2106.12342v1`).

## Main declarations

* `Papers.arxiv_2106_12342.evolutionSol` and `Papers.arxiv_2106_12342.evolutionSolDeriv`:
  physical-space $L^2(\mathbb{R}^n)$ solution $u(t, \cdot)$ and time derivative
  $\partial_t u(t, \cdot)$ defined via inverse Plancherel Fourier transform of Equation (3.1).
* `Papers.arxiv_2106_12342.linear_estimates_unweighted`: Proposition (``,
  Equation (1.3)), $(L^m \cap L^2) - L^2$ decay estimates for $m \in [1, 2)$ and
  $n > \frac{2m(2\delta - a)}{2 - m}$.
* `Papers.arxiv_2106_12342.linear_estimates_pitt_sol`,
  `Papers.arxiv_2106_12342.linear_estimates_pitt_fracLap`,
  `Papers.arxiv_2106_12342.linear_estimates_pitt_deriv`,
  `Papers.arxiv_2106_12342.linear_estimates_pitt_L2_sol`,
  `Papers.arxiv_2106_12342.linear_estimates_pitt_L2_fracLap`, and
  `Papers.arxiv_2106_12342.linear_estimates_pitt_L2_deriv`: Theorem 1.1
  (``, Equations (1.6)–(1.11)), improved $(L^m \cap L^2) - L^2$ and
  $L^2 - L^2$ decay estimates using Pitt's inequality for
  $u_1 \in L^{2\delta, m}(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$ when $n > \frac{2m\delta}{m - 1}$.
* `Papers.arxiv_2106_12342.dimension_bound_lt_iff` and
  `Papers.arxiv_2106_12342.dimension_bound_le_iff`: Remark 1.2 comparing $\frac{2m\delta}{m - 1}$
  and $\frac{4m\delta}{2 - m}$ across $m \in (1, 2)$.
* `Papers.arxiv_2106_12342.linear_estimates_pitt_weighted_sol`,
  `Papers.arxiv_2106_12342.linear_estimates_pitt_weighted_fracLap`,
  `Papers.arxiv_2106_12342.linear_estimates_pitt_weighted_deriv`,
  `Papers.arxiv_2106_12342.linear_estimates_pitt_weighted_L2_sol`,
  `Papers.arxiv_2106_12342.linear_estimates_pitt_weighted_L2_fracLap`, and
  `Papers.arxiv_2106_12342.linear_estimates_pitt_weighted_L2_deriv`: Corollary (Equations
  (1.12)–(1.17)), further improved decay when $u_0 \in L^{2\delta, m}(\mathbb{R}^n) \cap H^\sigma$.

## Source correspondence

* Section 1, Equation `(1.1)` & Section 3, Equation `(3.1)`: `evolutionSol`, `evolutionSolDeriv`,
  `evolutionSol_zero`, `evolutionSolDeriv_zero`, `fourier_evolutionSol_ae`,
  `fourier_evolutionSolDeriv_ae`.
* Section 1, Proposition (``, Equation `(1.3)`):
  `linear_estimates_unweighted`.
* Section 1, Theorem 1.1 (``, Equations `(1.6)`–`(1.11)`):
  `linear_estimates_pitt_sol`, `linear_estimates_pitt_fracLap`, `linear_estimates_pitt_deriv`,
  `linear_estimates_pitt_L2_sol`, `linear_estimates_pitt_L2_fracLap`,
  `linear_estimates_pitt_L2_deriv`.
* Section 1, Remark 1.2: `dimension_bound_lt_iff`, `dimension_bound_le_iff`.
* Section 1, Corollary (Equations `(1.12)`–`(1.17)`):
  `linear_estimates_pitt_weighted_sol`, `linear_estimates_pitt_weighted_fracLap`,
  `linear_estimates_pitt_weighted_deriv`, `linear_estimates_pitt_weighted_L2_sol`,
  `linear_estimates_pitt_weighted_L2_fracLap`, `linear_estimates_pitt_weighted_L2_deriv`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform

namespace Papers.arxiv_2106_12342

section PhysicalSpaceSolution

variable {n : ℕ}

/-- Physical-space $L^2(\mathbb{R}^n)$ solution $u(t, \cdot)$ to the linear structurally damped
$\sigma$-evolution Cauchy problem (Equation (1.1)), obtained by inverse Plancherel Fourier
transform of Equation (3.1). -/
def evolutionSol (σ δ t : ℝ) (u₀ u₁ : Space n → ℂ) : L2Space n := by
  classical
  let f := fourierSol σ δ t (fourierL2 u₀) (fourierL2 u₁)
  exact if hf : MemLp f 2 volume then
    (Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hf.toLp f) else 0

/-- Physical-space $L^2(\mathbb{R}^n)$ time derivative $\partial_t u(t, \cdot)$ of the solution
to Equation (1.1), obtained by inverse Plancherel Fourier transform of Equation (3.1) for
$i = 1$. -/
def evolutionSolDeriv (σ δ t : ℝ) (u₀ u₁ : Space n → ℂ) : L2Space n := by
  classical
  let f := fourierSolDeriv σ δ t (fourierL2 u₀) (fourierL2 u₁)
  exact if hf : MemLp f 2 volume then
    (Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hf.toLp f) else 0

/-- Fourier transform characterization of `evolutionSol` in $L^2(\mathbb{R}^n)$. -/
theorem fourier_evolutionSol_ae {σ δ t : ℝ} {u₀ u₁ : Space n → ℂ}
    (hf : MemLp (fourierSol σ δ t (fourierL2 u₀) (fourierL2 u₁)) 2 volume) :
    ((𝓕 (evolutionSol σ δ t u₀ u₁) : L2Space n) : Space n → ℂ) =ᵐ[volume]
      fourierSol σ δ t (fourierL2 u₀) (fourierL2 u₁) := by
  classical
  have hdef : evolutionSol σ δ t u₀ u₁ =
      (Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hf.toLp _) := by
    simp [evolutionSol, hf]
  rw [hdef]
  have happ : (𝓕 ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hf.toLp _)) : L2Space n) =
      hf.toLp _ :=
    (Lp.fourierTransformₗᵢ (Space n) ℂ).apply_symm_apply _
  rw [happ]
  exact hf.coeFn_toLp

/-- Fourier transform characterization of `evolutionSolDeriv` in $L^2(\mathbb{R}^n)$. -/
theorem fourier_evolutionSolDeriv_ae {σ δ t : ℝ} {u₀ u₁ : Space n → ℂ}
    (hf : MemLp (fourierSolDeriv σ δ t (fourierL2 u₀) (fourierL2 u₁)) 2 volume) :
    ((𝓕 (evolutionSolDeriv σ δ t u₀ u₁) : L2Space n) : Space n → ℂ) =ᵐ[volume]
      fourierSolDeriv σ δ t (fourierL2 u₀) (fourierL2 u₁) := by
  classical
  have hdef : evolutionSolDeriv σ δ t u₀ u₁ =
      (Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hf.toLp _) := by
    simp [evolutionSolDeriv, hf]
  rw [hdef]
  have happ : (𝓕 ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hf.toLp _)) : L2Space n) =
      hf.toLp _ :=
    (Lp.fourierTransformₗᵢ (Space n) ℂ).apply_symm_apply _
  rw [happ]
  exact hf.coeFn_toLp

/-- Initial condition $u(0, \cdot) = u_0$ in $L^2(\mathbb{R}^n)$ (Equation (1.1)). -/
theorem evolutionSol_zero (σ δ : ℝ) {u₀ : Space n → ℂ} (hu₀ : MemLp u₀ 2 volume)
    (u₁ : Space n → ℂ) :
    evolutionSol σ δ 0 u₀ u₁ = hu₀.toLp u₀ := by
  classical
  have hzero : fourierSol σ δ 0 (fourierL2 u₀) (fourierL2 u₁) = fourierL2 u₀ := by
    ext ξ; exact fourierSol_zero σ δ _ _ ξ
  have hf : MemLp (fourierSol σ δ 0 (fourierL2 u₀) (fourierL2 u₁)) 2 volume := by
    rw [hzero, fourierL2_eq_of_memLp hu₀]
    exact Lp.memLp _
  have htoLp : hf.toLp (fourierSol σ δ 0 (fourierL2 u₀) (fourierL2 u₁)) =
      (𝓕 (hu₀.toLp u₀) : L2Space n) := by
    ext1
    filter_upwards [hf.coeFn_toLp] with ξ hξ
    rw [hξ, hzero, fourierL2_eq_of_memLp hu₀]
  have hdef : evolutionSol σ δ 0 u₀ u₁ =
      (Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hf.toLp _) := by
    simp [evolutionSol, hf]
  rw [hdef, htoLp]
  exact (Lp.fourierTransformₗᵢ (Space n) ℂ).symm_apply_apply _

/-- Initial velocity condition $\partial_t u(0, \cdot) = u_1$ in $L^2(\mathbb{R}^n)$
(Equation (1.1)). -/
theorem evolutionSolDeriv_zero (σ δ : ℝ) (u₀ : Space n → ℂ) {u₁ : Space n → ℂ}
    (hu₁ : MemLp u₁ 2 volume) :
    evolutionSolDeriv σ δ 0 u₀ u₁ = hu₁.toLp u₁ := by
  classical
  have hzero : fourierSolDeriv σ δ 0 (fourierL2 u₀) (fourierL2 u₁) = fourierL2 u₁ := by
    ext ξ; exact fourierSolDeriv_zero σ δ _ _ ξ
  have hf : MemLp (fourierSolDeriv σ δ 0 (fourierL2 u₀) (fourierL2 u₁)) 2 volume := by
    rw [hzero, fourierL2_eq_of_memLp hu₁]
    exact Lp.memLp _
  have htoLp : hf.toLp (fourierSolDeriv σ δ 0 (fourierL2 u₀) (fourierL2 u₁)) =
      (𝓕 (hu₁.toLp u₁) : L2Space n) := by
    ext1
    filter_upwards [hf.coeFn_toLp] with ξ hξ
    rw [hξ, hzero, fourierL2_eq_of_memLp hu₁]
  have hdef : evolutionSolDeriv σ δ 0 u₀ u₁ =
      (Lp.fourierTransformₗᵢ (Space n) ℂ).symm (hf.toLp _) := by
    simp [evolutionSolDeriv, hf]
  rw [hdef, htoLp]
  exact (Lp.fourierTransformₗᵢ (Space n) ℂ).symm_apply_apply _

private lemma eLpNorm_Lp_symm_fourier_eq (g : L2Space n) :
    eLpNorm (((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g : L2Space n) : Space n → ℂ) 2 volume =
      eLpNorm (g : Space n → ℂ) 2 volume := by
  have h1 : ENNReal.ofReal ‖(Lp.fourierTransformₗᵢ (Space n) ℂ).symm g‖ = ENNReal.ofReal ‖g‖ := by
    rw [LinearIsometryEquiv.norm_map]
  rw [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at h1
  exact h1

/-- Plancherel upper bound on the $L^2(\mathbb{R}^n)$ norm of `evolutionSol`. -/
lemma eLpNorm_evolutionSol_le (σ δ t : ℝ) (u₀ u₁ : Space n → ℂ) :
    eLpNorm (evolutionSol σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
      eLpNorm (fourierSol σ δ t (fourierL2 u₀) (fourierL2 u₁)) 2 volume := by
  classical
  dsimp only [evolutionSol]
  split_ifs with hf
  · rw [eLpNorm_Lp_symm_fourier_eq]
    exact (eLpNorm_congr_ae hf.coeFn_toLp).le
  · rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
    exact bot_le

/-- Plancherel upper bound on the $L^2(\mathbb{R}^n)$ norm of `evolutionSolDeriv`. -/
lemma eLpNorm_evolutionSolDeriv_le (σ δ t : ℝ) (u₀ u₁ : Space n → ℂ) :
    eLpNorm (evolutionSolDeriv σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
      eLpNorm (fourierSolDeriv σ δ t (fourierL2 u₀) (fourierL2 u₁)) 2 volume := by
  classical
  dsimp only [evolutionSolDeriv]
  split_ifs with hf
  · rw [eLpNorm_Lp_symm_fourier_eq]
    exact (eLpNorm_congr_ae hf.coeFn_toLp).le
  · rw [eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
    exact bot_le

/-- Plancherel upper bound on the $L^2(\mathbb{R}^n)$ norm of
`(-Δ)^{a/2} (evolutionSol σ δ t u₀ u₁)`. -/
lemma eLpNorm_fractionalLaplacianLp_evolutionSol_le (a σ δ t : ℝ) (u₀ u₁ : Space n → ℂ) :
    eLpNorm (fractionalLaplacianLp (a / 2) (evolutionSol σ δ t u₀ u₁) : Space n → ℂ) 2 volume ≤
      eLpNorm (fun ξ : Space n ↦
        ((‖ξ‖ ^ a : ℝ) : ℂ) * fourierSol σ δ t (fourierL2 u₀) (fourierL2 u₁) ξ) 2 volume := by
  classical
  by_cases hf : MemLp (fourierSol σ δ t (fourierL2 u₀) (fourierL2 u₁)) 2 volume
  · by_cases hsob : MemFractionalSobolev (a / 2) (evolutionSol σ δ t u₀ u₁)
    · have h1 : eLpNorm (fractionalLaplacianLp (a / 2) (evolutionSol σ δ t u₀ u₁) : Space n → ℂ)
          2 volume =
          eLpNorm ((𝓕 (fractionalLaplacianLp (a / 2) (evolutionSol σ δ t u₀ u₁)) : L2Space n) :
            Space n → ℂ) 2 volume := by
        have hn : ENNReal.ofReal ‖(𝓕 (fractionalLaplacianLp (a / 2) (evolutionSol σ δ t u₀ u₁)) :
            L2Space n)‖ =
            ENNReal.ofReal ‖fractionalLaplacianLp (a / 2) (evolutionSol σ δ t u₀ u₁)‖ := by
          rw [Lp.norm_fourier_eq]
        rw [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at hn
        exact hn.symm
      rw [h1]
      refine (eLpNorm_congr_ae ?_).le
      filter_upwards [fourier_fractionalLaplacianLp hsob, fourier_evolutionSol_ae hf] with ξ hξ1 hξ2
      rw [hξ1, hξ2, fractionalLaplacianSymbol_def, mul_div_cancel₀ a two_ne_zero]
    · rw [fractionalLaplacianLp_of_not_mem hsob,
        eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
      exact bot_le
  · have hu_zero : evolutionSol σ δ t u₀ u₁ = 0 := by
      simp [evolutionSol, hf]
    rw [hu_zero]
    by_cases hsob : MemFractionalSobolev (a / 2) (0 : L2Space n)
    · have h1 : eLpNorm (fractionalLaplacianLp (a / 2) (0 : L2Space n) : Space n → ℂ) 2 volume =
          eLpNorm ((𝓕 (fractionalLaplacianLp (a / 2) (0 : L2Space n)) : L2Space n) : Space n → ℂ)
            2 volume := by
        have hn : ENNReal.ofReal ‖(𝓕 (fractionalLaplacianLp (a / 2) (0 : L2Space n)) :
            L2Space n)‖ =
            ENNReal.ofReal ‖fractionalLaplacianLp (a / 2) (0 : L2Space n)‖ := by
          rw [Lp.norm_fourier_eq]
        rw [Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
          ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)] at hn
        exact hn.symm
      rw [h1]
      have hae0 : ((𝓕 (fractionalLaplacianLp (a / 2) (0 : L2Space n)) : L2Space n) :
          Space n → ℂ) =ᵐ[volume] 0 := by
        have hf0 : ((𝓕 (0 : L2Space n) : L2Space n) : Space n → ℂ) =ᵐ[volume] 0 := by
          have : (𝓕 (0 : L2Space n) : L2Space n) = 0 := map_zero _
          rw [this]; exact Lp.coeFn_zero _ _ _
        filter_upwards [fourier_fractionalLaplacianLp hsob, hf0] with ξ h1' h2'
        rw [h1', h2', Pi.zero_apply, mul_zero]
      rw [eLpNorm_congr_ae hae0, eLpNorm_zero]
      exact bot_le
    · rw [fractionalLaplacianLp_of_not_mem hsob,
        eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
      exact bot_le

end PhysicalSpaceSolution

section FrequencyAssemblyHelpers

/-- Exponential decay dominates every polynomial power: for `γ > 0` and any `e : ℝ`, there exists
`C > 0` such that `e^{-γ t} ≤ C (1 + t)^e` for all `t ≥ 0`. -/
private lemma exists_exp_neg_le_one_add_rpow {γ : ℝ} (hγ : 0 < γ) (e : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → Real.exp (-γ * t) ≤ C * (1 + t) ^ e := by
  let p : ℝ := max (-e) 0
  have hp : 0 ≤ p := le_max_right _ _
  obtain ⟨C_p, hC_p_pos, hC_p⟩ := rpow_mul_exp_neg_le_const hp
  let C : ℝ := Real.exp γ * C_p * γ ^ (-p)
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have h1t_pos : 0 < 1 + t := by linarith
  have h1t_ge1 : 1 ≤ 1 + t := by linarith
  have hpow_le : (1 + t) ^ (-e) ≤ (1 + t) ^ p :=
    Real.rpow_le_rpow_of_exponent_le h1t_ge1 (le_max_left _ _)
  have hgam := hC_p (γ * (1 + t)) (by positivity)
  have hsplit : Real.exp (-γ * t) = Real.exp γ * Real.exp (-(γ * (1 + t))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul_pow : (γ * (1 + t)) ^ p = γ ^ p * (1 + t) ^ p :=
    Real.mul_rpow hγ.le h1t_pos.le
  rw [hmul_pow] at hgam
  have h1t_exp : (1 + t) ^ p * Real.exp (-(γ * (1 + t))) ≤ C_p * γ ^ (-p) := by
    have hγp_pos : 0 < γ ^ p := Real.rpow_pos_of_pos hγ p
    rw [Real.rpow_neg hγ.le, le_mul_inv_iff₀ hγp_pos]
    calc (1 + t) ^ p * Real.exp (-(γ * (1 + t))) * γ ^ p
        = γ ^ p * (1 + t) ^ p * Real.exp (-(γ * (1 + t))) := by ring
      _ ≤ C_p := hgam
  have hprod : (1 + t) ^ (-e) * Real.exp (-γ * t) ≤ C := by
    calc (1 + t) ^ (-e) * Real.exp (-γ * t)
        ≤ (1 + t) ^ p * (Real.exp γ * Real.exp (-(γ * (1 + t)))) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = Real.exp γ * ((1 + t) ^ p * Real.exp (-(γ * (1 + t)))) := by ring
      _ ≤ Real.exp γ * (C_p * γ ^ (-p)) :=
          mul_le_mul_of_nonneg_left h1t_exp (Real.exp_pos _).le
      _ = C := by dsimp only [C]; ring
  have hrpow_pos : 0 < (1 + t) ^ (-e) := Real.rpow_pos_of_pos h1t_pos (-e)
  have hinv : ((1 + t) ^ (-e))⁻¹ = (1 + t) ^ e := by
    rw [← Real.rpow_neg h1t_pos.le]; congr 1; ring
  rw [← hinv, le_mul_inv_iff₀ hrpow_pos, mul_comm]
  exact hprod

/-- Combines low-frequency (`‖ξ‖ ≤ r₀`) and high-frequency (`r₀ < ‖ξ‖`) `L²` estimates for
`((‖ξ‖ ^ a : ℝ) : ℂ) * (K₀(t, ξ) û₀(ξ) + K₁(t, ξ) û₁(ξ))` into a global `L²` bound. -/
private lemma exists_freq_split_two_data_bound {n : ℕ} {σ δ a e₀ e₁ : ℝ}
    {K₀ K₁ : ℝ → Space n → ℂ}
    (hK₀_meas : ∀ t : ℝ, Measurable (K₀ t))
    (hK₁_meas : ∀ t : ℝ, Measurable (K₁ t))
    {W₀_low W₀_high W₁_low W₁_high : (Space n → ℂ) → ℝ≥0∞}
    (h_low₀ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * K₀ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * W₀_low u₀)
    (h_high₀ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * K₀ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₀_high u₀)
    (h_low₁ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ, MemLp u₁ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * K₁ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₁) * W₁_low u₁)
    (h_high₁ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * K₁ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₁_high u₁) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (fun ξ : Space n ↦
          ((‖ξ‖ ^ a : ℝ) : ℂ) * (K₀ t ξ * fourierL2 u₀ ξ + K₁ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * (W₀_low u₀ + W₀_high u₀) +
          ENNReal.ofReal (C * (1 + t) ^ e₁) * (W₁_low u₁ + W₁_high u₁) := by
  obtain ⟨C_l0, hC_l0, hB_l0⟩ := h_low₀
  obtain ⟨C_h0, hC_h0, γ₀, hγ₀, hB_h0⟩ := h_high₀
  obtain ⟨C_l1, hC_l1, hB_l1⟩ := h_low₁
  obtain ⟨C_h1, hC_h1, γ₁, hγ₁, hB_h1⟩ := h_high₁
  obtain ⟨C_e0, hC_e0, hE₀⟩ := exists_exp_neg_le_one_add_rpow hγ₀ e₀
  obtain ⟨C_e1, hC_e1, hE₁⟩ := exists_exp_neg_le_one_add_rpow hγ₁ e₁
  let C_tot : ℝ := max (max C_l0 (C_h0 * C_e0)) (max C_l1 (C_h1 * C_e1))
  refine ⟨C_tot, by positivity, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have h1t_pos : 0 < 1 + t := by linarith
  have _ := hK₀_meas
  have _ := hK₁_meas
  let s_low : Set (Space n) := {ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}
  let s_high : Set (Space n) := {ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}
  have hs_compl : s_lowᶜ = s_high := by
    ext ξ; simp [s_low, s_high, not_le]
  let G₀ : Space n → ℂ := fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * K₀ t ξ * fourierL2 u₀ ξ
  let G₁ : Space n → ℂ := fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * K₁ t ξ * fourierL2 u₁ ξ
  have hF_eq : (fun ξ : Space n ↦
      ((‖ξ‖ ^ a : ℝ) : ℂ) * (K₀ t ξ * fourierL2 u₀ ξ + K₁ t ξ * fourierL2 u₁ ξ)) =
      G₀ + G₁ := by
    ext ξ; simp only [Pi.add_apply, G₀, G₁]; ring
  have h_ind_low : s_low.indicator (G₀ + G₁) = s_low.indicator G₀ + s_low.indicator G₁ := by
    ext ξ; simp only [Pi.add_apply, Set.indicator_apply]; split_ifs <;> simp
  have h_ind_high : s_high.indicator (G₀ + G₁) = s_high.indicator G₀ + s_high.indicator G₁ := by
    ext ξ; simp only [Pi.add_apply, Set.indicator_apply]; split_ifs <;> simp
  rw [hF_eq, ← Set.indicator_self_add_compl s_low (G₀ + G₁), hs_compl, h_ind_low, h_ind_high]
  have hC0_l : C_l0 ≤ C_tot := (le_max_left _ _).trans (le_max_left _ _)
  have hC0_h : C_h0 * C_e0 ≤ C_tot := (le_max_right _ _).trans (le_max_left _ _)
  have hC1_l : C_l1 ≤ C_tot := (le_max_left _ _).trans (le_max_right _ _)
  have hC1_h : C_h1 * C_e1 ≤ C_tot := (le_max_right _ _).trans (le_max_right _ _)
  have h0_low : eLpNorm (s_low.indicator G₀) 2 volume ≤
      ENNReal.ofReal (C_tot * (1 + t) ^ e₀) * W₀_low u₀ := by
    refine (hB_l0 t ht u₀ hu₀).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    exact mul_le_mul_of_nonneg_right hC0_l (by positivity)
  have h0_high : eLpNorm (s_high.indicator G₀) 2 volume ≤
      ENNReal.ofReal (C_tot * (1 + t) ^ e₀) * W₀_high u₀ := by
    refine (hB_h0 t ht u₀).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    calc C_h0 * Real.exp (-γ₀ * t)
        ≤ C_h0 * (C_e0 * (1 + t) ^ e₀) :=
          mul_le_mul_of_nonneg_left (hE₀ t ht) hC_h0.le
      _ = (C_h0 * C_e0) * (1 + t) ^ e₀ := by ring
      _ ≤ C_tot * (1 + t) ^ e₀ := mul_le_mul_of_nonneg_right hC0_h (by positivity)
  have h1_low : eLpNorm (s_low.indicator G₁) 2 volume ≤
      ENNReal.ofReal (C_tot * (1 + t) ^ e₁) * W₁_low u₁ := by
    refine (hB_l1 t ht u₁ hu₁).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    exact mul_le_mul_of_nonneg_right hC1_l (by positivity)
  have h1_high : eLpNorm (s_high.indicator G₁) 2 volume ≤
      ENNReal.ofReal (C_tot * (1 + t) ^ e₁) * W₁_high u₁ := by
    refine (hB_h1 t ht u₁).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    calc C_h1 * Real.exp (-γ₁ * t)
        ≤ C_h1 * (C_e1 * (1 + t) ^ e₁) :=
          mul_le_mul_of_nonneg_left (hE₁ t ht) hC_h1.le
      _ = (C_h1 * C_e1) * (1 + t) ^ e₁ := by ring
      _ ≤ C_tot * (1 + t) ^ e₁ := mul_le_mul_of_nonneg_right hC1_h (by positivity)
  calc eLpNorm ((s_low.indicator G₀ + s_low.indicator G₁) +
          (s_high.indicator G₀ + s_high.indicator G₁)) 2 volume
      ≤ eLpNorm (s_low.indicator G₀ + s_low.indicator G₁) 2 volume +
          eLpNorm (s_high.indicator G₀ + s_high.indicator G₁) 2 volume :=
        eLpNorm_add_le one_le_two
    _ ≤ (eLpNorm (s_low.indicator G₀) 2 volume + eLpNorm (s_low.indicator G₁) 2 volume) +
          (eLpNorm (s_high.indicator G₀) 2 volume + eLpNorm (s_high.indicator G₁) 2 volume) :=
        add_le_add (eLpNorm_add_le one_le_two) (eLpNorm_add_le one_le_two)
    _ ≤ (ENNReal.ofReal (C_tot * (1 + t) ^ e₀) * W₀_low u₀ +
          ENNReal.ofReal (C_tot * (1 + t) ^ e₁) * W₁_low u₁) +
        (ENNReal.ofReal (C_tot * (1 + t) ^ e₀) * W₀_high u₀ +
          ENNReal.ofReal (C_tot * (1 + t) ^ e₁) * W₁_high u₁) :=
        add_le_add (add_le_add h0_low h1_low) (add_le_add h0_high h1_high)
    _ = ENNReal.ofReal (C_tot * (1 + t) ^ e₀) * (W₀_low u₀ + W₀_high u₀) +
          ENNReal.ofReal (C_tot * (1 + t) ^ e₁) * (W₁_low u₁ + W₁_high u₁) := by
        rw [mul_add, mul_add]; ac_rfl

/-- Specialization of `exists_freq_split_two_data_bound` at `a = 0` for `evolutionSol`. -/
private lemma exists_evolutionSol_bound {n : ℕ} {σ δ e₀ e₁ : ℝ}
    {W₀_low W₀_high W₁_low W₁_high : (Space n → ℂ) → ℝ≥0∞}
    (h_low₀ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ))
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * W₀_low u₀)
    (h_high₀ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ))
          2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₀_high u₀)
    (h_low₁ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ, MemLp u₁ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ))
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₁) * W₁_low u₁)
    (h_high₁ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ))
          2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₁_high u₁) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (evolutionSol σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * (W₀_low u₀ + W₀_high u₀) +
          ENNReal.ofReal (C * (1 + t) ^ e₁) * (W₁_low u₁ + W₁_high u₁) := by
  obtain ⟨C, hC_pos, hB⟩ := exists_freq_split_two_data_bound
    (fun t ↦ (measurable_solKernels (n := n) σ δ t).1)
    (fun t ↦ (measurable_solKernels (n := n) σ δ t).2.2.1)
    h_low₀ h_high₀ h_low₁ h_high₁
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  refine (eLpNorm_evolutionSol_le σ δ t u₀ u₁).trans ?_
  have heq : fourierSol σ δ t (fourierL2 u₀) (fourierL2 u₁) =
      fun ξ : Space n ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) *
        (solKernelZero σ δ t ξ * fourierL2 u₀ ξ + solKernelOne σ δ t ξ * fourierL2 u₁ ξ) := by
    ext ξ; simp [fourierSol_def]
  rw [heq]
  exact hB t ht u₀ u₁ hu₀ hu₁

/-- Specialization of `exists_freq_split_two_data_bound` for
`fractionalLaplacianLp (a / 2) (evolutionSol σ δ t u₀ u₁)`. -/
private lemma exists_fracLap_evolutionSol_bound {n : ℕ} {a σ δ e₀ e₁ : ℝ}
    {W₀_low W₀_high W₁_low W₁_high : (Space n → ℂ) → ℝ≥0∞}
    (h_low₀ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * W₀_low u₀)
    (h_high₀ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₀_high u₀)
    (h_low₁ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ, MemLp u₁ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₁) * W₁_low u₁)
    (h_high₁ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₁_high u₁) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (fractionalLaplacianLp (a / 2) (evolutionSol σ δ t u₀ u₁) : Space n → ℂ)
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * (W₀_low u₀ + W₀_high u₀) +
          ENNReal.ofReal (C * (1 + t) ^ e₁) * (W₁_low u₁ + W₁_high u₁) := by
  obtain ⟨C, hC_pos, hB⟩ := exists_freq_split_two_data_bound
    (fun t ↦ (measurable_solKernels (n := n) σ δ t).1)
    (fun t ↦ (measurable_solKernels (n := n) σ δ t).2.2.1)
    h_low₀ h_high₀ h_low₁ h_high₁
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  refine (eLpNorm_fractionalLaplacianLp_evolutionSol_le a σ δ t u₀ u₁).trans ?_
  simpa only [fourierSol_def] using hB t ht u₀ u₁ hu₀ hu₁

/-- Specialization of `exists_freq_split_two_data_bound` for `evolutionSolDeriv`. -/
private lemma exists_evolutionSolDeriv_bound {n : ℕ} {a σ δ e₀ e₁ : ℝ}
    {W₀_low W₀_high W₁_low W₁_high : (Space n → ℂ) → ℝ≥0∞}
    (h_low₀ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ * fourierL2 u₀ ξ))
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * W₀_low u₀)
    (h_high₀ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ * fourierL2 u₀ ξ))
          2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₀_high u₀)
    (h_low₁ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ, MemLp u₁ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ * fourierL2 u₁ ξ))
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₁) * W₁_low u₁)
    (h_high₁ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ * fourierL2 u₁ ξ))
          2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₁_high u₁) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (fun ξ : Space n ↦
          ((‖ξ‖ ^ a : ℝ) : ℂ) * fourierSolDeriv σ δ t (fourierL2 u₀) (fourierL2 u₁) ξ)
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * (W₀_low u₀ + W₀_high u₀) +
          ENNReal.ofReal (C * (1 + t) ^ e₁) * (W₁_low u₁ + W₁_high u₁) := by
  obtain ⟨C, hC_pos, hB⟩ := exists_freq_split_two_data_bound
    (fun t ↦ (measurable_solKernels (n := n) σ δ t).2.1)
    (fun t ↦ (measurable_solKernels (n := n) σ δ t).2.2.2)
    h_low₀ h_high₀ h_low₁ h_high₁
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  simpa only [fourierSolDeriv_def] using hB t ht u₀ u₁ hu₀ hu₁

/-- Wrapper extracting the first (`i = 0`) conjuncts from paired low/high-frequency bounds for
`evolutionSol`. -/
private lemma exists_evolutionSol_fst {n : ℕ} {σ δ e₀ e₁ : ℝ}
    (W₀_low W₀_high W₁_low W₁_high : (Space n → ℂ) → ℝ≥0∞)
    {P₀_d : ℝ → ℝ → (Space n → ℂ) → Prop} {Q₀_d : ℝ → ℝ → ℝ → (Space n → ℂ) → Prop}
    {P₁_d : ℝ → ℝ → (Space n → ℂ) → Prop} {Q₁_d : ℝ → ℝ → ℝ → (Space n → ℂ) → Prop}
    (h_low₀ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ))
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * W₀_low u₀ ∧ P₀_d C t u₀)
    (h_high₀ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ))
          2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₀_high u₀ ∧ Q₀_d C γ t u₀)
    (h_low₁ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ, MemLp u₁ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ))
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₁) * W₁_low u₁ ∧ P₁_d C t u₁)
    (h_high₁ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ))
          2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₁_high u₁ ∧ Q₁_d C γ t u₁) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (evolutionSol σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * (W₀_low u₀ + W₀_high u₀) +
          ENNReal.ofReal (C * (1 + t) ^ e₁) * (W₁_low u₁ + W₁_high u₁) := by
  obtain ⟨C₀, hC₀, hB₀⟩ := h_low₀
  obtain ⟨Ch₀, hCh₀, γ₀, hγ₀, hH₀⟩ := h_high₀
  obtain ⟨C₁, hC₁, hB₁⟩ := h_low₁
  obtain ⟨Ch₁, hCh₁, γ₁, hγ₁, hH₁⟩ := h_high₁
  exact exists_evolutionSol_bound
    ⟨C₀, hC₀, fun t ht u₀ hu₀ ↦ (hB₀ t ht u₀ hu₀).1⟩
    ⟨Ch₀, hCh₀, γ₀, hγ₀, fun t ht u₀ ↦ (hH₀ t ht u₀).1⟩
    ⟨C₁, hC₁, fun t ht u₁ hu₁ ↦ (hB₁ t ht u₁ hu₁).1⟩
    ⟨Ch₁, hCh₁, γ₁, hγ₁, fun t ht u₁ ↦ (hH₁ t ht u₁).1⟩

/-- Wrapper extracting the first (`i = 0`) conjuncts from paired low/high-frequency bounds for
`fractionalLaplacianLp (a / 2) (evolutionSol σ δ t u₀ u₁)`. -/
private lemma exists_fracLap_evolutionSol_fst {n : ℕ} {a σ δ e₀ e₁ : ℝ}
    (W₀_low W₀_high W₁_low W₁_high : (Space n → ℂ) → ℝ≥0∞)
    {P₀_d : ℝ → ℝ → (Space n → ℂ) → Prop} {Q₀_d : ℝ → ℝ → ℝ → (Space n → ℂ) → Prop}
    {P₁_d : ℝ → ℝ → (Space n → ℂ) → Prop} {Q₁_d : ℝ → ℝ → ℝ → (Space n → ℂ) → Prop}
    (h_low₀ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * W₀_low u₀ ∧ P₀_d C t u₀)
    (h_high₀ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₀_high u₀ ∧ Q₀_d C γ t u₀)
    (h_low₁ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ, MemLp u₁ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₁) * W₁_low u₁ ∧ P₁_d C t u₁)
    (h_high₁ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ,
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₁_high u₁ ∧ Q₁_d C γ t u₁) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (fractionalLaplacianLp (a / 2) (evolutionSol σ δ t u₀ u₁) : Space n → ℂ)
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * (W₀_low u₀ + W₀_high u₀) +
          ENNReal.ofReal (C * (1 + t) ^ e₁) * (W₁_low u₁ + W₁_high u₁) := by
  obtain ⟨C₀, hC₀, hB₀⟩ := h_low₀
  obtain ⟨Ch₀, hCh₀, γ₀, hγ₀, hH₀⟩ := h_high₀
  obtain ⟨C₁, hC₁, hB₁⟩ := h_low₁
  obtain ⟨Ch₁, hCh₁, γ₁, hγ₁, hH₁⟩ := h_high₁
  exact exists_fracLap_evolutionSol_bound
    ⟨C₀, hC₀, fun t ht u₀ hu₀ ↦ (hB₀ t ht u₀ hu₀).1⟩
    ⟨Ch₀, hCh₀, γ₀, hγ₀, fun t ht u₀ ↦ (hH₀ t ht u₀).1⟩
    ⟨C₁, hC₁, fun t ht u₁ hu₁ ↦ (hB₁ t ht u₁ hu₁).1⟩
    ⟨Ch₁, hCh₁, γ₁, hγ₁, fun t ht u₁ ↦ (hH₁ t ht u₁).1⟩

/-- Wrapper extracting the second (`i = 1`) conjuncts from paired low/high-frequency bounds at
`a = 0` for `evolutionSolDeriv`. -/
private lemma exists_evolutionSolDeriv_snd {n : ℕ} {σ δ e₀ e₁ : ℝ}
    (W₀_low W₀_high W₁_low W₁_high : (Space n → ℂ) → ℝ≥0∞)
    {P₀_f : ℝ → ℝ → (Space n → ℂ) → Prop} {Q₀_f : ℝ → ℝ → ℝ → (Space n → ℂ) → Prop}
    {P₁_f : ℝ → ℝ → (Space n → ℂ) → Prop} {Q₁_f : ℝ → ℝ → ℝ → (Space n → ℂ) → Prop}
    (h_low₀ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      P₀_f C t u₀ ∧
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ * fourierL2 u₀ ξ))
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * W₀_low u₀)
    (h_high₀ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ,
      Q₀_f C γ t u₀ ∧
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ * fourierL2 u₀ ξ))
          2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₀_high u₀)
    (h_low₁ : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ, MemLp u₁ 2 volume →
      P₁_f C t u₁ ∧
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ * fourierL2 u₁ ξ))
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₁) * W₁_low u₁)
    (h_high₁ : ∃ C > 0, ∃ γ > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ,
      Q₁_f C γ t u₁ ∧
      eLpNorm ({ξ : Space n | lowFreqCutoff σ δ < ‖ξ‖}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ * fourierL2 u₁ ξ))
          2 volume ≤
        ENNReal.ofReal (C * Real.exp (-γ * t)) * W₁_high u₁) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (evolutionSolDeriv σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ e₀) * (W₀_low u₀ + W₀_high u₀) +
          ENNReal.ofReal (C * (1 + t) ^ e₁) * (W₁_low u₁ + W₁_high u₁) := by
  obtain ⟨C₀, hC₀, hB₀⟩ := h_low₀
  obtain ⟨Ch₀, hCh₀, γ₀, hγ₀, hH₀⟩ := h_high₀
  obtain ⟨C₁, hC₁, hB₁⟩ := h_low₁
  obtain ⟨Ch₁, hCh₁, γ₁, hγ₁, hH₁⟩ := h_high₁
  obtain ⟨C, hC_pos, hB⟩ := exists_evolutionSolDeriv_bound
    ⟨C₀, hC₀, fun t ht u₀ hu₀ ↦ (hB₀ t ht u₀ hu₀).2⟩
    ⟨Ch₀, hCh₀, γ₀, hγ₀, fun t ht u₀ ↦ (hH₀ t ht u₀).2⟩
    ⟨C₁, hC₁, fun t ht u₁ hu₁ ↦ (hB₁ t ht u₁ hu₁).2⟩
    ⟨Ch₁, hCh₁, γ₁, hγ₁, fun t ht u₁ ↦ (hH₁ t ht u₁).2⟩
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  refine (eLpNorm_evolutionSolDeriv_le σ δ t u₀ u₁).trans ?_
  have hB' := hB t ht u₀ u₁ hu₀ hu₁
  simp only [Real.rpow_zero, Complex.ofReal_one, one_mul] at hB'
  exact hB'

end FrequencyAssemblyHelpers

section MainLinearEstimates

/-- **Proposition (``, Equation (1.3))** (Dao, 2020; D'Abbicco–Ebert,
2017): for `1 ≤ n`, `0 < 2δ < σ`, `m ∈ [1, 2)`, `a ≥ 0`, `j ∈ {0, 1}`, and
`n > 2m(2δ - a)/(2 - m)`, the solution `u` to Equation (1.1) satisfies the unweighted
`(L^m ∩ L²) - L²` decay estimate
`‖∂_t^j (-Δ)^{a/2} u(t, ·)‖_{L²}` is bounded up to a constant by
`(1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2) - (a + 2j(σ - δ))/(2(σ - δ))} ‖u₀‖_{L^m ∩ H^{a + jσ}}` plus
`(1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2) - (a - 2δ)/(2(σ - δ)) - j}`
`‖u₁‖_{L^m ∩ H^{\max\{0, a + (j - 1)σ\}}}`. -/
theorem linear_estimates_unweighted {n j : ℕ} {σ δ m a : ℝ}
    (hn : 1 ≤ n) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_ge : 1 ≤ m) (hm_lt : m < 2) (ha : 0 ≤ a)
    (hj : j ≤ 1) (hdim : 2 * m * (2 * δ - a) / (2 - m) < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (fun ξ : Space n ↦
          ((‖ξ‖ ^ a : ℝ) : ℂ) *
            (if j = 0 then fourierSol σ δ t (fourierL2 u₀) (fourierL2 u₁) ξ
             else fourierSolDeriv σ δ t (fourierL2 u₀) (fourierL2 u₁) ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
              (a + 2 * (j : ℝ) * (σ - δ)) / (2 * (σ - δ)))) *
          lpInterSobolevNorm m (a + (j : ℝ) * σ) u₀ +
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
              (a - 2 * δ) / (2 * (σ - δ)) - (j : ℝ))) *
          lpInterSobolevNorm m (max 0 (a + ((j : ℝ) - 1) * σ)) u₁ := by
  obtain ⟨C_u0_1, hC_u0_1_pos, h_u0_1⟩ :=
    exists_lowFreq_u0_hy_L2_bound_one (n := n) hn hδ h2δ ha
  have h_u0_low : ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - a / (2 * (σ - δ)))) *
          eLpNorm u₀ (ENNReal.ofReal m) volume ∧
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
              (a + 2 * (σ - δ)) / (2 * (σ - δ)))) *
          eLpNorm u₀ (ENNReal.ofReal m) volume := by
    rcases eq_or_lt_of_le hm_ge with rfl | hm_gt
    · have h1_div : (1 : ℝ) / (1 : ℝ) - 1 / 2 = 1 - 1 / 2 := by norm_num
      refine ⟨C_u0_1, hC_u0_1_pos, fun t ht u₀ hu₀ ↦ ?_⟩
      rw [ENNReal.ofReal_one]
      simp only [h1_div]
      exact h_u0_1 t ht u₀ hu₀
    · exact exists_lowFreq_u0_hy_L2_bound (n := n) hn hδ h2δ hm_gt hm_lt.le ha
  obtain ⟨C_u0, hC_u0_pos, hB_u0⟩ := h_u0_low
  obtain ⟨C_u1, hC_u1_pos, hB_u1⟩ :=
    exists_lowFreq_u1_hy_L2_bound (n := n) hn hδ h2δ hm_ge hm_lt ha hdim
  obtain ⟨C_h0, hC_h0_pos, γ₀, hγ₀_pos, hH_u0⟩ :=
    exists_highFreq_u0_L2_bound (n := n) hδ h2δ ha
  obtain ⟨C_h1, hC_h1_pos, γ₁, hγ₁_pos, hH_u1⟩ :=
    exists_highFreq_u1_L2_bound (n := n) hδ h2δ ha
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · obtain ⟨C, hC_pos, hB⟩ := exists_freq_split_two_data_bound
      (fun t ↦ (measurable_solKernels (n := n) σ δ t).1)
      (fun t ↦ (measurable_solKernels (n := n) σ δ t).2.2.1)
      ⟨C_u0, hC_u0_pos, fun t ht u₀ hu₀ ↦ (hB_u0 t ht u₀ hu₀).1⟩
      ⟨C_h0, hC_h0_pos, γ₀, hγ₀_pos, fun t ht u₀ ↦ (hH_u0 t ht u₀).1⟩
      ⟨C_u1, hC_u1_pos, fun t ht u₁ hu₁ ↦ (hB_u1 t ht u₁ hu₁).1⟩
      ⟨C_h1, hC_h1_pos, γ₁, hγ₁_pos, fun t ht u₁ ↦ (hH_u1 t ht u₁).1⟩
    refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
    have he₀ : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
        (a + 2 * ((0 : ℕ) : ℝ) * (σ - δ)) / (2 * (σ - δ)) =
        -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - a / (2 * (σ - δ)) := by simp
    have he₁ : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
        (a - 2 * δ) / (2 * (σ - δ)) - ((0 : ℕ) : ℝ) =
        -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (a - 2 * δ) / (2 * (σ - δ)) := by simp
    have hs₀ : a + ((0 : ℕ) : ℝ) * σ = a := by simp
    have hs₁ : max (0 : ℝ) (a + (((0 : ℕ) : ℝ) - 1) * σ) = max (a - σ) 0 := by
      simp [max_comm, sub_eq_add_neg]
    rw [he₀, he₁, hs₀, hs₁]
    simpa only [↓reduceIte, lpInterSobolevNorm_def, fourierSol_def] using hB t ht u₀ u₁ hu₀ hu₁
  · obtain ⟨C, hC_pos, hB⟩ := exists_freq_split_two_data_bound
      (fun t ↦ (measurable_solKernels (n := n) σ δ t).2.1)
      (fun t ↦ (measurable_solKernels (n := n) σ δ t).2.2.2)
      ⟨C_u0, hC_u0_pos, fun t ht u₀ hu₀ ↦ (hB_u0 t ht u₀ hu₀).2⟩
      ⟨C_h0, hC_h0_pos, γ₀, hγ₀_pos, fun t ht u₀ ↦ (hH_u0 t ht u₀).2⟩
      ⟨C_u1, hC_u1_pos, fun t ht u₁ hu₁ ↦ (hB_u1 t ht u₁ hu₁).2⟩
      ⟨C_h1, hC_h1_pos, γ₁, hγ₁_pos, fun t ht u₁ ↦ (hH_u1 t ht u₁).2⟩
    refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
    have he₀ : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
        (a + 2 * ((1 : ℕ) : ℝ) * (σ - δ)) / (2 * (σ - δ)) =
        -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (a + 2 * (σ - δ)) / (2 * (σ - δ)) := by
      simp
    have he₁ : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
        (a - 2 * δ) / (2 * (σ - δ)) - ((1 : ℕ) : ℝ) =
        -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (a - 2 * δ) / (2 * (σ - δ)) - 1 := by
      simp
    have hs₀ : a + ((1 : ℕ) : ℝ) * σ = a + σ := by simp
    have hs₁ : max (0 : ℝ) (a + (((1 : ℕ) : ℝ) - 1) * σ) = a := by
      simp [max_eq_right ha]
    rw [he₀, he₁, hs₀, hs₁]
    simpa only [Nat.one_ne_zero, ↓reduceIte, lpInterSobolevNorm_def, fourierSolDeriv_def] using
      hB t ht u₀ u₁ hu₀ hu₁

/-- **Theorem 1.1, Equation (1.6)** (``): for `σ ≥ 1`, `0 < 2δ < σ`,
`m ∈ (1, 2)`, and `n > 2mδ/(m - 1)`,
`‖u(t, ·)‖_{L²} ≲ (1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2)} (‖u₀‖_{L^m ∩ L²} + ‖u₁‖_{L^{2δ, m} ∩ L²})`.
-/
theorem linear_estimates_pitt_sol {n : ℕ} {σ δ m : ℝ}
    (hσ : 1 ≤ σ) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_gt : 1 < m) (hm_lt : m < 2)
    (hdim : 2 * m * δ / (m - 1) < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (evolutionSol σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2))) *
          (lpInterSobolevNorm m 0 u₀ + lpInterWeightedLpNorm (2 * δ) m u₁) := by
  have _ := hσ
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hdim
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  obtain ⟨C, hC_pos, hB⟩ := exists_evolutionSol_fst (n := n) (σ := σ) (δ := δ)
    (fun u₀ ↦ eLpNorm u₀ (ENNReal.ofReal m) volume) (sobolevHNorm 0)
    (weightedLpNorm (2 * δ) m) (sobolevHNorm (max ((0 : ℝ) - σ) 0))
    (exists_lowFreq_u0_hy_L2_bound (n := n) hn hδ h2δ hm_gt hm_lt.le le_rfl)
    (exists_highFreq_u0_L2_bound (n := n) hδ h2δ le_rfl)
    (exists_lowFreq_u1_pitt_L2_bound (n := n) hδ h2δ hm_gt hm_lt.le le_rfl hdim)
    (exists_highFreq_u1_L2_bound (n := n) hδ h2δ le_rfl)
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have hexp : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (0 : ℝ) / (2 * (σ - δ)) =
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) := by ring
  have hmax : max ((0 : ℝ) - σ) 0 = 0 := max_eq_right (by linarith)
  rw [hexp, hmax] at hB
  calc eLpNorm (evolutionSol σ δ t u₀ u₁ : Space n → ℂ) 2 volume
      ≤ ENNReal.ofReal (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2))) *
          (eLpNorm u₀ (ENNReal.ofReal m) volume + sobolevHNorm 0 u₀) +
        ENNReal.ofReal (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2))) *
          (weightedLpNorm (2 * δ) m u₁ + sobolevHNorm 0 u₁) := hB t ht u₀ u₁ hu₀ hu₁
    _ = ENNReal.ofReal (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2))) *
          (lpInterSobolevNorm m 0 u₀ + lpInterWeightedLpNorm (2 * δ) m u₁) := by
        rw [sobolevHNorm_zero_eq hu₁, ← mul_add]; rfl

/-- **Theorem 1.1, Equation (1.7)** (``): for `σ ≥ 1`, `0 < 2δ < σ`,
`m ∈ (1, 2)`, and `n > 2mδ/(m - 1)`,
`‖(-Δ)^{σ/2} u(t, ·)‖_{L²}` is bounded up to a constant by
`(1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2) - σ/(2(σ - δ))} (‖u₀‖_{L^m ∩ H^σ} + ‖u₁‖_{L^{2δ, m} ∩ L²})`.
-/
theorem linear_estimates_pitt_fracLap {n : ℕ} {σ δ m : ℝ}
    (hσ : 1 ≤ σ) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_gt : 1 < m) (hm_lt : m < 2)
    (hdim : 2 * m * δ / (m - 1) < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (fractionalLaplacianLp (σ / 2) (evolutionSol σ δ t u₀ u₁) : Space n → ℂ)
          2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - σ / (2 * (σ - δ)))) *
          (lpInterSobolevNorm m σ u₀ + lpInterWeightedLpNorm (2 * δ) m u₁) := by
  have hσ_pos : 0 < σ := zero_lt_one.trans_le hσ
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hdim
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  obtain ⟨C, hC_pos, hB⟩ := exists_fracLap_evolutionSol_fst (n := n) (a := σ) (σ := σ) (δ := δ)
    (fun u₀ ↦ eLpNorm u₀ (ENNReal.ofReal m) volume) (sobolevHNorm σ)
    (weightedLpNorm (2 * δ) m) (sobolevHNorm (max (σ - σ) 0))
    (exists_lowFreq_u0_hy_L2_bound (n := n) hn hδ h2δ hm_gt hm_lt.le hσ_pos.le)
    (exists_highFreq_u0_L2_bound (n := n) hδ h2δ hσ_pos.le)
    (exists_lowFreq_u1_pitt_L2_bound (n := n) hδ h2δ hm_gt hm_lt.le hσ_pos.le hdim)
    (exists_highFreq_u1_L2_bound (n := n) hδ h2δ hσ_pos.le)
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have hmax : max (σ - σ) 0 = 0 := by simp
  rw [hmax] at hB
  calc eLpNorm (fractionalLaplacianLp (σ / 2) (evolutionSol σ δ t u₀ u₁) : Space n → ℂ)
        2 volume
      ≤ ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - σ / (2 * (σ - δ)))) *
          (eLpNorm u₀ (ENNReal.ofReal m) volume + sobolevHNorm σ u₀) +
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - σ / (2 * (σ - δ)))) *
          (weightedLpNorm (2 * δ) m u₁ + sobolevHNorm 0 u₁) := hB t ht u₀ u₁ hu₀ hu₁
    _ = ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - σ / (2 * (σ - δ)))) *
          (lpInterSobolevNorm m σ u₀ + lpInterWeightedLpNorm (2 * δ) m u₁) := by
        rw [sobolevHNorm_zero_eq hu₁, ← mul_add]; rfl

/-- **Theorem 1.1, Equation (1.8)** (``): for `σ ≥ 1`, `0 < 2δ < σ`,
`m ∈ (1, 2)`, and `n > 2mδ/(m - 1)`, `‖∂_t u(t, ·)‖_{L²}` is bounded up to a constant by
`(1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2) - 1} (‖u₀‖_{L^m ∩ H^σ} + ‖u₁‖_{L^{2δ, m} ∩ L²})`.
-/
theorem linear_estimates_pitt_deriv {n : ℕ} {σ δ m : ℝ}
    (hσ : 1 ≤ σ) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_gt : 1 < m) (hm_lt : m < 2)
    (hdim : 2 * m * δ / (m - 1) < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (evolutionSolDeriv σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1)) *
          (lpInterSobolevNorm m σ u₀ + lpInterWeightedLpNorm (2 * δ) m u₁) := by
  have _ := hσ
  have hσδ : 0 < σ - δ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hdim
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  obtain ⟨C, hC_pos, hB⟩ := exists_evolutionSolDeriv_snd (n := n) (σ := σ) (δ := δ)
    (fun u₀ ↦ eLpNorm u₀ (ENNReal.ofReal m) volume) (sobolevHNorm (0 + σ))
    (weightedLpNorm (2 * δ) m) (sobolevHNorm 0)
    (exists_lowFreq_u0_hy_L2_bound (n := n) hn hδ h2δ hm_gt hm_lt.le le_rfl)
    (exists_highFreq_u0_L2_bound (n := n) hδ h2δ le_rfl)
    (exists_lowFreq_u1_pitt_L2_bound (n := n) hδ h2δ hm_gt hm_lt.le le_rfl hdim)
    (exists_highFreq_u1_L2_bound (n := n) hδ h2δ le_rfl)
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have he₀ : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
      ((0 : ℝ) + 2 * (σ - δ)) / (2 * (σ - δ)) =
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1 := by
    field_simp [hσδ.ne']; ring
  have he₁ : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (0 : ℝ) / (2 * (σ - δ)) - 1 =
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1 := by ring
  rw [he₀, he₁, zero_add] at hB
  calc eLpNorm (evolutionSolDeriv σ δ t u₀ u₁ : Space n → ℂ) 2 volume
      ≤ ENNReal.ofReal (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1)) *
          (eLpNorm u₀ (ENNReal.ofReal m) volume + sobolevHNorm σ u₀) +
        ENNReal.ofReal (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1)) *
          (weightedLpNorm (2 * δ) m u₁ + sobolevHNorm 0 u₁) := hB t ht u₀ u₁ hu₀ hu₁
    _ = ENNReal.ofReal (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1)) *
          (lpInterSobolevNorm m σ u₀ + lpInterWeightedLpNorm (2 * δ) m u₁) := by
        rw [sobolevHNorm_zero_eq hu₁, ← mul_add]; rfl

/-- **Theorem 1.1, Equation (1.9)** (``, `L² - L²` case `m = 2`): for
`σ ≥ 1`, `0 < 2δ < σ`, and `n > 4δ`,
`‖u(t, ·)‖_{L²} ≲ ‖u₀‖_{L²} + ‖u₁‖_{L^{2δ, 2} ∩ L²}`. -/
theorem linear_estimates_pitt_L2_sol {n : ℕ} {σ δ : ℝ}
    (hσ : 1 ≤ σ) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hdim : 4 * δ < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (evolutionSol σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
        ENNReal.ofReal C * (eLpNorm u₀ 2 volume + lpInterWeightedLpNorm (2 * δ) 2 u₁) := by
  have _ := hσ
  have hdim2 : 2 * (2 : ℝ) * δ / (2 - 1) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hdim
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  obtain ⟨C, hC_pos, hB⟩ := exists_evolutionSol_fst (n := n) (σ := σ) (δ := δ)
    (fun u₀ ↦ eLpNorm u₀ (ENNReal.ofReal 2) volume) (sobolevHNorm 0)
    (weightedLpNorm (2 * δ) 2) (sobolevHNorm (max ((0 : ℝ) - σ) 0))
    (exists_lowFreq_u0_hy_L2_bound (n := n) hn hδ h2δ one_lt_two le_rfl le_rfl)
    (exists_highFreq_u0_L2_bound (n := n) hδ h2δ le_rfl)
    (exists_lowFreq_u1_pitt_L2_bound (n := n) hδ h2δ one_lt_two le_rfl le_rfl hdim2)
    (exists_highFreq_u1_L2_bound (n := n) hδ h2δ le_rfl)
  refine ⟨2 * C, by positivity, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have hexp : -(n : ℝ) / (2 * (σ - δ)) * (1 / (2 : ℝ) - 1 / 2) - (0 : ℝ) / (2 * (σ - δ)) = 0 := by
    ring
  have hmax : max ((0 : ℝ) - σ) 0 = 0 := max_eq_right (by linarith)
  rw [hexp, hmax, ENNReal.ofReal_ofNat] at hB
  calc eLpNorm (evolutionSol σ δ t u₀ u₁ : Space n → ℂ) 2 volume
      ≤ ENNReal.ofReal (C * (1 + t) ^ (0 : ℝ)) * (eLpNorm u₀ 2 volume + sobolevHNorm 0 u₀) +
        ENNReal.ofReal (C * (1 + t) ^ (0 : ℝ)) *
          (weightedLpNorm (2 * δ) 2 u₁ + sobolevHNorm 0 u₁) := hB t ht u₀ u₁ hu₀ hu₁
    _ = ENNReal.ofReal C * (eLpNorm u₀ 2 volume + eLpNorm u₀ 2 volume) +
        ENNReal.ofReal C * lpInterWeightedLpNorm (2 * δ) 2 u₁ := by
        rw [Real.rpow_zero, mul_one, sobolevHNorm_zero_eq hu₀, sobolevHNorm_zero_eq hu₁]; rfl
    _ ≤ ENNReal.ofReal (2 * C) *
          (eLpNorm u₀ 2 volume + lpInterWeightedLpNorm (2 * δ) 2 u₁) := by
        have h2C : ENNReal.ofReal (2 * C) = ENNReal.ofReal C + ENNReal.ofReal C := by
          rw [two_mul, ENNReal.ofReal_add hC_pos.le hC_pos.le]
        rw [h2C]
        calc ENNReal.ofReal C * (eLpNorm u₀ 2 volume + eLpNorm u₀ 2 volume) +
              ENNReal.ofReal C * lpInterWeightedLpNorm (2 * δ) 2 u₁
            = (ENNReal.ofReal C + ENNReal.ofReal C) * eLpNorm u₀ 2 volume +
                ENNReal.ofReal C * lpInterWeightedLpNorm (2 * δ) 2 u₁ := by ring
          _ ≤ (ENNReal.ofReal C + ENNReal.ofReal C) * eLpNorm u₀ 2 volume +
                (ENNReal.ofReal C + ENNReal.ofReal C) * lpInterWeightedLpNorm (2 * δ) 2 u₁ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right le_self_add zero_le)
          _ = (ENNReal.ofReal C + ENNReal.ofReal C) *
                (eLpNorm u₀ 2 volume + lpInterWeightedLpNorm (2 * δ) 2 u₁) := by ring

/-- **Theorem 1.1, Equation (1.10)** (``, `L² - L²` case `m = 2`): for
`σ ≥ 1`, `0 < 2δ < σ`, and `n > 4δ`,
`‖(-Δ)^{σ/2} u(t, ·)‖_{L²} ≲ (1 + t)^{-σ/(2(σ - δ))} (‖u₀‖_{H^σ} + ‖u₁‖_{L^{2δ, 2} ∩ L²})`. -/
theorem linear_estimates_pitt_L2_fracLap {n : ℕ} {σ δ : ℝ}
    (hσ : 1 ≤ σ) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hdim : 4 * δ < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (fractionalLaplacianLp (σ / 2) (evolutionSol σ δ t u₀ u₁) : Space n → ℂ)
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ (-σ / (2 * (σ - δ)))) *
          (sobolevHNorm σ u₀ + lpInterWeightedLpNorm (2 * δ) 2 u₁) := by
  have hσ_pos : 0 < σ := zero_lt_one.trans_le hσ
  have hdim2 : 2 * (2 : ℝ) * δ / (2 - 1) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hdim
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  obtain ⟨C, hC_pos, hB⟩ := exists_fracLap_evolutionSol_fst (n := n) (a := σ) (σ := σ) (δ := δ)
    (fun u₀ ↦ eLpNorm u₀ (ENNReal.ofReal 2) volume) (sobolevHNorm σ)
    (weightedLpNorm (2 * δ) 2) (sobolevHNorm (max (σ - σ) 0))
    (exists_lowFreq_u0_hy_L2_bound (n := n) hn hδ h2δ one_lt_two le_rfl hσ_pos.le)
    (exists_highFreq_u0_L2_bound (n := n) hδ h2δ hσ_pos.le)
    (exists_lowFreq_u1_pitt_L2_bound (n := n) hδ h2δ one_lt_two le_rfl hσ_pos.le hdim2)
    (exists_highFreq_u1_L2_bound (n := n) hδ h2δ hσ_pos.le)
  refine ⟨2 * C, by positivity, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have hexp : -(n : ℝ) / (2 * (σ - δ)) * (1 / (2 : ℝ) - 1 / 2) - σ / (2 * (σ - δ)) =
      -σ / (2 * (σ - δ)) := by ring
  have hmax : max (σ - σ) 0 = 0 := by simp
  rw [hexp, hmax, ENNReal.ofReal_ofNat] at hB
  have h2C : ENNReal.ofReal (2 * C * (1 + t) ^ (-σ / (2 * (σ - δ)))) =
      ENNReal.ofReal (C * (1 + t) ^ (-σ / (2 * (σ - δ)))) +
        ENNReal.ofReal (C * (1 + t) ^ (-σ / (2 * (σ - δ)))) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  calc eLpNorm (fractionalLaplacianLp (σ / 2) (evolutionSol σ δ t u₀ u₁) : Space n → ℂ)
        2 volume
      ≤ ENNReal.ofReal (C * (1 + t) ^ (-σ / (2 * (σ - δ)))) *
          (eLpNorm u₀ 2 volume + sobolevHNorm σ u₀) +
        ENNReal.ofReal (C * (1 + t) ^ (-σ / (2 * (σ - δ)))) *
          (weightedLpNorm (2 * δ) 2 u₁ + sobolevHNorm 0 u₁) := hB t ht u₀ u₁ hu₀ hu₁
    _ ≤ ENNReal.ofReal (C * (1 + t) ^ (-σ / (2 * (σ - δ)))) *
          (sobolevHNorm σ u₀ + sobolevHNorm σ u₀) +
        ENNReal.ofReal (C * (1 + t) ^ (-σ / (2 * (σ - δ)))) *
          lpInterWeightedLpNorm (2 * δ) 2 u₁ := by
        rw [sobolevHNorm_zero_eq hu₁, ← sobolevHNorm_zero_eq hu₀]
        refine add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (sobolevHNorm_mono hσ_pos.le u₀) le_rfl) zero_le) le_rfl
    _ ≤ ENNReal.ofReal (2 * C * (1 + t) ^ (-σ / (2 * (σ - δ)))) *
          (sobolevHNorm σ u₀ + lpInterWeightedLpNorm (2 * δ) 2 u₁) := by
        rw [h2C]
        set A := ENNReal.ofReal (C * (1 + t) ^ (-σ / (2 * (σ - δ))))
        calc A * (sobolevHNorm σ u₀ + sobolevHNorm σ u₀) +
              A * lpInterWeightedLpNorm (2 * δ) 2 u₁
            = (A + A) * sobolevHNorm σ u₀ + A * lpInterWeightedLpNorm (2 * δ) 2 u₁ := by ring
          _ ≤ (A + A) * sobolevHNorm σ u₀ + (A + A) * lpInterWeightedLpNorm (2 * δ) 2 u₁ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right le_self_add zero_le)
          _ = (A + A) * (sobolevHNorm σ u₀ + lpInterWeightedLpNorm (2 * δ) 2 u₁) := by ring

/-- **Theorem 1.1, Equation (1.11)** (``, `L² - L²` case `m = 2`): for
`σ ≥ 1`, `0 < 2δ < σ`, and `n > 4δ`,
`‖∂_t u(t, ·)‖_{L²} ≲ (1 + t)^{-1} (‖u₀‖_{H^σ} + ‖u₁‖_{L^{2δ, 2} ∩ L²})`. -/
theorem linear_estimates_pitt_L2_deriv {n : ℕ} {σ δ : ℝ}
    (hσ : 1 ≤ σ) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hdim : 4 * δ < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (evolutionSolDeriv σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ (-1 : ℝ)) *
          (sobolevHNorm σ u₀ + lpInterWeightedLpNorm (2 * δ) 2 u₁) := by
  have hσ_pos : 0 < σ := zero_lt_one.trans_le hσ
  have hσδ : 0 < σ - δ := by linarith
  have hdim2 : 2 * (2 : ℝ) * δ / (2 - 1) < (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hdim
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  obtain ⟨C, hC_pos, hB⟩ := exists_evolutionSolDeriv_snd (n := n) (σ := σ) (δ := δ)
    (fun u₀ ↦ eLpNorm u₀ (ENNReal.ofReal 2) volume) (sobolevHNorm (0 + σ))
    (weightedLpNorm (2 * δ) 2) (sobolevHNorm 0)
    (exists_lowFreq_u0_hy_L2_bound (n := n) hn hδ h2δ one_lt_two le_rfl le_rfl)
    (exists_highFreq_u0_L2_bound (n := n) hδ h2δ le_rfl)
    (exists_lowFreq_u1_pitt_L2_bound (n := n) hδ h2δ one_lt_two le_rfl le_rfl hdim2)
    (exists_highFreq_u1_L2_bound (n := n) hδ h2δ le_rfl)
  refine ⟨2 * C, by positivity, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have he₀ : -(n : ℝ) / (2 * (σ - δ)) * (1 / (2 : ℝ) - 1 / 2) -
      ((0 : ℝ) + 2 * (σ - δ)) / (2 * (σ - δ)) = (-1 : ℝ) := by
    field_simp [hσδ.ne']; ring
  have he₁ : -(n : ℝ) / (2 * (σ - δ)) * (1 / (2 : ℝ) - 1 / 2) -
      (0 : ℝ) / (2 * (σ - δ)) - 1 = (-1 : ℝ) := by ring
  rw [he₀, he₁, zero_add, ENNReal.ofReal_ofNat] at hB
  have h2C : ENNReal.ofReal (2 * C * (1 + t) ^ (-1 : ℝ)) =
      ENNReal.ofReal (C * (1 + t) ^ (-1 : ℝ)) +
        ENNReal.ofReal (C * (1 + t) ^ (-1 : ℝ)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact congrArg ENNReal.ofReal (by ring)
  calc eLpNorm (evolutionSolDeriv σ δ t u₀ u₁ : Space n → ℂ) 2 volume
      ≤ ENNReal.ofReal (C * (1 + t) ^ (-1 : ℝ)) * (eLpNorm u₀ 2 volume + sobolevHNorm σ u₀) +
        ENNReal.ofReal (C * (1 + t) ^ (-1 : ℝ)) *
          (weightedLpNorm (2 * δ) 2 u₁ + sobolevHNorm 0 u₁) := hB t ht u₀ u₁ hu₀ hu₁
    _ ≤ ENNReal.ofReal (C * (1 + t) ^ (-1 : ℝ)) * (sobolevHNorm σ u₀ + sobolevHNorm σ u₀) +
        ENNReal.ofReal (C * (1 + t) ^ (-1 : ℝ)) *
          lpInterWeightedLpNorm (2 * δ) 2 u₁ := by
        rw [sobolevHNorm_zero_eq hu₁, ← sobolevHNorm_zero_eq hu₀]
        refine add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (sobolevHNorm_mono hσ_pos.le u₀) le_rfl) zero_le) le_rfl
    _ ≤ ENNReal.ofReal (2 * C * (1 + t) ^ (-1 : ℝ)) *
          (sobolevHNorm σ u₀ + lpInterWeightedLpNorm (2 * δ) 2 u₁) := by
        rw [h2C]
        set A := ENNReal.ofReal (C * (1 + t) ^ (-1 : ℝ))
        calc A * (sobolevHNorm σ u₀ + sobolevHNorm σ u₀) +
              A * lpInterWeightedLpNorm (2 * δ) 2 u₁
            = (A + A) * sobolevHNorm σ u₀ + A * lpInterWeightedLpNorm (2 * δ) 2 u₁ := by ring
          _ ≤ (A + A) * sobolevHNorm σ u₀ + (A + A) * lpInterWeightedLpNorm (2 * δ) 2 u₁ :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right le_self_add zero_le)
          _ = (A + A) * (sobolevHNorm σ u₀ + lpInterWeightedLpNorm (2 * δ) 2 u₁) := by ring

/-- **Remark 1.2 (strict dimension improvement)**: for `δ > 0` and `m ∈ (1, 2)`, the Pitt
dimension threshold `2mδ/(m - 1)` is strictly smaller than the unweighted threshold
`4mδ/(2 - m)` if and only if `4 / 3 < m` (note equality holds at `m = 4 / 3`). -/
theorem dimension_bound_lt_iff {δ m : ℝ} (hδ : 0 < δ) (hm_gt : 1 < m) (hm_lt : m < 2) :
    2 * m * δ / (m - 1) < 4 * m * δ / (2 - m) ↔ 4 / 3 < m := by
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hm1 : 0 < m - 1 := sub_pos.mpr hm_gt
  have h2m : 0 < 2 - m := sub_pos.mpr hm_lt
  have hdiff : 4 * m * δ * (m - 1) - 2 * m * δ * (2 - m) = 2 * m * δ * (3 * m - 4) := by ring
  rw [div_lt_div_iff₀ hm1 h2m, ← sub_pos, hdiff, mul_pos_iff_of_pos_left (by positivity)]
  constructor <;> intro h <;> linarith

/-- **Remark 1.2 (reverse dimension inequality)**: for `δ > 0` and `m ∈ (1, 2)`,
`4mδ/(2 - m) ≤ 2mδ/(m - 1)` if and only if `m ≤ 4 / 3`. -/
theorem dimension_bound_le_iff {δ m : ℝ} (hδ : 0 < δ) (hm_gt : 1 < m) (hm_lt : m < 2) :
    4 * m * δ / (2 - m) ≤ 2 * m * δ / (m - 1) ↔ m ≤ 4 / 3 := by
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hm1 : 0 < m - 1 := sub_pos.mpr hm_gt
  have h2m : 0 < 2 - m := sub_pos.mpr hm_lt
  have hdiff : 4 * m * δ * (m - 1) - 2 * m * δ * (2 - m) = 2 * m * δ * (3 * m - 4) := by ring
  rw [div_le_div_iff₀ h2m hm1, ← sub_nonpos, hdiff, mul_nonpos_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith [show 0 < 2 * m * δ by positivity]
  · intro hm
    exact Or.inl ⟨by positivity, by linarith⟩

/-- **Counterexample at the Remark 1.2 endpoint `m = 4 / 3`**: for `σ = 2`, `δ = 1 / 2` (satisfying
`σ ≥ 1` and `2δ ∈ (0, σ)`), and `m = 4 / 3 ∈ [4 / 3, 2)`, both dimension thresholds equal `4`,
refuting the strict inequality `2mδ/(m - 1) < 4mδ/(2 - m)` at `m = 4 / 3`. -/
theorem remark_1_2_boundary_counterexample :
    let σ : ℝ := 2
    let δ : ℝ := 1 / 2
    let m : ℝ := 4 / 3
    1 ≤ σ ∧ 0 < δ ∧ 2 * δ < σ ∧ m ∈ Ico (4 / 3 : ℝ) 2 ∧
      ¬ (2 * m * δ / (m - 1) < 4 * m * δ / (2 - m)) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨le_rfl, by norm_num⟩, ?_⟩
  norm_num

/-- **Corollary, Equation (1.12)** (Section 1, weighted `u₀` data `L^{2δ, m} ∩ L²`): for `σ ≥ 1`,
`0 < 2δ < σ`, `m ∈ (1, 2)`, and `n > 2mδ/(m - 1)`, `‖u(t, ·)‖_{L²}` is bounded up to a constant by
`(1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2) - δ/(σ - δ)} ‖u₀‖_{L^{2δ, m} ∩ L²}` plus
`(1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2)} ‖u₁‖_{L^{2δ, m} ∩ L²}`.
-/
theorem linear_estimates_pitt_weighted_sol {n : ℕ} {σ δ m : ℝ}
    (hσ : 1 ≤ σ) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_gt : 1 < m) (hm_lt : m < 2)
    (hdim : 2 * m * δ / (m - 1) < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (evolutionSol σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - δ / (σ - δ))) *
          lpInterWeightedLpNorm (2 * δ) m u₀ +
        ENNReal.ofReal
          (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2))) *
          lpInterWeightedLpNorm (2 * δ) m u₁ := by
  have _ := hσ
  obtain ⟨C, hC_pos, hB⟩ := exists_evolutionSol_fst (n := n) (σ := σ) (δ := δ)
    (weightedLpNorm (2 * δ) m) (sobolevHNorm 0)
    (weightedLpNorm (2 * δ) m) (sobolevHNorm (max ((0 : ℝ) - σ) 0))
    (exists_lowFreq_u0_pitt_L2_bound (n := n) hδ h2δ hm_gt hm_lt.le le_rfl hdim)
    (exists_highFreq_u0_L2_bound (n := n) hδ h2δ le_rfl)
    (exists_lowFreq_u1_pitt_L2_bound (n := n) hδ h2δ hm_gt hm_lt.le le_rfl hdim)
    (exists_highFreq_u1_L2_bound (n := n) hδ h2δ le_rfl)
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have he₀ : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (0 : ℝ) / (2 * (σ - δ)) - δ / (σ - δ) =
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - δ / (σ - δ) := by ring
  have he₁ : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (0 : ℝ) / (2 * (σ - δ)) =
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) := by ring
  have hmax : max ((0 : ℝ) - σ) 0 = 0 := max_eq_right (by linarith)
  rw [he₀, he₁, hmax] at hB
  calc eLpNorm (evolutionSol σ δ t u₀ u₁ : Space n → ℂ) 2 volume
      ≤ ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - δ / (σ - δ))) *
          (weightedLpNorm (2 * δ) m u₀ + sobolevHNorm 0 u₀) +
        ENNReal.ofReal
          (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2))) *
          (weightedLpNorm (2 * δ) m u₁ + sobolevHNorm 0 u₁) := hB t ht u₀ u₁ hu₀ hu₁
    _ = ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - δ / (σ - δ))) *
          lpInterWeightedLpNorm (2 * δ) m u₀ +
        ENNReal.ofReal
          (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2))) *
          lpInterWeightedLpNorm (2 * δ) m u₁ := by
        rw [sobolevHNorm_zero_eq hu₀, sobolevHNorm_zero_eq hu₁]; rfl

/-- **Corollary, Equation (1.13)** (Section 1, weighted `u₀` data `L^{2δ, m} ∩ H^σ`): for `σ ≥ 1`,
`0 < 2δ < σ`, `m ∈ (1, 2)`, and `n > 2mδ/(m - 1)`,
`‖(-Δ)^{σ/2} u(t, ·)‖_{L²}` is bounded up to a constant by
`(1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2) - (σ + 2δ)/(2(σ - δ))} ‖u₀‖_{L^{2δ, m} ∩ H^σ}` plus
`(1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2) - σ/(2(σ - δ))} ‖u₁‖_{L^{2δ, m} ∩ L²}`.
-/
theorem linear_estimates_pitt_weighted_fracLap {n : ℕ} {σ δ m : ℝ}
    (hσ : 1 ≤ σ) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_gt : 1 < m) (hm_lt : m < 2)
    (hdim : 2 * m * δ / (m - 1) < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (fractionalLaplacianLp (σ / 2) (evolutionSol σ δ t u₀ u₁) : Space n → ℂ)
          2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
              (σ + 2 * δ) / (2 * (σ - δ)))) *
          weightedLpInterSobolevNorm (2 * δ) m σ u₀ +
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - σ / (2 * (σ - δ)))) *
          lpInterWeightedLpNorm (2 * δ) m u₁ := by
  have hσ_pos : 0 < σ := zero_lt_one.trans_le hσ
  have hσδ : 0 < σ - δ := by linarith
  obtain ⟨C, hC_pos, hB⟩ := exists_fracLap_evolutionSol_fst (n := n) (a := σ) (σ := σ) (δ := δ)
    (weightedLpNorm (2 * δ) m) (sobolevHNorm σ)
    (weightedLpNorm (2 * δ) m) (sobolevHNorm (max (σ - σ) 0))
    (exists_lowFreq_u0_pitt_L2_bound (n := n) hδ h2δ hm_gt hm_lt.le hσ_pos.le hdim)
    (exists_highFreq_u0_L2_bound (n := n) hδ h2δ hσ_pos.le)
    (exists_lowFreq_u1_pitt_L2_bound (n := n) hδ h2δ hm_gt hm_lt.le hσ_pos.le hdim)
    (exists_highFreq_u1_L2_bound (n := n) hδ h2δ hσ_pos.le)
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have he₀ : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - σ / (2 * (σ - δ)) - δ / (σ - δ) =
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (σ + 2 * δ) / (2 * (σ - δ)) := by
    field_simp [hσδ.ne']; ring
  have hmax : max (σ - σ) 0 = 0 := by simp
  rw [he₀, hmax] at hB
  calc eLpNorm (fractionalLaplacianLp (σ / 2) (evolutionSol σ δ t u₀ u₁) : Space n → ℂ)
        2 volume
      ≤ ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
              (σ + 2 * δ) / (2 * (σ - δ)))) *
          (weightedLpNorm (2 * δ) m u₀ + sobolevHNorm σ u₀) +
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - σ / (2 * (σ - δ)))) *
          (weightedLpNorm (2 * δ) m u₁ + sobolevHNorm 0 u₁) := hB t ht u₀ u₁ hu₀ hu₁
    _ = ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
              (σ + 2 * δ) / (2 * (σ - δ)))) *
          weightedLpInterSobolevNorm (2 * δ) m σ u₀ +
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - σ / (2 * (σ - δ)))) *
          lpInterWeightedLpNorm (2 * δ) m u₁ := by
        rw [sobolevHNorm_zero_eq hu₁]; rfl

/-- **Corollary, Equation (1.14)** (Section 1, weighted `u₀` data `L^{2δ, m} ∩ H^σ`): for `σ ≥ 1`,
`0 < 2δ < σ`, `m ∈ (1, 2)`, and `n > 2mδ/(m - 1)`,
`‖∂_t u(t, ·)‖_{L²}` is bounded up to a constant by
`(1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2) - 1 - δ/(σ - δ)} ‖u₀‖_{L^{2δ, m} ∩ H^σ}` plus
`(1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2) - 1} ‖u₁‖_{L^{2δ, m} ∩ L²}`.
-/
theorem linear_estimates_pitt_weighted_deriv {n : ℕ} {σ δ m : ℝ}
    (hσ : 1 ≤ σ) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_gt : 1 < m) (hm_lt : m < 2)
    (hdim : 2 * m * δ / (m - 1) < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (evolutionSolDeriv σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1 - δ / (σ - δ))) *
          weightedLpInterSobolevNorm (2 * δ) m σ u₀ +
        ENNReal.ofReal
          (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1)) *
          lpInterWeightedLpNorm (2 * δ) m u₁ := by
  have _ := hσ
  have hσδ : 0 < σ - δ := by linarith
  obtain ⟨C, hC_pos, hB⟩ := exists_evolutionSolDeriv_snd (n := n) (σ := σ) (δ := δ)
    (weightedLpNorm (2 * δ) m) (sobolevHNorm (0 + σ))
    (weightedLpNorm (2 * δ) m) (sobolevHNorm 0)
    (exists_lowFreq_u0_pitt_L2_bound (n := n) hδ h2δ hm_gt hm_lt.le le_rfl hdim)
    (exists_highFreq_u0_L2_bound (n := n) hδ h2δ le_rfl)
    (exists_lowFreq_u1_pitt_L2_bound (n := n) hδ h2δ hm_gt hm_lt.le le_rfl hdim)
    (exists_highFreq_u1_L2_bound (n := n) hδ h2δ le_rfl)
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have he₀ : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
      ((0 : ℝ) + 2 * (σ - δ)) / (2 * (σ - δ)) - δ / (σ - δ) =
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1 - δ / (σ - δ) := by
    field_simp [hσδ.ne']; ring
  have he₁ : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (0 : ℝ) / (2 * (σ - δ)) - 1 =
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1 := by ring
  rw [he₀, he₁, zero_add] at hB
  calc eLpNorm (evolutionSolDeriv σ δ t u₀ u₁ : Space n → ℂ) 2 volume
      ≤ ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1 - δ / (σ - δ))) *
          (weightedLpNorm (2 * δ) m u₀ + sobolevHNorm σ u₀) +
        ENNReal.ofReal
          (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1)) *
          (weightedLpNorm (2 * δ) m u₁ + sobolevHNorm 0 u₁) := hB t ht u₀ u₁ hu₀ hu₁
    _ = ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1 - δ / (σ - δ))) *
          weightedLpInterSobolevNorm (2 * δ) m σ u₀ +
        ENNReal.ofReal
          (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - 1)) *
          lpInterWeightedLpNorm (2 * δ) m u₁ := by
        rw [sobolevHNorm_zero_eq hu₁]; rfl

/-- **Corollary, Equation (1.15)** (Section 1, `L² - L²` weighted `u₀` case `m = 2`): for `σ ≥ 1`,
`0 < 2δ < σ`, and `n > 4δ`,
`‖u(t, ·)‖_{L²} ≲ (1 + t)^{-δ/(σ - δ)} ‖u₀‖_{L^{2δ, 2} ∩ L²} + ‖u₁‖_{L^{2δ, 2} ∩ L²}`. -/
theorem linear_estimates_pitt_weighted_L2_sol {n : ℕ} {σ δ : ℝ}
    (hσ : 1 ≤ σ) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hdim : 4 * δ < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (evolutionSol σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ (-δ / (σ - δ))) *
          lpInterWeightedLpNorm (2 * δ) 2 u₀ +
        ENNReal.ofReal C * lpInterWeightedLpNorm (2 * δ) 2 u₁ := by
  have _ := hσ
  have hdim2 : 2 * (2 : ℝ) * δ / (2 - 1) < (n : ℝ) := by linarith
  obtain ⟨C_u0, hC_u0, hB_u0⟩ :=
    exists_lowFreq_u0_pitt_L2_bound (n := n) hδ h2δ one_lt_two le_rfl le_rfl hdim2
  obtain ⟨C_u1, hC_u1, hB_u1⟩ :=
    exists_lowFreq_u1_pitt_L2_bound (n := n) hδ h2δ one_lt_two le_rfl le_rfl hdim2
  obtain ⟨C_h0, hC_h0, γ₀, hγ₀, hH_u0⟩ :=
    exists_highFreq_u0_L2_bound (n := n) hδ h2δ le_rfl
  obtain ⟨C_h1, hC_h1, γ₁, hγ₁, hH_u1⟩ :=
    exists_highFreq_u1_L2_bound (n := n) hδ h2δ le_rfl
  obtain ⟨C, hC_pos, hB⟩ := exists_evolutionSol_bound
    ⟨C_u0, hC_u0, fun t ht u₀ hu₀ ↦ (hB_u0 t ht u₀ hu₀).1⟩
    ⟨C_h0, hC_h0, γ₀, hγ₀, fun t ht u₀ ↦ (hH_u0 t ht u₀).1⟩
    ⟨C_u1, hC_u1, fun t ht u₁ hu₁ ↦ (hB_u1 t ht u₁ hu₁).1⟩
    ⟨C_h1, hC_h1, γ₁, hγ₁, fun t ht u₁ ↦ (hH_u1 t ht u₁).1⟩
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have he₀ : -(n : ℝ) / (2 * (σ - δ)) * (1 / (2 : ℝ) - 1 / 2) -
      (0 : ℝ) / (2 * (σ - δ)) - δ / (σ - δ) = -δ / (σ - δ) := by ring
  have he₁ : -(n : ℝ) / (2 * (σ - δ)) * (1 / (2 : ℝ) - 1 / 2) - (0 : ℝ) / (2 * (σ - δ)) = 0 := by
    ring
  have hmax : max ((0 : ℝ) - σ) 0 = 0 := max_eq_right (by linarith)
  rw [he₀, he₁, hmax] at hB
  calc eLpNorm (evolutionSol σ δ t u₀ u₁ : Space n → ℂ) 2 volume
      ≤ ENNReal.ofReal (C * (1 + t) ^ (-δ / (σ - δ))) *
          (weightedLpNorm (2 * δ) 2 u₀ + sobolevHNorm 0 u₀) +
        ENNReal.ofReal (C * (1 + t) ^ (0 : ℝ)) *
          (weightedLpNorm (2 * δ) 2 u₁ + sobolevHNorm 0 u₁) := hB t ht u₀ u₁ hu₀ hu₁
    _ = ENNReal.ofReal (C * (1 + t) ^ (-δ / (σ - δ))) *
          lpInterWeightedLpNorm (2 * δ) 2 u₀ +
        ENNReal.ofReal C * lpInterWeightedLpNorm (2 * δ) 2 u₁ := by
        rw [Real.rpow_zero, mul_one, sobolevHNorm_zero_eq hu₀, sobolevHNorm_zero_eq hu₁]; rfl

/-- **Corollary, Equation (1.16)** (Section 1, `L² - L²` weighted `u₀` case `m = 2`): for `σ ≥ 1`,
`0 < 2δ < σ`, and `n > 4δ`,
`‖(-Δ)^{σ/2} u(t, ·)‖_{L²}` is bounded up to a constant by
`(1 + t)^{-(σ + 2δ)/(2(σ - δ))} ‖u₀‖_{L^{2δ, 2} ∩ H^σ}` plus
`(1 + t)^{-σ/(2(σ - δ))} ‖u₁‖_{L^{2δ, 2} ∩ L²}`.
-/
theorem linear_estimates_pitt_weighted_L2_fracLap {n : ℕ} {σ δ : ℝ}
    (hσ : 1 ≤ σ) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hdim : 4 * δ < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (fractionalLaplacianLp (σ / 2) (evolutionSol σ δ t u₀ u₁) : Space n → ℂ)
          2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ (-(σ + 2 * δ) / (2 * (σ - δ)))) *
          weightedLpInterSobolevNorm (2 * δ) 2 σ u₀ +
        ENNReal.ofReal (C * (1 + t) ^ (-σ / (2 * (σ - δ)))) *
          lpInterWeightedLpNorm (2 * δ) 2 u₁ := by
  have hσ_pos : 0 < σ := zero_lt_one.trans_le hσ
  have hσδ : 0 < σ - δ := by linarith
  have hdim2 : 2 * (2 : ℝ) * δ / (2 - 1) < (n : ℝ) := by linarith
  obtain ⟨C_u0, hC_u0, hB_u0⟩ :=
    exists_lowFreq_u0_pitt_L2_bound (n := n) hδ h2δ one_lt_two le_rfl hσ_pos.le hdim2
  obtain ⟨C_u1, hC_u1, hB_u1⟩ :=
    exists_lowFreq_u1_pitt_L2_bound (n := n) hδ h2δ one_lt_two le_rfl hσ_pos.le hdim2
  obtain ⟨C_h0, hC_h0, γ₀, hγ₀, hH_u0⟩ :=
    exists_highFreq_u0_L2_bound (n := n) hδ h2δ hσ_pos.le
  obtain ⟨C_h1, hC_h1, γ₁, hγ₁, hH_u1⟩ :=
    exists_highFreq_u1_L2_bound (n := n) hδ h2δ hσ_pos.le
  obtain ⟨C, hC_pos, hB⟩ := exists_fracLap_evolutionSol_bound
    ⟨C_u0, hC_u0, fun t ht u₀ hu₀ ↦ (hB_u0 t ht u₀ hu₀).1⟩
    ⟨C_h0, hC_h0, γ₀, hγ₀, fun t ht u₀ ↦ (hH_u0 t ht u₀).1⟩
    ⟨C_u1, hC_u1, fun t ht u₁ hu₁ ↦ (hB_u1 t ht u₁ hu₁).1⟩
    ⟨C_h1, hC_h1, γ₁, hγ₁, fun t ht u₁ ↦ (hH_u1 t ht u₁).1⟩
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have he₀ : -(n : ℝ) / (2 * (σ - δ)) * (1 / (2 : ℝ) - 1 / 2) -
      σ / (2 * (σ - δ)) - δ / (σ - δ) = -(σ + 2 * δ) / (2 * (σ - δ)) := by
    field_simp [hσδ.ne']; ring
  have he₁ : -(n : ℝ) / (2 * (σ - δ)) * (1 / (2 : ℝ) - 1 / 2) - σ / (2 * (σ - δ)) =
      -σ / (2 * (σ - δ)) := by ring
  have hmax : max (σ - σ) 0 = 0 := by simp
  rw [he₀, he₁, hmax] at hB
  calc eLpNorm (fractionalLaplacianLp (σ / 2) (evolutionSol σ δ t u₀ u₁) : Space n → ℂ)
        2 volume
      ≤ ENNReal.ofReal (C * (1 + t) ^ (-(σ + 2 * δ) / (2 * (σ - δ)))) *
          (weightedLpNorm (2 * δ) 2 u₀ + sobolevHNorm σ u₀) +
        ENNReal.ofReal (C * (1 + t) ^ (-σ / (2 * (σ - δ)))) *
          (weightedLpNorm (2 * δ) 2 u₁ + sobolevHNorm 0 u₁) := hB t ht u₀ u₁ hu₀ hu₁
    _ = ENNReal.ofReal (C * (1 + t) ^ (-(σ + 2 * δ) / (2 * (σ - δ)))) *
          weightedLpInterSobolevNorm (2 * δ) 2 σ u₀ +
        ENNReal.ofReal (C * (1 + t) ^ (-σ / (2 * (σ - δ)))) *
          lpInterWeightedLpNorm (2 * δ) 2 u₁ := by
        rw [sobolevHNorm_zero_eq hu₁]; rfl

/-- **Corollary, Equation (1.17)** (Section 1, `L² - L²` weighted `u₀` case `m = 2`): for `σ ≥ 1`,
`0 < 2δ < σ`, and `n > 4δ`,
`‖∂_t u(t, ·)‖_{L²}` is bounded up to a constant by
`(1 + t)^{-1 - δ/(σ - δ)} ‖u₀‖_{L^{2δ, 2} ∩ H^σ} + (1 + t)^{-1} ‖u₁‖_{L^{2δ, 2} ∩ L²}`.
-/
theorem linear_estimates_pitt_weighted_L2_deriv {n : ℕ} {σ δ : ℝ}
    (hσ : 1 ≤ σ) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hdim : 4 * δ < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ u₁ : Space n → ℂ,
      MemLp u₀ 2 volume → MemLp u₁ 2 volume →
      eLpNorm (evolutionSolDeriv σ δ t u₀ u₁ : Space n → ℂ) 2 volume ≤
        ENNReal.ofReal (C * (1 + t) ^ (-1 - δ / (σ - δ))) *
          weightedLpInterSobolevNorm (2 * δ) 2 σ u₀ +
        ENNReal.ofReal (C * (1 + t) ^ (-1 : ℝ)) *
          lpInterWeightedLpNorm (2 * δ) 2 u₁ := by
  have _ := hσ
  have hσδ : 0 < σ - δ := by linarith
  have hdim2 : 2 * (2 : ℝ) * δ / (2 - 1) < (n : ℝ) := by linarith
  obtain ⟨C, hC_pos, hB⟩ := exists_evolutionSolDeriv_snd (n := n) (σ := σ) (δ := δ)
    (weightedLpNorm (2 * δ) 2) (sobolevHNorm (0 + σ))
    (weightedLpNorm (2 * δ) 2) (sobolevHNorm 0)
    (exists_lowFreq_u0_pitt_L2_bound (n := n) hδ h2δ one_lt_two le_rfl le_rfl hdim2)
    (exists_highFreq_u0_L2_bound (n := n) hδ h2δ le_rfl)
    (exists_lowFreq_u1_pitt_L2_bound (n := n) hδ h2δ one_lt_two le_rfl le_rfl hdim2)
    (exists_highFreq_u1_L2_bound (n := n) hδ h2δ le_rfl)
  refine ⟨C, hC_pos, fun t ht u₀ u₁ hu₀ hu₁ ↦ ?_⟩
  have he₀ : -(n : ℝ) / (2 * (σ - δ)) * (1 / (2 : ℝ) - 1 / 2) -
      ((0 : ℝ) + 2 * (σ - δ)) / (2 * (σ - δ)) - δ / (σ - δ) = -1 - δ / (σ - δ) := by
    field_simp [hσδ.ne']; ring
  have he₁ : -(n : ℝ) / (2 * (σ - δ)) * (1 / (2 : ℝ) - 1 / 2) -
      (0 : ℝ) / (2 * (σ - δ)) - 1 = (-1 : ℝ) := by ring
  rw [he₀, he₁, zero_add] at hB
  calc eLpNorm (evolutionSolDeriv σ δ t u₀ u₁ : Space n → ℂ) 2 volume
      ≤ ENNReal.ofReal (C * (1 + t) ^ (-1 - δ / (σ - δ))) *
          (weightedLpNorm (2 * δ) 2 u₀ + sobolevHNorm σ u₀) +
        ENNReal.ofReal (C * (1 + t) ^ (-1 : ℝ)) *
          (weightedLpNorm (2 * δ) 2 u₁ + sobolevHNorm 0 u₁) := hB t ht u₀ u₁ hu₀ hu₁
    _ = ENNReal.ofReal (C * (1 + t) ^ (-1 - δ / (σ - δ))) *
          weightedLpInterSobolevNorm (2 * δ) 2 σ u₀ +
        ENNReal.ofReal (C * (1 + t) ^ (-1 : ℝ)) *
          lpInterWeightedLpNorm (2 * δ) 2 u₁ := by
        rw [sobolevHNorm_zero_eq hu₁]; rfl

end MainLinearEstimates

end Papers.arxiv_2106_12342
