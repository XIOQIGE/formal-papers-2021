/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aryan Deshwal, Syrine Belakaria, Janardhan Rao Doppa, "Bayesian Optimization over Hybrid Spaces",
arXiv:2106.04682 (v1), https://arxiv.org/abs/2106.04682. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Analysis.PositiveDefinite.Universal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Continuous Diffusion (RBF) Kernels, Heat-Equation Connection, and Continuous Universality

Formalization of Sections 4.1 and 4.4 of *Bayesian Optimization over Hybrid Spaces*
(`arXiv:2106.04682v1`):

1. **RBF / Gaussian kernel (Eq. 4.1)**: `Papers.arxiv_2106_04682.rbfKernel σ x x' =
   (2πσ²)⁻¹ exp (-‖x - x'‖² / (2σ²))` on an arbitrary real inner-product space `E`, with symmetry,
   diagonal evaluation, and joint continuity.
2. **Dimension-aware heat-equation connection (Eq. 4.2)**:
   `Papers.arxiv_2106_04682.continuousHeatKernel σ x x' = TauCeti.heatKernel (σ² / 2) (x - x')`
   satisfies the Euclidean heat equation `∂ₜ k_{x₀}(x, t) = Δ k_{x₀}(x, t)` in every finite
   dimension (`Papers.arxiv_2106_04682.hasDerivAt_heatKernel_sub`), coinciding identically with
   `Papers.arxiv_2106_04682.rbfKernel` in dimension `D = 2`
   (`Papers.arxiv_2106_04682.continuousHeatKernel_eq_rbfKernel_two`,
   `Papers.arxiv_2106_04682.hasDerivAt_rbfKernel_two`), while
   `Papers.arxiv_2106_04682.rbfKernel_heat_equation_erratum` records the exact `D = 1` PDE
   discrepancy for the fixed `D = 2` normalization `(2πσ²)⁻¹`.
3. **Positive semidefiniteness and strict positive definiteness**:
   `Papers.arxiv_2106_04682.rbfKernel_posSemidef` on any real inner-product space and
   `Papers.arxiv_2106_04682.rbfKernel_isStrictlyPosDef` (via Wendland's $L^1$ theorem) on
   `EuclideanSpace ℝ (Fin D)`.
4. **Continuous universality (Proposition 1, `files/technical_section.tex:120-122`)**:
   `Papers.arxiv_2106_04682.isUniversalKernel_rbfKernel_of_isCompact`,
   `Papers.arxiv_2106_04682.isUniversalKernel_rbfKernel`, and the uniform approximation corollary
   `Papers.arxiv_2106_04682.exists_linearCombination_rbfKernel_dist_lt`.

## Main declarations

* `Papers.arxiv_2106_04682.rbfKernel`, `Papers.arxiv_2106_04682.rbfKernel_def`,
  `Papers.arxiv_2106_04682.continuousHeatKernel`,
  `Papers.arxiv_2106_04682.continuousHeatKernel_eq_rbfKernel_two`
* `Papers.arxiv_2106_04682.hasDerivAt_heatKernel_sub`,
  `Papers.arxiv_2106_04682.hasDerivAt_continuousHeatKernel`,
  `Papers.arxiv_2106_04682.hasDerivAt_rbfKernel_two`,
  `Papers.arxiv_2106_04682.rbfKernel_heat_equation_erratum`
* `Papers.arxiv_2106_04682.rbfKernel_posSemidef`,
  `Papers.arxiv_2106_04682.rbfKernel_isStrictlyPosDef`
* `Papers.arxiv_2106_04682.isUniversalKernel_rbfKernel_of_isCompact`,
  `Papers.arxiv_2106_04682.isUniversalKernel_rbfKernel`,
  `Papers.arxiv_2106_04682.exists_linearCombination_rbfKernel_dist_lt`

## Source correspondence

* `files/technical_section.tex` (`arXiv:2106.04682v1`):
  - Eq. (4.1) (line 18):
    `Papers.arxiv_2106_04682.rbfKernel`, `Papers.arxiv_2106_04682.rbfKernel_def`.
  - Eq. (4.2) (line 22):
    `Papers.arxiv_2106_04682.hasDerivAt_heatKernel_sub`,
    `Papers.arxiv_2106_04682.hasDerivAt_continuousHeatKernel`,
    `Papers.arxiv_2106_04682.hasDerivAt_rbfKernel_two`,
    `Papers.arxiv_2106_04682.continuousHeatKernel`.
  - Proposition 1 (lines 120–122):
    `Papers.arxiv_2106_04682.isUniversalKernel_rbfKernel_of_isCompact`,
    `Papers.arxiv_2106_04682.isUniversalKernel_rbfKernel`,
    `Papers.arxiv_2106_04682.exists_linearCombination_rbfKernel_dist_lt`.

## Formalization Notes

* Eq. (4.1)–(4.2) (`files/technical_section.tex:18-24`) write
  `k(x, x') = (2πσ²)⁻¹ exp(-‖x - x'‖² / (2σ²))` and state that `k_{x₀}(x, t)` with `t = σ² / 2`
  solves `∂ₜ k_{x₀} = Δ k_{x₀}` for `Δ = ∑_{i=1}^D ∂²/∂x_i²`. This holds verbatim for `D = 2`,
  but in dimension `D ≠ 2` the heat kernel requires `(2πσ²)^(-D/2) = (4πt)^(-D/2)`; witnessed at
  `D = 1` by `Papers.arxiv_2106_04682.rbfKernel_heat_equation_erratum`.
-/

public section

namespace Papers.arxiv_2106_04682

open Filter InnerProductSpace Laplacian MeasureTheory Real
open scoped ComplexOrder RealInnerProductSpace Topology

/-! ### 1. RBF Kernel and Heat-Equation Connection -/

section RBFNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- Continuous radial basis function (RBF / Gaussian) diffusion kernel:
`k(x, x') = (2 * π * σ²)⁻¹ * exp (-‖x - x'‖² / (2 * σ²))`. -/
noncomputable def rbfKernel (σ : ℝ) (x x' : E) : ℝ :=
  (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-‖x - x'‖ ^ 2 / (2 * σ ^ 2))

/-- Definitional unfolding of `Papers.arxiv_2106_04682.rbfKernel`. -/
theorem rbfKernel_def (σ : ℝ) (x x' : E) :
    rbfKernel σ x x' = (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-‖x - x'‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- Diagonal evaluation of `Papers.arxiv_2106_04682.rbfKernel`:
`rbfKernel σ x x = (2 * π * σ²)⁻¹`. -/
@[simp]
theorem rbfKernel_self (σ : ℝ) (x : E) :
    rbfKernel σ x x = 1 / (2 * Real.pi * σ ^ 2) := by
  simp [rbfKernel_def]

/-- Symmetry of `Papers.arxiv_2106_04682.rbfKernel`:
`rbfKernel σ x x' = rbfKernel σ x' x`. -/
theorem rbfKernel_symm (σ : ℝ) (x x' : E) : rbfKernel σ x x' = rbfKernel σ x' x := by
  simp only [rbfKernel_def, norm_sub_rev]

/-- Representation of `Papers.arxiv_2106_04682.rbfKernel` as a scalar multiple of
`exp (-c ‖x - x'‖²)` with `c = (2 * σ²)⁻¹`. -/
theorem rbfKernel_eq_mul_gaussian (σ : ℝ) (x x' : E) :
    rbfKernel σ x x' = (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-(2 * σ ^ 2)⁻¹ * ‖x - x'‖ ^ 2) := by
  rw [rbfKernel_def, one_div]
  congr 2
  ring

/-- Joint continuity of `Papers.arxiv_2106_04682.rbfKernel σ` on `E × E`. -/
theorem continuous_rbfKernel (σ : ℝ) : Continuous (Function.uncurry (rbfKernel (E := E) σ)) :=
  continuous_const.mul
    (Real.continuous_exp.comp
      (((continuous_fst.sub continuous_snd).norm.pow 2).neg.div_const _))

end RBFNormed

section RBFAndHeat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dimension-normalized continuous diffusion (heat) kernel on a finite-dimensional real
inner-product space `E` at length scale `σ`: `TauCeti.heatKernel (σ² / 2) (x - x')`. -/
noncomputable def continuousHeatKernel (σ : ℝ) (x x' : E) : ℝ :=
  TauCeti.heatKernel (σ ^ 2 / 2) (x - x')

/-- Definitional unfolding of `Papers.arxiv_2106_04682.continuousHeatKernel`. -/
theorem continuousHeatKernel_def (σ : ℝ) (x x' : E) :
    continuousHeatKernel σ x x' = TauCeti.heatKernel (σ ^ 2 / 2) (x - x') := by
  rfl

/-- Explicit closed form of `Papers.arxiv_2106_04682.continuousHeatKernel` in terms of `dim E`:
`(2 * π * σ²) ^ (-dim E / 2) * exp (-‖x - x'‖² / (2 * σ²))`. -/
theorem continuousHeatKernel_apply (σ : ℝ) (x x' : E) :
    continuousHeatKernel σ x x' =
      (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x - x'‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [continuousHeatKernel_def, TauCeti.heatKernel_apply]
  have h4t : 4 * Real.pi * (σ ^ 2 / 2) = 2 * Real.pi * σ ^ 2 := by ring
  have h4t' : -‖x - x'‖ ^ 2 / (4 * (σ ^ 2 / 2)) = -‖x - x'‖ ^ 2 / (2 * σ ^ 2) := by ring
  rw [h4t, h4t']

/-- In dimension `D = 2` (`EuclideanSpace ℝ (Fin 2)`),
`Papers.arxiv_2106_04682.continuousHeatKernel` coincides identically with
`Papers.arxiv_2106_04682.rbfKernel` when `σ ≠ 0`. -/
theorem continuousHeatKernel_eq_rbfKernel_two {σ : ℝ} (hσ : σ ≠ 0)
    (x x' : EuclideanSpace ℝ (Fin 2)) :
    continuousHeatKernel σ x x' = rbfKernel σ x x' := by
  rw [continuousHeatKernel_apply, rbfKernel_def, finrank_euclideanSpace_fin]
  have hpos : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [Nat.cast_ofNat, show (-(2 : ℝ) / 2) = (-1 : ℝ) by norm_num,
    Real.rpow_neg_one, one_div]

/-- Heat equation for the shifted fundamental solution
`k_{x₀}(x, t) = TauCeti.heatKernel t (x - x₀)` on any finite-dimensional real inner-product space
`E` and `t > 0`. -/
theorem hasDerivAt_heatKernel_sub [FiniteDimensional ℝ E] {t : ℝ} (ht : 0 < t) (x x₀ : E) :
    HasDerivAt (fun s : ℝ ↦ TauCeti.heatKernel s (x - x₀))
      (Δ (fun y : E ↦ TauCeti.heatKernel t (y - x₀)) x) t := by
  have hderiv := TauCeti.hasDerivAt_heatKernel ht (x - x₀)
  have hlap : Δ (TauCeti.heatKernel t : E → ℝ) (x - x₀) =
      Δ (fun y : E ↦ TauCeti.heatKernel t (y - x₀)) x := by
    have htrans :=
      congrFun (TauCeti.laplacian_comp_add_right (TauCeti.heatKernel t : E → ℝ) (-x₀)) x
    simpa [sub_eq_add_neg] using htrans.symm
  exact hlap ▸ hderiv

/-- Heat equation directly for `Papers.arxiv_2106_04682.continuousHeatKernel (√(2t)) x x₀` on any
finite-dimensional real inner-product space `E` and `t > 0`. -/
theorem hasDerivAt_continuousHeatKernel [FiniteDimensional ℝ E] {t : ℝ} (ht : 0 < t)
    (x x₀ : E) :
    HasDerivAt (fun s : ℝ ↦ continuousHeatKernel (Real.sqrt (2 * s)) x x₀)
      (Δ (fun y : E ↦ continuousHeatKernel (Real.sqrt (2 * t)) y x₀) x) t := by
  have hbase := hasDerivAt_heatKernel_sub ht x x₀
  have hev : (fun s : ℝ ↦ TauCeti.heatKernel s (x - x₀)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ continuousHeatKernel (Real.sqrt (2 * s)) x x₀ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    rw [continuousHeatKernel_def, Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ two_ne_zero]
  have hlap_eq : Δ (fun y : E ↦ TauCeti.heatKernel t (y - x₀)) x =
      Δ (fun y : E ↦ continuousHeatKernel (Real.sqrt (2 * t)) y x₀) x := by
    refine congrFun (congrArg Δ (funext fun y ↦ ?_)) x
    rw [continuousHeatKernel_def, Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ two_ne_zero]
  rw [hlap_eq] at hbase
  exact hbase.congr_of_eventuallyEq hev.symm

/-- In dimension `D = 2`, the RBF kernel `k_{x₀}(x, t) = rbfKernel (√(2t)) x x₀` solves the
continuous heat equation for every `t > 0`. -/
theorem hasDerivAt_rbfKernel_two {t : ℝ} (ht : 0 < t) (x x₀ : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s : ℝ ↦ rbfKernel (Real.sqrt (2 * s)) x x₀)
      (Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ rbfKernel (Real.sqrt (2 * t)) y x₀) x) t := by
  have hbase := hasDerivAt_heatKernel_sub ht x x₀
  have hev : (fun s : ℝ ↦ TauCeti.heatKernel s (x - x₀)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ rbfKernel (Real.sqrt (2 * s)) x x₀ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    have hs0 : Real.sqrt (2 * s) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : (Real.sqrt (2 * s)) ^ 2 / 2 = s := by
      rw [Real.sq_sqrt (by positivity)]
      ring
    rw [← continuousHeatKernel_eq_rbfKernel_two hs0, continuousHeatKernel_def, hsq]
  have hlap_eq : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.heatKernel t (y - x₀)) x =
      Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ rbfKernel (Real.sqrt (2 * t)) y x₀) x := by
    refine congrFun (congrArg Δ (funext fun y ↦ ?_)) x
    have ht0 : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : (Real.sqrt (2 * t)) ^ 2 / 2 = t := by
      rw [Real.sq_sqrt (by positivity)]
      ring
    rw [← continuousHeatKernel_eq_rbfKernel_two ht0, continuousHeatKernel_def, hsq]
  rw [hlap_eq] at hbase
  exact hbase.congr_of_eventuallyEq hev.symm

/-- **Source discrepancy witness for the fixed-prefactor continuous RBF heat equation**: in
dimension `D = 1` (`EuclideanSpace ℝ (Fin 1)`), using the fixed `D = 2` prefactor
`(4 * π * t)⁻¹ = (2 * π * σ²)⁻¹` with `t = σ² / 2` violates the heat equation
`∂ₜ k_{x₀} = Δ k_{x₀}` at `x = x₀ = 0`, `t = 1 / 2`: the time derivative equals `-(π)⁻¹`
whereas the Laplacian equals `-(2π)⁻¹`. -/
theorem rbfKernel_heat_equation_erratum :
    let E₁ := EuclideanSpace ℝ (Fin 1)
    let k_paper : E₁ → ℝ → ℝ := fun x s ↦ rbfKernel (Real.sqrt (2 * s)) x 0
    deriv (fun s : ℝ ↦ k_paper 0 s) (1 / 2) = -Real.pi⁻¹ ∧
      Δ (fun y : E₁ ↦ k_paper y (1 / 2)) 0 = -(2 * Real.pi)⁻¹ ∧
      deriv (fun s : ℝ ↦ k_paper 0 s) (1 / 2) ≠ Δ (fun y : E₁ ↦ k_paper y (1 / 2)) 0 := by
  intro E₁ k_paper
  have ht_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hk0 : ∀ s ∈ Set.Ioi (0 : ℝ), k_paper 0 s = (4 * Real.pi * s)⁻¹ := fun s hs ↦ by
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    simp only [k_paper, rbfKernel_def, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one, one_div]
    rw [Real.sq_sqrt (by positivity)]
    ring_nf
  have hderiv : deriv (fun s : ℝ ↦ k_paper 0 s) (1 / 2) = -Real.pi⁻¹ := by
    have hinv : HasDerivAt (fun s : ℝ ↦ (4 * Real.pi * s)⁻¹) (-Real.pi⁻¹) (1 / 2) := by
      have hd := (hasDerivAt_id' (1 / 2 : ℝ)).const_mul (4 * Real.pi)
      have hne : 4 * Real.pi * (1 / 2 : ℝ) ≠ 0 := by positivity
      refine (hd.inv hne).congr_deriv ?_
      field_simp [Real.pi_ne_zero]
      ring
    have hev : (fun s : ℝ ↦ (4 * Real.pi * s)⁻¹) =ᶠ[𝓝 (1 / 2 : ℝ)] fun s ↦ k_paper 0 s := by
      filter_upwards [Ioi_mem_nhds ht_pos] with s hs
      exact (hk0 s hs).symm
    exact (hinv.congr_of_eventuallyEq hev.symm).deriv
  have hlap : Δ (fun y : E₁ ↦ k_paper y (1 / 2)) 0 = -(2 * Real.pi)⁻¹ := by
    let c : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
    have hpos2pi : 0 < 2 * Real.pi := by positivity
    have hpow_mul : c * (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      dsimp only [c]
      rw [← Real.rpow_add hpos2pi]
      norm_num [Real.rpow_neg_one]
    have hfun : (fun y : E₁ ↦ k_paper y (1 / 2)) = fun y : E₁ ↦ c * TauCeti.heatKernel (1 / 2) y
        := by
      funext y
      dsimp only [E₁, k_paper]
      rw [rbfKernel_def, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
      push_cast
      rw [sub_zero, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.sqrt_one, one_pow,
        show (4 : ℝ) * Real.pi * (1 / 2) = 2 * Real.pi by ring,
        show (2 : ℝ) * Real.pi * 1 = 2 * Real.pi by ring,
        show (2 : ℝ) * 1 = 2 by norm_num,
        show -‖y‖ ^ 2 / (4 * (1 / 2)) = -‖y‖ ^ 2 / 2 by ring, one_div]
      calc (2 * Real.pi)⁻¹ * Real.exp (-‖y‖ ^ 2 / 2)
          = (c * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) * Real.exp (-‖y‖ ^ 2 / 2) := by rw [hpow_mul]
        _ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (c * Real.exp (-‖y‖ ^ 2 / 2)) := by ring
    rw [hfun]
    have hsmul : Δ (fun y : E₁ ↦ c * TauCeti.heatKernel (1 / 2) y) 0 =
        c * Δ (TauCeti.heatKernel (1 / 2) : E₁ → ℝ) 0 :=
      laplacian_smul c (TauCeti.contDiff_heatKernel (k := 2) (1 / 2)).contDiffAt
    rw [hsmul, TauCeti.laplacian_heatKernel, TauCeti.heatKernel_apply]
    dsimp only [E₁]
    rw [finrank_euclideanSpace_fin]
    push_cast
    rw [norm_zero, zero_pow two_ne_zero, neg_zero, zero_div, zero_div, zero_sub,
      Real.exp_zero, mul_one,
      show (4 : ℝ) * Real.pi * (1 / 2) = 2 * Real.pi by ring,
      show (1 : ℝ) / (2 * (1 / 2)) = 1 by norm_num]
    calc c * (-1 * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) =
          -(c * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) := by ring
      _ = -(2 * Real.pi)⁻¹ := by rw [hpow_mul]
  have hne : -Real.pi⁻¹ ≠ -(2 * Real.pi)⁻¹ := by
    intro heq
    have hpi : Real.pi⁻¹ = (2 * Real.pi)⁻¹ := neg_inj.mp heq
    have h2 : Real.pi = 2 * Real.pi := inv_injective hpi
    linarith [Real.pi_pos]
  exact ⟨hderiv, hlap, by rw [hderiv, hlap]; exact hne⟩

end RBFAndHeat

/-! ### 2. Positive Semidefiniteness, Strict Positive Definiteness, and Universality -/

section PositivityAndUniversality

/-- For every `σ : ℝ`, `Papers.arxiv_2106_04682.rbfKernel σ` is positive semidefinite on every
real inner-product space `E`. -/
theorem rbfKernel_posSemidef {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (σ : ℝ) : Matrix.PosSemidef (rbfKernel (E := E) σ) := by
  have hc : (0 : ℝ) ≤ (2 * σ ^ 2)⁻¹ := by positivity
  have hscale : (0 : ℝ) ≤ (2 * Real.pi * σ ^ 2)⁻¹ := by positivity
  have hgauss := (TauCeti.posSemidef_exp_neg_mul_sq_dist (E := E) hc).smul hscale
  have heq : ((2 * Real.pi * σ ^ 2)⁻¹ • fun x y : E ↦
      Real.exp (-(2 * σ ^ 2)⁻¹ * ‖x - y‖ ^ 2)) = rbfKernel (E := E) σ := by
    ext x y
    exact (rbfKernel_eq_mul_gaussian σ x y).symm
  exact heq ▸ hgauss

/-- On `EuclideanSpace ℝ (Fin D)`, `Papers.arxiv_2106_04682.rbfKernel σ` is strictly positive
definite on every finite pairwise-distinct configuration whenever `σ ≠ 0`. -/
theorem rbfKernel_isStrictlyPosDef {D : ℕ} {σ : ℝ} (hσ : σ ≠ 0) :
    Matrix.IsStrictlyPosDef (rbfKernel (E := EuclideanSpace ℝ (Fin D)) σ) := by
  let E := EuclideanSpace ℝ (Fin D)
  let t : ℝ := σ ^ 2 / 2
  have ht : 0 < t := by positivity
  let c : ℝ := (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc : 0 < c := by positivity
  let F : E → ℂ := fun v ↦ (Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2)) : ℂ)
  have hF_pd_sub : TauCeti.IsPositiveDefiniteSub F := by
    have hreal : Matrix.PosSemidef fun x y : E ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by
      have heq : (fun x y : E ↦ Real.exp (-(2 * σ ^ 2)⁻¹ * ‖x - y‖ ^ 2)) =
          fun x y : E ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by
        ext x y
        congr 1
        ring
      exact heq ▸ TauCeti.posSemidef_exp_neg_mul_sq_dist (by positivity : (0 : ℝ) ≤ (2 * σ ^ 2)⁻¹)
    have hcomplex : Matrix.PosSemidef fun a b : E ↦ F (a - b) :=
      (Matrix.posSemidef_ofReal_iff (𝕜 := ℂ)).mpr hreal
    exact TauCeti.IsPositiveDefiniteSub.of_posSemidef hcomplex
  have hF_cont : Continuous F :=
    Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const _))
  have hF_int : Integrable F := by
    have hk_int : Integrable (TauCeti.heatKernel t : E → ℝ) := TauCeti.integrable_heatKernel ht
    have hreal_int : Integrable (fun v : E ↦ Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2))) := by
      have heq : (fun v : E ↦ Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2))) =
          fun v : E ↦ c⁻¹ * TauCeti.heatKernel t v := by
        funext v
        rw [TauCeti.heatKernel_apply]
        have h4t : 4 * t = 2 * σ ^ 2 := by simp [t]; ring
        rw [h4t, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      rw [heq]
      exact hk_int.const_mul c⁻¹
    exact hreal_int.ofReal
  have hF_ne : ∃ v : E, F v ≠ 0 := ⟨0, by simp [F]⟩
  have hstrict_sub := hF_pd_sub.isStrictlyPositiveDefiniteSub_of_integrable hF_cont hF_int hF_ne
  have hstrict_real : Matrix.IsStrictlyPosDef
      fun x y : E ↦ Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2)) :=
    (Matrix.isStrictlyPosDef_ofReal_iff (𝕜 := ℂ)).mp
      (TauCeti.isStrictlyPositiveDefiniteSub_iff.mp hstrict_sub)
  have hscale : 0 < 1 / (2 * Real.pi * σ ^ 2) := by positivity
  have heq : (fun x y : E ↦ (1 / (2 * Real.pi * σ ^ 2)) *
      Real.exp (-‖x - y‖ ^ 2 / (2 * σ ^ 2))) = rbfKernel (E := E) σ := by
    ext x y
    exact (rbfKernel_def σ x y).symm
  exact heq ▸ hstrict_real.const_mul_of_pos hscale

/-- **Continuous RBF universality on compact subsets of inner-product spaces**: for any real
inner-product space `E`, any compact subset `Xc : Set E`, and any `σ ≠ 0`,
`Papers.arxiv_2106_04682.rbfKernel σ` is universal on `Xc`. -/
theorem isUniversalKernel_rbfKernel_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Xc : Set E} (hXc : IsCompact Xc) {σ : ℝ} (hσ : σ ≠ 0) :
    TauCeti.IsUniversalKernel (fun x y : Xc ↦ rbfKernel σ (x : E) (y : E)) := by
  have hc : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have huniv := TauCeti.isUniversalKernel_exp_neg_mul_sq_dist_of_isCompact hXc hc
  have hscale : (2 * Real.pi * σ ^ 2)⁻¹ ≠ 0 := by positivity
  have heq : (fun x y : Xc ↦ (2 * Real.pi * σ ^ 2)⁻¹ *
      Real.exp (-(2 * σ ^ 2)⁻¹ * ‖(x : E) - (y : E)‖ ^ 2)) =
      fun x y : Xc ↦ rbfKernel σ (x : E) (y : E) := by
    ext x y
    exact (rbfKernel_eq_mul_gaussian σ (x : E) (y : E)).symm
  exact heq ▸ huniv.const_mul hscale

/-- **Continuous RBF universality on compact subsets of `ℝⁿ`**: for every `n : ℕ`, compact subset
`Xc : Set (EuclideanSpace ℝ (Fin n))`, and `σ ≠ 0`, `Papers.arxiv_2106_04682.rbfKernel σ` is
universal on `Xc`. -/
theorem isUniversalKernel_rbfKernel {n : ℕ} {Xc : Set (EuclideanSpace ℝ (Fin n))}
    (hXc : IsCompact Xc) {σ : ℝ} (hσ : σ ≠ 0) :
    TauCeti.IsUniversalKernel
      (fun x y : Xc ↦ rbfKernel σ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n))) :=
  isUniversalKernel_rbfKernel_of_isCompact hXc hσ

/-- Uniform approximation form of continuous RBF universality: on any compact subset `Xc` of `ℝⁿ`,
every continuous function `f : C(Xc, ℝ)` is uniformly `ε`-approximated by a finite linear
combination of continuous RBF kernel sections `y ↦ rbfKernel σ (xᵢ) y`. -/
theorem exists_linearCombination_rbfKernel_dist_lt {n : ℕ}
    {Xc : Set (EuclideanSpace ℝ (Fin n))} (hXc : IsCompact Xc) {σ : ℝ} (hσ : σ ≠ 0)
    (f : C(Xc, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → ℝ) (x : Fin k → Xc),
      ∀ y : Xc,
        |f y - ∑ i : Fin k,
          c i * rbfKernel σ (x i : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n))| < ε
            := by
  let _ : CompactSpace Xc := isCompact_iff_compactSpace.mp hXc
  let K : Xc → Xc → ℝ :=
    fun x y ↦ rbfKernel σ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n))
  have huniv : TauCeti.IsUniversalKernel K := isUniversalKernel_rbfKernel hXc hσ
  have hdense := (TauCeti.isUniversalKernel_def K).mp huniv
  obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp (hdense.closure_eq ▸ Set.mem_univ f) ε hε
  have hex : ∀ g ∈ Submodule.span ℝ {h : C(Xc, ℝ) | ∃ x : Xc, ⇑h = K x},
      ∃ (k : ℕ) (c : Fin k → ℝ) (x : Fin k → Xc), ∀ y : Xc, g y = ∑ i, c i * K (x i) y := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x₀, hx₀⟩ := hx
      exact ⟨1, fun _ ↦ 1, fun _ ↦ x₀, fun y ↦ by simp [congrFun hx₀ y]⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun y ↦ by simp⟩
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      obtain ⟨k₁, c₁, x₁, hg₁⟩ := ih₁
      obtain ⟨k₂, c₂, x₂, hg₂⟩ := ih₂
      refine ⟨k₁ + k₂, Fin.append c₁ c₂, Fin.append x₁ x₂, fun y ↦ ?_⟩
      simp only [ContinuousMap.coe_add, Pi.add_apply, hg₁, hg₂, Fin.sum_univ_add,
        Fin.append_left, Fin.append_right]
    | smul r g₀ _ ih =>
      obtain ⟨k, c, x, hg₀⟩ := ih
      refine ⟨k, fun i ↦ r * c i, x, fun y ↦ ?_⟩
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, hg₀, Finset.mul_sum, mul_assoc]
  obtain ⟨k, c, x, hgk⟩ := hex g hg_mem
  refine ⟨k, c, x, fun y ↦ ?_⟩
  rw [← hgk y]
  simpa [Real.dist_eq] using (ContinuousMap.dist_lt_iff hε).mp hg_dist y

end PositivityAndUniversality

end Papers.arxiv_2106_04682
