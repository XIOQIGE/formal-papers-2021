module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gavhale, Karel Svadlenka,
   "Dewetting dynamics of anisotropic particles -- a level set numerical approach",
   arXiv:2105.13171, https://arxiv.org/abs/2105.13171. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13171.Kernels
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Elsey--Esedoglu Anisotropic Kernels, 2D Cosine Inversion, and Hyperplane Mobility

This module formalizes the Elsey--Esedoglu (EE) kernel construction from Section 3.2 of Gavhale
and Svadlenka (`arXiv:2105.13171`) under standard Lean axioms:

- **Hyperplane integral of the directional Gaussian**: exact evaluation of
  `∫_{n^⊥} eeDirGaussian ν ε` for unit vectors `ν, n ∈ ℝ^d` (`1 ≤ d`).
- **2D inverse cosine transform `eeInvCosine2D`**: `T⁻¹ γ (θ) = (1 / 4) (γ'' + γ)(θ + π / 2)`
  together with the exact 2D cosine inversion theorem
  `∫₀^{2π} eeInvCosine2D γ φ |cos (φ - θ)| dφ = γ(θ)` for `C²`, `π`-periodic `γ`.
- **General-`d` and planar 2D EE kernels (`eeKernel`, `eeKernel2D`)**: weighted on `S^{d-1}`
  against Euclidean-normalized `(d - 1)`-dimensional Hausdorff measure `μHE[d - 1]`, with
  evenness, nonnegativity under `0 ≤ T⁻¹ γ`, `L¹` integrability, hyperplane integrals, and exact
  first-moment recovery limits as `ε → 0⁺` (`tendsto_firstMoment_eeKernel` and
  `tendsto_firstMoment_eeKernel2D`).
- **Mobility constant comparison (`eePaperMobility`, `eePaperMobility2D`)**: exact factor
  comparison between the paper's printed mobility formula and `(∫_{n^⊥} K)⁻¹` /
  `(2 ∫_{n^⊥} K)⁻¹`, including explicit `d = 2, γ ≡ 1, ε = 1` counterexamples.

## Main declarations

* `Papers.«arxiv-2105.13171».integral_hyperplane_eeDirGaussian`.
* `Papers.«arxiv-2105.13171».eeInvCosine2D`,
  `Papers.«arxiv-2105.13171».eeInvCosine2D_cosine_transform`.
* `Papers.«arxiv-2105.13171».eeKernel`, `Papers.«arxiv-2105.13171».eeKernel2D`,
  `Papers.«arxiv-2105.13171».integrable_eeKernel`,
  `Papers.«arxiv-2105.13171».integrable_eeKernel2D`.
* `Papers.«arxiv-2105.13171».integral_hyperplane_eeKernel`,
  `Papers.«arxiv-2105.13171».integral_hyperplane_eeKernel2D`,
  `Papers.«arxiv-2105.13171».eePaperMobility`,
  `Papers.«arxiv-2105.13171».eePaperMobility2D`.
* `Papers.«arxiv-2105.13171».tendsto_firstMoment_eeKernel`,
  `Papers.«arxiv-2105.13171».tendsto_firstMoment_eeKernel2D`.

## Source correspondence

* Section 3.2 (Elsey--Esedoglu kernel, 2D inverse cosine transform, and mobility formula)
  of `arXiv:2105.13171`.

## Formalization notes

* Integrating `eeDirGaussian` over `n^⊥` produces `(2 √π)⁻¹ ((1 - ε²) (ν ⋅ n)² + ε²)^(-1/2)`,
  so with the `√π` prefactor in `eeKernel`, `∫_{n^⊥} eeKernel = (1 / 2) ∫_{S^{d-1}} w(ν) ...`,
  meaning `(∫_{n^⊥} eeKernel)⁻¹ = (2 / √π) * eePaperMobility` and
  `(2 ∫_{n^⊥} eeKernel)⁻¹ = (1 / √π) * eePaperMobility` (verified at `d = 2, γ ≡ 1, ε = 1`,
  where these equal `4 / π`, `2 / π`, and `2 / √π`).
-/

@[expose] public section

namespace Papers.arxiv_2105_13171

open MeasureTheory Set Filter Function
open scoped InnerProductSpace RealInnerProductSpace Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section EE

/-- Exact hyperplane integral of `eeDirGaussian ν ε` over `n^⊥` for unit vectors `ν, n` in `ℝ^d`
(`1 ≤ d`) and `ε > 0`. -/
theorem integral_hyperplane_eeDirGaussian {d : ℕ} (hd : 1 ≤ d)
    {ν n : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) (hn : ‖n‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ y : (ℝ ∙ n)ᗮ, eeDirGaussian ν ε (y : EuclideanSpace ℝ (Fin d)) =
      (2 * Real.sqrt Real.pi)⁻¹ *
        ((1 - ε ^ 2) * ⟪ν, n⟫_ℝ ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2) := by
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  let ν_perp : (ℝ ∙ n)ᗮ := ((TauCeti.orthogonalLineEquiv n hn).symm ν).1
  let c : ℝ := ⟪n, ν⟫_ℝ
  have hν_decomp : ν = (ν_perp : Euc d) + c • n := by
    have h := (TauCeti.orthogonalLineEquiv n hn).apply_symm_apply ν
    rw [← Prod.eta (p := (TauCeti.orthogonalLineEquiv n hn).symm ν),
      TauCeti.orthogonalLineEquiv_apply, TauCeti.orthogonalLineEquiv_symm_snd] at h
    exact h.symm
  have hν_norm_sq : ‖ν_perp‖ ^ 2 + c ^ 2 = 1 := by
    have hsq := TauCeti.norm_add_smul_sq n hn ν_perp c
    rw [← hν_decomp, hν, one_pow] at hsq
    exact hsq.symm
  have hc_inner : ⟪ν, n⟫_ℝ ^ 2 = c ^ 2 := by rw [real_inner_comm]
  have hinner_y : ∀ y : (ℝ ∙ n)ᗮ, ⟪(y : Euc d), ν⟫_ℝ = ⟪y, ν_perp⟫_ℝ := fun y ↦ by
    have hyn : ⟪(y : Euc d), n⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2
    conv_lhs => rw [hν_decomp, inner_add_right, inner_smul_right, hyn, mul_zero, add_zero]
    rfl
  have hA_pos : 0 < (1 - ε ^ 2) * ⟪ν, n⟫_ℝ ^ 2 + ε ^ 2 := by
    have hcs : ⟪ν, n⟫_ℝ ^ 2 ≤ 1 := by
      have h1 : |⟪ν, n⟫_ℝ| ≤ 1 := by
        simpa [hν, hn] using abs_real_inner_le_norm ν n
      nlinarith [abs_nonneg ⟪ν, n⟫_ℝ, sq_abs ⟪ν, n⟫_ℝ]
    have heq : (1 - ε ^ 2) * ⟪ν, n⟫_ℝ ^ 2 + ε ^ 2 =
        ⟪ν, n⟫_ℝ ^ 2 + ε ^ 2 * (1 - ⟪ν, n⟫_ℝ ^ 2) := by ring
    rcases eq_or_lt_of_le hcs with h_one | h_lt
    · rw [heq, h_one]; norm_num
    · rw [heq]; nlinarith [sq_nonneg ⟪ν, n⟫_ℝ, sq_pos_of_pos hε]
  have hfr_n : Module.finrank ℝ (ℝ ∙ n)ᗮ = d - 1 := by
    have hn0 : n ≠ 0 := by intro h0; simp [h0] at hn
    have h := (ℝ ∙ n).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hn0, finrank_euclideanSpace_fin] at h
    omega
  by_cases hperp : ν_perp = 0
  · have hc2 : c ^ 2 = 1 := by
      have h0 : ‖ν_perp‖ = 0 := by simp [hperp]
      rw [h0, zero_pow two_ne_zero, zero_add] at hν_norm_sq
      linarith
    have heq : (fun y : (ℝ ∙ n)ᗮ ↦ eeDirGaussian ν ε (y : Euc d)) =
        fun y : (ℝ ∙ n)ᗮ ↦ (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
          Real.exp (-(4 * ε ^ 2)⁻¹ * ‖y‖ ^ 2) := by
      ext y
      have h0 : ⟪(y : Euc d), ν⟫_ℝ = 0 := by rw [hinner_y, hperp, inner_zero_right]
      rw [eeDirGaussian_def, h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        Real.exp_zero, mul_one, zero_sub]
      have hy : ‖(y : Euc d)‖ = ‖y‖ := rfl
      congr 2; rw [hy]; ring
    rw [heq, integral_const_mul,
      GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), hfr_n]
    have h4pi_mul : (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
        (Real.pi / (4 * ε ^ 2)⁻¹) ^ (((d - 1 : ℕ) : ℝ) / 2) =
        (4 * Real.pi) ^ (-(1 : ℝ) / 2) := by
      have hmul : (Real.pi / (4 * ε ^ 2)⁻¹) ^ (((d - 1 : ℕ) : ℝ) / 2) =
          (4 * Real.pi) ^ (((d : ℝ) - 1) / 2) * ε ^ ((d : ℝ) - 1) := by
        rw [div_inv_eq_mul, show Real.pi * (4 * ε ^ 2) = (4 * Real.pi) * (ε ^ (2 : ℝ)) by
            rw [Real.rpow_two]; ring,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hε.le, hcast]
        congr 2; ring
      rw [hmul]
      have hexp1 : (4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (((d : ℝ) - 1) / 2) =
          (4 * Real.pi) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      have hexp2 : ε ^ (-((d : ℝ) - 1)) * ε ^ ((d : ℝ) - 1) = 1 := by
        rw [← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
      calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
            ((4 * Real.pi) ^ (((d : ℝ) - 1) / 2) * ε ^ ((d : ℝ) - 1))
          = ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (((d : ℝ) - 1) / 2)) *
              (ε ^ (-((d : ℝ) - 1)) * ε ^ ((d : ℝ) - 1)) := by ring
        _ = _ := by rw [hexp1, hexp2, mul_one]
    rw [h4pi_mul, hc_inner, hc2, mul_one, sub_add_cancel, Real.one_rpow, mul_one,
      show (-(1 : ℝ) / 2) = -((1 / 2 : ℝ)) by ring, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · have hperp_pos : 0 < ‖ν_perp‖ := norm_pos_iff.mpr hperp
    let e : (ℝ ∙ n)ᗮ := ‖ν_perp‖⁻¹ • ν_perp
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hperp_pos),
        inv_mul_cancel₀ hperp_pos.ne']
    have hνp_eq : ν_perp = ‖ν_perp‖ • e := by
      have hperp_ne : ‖(ν_perp : Euc d)‖ ≠ 0 := hperp_pos.ne'
      dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hperp_ne, one_smul]
    have hd2 : 2 ≤ d := by
      by_contra hlt
      have hd1' : d = 1 := by omega
      have hfr0 : Module.finrank ℝ (ℝ ∙ n)ᗮ = 0 := by rw [hfr_n, hd1']
      have hsub : Subsingleton (ℝ ∙ n)ᗮ := Module.finrank_zero_iff.mp hfr0
      exact hperp (Subsingleton.elim ν_perp 0)
    have hfr_e : Module.finrank ℝ (ℝ ∙ e)ᗮ = d - 2 := by
      have h := (ℝ ∙ e).finrank_add_finrank_orthogonal
      have he0 : e ≠ 0 := by intro h0; simp [h0] at he
      rw [finrank_span_singleton he0, hfr_n] at h
      omega
    have hmp := TauCeti.measurePreserving_orthogonalLineEquiv e he
    rw [← hmp.integral_comp (TauCeti.orthogonalLineEquiv e he).toHomeomorph.measurableEmbedding
      (fun y : (ℝ ∙ n)ᗮ ↦ eeDirGaussian ν ε (y : Euc d))]
    set A : ℝ := (1 - ε ^ 2) * ⟪ν, n⟫_ℝ ^ 2 + ε ^ 2
    have hslice : ∀ p : (ℝ ∙ e)ᗮ × ℝ,
        (fun y : (ℝ ∙ n)ᗮ ↦ eeDirGaussian ν ε (y : Euc d)) (TauCeti.orthogonalLineEquiv e he p) =
          ((4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
            Real.exp (-(4 * ε ^ 2)⁻¹ * ‖p.1‖ ^ 2)) *
            Real.exp (-(A / (4 * ε ^ 2)) * p.2 ^ 2) := by
      intro p
      dsimp only
      rw [← Prod.eta (p := p), TauCeti.orthogonalLineEquiv_apply]
      have hy_norm : ‖((p.1 : (ℝ ∙ n)ᗮ) + p.2 • e : (ℝ ∙ n)ᗮ)‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 :=
        TauCeti.norm_add_smul_sq e he p.1 p.2
      have hy_inner : ⟪((((p.1 : (ℝ ∙ n)ᗮ) + p.2 • e : (ℝ ∙ n)ᗮ) : (ℝ ∙ n)ᗮ) : Euc d), ν⟫_ℝ =
          p.2 * ‖ν_perp‖ := by
        conv_lhs =>
          rw [hinner_y, hνp_eq, inner_smul_right, real_inner_comm,
            TauCeti.inner_add_smul e he p.1 p.2]
        ring
      have hperp_sq : ‖ν_perp‖ ^ 2 = 1 - ⟪ν, n⟫_ℝ ^ 2 := by linarith [hν_norm_sq, hc_inner]
      have hy_coe : ‖((((p.1 : (ℝ ∙ n)ᗮ) + p.2 • e : (ℝ ∙ n)ᗮ) : (ℝ ∙ n)ᗮ) : Euc d)‖ =
          ‖(p.1 : (ℝ ∙ n)ᗮ) + p.2 • e‖ := rfl
      rw [eeDirGaussian_def, hy_inner, hy_coe, hy_norm]
      have hexp_eq : -(p.2 * ‖ν_perp‖) ^ 2 / 4 +
          ((p.2 * ‖ν_perp‖) ^ 2 - (‖p.1‖ ^ 2 + p.2 ^ 2)) / (4 * ε ^ 2) =
          -(4 * ε ^ 2)⁻¹ * ‖p.1‖ ^ 2 + -(A / (4 * ε ^ 2)) * p.2 ^ 2 := by
        have hstep : -(p.2 * ‖ν_perp‖) ^ 2 / 4 +
            ((p.2 * ‖ν_perp‖) ^ 2 - (‖p.1‖ ^ 2 + p.2 ^ 2)) / (4 * ε ^ 2) =
            -(4 * ε ^ 2)⁻¹ * ‖p.1‖ ^ 2 +
              -(((1 - ε ^ 2) * (1 - ‖ν_perp‖ ^ 2) + ε ^ 2) / (4 * ε ^ 2)) * p.2 ^ 2 := by
          field_simp; ring
        rw [hstep, hperp_sq]
        congr 3; ring
      calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-(p.2 * ‖ν_perp‖) ^ 2 / 4) *
            ε ^ (-((d : ℝ) - 1)) *
            Real.exp (((p.2 * ‖ν_perp‖) ^ 2 - (‖p.1‖ ^ 2 + p.2 ^ 2)) / (4 * ε ^ 2))
          = (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
              (Real.exp (-(p.2 * ‖ν_perp‖) ^ 2 / 4) *
                Real.exp (((p.2 * ‖ν_perp‖) ^ 2 - (‖p.1‖ ^ 2 + p.2 ^ 2)) / (4 * ε ^ 2))) := by
            ring
        _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
              Real.exp (-(4 * ε ^ 2)⁻¹ * ‖p.1‖ ^ 2 + -(A / (4 * ε ^ 2)) * p.2 ^ 2) := by
            rw [← Real.exp_add, hexp_eq]
        _ = ((4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
              Real.exp (-(4 * ε ^ 2)⁻¹ * ‖p.1‖ ^ 2)) *
              Real.exp (-(A / (4 * ε ^ 2)) * p.2 ^ 2) := by
            rw [Real.exp_add]; ring
    simp_rw [hslice]
    rw [integral_prod_mul
        (f := fun w : (ℝ ∙ e)ᗮ ↦ (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
          Real.exp (-(4 * ε ^ 2)⁻¹ * ‖w‖ ^ 2))
        (g := fun s : ℝ ↦ Real.exp (-(A / (4 * ε ^ 2)) * s ^ 2)),
      integral_const_mul,
      GaussianFourier.integral_rexp_neg_mul_sq_norm (b := (4 * ε ^ 2)⁻¹) (by positivity),
      integral_gaussian, hfr_e]
    have hcast2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub hd2, Nat.cast_two]
    have hs_long : √(Real.pi / (A / (4 * ε ^ 2))) =
        (4 * Real.pi) ^ ((1 : ℝ) / 2) * ε * A ^ (-(1 : ℝ) / 2) := by
      have hdiv : Real.pi / (A / (4 * ε ^ 2)) = (4 * Real.pi) * ε ^ 2 * A⁻¹ := by
        field_simp
      rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hε.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_neg_one A, ← Real.rpow_mul hA_pos.le,
        show (-1 : ℝ) * (1 / 2) = -(1 : ℝ) / 2 by ring]
    have hs_trans : (Real.pi / (4 * ε ^ 2)⁻¹) ^ (((d - 2 : ℕ) : ℝ) / 2) =
        (4 * Real.pi) ^ (((d : ℝ) - 2) / 2) * ε ^ ((d : ℝ) - 2) := by
      rw [div_inv_eq_mul, show Real.pi * (4 * ε ^ 2) = (4 * Real.pi) * (ε ^ (2 : ℝ)) by
          rw [Real.rpow_two]; ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hε.le, hcast2,
        show (2 : ℝ) * (((d : ℝ) - 2) / 2) = (d : ℝ) - 2 by ring]
    rw [hs_trans, hs_long]
    have hpi_pow : (4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (((d : ℝ) - 2) / 2) *
        (4 * Real.pi) ^ ((1 : ℝ) / 2) = (2 * Real.sqrt Real.pi)⁻¹ := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity),
        show -(d : ℝ) / 2 + ((d : ℝ) - 2) / 2 + 1 / 2 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have heps_pow : ε ^ (-((d : ℝ) - 1)) * ε ^ ((d : ℝ) - 2) * ε = 1 := by
      have h1 : ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      conv_rhs => rw [← Real.rpow_zero ε]
      nth_rewrite 3 [h1]
      rw [← Real.rpow_add hε, ← Real.rpow_add hε]
      congr 1; ring
    calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1)) *
          ((4 * Real.pi) ^ (((d : ℝ) - 2) / 2) * ε ^ ((d : ℝ) - 2)) *
          ((4 * Real.pi) ^ ((1 : ℝ) / 2) * ε * A ^ (-(1 : ℝ) / 2))
        = ((4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 * Real.pi) ^ (((d : ℝ) - 2) / 2) *
              (4 * Real.pi) ^ ((1 : ℝ) / 2)) *
            (ε ^ (-((d : ℝ) - 1)) * ε ^ ((d : ℝ) - 2) * ε) * A ^ (-(1 : ℝ) / 2) := by ring
      _ = _ := by rw [hpi_pow, heps_pow, mul_one]

/-- The 2D inverse cosine transform `(1 / 4) (γ'' + γ)(θ + π / 2)` appearing in the planar
Elsey--Esedoglu kernel. -/
noncomputable def eeInvCosine2D (γ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (deriv (deriv γ) (θ + Real.pi / 2) + γ (θ + Real.pi / 2))

/-- Defining formula for `eeInvCosine2D`. -/
theorem eeInvCosine2D_def (γ : ℝ → ℝ) (θ : ℝ) :
    eeInvCosine2D γ θ =
      (1 / 4 : ℝ) * (deriv (deriv γ) (θ + Real.pi / 2) + γ (θ + Real.pi / 2)) := rfl

/-- Evaluation of `eeInvCosine2D` on a constant function `γ ≡ c`. -/
@[simp]
theorem eeInvCosine2D_const (c θ : ℝ) : eeInvCosine2D (fun _ ↦ c) θ = c / 4 := by
  simp [eeInvCosine2D_def, deriv_const']
  ring

/-- Periodicity of `γ` with period `π` passes to `eeInvCosine2D γ`. -/
theorem eeInvCosine2D_periodic {γ : ℝ → ℝ} (hγ : Function.Periodic γ Real.pi) :
    Function.Periodic (eeInvCosine2D γ) Real.pi := fun θ ↦ by
  have h1 : θ + Real.pi + Real.pi / 2 = θ + Real.pi / 2 + Real.pi := by ring
  rw [eeInvCosine2D_def, eeInvCosine2D_def, h1, hγ.deriv.deriv (θ + Real.pi / 2), hγ]

/-- **2D Cosine Inversion Theorem**: for a `C²`, `π`-periodic planar surface tension `γ`,
`∫₀^{2π} (T⁻¹γ)(φ) |cos (φ - θ)| dφ = γ(θ)`. -/
theorem eeInvCosine2D_cosine_transform {γ : ℝ → ℝ} (hγc : ContDiff ℝ 2 γ)
    (hγp : Function.Periodic γ Real.pi) (θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), eeInvCosine2D γ φ * |Real.cos (φ - θ)| = γ θ := by
  have hdiff1 : Differentiable ℝ γ := hγc.differentiable (by norm_num)
  have hγ1 : ContDiff ℝ 1 (deriv γ) := hγc.deriv'
  have hdiff2 : Differentiable ℝ (deriv γ) := hγc.differentiable_deriv_two
  have hcont2 : Continuous (deriv (deriv γ)) := hγ1.continuous_deriv (by norm_num)
  let F : ℝ → ℝ := fun φ ↦ eeInvCosine2D γ φ * |Real.cos (φ - θ)|
  have hFp : Function.Periodic F (2 * Real.pi) := fun φ ↦ by
    dsimp [F]
    have hp2 : Function.Periodic (eeInvCosine2D γ) (2 * Real.pi) := by
      simpa [two_mul] using (eeInvCosine2D_periodic hγp).nat_mul 2
    rw [hp2 φ, show φ + 2 * Real.pi - θ = (φ - θ) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hshift := hFp.intervalIntegral_add_eq 0 (θ - Real.pi / 2)
  rw [zero_add] at hshift
  change ∫ φ in (0 : ℝ)..(2 * Real.pi), F φ = _ at hshift
  rw [hshift, show θ - Real.pi / 2 = 0 + (θ - Real.pi / 2) by ring,
    show 0 + (θ - Real.pi / 2) + 2 * Real.pi = 2 * Real.pi + (θ - Real.pi / 2) by ring,
    ← intervalIntegral.integral_comp_add_right F (θ - Real.pi / 2)]
  let f : ℝ → ℝ := fun ψ ↦ γ (ψ + θ)
  have hd1 : deriv f = fun s ↦ deriv γ (s + θ) := funext fun s ↦ by
    have hcomp : f = γ ∘ (fun x ↦ x + θ) := rfl
    rw [hcomp]
    simpa using (((hdiff1 (s + θ)).hasDerivAt.comp s ((hasDerivAt_id s).add_const θ)).deriv)
  have hd2_fun : deriv (deriv f) = fun s ↦ deriv (deriv γ) (s + θ) := funext fun s ↦ by
    have hcomp : deriv f = (deriv γ) ∘ (fun x ↦ x + θ) := by rw [hd1]; rfl
    rw [hcomp]
    simpa using (((hdiff2 (s + θ)).hasDerivAt.comp s ((hasDerivAt_id s).add_const θ)).deriv)
  have hf_eq : (fun ψ ↦ F (ψ + (θ - Real.pi / 2))) =
      fun ψ ↦ (1 / 4 : ℝ) * (deriv (deriv f) ψ + f ψ) * |Real.sin ψ| := by
    ext ψ
    have hcos : Real.cos (ψ + (θ - Real.pi / 2) - θ) = Real.sin ψ := by
      rw [show ψ + (θ - Real.pi / 2) - θ = ψ - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
    dsimp [F, eeInvCosine2D, f]
    rw [show ψ + (θ - Real.pi / 2) + Real.pi / 2 = ψ + θ by ring, hd2_fun, hcos]
  rw [hf_eq]
  have hfp : Function.Periodic f Real.pi := fun ψ ↦ by
    dsimp [f]; rw [show ψ + Real.pi + θ = (ψ + θ) + Real.pi by ring, hγp]
  have hf_diff1 : Differentiable ℝ f := hdiff1.comp (differentiable_id.add_const θ)
  have hf_diff2 : Differentiable ℝ (deriv f) := by
    rw [hd1]; exact hdiff2.comp (differentiable_id.add_const θ)
  have hf_cont2 : Continuous (deriv (deriv f)) := by
    rw [hd2_fun]; exact hcont2.comp (continuous_id.add continuous_const)
  let G : ℝ → ℝ := fun ψ ↦ (1 / 4 : ℝ) * (deriv (deriv f) ψ + f ψ) * |Real.sin ψ|
  have hGp : Function.Periodic G Real.pi := fun ψ ↦ by
    dsimp [G]
    rw [hfp.deriv.deriv ψ, hfp ψ, Real.sin_add_pi, abs_neg]
  have hG_int : ∀ a b, IntervalIntegrable G volume a b := fun a b ↦
    ((continuous_const.mul (hf_cont2.add hf_diff1.continuous)).mul
      Real.continuous_sin.abs).intervalIntegrable a b
  change ∫ ψ in (0 : ℝ)..(2 * Real.pi), G ψ = γ θ
  rw [show 2 * Real.pi = Real.pi + Real.pi by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hG_int 0 Real.pi)
      (hG_int Real.pi (Real.pi + Real.pi))]
  have hsecond := hGp.intervalIntegral_add_eq 0 Real.pi
  rw [zero_add] at hsecond
  rw [← hsecond, ← two_mul]
  have hG_pos : ∫ ψ in (0 : ℝ)..Real.pi, G ψ =
      (1 / 4 : ℝ) * ∫ ψ in (0 : ℝ)..Real.pi, (deriv (deriv f) ψ + f ψ) * Real.sin ψ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ψ hψ ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hψ
    dsimp [G]
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 hψ.2)]
    ring
  rw [hG_pos]
  have hint_ibp1 : ∫ ψ in (0 : ℝ)..Real.pi, Real.sin ψ * deriv (deriv f) ψ =
      -∫ ψ in (0 : ℝ)..Real.pi, Real.cos ψ * deriv f ψ := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := Real.pi)
      (u := Real.sin) (v := deriv f) (u' := Real.cos) (v' := deriv (deriv f))
      (fun x _ ↦ Real.hasDerivAt_sin x)
      (fun x _ ↦ (hf_diff2 x).hasDerivAt)
      (Real.continuous_cos.intervalIntegrable _ _) (hf_cont2.intervalIntegrable _ _)
    simpa using h1
  have hint_ibp2 : ∫ ψ in (0 : ℝ)..Real.pi, Real.cos ψ * deriv f ψ =
      -f Real.pi - f 0 + ∫ ψ in (0 : ℝ)..Real.pi, Real.sin ψ * f ψ := by
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := Real.pi)
      (u := Real.cos) (v := f) (u' := fun x ↦ -Real.sin x) (v' := deriv f)
      (fun x _ ↦ Real.hasDerivAt_cos x)
      (fun x _ ↦ (hf_diff1 x).hasDerivAt)
      (Real.continuous_sin.neg.intervalIntegrable _ _) (hf_diff2.continuous.intervalIntegrable _ _)
    simp only [Real.cos_pi, Real.cos_zero, neg_mul] at h2
    rw [h2, intervalIntegral.integral_neg]
    ring
  have hsum_int : ∫ ψ in (0 : ℝ)..Real.pi, (deriv (deriv f) ψ + f ψ) * Real.sin ψ =
      2 * f 0 := by
    have hcongr : ∀ ψ, (deriv (deriv f) ψ + f ψ) * Real.sin ψ =
        Real.sin ψ * deriv (deriv f) ψ + Real.sin ψ * f ψ := fun ψ ↦ by ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_add
      (f := fun ψ ↦ Real.sin ψ * deriv (deriv f) ψ) (g := fun ψ ↦ Real.sin ψ * f ψ)
      ((Real.continuous_sin.mul hf_cont2).intervalIntegrable _ _)
      ((Real.continuous_sin.mul hf_diff1.continuous).intervalIntegrable _ _),
      hint_ibp1, hint_ibp2]
    have hfp0 : f Real.pi = f 0 := by simpa using hfp 0
    linarith
  rw [hsum_int]
  dsimp [f]
  rw [zero_add]
  ring

/-- General-`d` Elsey--Esedoglu convolution kernel built from directional Gaussians weighted on
`S^{d-1}` against `(d - 1)`-dimensional Hausdorff measure. -/
noncomputable def eeKernel {d : ℕ} (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt Real.pi *
    ∫ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      w ν * eeDirGaussian (ν : EuclideanSpace ℝ (Fin d)) ε x
        ∂MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)

/-- Defining formula for `eeKernel`. -/
theorem eeKernel_def {d : ℕ} (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    eeKernel w ε x = Real.sqrt Real.pi *
      ∫ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        w ν * eeDirGaussian (ν : EuclideanSpace ℝ (Fin d)) ε x
          ∂MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1) := rfl

/-- Angular 2D Elsey--Esedoglu kernel built from `eeInvCosine2D γ`. -/
noncomputable def eeKernel2D (γ : ℝ → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt Real.pi *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      eeInvCosine2D γ θ * eeDirGaussian (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) ε x

/-- Defining formula for `eeKernel2D`. -/
theorem eeKernel2D_def (γ : ℝ → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    eeKernel2D γ ε x = Real.sqrt Real.pi *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        eeInvCosine2D γ θ * eeDirGaussian (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) ε x := rfl

/-- The mobility formula printed in `(eq_mobee)` of Gavhale--Svadlenka for general `d`. -/
noncomputable def eePaperMobility {d : ℕ}
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) (ε : ℝ)
    (n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt Real.pi *
    (∫ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      w ν * ((1 - ε ^ 2) * ⟪(ν : EuclideanSpace ℝ (Fin d)), n⟫_ℝ ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2)
        ∂MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1))⁻¹

/-- Defining formula for `eePaperMobility`. -/
theorem eePaperMobility_def {d : ℕ} (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (ε : ℝ) (n : EuclideanSpace ℝ (Fin d)) :
    eePaperMobility w ε n = Real.sqrt Real.pi *
      (∫ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        w ν * ((1 - ε ^ 2) * ⟪(ν : EuclideanSpace ℝ (Fin d)), n⟫_ℝ ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2)
          ∂MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1))⁻¹ := rfl

/-- The 2D angular mobility formula corresponding to `(eq_mobee)` of Gavhale--Svadlenka. -/
noncomputable def eePaperMobility2D (γ : ℝ → ℝ) (ε : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt Real.pi *
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      eeInvCosine2D γ θ *
        ((1 - ε ^ 2) * ⟪WithLp.toLp 2 ![Real.cos θ, Real.sin θ], n⟫_ℝ ^ 2 + ε ^ 2) ^
          (-(1 : ℝ) / 2))⁻¹

/-- Defining formula for `eePaperMobility2D`. -/
theorem eePaperMobility2D_def (γ : ℝ → ℝ) (ε : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    eePaperMobility2D γ ε n = Real.sqrt Real.pi *
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        eeInvCosine2D γ θ *
          ((1 - ε ^ 2) * ⟪WithLp.toLp 2 ![Real.cos θ, Real.sin θ], n⟫_ℝ ^ 2 + ε ^ 2) ^
            (-(1 : ℝ) / 2))⁻¹ := rfl

/-- Evenness of `eeKernel` in the spatial variable `x`. -/
theorem eeKernel_neg {d : ℕ} (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : eeKernel w ε (-x) = eeKernel w ε x := by
  simp only [eeKernel_def, eeDirGaussian_neg]

/-- Evenness of `eeKernel2D` in the spatial variable `x`. -/
theorem eeKernel2D_neg (γ : ℝ → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    eeKernel2D γ ε (-x) = eeKernel2D γ ε x := by
  simp only [eeKernel2D_def, eeDirGaussian_neg]

/-- Nonnegativity of `eeKernel` when the spherical weight `w` is nonnegative and `ε > 0`. -/
theorem eeKernel_nonneg {d : ℕ} {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hw : ∀ ν, 0 ≤ w ν) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ eeKernel w ε x := by
  rw [eeKernel_def]
  exact mul_nonneg (Real.sqrt_nonneg _)
    (integral_nonneg fun ν ↦ mul_nonneg (hw ν) (eeDirGaussian_pos _ hε x).le)

/-- Nonnegativity of `eeKernel2D` when `eeInvCosine2D γ` is nonnegative on `[0, 2π]` and
`ε > 0`. -/
theorem eeKernel2D_nonneg {γ : ℝ → ℝ}
    (hγ : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ eeInvCosine2D γ θ) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ eeKernel2D γ ε x := by
  rw [eeKernel2D_def]
  refine mul_nonneg (Real.sqrt_nonneg _)
    (intervalIntegral.integral_nonneg (by positivity) fun θ hθ ↦
      mul_nonneg (hγ θ hθ) (eeDirGaussian_pos _ hε x).le)

private lemma norm_toLp_cos_sin (θ : ℝ) :
    ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma isFiniteMeasure_euclideanHausdorffSphere (d : ℕ) :
    IsFiniteMeasure (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1) :
      Measure (Metric.sphere (0 : Euc d) 1)) := by
  constructor
  have himg := isometry_subtype_coe.euclideanHausdorffMeasure_image
    (X := Metric.sphere (0 : Euc d) 1) (Y := Euc d) (d := d - 1) Set.univ
  rw [Set.image_univ, Subtype.range_coe] at himg
  rw [← himg]
  have hs := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal (E := Euc d)
  rw [finrank_euclideanSpace_fin] at hs
  rw [hs]
  exact ENNReal.ofReal_lt_top

private lemma integrable_prod_eeDirGaussian_isom {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ι : E →ₗᵢ[ℝ] Euc d) {w : Metric.sphere (0 : Euc d) 1 → ℝ}
    (hw : Integrable w (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : Metric.sphere (0 : Euc d) 1 × E ↦
        w p.1 * eeDirGaussian (p.1 : Euc d) ε (ι p.2))
      ((MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)).prod volume) := by
  have : IsFiniteMeasure (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1) :
      Measure (Metric.sphere (0 : Euc d) 1)) := isFiniteMeasure_euclideanHausdorffSphere d
  let Cε : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1))
  have hdom : Integrable (fun p : Metric.sphere (0 : Euc d) 1 × E ↦
      ‖w p.1‖ * (Cε * Real.exp (-(4 * max 1 (ε ^ 2))⁻¹ * ‖p.2‖ ^ 2)))
      ((MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)).prod volume) :=
    hw.norm.mul_prod ((integrable_exp_neg_mul_norm_sq (by positivity)).const_mul Cε)
  have hcont_g : Continuous (fun p : Metric.sphere (0 : Euc d) 1 × E ↦
      eeDirGaussian (p.1 : Euc d) ε (ι p.2)) := by
    have hfun : (fun p : Metric.sphere (0 : Euc d) 1 × E ↦
        eeDirGaussian (p.1 : Euc d) ε (ι p.2)) =
        fun p ↦ (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          Real.exp (-⟪ι p.2, (p.1 : Euc d)⟫_ℝ ^ 2 / 4) * ε ^ (-((d : ℝ) - 1)) *
          Real.exp ((⟪ι p.2, (p.1 : Euc d)⟫_ℝ ^ 2 - ‖ι p.2‖ ^ 2) / (4 * ε ^ 2)) := rfl
    rw [hfun]
    fun_prop
  have hmeas : AEStronglyMeasurable (fun p : Metric.sphere (0 : Euc d) 1 × E ↦
      w p.1 * eeDirGaussian (p.1 : Euc d) ε (ι p.2))
      ((MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)).prod volume) :=
    hw.1.comp_fst.mul hcont_g.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun p ↦ ?_)
  have hν : ‖(p.1 : Euc d)‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.2
  rw [norm_mul, Real.norm_of_nonneg (eeDirGaussian_pos _ hε _).le]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (eeDirGaussian_le_radial_gaussian hν hε (ι p.2)).trans_eq ?_
  rw [ι.norm_map]; dsimp [Cε]; congr 1; congr 1; ring

private lemma integrable_prod_eeDirGaussian2D_isom {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ι : E →ₗᵢ[ℝ] Euc 2) {γ : ℝ → ℝ}
    (hγ : IntervalIntegrable (eeInvCosine2D γ) volume 0 (2 * Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : ℝ × E ↦
        eeInvCosine2D γ p.1 * eeDirGaussian (WithLp.toLp 2 ![Real.cos p.1, Real.sin p.1]) ε (ι p.2))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume) := by
  have hint_γ : Integrable (eeInvCosine2D γ) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hγ
  let Cε : ℝ := (4 * Real.pi) ^ (-(2 : ℝ) / 2) * ε ^ (-((2 : ℝ) - 1))
  have hdom : Integrable (fun p : ℝ × E ↦
      ‖eeInvCosine2D γ p.1‖ * (Cε * Real.exp (-(4 * max 1 (ε ^ 2))⁻¹ * ‖p.2‖ ^ 2)))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume) :=
    hint_γ.norm.mul_prod ((integrable_exp_neg_mul_norm_sq (by positivity)).const_mul Cε)
  have hcont_g : Continuous (fun p : ℝ × E ↦
      eeDirGaussian (WithLp.toLp 2 ![Real.cos p.1, Real.sin p.1]) ε (ι p.2)) := by
    have hinner_eq : ∀ p : ℝ × E,
        ⟪ι p.2, WithLp.toLp 2 ![Real.cos p.1, Real.sin p.1]⟫_ℝ =
          (ι p.2) 0 * Real.cos p.1 + (ι p.2) 1 * Real.sin p.1 := by
      intro p
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [mul_comm]
    have hfun : (fun p : ℝ × E ↦
        eeDirGaussian (WithLp.toLp 2 ![Real.cos p.1, Real.sin p.1]) ε (ι p.2)) =
        fun p ↦ (4 * Real.pi) ^ (-(2 : ℝ) / 2) *
          Real.exp (-((ι p.2) 0 * Real.cos p.1 + (ι p.2) 1 * Real.sin p.1) ^ 2 / 4) *
          ε ^ (-((2 : ℝ) - 1)) *
          Real.exp ((((ι p.2) 0 * Real.cos p.1 + (ι p.2) 1 * Real.sin p.1) ^ 2 - ‖ι p.2‖ ^ 2) /
            (4 * ε ^ 2)) := by
      ext p; rw [eeDirGaussian_def, hinner_eq p]; rfl
    rw [hfun]
    have hc0 : Continuous (fun p : ℝ × E ↦ (ι p.2) 0) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp (ι.continuous.comp continuous_snd)
    have hc1 : Continuous (fun p : ℝ × E ↦ (ι p.2) 1) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp (ι.continuous.comp continuous_snd)
    fun_prop
  have hmeas : AEStronglyMeasurable (fun p : ℝ × E ↦
      eeInvCosine2D γ p.1 * eeDirGaussian (WithLp.toLp 2 ![Real.cos p.1, Real.sin p.1]) ε (ι p.2))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume) :=
    hint_γ.1.comp_fst.mul hcont_g.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (eeDirGaussian_pos _ hε _).le]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (eeDirGaussian_le_radial_gaussian (norm_toLp_cos_sin p.1) hε (ι p.2)).trans_eq ?_
  rw [ι.norm_map]; dsimp [Cε]; congr 1; congr 1; ring

/-- Integrability of `eeKernel w ε` on `ℝ^d` whenever `w` is `μHE[d - 1]`-integrable and `ε > 0`.
-/
theorem integrable_eeKernel {d : ℕ} {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hw : Integrable w (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (eeKernel w ε) volume := by
  have : IsFiniteMeasure (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1) :
      Measure (Metric.sphere (0 : Euc d) 1)) := isFiniteMeasure_euclideanHausdorffSphere d
  have hprod := integrable_prod_eeDirGaussian_isom (LinearIsometry.id : Euc d →ₗᵢ[ℝ] Euc d) hw hε
  have hint := hprod.integral_prod_right
  change Integrable (fun x : Euc d ↦ eeKernel w ε x) volume
  simpa only [eeKernel_def, LinearIsometry.id_apply] using hint.const_mul (Real.sqrt Real.pi)

/-- Integrability of `eeKernel2D γ ε` on `ℝ²` whenever `eeInvCosine2D γ` is interval integrable
on `[0, 2π]` and `ε > 0`. -/
theorem integrable_eeKernel2D {γ : ℝ → ℝ}
    (hγ : IntervalIntegrable (eeInvCosine2D γ) volume 0 (2 * Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (eeKernel2D γ ε) volume := by
  have hprod := integrable_prod_eeDirGaussian2D_isom (LinearIsometry.id : Euc 2 →ₗᵢ[ℝ] Euc 2) hγ hε
  have hint := hprod.integral_prod_right
  change Integrable (fun x : Euc 2 ↦ eeKernel2D γ ε x) volume
  have heq : (fun x : Euc 2 ↦ eeKernel2D γ ε x) =
      fun x ↦ Real.sqrt Real.pi * ∫ θ in Set.Ioc 0 (2 * Real.pi),
        eeInvCosine2D γ θ * eeDirGaussian (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) ε x := by
    ext x; rw [eeKernel2D_def, intervalIntegral.integral_of_le (by positivity)]
  rw [heq]
  exact hint.const_mul (Real.sqrt Real.pi)

/-- Exact hyperplane integral of `eeKernel w ε` over `n^⊥` (`1 ≤ d`, `‖n‖ = 1`, `ε > 0`). -/
theorem integral_hyperplane_eeKernel {d : ℕ} (hd : 1 ≤ d)
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hw : Integrable w (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ y : (ℝ ∙ n)ᗮ, eeKernel w ε (y : EuclideanSpace ℝ (Fin d)) =
      (1 / 2 : ℝ) * ∫ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        w ν * ((1 - ε ^ 2) * ⟪(ν : EuclideanSpace ℝ (Fin d)), n⟫_ℝ ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2)
          ∂MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1) := by
  have : IsFiniteMeasure (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1) :
      Measure (Metric.sphere (0 : Euc d) 1)) := isFiniteMeasure_euclideanHausdorffSphere d
  have hprod := integrable_prod_eeDirGaussian_isom (ℝ ∙ n)ᗮ.subtypeₗᵢ hw hε
  simp_rw [eeKernel_def, integral_const_mul]
  rw [← integral_integral_swap hprod]
  have hinner : ∀ ν : Metric.sphere (0 : Euc d) 1,
      (∫ y : (ℝ ∙ n)ᗮ, w ν * eeDirGaussian (ν : Euc d) ε (y : Euc d)) =
        w ν * ((2 * Real.sqrt Real.pi)⁻¹ *
          ((1 - ε ^ 2) * ⟪(ν : Euc d), n⟫_ℝ ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2)) := fun ν ↦ by
    have hν : ‖(ν : Euc d)‖ = 1 := mem_sphere_zero_iff_norm.mp ν.2
    rw [integral_const_mul, integral_hyperplane_eeDirGaussian hd hν hn hε]
  simp_rw [hinner]
  have hfac : ∀ ν : Metric.sphere (0 : Euc d) 1,
      w ν * ((2 * Real.sqrt Real.pi)⁻¹ *
          ((1 - ε ^ 2) * ⟪(ν : Euc d), n⟫_ℝ ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2)) =
        (2 * Real.sqrt Real.pi)⁻¹ *
          (w ν * ((1 - ε ^ 2) * ⟪(ν : Euc d), n⟫_ℝ ^ 2 + ε ^ 2) ^ (-(1 : ℝ) / 2)) :=
    fun ν ↦ by ring
  simp_rw [hfac, integral_const_mul]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [← mul_assoc]
  congr 1; field_simp [hsqrt_ne]

/-- Exact constant-factor relation between `(∫_{n^⊥} eeKernel w ε)⁻¹` and `eePaperMobility`. -/
theorem inv_integral_hyperplane_eeKernel_eq {d : ℕ} (hd : 1 ≤ d)
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hw : Integrable w (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    (∫ y : (ℝ ∙ n)ᗮ, eeKernel w ε (y : EuclideanSpace ℝ (Fin d)))⁻¹ =
      (2 / Real.sqrt Real.pi) * eePaperMobility w ε n := by
  rw [integral_hyperplane_eeKernel hd hw hn hε, eePaperMobility_def, mul_inv]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  norm_num; field_simp [hsqrt_ne]

/-- Exact constant-factor relation between the BMO normal-speed mobility
`(2 * ∫_{n^⊥} eeKernel w ε)⁻¹` and `eePaperMobility`. -/
theorem inv_two_mul_integral_hyperplane_eeKernel_eq {d : ℕ} (hd : 1 ≤ d)
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hw : Integrable w (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    (2 * ∫ y : (ℝ ∙ n)ᗮ, eeKernel w ε (y : EuclideanSpace ℝ (Fin d)))⁻¹ =
      (1 / Real.sqrt Real.pi) * eePaperMobility w ε n := by
  rw [integral_hyperplane_eeKernel hd hw hn hε, eePaperMobility_def, ← mul_assoc,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsqrt_ne]

/-- Exact hyperplane integral of `eeKernel2D γ ε` over `n^⊥` (`‖n‖ = 1`, `ε > 0`). -/
theorem integral_hyperplane_eeKernel2D {γ : ℝ → ℝ}
    (hγ : IntervalIntegrable (eeInvCosine2D γ) volume 0 (2 * Real.pi))
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∫ y : (ℝ ∙ n)ᗮ, eeKernel2D γ ε (y : EuclideanSpace ℝ (Fin 2)) =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        eeInvCosine2D γ θ *
          ((1 - ε ^ 2) * ⟪WithLp.toLp 2 ![Real.cos θ, Real.sin θ], n⟫_ℝ ^ 2 + ε ^ 2) ^
            (-(1 : ℝ) / 2) := by
  have hprod := integrable_prod_eeDirGaussian2D_isom (ℝ ∙ n)ᗮ.subtypeₗᵢ hγ hε
  have hee : ∀ y : (ℝ ∙ n)ᗮ,
      eeKernel2D γ ε (y : Euc 2) = Real.sqrt Real.pi * ∫ θ in Set.Ioc 0 (2 * Real.pi),
        eeInvCosine2D γ θ *
          eeDirGaussian (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) ε (y : Euc 2) := fun y ↦ by
    rw [eeKernel2D_def, intervalIntegral.integral_of_le (by positivity)]
  simp_rw [hee, integral_const_mul]
  rw [← integral_integral_swap hprod]
  have hinner : ∀ θ : ℝ,
      (∫ y : (ℝ ∙ n)ᗮ, eeInvCosine2D γ θ *
          eeDirGaussian (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) ε (y : Euc 2)) =
        eeInvCosine2D γ θ * ((2 * Real.sqrt Real.pi)⁻¹ *
          ((1 - ε ^ 2) * ⟪WithLp.toLp 2 ![Real.cos θ, Real.sin θ], n⟫_ℝ ^ 2 + ε ^ 2) ^
            (-(1 : ℝ) / 2)) := fun θ ↦ by
    rw [integral_const_mul,
      integral_hyperplane_eeDirGaussian (by norm_num) (norm_toLp_cos_sin θ) hn hε]
  simp_rw [hinner]
  have hfac : ∀ θ : ℝ,
      eeInvCosine2D γ θ * ((2 * Real.sqrt Real.pi)⁻¹ *
          ((1 - ε ^ 2) * ⟪WithLp.toLp 2 ![Real.cos θ, Real.sin θ], n⟫_ℝ ^ 2 + ε ^ 2) ^
            (-(1 : ℝ) / 2)) =
        (2 * Real.sqrt Real.pi)⁻¹ * (eeInvCosine2D γ θ *
          ((1 - ε ^ 2) * ⟪WithLp.toLp 2 ![Real.cos θ, Real.sin θ], n⟫_ℝ ^ 2 + ε ^ 2) ^
            (-(1 : ℝ) / 2)) := fun θ ↦ by ring
  simp_rw [hfac, integral_const_mul,
    ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * Real.pi)]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [← mul_assoc]; congr 1; field_simp [hsqrt_ne]

/-- Exact constant-factor relation between `(∫_{n^⊥} eeKernel2D γ ε)⁻¹` and
`eePaperMobility2D γ ε n`. -/
theorem inv_integral_hyperplane_eeKernel2D_eq {γ : ℝ → ℝ}
    (hγ : IntervalIntegrable (eeInvCosine2D γ) volume 0 (2 * Real.pi))
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    (∫ y : (ℝ ∙ n)ᗮ, eeKernel2D γ ε (y : EuclideanSpace ℝ (Fin 2)))⁻¹ =
      (2 / Real.sqrt Real.pi) * eePaperMobility2D γ ε n := by
  rw [integral_hyperplane_eeKernel2D hγ hn hε, eePaperMobility2D_def, mul_inv]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  norm_num; field_simp [hsqrt_ne]

/-- Exact constant-factor relation between `(2 * ∫_{n^⊥} eeKernel2D γ ε)⁻¹` and
`eePaperMobility2D γ ε n`. -/
theorem inv_two_mul_integral_hyperplane_eeKernel2D_eq {γ : ℝ → ℝ}
    (hγ : IntervalIntegrable (eeInvCosine2D γ) volume 0 (2 * Real.pi))
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    (2 * ∫ y : (ℝ ∙ n)ᗮ, eeKernel2D γ ε (y : EuclideanSpace ℝ (Fin 2)))⁻¹ =
      (1 / Real.sqrt Real.pi) * eePaperMobility2D γ ε n := by
  rw [integral_hyperplane_eeKernel2D hγ hn hε, eePaperMobility2D_def, ← mul_assoc,
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hsqrt_ne]

/-- Counterexample evaluation of `eePaperMobility2D` at `d = 2, γ ≡ 1, ε = 1`: it equals
`2 / √π`. -/
theorem eePaperMobility2D_const_one (n : EuclideanSpace ℝ (Fin 2)) :
    eePaperMobility2D (fun _ ↦ 1) 1 n = 2 / Real.sqrt Real.pi := by
  rw [eePaperMobility2D_def]
  simp only [one_pow, sub_self, zero_mul, zero_add, Real.one_rpow, mul_one, eeInvCosine2D_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne]
  rw [Real.sq_sqrt Real.pi_pos.le]; ring

/-- Counterexample evaluation of `(∫_{n^⊥} eeKernel2D (fun _ ↦ 1) 1)⁻¹` at `d = 2, γ ≡ 1, ε = 1`:
it equals `4 / π`. -/
theorem inv_integral_hyperplane_eeKernel2D_const_one {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) :
    (∫ y : (ℝ ∙ n)ᗮ, eeKernel2D (fun _ ↦ 1) 1 (y : EuclideanSpace ℝ (Fin 2)))⁻¹ =
      4 / Real.pi := by
  have hint : IntervalIntegrable (eeInvCosine2D (fun _ ↦ 1)) volume 0 (2 * Real.pi) := by
    rw [show eeInvCosine2D (fun _ ↦ 1) = fun _ ↦ 1 / 4 from funext (eeInvCosine2D_const 1)]
    exact continuous_const.intervalIntegrable _ _
  rw [inv_integral_hyperplane_eeKernel2D_eq hint hn one_pos, eePaperMobility2D_const_one]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [div_mul_div_comm, hsq]; norm_num

/-- Counterexample evaluation of `(2 * ∫_{n^⊥} eeKernel2D (fun _ ↦ 1) 1)⁻¹` at
`d = 2, γ ≡ 1, ε = 1`: it equals `2 / π`. -/
theorem inv_two_mul_integral_hyperplane_eeKernel2D_const_one {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) :
    (2 * ∫ y : (ℝ ∙ n)ᗮ, eeKernel2D (fun _ ↦ 1) 1 (y : EuclideanSpace ℝ (Fin 2)))⁻¹ =
      2 / Real.pi := by
  have hint : IntervalIntegrable (eeInvCosine2D (fun _ ↦ 1)) volume 0 (2 * Real.pi) := by
    rw [show eeInvCosine2D (fun _ ↦ 1) = fun _ ↦ 1 / 4 from funext (eeInvCosine2D_const 1)]
    exact continuous_const.intervalIntegrable _ _
  rw [inv_two_mul_integral_hyperplane_eeKernel2D_eq hint hn one_pos, eePaperMobility2D_const_one]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [div_mul_div_comm, hsq]; norm_num

/-- At `d = 2, γ ≡ 1, ε = 1`, the unnormalized hyperplane mobility `(∫_{n^⊥} K)⁻¹ = 4 / π`
disagrees with `eePaperMobility2D = 2 / √π`. -/
theorem inv_integral_hyperplane_eeKernel2D_ne_eePaperMobility2D {n : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) :
    (∫ y : (ℝ ∙ n)ᗮ, eeKernel2D (fun _ ↦ 1) 1 (y : EuclideanSpace ℝ (Fin 2)))⁻¹ ≠
      eePaperMobility2D (fun _ ↦ 1) 1 n := by
  rw [inv_integral_hyperplane_eeKernel2D_const_one hn, eePaperMobility2D_const_one]
  intro heq
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1 : 4 * Real.sqrt Real.pi = 2 * Real.pi := by
    rw [div_eq_div_iff hpi_ne hsqrt_ne] at heq; linarith
  have h2 : Real.sqrt Real.pi = Real.pi / 2 := by linarith
  have h3 : Real.pi = (Real.pi / 2) ^ 2 := by rw [← h2, Real.sq_sqrt Real.pi_pos.le]
  have h4 : Real.pi = 4 := by nlinarith [Real.pi_pos]
  linarith [Real.pi_lt_four]

/-- At `d = 2, γ ≡ 1, ε = 1`, the BMO normal-speed mobility `(2 * ∫_{n^⊥} K)⁻¹ = 2 / π` also
disagrees with `eePaperMobility2D = 2 / √π`. -/
theorem inv_two_mul_integral_hyperplane_eeKernel2D_ne_eePaperMobility2D
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    (2 * ∫ y : (ℝ ∙ n)ᗮ, eeKernel2D (fun _ ↦ 1) 1 (y : EuclideanSpace ℝ (Fin 2)))⁻¹ ≠
      eePaperMobility2D (fun _ ↦ 1) 1 n := by
  rw [inv_two_mul_integral_hyperplane_eeKernel2D_const_one hn, eePaperMobility2D_const_one]
  intro heq
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h1 : Real.sqrt Real.pi = Real.pi := by
    rw [div_eq_div_iff hpi_ne hsqrt_ne] at heq; linarith
  have h2 : Real.pi = Real.pi ^ 2 := by
    nth_rewrite 2 [← h1]
    exact (Real.sq_sqrt Real.pi_pos.le).symm
  have h3 : Real.pi = 1 := by nlinarith [Real.pi_pos]
  linarith [Real.pi_gt_three]

/-- General-`d` first directional moment limit for `eeKernel w ε` as `ε → 0⁺`. -/
theorem tendsto_firstMoment_eeKernel {d : ℕ}
    {w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hw : Integrable w (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))
    (n : EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun ε ↦ (1 / 2 : ℝ) * ∫ x, |⟪n, x⟫_ℝ| * eeKernel w ε x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ ν : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        w ν * |⟪(ν : EuclideanSpace ℝ (Fin d)), n⟫_ℝ|
          ∂MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1))) := by
  have : IsFiniteMeasure (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1) :
      Measure (Metric.sphere (0 : Euc d) 1)) := isFiniteMeasure_euclideanHausdorffSphere d
  obtain ⟨C, _, hC_bd⟩ := exists_bound_firstMoment_eeDirGaussian d
  let μS : Measure (Metric.sphere (0 : Euc d) 1) :=
    MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)
  have hprod_int : ∀ {ε : ℝ}, 0 < ε →
      Integrable (fun p : Metric.sphere (0 : Euc d) 1 × Euc d ↦
        w p.1 * (|⟪n, p.2⟫_ℝ| * eeDirGaussian (p.1 : Euc d) ε p.2)) (μS.prod volume) := by
    intro ε hε
    let Cε : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1))
    have hnorm_rad : Integrable (fun x : Euc d ↦
        ‖n‖ * (Cε * (‖x‖ * Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2)))))) volume :=
      ((integrable_norm_mul_exp_neg_div (E := Euc d) (by positivity)).const_mul Cε).const_mul ‖n‖
    have hdom : Integrable (fun p : Metric.sphere (0 : Euc d) 1 × Euc d ↦
        ‖w p.1‖ * (‖n‖ * (Cε * (‖p.2‖ * Real.exp (-‖p.2‖ ^ 2 / (4 * max 1 (ε ^ 2)))))))
        (μS.prod volume) := hw.norm.mul_prod hnorm_rad
    have hcont_g : Continuous (fun p : Metric.sphere (0 : Euc d) 1 × Euc d ↦
        |⟪n, p.2⟫_ℝ| * eeDirGaussian (p.1 : Euc d) ε p.2) := by
      have hfun : (fun p : Metric.sphere (0 : Euc d) 1 × Euc d ↦
          |⟪n, p.2⟫_ℝ| * eeDirGaussian (p.1 : Euc d) ε p.2) =
          fun p ↦ |⟪n, p.2⟫_ℝ| * ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
            Real.exp (-⟪p.2, (p.1 : Euc d)⟫_ℝ ^ 2 / 4) * ε ^ (-((d : ℝ) - 1)) *
            Real.exp ((⟪p.2, (p.1 : Euc d)⟫_ℝ ^ 2 - ‖p.2‖ ^ 2) / (4 * ε ^ 2))) := rfl
      rw [hfun]; fun_prop
    refine hdom.mono' (hw.1.comp_fst.mul hcont_g.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    have hν : ‖(p.1 : Euc d)‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.2
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (abs_nonneg _),
      Real.norm_of_nonneg (eeDirGaussian_pos _ hε _).le]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc |⟪n, p.2⟫_ℝ| * eeDirGaussian (p.1 : Euc d) ε p.2
        ≤ (‖n‖ * ‖p.2‖) * (Cε * Real.exp (-‖p.2‖ ^ 2 / (4 * max 1 (ε ^ 2)))) :=
          mul_le_mul (abs_real_inner_le_norm n p.2)
            (eeDirGaussian_le_radial_gaussian hν hε p.2)
            (eeDirGaussian_pos _ hε _).le (mul_nonneg (norm_nonneg n) (norm_nonneg p.2))
      _ = ‖n‖ * (Cε * (‖p.2‖ * Real.exp (-‖p.2‖ ^ 2 / (4 * max 1 (ε ^ 2))))) := by ring
  have hF_eq : ∀ {ε : ℝ}, 0 < ε →
      (1 / 2 : ℝ) * ∫ x : Euc d, |⟪n, x⟫_ℝ| * eeKernel w ε x =
        Real.sqrt Real.pi * ∫ ν : Metric.sphere (0 : Euc d) 1,
          w ν * ((1 / 2 : ℝ) * ∫ x : Euc d, |⟪n, x⟫_ℝ| * eeDirGaussian (ν : Euc d) ε x) ∂μS := by
    intro ε hε
    have hee_eq : ∀ x : Euc d, |⟪n, x⟫_ℝ| * eeKernel w ε x =
        Real.sqrt Real.pi * ∫ ν : Metric.sphere (0 : Euc d) 1,
          w ν * (|⟪n, x⟫_ℝ| * eeDirGaussian (ν : Euc d) ε x) ∂μS := fun x ↦ by
      rw [eeKernel_def, mul_left_comm, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun ν ↦ ?_); ring
    simp_rw [hee_eq, integral_const_mul]
    rw [← integral_integral_swap (hprod_int hε)]
    simp_rw [integral_const_mul]
    have hpull : (∫ ν : Metric.sphere (0 : Euc d) 1,
        w ν * (∫ x : Euc d, |⟪n, x⟫_ℝ| * eeDirGaussian (ν : Euc d) ε x) ∂μS) =
        2 * ∫ ν : Metric.sphere (0 : Euc d) 1,
          w ν * ((1 / 2 : ℝ) * ∫ x : Euc d, |⟪n, x⟫_ℝ| * eeDirGaussian (ν : Euc d) ε x) ∂μS := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ν ↦ ?_); ring
    rw [hpull]; ring
  let G : ℝ → Metric.sphere (0 : Euc d) 1 → ℝ := fun ε ν ↦
    Real.sqrt Real.pi * (w ν * ((1 / 2 : ℝ) * ∫ x : Euc d, |⟪n, x⟫_ℝ| *
      eeDirGaussian (ν : Euc d) ε x))
  let G₀ : Metric.sphere (0 : Euc d) 1 → ℝ := fun ν ↦ w ν * |⟪(ν : Euc d), n⟫_ℝ|
  have hG_tendsto : Tendsto (fun ε ↦ ∫ ν, G ε ν ∂μS) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ ν, G₀ ν ∂μS)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ν ↦ Real.sqrt Real.pi * (‖w ν‖ * (C * ‖n‖))) ?_ ?_
      ((hw.norm.mul_const _).const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hi := (hprod_int hε).integral_prod_left
      refine ((hi.const_mul (Real.sqrt Real.pi * (1 / 2 : ℝ))).congr
        (Eventually.of_forall fun ν ↦ ?_)).1
      dsimp only [G]; rw [integral_const_mul]; ring
    · filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
        self_mem_nhdsWithin] with ε hε
      filter_upwards with ν
      have hν : ‖(ν : Euc d)‖ = 1 := mem_sphere_zero_iff_norm.mp ν.2
      dsimp only [G]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hC_bd hν hε.2 hε.1.le) (norm_nonneg (w ν)))
        (Real.sqrt_nonneg _)
    · filter_upwards with ν
      have hν : ‖(ν : Euc d)‖ = 1 := mem_sphere_zero_iff_norm.mp ν.2
      have hlim := tendsto_firstMoment_eeDirGaussian hν n
      have hmul := (tendsto_const_nhds (x := Real.sqrt Real.pi)).mul
        ((tendsto_const_nhds (x := w ν)).mul hlim)
      have hval : Real.sqrt Real.pi * (w ν * ((Real.sqrt Real.pi)⁻¹ * |⟪n, (ν : Euc d)⟫_ℝ|)) =
          G₀ ν := by
        dsimp only [G₀]
        have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        rw [real_inner_comm]; field_simp [hsqrt_ne]
      exact hval ▸ hmul
  refine hG_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [G]
  rw [integral_const_mul, ← hF_eq hε]

/-- Planar 2D surface-tension recovery theorem for `eeKernel2D`: for `C²`, `π`-periodic `γ` and
normal direction `n(θ) = (cos θ, sin θ)`, `(1 / 2) ∫ |⟪n(θ), x⟫| eeKernel2D γ ε x dx → γ(θ)` as
`ε → 0⁺`. -/
theorem tendsto_firstMoment_eeKernel2D {γ : ℝ → ℝ} (hγc : ContDiff ℝ 2 γ)
    (hγp : Function.Periodic γ Real.pi) (θ₀ : ℝ) :
    Filter.Tendsto (fun ε ↦ (1 / 2 : ℝ) *
        ∫ x, |⟪WithLp.toLp 2 ![Real.cos θ₀, Real.sin θ₀], x⟫_ℝ| * eeKernel2D γ ε x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (γ θ₀)) := by
  let n : Euc 2 := WithLp.toLp 2 ![Real.cos θ₀, Real.sin θ₀]
  have hcont_inv : Continuous (eeInvCosine2D γ) := by
    have h1 := (hγc.deriv' : ContDiff ℝ 1 (deriv γ)).continuous_deriv (by norm_num)
    have h0 := hγc.continuous
    change Continuous (fun θ ↦
      (1 / 4 : ℝ) * (deriv (deriv γ) (θ + Real.pi / 2) + γ (θ + Real.pi / 2)))
    fun_prop
  have hγ_int : IntervalIntegrable (eeInvCosine2D γ) volume 0 (2 * Real.pi) :=
    hcont_inv.intervalIntegrable _ _
  have hint_γ : Integrable (eeInvCosine2D γ) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hγ_int
  obtain ⟨C, _, hC_bd⟩ := exists_bound_firstMoment_eeDirGaussian 2
  have hprod_int : ∀ {ε : ℝ}, 0 < ε →
      Integrable (fun p : ℝ × Euc 2 ↦ eeInvCosine2D γ p.1 *
        (|⟪n, p.2⟫_ℝ| * eeDirGaussian (WithLp.toLp 2 ![Real.cos p.1, Real.sin p.1]) ε p.2))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod volume) := by
    intro ε hε
    let Cε : ℝ := (4 * Real.pi) ^ (-(2 : ℝ) / 2) * ε ^ (-((2 : ℝ) - 1))
    have hnorm_rad : Integrable (fun x : Euc 2 ↦
        ‖n‖ * (Cε * (‖x‖ * Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2)))))) volume :=
      ((integrable_norm_mul_exp_neg_div (E := Euc 2) (by positivity)).const_mul Cε).const_mul ‖n‖
    have hdom := hint_γ.norm.mul_prod hnorm_rad
    have hcont_g : Continuous (fun p : ℝ × Euc 2 ↦
        |⟪n, p.2⟫_ℝ| * eeDirGaussian (WithLp.toLp 2 ![Real.cos p.1, Real.sin p.1]) ε p.2) := by
      have hinner_eq : ∀ p : ℝ × Euc 2,
          ⟪p.2, WithLp.toLp 2 ![Real.cos p.1, Real.sin p.1]⟫_ℝ =
            p.2 0 * Real.cos p.1 + p.2 1 * Real.sin p.1 := by
        intro p; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
      have hfun : (fun p : ℝ × Euc 2 ↦
          |⟪n, p.2⟫_ℝ| * eeDirGaussian (WithLp.toLp 2 ![Real.cos p.1, Real.sin p.1]) ε p.2) =
          fun p ↦ |⟪n, p.2⟫_ℝ| * ((4 * Real.pi) ^ (-(2 : ℝ) / 2) *
            Real.exp (-(p.2 0 * Real.cos p.1 + p.2 1 * Real.sin p.1) ^ 2 / 4) *
            ε ^ (-((2 : ℝ) - 1)) *
            Real.exp (((p.2 0 * Real.cos p.1 + p.2 1 * Real.sin p.1) ^ 2 - ‖p.2‖ ^ 2) /
              (4 * ε ^ 2))) := by
        ext p; rw [eeDirGaussian_def, hinner_eq p]; rfl
      rw [hfun]
      have hc0 : Continuous (fun p : ℝ × Euc 2 ↦ p.2 0) :=
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp continuous_snd
      have hc1 : Continuous (fun p : ℝ × Euc 2 ↦ p.2 1) :=
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp continuous_snd
      fun_prop
    refine hdom.mono' (hint_γ.1.comp_fst.mul hcont_g.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (abs_nonneg _),
      Real.norm_of_nonneg (eeDirGaussian_pos _ hε _).le]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc |⟪n, p.2⟫_ℝ| * eeDirGaussian (WithLp.toLp 2 ![Real.cos p.1, Real.sin p.1]) ε p.2
        ≤ (‖n‖ * ‖p.2‖) * (Cε * Real.exp (-‖p.2‖ ^ 2 / (4 * max 1 (ε ^ 2)))) :=
          mul_le_mul (abs_real_inner_le_norm n p.2)
            (eeDirGaussian_le_radial_gaussian (norm_toLp_cos_sin p.1) hε p.2)
            (eeDirGaussian_pos _ hε _).le (mul_nonneg (norm_nonneg n) (norm_nonneg p.2))
      _ = ‖n‖ * (Cε * (‖p.2‖ * Real.exp (-‖p.2‖ ^ 2 / (4 * max 1 (ε ^ 2))))) := by ring
  have hF_eq : ∀ {ε : ℝ}, 0 < ε →
      (1 / 2 : ℝ) * ∫ x : Euc 2, |⟪n, x⟫_ℝ| * eeKernel2D γ ε x =
        Real.sqrt Real.pi * ∫ θ in Set.Ioc 0 (2 * Real.pi),
          eeInvCosine2D γ θ * ((1 / 2 : ℝ) * ∫ x : Euc 2, |⟪n, x⟫_ℝ| *
            eeDirGaussian (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) ε x) := by
    intro ε hε
    have hee_eq : ∀ x : Euc 2, |⟪n, x⟫_ℝ| * eeKernel2D γ ε x =
        Real.sqrt Real.pi * ∫ θ in Set.Ioc 0 (2 * Real.pi),
          eeInvCosine2D γ θ * (|⟪n, x⟫_ℝ| *
            eeDirGaussian (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) ε x) := fun x ↦ by
      rw [eeKernel2D_def, intervalIntegral.integral_of_le (by positivity),
        mul_left_comm, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_); ring
    simp_rw [hee_eq, integral_const_mul]
    rw [← integral_integral_swap (hprod_int hε)]
    simp_rw [integral_const_mul]
    have hpull : (∫ θ in Set.Ioc 0 (2 * Real.pi), eeInvCosine2D γ θ *
        ∫ x : Euc 2, |⟪n, x⟫_ℝ| *
          eeDirGaussian (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) ε x) =
        2 * ∫ θ in Set.Ioc 0 (2 * Real.pi), eeInvCosine2D γ θ * ((1 / 2 : ℝ) *
          ∫ x : Euc 2, |⟪n, x⟫_ℝ| *
            eeDirGaussian (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) ε x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_); ring
    rw [hpull]; ring
  let G : ℝ → ℝ → ℝ := fun ε θ ↦ Real.sqrt Real.pi * (eeInvCosine2D γ θ * ((1 / 2 : ℝ) *
    ∫ x : Euc 2, |⟪n, x⟫_ℝ| * eeDirGaussian (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) ε x))
  let G₀ : ℝ → ℝ := fun θ ↦ eeInvCosine2D γ θ * |Real.cos (θ - θ₀)|
  have hlim_eq : ∫ θ in Set.Ioc 0 (2 * Real.pi), G₀ θ = γ θ₀ := by
    rw [← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * Real.pi)]
    exact eeInvCosine2D_cosine_transform hγc hγp θ₀
  rw [← hlim_eq]
  have hG_tendsto : Tendsto (fun ε ↦ ∫ θ in Set.Ioc 0 (2 * Real.pi), G ε θ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ θ in Set.Ioc 0 (2 * Real.pi), G₀ θ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun θ ↦ Real.sqrt Real.pi * (‖eeInvCosine2D γ θ‖ * (C * ‖n‖))) ?_ ?_
      ((hint_γ.norm.mul_const _).const_mul _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hi := (hprod_int hε).integral_prod_left
      refine ((hi.const_mul (Real.sqrt Real.pi * (1 / 2 : ℝ))).congr
        (Eventually.of_forall fun θ ↦ ?_)).1
      dsimp only [G]; rw [integral_const_mul]; ring
    · filter_upwards [inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))
        self_mem_nhdsWithin] with ε hε
      filter_upwards with θ
      dsimp only [G]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hC_bd (norm_toLp_cos_sin θ) hε.2 hε.1.le) (norm_nonneg (eeInvCosine2D γ θ)))
        (Real.sqrt_nonneg _)
    · filter_upwards with θ
      have hlim := tendsto_firstMoment_eeDirGaussian (norm_toLp_cos_sin θ) n
      have hmul := (tendsto_const_nhds (x := Real.sqrt Real.pi)).mul
        ((tendsto_const_nhds (x := eeInvCosine2D γ θ)).mul hlim)
      have hinner : ⟪n, WithLp.toLp 2 ![Real.cos θ, Real.sin θ]⟫_ℝ = Real.cos (θ - θ₀) := by
        dsimp [n]
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [Real.cos_sub]
      have hval : Real.sqrt Real.pi * (eeInvCosine2D γ θ *
          ((Real.sqrt Real.pi)⁻¹ * |⟪n, WithLp.toLp 2 ![Real.cos θ, Real.sin θ]⟫_ℝ|)) = G₀ θ := by
        dsimp only [G₀]
        have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        rw [hinner]; field_simp [hsqrt_ne]
      exact hval ▸ hmul
  refine hG_tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [G, n]
  rw [integral_const_mul, ← hF_eq hε]

end EE

end Papers.arxiv_2105_13171
