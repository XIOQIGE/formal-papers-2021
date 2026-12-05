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

public import PaperLib.Geometry.Convex.Zonoid.Basic
public import Papers.arxiv_2105_13171.BMO
public import Papers.arxiv_2105_13171.EEKernels
public import Papers.arxiv_2105_13171.Kernels
public import Papers.arxiv_2105_13171.Zonoid2D

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Converse of the Zonoid Barrier, Theorem 3.2 Equivalence, and Kernel Stability Corollaries

This module proves the converse half of Theorem 3.2, the full iff characterization, and the
unconditional Algorithm 1 stability corollaries for BBC and EE kernels in Sections 3.1–3.2 of
Siddharth Gavhale and Karel Svadlenka,
*Dewetting dynamics of anisotropic particles -- a level set numerical approach*
(`arXiv:2105.13171`):

- `fourierKernel_eeDirGaussian_pos`: the directional Gaussian `eeDirGaussian ν ε` has a strictly
  positive Fourier transform everywhere in `ℝ^d`.
- `theorem_3_2_zonoid_converse` and `theorem_3_2_zonoid_iff`: for every `1 ≤ d`, a convex body
  `W : ConvexBody (Euc[d])` is a zonoid iff every open Hausdorff neighborhood contains the Wulff
  body of a nonnegative admissible kernel (with `theorem_3_2_planar_symm_realizable` in 2D).
- `isAdmissibleKernel_bbcEllipticKernel`, `bbcEllipticKernel_bmo_stability`: Proposition 3.1
  energy monotonicity for the 2D elliptic BBC kernel.
- `fourierKernel_eeKernel_re_nonneg`, `isAdmissibleKernel_eeKernel`, `eeKernel_bmo_stability`:
  Fourier-domain nonnegativity and Proposition 3.1 energy monotonicity for EE kernels.

## Main declarations

- `Papers.«arxiv-2105.13171».fourierKernel_eeDirGaussian_pos`
- `Papers.«arxiv-2105.13171».theorem_3_2_zonoid_converse`
- `Papers.«arxiv-2105.13171».theorem_3_2_zonoid_iff`
- `Papers.«arxiv-2105.13171».theorem_3_2_planar_symm_realizable`
- `Papers.«arxiv-2105.13171».isAdmissibleKernel_bbcEllipticKernel`
- `Papers.«arxiv-2105.13171».bbcEllipticKernel_bmo_stability`
- `Papers.«arxiv-2105.13171».fourierKernel_eeKernel_re_nonneg`
- `Papers.«arxiv-2105.13171».isAdmissibleKernel_eeKernel`
- `Papers.«arxiv-2105.13171».eeKernel_bmo_stability`

## Source correspondence

- Sections 3.1–3.2 (Theorem 3.2, 2D zonoid realization, BBC and EE Fourier positivity and
  Algorithm 1 stability) of `arXiv:2105.13171`.

## Formalization notes

- None (`README.md#formalization-notes`).
-/

@[expose] public section

open Complex MeasureTheory Metric Set Real
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2105_13171

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-- Explicit Fourier positivity of the directional Gaussian `eeDirGaussian ν ε`:
for `‖ν‖ = 1` and `ε > 0`, `(fourierKernel (eeDirGaussian ν ε) ξ).re > 0` everywhere. -/
theorem fourierKernel_eeDirGaussian_pos {d : ℕ} {ν : Euc[d]} (hν : ‖ν‖ = 1) {ε : ℝ}
    (hε : 0 < ε) (ξ : Euc[d]) : 0 < (fourierKernel (eeDirGaussian ν ε) ξ).re := by
  let ν_perp : (ℝ ∙ ν)ᗮ := ((TauCeti.orthogonalLineEquiv ν hν).symm ξ).1
  let s : ℝ := inner ℝ ν ξ
  have hξ_decomp : ξ = (ν_perp : Euc[d]) + s • ν := by
    have h := (TauCeti.orthogonalLineEquiv ν hν).apply_symm_apply ξ
    rw [← Prod.eta (p := (TauCeti.orthogonalLineEquiv ν hν).symm ξ),
      TauCeti.orthogonalLineEquiv_apply, TauCeti.orthogonalLineEquiv_symm_snd] at h
    exact h.symm
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv ν hν
  rw [fourierKernel_def, Real.fourier_eq, ← hmp.integral_comp
    (TauCeti.orthogonalLineEquiv ν hν).toHomeomorph.measurableEmbedding]
  have hd1 : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have hzero : ν = 0 := Subsingleton.elim ν 0
    simp [hzero] at hν
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  have hfr : Module.finrank ℝ (ℝ ∙ ν)ᗮ = d - 1 := finrank_orth_unit hν
  have hslice (p : (ℝ ∙ ν)ᗮ × ℝ) :
      Real.fourierChar (-inner ℝ (TauCeti.orthogonalLineEquiv ν hν p) ξ) •
          ((eeDirGaussian ν ε (TauCeti.orthogonalLineEquiv ν hν p) : ℝ) : ℂ) =
        (Real.fourierChar (-inner ℝ p.1 ν_perp) •
          (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
            Real.exp (-‖p.1‖ ^ 2 / (4 * ε ^ 2)) : ℝ) : ℂ)) *
        (Real.fourierChar (-(p.2 * s)) •
          (((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-p.2 ^ 2 / 4) : ℝ) : ℂ)) := by
    have hp_eq : TauCeti.orthogonalLineEquiv ν hν p = (p.1 : Euc[d]) + p.2 • ν := by
      rw [← Prod.eta (p := p), TauCeti.orthogonalLineEquiv_apply]
    have hp_inner : inner ℝ ((p.1 : Euc[d]) + p.2 • ν) ξ = inner ℝ p.1 ν_perp + p.2 * s := by
      have h1 : inner ℝ (p.1 : Euc[d]) ν = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.1.2
      have h2 : inner ℝ ν (ν_perp : Euc[d]) = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp ν_perp.2
      rw [hξ_decomp, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hν, h1, h2]
      dsimp [s]
      rw [hξ_decomp, inner_add_right, real_inner_smul_right, h2, real_inner_self_eq_norm_sq, hν]
      simp only [mul_zero, add_zero, one_pow, mul_one, zero_add]
    have hpow : (4 * Real.pi) ^ (-(d : ℝ) / 2) =
        (4 * Real.pi) ^ (-(1 : ℝ) / 2) * (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) := by
      rw [← Real.rpow_add (by positivity), hcast]; congr 1; ring
    have hinner_p : inner ℝ ((p.1 : Euc[d]) + p.2 • ν) ν = p.2 := by
      rw [real_inner_comm, TauCeti.inner_add_smul ν hν p.1 p.2]
    have hnorm_p : ‖(p.1 : Euc[d]) + p.2 • ν‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 :=
      TauCeti.norm_add_smul_sq ν hν p.1 p.2
    rw [hp_eq, hp_inner, eeDirGaussian_def, hinner_p, hnorm_p, hpow]
    have hsub : p.2 ^ 2 - (‖p.1‖ ^ 2 + p.2 ^ 2) = -‖p.1‖ ^ 2 := by ring
    rw [hsub, Circle.smul_def, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, Real.fourierChar_apply, Real.fourierChar_apply, Real.fourierChar_apply]
    push_cast
    have hexp_eq :
        (2 * ↑Real.pi * (-(↑(inner ℝ p.1 ν_perp) + ↑p.2 * ↑s)) * Complex.I : ℂ) =
          2 * ↑Real.pi * (-↑(inner ℝ p.1 ν_perp)) * Complex.I +
            2 * ↑Real.pi * (-(↑p.2 * ↑s)) * Complex.I := by
      ring
    rw [hexp_eq, Complex.exp_add]
    ring
  simp_rw [hslice]
  rw [integral_prod_mul
    (f := fun y : (ℝ ∙ ν)ᗮ ↦ Real.fourierChar (-inner ℝ y ν_perp) •
      (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
        Real.exp (-‖y‖ ^ 2 / (4 * ε ^ 2)) : ℝ) : ℂ))
    (g := fun t : ℝ ↦ Real.fourierChar (-(t * s)) •
      (((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4) : ℝ) : ℂ))]
  have hf_val : (∫ y : (ℝ ∙ ν)ᗮ, Real.fourierChar (-inner ℝ y ν_perp) •
      (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
        Real.exp (-‖y‖ ^ 2 / (4 * ε ^ 2)) : ℝ) : ℂ)) =
      (Real.exp (-4 * Real.pi ^ 2 * ε ^ 2 * ‖ν_perp‖ ^ 2) : ℂ) := by
    have hfg := fourier_gaussian_innerProductSpace (V := (ℝ ∙ ν)ᗮ)
      (b := ((4 * ε ^ 2)⁻¹ : ℂ)) (by
        have heq : (((4 * ε ^ 2)⁻¹ : ℂ)) = (((4 * ε ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [heq, Complex.ofReal_re]; positivity) ν_perp
    rw [Real.fourier_eq] at hfg
    have hfn : ∀ y : (ℝ ∙ ν)ᗮ,
        Real.fourierChar (-inner ℝ y ν_perp) •
          (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) *
            Real.exp (-‖y‖ ^ 2 / (4 * ε ^ 2)) : ℝ) : ℂ) =
        (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ y ν_perp) •
            Complex.exp (-((4 * ε ^ 2)⁻¹ : ℂ) * (‖y‖ : ℂ) ^ 2)) := fun y ↦ by
      rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_exp]
      have harg : ((-‖y‖ ^ 2 / (4 * ε ^ 2) : ℝ) : ℂ) = -((4 * ε ^ 2)⁻¹ : ℂ) * (‖y‖ : ℂ) ^ 2 := by
        push_cast; ring
      rw [harg]; ring
    simp_rw [hfn, integral_const_mul]
    rw [hfg, hfr]
    have hbase : (Real.pi : ℂ) / ((4 * ε ^ 2)⁻¹ : ℂ) = ((4 * Real.pi * ε ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp
    have hc1 : (((4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) : ℝ) : ℂ) =
        ((4 * Real.pi * ε ^ 2 : ℝ) : ℂ) ^ (-(((d - 1 : ℕ) : ℂ) / 2)) := by
      have hr : (4 * Real.pi) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * ε ^ (-((d : ℝ) - 1)) =
          (4 * Real.pi * ε ^ 2) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) := by
        rw [show -((d : ℝ) - 1) = (2 : ℝ) * (-(((d - 1 : ℕ) : ℝ) / 2)) by rw [hcast]; ring,
          Real.rpow_mul hε.le, Real.rpow_two, ← Real.mul_rpow (by positivity) (by positivity)]
      rw [hr, Complex.ofReal_cpow (by positivity)]
      congr 1; push_cast; ring
    have hc2 : ((Real.pi : ℂ) / ((4 * ε ^ 2)⁻¹ : ℂ)) ^ (((d - 1 : ℕ) : ℂ) / 2) =
        ((4 * Real.pi * ε ^ 2 : ℝ) : ℂ) ^ (((d - 1 : ℕ) : ℂ) / 2) := by
      rw [hbase]
    rw [hc1, hc2, ← mul_assoc,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by positivity)),
      neg_add_cancel, Complex.cpow_zero, one_mul, Complex.ofReal_exp]
    congr 1
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    push_cast; field_simp [hεc]
  have hg_val : (∫ t : ℝ, Real.fourierChar (-(t * s)) •
      (((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4) : ℝ) : ℂ)) =
      (Real.exp (-4 * Real.pi ^ 2 * s ^ 2) : ℂ) := by
    have hfg := fourier_gaussian_innerProductSpace (V := ℝ) (b := (1 / 4 : ℂ)) (by norm_num) s
    rw [Real.fourier_eq] at hfg
    have hfn : ∀ t : ℝ, Real.fourierChar (-(t * s)) •
          (((4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-t ^ 2 / 4) : ℝ) : ℂ) =
        (((4 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
          (Real.fourierChar (-inner ℝ t s) • Complex.exp (-(1 / 4 : ℂ) * (‖t‖ : ℂ) ^ 2)) :=
      fun t ↦ by
        rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul,
          Complex.ofReal_exp]
        have hin : inner ℝ t s = t * s := by simp [mul_comm]
        have harg : ((-t ^ 2 / 4 : ℝ) : ℂ) = -(1 / 4 : ℂ) * (‖t‖ : ℂ) ^ 2 := by
          rw [Real.norm_eq_abs]
          have hsq : ((|t| : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
            rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
          rw [hsq]; push_cast; ring
        rw [hin, harg]; ring
    simp_rw [hfn, integral_const_mul]
    rw [hfg, Module.finrank_self]
    have hbase : (Real.pi : ℂ) / (1 / 4 : ℂ) = ((4 * Real.pi : ℝ) : ℂ) := by
      push_cast; field_simp
    have hc1 : (((4 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
        ((4 * Real.pi : ℝ) : ℂ) ^ (-((1 : ℂ) / 2)) := by
      rw [Complex.ofReal_cpow (by positivity)]
      congr 1; push_cast; ring
    rw [hc1, hbase, ← mul_assoc,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by positivity)),
      show -((1 : ℂ) / 2) + (1 : ℕ) / 2 = 0 by norm_num, Complex.cpow_zero, one_mul,
      Complex.ofReal_exp]
    congr 1
    rw [Real.norm_eq_abs]
    have hsq : ((|s| : ℝ) : ℂ) ^ 2 = (s : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    rw [hsq]; push_cast; ring
  rw [hf_val, hg_val, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

private lemma integrable_norm_mul_eeDirGaussian {d : ℕ} {ν : Euc[d]} (hν : ‖ν‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : Euc[d] ↦ ‖y‖ * eeDirGaussian ν ε y) volume := by
  let Cε : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1))
  have hdom : Integrable (fun y : Euc[d] ↦
      Cε * (‖y‖ * Real.exp (-‖y‖ ^ 2 / (4 * max 1 (ε ^ 2))))) :=
    (integrable_norm_mul_exp_neg_div (E := Euc[d]) (by positivity)).const_mul Cε
  have hmeas : AEStronglyMeasurable (fun y : Euc[d] ↦ ‖y‖ * eeDirGaussian ν ε y) volume :=
    continuous_norm.aestronglyMeasurable.mul (integrable_eeDirGaussian hν hε).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg y) (eeDirGaussian_pos ν hε y).le)]
  calc ‖y‖ * eeDirGaussian ν ε y
      ≤ ‖y‖ * (Cε * Real.exp (-‖y‖ ^ 2 / (4 * max 1 (ε ^ 2)))) :=
        mul_le_mul_of_nonneg_left (eeDirGaussian_le_radial_gaussian hν hε y) (norm_nonneg y)
    _ = Cε * (‖y‖ * Real.exp (-‖y‖ ^ 2 / (4 * max 1 (ε ^ 2)))) := by ring

private lemma isAdmissibleKernel_kernelRescale {d : ℕ} {K : Euc[d] → ℝ}
    (hK_int : Integrable K volume) (hK_mom : Integrable (fun y : Euc[d] ↦ ‖y‖ * |K y|) volume)
    (hK_even : ∀ x, K (-x) = K x) (hK_one : ∫ x : Euc[d], K x = 1)
    {R : ℝ} (hR_pos : 0 < R) : IsAdmissibleKernel d (kernelRescale d K (R ^ 2)) := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR_pos
  refine ⟨integrable_kernelRescale hK_int hR2, ?_, kernelRescale_neg hK_even (R ^ 2), ?_⟩
  · have heq : (fun y : Euc[d] ↦ ‖y‖ * |kernelRescale d K (R ^ 2) y|) =
        fun y ↦ R * (R ^ 2) ^ (-(d : ℝ) / 2) * (‖R⁻¹ • y‖ * |K (R⁻¹ • y)|) := by
      ext y
      have hKf : kernelRescale d K (R ^ 2) y = (R ^ 2) ^ (-(d : ℝ) / 2) * K (R⁻¹ • y) := by
        simp [kernelRescale_def, Real.sqrt_sq hR_pos.le]
      rw [hKf, abs_mul, abs_of_nonneg (Real.rpow_nonneg hR2.le _), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      field_simp [hR_pos.ne']
    rw [heq]
    exact ((integrable_comp_smul_iff (μ := volume)
      (fun y : Euc[d] ↦ ‖y‖ * |K y|) (inv_ne_zero hR_pos.ne')).mpr hK_mom).const_mul _
  · rw [integral_kernelRescale _ hR2, hK_one]

/-- **Converse of the Elsey–Esedoglu Zonoid Characterization** (`Theorem 3.2`):
For every dimension `1 ≤ d`, every zonoid `Z : ConvexBody (Euc[d])`, and every `ε > 0`, there
exists a smooth, strictly positive (`0 < K x`), Fourier-positive (`0 < (fourierKernel K ξ).re`),
admissible convolution kernel `K` whose induced Wulff body `Z_K` lies in `Metric.ball Z ε`. -/
theorem theorem_3_2_zonoid_converse {d : ℕ} (hd : 1 ≤ d) {Z : ConvexBody (Euc[d])}
    (hZ : Z.IsZonoid) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Euc[d] → ℝ) (Z_K : ConvexBody (Euc[d])),
      IsAdmissibleKernel d K ∧ (∀ x, 0 < K x) ∧
      (∀ ξ : Euc[d], 0 < (fourierKernel K ξ).re) ∧
      (∀ u : Euc[d], Z_K.innerSupportFun u = kernelSurfaceTension K u) ∧
      Z_K ∈ Metric.ball Z ε := by
  rw [ConvexBody.isZonoid_iff, Metric.mem_closure_iff] at hZ
  obtain ⟨_, ⟨N, v, rfl⟩, hPZ⟩ := hZ (ε / 2) (by linarith)
  let P : ConvexBody (Euc[d]) := ConvexBody.symmZonotope Finset.univ v
  let s : Finset (Fin N) := Finset.univ.filter (fun j ↦ v j ≠ 0)
  have hP_eq : P = ConvexBody.symmZonotope s v := by
    refine ConvexBody.eq_iff_supportFun_eq.mpr (funext fun f ↦ ?_)
    have h1 := (P.innerSupportFun_eq_supportFun_toDual
      ((InnerProductSpace.toDual ℝ (Euc[d])).symm f)).symm
    have h2 := ((ConvexBody.symmZonotope s v).innerSupportFun_eq_supportFun_toDual
      ((InnerProductSpace.toDual ℝ (Euc[d])).symm f)).symm
    simp only [LinearIsometryEquiv.apply_symm_apply] at h1 h2
    rw [h1, h2, show P = ConvexBody.symmZonotope Finset.univ v from rfl,
      ConvexBody.innerSupportFun_symmZonotope,
      ConvexBody.innerSupportFun_symmZonotope, ← Finset.sum_filter_add_sum_filter_not
      Finset.univ (fun j ↦ v j ≠ 0)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ v j ≠ 0),
        |inner ℝ (v j) ((InnerProductSpace.toDual ℝ (Euc[d])).symm f)| = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [not_not.mp (Finset.mem_filter.mp hj).2]
    rw [hzero, add_zero]
  by_cases hs : s.Nonempty
  · let M : ℝ := ∑ j ∈ s, ‖v j‖
    have hM_pos : 0 < M := Finset.sum_pos (fun j hj ↦
      norm_pos_iff.mpr (Finset.mem_filter.mp hj).2) hs
    let R : ℝ := Real.sqrt Real.pi * M
    have hR_pos : 0 < R := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hM_pos
    let unitV : Fin N → Euc[d] := fun j ↦ ‖v j‖⁻¹ • v j
    have hunitV : ∀ j ∈ s, ‖unitV j‖ = 1 := fun j hj ↦ by
      have hvn : 0 < ‖v j‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hj).2
      dsimp [unitV]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
    let Kbase : ℝ → Euc[d] → ℝ := fun δ x ↦
      M⁻¹ * ∑ j ∈ s, ‖v j‖ * eeDirGaussian (unitV j) δ x
    let Kfam : ℝ → Euc[d] → ℝ := fun δ ↦ kernelRescale d (Kbase δ) (R ^ 2)
    have hKbase_pos : ∀ {δ : ℝ}, 0 < δ → ∀ x, 0 < Kbase δ x := fun {δ} hδ x ↦
      mul_pos (inv_pos.mpr hM_pos) (Finset.sum_pos (fun j hj ↦
        mul_pos (norm_pos_iff.mpr (Finset.mem_filter.mp hj).2) (eeDirGaussian_pos _ hδ x)) hs)
    have hKbase_int : ∀ {δ : ℝ}, 0 < δ → Integrable (Kbase δ) volume := fun {δ} hδ ↦
      (integrable_finsetSum s fun j hj ↦
        (integrable_eeDirGaussian (hunitV j hj) hδ).const_mul _).const_mul _
    have hKbase_int_eq : ∀ {δ : ℝ}, 0 < δ → ∫ x : Euc[d], Kbase δ x = 1 := fun {δ} hδ ↦ by
      simp only [Kbase, integral_const_mul]
      rw [integral_finsetSum s fun j hj ↦
        (integrable_eeDirGaussian (hunitV j hj) hδ).const_mul _]
      have hsum : ∑ j ∈ s, ∫ x : Euc[d], ‖v j‖ * eeDirGaussian (unitV j) δ x = M := by
        calc ∑ j ∈ s, ∫ x : Euc[d], ‖v j‖ * eeDirGaussian (unitV j) δ x
            = ∑ j ∈ s, ‖v j‖ * ∫ x : Euc[d], eeDirGaussian (unitV j) δ x := by
              congr 1 with j; exact integral_const_mul _ _
          _ = ∑ j ∈ s, ‖v j‖ * 1 := Finset.sum_congr rfl fun j hj ↦ by
              rw [integral_eeDirGaussian_eq_one (hunitV j hj) hδ]
          _ = M := by simp [M]
      rw [hsum, inv_mul_cancel₀ hM_pos.ne']
    have hKbase_mom : ∀ {δ : ℝ}, 0 < δ →
        Integrable (fun y : Euc[d] ↦ ‖y‖ * |Kbase δ y|) volume := fun {δ} hδ ↦ by
      have heq : (fun y : Euc[d] ↦ ‖y‖ * |Kbase δ y|) =
          fun y ↦ M⁻¹ * ∑ j ∈ s, ‖v j‖ * (‖y‖ * eeDirGaussian (unitV j) δ y) := by
        ext y; rw [abs_of_pos (hKbase_pos hδ y)]; simp only [Kbase, Finset.mul_sum]; ring_nf
      rw [heq]
      exact (integrable_finsetSum s fun j hj ↦
        (integrable_norm_mul_eeDirGaussian (hunitV j hj) hδ).const_mul _).const_mul _
    have hKfam_adm : ∀ {δ : ℝ}, 0 < δ → IsAdmissibleKernel d (Kfam δ) := fun {δ} hδ ↦
      isAdmissibleKernel_kernelRescale (hKbase_int hδ) (hKbase_mom hδ)
        (fun x ↦ by simp only [Kbase, eeDirGaussian_neg]) (hKbase_int_eq hδ) hR_pos
    have hKfam_ft_pos : ∀ {δ : ℝ}, 0 < δ →
        ∀ ξ : Euc[d], 0 < (fourierKernel (Kfam δ) ξ).re := fun {δ} hδ ξ ↦ by
      rw [fourierKernel_kernelRescale (Kbase δ) (sq_pos_of_pos hR_pos) ξ]
      let ζ := Real.sqrt (R ^ 2) • ξ
      have hft_sum : fourierKernel (Kbase δ) ζ =
          ((M⁻¹ : ℝ) : ℂ) * ∑ j ∈ s, ((‖v j‖ : ℝ) : ℂ) *
            fourierKernel (eeDirGaussian (unitV j) δ) ζ := by
        simp only [fourierKernel_def, Kbase, Real.fourier_eq]
        have hfn : (fun x : Euc[d] ↦ Real.fourierChar (-inner ℝ x ζ) •
            ((M⁻¹ * ∑ j ∈ s, ‖v j‖ * eeDirGaussian (unitV j) δ x : ℝ) : ℂ)) =
            fun x ↦ ((M⁻¹ : ℝ) : ℂ) * ∑ j ∈ s, ((‖v j‖ : ℝ) : ℂ) *
              (Real.fourierChar (-inner ℝ x ζ) • ((eeDirGaussian (unitV j) δ x : ℝ) : ℂ)) := by
          ext x
          simp_rw [Circle.smul_def, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum,
            Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; push_cast; ring
        rw [hfn, integral_const_mul, integral_finsetSum]
        · congr 1; apply Finset.sum_congr rfl; intro j _; rw [integral_const_mul]
        · intro j hj
          have hi : Integrable (fun x : Euc[d] ↦ Real.fourierChar (-inner ℝ x ζ) •
              ((eeDirGaussian (unitV j) δ x : ℝ) : ℂ)) := by
            have hchar : Continuous (fun x : Euc[d] ↦ (Real.fourierChar (-inner ℝ x ζ) : ℂ)) := by
              have heq : (fun x : Euc[d] ↦ (Real.fourierChar (-inner ℝ x ζ) : ℂ)) = fun x ↦
                  Complex.exp (2 * Real.pi * (-inner ℝ x ζ : ℝ) * Complex.I) := by
                ext x; rw [Real.fourierChar_apply]; push_cast; rfl
              rw [heq]; fun_prop
            have hmeas : AEStronglyMeasurable (fun x : Euc[d] ↦
                Real.fourierChar (-inner ℝ x ζ) •
                  ((eeDirGaussian (unitV j) δ x : ℝ) : ℂ)) volume := by
              simp_rw [Circle.smul_def, smul_eq_mul]
              exact hchar.aestronglyMeasurable.mul
                (Complex.continuous_ofReal.comp_aestronglyMeasurable
                  (integrable_eeDirGaussian (hunitV j hj) hδ).aestronglyMeasurable)
            exact (integrable_eeDirGaussian (hunitV j hj) hδ).mono' hmeas
              (Filter.Eventually.of_forall fun x ↦ by
                simp [Circle.smul_def, Complex.norm_real,
                  Real.norm_of_nonneg (eeDirGaussian_pos _ hδ x).le])
          exact hi.const_mul _
      rw [hft_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      refine mul_pos (inv_pos.mpr hM_pos) (Finset.sum_pos (fun j hj ↦ ?_) hs)
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (norm_pos_iff.mpr (Finset.mem_filter.mp hj).2)
        (fourierKernel_eeDirGaussian_pos (hunitV j hj) hδ ζ)
    have hsurf_eq : ∀ {δ : ℝ}, 0 < δ → ∀ u : Euc[d],
        kernelSurfaceTension (Kfam δ) u =
          Real.sqrt Real.pi * ∑ j ∈ s, ‖v j‖ *
            ((1 / 2 : ℝ) * ∫ x : Euc[d], |inner ℝ u x| * eeDirGaussian (unitV j) δ x) := by
      intro δ hδ u
      rw [kernelSurfaceTension_def]
      have hsc := Measure.integral_comp_smul volume
        (fun x : Euc[d] ↦ |inner ℝ u (R • x)| * Kbase δ x) R⁻¹
      have heq_fn : (fun y : Euc[d] ↦ |inner ℝ u y| * Kfam δ y) =
          fun y ↦ ((R ^ 2) ^ (-(d : ℝ) / 2)) *
            (|inner ℝ u (R • (R⁻¹ • y))| * Kbase δ (R⁻¹ • y)) := by
        ext y
        have hR : R • (R⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
        simp only [Kfam, kernelRescale_def, Real.sqrt_sq hR_pos.le, hR]; ring
      rw [heq_fn, integral_const_mul, hsc, smul_eq_mul, finrank_euclideanSpace_fin, abs_inv,
        abs_of_pos (pow_pos (inv_pos.mpr hR_pos) _), inv_pow, inv_inv]
      have hpow : (R ^ 2) ^ (-(d : ℝ) / 2) * R ^ d = 1 := by
        rw [← Real.rpow_natCast R d, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le,
          ← Real.rpow_add hR_pos, show ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) + (d : ℝ) = 0 by
            push_cast; ring,
          Real.rpow_zero]
      have hhalf_eq : (1 / 2 : ℝ) * ((R ^ 2) ^ (-(d : ℝ) / 2) *
            (R ^ d * ∫ x : Euc[d], |inner ℝ u (R • x)| * Kbase δ x)) =
          (1 / 2 : ℝ) * ∫ x : Euc[d], |inner ℝ u (R • x)| * Kbase δ x := by
        calc (1 / 2 : ℝ) * ((R ^ 2) ^ (-(d : ℝ) / 2) *
              (R ^ d * ∫ x : Euc[d], |inner ℝ u (R • x)| * Kbase δ x))
            = (1 / 2 : ℝ) * (((R ^ 2) ^ (-(d : ℝ) / 2) * R ^ d) *
                ∫ x : Euc[d], |inner ℝ u (R • x)| * Kbase δ x) := by ring
          _ = (1 / 2 : ℝ) * (1 * ∫ x : Euc[d], |inner ℝ u (R • x)| * Kbase δ x) := by
              rw [hpow]
          _ = (1 / 2 : ℝ) * ∫ x : Euc[d], |inner ℝ u (R • x)| * Kbase δ x := by rw [one_mul]
      rw [hhalf_eq]
      have hpull : (fun x : Euc[d] ↦ |inner ℝ u (R • x)| * Kbase δ x) =
          fun x ↦ (R / M) * ∑ j ∈ s, ‖v j‖ * (|inner ℝ u x| * eeDirGaussian (unitV j) δ x) := by
        ext x
        rw [real_inner_smul_right, abs_mul, abs_of_pos hR_pos]
        dsimp [Kbase]; simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hpull, integral_const_mul, integral_finsetSum]
      · have hconst_sum : ∑ j ∈ s, ∫ x : Euc[d], ‖v j‖ * (|inner ℝ u x| *
            eeDirGaussian (unitV j) δ x) =
            2 * ∑ j ∈ s, ‖v j‖ * ((1 / 2 : ℝ) *
              ∫ x : Euc[d], |inner ℝ u x| * eeDirGaussian (unitV j) δ x) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
          rw [integral_const_mul]; ring
        rw [hconst_sum]
        have hRM : R / M = Real.sqrt Real.pi := by dsimp [R]; field_simp [hM_pos.ne']
        rw [← mul_assoc, ← mul_assoc, hRM]; ring
      · intro j hj
        have hmeas_inner : AEStronglyMeasurable
            (fun x : Euc[d] ↦ |inner ℝ u x| * eeDirGaussian (unitV j) δ x) volume :=
          (continuous_const.inner continuous_id).abs.aestronglyMeasurable.mul
            (integrable_eeDirGaussian (hunitV j hj) hδ).aestronglyMeasurable
        refine ((integrable_norm_mul_eeDirGaussian (hunitV j hj) hδ).const_mul (‖u‖ * ‖v j‖)).mono'
          (hmeas_inner.const_mul _) (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (mul_nonneg (abs_nonneg _) (eeDirGaussian_pos _ hδ x).le))]
        have hcs := abs_real_inner_le_norm u x
        calc ‖v j‖ * (|inner ℝ u x| * eeDirGaussian (unitV j) δ x)
            ≤ ‖v j‖ * ((‖u‖ * ‖x‖) * eeDirGaussian (unitV j) δ x) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcs
                (eeDirGaussian_pos _ hδ x).le) (norm_nonneg _)
          _ = ‖u‖ * ‖v j‖ * (‖x‖ * eeDirGaussian (unitV j) δ x) := by ring
    obtain ⟨C0, hC0_nn, hC0⟩ := exists_bound_firstMoment_eeDirGaussian d
    let L : ℝ := Real.sqrt Real.pi * C0 * M + M
    have hL_pos : 0 < L := by positivity
    let η : ℝ := ε / (6 * L)
    have hη_pos : 0 < η := by positivity
    obtain ⟨T, hT_cov⟩ := (isCompact_closedBall (0 : Euc[d]) 1).elim_finite_subcover
      (fun u : Euc[d] ↦ Metric.ball u η) (fun _ ↦ isOpen_ball)
      (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self hη_pos⟩)
    have hsum_lim : ∀ u ∈ T, Filter.Tendsto
        (fun δ ↦ Real.sqrt Real.pi * ∑ j ∈ s, ‖v j‖ *
          ((1 / 2 : ℝ) * ∫ x : Euc[d], |inner ℝ u x| * eeDirGaussian (unitV j) δ x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ j ∈ s, |inner ℝ (v j) u|)) := fun u _ ↦ by
      have hsum_eq : Real.sqrt Real.pi * ∑ j ∈ s, ‖v j‖ *
            ((Real.sqrt Real.pi)⁻¹ * |inner ℝ u (unitV j)|) =
          ∑ j ∈ s, |inner ℝ (v j) u| := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
        have hvn : ‖v j‖ ≠ 0 := (norm_pos_iff.mpr (Finset.mem_filter.mp hj).2).ne'
        have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        dsimp [unitV]
        rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr
          (Finset.mem_filter.mp hj).2)), real_inner_comm]
        field_simp [hvn, hsq]
      rw [← hsum_eq]
      exact tendsto_const_nhds.mul (tendsto_finsetSum s fun j hj ↦
        tendsto_const_nhds.mul (tendsto_firstMoment_eeDirGaussian (hunitV j hj) u))
    have hev_T : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ u ∈ T, |(Real.sqrt Real.pi * ∑ j ∈ s, ‖v j‖ *
            ((1 / 2 : ℝ) * ∫ x : Euc[d], |inner ℝ u x| * eeDirGaussian (unitV j) δ x)) -
          (∑ j ∈ s, |inner ℝ (v j) u|)| < ε / 6 := by
      rw [Filter.eventually_all_finset]
      intro u hu
      exact (hsum_lim u hu).eventually (Metric.ball_mem_nhds _ (by positivity))
    have hev_dom : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < δ ∧ δ ≤ 1 :=
      Filter.eventually_and.mpr ⟨self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds one_pos)⟩
    obtain ⟨δ, ⟨hδ_pos, hδ_le⟩, hδ_T⟩ := (hev_dom.and hev_T).exists
    have hK_mom : Integrable (fun y : Euc[d] ↦ ‖y‖ * Kfam δ y) := by
      refine (hKfam_adm hδ_pos).integrable_moment.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [abs_of_nonneg (kernelRescale_nonneg (fun z ↦ (hKbase_pos hδ_pos z).le)
        (sq_pos_of_pos hR_pos) y)]
    obtain ⟨Z_K, _, hZK_supp⟩ := exists_isZonoid_innerSupportFun_eq_kernelSurfaceTension
      (fun y ↦ kernelRescale_nonneg (fun z ↦ (hKbase_pos hδ_pos z).le) (sq_pos_of_pos hR_pos) y)
      (hKfam_adm hδ_pos).integrable.aestronglyMeasurable hK_mom
    refine ⟨Kfam δ, Z_K, hKfam_adm hδ_pos,
      fun x ↦ mul_pos (Real.rpow_pos_of_pos (sq_pos_of_pos hR_pos) _) (hKbase_pos hδ_pos _),
      hKfam_ft_pos hδ_pos, hZK_supp, ?_⟩
    have hdist_P : dist Z_K P < ε / 2 := by
      rw [hP_eq, ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
      have hbound : sSup ((fun f : StrongDual ℝ (Euc[d]) ↦
          |Z_K.supportFun f - (ConvexBody.symmZonotope s v).supportFun f|) ''
          Metric.closedBall 0 1) ≤ ε / 3 := by
        refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
        rintro _ ⟨f, hf, rfl⟩
        dsimp only
        let u : Euc[d] := (InnerProductSpace.toDual ℝ (Euc[d])).symm f
        have hu_mem : u ∈ Metric.closedBall (0 : Euc[d]) 1 := by
          simpa [u, Metric.mem_closedBall, LinearIsometryEquiv.norm_map] using hf
        have h1 := Z_K.innerSupportFun_eq_supportFun_toDual u
        have h2 := (ConvexBody.symmZonotope s v).innerSupportFun_eq_supportFun_toDual u
        simp only [u, LinearIsometryEquiv.apply_symm_apply] at h1 h2
        rw [← h1, ← h2]
        have hcov := hT_cov hu_mem
        simp only [Set.mem_iUnion, exists_prop] at hcov
        obtain ⟨u₀, hu₀T, hu₀_ball⟩ := hcov
        have hLip_ZK : |Z_K.innerSupportFun u - Z_K.innerSupportFun u₀| ≤
            (Real.sqrt Real.pi * C0 * M) * ‖u - u₀‖ := by
          rw [hZK_supp u, hZK_supp u₀, hsurf_eq hδ_pos u, hsurf_eq hδ_pos u₀, ← mul_sub,
            abs_mul, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos), ← Finset.sum_sub_distrib]
          calc Real.sqrt Real.pi *
                |∑ j ∈ s, (‖v j‖ * ((1 / 2 : ℝ) *
                    ∫ x, |inner ℝ u x| * eeDirGaussian (unitV j) δ x) -
                  ‖v j‖ * ((1 / 2 : ℝ) *
                    ∫ x, |inner ℝ u₀ x| * eeDirGaussian (unitV j) δ x))|
              ≤ Real.sqrt Real.pi * ∑ j ∈ s, ‖v j‖ *
                  |(1 / 2 : ℝ) * ∫ x, |inner ℝ (u - u₀) x| * eeDirGaussian (unitV j) δ x| := by
                refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
                  (Real.sqrt_nonneg _)
                refine Finset.sum_le_sum fun j hj ↦ ?_
                rw [← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg _)]
                refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                have hint_g : ∀ w : Euc[d], Integrable (fun x : Euc[d] ↦
                    |inner ℝ w x| * eeDirGaussian (unitV j) δ x) := fun w ↦ by
                  have hmw : AEStronglyMeasurable
                      (fun x : Euc[d] ↦ |inner ℝ w x| * eeDirGaussian (unitV j) δ x) volume :=
                    (continuous_const.inner continuous_id).abs.aestronglyMeasurable.mul
                      (integrable_eeDirGaussian (hunitV j hj) hδ_pos).aestronglyMeasurable
                  refine (integrable_norm_mul_eeDirGaussian (hunitV j hj) hδ_pos).const_mul ‖w‖
                    |>.mono' hmw (Filter.Eventually.of_forall fun x ↦ ?_)
                  rw [Real.norm_of_nonneg
                    (mul_nonneg (abs_nonneg _) (eeDirGaussian_pos _ hδ_pos x).le)]
                  have := abs_real_inner_le_norm w x
                  nlinarith [eeDirGaussian_pos (unitV j) hδ_pos x]
                have hdiff : |(1 / 2 : ℝ) * (∫ x, |inner ℝ u x| * eeDirGaussian (unitV j) δ x) -
                    (1 / 2 : ℝ) * (∫ x, |inner ℝ u₀ x| * eeDirGaussian (unitV j) δ x)| ≤
                    (1 / 2 : ℝ) * ∫ x, |inner ℝ (u - u₀) x| * eeDirGaussian (unitV j) δ x := by
                  have hsub_int : (∫ x, |inner ℝ u x| * eeDirGaussian (unitV j) δ x) -
                      (∫ x, |inner ℝ u₀ x| * eeDirGaussian (unitV j) δ x) =
                      ∫ x, (|inner ℝ u x| - |inner ℝ u₀ x|) * eeDirGaussian (unitV j) δ x := by
                    rw [← integral_sub (hint_g u) (hint_g u₀)]; congr 1 with x; ring
                  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), hsub_int]
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  calc |∫ x, (|inner ℝ u x| - |inner ℝ u₀ x|) * eeDirGaussian (unitV j) δ x|
                      = ‖∫ x, (|inner ℝ u x| - |inner ℝ u₀ x|) * eeDirGaussian (unitV j) δ x‖ :=
                        (Real.norm_eq_abs _).symm
                    _ ≤ ∫ x, ‖(|inner ℝ u x| - |inner ℝ u₀ x|) * eeDirGaussian (unitV j) δ x‖ :=
                        norm_integral_le_integral_norm _
                    _ ≤ ∫ x, |inner ℝ (u - u₀) x| * eeDirGaussian (unitV j) δ x := by
                        refine integral_mono ?_ (hint_g (u - u₀)) fun x ↦ ?_
                        · exact (((hint_g u).sub (hint_g u₀)).congr
                            (Filter.Eventually.of_forall fun x ↦ by
                              simp [Pi.sub_apply, sub_mul])).norm
                        · rw [norm_mul, Real.norm_of_nonneg (eeDirGaussian_pos _ hδ_pos x).le,
                            Real.norm_eq_abs]
                          refine mul_le_mul_of_nonneg_right ?_ (eeDirGaussian_pos _ hδ_pos x).le
                          rw [inner_sub_left]; exact abs_abs_sub_abs_le _ _
                have hnonneg_r : 0 ≤ (1 / 2 : ℝ) * ∫ x, |inner ℝ (u - u₀) x| *
                    eeDirGaussian (unitV j) δ x :=
                  mul_nonneg (by positivity) (integral_nonneg fun x ↦
                    mul_nonneg (abs_nonneg _) (eeDirGaussian_pos _ hδ_pos x).le)
                rw [← abs_of_nonneg hnonneg_r] at hdiff
                exact hdiff
            _ ≤ Real.sqrt Real.pi * ∑ j ∈ s, ‖v j‖ * (C0 * ‖u - u₀‖) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_)
                  (Real.sqrt_nonneg _)
                exact mul_le_mul_of_nonneg_left (hC0 (hunitV j hj) hδ_pos hδ_le) (norm_nonneg _)
            _ = (Real.sqrt Real.pi * C0 * M) * ‖u - u₀‖ := by
                rw [← Finset.sum_mul, show ∑ j ∈ s, ‖v j‖ = M from rfl]; ring
        have hLip_P : |(ConvexBody.symmZonotope s v).innerSupportFun u -
            (ConvexBody.symmZonotope s v).innerSupportFun u₀| ≤ M * ‖u - u₀‖ := by
          rw [ConvexBody.innerSupportFun_symmZonotope, ConvexBody.innerSupportFun_symmZonotope,
            ← Finset.sum_sub_distrib]
          calc |∑ j ∈ s, (|inner ℝ (v j) u| - |inner ℝ (v j) u₀|)|
              ≤ ∑ j ∈ s, |(|inner ℝ (v j) u| - |inner ℝ (v j) u₀|)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ s, ‖v j‖ * ‖u - u₀‖ := Finset.sum_le_sum fun j _ ↦ by
                calc |(|inner ℝ (v j) u| - |inner ℝ (v j) u₀|)|
                    ≤ |inner ℝ (v j) (u - u₀)| := by
                      rw [inner_sub_right]; exact abs_abs_sub_abs_le _ _
                  _ ≤ ‖v j‖ * ‖u - u₀‖ := abs_real_inner_le_norm _ _
            _ = M * ‖u - u₀‖ := by rw [← Finset.sum_mul]
        have hu₀_dist : |Z_K.innerSupportFun u₀ -
            (ConvexBody.symmZonotope s v).innerSupportFun u₀| < ε / 6 := by
          rw [hZK_supp u₀, hsurf_eq hδ_pos u₀, ConvexBody.innerSupportFun_symmZonotope]
          exact hδ_T u₀ hu₀T
        have hball_n : ‖u - u₀‖ < η := by
          simpa [Metric.mem_ball, dist_eq_norm] using hu₀_ball
        have hsum_tri : |Z_K.innerSupportFun u - (ConvexBody.symmZonotope s v).innerSupportFun u| ≤
            |Z_K.innerSupportFun u - Z_K.innerSupportFun u₀| +
            |Z_K.innerSupportFun u₀ - (ConvexBody.symmZonotope s v).innerSupportFun u₀| +
            |(ConvexBody.symmZonotope s v).innerSupportFun u₀ -
              (ConvexBody.symmZonotope s v).innerSupportFun u| := by
          have ha1 := abs_add_le (Z_K.innerSupportFun u - Z_K.innerSupportFun u₀)
            ((Z_K.innerSupportFun u₀ - (ConvexBody.symmZonotope s v).innerSupportFun u₀) +
              ((ConvexBody.symmZonotope s v).innerSupportFun u₀ -
                (ConvexBody.symmZonotope s v).innerSupportFun u))
          have ha2 := abs_add_le
            (Z_K.innerSupportFun u₀ - (ConvexBody.symmZonotope s v).innerSupportFun u₀)
            ((ConvexBody.symmZonotope s v).innerSupportFun u₀ -
              (ConvexBody.symmZonotope s v).innerSupportFun u)
          have hsub : Z_K.innerSupportFun u - (ConvexBody.symmZonotope s v).innerSupportFun u =
              (Z_K.innerSupportFun u - Z_K.innerSupportFun u₀) +
              ((Z_K.innerSupportFun u₀ - (ConvexBody.symmZonotope s v).innerSupportFun u₀) +
                ((ConvexBody.symmZonotope s v).innerSupportFun u₀ -
                  (ConvexBody.symmZonotope s v).innerSupportFun u)) := by ring
          rw [hsub]
          linarith
        have hL_bd : L * ‖u - u₀‖ ≤ ε / 6 := by
          have : L * ‖u - u₀‖ ≤ L * η := mul_le_mul_of_nonneg_left hball_n.le hL_pos.le
          have hLη : L * η = ε / 6 := by dsimp [η]; field_simp [hL_pos.ne']
          linarith
        have hLip_P' : |(ConvexBody.symmZonotope s v).innerSupportFun u₀ -
            (ConvexBody.symmZonotope s v).innerSupportFun u| ≤ M * ‖u - u₀‖ := by
          rw [abs_sub_comm]; exact hLip_P
        linarith [hLip_ZK, hLip_P', hu₀_dist, hL_bd, hsum_tri]
      linarith
    rw [Metric.mem_ball]
    calc dist Z_K Z ≤ dist Z_K P + dist P Z := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdist_P (by rwa [dist_comm])
      _ = ε := add_halves ε
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    have hP0 : P = 0 := by rw [hP_eq, hs, ConvexBody.symmZonotope_empty]
    let ν₀ : Euc[d] := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have hν₀ : ‖ν₀‖ = 1 := by simp [ν₀]
    let K₀ : Euc[d] → ℝ := eeDirGaussian ν₀ 1
    have hK₀_int : Integrable K₀ volume := integrable_eeDirGaussian hν₀ one_pos
    have hK₀_mom : Integrable (fun y : Euc[d] ↦ ‖y‖ * |K₀ y|) volume := by
      refine (integrable_norm_mul_eeDirGaussian hν₀ one_pos).congr
        (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp [K₀]; rw [abs_of_pos (eeDirGaussian_pos ν₀ one_pos y)]
    let I0 : ℝ := ∫ y : Euc[d], ‖y‖ * K₀ y
    have hI0_nn : 0 ≤ I0 := integral_nonneg fun y ↦
      mul_nonneg (norm_nonneg y) (eeDirGaussian_pos ν₀ one_pos y).le
    let R : ℝ := ε / (4 * (I0 + 1))
    have hR_pos : 0 < R := by positivity
    let K : Euc[d] → ℝ := kernelRescale d K₀ (R ^ 2)
    have hK_adm : IsAdmissibleKernel d K :=
      isAdmissibleKernel_kernelRescale hK₀_int hK₀_mom (fun x ↦ eeDirGaussian_neg ν₀ 1 x)
        (integral_eeDirGaussian_eq_one hν₀ one_pos) hR_pos
    have hK_pos : ∀ x, 0 < K x := fun x ↦
      mul_pos (Real.rpow_pos_of_pos (sq_pos_of_pos hR_pos) _) (eeDirGaussian_pos ν₀ one_pos _)
    have hK_ft_pos : ∀ ξ : Euc[d], 0 < (fourierKernel K ξ).re := fun ξ ↦ by
      rw [fourierKernel_kernelRescale K₀ (sq_pos_of_pos hR_pos) ξ]
      exact fourierKernel_eeDirGaussian_pos hν₀ one_pos _
    have hK_mom : Integrable (fun y : Euc[d] ↦ ‖y‖ * K y) := by
      refine hK_adm.integrable_moment.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [abs_of_nonneg (hK_pos y).le]
    obtain ⟨Z_K, _, hZK_supp⟩ := exists_isZonoid_innerSupportFun_eq_kernelSurfaceTension
      (fun y ↦ (hK_pos y).le) hK_adm.integrable.aestronglyMeasurable hK_mom
    refine ⟨K, Z_K, hK_adm, hK_pos, hK_ft_pos, hZK_supp, ?_⟩
    have hdist_P : dist Z_K P < ε / 2 := by
      rw [hP0, ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
      have hbound : sSup ((fun f : StrongDual ℝ (Euc[d]) ↦
          |Z_K.supportFun f - (0 : ConvexBody (Euc[d])).supportFun f|) ''
          Metric.closedBall 0 1) ≤ ε / 4 := by
        refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
        rintro _ ⟨f, hf, rfl⟩
        dsimp only
        let u : Euc[d] := (InnerProductSpace.toDual ℝ (Euc[d])).symm f
        have hu : ‖u‖ ≤ 1 := by
          simpa [u, LinearIsometryEquiv.norm_map, dist_zero_right] using Metric.mem_closedBall.mp hf
        have h1 := Z_K.innerSupportFun_eq_supportFun_toDual u
        simp only [u, LinearIsometryEquiv.apply_symm_apply] at h1
        rw [← h1, ConvexBody.supportFun_zero, sub_zero, hZK_supp u,
          abs_of_nonneg (kernelSurfaceTension_nonneg (fun y ↦ (hK_pos y).le) u),
          kernelSurfaceTension_def]
        have hsc := Measure.integral_comp_smul volume
          (fun x : Euc[d] ↦ |inner ℝ u (R • x)| * K₀ x) R⁻¹
        have heq_fn : (fun y : Euc[d] ↦ |inner ℝ u y| * K y) =
            fun y ↦ (R ^ 2) ^ (-(d : ℝ) / 2) *
              (|inner ℝ u (R • (R⁻¹ • y))| * K₀ (R⁻¹ • y)) := by
          ext y
          have hR : R • (R⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
          simp only [K, kernelRescale_def, Real.sqrt_sq hR_pos.le, hR]; ring
        rw [heq_fn, integral_const_mul, hsc, smul_eq_mul, finrank_euclideanSpace_fin, abs_inv,
          abs_of_pos (pow_pos (inv_pos.mpr hR_pos) _), inv_pow, inv_inv]
        have hpow : (R ^ 2) ^ (-(d : ℝ) / 2) * R ^ d = 1 := by
          rw [← Real.rpow_natCast R d, ← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le,
            ← Real.rpow_add hR_pos, show ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) + (d : ℝ) = 0 by
              push_cast; ring,
            Real.rpow_zero]
        have hhalf_eq : (1 / 2 : ℝ) * ((R ^ 2) ^ (-(d : ℝ) / 2) *
              (R ^ d * ∫ x : Euc[d], |inner ℝ u (R • x)| * K₀ x)) =
            (1 / 2 : ℝ) * ∫ x : Euc[d], |inner ℝ u (R • x)| * K₀ x := by
          calc (1 / 2 : ℝ) * ((R ^ 2) ^ (-(d : ℝ) / 2) *
                (R ^ d * ∫ x : Euc[d], |inner ℝ u (R • x)| * K₀ x))
              = (1 / 2 : ℝ) * (((R ^ 2) ^ (-(d : ℝ) / 2) * R ^ d) *
                  ∫ x : Euc[d], |inner ℝ u (R • x)| * K₀ x) := by ring
            _ = (1 / 2 : ℝ) * (1 * ∫ x : Euc[d], |inner ℝ u (R • x)| * K₀ x) := by rw [hpow]
            _ = (1 / 2 : ℝ) * ∫ x : Euc[d], |inner ℝ u (R • x)| * K₀ x := by rw [one_mul]
        rw [hhalf_eq]
        have hint_le : ∫ x : Euc[d], |inner ℝ u (R • x)| * K₀ x ≤ R * I0 := by
          have hi : Integrable (fun x : Euc[d] ↦ |inner ℝ u (R • x)| * K₀ x) := by
            refine (hK₀_mom.const_mul (‖u‖ * R)).mono'
              ((continuous_const.inner (continuous_const_smul R)).abs.aestronglyMeasurable.mul
                hK₀_int.aestronglyMeasurable)
              (Filter.Eventually.of_forall fun x ↦ ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
              (eeDirGaussian_pos ν₀ one_pos x).le), real_inner_smul_right, abs_mul,
              abs_of_pos hR_pos]
            have hcs := abs_real_inner_le_norm u x
            calc R * |inner ℝ u x| * K₀ x ≤ R * (‖u‖ * ‖x‖) * K₀ x :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs hR_pos.le)
                    (eeDirGaussian_pos ν₀ one_pos x).le
              _ = ‖u‖ * R * (‖x‖ * |K₀ x|) := by
                  rw [abs_of_pos (eeDirGaussian_pos ν₀ one_pos x)]; ring
          calc ∫ x : Euc[d], |inner ℝ u (R • x)| * K₀ x
              ≤ ∫ x : Euc[d], R * (‖x‖ * K₀ x) := by
                refine integral_mono hi (hK₀_mom.congr (Filter.Eventually.of_forall fun x ↦ by
                  dsimp [K₀]; rw [abs_of_pos (eeDirGaussian_pos ν₀ one_pos x)]) |>.const_mul R)
                  fun x ↦ ?_
                rw [real_inner_smul_right, abs_mul, abs_of_pos hR_pos]
                have hcs := (abs_real_inner_le_norm u x).trans (mul_le_of_le_one_left
                  (norm_nonneg x) hu)
                calc R * |inner ℝ u x| * K₀ x ≤ R * ‖x‖ * K₀ x :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcs hR_pos.le)
                        (eeDirGaussian_pos ν₀ one_pos x).le
                  _ = R * (‖x‖ * K₀ x) := by ring
            _ = R * I0 := integral_const_mul R _
        calc (1 / 2 : ℝ) * ∫ x : Euc[d], |inner ℝ u (R • x)| * K₀ x
            ≤ (1 / 2 : ℝ) * (R * I0) := mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ ≤ (1 / 2 : ℝ) * (R * (I0 + 1)) := by gcongr; linarith
          _ ≤ R * (I0 + 1) := by linarith [mul_nonneg hR_pos.le (by positivity : (0 : ℝ) ≤ I0 + 1)]
          _ = ε / 4 := by dsimp [R]; field_simp [(by positivity : I0 + 1 ≠ 0)]
      linarith
    rw [Metric.mem_ball]
    calc dist Z_K Z ≤ dist Z_K P + dist P Z := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdist_P (by rwa [dist_comm])
      _ = ε := add_halves ε

/-- **Elsey–Esedoglu Zonoid Characterization (`Theorem 3.2`, iff form)**:
For `1 ≤ d`, a convex body `W : ConvexBody (Euc[d])` is a zonoid (`W.IsZonoid`) if and only if
every open Hausdorff neighborhood `Metric.ball W ε` (`ε > 0`) contains the Wulff body `Z_K` of a
nonnegative admissible convolution kernel `K`. -/
theorem theorem_3_2_zonoid_iff {d : ℕ} (hd : 1 ≤ d) (W : ConvexBody (Euc[d])) :
    W.IsZonoid ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (K : Euc[d] → ℝ) (Z_K : ConvexBody (Euc[d])),
          IsAdmissibleKernel d K ∧ (∀ x, 0 ≤ K x) ∧
          (∀ ξ : Euc[d], 0 ≤ (fourierKernel K ξ).re) ∧
          (∀ u : Euc[d], Z_K.innerSupportFun u = kernelSurfaceTension K u) ∧
          Z_K ∈ Metric.ball W ε := by
  constructor
  · intro hW ε hε
    obtain ⟨K, Z_K, hK, hK_pos, hft_pos, hsupp, hball⟩ :=
      theorem_3_2_zonoid_converse hd hW hε
    exact ⟨K, Z_K, hK, fun x ↦ (hK_pos x).le, fun ξ ↦ (hft_pos ξ).le, hsupp, hball⟩
  · intro happrox
    by_contra hnot
    obtain ⟨ε, hε, hno⟩ := theorem_3_2_zonoid_barrier hnot
    obtain ⟨K, Z_K, hK, hK_nn, _, hsupp, hball⟩ := happrox ε hε
    exact hno K hK hK_nn Z_K hsupp hball

/-- Planar realization corollary (`§3.1`): every origin-symmetric convex body
`Z : ConvexBody (Euc[2])` can be arbitrarily closely approximated in the Hausdorff metric by the
Wulff body of a smooth, strictly positive, Fourier-positive admissible kernel. -/
theorem theorem_3_2_planar_symm_realizable {Z : ConvexBody (Euc[2])}
    (hZ : Z.IsOriginSymmetric) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Euc[2] → ℝ) (Z_K : ConvexBody (Euc[2])),
      IsAdmissibleKernel 2 K ∧ (∀ x, 0 < K x) ∧
      (∀ ξ : Euc[2], 0 < (fourierKernel K ξ).re) ∧
      (∀ u : Euc[2], Z_K.innerSupportFun u = kernelSurfaceTension K u) ∧
      Z_K ∈ Metric.ball Z ε :=
  theorem_3_2_zonoid_converse (by norm_num) (isZonoid_of_isOriginSymmetric_fin_two hZ) hε

/-- The 2D elliptic BBC kernel `bbcEllipticKernel a b` (`a, b > 0`) satisfies `IsAdmissibleKernel`.
-/
theorem isAdmissibleKernel_bbcEllipticKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsAdmissibleKernel 2 (bbcEllipticKernel a b) := by
  refine ⟨integrable_bbcEllipticKernel ha hb, ?_, fun x ↦ by simp [bbcEllipticKernel_def],
    integral_bbcEllipticKernel_eq_one ha hb⟩
  let M : ℝ := max (a ^ 2) (b ^ 2)
  have hM_pos : 0 < M := lt_max_of_lt_left (sq_pos_of_pos ha)
  have hdom : Integrable (fun x : Euc[2] ↦
      (4 * Real.pi * a * b)⁻¹ * (‖x‖ * Real.exp (-‖x‖ ^ 2 / (4 * M)))) volume :=
    (integrable_norm_mul_exp_neg_div (E := Euc[2]) (by positivity)).const_mul _
  have hcont : Continuous (fun x : Euc[2] ↦ ‖x‖ * |bbcEllipticKernel a b x|) := by
    have hK_cont : Continuous (bbcEllipticKernel a b) := by
      have hc0 : Continuous (fun x : Euc[2] ↦ x 0) := PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0
      have hc1 : Continuous (fun x : Euc[2] ↦ x 1) := PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1
      change Continuous (fun x : Euc[2] ↦
        (4 * Real.pi * a * b)⁻¹ * Real.exp (-(x 0) ^ 2 / (4 * a ^ 2) - (x 1) ^ 2 / (4 * b ^ 2)))
      fun_prop
    exact continuous_norm.mul hK_cont.abs
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)),
    abs_of_pos (bbcEllipticKernel_pos ha hb x), bbcEllipticKernel_def]
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hexp : -(x 0) ^ 2 / (4 * a ^ 2) - (x 1) ^ 2 / (4 * b ^ 2) ≤ -‖x‖ ^ 2 / (4 * M) := by
    have h0 : x 0 ^ 2 / (4 * M) ≤ x 0 ^ 2 / (4 * a ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    have h1 : x 1 ^ 2 / (4 * M) ≤ x 1 ^ 2 / (4 * b ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    calc -(x 0) ^ 2 / (4 * a ^ 2) - (x 1) ^ 2 / (4 * b ^ 2)
        = -(x 0 ^ 2 / (4 * a ^ 2) + x 1 ^ 2 / (4 * b ^ 2)) := by ring
      _ ≤ -(x 0 ^ 2 / (4 * M) + x 1 ^ 2 / (4 * M)) := by linarith
      _ = -‖x‖ ^ 2 / (4 * M) := by rw [hnorm_sq]; ring
  calc ‖x‖ * ((4 * Real.pi * a * b)⁻¹ *
          Real.exp (-(x 0) ^ 2 / (4 * a ^ 2) - (x 1) ^ 2 / (4 * b ^ 2)))
      = (4 * Real.pi * a * b)⁻¹ * (‖x‖ *
          Real.exp (-(x 0) ^ 2 / (4 * a ^ 2) - (x 1) ^ 2 / (4 * b ^ 2))) := by ring
    _ ≤ (4 * Real.pi * a * b)⁻¹ * (‖x‖ * Real.exp (-‖x‖ ^ 2 / (4 * M))) := by gcongr

/-- **Proposition 3.1 for the 2D Elliptic BBC Kernel (`§3.2`, `§3.3`)**:
For any `a, b > 0`, `δt > 0`, and finite-volume measurable `P ⊆ ℝ²`, Algorithm 1 with
`bbcEllipticKernel a b` strictly preserves energy monotonicity. -/
theorem bbcEllipticKernel_bmo_stability {a b δt : ℝ} (ha : 0 < a) (hb : 0 < b) (hδt : 0 < δt)
    {P : Set (Euc[2])} (hPm : MeasurableSet P) (hPfin : volume P < ∞) :
    approxEnergy 2 δt (bmoStep 2 (bbcEllipticKernel a b) δt P) (bbcEllipticKernel a b) ≤
      approxEnergy 2 δt P (bbcEllipticKernel a b) := by
  refine bmoStep_approxEnergy_le (isAdmissibleKernel_bbcEllipticKernel ha hb)
    (fun ξ ↦ ?_) hδt hPm hPfin
  rw [fourierKernel_def, fourier_bbcEllipticKernel_eq_bbcFourierSymbol ha hb ξ, Complex.ofReal_re]
  exact (bbcFourierSymbol_pos _ ξ).le

private lemma isFiniteMeasure_euclideanHausdorffSphere_zr (d : ℕ) :
    IsFiniteMeasure (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1) :
      Measure (Metric.sphere (0 : Euc[d]) 1)) := by
  constructor
  have himg := isometry_subtype_coe.euclideanHausdorffMeasure_image
    (X := Metric.sphere (0 : Euc[d]) 1) (Y := Euc[d]) (d := d - 1) Set.univ
  rw [Set.image_univ, Subtype.range_coe] at himg
  rw [← himg]
  have hs := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal (E := Euc[d])
  rw [finrank_euclideanSpace_fin] at hs
  rw [hs]
  exact ENNReal.ofReal_lt_top

/-- **Fourier Nonnegativity of the Elsey–Esedoglu Kernel (`§3.2`)**:
Whenever the spherical weight `w : S^{d-1} → ℝ` is nonnegative and `μHE[d - 1]`-integrable and
`ε > 0`, the Fourier transform of `eeKernel w ε` is everywhere nonnegative
(`0 ≤ (fourierKernel (eeKernel w ε) ξ).re`). -/
theorem fourierKernel_eeKernel_re_nonneg {d : ℕ}
    {w : Metric.sphere (0 : Euc[d]) 1 → ℝ}
    (hw : Integrable w (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))
    (hw_nn : ∀ ν, 0 ≤ w ν) {ε : ℝ} (hε : 0 < ε) (ξ : Euc[d]) :
    0 ≤ (fourierKernel (eeKernel w ε) ξ).re := by
  let μS : Measure (Metric.sphere (0 : Euc[d]) 1) :=
    MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)
  have : IsFiniteMeasure μS := isFiniteMeasure_euclideanHausdorffSphere_zr d
  let Cε : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1))
  have hdom : Integrable (fun p : Metric.sphere (0 : Euc[d]) 1 × Euc[d] ↦
      ‖w p.1‖ * (Cε * Real.exp (-‖p.2‖ ^ 2 / (4 * max 1 (ε ^ 2))))) (μS.prod volume) := by
    have hexp : Integrable (fun x : Euc[d] ↦ Cε * Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2)))) := by
      have h1 : (fun x : Euc[d] ↦ Cε * Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2)))) =
          fun x ↦ Cε * Real.exp (-(4 * max 1 (ε ^ 2))⁻¹ * ‖x‖ ^ 2) := by
        ext x; congr 2; ring
      rw [h1]
      exact (integrable_exp_neg_mul_norm_sq (by positivity)).const_mul Cε
    exact hw.norm.mul_prod hexp
  have hcont_g : Continuous (fun p : Metric.sphere (0 : Euc[d]) 1 × Euc[d] ↦
      Real.fourierChar (-inner ℝ p.2 ξ) • (eeDirGaussian (p.1 : Euc[d]) ε p.2 : ℂ)) := by
    have hfun : (fun p : Metric.sphere (0 : Euc[d]) 1 × Euc[d] ↦
        Real.fourierChar (-inner ℝ p.2 ξ) • (eeDirGaussian (p.1 : Euc[d]) ε p.2 : ℂ)) =
        fun p ↦ Complex.exp (2 * Real.pi * (-inner ℝ p.2 ξ : ℝ) * Complex.I) *
          (((4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-⟪p.2, (p.1 : Euc[d])⟫_ℝ ^ 2 / 4) *
            ε ^ (-((d : ℝ) - 1)) * Real.exp ((⟪p.2, (p.1 : Euc[d])⟫_ℝ ^ 2 - ‖p.2‖ ^ 2) /
              (4 * ε ^ 2)) : ℝ) : ℂ) := by
      ext p
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, eeDirGaussian_def]
      push_cast; rfl
    rw [hfun]; fun_prop
  have hprod_int : Integrable (fun p : Metric.sphere (0 : Euc[d]) 1 × Euc[d] ↦
      (w p.1 : ℂ) * (Real.fourierChar (-inner ℝ p.2 ξ) •
        (eeDirGaussian (p.1 : Euc[d]) ε p.2 : ℂ))) (μS.prod volume) := by
    refine hdom.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hw.1).comp_fst.mul
        hcont_g.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hν : ‖(p.1 : Euc[d])‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.2
    rw [norm_mul, Complex.norm_real, Circle.norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (eeDirGaussian_pos _ hε _).le]
    exact mul_le_mul_of_nonneg_left
      (eeDirGaussian_le_radial_gaussian hν hε p.2) (norm_nonneg _)
  have hinner_eq (x : Euc[d]) :
      Real.fourierChar (-inner ℝ x ξ) • ((eeKernel w ε x : ℝ) : ℂ) =
        ((Real.sqrt Real.pi : ℝ) : ℂ) * ∫ ν : Metric.sphere (0 : Euc[d]) 1,
          (w ν : ℂ) * (Real.fourierChar (-inner ℝ x ξ) •
            (eeDirGaussian (ν : Euc[d]) ε x : ℂ)) ∂μS := by
    have hint_x : Integrable (fun ν : Metric.sphere (0 : Euc[d]) 1 ↦
        w ν * eeDirGaussian (ν : Euc[d]) ε x) μS := by
      have hx_g : Continuous (fun ν : Metric.sphere (0 : Euc[d]) 1 ↦
          eeDirGaussian (ν : Euc[d]) ε x) := by
        have hfn : (fun ν : Metric.sphere (0 : Euc[d]) 1 ↦
            eeDirGaussian (ν : Euc[d]) ε x) =
            fun ν : Metric.sphere (0 : Euc[d]) 1 ↦ (4 * Real.pi) ^ (-(d : ℝ) / 2) *
              Real.exp (-⟪x, (ν : Euc[d])⟫_ℝ ^ 2 / 4) * ε ^ (-((d : ℝ) - 1)) *
              Real.exp ((⟪x, (ν : Euc[d])⟫_ℝ ^ 2 - ‖x‖ ^ 2) / (4 * ε ^ 2)) := rfl
        rw [hfn]; fun_prop
      have hb : Integrable (fun ν : Metric.sphere (0 : Euc[d]) 1 ↦
          ‖w ν‖ * (Cε * Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2))))) μS := hw.norm.mul_const _
      refine hb.mono' (hw.1.mul hx_g.aestronglyMeasurable) (Filter.Eventually.of_forall fun ν ↦ ?_)
      have hν : ‖(ν : Euc[d])‖ = 1 := mem_sphere_zero_iff_norm.mp ν.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (eeDirGaussian_pos _ hε _).le]
      exact mul_le_mul_of_nonneg_left (eeDirGaussian_le_radial_gaussian hν hε x) (abs_nonneg _)
    rw [eeKernel_def, Complex.ofReal_mul]
    change Real.fourierChar (-inner ℝ x ξ) • (((Real.sqrt Real.pi : ℝ) : ℂ) *
        ((∫ ν : Metric.sphere (0 : Euc[d]) 1,
          w ν * eeDirGaussian (ν : Euc[d]) ε x ∂μS : ℝ) : ℂ)) = _
    rw [Circle.smul_def, smul_eq_mul, mul_left_comm]
    change ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.fourierChar (-inner ℝ x ξ) : ℂ) *
        Complex.ofRealCLM (∫ ν : Metric.sphere (0 : Euc[d]) 1,
          w ν * eeDirGaussian (ν : Euc[d]) ε x ∂μS)) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hint_x, ← integral_const_mul]
    congr 1; apply integral_congr_ae; filter_upwards with ν
    simp [Complex.ofRealCLM_apply, Circle.smul_def, smul_eq_mul]; ring
  have hF : fourierKernel (eeKernel w ε) ξ =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * ∫ ν : Metric.sphere (0 : Euc[d]) 1,
        (w ν : ℂ) * fourierKernel (eeDirGaussian (ν : Euc[d]) ε) ξ ∂μS := by
    rw [fourierKernel_def, Real.fourier_eq]
    simp_rw [hinner_eq, integral_const_mul]
    rw [← integral_integral_swap hprod_int]
    congr 1; apply integral_congr_ae; filter_upwards with ν
    rw [fourierKernel_def, Real.fourier_eq, integral_const_mul]
  have hint_sph : Integrable (fun ν : Metric.sphere (0 : Euc[d]) 1 ↦
      (w ν : ℂ) * fourierKernel (eeDirGaussian (ν : Euc[d]) ε) ξ) μS := by
    simpa [fourierKernel_def, Real.fourier_eq, integral_const_mul] using
      hprod_int.integral_prod_left
  rw [hF, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_sph]
  refine mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun ν ↦ ?_)
  have hν : ‖(ν : Euc[d])‖ = 1 := mem_sphere_zero_iff_norm.mp ν.2
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact mul_nonneg (hw_nn ν) (fourierKernel_eeDirGaussian_pos hν hε ξ).le

/-- Whenever the spherical weight `w ≥ 0` is `μHE[d - 1]`-integrable with
`√π ∫_{S^{d-1}} w dμHE[d - 1] = 1` and `ε > 0`, `eeKernel w ε` is admissible
(`IsAdmissibleKernel d (eeKernel w ε)`). -/
theorem isAdmissibleKernel_eeKernel {d : ℕ}
    {w : Metric.sphere (0 : Euc[d]) 1 → ℝ}
    (hw : Integrable w (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))
    (hw_nn : ∀ ν, 0 ≤ w ν) {ε : ℝ} (hε : 0 < ε)
    (hw_norm : Real.sqrt Real.pi *
      ∫ ν : Metric.sphere (0 : Euc[d]) 1, w ν
        ∂MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1) = 1) :
    IsAdmissibleKernel d (eeKernel w ε) := by
  let μS : Measure (Metric.sphere (0 : Euc[d]) 1) :=
    MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)
  have : IsFiniteMeasure μS := isFiniteMeasure_euclideanHausdorffSphere_zr d
  let Cε : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * ε ^ (-((d : ℝ) - 1))
  have hprod_int : Integrable (fun p : Metric.sphere (0 : Euc[d]) 1 × Euc[d] ↦
      w p.1 * eeDirGaussian (p.1 : Euc[d]) ε p.2) (μS.prod volume) := by
    have hexp : Integrable (fun x : Euc[d] ↦ Cε * Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2)))) := by
      have h1 : (fun x : Euc[d] ↦ Cε * Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2)))) =
          fun x ↦ Cε * Real.exp (-(4 * max 1 (ε ^ 2))⁻¹ * ‖x‖ ^ 2) := by
        ext x; congr 2; ring
      rw [h1]
      exact (integrable_exp_neg_mul_norm_sq (by positivity)).const_mul Cε
    have hcont : Continuous (fun p : Metric.sphere (0 : Euc[d]) 1 × Euc[d] ↦
        eeDirGaussian (p.1 : Euc[d]) ε p.2) := by
      have hfn : (fun p : Metric.sphere (0 : Euc[d]) 1 × Euc[d] ↦
          eeDirGaussian (p.1 : Euc[d]) ε p.2) = fun p ↦ (4 * Real.pi) ^ (-(d : ℝ) / 2) *
            Real.exp (-⟪p.2, (p.1 : Euc[d])⟫_ℝ ^ 2 / 4) * ε ^ (-((d : ℝ) - 1)) *
            Real.exp ((⟪p.2, (p.1 : Euc[d])⟫_ℝ ^ 2 - ‖p.2‖ ^ 2) / (4 * ε ^ 2)) := rfl
      rw [hfn]; fun_prop
    refine (hw.norm.mul_prod hexp).mono' (hw.1.comp_fst.mul hcont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hν : ‖(p.1 : Euc[d])‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (eeDirGaussian_pos _ hε _).le]
    exact mul_le_mul_of_nonneg_left (eeDirGaussian_le_radial_gaussian hν hε p.2) (abs_nonneg _)
  refine ⟨integrable_eeKernel hw hε, ?_, eeKernel_neg w ε, ?_⟩
  · have hdom : Integrable (fun x : Euc[d] ↦ Real.sqrt Real.pi *
        ((∫ ν : Metric.sphere (0 : Euc[d]) 1, w ν ∂μS) *
          (Cε * (‖x‖ * Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2))))))) volume :=
      (((integrable_norm_mul_exp_neg_div (E := Euc[d]) (by positivity)).const_mul Cε).const_mul
        _).const_mul _
    refine hdom.mono' (continuous_norm.aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable (integrable_eeKernel hw hε).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)),
      abs_of_nonneg (eeKernel_nonneg hw_nn hε x), eeKernel_def]
    have hpt : ∫ ν : Metric.sphere (0 : Euc[d]) 1, w ν * eeDirGaussian (ν : Euc[d]) ε x ∂μS ≤
        (∫ ν : Metric.sphere (0 : Euc[d]) 1, w ν ∂μS) *
          (Cε * Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2)))) := by
      rw [← integral_mul_const]
      refine integral_mono ?_ (hw.mul_const _) fun ν ↦ ?_
      · refine (hw.norm.mul_const (Cε * Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2))))).mono'
          (hw.1.mul (by
            have hfn : (fun ν : Metric.sphere (0 : Euc[d]) 1 ↦
                eeDirGaussian (ν : Euc[d]) ε x) =
                fun ν : Metric.sphere (0 : Euc[d]) 1 ↦ (4 * Real.pi) ^ (-(d : ℝ) / 2) *
                  Real.exp (-⟪x, (ν : Euc[d])⟫_ℝ ^ 2 / 4) * ε ^ (-((d : ℝ) - 1)) *
                  Real.exp ((⟪x, (ν : Euc[d])⟫_ℝ ^ 2 - ‖x‖ ^ 2) / (4 * ε ^ 2)) := rfl
            rw [hfn]; exact Continuous.aestronglyMeasurable (by fun_prop)))
          (Filter.Eventually.of_forall fun ν ↦ ?_)
        have hν : ‖(ν : Euc[d])‖ = 1 := mem_sphere_zero_iff_norm.mp ν.2
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (eeDirGaussian_pos _ hε _).le]
        exact mul_le_mul_of_nonneg_left (eeDirGaussian_le_radial_gaussian hν hε x) (abs_nonneg _)
      · have hν : ‖(ν : Euc[d])‖ = 1 := mem_sphere_zero_iff_norm.mp ν.2
        exact mul_le_mul_of_nonneg_left (eeDirGaussian_le_radial_gaussian hν hε x) (hw_nn ν)
    calc ‖x‖ * (Real.sqrt Real.pi *
          ∫ ν : Metric.sphere (0 : Euc[d]) 1, w ν * eeDirGaussian (ν : Euc[d]) ε x ∂μS)
        ≤ ‖x‖ * (Real.sqrt Real.pi * ((∫ ν : Metric.sphere (0 : Euc[d]) 1, w ν ∂μS) *
            (Cε * Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2)))))) := by gcongr
      _ = Real.sqrt Real.pi * ((∫ ν : Metric.sphere (0 : Euc[d]) 1, w ν ∂μS) *
            (Cε * (‖x‖ * Real.exp (-‖x‖ ^ 2 / (4 * max 1 (ε ^ 2)))))) := by ring
  · simp_rw [eeKernel_def, integral_const_mul]
    rw [← integral_integral_swap hprod_int]
    have hν_eq : ∀ ν : Metric.sphere (0 : Euc[d]) 1,
        (∫ x : Euc[d], w ν * eeDirGaussian (ν : Euc[d]) ε x) = w ν := fun ν ↦ by
      have hν : ‖(ν : Euc[d])‖ = 1 := mem_sphere_zero_iff_norm.mp ν.2
      rw [integral_const_mul, integral_eeDirGaussian_eq_one hν hε, mul_one]
    simp_rw [hν_eq]
    exact hw_norm

/-- **Proposition 3.1 for Normalized Positive EE Kernels (`§3.2`)**:
Any nonnegative `μHE[d - 1]`-integrable weight `w` with `√π ∫_{S^{d-1}} w dμHE[d - 1] = 1`
produces a kernel `eeKernel w ε` that is positive in both physical and Fourier domains and strictly
preserves energy monotonicity under Algorithm 1. -/
theorem eeKernel_bmo_stability {d : ℕ} {w : Metric.sphere (0 : Euc[d]) 1 → ℝ}
    (hw : Integrable w (MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1)))
    (hw_nn : ∀ ν, 0 ≤ w ν) {ε δt : ℝ} (hε : 0 < ε) (hδt : 0 < δt)
    (hw_norm : Real.sqrt Real.pi *
      ∫ ν : Metric.sphere (0 : Euc[d]) 1, w ν
        ∂MeasureTheory.Measure.euclideanHausdorffMeasure (d - 1) = 1)
    {P : Set (Euc[d])} (hPm : MeasurableSet P) (hPfin : volume P < ∞) :
    approxEnergy d δt (bmoStep d (eeKernel w ε) δt P) (eeKernel w ε) ≤
      approxEnergy d δt P (eeKernel w ε) :=
  bmoStep_approxEnergy_le (isAdmissibleKernel_eeKernel hw hw_nn hε hw_norm)
    (fourierKernel_eeKernel_re_nonneg hw hw_nn hε) hδt hPm hPfin

end Papers.arxiv_2105_13171
