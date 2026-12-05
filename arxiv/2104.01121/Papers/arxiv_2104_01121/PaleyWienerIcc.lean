module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Irregular Gabor frames of Cauchy kernels", arXiv:2104.01121,
   https://arxiv.org/abs/2104.01121, DOI: https://doi.org/10.1016/j.acha.2021.11.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PaleyWienerConvex
public import PaperLib.Analysis.Fourier.PaleyWienerSampling
public import PaperLib.Analysis.Gabor.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Paley–Wiener Spaces `PW_{[a, b]}` and Symmetry Operators

For a closed frequency interval `[a, b] ⊆ ℝ`, this module packages the closed subspace
`PaleyWienerIcc a b` of `L²(ℝ, ℂ)` with Fourier transform supported on `[a, b]`, its entire
Fourier–Laplace evaluation (`RKHS ℂ (PaleyWienerIcc a b) ℂ ℂ`), and the modulation-shift,
vertical-shift, and reflection-modulation operators on `PW_{[0, β]}`.

## Main declarations

- Paley–Wiener Hilbert space (`Papers.arxiv_2104_01121`): `PaleyWienerIcc`,
  `PaleyWienerIcc.toLp`, `PaleyWienerIcc.ofLp`, `PaleyWienerIcc.castLE`,
  `PaleyWienerIcc.fourierEquiv`.
- Entire Fourier–Laplace evaluation & RKHS (`Papers.arxiv_2104_01121`): `evalEntire`,
  `differentiable_evalEntire`, `norm_evalEntire_le`, `coeFn_toLp_ae_eq_evalEntire`,
  `ext_evalEntire_real`, `ext_evalEntire`, `instRKHSPaleyWienerIcc`,
  `apply_eq_intervalIntegral_zero_beta`.
- Symmetries on `PaleyWienerIcc` (`Papers.arxiv_2104_01121`): `modulateShiftEquiv`,
  `verticalShift`, `reflectModEquiv`.

## Source correspondence

From `main.tex` (`arXiv:2104.01121v2`):
- Definition 1 (``): `PaleyWienerIcc`, `evalEntire`, `instRKHSPaleyWienerIcc`,
  `apply_eq_intervalIntegral_zero_beta`.
- Band-shift & vertical-shift reduction (``–``): `modulateShiftEquiv`,
  `verticalShift`, `reflectModEquiv`.

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace Pointwise

namespace Papers.arxiv_2104_01121

/-! ### 1. The Paley–Wiener Space `PW_{[a, b]}` -/

/-- The Paley–Wiener space `PW_{[a, b]}` of `L²(ℝ, ℂ)` functions whose Fourier transform is
supported in `[a, b]`. -/
@[expose] def PaleyWienerIcc (a b : ℝ) : Type :=
  ↥(MeasureTheory.Lp.paleyWienerSubmodule (Set.Icc a b))

instance (a b : ℝ) : NormedAddCommGroup (PaleyWienerIcc a b) :=
  Submodule.normedAddCommGroup (MeasureTheory.Lp.paleyWienerSubmodule (Set.Icc a b))

instance (a b : ℝ) : InnerProductSpace ℂ (PaleyWienerIcc a b) :=
  Submodule.innerProductSpace (MeasureTheory.Lp.paleyWienerSubmodule (Set.Icc a b))

instance (a b : ℝ) : CompleteSpace (PaleyWienerIcc a b) :=
  MeasureTheory.Lp.instCompleteSpacePaleyWienerSubmodule (Set.Icc a b)

/-- Forgetful embedding of `PaleyWienerIcc a b` into `L²(ℝ, ℂ)`. -/
@[expose] def PaleyWienerIcc.toLp {a b : ℝ} (f : PaleyWienerIcc a b) :
    Lp ℂ 2 (volume : Measure ℝ) := f.1

/-- Elements of `PaleyWienerIcc a b` satisfy `Lp.IsPaleyWienerOn (Set.Icc a b)`. -/
theorem PaleyWienerIcc.isPaleyWienerOn_toLp {a b : ℝ} (f : PaleyWienerIcc a b) :
    Lp.IsPaleyWienerOn (Set.Icc a b) f.toLp :=
  Lp.mem_paleyWienerSubmodule.mp f.2

/-- Construct an element of `PaleyWienerIcc a b` from `f ∈ L²(ℝ, ℂ)` with Fourier transform
supported in `[a, b]`. -/
@[expose] def PaleyWienerIcc.ofLp {a b : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf : Lp.IsPaleyWienerOn (Set.Icc a b) f) : PaleyWienerIcc a b :=
  ⟨f, Lp.mem_paleyWienerSubmodule.mpr hf⟩

@[ext] theorem PaleyWienerIcc.ext {a b : ℝ} {f g : PaleyWienerIcc a b}
    (h : f.toLp = g.toLp) : f = g := Subtype.ext h

@[simp] theorem PaleyWienerIcc.toLp_ofLp {a b : ℝ} (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf : Lp.IsPaleyWienerOn (Set.Icc a b) f) : (PaleyWienerIcc.ofLp f hf).toLp = f := rfl

@[simp] theorem PaleyWienerIcc.ofLp_toLp {a b : ℝ} (f : PaleyWienerIcc a b) :
    PaleyWienerIcc.ofLp f.toLp f.isPaleyWienerOn_toLp = f := rfl

@[simp] theorem PaleyWienerIcc.toLp_zero (a b : ℝ) : (0 : PaleyWienerIcc a b).toLp = 0 := rfl

@[simp] theorem PaleyWienerIcc.toLp_add {a b : ℝ} (f g : PaleyWienerIcc a b) :
    (f + g).toLp = f.toLp + g.toLp := rfl

@[simp] theorem PaleyWienerIcc.toLp_sub {a b : ℝ} (f g : PaleyWienerIcc a b) :
    (f - g).toLp = f.toLp - g.toLp := rfl

@[simp] theorem PaleyWienerIcc.toLp_neg {a b : ℝ} (f : PaleyWienerIcc a b) :
    (-f).toLp = -f.toLp := rfl

@[simp] theorem PaleyWienerIcc.toLp_smul {a b : ℝ} (c : ℂ) (f : PaleyWienerIcc a b) :
    (c • f).toLp = c • f.toLp := rfl

@[simp] theorem PaleyWienerIcc.norm_toLp {a b : ℝ} (f : PaleyWienerIcc a b) :
    ‖f.toLp‖ = ‖f‖ := rfl

@[simp] theorem PaleyWienerIcc.inner_toLp {a b : ℝ} (f g : PaleyWienerIcc a b) :
    ⟪f.toLp, g.toLp⟫_ℂ = ⟪f, g⟫_ℂ := rfl

@[simp] theorem PaleyWienerIcc.toLp_inj {a b : ℝ} {f g : PaleyWienerIcc a b} :
    f.toLp = g.toLp ↔ f = g :=
  ⟨PaleyWienerIcc.ext, fun h ↦ by rw [h]⟩

/-- Isometric inclusion `PW_{[a₁, b₁]} →ₗᵢ[ℂ] PW_{[a₂, b₂]}` for `[a₁, b₁] ⊆ [a₂, b₂]`. -/
def PaleyWienerIcc.castLE {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    PaleyWienerIcc a₁ b₁ →ₗᵢ[ℂ] PaleyWienerIcc a₂ b₂ where
  toFun f := ⟨f.toLp, Lp.mem_paleyWienerSubmodule.mpr
    (f.isPaleyWienerOn_toLp.mono (Set.Icc_subset_Icc ha hb))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp] theorem PaleyWienerIcc.toLp_castLE {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    (f : PaleyWienerIcc a₁ b₁) : (PaleyWienerIcc.castLE ha hb f).toLp = f.toLp := by
  unfold PaleyWienerIcc.castLE; rfl

/-- Unitary Fourier isomorphism `PW_{[a, b]} ≃ₗᵢ[ℂ] L²([a, b], ℂ)`. -/
def PaleyWienerIcc.fourierEquiv (a b : ℝ) :
    PaleyWienerIcc a b ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict (Set.Icc a b)) :=
  Lp.paleyWienerFourierEquiv (Set.Icc a b) measurableSet_Icc

theorem PaleyWienerIcc.coeFn_fourierEquiv (a b : ℝ) (f : PaleyWienerIcc a b) :
    ⇑(PaleyWienerIcc.fourierEquiv a b f) =ᵐ[volume.restrict (Set.Icc a b)]
      ⇑(Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) := by
  unfold PaleyWienerIcc.fourierEquiv
  exact Lp.coeFn_paleyWienerFourierEquiv measurableSet_Icc f

/-! ### 2. Entire Fourier–Laplace Extension and `RKHS` Structure -/

/-- Entire Fourier–Laplace extension
`z ↦ ∫ ξ in [a, b], (𝓕 f) ξ * exp (2π i ξ z)` of `f ∈ PW_{[a, b]}` (``). -/
@[expose] def evalEntire {a b : ℝ} (f : PaleyWienerIcc a b) (z : ℂ) : ℂ :=
  ∫ ξ in Set.Icc a b,
    (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) ξ * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z)

theorem evalEntire_def {a b : ℝ} (f : PaleyWienerIcc a b) :
    evalEntire f = fun z : ℂ ↦ ∫ ξ in Set.Icc a b,
      (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) ξ * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z) :=
  rfl

private theorem isPaleyWiener_maxAbs {a b : ℝ} (f : PaleyWienerIcc a b) :
    Lp.IsPaleyWiener (max |a| |b|) f.toLp := by
  rw [Lp.isPaleyWiener_iff]
  filter_upwards [Lp.isPaleyWienerOn_iff.mp f.isPaleyWienerOn_toLp] with ξ hξ hgt
  refine hξ fun hmem ↦ ?_
  have habs : |ξ| ≤ max |a| |b| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le a, le_max_left |a| |b|, hmem.1]
    · linarith [le_abs_self b, le_max_right |a| |b|, hmem.2]
  linarith

/-- On `PaleyWienerIcc a b`, `evalEntire f z` coincides everywhere on `ℂ` with
`Lp.paleyWienerExt (max |a| |b|) f.toLp z`. -/
theorem evalEntire_eq_paleyWienerExt {a b : ℝ} (f : PaleyWienerIcc a b) (z : ℂ) :
    evalEntire f z = Lp.paleyWienerExt (max |a| |b|) f.toLp z := by
  set B : ℝ := max |a| |b|
  have hsub : Set.Icc a b ⊆ Set.Icc (-B) B := fun ξ hξ ↦ by
    rw [Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le a, le_max_left |a| |b|, hξ.1]
    · linarith [le_abs_self b, le_max_right |a| |b|, hξ.2]
  rw [evalEntire, Lp.paleyWienerExt_apply,
    ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [Lp.isPaleyWienerOn_iff.mp f.isPaleyWienerOn_toLp] with ξ hξ
  change ξ ∉ Set.Icc a b → (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) ξ = 0 at hξ
  by_cases h1 : ξ ∈ Set.Icc a b
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (hsub h1)]
    ring_nf
  · rw [Set.indicator_of_notMem h1]
    by_cases h2 : ξ ∈ Set.Icc (-B) B
    · rw [Set.indicator_of_mem h2]
      exact (mul_eq_zero_of_left (hξ h1) _).symm
    · rw [Set.indicator_of_notMem h2]

/-- `evalEntire f` is an entire function on `ℂ`. -/
theorem differentiable_evalEntire {a b : ℝ} (f : PaleyWienerIcc a b) :
    Differentiable ℂ (evalEntire f) := by
  have heq : evalEntire f = Lp.paleyWienerExt (max |a| |b|) f.toLp :=
    funext (evalEntire_eq_paleyWienerExt f)
  rw [heq]
  exact Lp.differentiable_paleyWienerExt (max |a| |b|) f.toLp

/-- `evalEntire f` is continuous on `ℂ`. -/
theorem continuous_evalEntire {a b : ℝ} (f : PaleyWienerIcc a b) :
    Continuous (evalEntire f) :=
  (differentiable_evalEntire f).continuous

/-- Exponential-type bound for `evalEntire f z` (`a ≤ b`). -/
theorem norm_evalEntire_le {a b : ℝ} (hab : a ≤ b) (f : PaleyWienerIcc a b) (z : ℂ) :
    ‖evalEntire f z‖ ≤
      Real.sqrt (b - a) * ‖f‖ * Real.exp (2 * Real.pi * max (-a * z.im) (-b * z.im)) := by
  let M : ℝ := max (-a * z.im) (-b * z.im)
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  set Ff : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ f.toLp
  have hFf_mem : MemLp (Ff : ℝ → ℂ) 2 μ := (Lp.memLp Ff).restrict (Set.Icc a b)
  have hexp_bound : ∀ ξ ∈ Set.Icc a b,
      ‖Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z)‖ ≤ Real.exp (2 * Real.pi * M) := by
    intro ξ hξ
    rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z).re = 2 * Real.pi * (-ξ * z.im) := by
      simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hre, Real.exp_le_exp]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity [Real.pi_pos])
    by_cases hz : 0 ≤ z.im
    · exact (mul_le_mul_of_nonneg_right (neg_le_neg hξ.1) hz).trans (le_max_left _ _)
    · push Not at hz
      have h1 : -ξ * z.im ≤ -b * z.im := by nlinarith [hξ.2]
      exact h1.trans (le_max_right _ _)
  let ψ : ℝ → ℂ := fun ξ ↦ star (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z))
  have hψ_bound : ∀ᵐ ξ ∂μ, ‖ψ ξ‖ ≤ Real.exp (2 * Real.pi * M) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    dsimp only [ψ]
    rw [norm_star]
    exact hexp_bound ξ hξ
  have hψ_mem : MemLp ψ 2 μ :=
    MemLp.of_bound (by unfold ψ; fun_prop) (Real.exp (2 * Real.pi * M)) hψ_bound
  let g₁ : Lp ℂ 2 μ := hFf_mem.toLp (Ff : ℝ → ℂ)
  let g₂ : Lp ℂ 2 μ := hψ_mem.toLp ψ
  have hinner : ⟪g₂, g₁⟫_ℂ = evalEntire f z := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hψ_mem.coeFn_toLp, hFf_mem.coeFn_toLp] with ξ h1 h2
    rw [h1, h2, RCLike.inner_apply, ← RCLike.star_def, star_star]
  have hcs : ‖evalEntire f z‖ ≤ ‖g₂‖ * ‖g₁‖ := by
    rw [← hinner]
    exact norm_inner_le_norm g₂ g₁
  have hg₁_norm : ‖g₁‖ ≤ ‖f‖ := by
    rw [Lp.norm_toLp, ← PaleyWienerIcc.norm_toLp, ← Lp.norm_fourier_eq f.toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top Ff)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hg₂_norm : ‖g₂‖ ≤ Real.sqrt (b - a) * Real.exp (2 * Real.pi * M) := by
    rw [Lp.norm_toLp]
    have hvol : μ Set.univ = ENNReal.ofReal (b - a) := by
      simp [μ, Real.volume_Icc]
    have heLp : eLpNorm ψ 2 μ ≤
        ENNReal.ofReal (Real.exp (2 * Real.pi * M)) * (μ Set.univ) ^ (1 / (2 : ℝ)) :=
      (eLpNorm_le_of_ae_bound (by unfold ψ; fun_prop) hψ_bound).trans_eq (by norm_num [mul_comm])
    have hrhs :
        (ENNReal.ofReal (Real.exp (2 * Real.pi * M)) * (μ Set.univ) ^ (1 / (2 : ℝ))).toReal =
          Real.sqrt (b - a) * Real.exp (2 * Real.pi * M) := by
      rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
        ← Real.sqrt_eq_rpow, mul_comm]
    rw [← hrhs]
    exact ENNReal.toReal_mono (by
      rw [hvol]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)) heLp
  calc ‖evalEntire f z‖
      ≤ ‖g₂‖ * ‖g₁‖ := hcs
    _ ≤ (Real.sqrt (b - a) * Real.exp (2 * Real.pi * M)) * ‖f‖ :=
        mul_le_mul hg₂_norm hg₁_norm (norm_nonneg _) (by positivity)
    _ = Real.sqrt (b - a) * ‖f‖ * Real.exp (2 * Real.pi * M) := by ring

/-- On `ℝ`, `evalEntire f (x : ℂ)` is a.e. equal to `(f.toLp : ℝ → ℂ) x`. -/
theorem coeFn_toLp_ae_eq_evalEntire {a b : ℝ} (f : PaleyWienerIcc a b) :
    (f.toLp : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ evalEntire f (x : ℂ) := by
  filter_upwards [(isPaleyWiener_maxAbs f).coeFn_ae_eq_paleyWienerExt] with x hx
  rw [hx, evalEntire_eq_paleyWienerExt]

/-- Uniqueness from real-line samples. -/
theorem ext_evalEntire_real {a b : ℝ} {f g : PaleyWienerIcc a b}
    (h : ∀ x : ℝ, evalEntire f (x : ℂ) = evalEntire g (x : ℂ)) : f = g := by
  apply PaleyWienerIcc.ext
  apply Lp.ext
  filter_upwards [coeFn_toLp_ae_eq_evalEntire f, coeFn_toLp_ae_eq_evalEntire g] with x hf hg
  rw [hf, hg, h x]

/-- Uniqueness from complex-plane values. -/
theorem ext_evalEntire {a b : ℝ} {f g : PaleyWienerIcc a b}
    (h : ∀ z : ℂ, evalEntire f z = evalEntire g z) : f = g :=
  ext_evalEntire_real fun x ↦ h (x : ℂ)

/-- Point-evaluation continuous linear functional `f ↦ evalEntire f z` on `PaleyWienerIcc a b`. -/
def evalEntirePointCLM (a b : ℝ) (z : ℂ) : PaleyWienerIcc a b →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ evalEntire f z
      map_add' := fun f g ↦ by
        rw [evalEntire_eq_paleyWienerExt, PaleyWienerIcc.toLp_add,
          evalEntire_eq_paleyWienerExt, evalEntire_eq_paleyWienerExt,
          Lp.paleyWienerExt_apply, Lp.paleyWienerExt_apply, Lp.paleyWienerExt_apply]
        set B := max |a| |b|
        have hF : (Lp.fourierTransformₗᵢ ℝ ℂ (f.toLp + g.toLp) : ℝ → ℂ) =ᵐ[volume]
            (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp : ℝ → ℂ) +
            (Lp.fourierTransformₗᵢ ℝ ℂ g.toLp : ℝ → ℂ) := by
          rw [(Lp.fourierTransformₗᵢ ℝ ℂ).map_add]
          exact Lp.coeFn_add _ _
        have h1 : IntegrableOn (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) ξ *
            Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))) (Set.Icc (-B) B) volume := by
          have hmem : MemLp (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))) 2
              (volume.restrict (Set.Icc (-B) B)) := by
            refine MemLp.of_bound (by fun_prop) (Real.exp (2 * Real.pi * B * |z.im|)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
            rw [Complex.norm_exp]
            have hre : (2 * (Real.pi : ℂ) * Complex.I * z * (ξ : ℂ)).re =
                -(2 * Real.pi * z.im * ξ) := by
              simp [Complex.mul_re, Complex.mul_im]
            rw [hre, Real.exp_le_exp]
            have h1 : |ξ| ≤ B := abs_le.mpr hξ
            nlinarith [Real.pi_pos, neg_abs_le (z.im * ξ), abs_mul z.im ξ,
              mul_le_mul_of_nonneg_left h1 (abs_nonneg z.im)]
          exact ((Lp.memLp _).restrict (Set.Icc (-B) B)).integrable_mul hmem
        have h2 : IntegrableOn (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ g.toLp) ξ *
            Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))) (Set.Icc (-B) B) volume := by
          have hmem : MemLp (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * z * (ξ : ℂ))) 2
              (volume.restrict (Set.Icc (-B) B)) := by
            refine MemLp.of_bound (by fun_prop) (Real.exp (2 * Real.pi * B * |z.im|)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
            rw [Complex.norm_exp]
            have hre : (2 * (Real.pi : ℂ) * Complex.I * z * (ξ : ℂ)).re =
                -(2 * Real.pi * z.im * ξ) := by
              simp [Complex.mul_re, Complex.mul_im]
            rw [hre, Real.exp_le_exp]
            have h1 : |ξ| ≤ B := abs_le.mpr hξ
            nlinarith [Real.pi_pos, neg_abs_le (z.im * ξ), abs_mul z.im ξ,
              mul_le_mul_of_nonneg_left h1 (abs_nonneg z.im)]
          exact ((Lp.memLp _).restrict (Set.Icc (-B) B)).integrable_mul hmem
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hF] with ξ hξ
        rw [hξ, Pi.add_apply, add_mul]
      map_smul' := fun c f ↦ by
        rw [evalEntire_eq_paleyWienerExt, PaleyWienerIcc.toLp_smul,
          evalEntire_eq_paleyWienerExt, Lp.paleyWienerExt_apply, Lp.paleyWienerExt_apply,
          RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        have hF : (Lp.fourierTransformₗᵢ ℝ ℂ (c • f.toLp) : ℝ → ℂ) =ᵐ[volume]
            c • (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp : ℝ → ℂ) := by
          rw [(Lp.fourierTransformₗᵢ ℝ ℂ).map_smul]
          exact Lp.coeFn_smul c _
        filter_upwards [ae_restrict_of_ae hF] with ξ hξ
        rw [hξ, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    (Real.sqrt (2 * max |a| |b|) * Real.exp (2 * Real.pi * max |a| |b| * |z.im|))
    (fun f ↦ by
      change ‖evalEntire f z‖ ≤ _
      rw [evalEntire_eq_paleyWienerExt]
      have hB : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
      exact (Lp.norm_paleyWienerExt_le hB f.toLp z).trans_eq
        (by rw [PaleyWienerIcc.norm_toLp]; ring))

theorem evalEntirePointCLM_apply (a b : ℝ) (z : ℂ) (f : PaleyWienerIcc a b) :
    evalEntirePointCLM a b z f = evalEntire f z := by
  unfold evalEntirePointCLM
  exact LinearMap.mkContinuous_apply _ _ _ f

/-- Reproducing kernel Hilbert space structure on `PaleyWienerIcc a b` over `ℂ`,
coercing each `f : PaleyWienerIcc a b` to its entire Fourier–Laplace extension `evalEntire f`. -/
instance instRKHSPaleyWienerIcc (a b : ℝ) : RKHS ℂ (PaleyWienerIcc a b) ℂ ℂ where
  coeCLM := ContinuousLinearMap.pi (evalEntirePointCLM a b)
  coeCLM_injective _ _ h := ext_evalEntire fun z ↦ by
    have hz := congr_fun h z
    rwa [ContinuousLinearMap.pi_apply, ContinuousLinearMap.pi_apply,
      evalEntirePointCLM_apply, evalEntirePointCLM_apply] at hz

@[simp] theorem PaleyWienerIcc.coe_apply {a b : ℝ} (f : PaleyWienerIcc a b) (z : ℂ) :
    (f : ℂ → ℂ) z = evalEntire f z := by
  change (ContinuousLinearMap.pi (evalEntirePointCLM a b) f) z = evalEntire f z
  rw [ContinuousLinearMap.pi_apply, evalEntirePointCLM_apply]

theorem PaleyWienerIcc.zero_apply (a b : ℝ) (z : ℂ) :
    (0 : PaleyWienerIcc a b) z = 0 := by
  rw [PaleyWienerIcc.coe_apply]
  exact map_zero (evalEntirePointCLM a b z)

theorem PaleyWienerIcc.add_apply {a b : ℝ} (f g : PaleyWienerIcc a b) (z : ℂ) :
    (f + g) z = f z + g z := by
  rw [PaleyWienerIcc.coe_apply, PaleyWienerIcc.coe_apply, PaleyWienerIcc.coe_apply]
  exact map_add (evalEntirePointCLM a b z) f g

theorem PaleyWienerIcc.sub_apply {a b : ℝ} (f g : PaleyWienerIcc a b) (z : ℂ) :
    (f - g) z = f z - g z := by
  rw [PaleyWienerIcc.coe_apply, PaleyWienerIcc.coe_apply, PaleyWienerIcc.coe_apply]
  exact map_sub (evalEntirePointCLM a b z) f g

theorem PaleyWienerIcc.neg_apply {a b : ℝ} (f : PaleyWienerIcc a b) (z : ℂ) :
    (-f) z = -f z := by
  rw [PaleyWienerIcc.coe_apply, PaleyWienerIcc.coe_apply]
  exact map_neg (evalEntirePointCLM a b z) f

theorem PaleyWienerIcc.smul_apply {a b : ℝ} (c : ℂ) (f : PaleyWienerIcc a b) (z : ℂ) :
    (c • f) z = c * f z := by
  rw [PaleyWienerIcc.coe_apply, PaleyWienerIcc.coe_apply]
  exact map_smul (evalEntirePointCLM a b z) c f

theorem PaleyWienerIcc.castLE_apply {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂)
    (f : PaleyWienerIcc a₁ b₁) (z : ℂ) :
    (PaleyWienerIcc.castLE ha hb f) z = f z := by
  rw [PaleyWienerIcc.coe_apply, PaleyWienerIcc.coe_apply, evalEntire, evalEntire,
    PaleyWienerIcc.toLp_castLE,
    ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [Lp.isPaleyWienerOn_iff.mp f.isPaleyWienerOn_toLp] with ξ hξ
  by_cases h1 : ξ ∈ Set.Icc a₁ b₁
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.Icc_subset_Icc ha hb h1)]
  · rw [Set.indicator_of_notMem h1]
    by_cases h2 : ξ ∈ Set.Icc a₂ b₂
    · rw [Set.indicator_of_mem h2]
      exact mul_eq_zero_of_left (hξ h1) _
    · rw [Set.indicator_of_notMem h2]

/-- Definition 1 (``): for `0 < β` and `f : PaleyWienerIcc 0 β`,
`f z = ∫ ξ in 0..β, exp (2π i ξ z) * (𝓕 f.toLp) ξ`. -/
theorem apply_eq_intervalIntegral_zero_beta {β : ℝ} (hβ : 0 < β)
    (f : PaleyWienerIcc 0 β) (z : ℂ) :
    f z = ∫ ξ in (0 : ℝ)..β,
      Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z) *
        (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) ξ := by
  rw [PaleyWienerIcc.coe_apply, evalEntire, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hβ.le]
  refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
  ring

/-! ### 3. Modulation-Shift, Vertical-Shift, and Reflection-Modulation Symmetries -/

private theorem fourier_modulateLp_ae (μ : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp μ g)) =ᵐ[volume]
      fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ g) (ξ - μ) := by
  have h0 : Gabor.modulateLp μ g = Gabor.timeFreqShiftLp 0 μ g := by
    rw [Gabor.timeFreqShiftLp_apply, Gabor.translateLp_zero]
  rw [h0, Gabor.fourierTransform_timeFreqShiftLp]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul, neg_zero,
    Gabor.timeFreqShiftLp_apply, Gabor.modulateLp_zero]
  filter_upwards [Gabor.coeFn_translateLp μ (Lp.fourierTransformₗᵢ ℝ ℂ g)] with ξ hξ
  rw [hξ, Gabor.translateFun_apply]

private theorem isPaleyWienerOn_Icc_shift (μ β : ℝ) {g : Lp ℂ 2 (volume : Measure ℝ)}
    (hg : Lp.IsPaleyWienerOn (Set.Icc μ (μ + β)) g) :
    Lp.IsPaleyWienerOn (Set.Icc 0 β) (Gabor.modulateLp (-μ) g) := by
  rw [Lp.isPaleyWienerOn_iff] at hg ⊢
  have hshift : ∀ᵐ ξ ∂volume, ξ - (-μ) ∉ Set.Icc μ (μ + β) →
      (Lp.fourierTransformₗᵢ ℝ ℂ g) (ξ - (-μ)) = 0 := by
    have hcomp : MeasurePreserving (fun ξ : ℝ ↦ ξ - (-μ)) volume volume :=
      measurePreserving_sub_right volume (-μ)
    exact hcomp.quasiMeasurePreserving.ae hg
  filter_upwards [fourier_modulateLp_ae (-μ) g, hshift] with ξ h1 h2 hnot
  change (Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp (-μ) g)) ξ = 0
  rw [h1]
  refine h2 fun hmem ↦ hnot ?_
  rw [Set.mem_Icc] at hmem ⊢
  constructor <;> linarith [hmem.1, hmem.2]

private theorem isPaleyWienerOn_Icc_unshift (μ β : ℝ) {h : Lp ℂ 2 (volume : Measure ℝ)}
    (hh : Lp.IsPaleyWienerOn (Set.Icc 0 β) h) :
    Lp.IsPaleyWienerOn (Set.Icc μ (μ + β)) (Gabor.modulateLp μ h) := by
  rw [Lp.isPaleyWienerOn_iff] at hh ⊢
  have hshift : ∀ᵐ ξ ∂volume, ξ - μ ∉ Set.Icc 0 β →
      (Lp.fourierTransformₗᵢ ℝ ℂ h) (ξ - μ) = 0 := by
    have hcomp : MeasurePreserving (fun ξ : ℝ ↦ ξ - μ) volume volume :=
      measurePreserving_sub_right volume μ
    exact hcomp.quasiMeasurePreserving.ae hh
  filter_upwards [fourier_modulateLp_ae μ h, hshift] with ξ h1 h2 hnot
  change (Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp μ h)) ξ = 0
  rw [h1]
  refine h2 fun hmem ↦ hnot ?_
  rw [Set.mem_Icc] at hmem ⊢
  constructor <;> linarith [hmem.1, hmem.2]

/-- Isometric modulation-shift equivalence `PW_{[μ, μ + β]} ≃ₗᵢ[ℂ] PW_{[0, β]}`:
`f ↦ e^{-2π i μ ·} f`. -/
def modulateShiftEquiv (μ β : ℝ) : PaleyWienerIcc μ (μ + β) ≃ₗᵢ[ℂ] PaleyWienerIcc 0 β where
  toFun f := ⟨Gabor.modulateLp (-μ) f.toLp,
    Lp.mem_paleyWienerSubmodule.mpr (isPaleyWienerOn_Icc_shift μ β f.isPaleyWienerOn_toLp)⟩
  map_add' _ _ := Subtype.ext ((Gabor.modulateLp (-μ)).map_add _ _)
  map_smul' _ _ := Subtype.ext ((Gabor.modulateLp (-μ)).map_smul _ _)
  invFun h := ⟨Gabor.modulateLp μ h.toLp,
    Lp.mem_paleyWienerSubmodule.mpr (isPaleyWienerOn_Icc_unshift μ β h.isPaleyWienerOn_toLp)⟩
  left_inv f := Subtype.ext (by
    change Gabor.modulateLp μ (Gabor.modulateLp (-μ) f.toLp) = f.toLp
    rw [← Gabor.modulateLp_add, add_neg_cancel, Gabor.modulateLp_zero])
  right_inv h := Subtype.ext (by
    change Gabor.modulateLp (-μ) (Gabor.modulateLp μ h.toLp) = h.toLp
    rw [← Gabor.modulateLp_add, neg_add_cancel, Gabor.modulateLp_zero])
  norm_map' f := (Gabor.modulateLp (-μ)).norm_map f.toLp

@[simp] theorem toLp_modulateShiftEquiv (μ β : ℝ) (f : PaleyWienerIcc μ (μ + β)) :
    (modulateShiftEquiv μ β f).toLp = Gabor.modulateLp (-μ) f.toLp := by
  unfold modulateShiftEquiv; rfl

@[simp] theorem toLp_modulateShiftEquiv_symm (μ β : ℝ) (h : PaleyWienerIcc 0 β) :
    ((modulateShiftEquiv μ β).symm h).toLp = Gabor.modulateLp μ h.toLp := by
  unfold modulateShiftEquiv; rfl

/-- Pointwise entire evaluation of `modulateShiftEquiv μ β f`:
`(modulateShiftEquiv μ β f) z = exp (-2π i μ z) * f z`. -/
theorem modulateShiftEquiv_apply (μ β : ℝ) (f : PaleyWienerIcc μ (μ + β)) (z : ℂ) :
    (modulateShiftEquiv μ β f) z =
      Complex.exp (-2 * Real.pi * Complex.I * (μ : ℂ) * z) * f z := by
  rw [PaleyWienerIcc.coe_apply, PaleyWienerIcc.coe_apply,
    evalEntire, evalEntire, toLp_modulateShiftEquiv]
  have h1 : ∫ ξ in Set.Icc (0 : ℝ) β,
      (Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.modulateLp (-μ) f.toLp)) ξ *
        Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z) =
      ∫ ξ in Set.Icc (0 : ℝ) β,
        (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) (ξ + μ) *
          Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (fourier_modulateLp_ae (-μ) f.toLp)] with ξ hξ
    rw [hξ, sub_neg_eq_add]
  rw [h1, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_const_mul,
    ← integral_add_right_eq_self (fun η : ℝ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (μ : ℂ) * z) *
        ((Set.Icc μ (μ + β)).indicator
          (fun t : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) t *
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z)) η)) μ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  by_cases hξ : ξ ∈ Set.Icc (0 : ℝ) β
  · have hξ' : ξ + μ ∈ Set.Icc μ (μ + β) := by
      rw [Set.mem_Icc] at hξ ⊢; constructor <;> linarith [hξ.1, hξ.2]
    rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ', Complex.ofReal_add]
    have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ) * z) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) + (μ : ℂ)) * z) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) (ξ + μ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z)
        = (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) (ξ + μ) *
            (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ) * z) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) + (μ : ℂ)) * z)) := by
            rw [hexp]
      _ = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ) * z) *
            ((Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) (ξ + μ) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ) + (μ : ℂ)) * z)) := by ring
  · have hξ' : ξ + μ ∉ Set.Icc μ (μ + β) := by
      intro hm; apply hξ; rw [Set.mem_Icc] at hm ⊢; constructor <;> linarith [hm.1, hm.2]
    rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ', mul_zero]

private def verticalShiftMultiplier (w : ℂ) (ξ : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * w * (ξ : ℂ))

private theorem norm_verticalShiftMultiplier_le {β : ℝ} (w : ℂ) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) β) :
    ‖verticalShiftMultiplier w ξ‖ ≤ Real.exp (2 * Real.pi * |w.re| * β) := by
  rw [verticalShiftMultiplier, Complex.norm_exp]
  have hre : (-2 * (Real.pi : ℂ) * w * (ξ : ℂ)).re = -2 * Real.pi * w.re * ξ := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_le_exp]
  have h1 : -w.re * ξ ≤ |w.re| * β := by
    calc -w.re * ξ ≤ |w.re| * ξ := mul_le_mul_of_nonneg_right (neg_le_abs w.re) hξ.1
      _ ≤ |w.re| * β := mul_le_mul_of_nonneg_left hξ.2 (abs_nonneg w.re)
  nlinarith [Real.pi_pos]

private def verticalShiftSymbolLp (β : ℝ) (w : ℂ) :
    Lp ℂ ∞ (volume.restrict (Set.Icc (0 : ℝ) β)) :=
  (MemLp.of_bound (μ := volume.restrict (Set.Icc (0 : ℝ) β))
    (by unfold verticalShiftMultiplier; fun_prop)
    (Real.exp (2 * Real.pi * |w.re| * max β 0))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
      have hβ : 0 ≤ β := hξ.1.trans hξ.2
      simpa [max_eq_left hβ] using norm_verticalShiftMultiplier_le w hξ)).toLp
    (verticalShiftMultiplier w)

private theorem norm_verticalShiftSymbolLp_le (β : ℝ) (w : ℂ) :
    ‖verticalShiftSymbolLp β w‖ ≤ Real.exp (2 * Real.pi * |w.re| * β) := by
  rw [verticalShiftSymbolLp, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  have hbound : eLpNorm (verticalShiftMultiplier w) ∞ (volume.restrict (Set.Icc (0 : ℝ) β)) ≤
      ENNReal.ofReal (Real.exp (2 * Real.pi * |w.re| * β)) := by
    refine (eLpNorm_le_of_ae_bound (p := ∞) (μ := volume.restrict (Set.Icc (0 : ℝ) β))
      (f := verticalShiftMultiplier w) (C := Real.exp (2 * Real.pi * |w.re| * β))
      (by unfold verticalShiftMultiplier; fun_prop) ?_).trans_eq (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    exact norm_verticalShiftMultiplier_le w hξ
  have hrhs : (ENNReal.ofReal (Real.exp (2 * Real.pi * |w.re| * β))).toReal =
      Real.exp (2 * Real.pi * |w.re| * β) :=
    ENNReal.toReal_ofReal (Real.exp_nonneg _)
  rw [← hrhs]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

private def verticalShiftCLM (β : ℝ) (w : ℂ) : PaleyWienerIcc 0 β →L[ℂ] PaleyWienerIcc 0 β :=
  ((PaleyWienerIcc.fourierEquiv 0 β).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((Lp.multiplicationOperator (verticalShiftSymbolLp β w)).comp
      (PaleyWienerIcc.fourierEquiv 0 β).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem verticalShiftCLM_comp (β : ℝ) (w₁ w₂ : ℂ) :
    (verticalShiftCLM β w₁).comp (verticalShiftCLM β w₂) = verticalShiftCLM β (w₁ + w₂) := by
  ext h : 1
  apply (PaleyWienerIcc.fourierEquiv 0 β).injective
  simp only [verticalShiftCLM, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  have h1 := Lp.multiplicationOperator_ae (verticalShiftSymbolLp β w₁)
    (Lp.multiplicationOperator (verticalShiftSymbolLp β w₂) (PaleyWienerIcc.fourierEquiv 0 β h))
  have h2 := Lp.multiplicationOperator_ae (verticalShiftSymbolLp β w₂)
    (PaleyWienerIcc.fourierEquiv 0 β h)
  have h3 := Lp.multiplicationOperator_ae (verticalShiftSymbolLp β (w₁ + w₂))
    (PaleyWienerIcc.fourierEquiv 0 β h)
  have hs1 : (verticalShiftSymbolLp β w₁ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) β)]
      verticalShiftMultiplier w₁ := MemLp.coeFn_toLp _
  have hs2 : (verticalShiftSymbolLp β w₂ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) β)]
      verticalShiftMultiplier w₂ := MemLp.coeFn_toLp _
  have hs3 : (verticalShiftSymbolLp β (w₁ + w₂) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) β)]
      verticalShiftMultiplier (w₁ + w₂) := MemLp.coeFn_toLp _
  filter_upwards [h1, h2, h3, hs1, hs2, hs3] with ξ a1 a2 a3 b1 b2 b3
  rw [a1, a2, a3, b1, b2, b3]
  simp only [smul_eq_mul, verticalShiftMultiplier, ← mul_assoc, ← Complex.exp_add]
  congr 2
  ring

private theorem verticalShiftCLM_zero (β : ℝ) :
    verticalShiftCLM β 0 = ContinuousLinearMap.id ℂ (PaleyWienerIcc 0 β) := by
  ext h : 1
  apply (PaleyWienerIcc.fourierEquiv 0 β).injective
  simp only [verticalShiftCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  have h1 := Lp.multiplicationOperator_ae (verticalShiftSymbolLp β 0)
    (PaleyWienerIcc.fourierEquiv 0 β h)
  have hs1 : (verticalShiftSymbolLp β 0 : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) β)]
      verticalShiftMultiplier 0 := MemLp.coeFn_toLp _
  filter_upwards [h1, hs1] with ξ a1 b1
  rw [a1, b1]
  simp [verticalShiftMultiplier]

/-- Vertical shift operator `V_w : PW_{[0, β]} ≃L[ℂ] PW_{[0, β]}` satisfying
`(V_w h) z = h (z + i w)` for all `z : ℂ`. -/
def verticalShift (β : ℝ) (w : ℂ) : PaleyWienerIcc 0 β ≃L[ℂ] PaleyWienerIcc 0 β :=
  { verticalShiftCLM β w with
    invFun := verticalShiftCLM β (-w)
    left_inv := fun h ↦ by
      have hc := congrFun (congrArg DFunLike.coe (verticalShiftCLM_comp β (-w) w)) h
      simpa [neg_add_cancel, verticalShiftCLM_zero] using hc
    right_inv := fun h ↦ by
      have hc := congrFun (congrArg DFunLike.coe (verticalShiftCLM_comp β w (-w))) h
      simpa [add_neg_cancel, verticalShiftCLM_zero] using hc
    continuous_toFun := (verticalShiftCLM β w).continuous
    continuous_invFun := (verticalShiftCLM β (-w)).continuous }

/-- Pointwise evaluation `(verticalShift β w h) z = h (z + i w)` for all `z : ℂ`. -/
theorem verticalShift_apply (β : ℝ) (w : ℂ) (h : PaleyWienerIcc 0 β) (z : ℂ) :
    (verticalShift β w h) z = h (z + Complex.I * w) := by
  rw [PaleyWienerIcc.coe_apply, PaleyWienerIcc.coe_apply, evalEntire, evalEntire]
  have hF :
      ⇑(Lp.fourierTransformₗᵢ ℝ ℂ (verticalShift β w h).toLp) =ᵐ[volume.restrict (Set.Icc 0 β)]
        fun ξ : ℝ ↦ verticalShiftMultiplier w ξ * (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) ξ := by
    have h1 := (PaleyWienerIcc.coeFn_fourierEquiv 0 β (verticalShift β w h)).symm
    have h2 : PaleyWienerIcc.fourierEquiv 0 β (verticalShift β w h) =
        Lp.multiplicationOperator (verticalShiftSymbolLp β w)
          (PaleyWienerIcc.fourierEquiv 0 β h) := by
      change PaleyWienerIcc.fourierEquiv 0 β (verticalShiftCLM β w h) = _
      simp [verticalShiftCLM]
    have h3 := Lp.multiplicationOperator_ae (verticalShiftSymbolLp β w)
      (PaleyWienerIcc.fourierEquiv 0 β h)
    have hs : (verticalShiftSymbolLp β w : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) β)]
        verticalShiftMultiplier w := MemLp.coeFn_toLp _
    filter_upwards [h1, h3, hs, PaleyWienerIcc.coeFn_fourierEquiv 0 β h] with ξ ha hb hc hd
    rw [ha, h2, hb, hc, hd, smul_eq_mul]
  refine integral_congr_ae ?_
  filter_upwards [hF] with ξ hξ
  rw [hξ, verticalShiftMultiplier]
  have hexp : Complex.exp (-2 * (Real.pi : ℂ) * w * (ξ : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (z + Complex.I * w)) := by
    rw [← Complex.exp_add]
    congr 1
    calc -2 * (Real.pi : ℂ) * w * (ξ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z
        = 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z +
            2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (ξ : ℂ) * w := by
          rw [Complex.I_mul_I]; ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (z + Complex.I * w) := by ring
  calc Complex.exp (-2 * (Real.pi : ℂ) * w * (ξ : ℂ)) * (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) ξ *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z)
      = (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) ξ *
          (Complex.exp (-2 * (Real.pi : ℂ) * w * (ξ : ℂ)) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * z)) := by ring
    _ = (Lp.fourierTransformₗᵢ ℝ ℂ h.toLp) ξ *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (z + Complex.I * w)) := by
        rw [hexp]

/-- Upper `L²` norm bound for `verticalShift β w`. -/
theorem norm_verticalShift_le (β : ℝ) (w : ℂ) (h : PaleyWienerIcc 0 β) :
    ‖verticalShift β w h‖ ≤ Real.exp (2 * Real.pi * |w.re| * β) * ‖h‖ := by
  have heq : ‖verticalShift β w h‖ =
      ‖PaleyWienerIcc.fourierEquiv 0 β (verticalShift β w h)‖ :=
    ((PaleyWienerIcc.fourierEquiv 0 β).norm_map _).symm
  rw [heq]
  have h2 : PaleyWienerIcc.fourierEquiv 0 β (verticalShift β w h) =
      Lp.multiplicationOperator (verticalShiftSymbolLp β w)
        (PaleyWienerIcc.fourierEquiv 0 β h) := by
    change PaleyWienerIcc.fourierEquiv 0 β (verticalShiftCLM β w h) = _
    simp [verticalShiftCLM]
  rw [h2]
  have hle := Lp.norm_multiplicationOperator_apply_le (verticalShiftSymbolLp β w)
    (PaleyWienerIcc.fourierEquiv 0 β h)
  rw [(PaleyWienerIcc.fourierEquiv 0 β).norm_map] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right (norm_verticalShiftSymbolLp_le β w) (norm_nonneg h))

/-- Lower `L²` norm bound for `verticalShift β w`. -/
theorem exp_neg_mul_norm_le_verticalShift (β : ℝ) (w : ℂ) (h : PaleyWienerIcc 0 β) :
    Real.exp (-2 * Real.pi * |w.re| * β) * ‖h‖ ≤ ‖verticalShift β w h‖ := by
  have hinv : verticalShift β (-w) (verticalShift β w h) = h := by
    change verticalShiftCLM β (-w) (verticalShiftCLM β w h) = h
    have hc := congrFun (congrArg DFunLike.coe (verticalShiftCLM_comp β (-w) w)) h
    simpa [neg_add_cancel, verticalShiftCLM_zero] using hc
  have hup := norm_verticalShift_le β (-w) (verticalShift β w h)
  rw [hinv, Complex.neg_re, abs_neg] at hup
  have hexp_pos : 0 < Real.exp (2 * Real.pi * |w.re| * β) := Real.exp_pos _
  calc Real.exp (-2 * Real.pi * |w.re| * β) * ‖h‖
      ≤ Real.exp (-2 * Real.pi * |w.re| * β) *
          (Real.exp (2 * Real.pi * |w.re| * β) * ‖verticalShift β w h‖) := by gcongr
    _ = (Real.exp (-2 * Real.pi * |w.re| * β) * Real.exp (2 * Real.pi * |w.re| * β)) *
          ‖verticalShift β w h‖ := by ring
    _ = ‖verticalShift β w h‖ := by
        rw [← Real.exp_add]
        have hz : -2 * Real.pi * |w.re| * β + 2 * Real.pi * |w.re| * β = 0 := by ring
        rw [hz, Real.exp_zero, one_mul]

private def negTimeEquiv : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (Measure.measurePreserving_neg volume) (Measure.measurePreserving_neg volume)
    (Filter.Eventually.of_forall fun _ ↦ neg_neg _)

private theorem coeFn_negTimeEquiv (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (negTimeEquiv f : ℝ → ℂ) =ᵐ[volume] fun t : ℝ ↦ f (-t) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (Measure.measurePreserving_neg volume) (Measure.measurePreserving_neg volume)
    (Filter.Eventually.of_forall fun _ ↦ neg_neg _) f

private theorem negTimeEquiv_negTimeEquiv (f : Lp ℂ 2 (volume : Measure ℝ)) :
    negTimeEquiv (negTimeEquiv f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_negTimeEquiv (negTimeEquiv f),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (coeFn_negTimeEquiv f)]
    with t h1 h2
  rw [h1, h2, neg_neg]

private theorem coeFn_fourier_negTimeEquiv (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(Lp.fourierTransformₗᵢ ℝ ℂ (negTimeEquiv f)) =ᵐ[volume]
      fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f) (-ξ) := by
  have h1 : negTimeEquiv f = Lp.dilateLinearIsometryEquiv ℝ ℂ (-1 : ℝ) (by norm_num) f := by
    apply Lp.ext
    filter_upwards [coeFn_negTimeEquiv f,
      Lp.coeFn_dilateLinearIsometryEquiv (-1 : ℝ) (by norm_num) f] with t a b
    rw [a, b]
    simp
  rw [h1, Lp.fourierTransform_dilateLinearIsometryEquiv]
  have h2 := Lp.coeFn_dilateLinearIsometryEquiv
    (-1 : ℝ)⁻¹ (inv_ne_zero (by norm_num)) (Lp.fourierTransformₗᵢ ℝ ℂ f)
  filter_upwards [h2] with ξ hξ
  rw [hξ]
  simp

private theorem isPaleyWienerOn_neg_Icc (β : ℝ) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Lp.IsPaleyWienerOn (Set.Icc 0 β) f) :
    Lp.IsPaleyWienerOn (Set.Icc (-β) (-β + β)) (negTimeEquiv f) := by
  rw [Lp.isPaleyWienerOn_iff] at hf ⊢
  have hcomp : MeasurePreserving (fun ξ : ℝ ↦ -ξ) volume volume := Measure.measurePreserving_neg _
  filter_upwards [coeFn_fourier_negTimeEquiv f, hcomp.quasiMeasurePreserving.ae hf]
    with ξ h1 h2 hnot
  change (Lp.fourierTransformₗᵢ ℝ ℂ (negTimeEquiv f)) ξ = 0
  rw [h1]
  refine h2 fun hmem ↦ hnot ?_
  rw [Set.mem_Icc] at hmem ⊢
  constructor <;> linarith [hmem.1, hmem.2]

private def negBandEquiv (β : ℝ) :
    PaleyWienerIcc 0 β ≃ₗᵢ[ℂ] PaleyWienerIcc (-β) (-β + β) where
  toFun f := ⟨negTimeEquiv f.toLp,
    Lp.mem_paleyWienerSubmodule.mpr (isPaleyWienerOn_neg_Icc β f.isPaleyWienerOn_toLp)⟩
  map_add' _ _ := Subtype.ext (negTimeEquiv.map_add _ _)
  map_smul' _ _ := Subtype.ext (negTimeEquiv.map_smul _ _)
  invFun g := ⟨negTimeEquiv g.toLp, by
    rw [Lp.mem_paleyWienerSubmodule, Lp.isPaleyWienerOn_iff]
    have hg := Lp.isPaleyWienerOn_iff.mp g.isPaleyWienerOn_toLp
    have hcomp : MeasurePreserving (fun ξ : ℝ ↦ -ξ) volume volume :=
      Measure.measurePreserving_neg _
    filter_upwards [coeFn_fourier_negTimeEquiv g.toLp,
      hcomp.quasiMeasurePreserving.ae hg] with ξ h1 h2 hnot
    change (Lp.fourierTransformₗᵢ ℝ ℂ (negTimeEquiv g.toLp)) ξ = 0
    rw [h1]
    refine h2 fun hmem ↦ hnot ?_
    rw [Set.mem_Icc] at hmem ⊢
    constructor <;> linarith [hmem.1, hmem.2]⟩
  left_inv f := Subtype.ext (negTimeEquiv_negTimeEquiv f.toLp)
  right_inv g := Subtype.ext (negTimeEquiv_negTimeEquiv g.toLp)
  norm_map' f := negTimeEquiv.norm_map f.toLp

/-- Isometric reflection-modulation equivalence `PW_{[0, β]} ≃ₗᵢ[ℂ] PW_{[0, β]}`:
`f ↦ (z ↦ exp (2π i β z) * f (-z))`. -/
def reflectModEquiv (β : ℝ) : PaleyWienerIcc 0 β ≃ₗᵢ[ℂ] PaleyWienerIcc 0 β :=
  (negBandEquiv β).trans (modulateShiftEquiv (-β) β)

/-- Pointwise evaluation `(reflectModEquiv β f) z = exp (2π i β z) * f (-z)` for all `z : ℂ`. -/
theorem reflectModEquiv_apply (β : ℝ) (f : PaleyWienerIcc 0 β) (z : ℂ) :
    (reflectModEquiv β f) z =
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * z) * f (-z) := by
  rw [reflectModEquiv, LinearIsometryEquiv.trans_apply, modulateShiftEquiv_apply]
  have hneg : ((negBandEquiv β f) z) = f (-z) := by
    rw [PaleyWienerIcc.coe_apply, PaleyWienerIcc.coe_apply, evalEntire, evalEntire]
    have h1 : ∫ ξ in Set.Icc (-β) (-β + β),
        (Lp.fourierTransformₗᵢ ℝ ℂ (negBandEquiv β f).toLp) ξ *
          Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z) =
        ∫ ξ in Set.Icc (-β) 0,
          (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) (-ξ) *
            Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * z) := by
      have hsub : Set.Icc (-β) (-β + β) = Set.Icc (-β) 0 := by ring_nf
      rw [hsub]
      refine integral_congr_ae ?_
      have hcoe : (negBandEquiv β f).toLp = negTimeEquiv f.toLp := by
        unfold negBandEquiv; rfl
      rw [hcoe]
      filter_upwards [ae_restrict_of_ae (coeFn_fourier_negTimeEquiv f.toLp)] with ξ hξ
      rw [hξ]
    rw [h1, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← integral_neg_eq_self (fun η : ℝ ↦ (Set.Icc (-β) 0).indicator
        (fun t : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ f.toLp) (-t) *
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * z)) η)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    by_cases hξ : ξ ∈ Set.Icc (0 : ℝ) β
    · have hξ' : -ξ ∈ Set.Icc (-β) 0 := by
        rw [Set.mem_Icc] at hξ ⊢; constructor <;> linarith [hξ.1, hξ.2]
      rw [Set.indicator_of_mem hξ', Set.indicator_of_mem hξ, neg_neg]
      simp only [Complex.ofReal_neg]
      congr 2
      ring
    · have hξ' : -ξ ∉ Set.Icc (-β) 0 := by
        intro hmem; apply hξ; rw [Set.mem_Icc] at hmem ⊢; constructor <;> linarith [hmem.1, hmem.2]
      rw [Set.indicator_of_notMem hξ', Set.indicator_of_notMem hξ]
  rw [hneg]
  simp only [Complex.ofReal_neg]
  congr 2
  ring

/-- On `ℝ`, `‖(reflectModEquiv β f) (x : ℂ)‖ = ‖f ((-x : ℝ) : ℂ)‖`. -/
theorem norm_reflectModEquiv_real (β : ℝ) (f : PaleyWienerIcc 0 β) (x : ℝ) :
    ‖(reflectModEquiv β f) (x : ℂ)‖ = ‖f ((-x : ℝ) : ℂ)‖ := by
  rw [reflectModEquiv_apply, norm_mul, Complex.ofReal_neg]
  have h1 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (x : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (x : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  rw [h1, one_mul]

end Papers.arxiv_2104_01121
