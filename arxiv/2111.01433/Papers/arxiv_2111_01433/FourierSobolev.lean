module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Fourier.LpSpace
public import Papers.arxiv_2111_01433.Defs
public import TauCeti.Analysis.Fourier.L2Multiplier

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Complexification, Real-Even Fourier Multipliers, and Sobolev Characterizations

Real-preserving `L²` Fourier multipliers and Fourier characterizations of `H¹(ℝⁿ)`, `H²(ℝⁿ)`, and
the weak Laplacian `Δ` on `Papers.«arxiv-2111.01433».Space n`:

* Isometric real-to-complex embedding `toComplexL2`, real-part projection `toRealL2`, and inner
  product compatibility.
* Real-preserving Fourier multipliers `realEvenMultiplier` (for general bounded measurable even
  symbols `m : ℝⁿ → ℝ`) and `realRadialMultiplier` (for continuous bounded radial symbols
  `ξ ↦ m (2π ‖ξ‖)`), with Plancherel norm formulas, composition, self-adjointness, and dominated
  convergence.
* Exact Fourier identities and Plancherel characterizations for `∇u` (`u ∈ H¹(ℝⁿ)`) and `Δu`
  (`u ∈ H²(ℝⁿ)`), together with regularity preservation (`exists_h1_realEvenMultiplier`,
  `exists_h1_of_mul_realEvenMultiplier`, `exists_h2_realEvenMultiplier`).

## Main declarations

* `Papers.«arxiv-2111.01433».toComplexL2`, `Papers.«arxiv-2111.01433».toRealL2`,
  `inner_toComplexL2`, `real_inner_eq_re_inner_toComplexL2`.
* `Papers.«arxiv-2111.01433».toComplexLTop`, `Papers.«arxiv-2111.01433».realEvenMultiplier`,
  `Papers.«arxiv-2111.01433».toComplexL2_realEvenMultiplier`,
  `Papers.«arxiv-2111.01433».fourier_toComplexL2_realEvenMultiplier`,
  `norm_realEvenMultiplier_sq_eq`, `norm_realEvenMultiplier_le`,
  `realEvenMultiplier_comp`, `inner_realEvenMultiplier`,
  `Papers.«arxiv-2111.01433».tendsto_realEvenMultiplier_apply`.
* `Papers.«arxiv-2111.01433».memLp_radial_top`, `Papers.«arxiv-2111.01433».realRadialMultiplier`,
  `Papers.«arxiv-2111.01433».norm_realRadialMultiplier_le`,
  `Papers.«arxiv-2111.01433».fourier_toComplexL2_realRadialMultiplier`.
* `Papers.«arxiv-2111.01433».fourier_toComplexL2_h1Grad_inner`,
  `Papers.«arxiv-2111.01433».memLp_mul_fourier_h1ValueL`,
  `Papers.«arxiv-2111.01433».norm_h1GradL_sq_eq_integral_fourier`,
  `Papers.«arxiv-2111.01433».exists_h1ValueL_eq_of_memLp_fourier`,
  `Papers.«arxiv-2111.01433».fourier_ofReal_weakLaplacianL`,
  `Papers.«arxiv-2111.01433».memLp_sq_mul_fourier_h2ToL2L`,
  `Papers.«arxiv-2111.01433».norm_weakLaplacianL_sq_eq_integral_fourier`,
  `Papers.«arxiv-2111.01433».exists_h2ToL2L_eq_of_memLp_fourier`.
* `Papers.«arxiv-2111.01433».exists_h1_realEvenMultiplier`,
  `Papers.«arxiv-2111.01433».exists_h1_of_mul_realEvenMultiplier`,
  `Papers.«arxiv-2111.01433».exists_h2_realEvenMultiplier`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Module TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Laplacian
  LineDeriv Real RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2111_01433

variable {n : ℕ}

/-! ### Complexification, conjugation symmetry, and real-even Fourier multipliers -/

/-- Canonical isometric embedding `L²(ℝⁿ; ℝ) →L[ℝ] L²(ℝⁿ; ℂ)`. -/
def toComplexL2 (n : ℕ) : L2Space n →L[ℝ] L2Spaceℂ n :=
  Complex.ofRealCLM.compLpL 2 (volume : Measure (Space n))

/-- Real-part projection `L²(ℝⁿ; ℂ) →L[ℝ] L²(ℝⁿ; ℝ)`. -/
def toRealL2 (n : ℕ) : L2Spaceℂ n →L[ℝ] L2Space n :=
  Complex.reCLM.compLpL 2 (volume : Measure (Space n))

/-- Pointwise a.e. coercion formula for `toComplexL2`. -/
theorem toComplexL2_ae_eq (f : L2Space n) :
    (toComplexL2 n f : Space n → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

/-- Pointwise a.e. coercion formula for `toRealL2`. -/
theorem toRealL2_ae_eq (F : L2Spaceℂ n) :
    (toRealL2 n F : Space n → ℝ) =ᵐ[volume] fun x ↦ (F x).re :=
  Complex.reCLM.coeFn_compLpL F

@[simp]
theorem toComplexL2_norm (f : L2Space n) : ‖toComplexL2 n f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [toComplexL2_ae_eq f] with x hx
  rw [hx, Complex.norm_real]

@[simp]
theorem toRealL2_toComplexL2 (f : L2Space n) : toRealL2 n (toComplexL2 n f) = f := by
  apply Lp.ext
  filter_upwards [toRealL2_ae_eq (toComplexL2 n f), toComplexL2_ae_eq f] with x h1 h2
  rw [h1, h2, Complex.ofReal_re]

/-- Injectivity of `toComplexL2 n`. -/
theorem toComplexL2_injective (n : ℕ) : Function.Injective (toComplexL2 n) :=
  fun _ _ h ↦ by simpa only [toRealL2_toComplexL2] using congrArg (toRealL2 n) h

/-- Complex inner product of complexified real `L²` elements equals the real `L²` inner product. -/
theorem inner_toComplexL2 (f g : L2Space n) :
    ⟪toComplexL2 n f, toComplexL2 n g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [toComplexL2_ae_eq f, toComplexL2_ae_eq g] with x hx₁ hx₂
  simp [hx₁, hx₂, mul_comm]

/-- Real `L²` inner product recovered as the real part of the complexified inner product. -/
theorem real_inner_eq_re_inner_toComplexL2 (f g : L2Space n) :
    ⟪f, g⟫_ℝ = (⟪toComplexL2 n f, toComplexL2 n g⟫_ℂ).re := by
  rw [inner_toComplexL2, Complex.ofReal_re]

private def conjL2 (n : ℕ) : L2Spaceℂ n →L[ℝ] L2Spaceℂ n :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 (volume : Measure (Space n))

private def reflectL2 (n : ℕ) : L2Spaceℂ n →L[ℝ] L2Spaceℂ n :=
  ((Lp.compMeasurePreservingₗᵢ ℂ (fun x : Space n ↦ -x)
    (Measure.measurePreserving_neg
      (volume : Measure (Space n)))).toContinuousLinearMap).restrictScalars ℝ

private theorem conjL2_ae_eq (F : L2Spaceℂ n) :
    (conjL2 n F : Space n → ℂ) =ᵐ[volume] fun x ↦ star (F x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL F

private theorem reflectL2_ae_eq (F : L2Spaceℂ n) :
    (reflectL2 n F : Space n → ℂ) =ᵐ[volume] fun x ↦ F (-x) :=
  Lp.coeFn_compMeasurePreserving F (Measure.measurePreserving_neg (volume : Measure (Space n)))

private theorem conjL2_toComplexL2 (f : L2Space n) :
    conjL2 n (toComplexL2 n f) = toComplexL2 n f := by
  apply Lp.ext
  filter_upwards [conjL2_ae_eq (toComplexL2 n f), toComplexL2_ae_eq f] with x h1 h2
  rw [h1, h2, Complex.star_def, Complex.conj_ofReal]

private theorem toComplexL2_toRealL2_of_conjL2 {F : L2Spaceℂ n} (hF : conjL2 n F = F) :
    toComplexL2 n (toRealL2 n F) = F := by
  apply Lp.ext
  have h_eq : (conjL2 n F : Space n → ℂ) =ᵐ[volume] F := by rw [hF]
  filter_upwards [toComplexL2_ae_eq (toRealL2 n F), toRealL2_ae_eq F,
    conjL2_ae_eq F, h_eq] with x h1 h2 h3 h4
  have him : (F x).im = 0 := Complex.conj_eq_iff_im.mp (h3.symm.trans h4)
  rw [h1, h2]
  exact Complex.ext rfl him.symm

private lemma fourier_conj_apply {f : Space n → ℂ} (hf : Integrable f volume) (ξ : Space n) :
    𝓕 (fun x ↦ Complex.conjCLE (f x)) ξ = Complex.conjCLE (𝓕 f (-ξ)) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  change ∫ v, Complex.exp (↑(-2 * π * ⟪v, ξ⟫_ℝ) * Complex.I) •
      Complex.conjCLE.toContinuousLinearMap (f v) =
    Complex.conjCLE.toContinuousLinearMap
      (∫ v, Complex.exp (↑(-2 * π * ⟪v, -ξ⟫_ℝ) * Complex.I) • f v)
  rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, map_mul,
      ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, inner_neg_right]
    congr 2; push_cast; ring
  · refine hf.norm.mono' ?_ (.of_forall fun x ↦ ?_)
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul
        continuous_const)).aestronglyMeasurable.smul hf.aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem reflectL2_reflectL2 (F : L2Spaceℂ n) :
    reflectL2 n (reflectL2 n F) = F := by
  apply Lp.ext
  have hmp := Measure.measurePreserving_neg (volume : Measure (Space n))
  filter_upwards [reflectL2_ae_eq (reflectL2 n F),
    hmp.quasiMeasurePreserving.ae (reflectL2_ae_eq F)] with x h1 h2
  rw [h1, h2, neg_neg]

private theorem reflectL2_conjL2 (F : L2Spaceℂ n) :
    reflectL2 n (conjL2 n F) = conjL2 n (reflectL2 n F) := by
  apply Lp.ext
  have hmp := Measure.measurePreserving_neg (volume : Measure (Space n))
  filter_upwards [reflectL2_ae_eq (conjL2 n F), hmp.quasiMeasurePreserving.ae (conjL2_ae_eq F),
    conjL2_ae_eq (reflectL2 n F), reflectL2_ae_eq F] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

private theorem fourier_conjL2 (F : L2Spaceℂ n) :
    𝓕 (conjL2 n F) = reflectL2 n (conjL2 n (𝓕 F)) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := Space n) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top)
    F ?_ fun φ ↦ ?_
  · exact isClosed_eq
      ((fourierCLM ℂ (L2Spaceℂ n)).continuous.comp (conjL2 n).continuous)
      (((reflectL2 n).comp (conjL2 n)).continuous.comp (fourierCLM ℂ (L2Spaceℂ n)).continuous)
  · simp_rw [SchwartzMap.toLpCLM_apply]
    apply Lp.ext
    let ψ : 𝓢(Space n, ℂ) := φ.postcompCLM Complex.conjCLE.toContinuousLinearMap
    have h1 : conjL2 n (φ.toLp 2) = ψ.toLp 2 := by
      apply Lp.ext
      filter_upwards [conjL2_ae_eq (φ.toLp 2), φ.coeFn_toLp 2, ψ.coeFn_toLp 2] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]; rfl
    have hFψ : (⇑(𝓕 (conjL2 n (φ.toLp 2)) : L2Spaceℂ n)) =ᵐ[volume]
        ⇑(𝓕 ψ : 𝓢(Space n, ℂ)) := by
      have ha : (𝓕 (conjL2 n (φ.toLp 2)) : L2Spaceℂ n) = (𝓕 ψ : 𝓢(Space n, ℂ)).toLp 2 := by
        rw [h1, ψ.toLp_fourier_eq]
      exact (Lp.ext_iff.mp ha).trans ((𝓕 ψ : 𝓢(Space n, ℂ)).coeFn_toLp 2 volume)
    have hFφ : (⇑(𝓕 (φ.toLp 2) : L2Spaceℂ n)) =ᵐ[volume] ⇑(𝓕 φ : 𝓢(Space n, ℂ)) :=
      (Lp.ext_iff.mp φ.toLp_fourier_eq).trans ((𝓕 φ : 𝓢(Space n, ℂ)).coeFn_toLp 2 volume)
    have hmp := Measure.measurePreserving_neg (volume : Measure (Space n))
    filter_upwards [hFψ, reflectL2_ae_eq (conjL2 n (𝓕 (φ.toLp 2))),
      hmp.quasiMeasurePreserving.ae (conjL2_ae_eq (𝓕 (φ.toLp 2))),
      hmp.quasiMeasurePreserving.ae hFφ] with ξ g1 g2 g3 g4
    rw [g1, g2, g3, g4, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    exact fourier_conj_apply φ.integrable ξ

private theorem fourierInv_eq_reflectL2_fourier (F : L2Spaceℂ n) :
    𝓕⁻ F = reflectL2 n (𝓕 F) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := Space n) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top)
    F ?_ fun φ ↦ ?_
  · exact isClosed_eq (fourierInvCLM ℂ (L2Spaceℂ n)).continuous
      ((reflectL2 n).continuous.comp (fourierCLM ℂ (L2Spaceℂ n)).continuous)
  · simp_rw [SchwartzMap.toLpCLM_apply]
    apply Lp.ext
    have hL : (⇑(𝓕⁻ (φ.toLp 2) : L2Spaceℂ n)) =ᵐ[volume] ⇑(𝓕⁻ φ : 𝓢(Space n, ℂ)) :=
      (Lp.ext_iff.mp φ.toLp_fourierInv_eq).trans ((𝓕⁻ φ : 𝓢(Space n, ℂ)).coeFn_toLp 2 volume)
    have hR : (⇑(𝓕 (φ.toLp 2) : L2Spaceℂ n)) =ᵐ[volume] ⇑(𝓕 φ : 𝓢(Space n, ℂ)) :=
      (Lp.ext_iff.mp φ.toLp_fourier_eq).trans ((𝓕 φ : 𝓢(Space n, ℂ)).coeFn_toLp 2 volume)
    have hmp := Measure.measurePreserving_neg (volume : Measure (Space n))
    filter_upwards [hL, reflectL2_ae_eq (𝓕 (φ.toLp 2)),
      hmp.quasiMeasurePreserving.ae hR] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
    exact SchwartzMap.fourierInv_apply_eq_fourier_neg φ x

private theorem fourier_reflectL2 (F : L2Spaceℂ n) :
    𝓕 (reflectL2 n F) = reflectL2 n (𝓕 F) := by
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := Space n) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top)
    F ?_ fun φ ↦ ?_
  · exact isClosed_eq ((fourierCLM ℂ (L2Spaceℂ n)).continuous.comp (reflectL2 n).continuous)
      ((reflectL2 n).continuous.comp (fourierCLM ℂ (L2Spaceℂ n)).continuous)
  · simp_rw [SchwartzMap.toLpCLM_apply]
    apply Lp.ext
    let ψ : 𝓢(Space n, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := Space n)) φ
    have h1 : reflectL2 n (φ.toLp 2) = ψ.toLp 2 := by
      apply Lp.ext
      have hmp := Measure.measurePreserving_neg (volume : Measure (Space n))
      filter_upwards [reflectL2_ae_eq (φ.toLp 2),
        hmp.quasiMeasurePreserving.ae (φ.coeFn_toLp 2 volume),
        ψ.coeFn_toLp 2 volume] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]; rfl
    have hL : (⇑(𝓕 (reflectL2 n (φ.toLp 2)) : L2Spaceℂ n)) =ᵐ[volume]
        ⇑(𝓕 ψ : 𝓢(Space n, ℂ)) := by
      have ha : (𝓕 (reflectL2 n (φ.toLp 2)) : L2Spaceℂ n) = (𝓕 ψ : 𝓢(Space n, ℂ)).toLp 2 := by
        rw [h1, ψ.toLp_fourier_eq]
      exact (Lp.ext_iff.mp ha).trans ((𝓕 ψ : 𝓢(Space n, ℂ)).coeFn_toLp 2 volume)
    have hR : (⇑(𝓕 (φ.toLp 2) : L2Spaceℂ n)) =ᵐ[volume] ⇑(𝓕 φ : 𝓢(Space n, ℂ)) :=
      (Lp.ext_iff.mp φ.toLp_fourier_eq).trans ((𝓕 φ : 𝓢(Space n, ℂ)).coeFn_toLp 2 volume)
    have hmp := Measure.measurePreserving_neg (volume : Measure (Space n))
    filter_upwards [hL, reflectL2_ae_eq (𝓕 (φ.toLp 2)),
      hmp.quasiMeasurePreserving.ae hR] with ξ g1 g2 g3
    rw [g1, g2, g3, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    simpa [ψ, SchwartzMap.compCLMOfContinuousLinearEquiv_apply] using
      Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ (E := Space n))
        (φ : Space n → ℂ) ξ

private theorem conjL2_fourierInv (F : L2Spaceℂ n) :
    conjL2 n (𝓕⁻ F) = 𝓕⁻ (reflectL2 n (conjL2 n F)) := by
  calc conjL2 n (𝓕⁻ F)
      = conjL2 n (reflectL2 n (𝓕 F)) := by rw [fourierInv_eq_reflectL2_fourier]
    _ = reflectL2 n (conjL2 n (𝓕 F)) := (reflectL2_conjL2 _).symm
    _ = 𝓕 (conjL2 n F) := (fourier_conjL2 F).symm
    _ = reflectL2 n (reflectL2 n (𝓕 (conjL2 n F))) := (reflectL2_reflectL2 _).symm
    _ = reflectL2 n (𝓕 (reflectL2 n (conjL2 n F))) := by rw [← fourier_reflectL2]
    _ = 𝓕⁻ (reflectL2 n (conjL2 n F)) := (fourierInv_eq_reflectL2_fourier _).symm

/-- Embedding a bounded measurable real symbol `m : ℝⁿ → ℝ` into `L^∞(ℝⁿ; ℂ)`. -/
def toComplexLTop {m : Space n → ℝ} (hm : MemLp m ∞ (volume : Measure (Space n))) :
    Lp ℂ ∞ (volume : Measure (Space n)) :=
  (Complex.ofRealCLM.comp_memLp' hm).toLp (fun ξ ↦ (m ξ : ℂ))

/-- Pointwise a.e. coercion formula for `toComplexLTop`. -/
theorem toComplexLTop_ae_eq {m : Space n → ℝ} (hm : MemLp m ∞ (volume : Measure (Space n))) :
    (toComplexLTop hm : Space n → ℂ) =ᵐ[volume] fun ξ ↦ (m ξ : ℂ) :=
  (Complex.ofRealCLM.comp_memLp' hm).coeFn_toLp

/-- Real-preserving Fourier multiplier on `L²(ℝⁿ; ℝ)` for a bounded measurable even symbol
`m : ℝⁿ → ℝ`. -/
def realEvenMultiplier (n : ℕ) {m : Space n → ℝ}
    (hm : MemLp m ∞ (volume : Measure (Space n)))
    (_heven : (fun ξ ↦ m (-ξ)) =ᵐ[volume] m) : L2Space n →L[ℝ] L2Space n :=
  (toRealL2 n).comp
    (((Lp.fourierMultiplierCLM ℂ (toComplexLTop hm)).restrictScalars ℝ).comp (toComplexL2 n))

/-- Complexifying `realEvenMultiplier` agrees with the complex `L²` Fourier multiplier. -/
@[simp]
theorem toComplexL2_realEvenMultiplier {m : Space n → ℝ}
    (hm : MemLp m ∞ (volume : Measure (Space n)))
    (heven : (fun ξ ↦ m (-ξ)) =ᵐ[volume] m) (f : L2Space n) :
    toComplexL2 n (realEvenMultiplier n hm heven f) =
      Lp.fourierMultiplierCLM ℂ (toComplexLTop hm) (toComplexL2 n f) := by
  set G : L2Spaceℂ n := toComplexLTop hm • (𝓕 (toComplexL2 n f) : L2Spaceℂ n)
  have hG : reflectL2 n (conjL2 n G) = G := by
    apply Lp.ext
    have hmp := Measure.measurePreserving_neg (volume : Measure (Space n))
    have h_conjF : (conjL2 n (𝓕 (toComplexL2 n f) : L2Spaceℂ n) : Space n → ℂ) =ᵐ[volume]
        (reflectL2 n (𝓕 (conjL2 n (toComplexL2 n f)) : L2Spaceℂ n) : Space n → ℂ) := by
      have hfc := fourier_conjL2 (toComplexL2 n f)
      have := congrArg (reflectL2 n) hfc
      rw [reflectL2_reflectL2] at this
      exact Lp.ext_iff.mp this.symm
    have h_fconj : (⇑(𝓕 (conjL2 n (toComplexL2 n f)) : L2Spaceℂ n)) =ᵐ[volume]
        ⇑(𝓕 (toComplexL2 n f) : L2Spaceℂ n) :=
      Lp.ext_iff.mp (congrArg (fun x : L2Spaceℂ n ↦ (𝓕 x : L2Spaceℂ n)) (conjL2_toComplexL2 f))
    filter_upwards [reflectL2_ae_eq (conjL2 n G), hmp.quasiMeasurePreserving.ae (conjL2_ae_eq G),
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_lpSMul (r := 2) (toComplexLTop hm)
        (𝓕 (toComplexL2 n f) : L2Spaceℂ n)),
      Lp.coeFn_lpSMul (r := 2) (toComplexLTop hm) (𝓕 (toComplexL2 n f) : L2Spaceℂ n),
      hmp.quasiMeasurePreserving.ae (toComplexLTop_ae_eq hm), toComplexLTop_ae_eq hm, heven,
      hmp.quasiMeasurePreserving.ae (conjL2_ae_eq (𝓕 (toComplexL2 n f) : L2Spaceℂ n)),
      hmp.quasiMeasurePreserving.ae h_conjF,
      hmp.quasiMeasurePreserving.ae
        (reflectL2_ae_eq (𝓕 (conjL2 n (toComplexL2 n f)) : L2Spaceℂ n)),
      h_fconj] with ξ g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
    have hs : starRingEnd ℂ ((𝓕 (toComplexL2 n f) : L2Spaceℂ n) (-ξ)) =
        (𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ := by
      calc starRingEnd ℂ ((𝓕 (toComplexL2 n f) : L2Spaceℂ n) (-ξ))
          = star ((𝓕 (toComplexL2 n f) : L2Spaceℂ n) (-ξ)) := by rw [Complex.star_def]
        _ = (conjL2 n (𝓕 (toComplexL2 n f) : L2Spaceℂ n) : Space n → ℂ) (-ξ) := g8.symm
        _ = (reflectL2 n (𝓕 (conjL2 n (toComplexL2 n f)) : L2Spaceℂ n) : Space n → ℂ) (-ξ) := g9
        _ = (𝓕 (conjL2 n (toComplexL2 n f)) : L2Spaceℂ n) (- -ξ) := g10
        _ = (𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ := by rw [neg_neg, g11]
    rw [g1, g2, g3, g4, Pi.smul_apply', Pi.smul_apply', g5, g6, smul_eq_mul, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal, g7, hs, mul_comm]
  have hconj : conjL2 n (Lp.fourierMultiplierCLM ℂ (toComplexLTop hm) (toComplexL2 n f)) =
      Lp.fourierMultiplierCLM ℂ (toComplexLTop hm) (toComplexL2 n f) := by
    rw [Lp.fourierMultiplierCLM_apply, conjL2_fourierInv, hG]
  exact toComplexL2_toRealL2_of_conjL2 hconj

/-- Frequency-space action formula for `realEvenMultiplier`. -/
theorem fourier_toComplexL2_realEvenMultiplier {m : Space n → ℝ}
    (hm : MemLp m ∞ (volume : Measure (Space n)))
    (heven : (fun ξ ↦ m (-ξ)) =ᵐ[volume] m) (f : L2Space n) :
    (⇑(𝓕 (toComplexL2 n (realEvenMultiplier n hm heven f)) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (m ξ : ℂ) * (𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ := by
  rw [toComplexL2_realEvenMultiplier, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (toComplexLTop hm) (𝓕 (toComplexL2 n f) : L2Spaceℂ n),
    toComplexLTop_ae_eq hm] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul]

/-- Exact Plancherel `L²` norm formula for `realEvenMultiplier`. -/
theorem norm_realEvenMultiplier_sq_eq {m : Space n → ℝ}
    (hm : MemLp m ∞ (volume : Measure (Space n)))
    (heven : (fun ξ ↦ m (-ξ)) =ᵐ[volume] m) (f : L2Space n) :
    ‖realEvenMultiplier n hm heven f‖ ^ 2 =
      ∫ ξ, m ξ ^ 2 * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ ^ 2 := by
  rw [← toComplexL2_norm, ← Lp.norm_fourier_eq, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [fourier_toComplexL2_realEvenMultiplier hm heven f] with ξ hξ
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Operator norm bound for `realEvenMultiplier` from an a.e. `L^∞` symbol bound. -/
theorem norm_realEvenMultiplier_le {m : Space n → ℝ}
    (hm : MemLp m ∞ (volume : Measure (Space n)))
    (heven : (fun ξ ↦ m (-ξ)) =ᵐ[volume] m) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ᵐ ξ ∂(volume : Measure (Space n)), |m ξ| ≤ C) (f : L2Space n) :
    ‖realEvenMultiplier n hm heven f‖ ≤ C * ‖f‖ := by
  rw [← toComplexL2_norm, toComplexL2_realEvenMultiplier, ← toComplexL2_norm f]
  refine (Lp.norm_fourierMultiplierCLM_apply_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine Lp.norm_top_le_of_ae_bound hC ?_
  filter_upwards [toComplexLTop_ae_eq hm, hm_bound] with ξ h1 h2
  rw [h1, Complex.norm_real, Real.norm_eq_abs]
  exact h2

/-- Composition of two `realEvenMultiplier` operators multiplies their symbols. -/
theorem realEvenMultiplier_comp {m₁ m₂ : Space n → ℝ}
    (hm₁ : MemLp m₁ ∞ (volume : Measure (Space n)))
    (heven₁ : (fun ξ ↦ m₁ (-ξ)) =ᵐ[volume] m₁)
    (hm₂ : MemLp m₂ ∞ (volume : Measure (Space n)))
    (heven₂ : (fun ξ ↦ m₂ (-ξ)) =ᵐ[volume] m₂)
    (hm₁₂ : MemLp (fun ξ ↦ m₁ ξ * m₂ ξ) ∞ (volume : Measure (Space n)))
    (heven₁₂ : (fun ξ ↦ m₁ (-ξ) * m₂ (-ξ)) =ᵐ[volume] fun ξ ↦ m₁ ξ * m₂ ξ) (f : L2Space n) :
    realEvenMultiplier n hm₁ heven₁ (realEvenMultiplier n hm₂ heven₂ f) =
      realEvenMultiplier n hm₁₂ heven₁₂ f := by
  apply toComplexL2_injective n
  rw [toComplexL2_realEvenMultiplier, toComplexL2_realEvenMultiplier,
    toComplexL2_realEvenMultiplier, Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  refine congrArg (fun k ↦ Lp.fourierMultiplierCLM ℂ k (toComplexL2 n f)) (Lp.ext ?_)
  filter_upwards [Lp.coeFn_lpSMul (r := ∞) (toComplexLTop hm₁) (toComplexLTop hm₂),
    toComplexLTop_ae_eq hm₁, toComplexLTop_ae_eq hm₂, toComplexLTop_ae_eq hm₁₂] with ξ h1 h2 h3 h4
  rw [h1, Pi.smul_apply', h2, h3, h4, smul_eq_mul, Complex.ofReal_mul]

/-- Real-even Fourier multipliers are symmetric on `L²(ℝⁿ; ℝ)`. -/
theorem inner_realEvenMultiplier {m : Space n → ℝ}
    (hm : MemLp m ∞ (volume : Measure (Space n)))
    (heven : (fun ξ ↦ m (-ξ)) =ᵐ[volume] m) (f g : L2Space n) :
    ⟪realEvenMultiplier n hm heven f, g⟫_ℝ = ⟪f, realEvenMultiplier n hm heven g⟫_ℝ := by
  rw [real_inner_eq_re_inner_toComplexL2, real_inner_eq_re_inner_toComplexL2,
    toComplexL2_realEvenMultiplier, toComplexL2_realEvenMultiplier,
    ← Lp.inner_fourier_eq _ (toComplexL2 n g), ← Lp.inner_fourier_eq (toComplexL2 n f),
    Lp.fourier_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM]
  congr 1
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (toComplexLTop hm) (𝓕 (toComplexL2 n f) : L2Spaceℂ n),
    Lp.coeFn_lpSMul (r := 2) (toComplexLTop hm) (𝓕 (toComplexL2 n g) : L2Spaceℂ n),
    toComplexLTop_ae_eq hm] with ξ h1 h2 h3
  rw [h1, h2, Pi.smul_apply', Pi.smul_apply', h3, smul_eq_mul, smul_eq_mul,
    RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Strong (`L²`-pointwise) dominated convergence for families of `realEvenMultiplier`s. -/
theorem tendsto_realEvenMultiplier_apply {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {m : ι → Space n → ℝ} {m₀ : Space n → ℝ}
    (hm : ∀ i, MemLp (m i) ∞ (volume : Measure (Space n)))
    (heven : ∀ i, (fun ξ ↦ m i (-ξ)) =ᵐ[volume] m i)
    (hm₀ : MemLp m₀ ∞ (volume : Measure (Space n)))
    (heven₀ : (fun ξ ↦ m₀ (-ξ)) =ᵐ[volume] m₀)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᶠ i in l, ∀ᵐ ξ ∂(volume : Measure (Space n)), |m i ξ| ≤ C)
    (hlim : ∀ᵐ ξ ∂(volume : Measure (Space n)), Tendsto (fun i ↦ m i ξ) l (𝓝 (m₀ ξ)))
    (f : L2Space n) :
    Tendsto (fun i ↦ realEvenMultiplier n (hm i) (heven i) f) l
      (𝓝 (realEvenMultiplier n hm₀ heven₀ f)) := by
  refine tendsto_iff_seq_tendsto.2 fun s hs ↦ ?_
  have h_tendsto : Tendsto (fun k ↦ toComplexL2 n (realEvenMultiplier n (hm (s k)) (heven (s k)) f))
      atTop (𝓝 (toComplexL2 n (realEvenMultiplier n hm₀ heven₀ f))) := by
    simp only [toComplexL2_realEvenMultiplier]
    refine Lp.tendsto_fourierMultiplierCLM_apply (C := C) ?_ ?_ (toComplexL2 n f)
    · filter_upwards [hs.eventually hbound] with k hk
      refine Lp.norm_top_le_of_ae_bound hC ?_
      filter_upwards [toComplexLTop_ae_eq (hm (s k)), hk] with ξ h1 h2
      rw [h1, Complex.norm_real, Real.norm_eq_abs]
      exact h2
    · filter_upwards [hlim, ae_all_iff.mpr fun k ↦ toComplexLTop_ae_eq (hm (s k)),
        toComplexLTop_ae_eq hm₀] with ξ hξ h1 h0
      have h_ev : (fun k ↦ (toComplexLTop (hm (s k)) : Space n → ℂ) ξ) =
          fun k ↦ (m (s k) ξ : ℂ) := by
        ext k; exact h1 k
      rw [h_ev, h0]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hξ.comp hs)
  simpa only [Function.comp_def, toRealL2_toComplexL2] using
    ((toRealL2 n).continuous.tendsto _).comp h_tendsto

/-- Membership in `L^∞(ℝⁿ)` for any continuous bounded radial symbol `ξ ↦ m (2π ‖ξ‖)`. -/
theorem memLp_radial_top {m : ℝ → ℝ} (hm : Continuous m) {C : ℝ}
    (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) :
    MemLp (fun ξ : Space n ↦ m (2 * π * ‖ξ‖)) ∞ (volume : Measure (Space n)) :=
  memLp_top_of_bound
    ((hm.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable) C
    (.of_forall fun ξ ↦ by
      rw [Real.norm_eq_abs]
      exact hm_bound _ (mul_nonneg (by positivity) (norm_nonneg ξ)))

/-- Real-preserving Fourier multiplier on `L²(ℝⁿ; ℝ)` with radial symbol `ξ ↦ m (2π ‖ξ‖)`. -/
def realRadialMultiplier (n : ℕ) {m : ℝ → ℝ} (hm : Continuous m) {C : ℝ}
    (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) : L2Space n →L[ℝ] L2Space n :=
  realEvenMultiplier n (memLp_radial_top hm hm_bound) (.of_forall fun ξ ↦ by simp only [norm_neg])

/-- Operator norm bound for `realRadialMultiplier`. -/
theorem norm_realRadialMultiplier_le {m : ℝ → ℝ} (hm : Continuous m) {C : ℝ}
    (hC : 0 ≤ C) (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) (f : L2Space n) :
    ‖realRadialMultiplier n hm hm_bound f‖ ≤ C * ‖f‖ :=
  norm_realEvenMultiplier_le _ _ hC
    (.of_forall fun ξ ↦ hm_bound _ (mul_nonneg (by positivity) (norm_nonneg ξ))) f

/-- Frequency-space action formula for `realRadialMultiplier`. -/
theorem fourier_toComplexL2_realRadialMultiplier {m : ℝ → ℝ} (hm : Continuous m) {C : ℝ}
    (hm_bound : ∀ r : ℝ, 0 ≤ r → |m r| ≤ C) (f : L2Space n) :
    (⇑(𝓕 (toComplexL2 n (realRadialMultiplier n hm hm_bound f)) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (m (2 * π * ‖ξ‖) : ℂ) * (𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ :=
  fourier_toComplexL2_realEvenMultiplier _ _ f

/-! ### Fourier characterizations of `H¹(ℝⁿ)`, `H²(ℝⁿ)`, and `Δ` -/

private lemma ae_eq_of_dense_seq_fourier {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] L2Space n) (S : X →L[ℝ] L2Space n) (D : 𝓓((⊤ : Opens (Space n)), ℝ) →ₗ[ℝ] X)
    (hD : DenseRange D) (m : Space n → ℂ)
    (h_test : ∀ φ : 𝓓((⊤ : Opens (Space n)), ℝ),
      (⇑(𝓕 (toComplexL2 n (T (D φ))) : L2Spaceℂ n)) =ᵐ[volume]
        fun ξ ↦ m ξ * (𝓕 (toComplexL2 n (S (D φ))) : L2Spaceℂ n) ξ)
    (u : X) :
    (⇑(𝓕 (toComplexL2 n (T u)) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ m ξ * (𝓕 (toComplexL2 n (S u)) : L2Spaceℂ n) ξ := by
  have hcl : u ∈ closure (Set.range D) := hD u
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose φ hφ using hv
  have hu_seq : Tendsto (fun k ↦ D (φ k)) atTop (𝓝 u) := by
    convert hlim using 2 with k
    exact hφ k
  have hT_lim : Tendsto (fun k ↦ (𝓕 (toComplexL2 n (T (D (φ k)))) : L2Spaceℂ n)) atTop
      (𝓝 (𝓕 (toComplexL2 n (T u)) : L2Spaceℂ n)) :=
    ((fourierCLM ℂ (L2Spaceℂ n)).continuous.comp
      ((toComplexL2 n).continuous.comp T.continuous)).tendsto u |>.comp hu_seq
  have hS_lim : Tendsto (fun k ↦ (𝓕 (toComplexL2 n (S (D (φ k)))) : L2Spaceℂ n)) atTop
      (𝓝 (𝓕 (toComplexL2 n (S u)) : L2Spaceℂ n)) :=
    ((fourierCLM ℂ (L2Spaceℂ n)).continuous.comp
      ((toComplexL2 n).continuous.comp S.continuous)).tendsto u |>.comp hu_seq
  obtain ⟨ns, hns, hT_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hT_lim).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hS_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hS_lim.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hT_ae' := hT_ae.mono fun ξ hξ ↦ hξ.comp hms.tendsto_atTop
  have htest_ae : ∀ᵐ ξ ∂(volume : Measure (Space n)), ∀ k : ℕ,
      (𝓕 (toComplexL2 n (T (D (φ (ns (ms k)))))) : L2Spaceℂ n) ξ =
        m ξ * (𝓕 (toComplexL2 n (S (D (φ (ns (ms k)))))) : L2Spaceℂ n) ξ :=
    ae_all_iff.mpr fun k ↦ h_test (φ (ns (ms k)))
  filter_upwards [hT_ae', hS_ae, htest_ae] with ξ h1 h2 h3
  have h_prod : Tendsto (fun k ↦
      m ξ * (𝓕 (toComplexL2 n (S (D (φ (ns (ms k)))))) : L2Spaceℂ n) ξ) atTop
      (𝓝 (m ξ * (𝓕 (toComplexL2 n (S u)) : L2Spaceℂ n) ξ)) :=
    tendsto_const_nhds.mul h2
  have h_lhs : Tendsto (fun k ↦
      m ξ * (𝓕 (toComplexL2 n (S (D (φ (ns (ms k)))))) : L2Spaceℂ n) ξ) atTop
      (𝓝 ((𝓕 (toComplexL2 n (T u)) : L2Spaceℂ n) ξ)) :=
    h1.congr' (Eventually.of_forall fun k ↦ h3 k)
  exact tendsto_nhds_unique h_lhs h_prod

private lemma fourier_toComplexL2_h1OfTest (φ : 𝓓((⊤ : Opens (Space n)), ℝ)) :
    (𝓕 (toComplexL2 n (h1ValueL n (h1OfTest n φ))) : L2Spaceℂ n) =
      (𝓕 (testToSchwartzℂ φ) : 𝓢(Space n, ℂ)).toLp 2 := by
  have h1 : toComplexL2 n (h1ValueL n (h1OfTest n φ)) = (testToSchwartzℂ φ).toLp 2 := by
    apply Lp.ext
    filter_upwards [toComplexL2_ae_eq (h1ValueL n (h1OfTest n φ)),
      h1ValueL_h1OfTest_ae_eq φ, (testToSchwartzℂ φ).coeFn_toLp 2] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, testToSchwartzℂ_apply]
  rw [h1, SchwartzMap.toLp_fourier_eq]

/-- Fourier directional derivative identity for `u ∈ H¹(ℝⁿ)`:
`𝓕 (⟪∇u, v⟫) ξ = 2πi ⟪ξ, v⟫ 𝓕 u ξ` a.e. -/
theorem fourier_toComplexL2_h1Grad_inner (u : H1Space n) (v : Space n) :
    (⇑(𝓕 (toComplexL2 n (((innerSL ℝ v).compLpL 2 (volume : Measure (Space n))) (h1GradL n u))) :
        L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (2 * π * Complex.I * ⟪ξ, v⟫_ℝ) *
        (𝓕 (toComplexL2 n (h1ValueL n u)) : L2Spaceℂ n) ξ := by
  refine ae_eq_of_dense_seq_fourier
    (((innerSL ℝ v).compLpL 2 (volume : Measure (Space n))).comp (h1GradL n))
    (h1ValueL n) (h1OfTest n) (denseRange_h1OfTest n)
    (fun ξ ↦ 2 * π * Complex.I * ⟪ξ, v⟫_ℝ) (fun φ ↦ ?_) u
  dsimp only [ContinuousLinearMap.comp_apply]
  have hd : toComplexL2 n
      (((innerSL ℝ v).compLpL 2 (volume : Measure (Space n))) (h1GradL n (h1OfTest n φ))) =
      (∂_{v} (testToSchwartzℂ φ)).toLp 2 := by
    apply Lp.ext
    filter_upwards [toComplexL2_ae_eq _,
      (innerSL ℝ v).coeFn_compLpL (μ := (volume : Measure (Space n))) (h1GradL n (h1OfTest n φ)),
      h1GradL_h1OfTest_ae_eq φ, (∂_{v} (testToSchwartzℂ φ)).coeFn_toLp 2] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, innerSL_apply_apply, hx3, hx4, testToSchwartzℂ_lineDerivOp_eq, real_inner_comm]
  have hL : (⇑(𝓕 (toComplexL2 n (((innerSL ℝ v).compLpL 2 (volume : Measure (Space n)))
      (h1GradL n (h1OfTest n φ)))) : L2Spaceℂ n)) =ᵐ[volume]
      ⇑(𝓕 (∂_{v} (testToSchwartzℂ φ)) : 𝓢(Space n, ℂ)) :=
    (Lp.ext_iff.mp (by rw [hd, SchwartzMap.toLp_fourier_eq])).trans
      ((𝓕 (∂_{v} (testToSchwartzℂ φ)) : 𝓢(Space n, ℂ)).coeFn_toLp 2 volume)
  have hR : (⇑(𝓕 (toComplexL2 n (h1ValueL n (h1OfTest n φ))) : L2Spaceℂ n))
      =ᵐ[volume] ⇑(𝓕 (testToSchwartzℂ φ) : 𝓢(Space n, ℂ)) :=
    (Lp.ext_iff.mp (fourier_toComplexL2_h1OfTest φ)).trans
      ((𝓕 (testToSchwartzℂ φ) : 𝓢(Space n, ℂ)).coeFn_toLp 2 volume)
  filter_upwards [hL, hR] with ξ hξ₁ hξ₂
  rw [hξ₁, hξ₂, SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul]

/-- If `u ∈ H¹(ℝⁿ)`, then `ξ ↦ (2π ‖ξ‖) * ‖𝓕 u ξ‖` belongs to `L²(ℝⁿ)`. -/
theorem memLp_mul_fourier_h1ValueL (u : H1Space n) :
    MemLp (fun ξ : Space n ↦
        (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n (h1ValueL n u)) : L2Spaceℂ n) ξ‖)
      2 (volume : Measure (Space n)) := by
  let b := stdOrthonormalBasis ℝ (Space n)
  let F : Space n → ℂ := (𝓕 (toComplexL2 n (h1ValueL n u)) : L2Spaceℂ n)
  have hmeas : AEStronglyMeasurable (fun ξ : Space n ↦ (2 * π * ‖ξ‖) * ‖F ξ‖) volume :=
    ((continuous_const.mul continuous_norm).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (𝓕 (toComplexL2 n (h1ValueL n u)) : L2Spaceℂ n)).norm
  have hterm (i) : MemLp (fun ξ : Space n ↦
      ‖(2 * π * Complex.I * ⟪ξ, b i⟫_ℝ) * F ξ‖) 2 volume := by
    let D := ((innerSL ℝ (b i)).compLpL 2 (volume : Measure (Space n))) (h1GradL n u)
    exact (Lp.memLp (𝓕 (toComplexL2 n D) : L2Spaceℂ n)).norm.ae_eq
      ((fourier_toComplexL2_h1Grad_inner u (b i)).mono fun ξ hξ ↦ by dsimp only [F]; rw [hξ])
  have hsum : MemLp (fun ξ : Space n ↦
      ∑ i, ‖(2 * π * Complex.I * ⟪ξ, b i⟫_ℝ) * F ξ‖) 2 volume :=
    memLp_finsetSum Finset.univ fun i _ ↦ hterm i
  refine hsum.mono' hmeas (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg ξ)) (norm_nonneg _))]
  have h_pt : (2 * π * ‖ξ‖) ^ 2 * ‖F ξ‖ ^ 2 =
      ∑ i, ‖(2 * π * Complex.I * ⟪ξ, b i⟫_ℝ) * F ξ‖ ^ 2 := by
    have hb : ∑ i, ⟪ξ, b i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := b.sum_sq_inner_left ξ
    simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, mul_one,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow, sq_abs, ← Finset.mul_sum, ← Finset.sum_mul,
      hb]
  have hle_sq : ((2 * π * ‖ξ‖) * ‖F ξ‖) ^ 2 ≤
      (∑ i, ‖(2 * π * Complex.I * ⟪ξ, b i⟫_ℝ) * F ξ‖) ^ 2 := by
    rw [mul_pow, h_pt]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)
  exact (sq_le_sq₀ (mul_nonneg (by positivity) (norm_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp hle_sq

/-- Plancherel formula for the weak gradient:
`‖∇u‖²_{L²} = ∫ (2π ‖ξ‖)² ‖𝓕 u(ξ)‖² dξ`. -/
theorem norm_h1GradL_sq_eq_integral_fourier (u : H1Space n) :
    ‖h1GradL n u‖ ^ 2 =
      ∫ ξ : Space n, (2 * π * ‖ξ‖) ^ 2 *
        ‖(𝓕 (toComplexL2 n (h1ValueL n u)) : L2Spaceℂ n) ξ‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (Space n)
  let F : Space n → ℂ := (𝓕 (toComplexL2 n (h1ValueL n u)) : L2Spaceℂ n)
  have h_norm : ‖h1GradL n u‖ ^ 2 =
      ∑ i, ‖((innerSL ℝ (b i)).compLpL 2 (volume : Measure (Space n))) (h1GradL n u)‖ ^ 2 := by
    have h_ae (i) :
        ‖((innerSL ℝ (b i)).compLpL 2 (volume : Measure (Space n))) (h1GradL n u)‖ ^ 2 =
          ∫ x, ⟪h1GradL n u x, b i⟫_ℝ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [(innerSL ℝ (b i)).coeFn_compLpL (μ := (volume : Measure (Space n)))
        (h1GradL n u)] with x hx
      rw [hx, innerSL_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]
    simp_rw [h_ae]
    have hint_i (i) : Integrable (fun x ↦ ⟪h1GradL n u x, b i⟫_ℝ ^ 2) := by
      have h_eq : (fun x ↦ ⟪h1GradL n u x, b i⟫_ℝ ^ 2) =ᵐ[volume]
          fun x ↦ ‖((innerSL ℝ (b i)).compLpL 2 (volume : Measure (Space n)))
            (h1GradL n u) x‖ ^ 2 := by
        filter_upwards [(innerSL ℝ (b i)).coeFn_compLpL (μ := (volume : Measure (Space n)))
          (h1GradL n u)] with x hx
        rw [hx, innerSL_apply_apply, real_inner_comm, Real.norm_eq_abs, sq_abs]
      exact ((Lp.memLp _).integrable_norm_pow two_ne_zero).congr h_eq.symm
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_finsetSum _ fun i _ ↦ hint_i i]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact (b.sum_sq_inner_left (h1GradL n u x)).symm
  have h_four (i) :
      ‖((innerSL ℝ (b i)).compLpL 2 (volume : Measure (Space n))) (h1GradL n u)‖ ^ 2 =
        ∫ ξ : Space n, ‖(2 * π * Complex.I * ⟪ξ, b i⟫_ℝ) * F ξ‖ ^ 2 := by
    rw [← toComplexL2_norm, ← Lp.norm_fourier_eq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [fourier_toComplexL2_h1Grad_inner u (b i)] with ξ hξ
    dsimp only [F]
    rw [hξ]
  have hint_f (i) : Integrable (fun ξ : Space n ↦ ‖(2 * π * Complex.I * ⟪ξ, b i⟫_ℝ) * F ξ‖ ^ 2) :=
    ((Lp.memLp (𝓕 (toComplexL2 n (((innerSL ℝ (b i)).compLpL 2 (volume : Measure (Space n)))
      (h1GradL n u))) : L2Spaceℂ n)).integrable_norm_pow two_ne_zero).congr
      ((fourier_toComplexL2_h1Grad_inner u (b i)).mono fun ξ hξ ↦ by dsimp only [F]; rw [hξ])
  rw [h_norm]
  simp_rw [h_four]
  rw [← integral_finsetSum _ fun i _ ↦ hint_f i]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hb : ∑ i, ⟪ξ, b i⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := b.sum_sq_inner_left ξ
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, mul_one,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_pow, sq_abs, ← Finset.mul_sum, ← Finset.sum_mul,
    hb]
  ring

private lemma memSobolev_natCast_of_memLp_fourier {k : ℕ} {f : L2Space n}
    (hf : MemLp (fun ξ : Space n ↦
      ((1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2) : ℝ) *
        ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖) 2 (volume : Measure (Space n))) :
    TemperedDistribution.MemSobolev k 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp f)) := by
  let gℝ : Space n → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((k : ℝ) / 2)
  let gℂ : Space n → ℂ := fun ξ ↦ (gℝ ξ : ℂ)
  have hg_temp : gℂ.HasTemperateGrowth := by fun_prop
  let v : L2Spaceℂ n := 𝓕 (toComplexL2 n f)
  have hmem : MemLp (fun ξ ↦ gℝ ξ • v ξ) 2 (volume : Measure (Space n)) := by
    have hmeas : AEStronglyMeasurable (fun ξ ↦ gℝ ξ • v ξ) volume :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun ξ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos
          (sq_nonneg ‖ξ‖)).ne')).aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)
    refine hf.mono' hmeas (.of_forall fun ξ ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier]
  refine ⟨hmem.toLp _, ?_⟩
  have hcf : Complex.ofRealCLM.compLp f = toComplexL2 n f := rfl
  rw [hcf, Lp.fourier_toTemperedDistribution_eq]
  ext φ
  rw [Lp.smulLeftCLM_toTemperedDistribution_apply hg_temp v φ, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hmem.coeFn_toLp] with ξ hξ
  rw [hξ]
  rfl

/-- Fourier characterization of `H¹(ℝⁿ)`: if `f ∈ L²(ℝⁿ)` satisfies
`ξ ↦ (2π ‖ξ‖) * ‖𝓕 f ξ‖ ∈ L²(ℝⁿ)`, then `f` is the value of an element of `H¹(ℝⁿ)`. -/
theorem exists_h1ValueL_eq_of_memLp_fourier {f : L2Space n}
    (hf : MemLp (fun ξ : Space n ↦ (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖)
      2 (volume : Measure (Space n))) :
    ∃ u : H1Space n, h1ValueL n u = f := by
  have hmem : MemLp (fun ξ : Space n ↦
      ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖)
      2 (volume : Measure (Space n)) := by
    have hmeas : AEStronglyMeasurable (fun ξ : Space n ↦
        ((1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖) volume :=
      (((continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun ξ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos
          (sq_nonneg ‖ξ‖)).ne')).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (𝓕 (toComplexL2 n f) : L2Spaceℂ n)).norm
    refine ((Lp.memLp (𝓕 (toComplexL2 n f) : L2Spaceℂ n)).norm.add hf).mono' hmeas
      (.of_forall fun ξ ↦ ?_)
    have hpi : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
    have h1 : (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ 1 + ‖ξ‖ := by
      have hsq : 1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
      calc (1 + ‖ξ‖ ^ 2) ^ ((1 : ℝ) / 2)
          ≤ ((1 + ‖ξ‖) ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hsq (by positivity)
        _ = 1 + ‖ξ‖ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have hF0 : 0 ≤ ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ := norm_nonneg _
    have h2 : (1 + ‖ξ‖) * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ ≤
        ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ +
          (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ := by
      have h3 : ‖ξ‖ * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ ≤
          (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (mul_nonneg (norm_nonneg ξ) hF0) hpi
      linarith [add_mul 1 ‖ξ‖ ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖,
        one_mul ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hF0)]
    exact (mul_le_mul_of_nonneg_right h1 hF0).trans h2
  have hsob := memSobolev_natCast_of_memLp_fourier (k := 1) (by simpa using hmem)
  have hfact : (1 : ℝ≥0∞) < 2 := by norm_num
  obtain ⟨w, hw⟩ := (MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq
    hfact (ENNReal.ofNat_ne_top) 1 f).mp hsob
  refine ⟨w, Lp.ext ?_⟩
  have hw1 : TauCeti.Wkp.value 1 w = TauCeti.W1p.value w := TauCeti.Wkp.value_one w
  filter_upwards [h1ValueL_ae_eq w, hw] with x hx1 hx2
  rw [hx1, ← hw1]
  exact hx2

/-- Fourier identity for the weak Laplacian:
`𝓕 (Δu) ξ = -(2π ‖ξ‖)² 𝓕 u ξ` a.e. for all `u ∈ H²(ℝⁿ)`. -/
theorem fourier_ofReal_weakLaplacianL (u : H2Space n) :
    (⇑(𝓕 (toComplexL2 n (weakLaplacianL n u)) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ ((-(2 * π * ‖ξ‖) ^ 2 : ℝ) : ℂ) *
        (𝓕 (toComplexL2 n (h2ToL2L n u)) : L2Spaceℂ n) ξ := by
  refine ae_eq_of_dense_seq_fourier (weakLaplacianL n) (h2ToL2L n) (h2OfTest n)
    (denseRange_h2OfTest n) (fun ξ ↦ ((-(2 * π * ‖ξ‖) ^ 2 : ℝ) : ℂ)) (fun φ ↦ ?_) u
  have hd : toComplexL2 n (weakLaplacianL n (h2OfTest n φ)) = (Δ (testToSchwartzℂ φ)).toLp 2 := by
    apply Lp.ext
    filter_upwards [toComplexL2_ae_eq _, weakLaplacianL_h2OfTest_ae_eq φ,
      (Δ (testToSchwartzℂ φ)).coeFn_toLp 2] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, testToSchwartzℂ_laplacian]
  have hv : toComplexL2 n (h2ToL2L n (h2OfTest n φ)) = (testToSchwartzℂ φ).toLp 2 := by
    rw [h2ToL2L_apply, h2ToH1L_h2OfTest]
    apply Lp.ext
    filter_upwards [toComplexL2_ae_eq _, h1ValueL_h1OfTest_ae_eq φ,
      (testToSchwartzℂ φ).coeFn_toLp 2] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, testToSchwartzℂ_apply]
  have hL : (⇑(𝓕 (toComplexL2 n (weakLaplacianL n (h2OfTest n φ))) : L2Spaceℂ n)) =ᵐ[volume]
      ⇑(𝓕 (Δ (testToSchwartzℂ φ)) : 𝓢(Space n, ℂ)) :=
    (Lp.ext_iff.mp (by rw [hd, SchwartzMap.toLp_fourier_eq])).trans
      ((𝓕 (Δ (testToSchwartzℂ φ)) : 𝓢(Space n, ℂ)).coeFn_toLp 2 volume)
  have hR : (⇑(𝓕 (toComplexL2 n (h2ToL2L n (h2OfTest n φ))) : L2Spaceℂ n)) =ᵐ[volume]
      ⇑(𝓕 (testToSchwartzℂ φ) : 𝓢(Space n, ℂ)) :=
    (Lp.ext_iff.mp (by rw [hv, SchwartzMap.toLp_fourier_eq])).trans
      ((𝓕 (testToSchwartzℂ φ) : 𝓢(Space n, ℂ)).coeFn_toLp 2 volume)
  filter_upwards [hL, hR] with ξ hξ₁ hξ₂
  rw [hξ₁, hξ₂, SchwartzMap.fourier_laplacian_apply, Algebra.smul_def, Complex.coe_algebraMap]
  congr 1
  push_cast
  ring

/-- If `u ∈ H²(ℝⁿ)`, then `ξ ↦ (2π ‖ξ‖)² ‖𝓕 u ξ‖` belongs to `L²(ℝⁿ)`. -/
theorem memLp_sq_mul_fourier_h2ToL2L (u : H2Space n) :
    MemLp (fun ξ : Space n ↦
        (2 * π * ‖ξ‖) ^ 2 * ‖(𝓕 (toComplexL2 n (h2ToL2L n u)) : L2Spaceℂ n) ξ‖)
      2 (volume : Measure (Space n)) := by
  refine (Lp.memLp (𝓕 (toComplexL2 n (weakLaplacianL n u)) : L2Spaceℂ n)).norm.ae_eq ?_
  filter_upwards [fourier_ofReal_weakLaplacianL u] with ξ hξ
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _)]

/-- Plancherel formula for the weak Laplacian:
`‖Δu‖²_{L²} = ∫ (2π ‖ξ‖)^4 ‖𝓕 u(ξ)‖² dξ`. -/
theorem norm_weakLaplacianL_sq_eq_integral_fourier (u : H2Space n) :
    ‖weakLaplacianL n u‖ ^ 2 =
      ∫ ξ : Space n, (2 * π * ‖ξ‖) ^ 4 *
        ‖(𝓕 (toComplexL2 n (h2ToL2L n u)) : L2Spaceℂ n) ξ‖ ^ 2 := by
  rw [← toComplexL2_norm, ← Lp.norm_fourier_eq, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [fourier_ofReal_weakLaplacianL u] with ξ hξ
  rw [hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _),
    mul_pow, show ((2 * π * ‖ξ‖) ^ 2) ^ 2 = (2 * π * ‖ξ‖) ^ 4 by ring]

/-- Fourier characterization of `H²(ℝⁿ)`: if `f ∈ L²(ℝⁿ)` satisfies
`ξ ↦ (2π ‖ξ‖)² ‖𝓕 f ξ‖ ∈ L²(ℝⁿ)`, then `f` is the value of an element of `H²(ℝⁿ)`. -/
theorem exists_h2ToL2L_eq_of_memLp_fourier {f : L2Space n}
    (hf : MemLp (fun ξ : Space n ↦ (2 * π * ‖ξ‖) ^ 2 * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖)
      2 (volume : Measure (Space n))) :
    ∃ u : H2Space n, h2ToL2L n u = f := by
  have hmem : MemLp (fun ξ : Space n ↦
      ((1 + ‖ξ‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖)
      2 (volume : Measure (Space n)) := by
    have hmeas : AEStronglyMeasurable (fun ξ : Space n ↦
        ((1 + ‖ξ‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖) volume :=
      (((continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun ξ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos
          (sq_nonneg ‖ξ‖)).ne')).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (𝓕 (toComplexL2 n f) : L2Spaceℂ n)).norm
    refine ((Lp.memLp (𝓕 (toComplexL2 n f) : L2Spaceℂ n)).norm.add hf).mono' hmeas
      (.of_forall fun ξ ↦ ?_)
    have hpi : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
    have h1 : (1 + ‖ξ‖ ^ 2) ^ ((2 : ℝ) / 2) ≤ 1 + (2 * π * ‖ξ‖) ^ 2 := by
      have : ((1 + ‖ξ‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) = 1 + ‖ξ‖ ^ 2 := by norm_num
      rw [this]
      have hsq : ‖ξ‖ ^ 2 ≤ (2 * π * ‖ξ‖) ^ 2 := by
        rw [mul_pow]
        exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
      linarith
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
    calc (1 + ‖ξ‖ ^ 2) ^ ((2 : ℝ) / 2) * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖
        ≤ (1 + (2 * π * ‖ξ‖) ^ 2) * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ +
            (2 * π * ‖ξ‖) ^ 2 * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ := by ring
  have hsob := memSobolev_natCast_of_memLp_fourier (k := 2) (by simpa using hmem)
  have hfact : (1 : ℝ≥0∞) < 2 := by norm_num
  obtain ⟨w, hw⟩ := (MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq
    hfact (ENNReal.ofNat_ne_top) 2 f).mp hsob
  refine ⟨w, Lp.ext ?_⟩
  filter_upwards [h2ToL2L_ae_eq w, hw] with x hx1 hx2
  exact hx1.trans hx2

private lemma norm_h1GradL_realEvenMultiplier_le {m : Space n → ℝ}
    (hm : MemLp m ∞ (volume : Measure (Space n)))
    (heven : (fun ξ ↦ m (-ξ)) =ᵐ[volume] m) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ᵐ ξ ∂(volume : Measure (Space n)), |m ξ| ≤ C) (u w : H1Space n)
    (hw : h1ValueL n w = realEvenMultiplier n hm heven (h1ValueL n u)) :
    ‖h1GradL n w‖ ≤ C * ‖h1GradL n u‖ := by
  have h_pt : (⇑(𝓕 (toComplexL2 n (h1ValueL n w)) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (m ξ : ℂ) * (𝓕 (toComplexL2 n (h1ValueL n u)) : L2Spaceℂ n) ξ := by
    rw [hw]; exact fourier_toComplexL2_realEvenMultiplier hm heven (h1ValueL n u)
  have h_le : ∫ ξ : Space n,
        ((2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n (h1ValueL n w)) : L2Spaceℂ n) ξ‖) ^ 2 ≤
      ∫ ξ : Space n, C ^ 2 *
        ((2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n (h1ValueL n u)) : L2Spaceℂ n) ξ‖) ^ 2 := by
    refine integral_mono_ae (memLp_mul_fourier_h1ValueL w).integrable_sq
      ((memLp_mul_fourier_h1ValueL u).integrable_sq.const_mul (C ^ 2)) ?_
    filter_upwards [h_pt, hm_bound] with ξ h1 h2
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul : (2 * π * ‖ξ‖) * (|m ξ| * ‖(𝓕 (toComplexL2 n (h1ValueL n u)) : L2Spaceℂ n) ξ‖) ≤
        C * ((2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n (h1ValueL n u)) : L2Spaceℂ n) ξ‖) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) (norm_nonneg _))
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hmul 2
  have h_w : ‖h1GradL n w‖ ^ 2 = ∫ ξ : Space n,
      ((2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n (h1ValueL n w)) : L2Spaceℂ n) ξ‖) ^ 2 := by
    simpa only [mul_pow] using norm_h1GradL_sq_eq_integral_fourier w
  have h_u : ‖h1GradL n u‖ ^ 2 = ∫ ξ : Space n,
      ((2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n (h1ValueL n u)) : L2Spaceℂ n) ξ‖) ^ 2 := by
    simpa only [mul_pow] using norm_h1GradL_sq_eq_integral_fourier u
  rw [integral_const_mul] at h_le
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [← h_w, ← h_u, ← mul_pow] at h_le
  exact h_le

/-- A bounded real-even Fourier multiplier preserves `H¹(ℝⁿ)` and scales `‖∇u‖_{L²}` by `C`. -/
theorem exists_h1_realEvenMultiplier {m : Space n → ℝ}
    (hm : MemLp m ∞ (volume : Measure (Space n)))
    (heven : (fun ξ ↦ m (-ξ)) =ᵐ[volume] m) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ᵐ ξ ∂(volume : Measure (Space n)), |m ξ| ≤ C) (u : H1Space n) :
    ∃ w : H1Space n, h1ValueL n w = realEvenMultiplier n hm heven (h1ValueL n u) ∧
      ‖h1GradL n w‖ ≤ C * ‖h1GradL n u‖ := by
  let uf := realEvenMultiplier n hm heven (h1ValueL n u)
  have h_four : (⇑(𝓕 (toComplexL2 n uf) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (m ξ : ℂ) * (𝓕 (toComplexL2 n (h1ValueL n u)) : L2Spaceℂ n) ξ :=
    fourier_toComplexL2_realEvenMultiplier hm heven (h1ValueL n u)
  have hmem : MemLp (fun ξ : Space n ↦ (2 * π * ‖ξ‖) *
      ‖(𝓕 (toComplexL2 n uf) : L2Spaceℂ n) ξ‖) 2 (volume : Measure (Space n)) := by
    have hmeas : AEStronglyMeasurable (fun ξ : Space n ↦ (2 * π * ‖ξ‖) *
        ‖(𝓕 (toComplexL2 n uf) : L2Spaceℂ n) ξ‖) volume :=
      ((continuous_const.mul continuous_norm).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (𝓕 (toComplexL2 n uf) : L2Spaceℂ n)).norm
    refine ((memLp_mul_fourier_h1ValueL u).const_mul C).mono' hmeas ?_
    filter_upwards [h_four, hm_bound] with ξ h1 h2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg ξ))
      (norm_nonneg _)), h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  obtain ⟨w, hw⟩ := exists_h1ValueL_eq_of_memLp_fourier hmem
  exact ⟨w, hw, norm_h1GradL_realEvenMultiplier_le hm heven hC hm_bound u w hw⟩

/-- A real-even Fourier multiplier satisfying `(2π ‖ξ‖) |m(ξ)| ≤ C` maps `L²(ℝⁿ)` into `H¹(ℝⁿ)`
with gradient bound `‖∇(M f)‖_{L²} ≤ C ‖f‖_{L²}`. -/
theorem exists_h1_of_mul_realEvenMultiplier {m : Space n → ℝ}
    (hm : MemLp m ∞ (volume : Measure (Space n)))
    (heven : (fun ξ ↦ m (-ξ)) =ᵐ[volume] m) {C : ℝ} (hC : 0 ≤ C)
    (hm_bound : ∀ᵐ ξ ∂(volume : Measure (Space n)), (2 * π * ‖ξ‖) * |m ξ| ≤ C)
    (f : L2Space n) :
    ∃ w : H1Space n, h1ValueL n w = realEvenMultiplier n hm heven f ∧ ‖h1GradL n w‖ ≤ C * ‖f‖ := by
  let uf := realEvenMultiplier n hm heven f
  have huf : uf = realEvenMultiplier n hm heven f := rfl
  have hmem : MemLp (fun ξ : Space n ↦
      (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n uf) : L2Spaceℂ n) ξ‖)
      2 (volume : Measure (Space n)) := by
    have hmeas : AEStronglyMeasurable (fun ξ : Space n ↦ (2 * π * ‖ξ‖) *
        ‖(𝓕 (toComplexL2 n uf) : L2Spaceℂ n) ξ‖) volume :=
      ((continuous_const.mul continuous_norm).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (𝓕 (toComplexL2 n uf) : L2Spaceℂ n)).norm
    refine ((Lp.memLp (𝓕 (toComplexL2 n f) : L2Spaceℂ n)).norm.const_mul C).mono' hmeas ?_
    filter_upwards [fourier_toComplexL2_realEvenMultiplier hm heven f, hm_bound] with ξ h1 h2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg ξ))
      (norm_nonneg _)), huf, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  obtain ⟨w, hw⟩ := exists_h1ValueL_eq_of_memLp_fourier hmem
  refine ⟨w, hw, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_⟩
  rw [norm_h1GradL_sq_eq_integral_fourier w, mul_pow, ← toComplexL2_norm f, ← Lp.norm_fourier_eq,
    ← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
  have hint_w : Integrable (fun ξ : Space n ↦
      (2 * π * ‖ξ‖) ^ 2 * ‖(𝓕 (toComplexL2 n (h1ValueL n w)) : L2Spaceℂ n) ξ‖ ^ 2) :=
    (memLp_mul_fourier_h1ValueL w).integrable_sq.congr (.of_forall fun ξ ↦ mul_pow _ _ 2)
  have hint_f : Integrable (fun ξ : Space n ↦
      C ^ 2 * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ ^ 2) :=
    ((Lp.memLp (𝓕 (toComplexL2 n f) : L2Spaceℂ n)).integrable_norm_pow two_ne_zero).const_mul _
  refine integral_mono_ae hint_w hint_f ?_
  filter_upwards [fourier_toComplexL2_realEvenMultiplier hm heven f, hm_bound] with ξ h1 h2
  rw [hw, huf, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsq : ((2 * π * ‖ξ‖) * |m ξ|) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg _)) h2 2
  calc (2 * π * ‖ξ‖) ^ 2 * (|m ξ| * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖) ^ 2
      = ((2 * π * ‖ξ‖) * |m ξ|) ^ 2 * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ ^ 2 := by ring
    _ ≤ C ^ 2 * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- A bounded real-even Fourier multiplier preserves `H²(ℝⁿ)` and commutes with `weakLaplacianL`. -/
theorem exists_h2_realEvenMultiplier {m : Space n → ℝ}
    (hm : MemLp m ∞ (volume : Measure (Space n)))
    (heven : (fun ξ ↦ m (-ξ)) =ᵐ[volume] m) {C : ℝ}
    (hm_bound : ∀ᵐ ξ ∂(volume : Measure (Space n)), |m ξ| ≤ C) (u : H2Space n) :
    ∃ w : H2Space n,
      h2ToL2L n w = realEvenMultiplier n hm heven (h2ToL2L n u) ∧
      weakLaplacianL n w = realEvenMultiplier n hm heven (weakLaplacianL n u) := by
  let uf := realEvenMultiplier n hm heven (h2ToL2L n u)
  have huf : uf = realEvenMultiplier n hm heven (h2ToL2L n u) := rfl
  have hmem : MemLp (fun ξ : Space n ↦ (2 * π * ‖ξ‖) ^ 2 *
      ‖(𝓕 (toComplexL2 n uf) : L2Spaceℂ n) ξ‖) 2 (volume : Measure (Space n)) := by
    have hmeas : AEStronglyMeasurable (fun ξ : Space n ↦ (2 * π * ‖ξ‖) ^ 2 *
        ‖(𝓕 (toComplexL2 n uf) : L2Spaceℂ n) ξ‖) volume :=
      (((continuous_const.mul continuous_norm).pow 2).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable (𝓕 (toComplexL2 n uf) : L2Spaceℂ n)).norm
    refine ((memLp_sq_mul_fourier_h2ToL2L u).const_mul C).mono' hmeas ?_
    filter_upwards [fourier_toComplexL2_realEvenMultiplier hm heven (h2ToL2L n u),
      hm_bound] with ξ h1 h2
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)),
      huf, h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc (2 * π * ‖ξ‖) ^ 2 * (|m ξ| * ‖(𝓕 (toComplexL2 n (h2ToL2L n u)) : L2Spaceℂ n) ξ‖)
        = |m ξ| * ((2 * π * ‖ξ‖) ^ 2 * ‖(𝓕 (toComplexL2 n (h2ToL2L n u)) : L2Spaceℂ n) ξ‖) := by
          ring
      _ ≤ C * ((2 * π * ‖ξ‖) ^ 2 * ‖(𝓕 (toComplexL2 n (h2ToL2L n u)) : L2Spaceℂ n) ξ‖) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg _) (norm_nonneg _))
  obtain ⟨w, hw⟩ := exists_h2ToL2L_eq_of_memLp_fourier hmem
  refine ⟨w, hw, toComplexL2_injective n ?_⟩
  apply (Lp.fourierTransformₗᵢ (Space n) ℂ).injective
  change (𝓕 (toComplexL2 n (weakLaplacianL n w)) : L2Spaceℂ n) =
    (𝓕 (toComplexL2 n (realEvenMultiplier n hm heven (weakLaplacianL n u))) : L2Spaceℂ n)
  apply Lp.ext
  filter_upwards [fourier_ofReal_weakLaplacianL w,
    fourier_toComplexL2_realEvenMultiplier hm heven (weakLaplacianL n u),
    fourier_toComplexL2_realEvenMultiplier hm heven (h2ToL2L n u),
    fourier_ofReal_weakLaplacianL u] with ξ h1 h2 h3 h4
  rw [h1, hw, huf, h3, h2, h4]
  ring

end Papers.arxiv_2111_01433
