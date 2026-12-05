/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Delplace, "Berry-Chern monopoles and
   spectral flows", arXiv:2110.13024 (v1), https://arxiv.org/abs/2110.13024. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13024.Defs
public import Papers.arxiv_2110_13024.SpinAndBerry
public import Papers.arxiv_2110_13024.DegreeAndWeyl
public import Papers.arxiv_2110_13024.HermiteLadder
public import Papers.arxiv_2110_13024.DiracWeylPolariton
public import Papers.arxiv_2110_13024.FredholmIndex
public import PaperLib.Geometry.Manifold.MappingDegree
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DeRham.Circle
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Sphere.Connected

/-!
# Shallow-Water Reduction, Appendices A–C, and Case-1 Source Discrepancies

This module formalizes Appendices A–C of Pierre Delplace, *Berry-Chern monopoles and spectral
flows* (`arXiv:2110.13024v1`, CC BY 4.0) together with standard-Lean-axioms disproofs of all
verified Case-1 source discrepancies in `Berry-Chern_monopoles.tex`:

* **Appendix A (`wignerSymbol`, `weylKernel`, `wignerSymbol_weylKernel_sep`)**: exact Wigner–Weyl
  kernel transform, Fourier inversion on separable Schwartz symbols `σ(x, p) = f(x) g(p)`, and
  the diagonal-collapse counterexample `wignerTransform_l1846_counterexample`.
* **Appendix B (`circleWindingIntegral`, `mpullback_circleAngularForm_normalizedCircleMap`,
  `mpullback_sphereAreaForm_sphereNormMap`)**: `S¹` winding integral (`eq:2000`) linked to
  `Orientation.integralTopForm_sphereVolumeForm_one` and `TauCeti.circleAngularForm`, and the `S²`
  cross-product Jacobian form (`eq:2022`) linked to `TauCeti.sphereAreaForm` and Brouwer degree.
* **Appendix C (`shallowWaterS1`, `shallowWaterS2`, `shallowWaterS3`,
  `shallowWaterOp_conj_shallowWaterU`, `shallowWaterOp_kelvinMode`, `shallowWaterOp_yanaiMode`)**:
  `su(2)` decomposition of `shallowWaterOp`, unitary equivalence with the spin-1 `h · Ŝ` operator
  (repairing L2070, L2077 `α = √(L/R)`, and L2090 `α / √2`), Fredholm indices `2 m_S`, and the
  repaired equatorial Kelvin and Yanai eigenmodes (`δu = δh`).
* **Case-1 Source Discrepancies**: standard-Lean-axioms disproofs for
  `erratum_L248_dirac_ground_energy_ne`, `erratum_L332_weyl_fn2_ccr_fails`, and
  `wignerTransform_l1846_counterexample` (with the remaining Case-1 source discrepancy disproofs in
  `SourceErrata.lean`).
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Metric SchwartzMap Topology
open scoped Bundle EuclideanSpace FourierTransform InnerProductSpace Manifold
open scoped Matrix.Norms.Operator RealInnerProductSpace

namespace Papers.arxiv_2110_13024

/-! ### Appendix A: Wigner–Weyl kernel transform and Fourier inversion -/

/-- The Wigner transform recovering a symbol `σ(x, p)` from an operator integral kernel `K(u, v)`
at semiclassical parameter `ε` (`eq:Wigner_transform`, repaired argument `(x + s/2, x - s/2)`). -/
def wignerSymbol (K : ℝ × ℝ → ℂ) (ε x p : ℝ) : ℂ :=
  ∫ s : ℝ, K (x + s / 2, x - s / 2) * Complex.exp (-Complex.I * ((p * s / ε : ℝ) : ℂ))

theorem wignerSymbol_def (K : ℝ × ℝ → ℂ) (ε x p : ℝ) :
    wignerSymbol K ε x p =
      ∫ s : ℝ, K (x + s / 2, x - s / 2) * Complex.exp (-Complex.I * ((p * s / ε : ℝ) : ℂ)) :=
  (rfl)

@[simp]
theorem wignerSymbol_apply (K : ℝ × ℝ → ℂ) (ε x p : ℝ) :
    wignerSymbol K ε x p =
      ∫ s : ℝ, K (x + s / 2, x - s / 2) * Complex.exp (-Complex.I * ((p * s / ε : ℝ) : ℂ)) :=
  (rfl)

/-- The Weyl quantization integral kernel `K(q.1, q.2)` of a symbol `σ(x, ξ)`
(`eq:Weyl_transform`). -/
def weylKernel (σ : ℝ × ℝ → ℂ) (ε : ℝ) (q : ℝ × ℝ) : ℂ :=
  ((2 * Real.pi * ε : ℝ) : ℂ)⁻¹ *
    ∫ ξ : ℝ, σ ((q.1 + q.2) / 2, ξ) * Complex.exp (Complex.I * ((ξ * (q.1 - q.2) / ε : ℝ) : ℂ))

theorem weylKernel_def (σ : ℝ × ℝ → ℂ) (ε : ℝ) (q : ℝ × ℝ) :
    weylKernel σ ε q =
      ((2 * Real.pi * ε : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ,
          σ ((q.1 + q.2) / 2, ξ) * Complex.exp (Complex.I * ((ξ * (q.1 - q.2) / ε : ℝ) : ℂ)) :=
  (rfl)

@[simp]
theorem weylKernel_apply (σ : ℝ × ℝ → ℂ) (ε : ℝ) (q : ℝ × ℝ) :
    weylKernel σ ε q =
      ((2 * Real.pi * ε : ℝ) : ℂ)⁻¹ *
        ∫ ξ : ℝ,
          σ ((q.1 + q.2) / 2, ξ) * Complex.exp (Complex.I * ((ξ * (q.1 - q.2) / ε : ℝ) : ℂ)) :=
  (rfl)

/-- Literal formula printed at L1846 (`eq:Wigner_transform`), where `x - (x - x') / 2` collapses
to `(x + x') / 2` on the diagonal. -/
def wignerTransformL1846 (K : ℝ × ℝ → ℂ) (ε x p : ℝ) : ℂ :=
  ∫ s : ℝ, K ((x + s) / 2, x - (x - s) / 2) * Complex.exp (-Complex.I * ((p * s / ε : ℝ) : ℂ))

theorem wignerTransformL1846_def (K : ℝ × ℝ → ℂ) (ε x p : ℝ) :
    wignerTransformL1846 K ε x p =
      ∫ s : ℝ,
        K ((x + s) / 2, x - (x - s) / 2) * Complex.exp (-Complex.I * ((p * s / ε : ℝ) : ℂ)) :=
  (rfl)

/-- Wigner–Weyl inversion on separable symbols `σ(x, ξ) = f(x) g(ξ)` with `g : 𝓢(ℝ, ℂ)` and
`0 < ε`. -/
theorem wignerSymbol_weylKernel_sep (f : ℝ → ℂ) (g : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) (x p : ℝ) :
    wignerSymbol (weylKernel (fun q ↦ f q.1 * g q.2) ε) ε x p = f x * g p := by
  let c : ℝ := 2 * Real.pi * ε
  have hc_pos : 0 < c := mul_pos (mul_pos two_pos Real.pi_pos) hε
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hinner (s : ℝ) :
      weylKernel (fun q ↦ f q.1 * g q.2) ε (x + s / 2, x - s / 2) =
        f x * ((c : ℂ)⁻¹ * ((𝓕⁻ g : 𝓢(ℝ, ℂ)) (s / c))) := by
    rw [weylKernel_apply]
    have hmid : ((x + s / 2) + (x - s / 2)) / 2 = x := by ring
    have hdiff : (x + s / 2) - (x - s / 2) = s := by ring
    dsimp only; rw [hmid, hdiff]
    have hpt :
        (fun ξ : ℝ ↦
            f x * g ξ * Complex.exp (Complex.I * ((ξ * s / ε : ℝ) : ℂ))) =
          fun ξ : ℝ ↦
            f x * (Complex.exp ((↑(2 * Real.pi * ⟪ξ, s / c⟫_ℝ) : ℂ) * Complex.I) • g ξ) := by
      ext ξ
      have hexp : Complex.I * ((ξ * s / ε : ℝ) : ℂ) =
          (↑(2 * Real.pi * ⟪ξ, s / c⟫_ℝ) : ℂ) * Complex.I := by
        rw [RCLike.inner_apply, conj_trivial]
        have hr : ξ * s / ε = 2 * Real.pi * (s / c * ξ) := by
          dsimp only [c]; field_simp [Real.pi_ne_zero, hε.ne']
        rw [hr]; push_cast; ring
      rw [smul_eq_mul, hexp]; ring
    rw [hpt, integral_const_mul, ← Real.fourierInv_eq' (g : ℝ → ℂ) (s / c),
      ← SchwartzMap.fourierInv_coe g]
    dsimp only [c]; push_cast; ring
  let h : 𝓢(ℝ, ℂ) := 𝓕⁻ g
  rw [wignerSymbol_apply]
  have houter :
      (fun s : ℝ ↦
          weylKernel (fun q ↦ f q.1 * g q.2) ε (x + s / 2, x - s / 2) *
            Complex.exp (-Complex.I * ((p * s / ε : ℝ) : ℂ))) =
        fun s : ℝ ↦
          (f x * (c : ℂ)⁻¹) *
            (Complex.exp ((↑(-2 * Real.pi * (s / c) * p) : ℂ) * Complex.I) • h (s / c)) := by
    ext s; rw [hinner s, smul_eq_mul]
    have hexp : -Complex.I * ((p * s / ε : ℝ) : ℂ) =
        (↑(-2 * Real.pi * (s / c) * p) : ℂ) * Complex.I := by
      have hr : -(p * s / ε) = -2 * Real.pi * (s / c) * p := by
        dsimp only [c]; field_simp [Real.pi_ne_zero, hε.ne']
      rw [← hr]; push_cast; ring
    rw [← hexp]; ring
  rw [houter, integral_const_mul]
  have hcov :=
    Measure.integral_comp_div
      (fun u : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * u * p) : ℂ) * Complex.I) • h u) c
  rw [hcov, abs_of_pos hc_pos, ← Real.fourier_real_eq_integral_exp_smul (h : ℝ → ℂ) p,
    ← SchwartzMap.fourier_coe h, Complex.real_smul]
  have hinv : (𝓕 h : 𝓢(ℝ, ℂ)) = g := FourierTransform.fourier_fourierInv_eq g
  rw [hinv]; field_simp [hc_ne]

/-- **Erratum (`eq:Wigner_transform`, L1846)**: the literal L1846 argument `(x + x') / 2` and
`x - (x - x') / 2 = (x + x') / 2` evaluates `K` strictly on the diagonal, collapsing the Weyl
kernel of `σ(x, p) = φ₀(x) φ₁(p)` identically to `0`, whereas `wignerSymbol` recovers `σ(0, 1)`. -/
theorem wignerTransform_l1846_counterexample :
    let σ : ℝ × ℝ → ℂ := fun q ↦ hermiteSchwartzC 0 q.1 * hermiteSchwartzC 1 q.2
    let K : ℝ × ℝ → ℂ := weylKernel σ 1
    (∀ x p : ℝ, wignerTransformL1846 K 1 x p = 0) ∧
      wignerSymbol K 1 0 1 = hermiteSchwartzC 0 0 * hermiteSchwartzC 1 1 ∧
      wignerSymbol K 1 0 1 ≠ 0 := by
  intro σ K
  have hodd : ∫ ξ : ℝ, (hermiteSchwartzC 1 ξ : ℂ) = 0 := by
    have hr : ∫ ξ : ℝ, TauCeti.hermiteFunction 1 ξ = 0 := by
      have hcov := Measure.integral_comp_mul_right (fun ξ : ℝ ↦ TauCeti.hermiteFunction 1 ξ) (-1)
      simp only [abs_inv, abs_neg, abs_one, inv_one, one_smul, mul_neg, mul_one,
        TauCeti.hermiteFunction_neg, pow_one, neg_mul, integral_neg, one_mul] at hcov
      linarith
    have hcoe : (fun ξ : ℝ ↦ (hermiteSchwartzC 1 ξ : ℂ)) =
        fun ξ : ℝ ↦ ((TauCeti.hermiteFunction 1 ξ : ℝ) : ℂ) :=
      funext (hermiteSchwartzC_apply 1)
    rw [hcoe]
    exact (integral_ofReal (μ := volume) (f := TauCeti.hermiteFunction 1) (𝕜 := ℂ)).trans
      (by rw [hr]; simp)
  have hdiag (u : ℝ) : K (u, u) = 0 := by
    dsimp only [K, σ]; rw [weylKernel_apply]
    simp only [sub_self, mul_zero, zero_div, Complex.ofReal_zero, Complex.exp_zero, mul_one,
      integral_const_mul, hodd]
  refine ⟨fun x p ↦ ?_, ?_, ?_⟩
  · rw [wignerTransformL1846_def]
    have hpt (s : ℝ) : K ((x + s) / 2, x - (x - s) / 2) = 0 := by
      rw [show x - (x - s) / 2 = (x + s) / 2 by ring, hdiag]
    simp [hpt]
  · exact wignerSymbol_weylKernel_sep (hermiteSchwartzC 0) (hermiteSchwartzC 1) one_pos 0 1
  · rw [wignerSymbol_weylKernel_sep (hermiteSchwartzC 0) (hermiteSchwartzC 1) one_pos 0 1]
    have h00 : hermiteSchwartzC 0 0 ≠ 0 := by
      rw [hermiteSchwartzC_apply, TauCeti.hermiteFunction_zero, zero_pow two_ne_zero, zero_div,
        neg_zero, Real.exp_zero, one_div]
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr
        (Real.sqrt_pos.mpr Real.pi_pos)).ne')
    have h11 : hermiteSchwartzC 1 1 ≠ 0 := by
      rw [hermiteSchwartzC_apply, TauCeti.hermiteFunction_one_eq]
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero
        (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne' one_ne_zero)
          (Real.exp_pos _).ne')
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne')
    exact mul_ne_zero h00 h11

/-! ### Appendix B: `S¹` winding and `S²` cross-product Jacobian forms -/

section AppendixB

open scoped ContDiff

/-- Normalized winding integral `(2π)⁻¹ ∫_a^b (x y' - y x') / (x² + y²) dt` (`eq:2000`). -/
def circleWindingIntegral (γ : ℝ → ℝ × ℝ) (a b : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ t in a..b,
      ((γ t).1 * deriv (fun s ↦ (γ s).2) t - (γ t).2 * deriv (fun s ↦ (γ s).1) t) /
        ((γ t).1 ^ 2 + (γ t).2 ^ 2)

theorem circleWindingIntegral_def (γ : ℝ → ℝ × ℝ) (a b : ℝ) :
    circleWindingIntegral γ a b =
      (2 * Real.pi)⁻¹ *
        ∫ t in a..b,
          ((γ t).1 * deriv (fun s ↦ (γ s).2) t - (γ t).2 * deriv (fun s ↦ (γ s).1) t) /
            ((γ t).1 ^ 2 + (γ t).2 ^ 2) :=
  (rfl)

@[simp]
theorem circleWindingIntegral_apply (γ : ℝ → ℝ × ℝ) (a b : ℝ) :
    circleWindingIntegral γ a b =
      (2 * Real.pi)⁻¹ *
        ∫ t in a..b,
          ((γ t).1 * deriv (fun s ↦ (γ s).2) t - (γ t).2 * deriv (fun s ↦ (γ s).1) t) /
            ((γ t).1 ^ 2 + (γ t).2 ^ 2) :=
  (rfl)

/-- Comparison between `TauCeti.circleAngularForm` on `Circle` and the unit-circle volume form
`o.sphereVolumeForm` integrated via `Orientation.integralTopForm_sphereVolumeForm_one`. -/
theorem integralTopForm_circleAngularForm_eq_sphereVolumeForm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2)) :
    TauCeti.integralTopForm TauCeti.circleOrientation TauCeti.circleAngularForm =
      TauCeti.integralTopForm o.sphereOrientation o.sphereVolumeForm.1 := by
  rw [TauCeti.integralTopForm_circleOrientation_circleAngularForm,
    Orientation.integralTopForm_sphereVolumeForm_one o]

/-- The `S¹` winding integral of `(cos(d t), sin(d t))` over `[0, 2π]` equals `d` and agrees
with the normalized path integral of `TauCeti.circleAngularForm` (`eq:2000`). -/
theorem circleWindingIntegral_cos_sin (d : ℝ) :
    circleWindingIntegral (fun t ↦ (Real.cos (d * t), Real.sin (d * t))) 0 (2 * Real.pi) = d ∧
      TauCeti.pathIntegral TauCeti.circleAngularForm (fun t ↦ Circle.exp (d * t))
          0 (2 * Real.pi) /
        TauCeti.integralTopForm TauCeti.circleOrientation TauCeti.circleAngularForm = d := by
  have hd_cos (t : ℝ) : deriv (fun s : ℝ ↦ Real.cos (d * s)) t = -Real.sin (d * t) * d := by
    have h := (Real.hasDerivAt_cos (d * t)).comp t ((hasDerivAt_id t).const_mul d)
    simpa [Function.comp_def, mul_one] using h.deriv
  have hd_sin (t : ℝ) : deriv (fun s : ℝ ↦ Real.sin (d * s)) t = Real.cos (d * t) * d := by
    have h := (Real.hasDerivAt_sin (d * t)).comp t ((hasDerivAt_id t).const_mul d)
    simpa [Function.comp_def, mul_one] using h.deriv
  have hint :
      circleWindingIntegral (fun t ↦ (Real.cos (d * t), Real.sin (d * t))) 0 (2 * Real.pi) = d := by
    rw [circleWindingIntegral_apply]
    have hpt :
        (fun t : ℝ ↦
            (Real.cos (d * t) * deriv (fun s ↦ Real.sin (d * s)) t -
              Real.sin (d * t) * deriv (fun s ↦ Real.cos (d * s)) t) /
              (Real.cos (d * t) ^ 2 + Real.sin (d * t) ^ 2)) =
          fun _ : ℝ ↦ d := by
      ext t
      rw [hd_cos, hd_sin,
        show Real.cos (d * t) * (Real.cos (d * t) * d) -
            Real.sin (d * t) * (-Real.sin (d * t) * d) =
          (Real.cos (d * t) ^ 2 + Real.sin (d * t) ^ 2) * d by ring,
        Real.cos_sq_add_sin_sq, one_mul, div_one]
    rw [hpt, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  refine ⟨hint, ?_⟩
  have hpi :
      TauCeti.pathIntegral TauCeti.circleAngularForm
          (fun t ↦ Circle.exp (d * t)) 0 (2 * Real.pi) = d * (2 * Real.pi) := by
    have hcmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 Circle.exp := contMDiff_circleExp (m := 1)
    have hc := TauCeti.pathIntegral_comp_mul_add
      (TauCeti.isSmoothForm_circleAngularForm.of_le zero_le) hcmd d 0 0 (2 * Real.pi)
    simp only [mul_zero, add_zero] at hc
    rw [hc, TauCeti.pathIntegral_circleAngularForm_circleExp, sub_zero]
  rw [hpi, TauCeti.integralTopForm_circleOrientation_circleAngularForm]
  field_simp [Real.pi_ne_zero]

/-- Normalize a nonvanishing `ℂ`-valued map `h : M → ℂ` to `Circle`. -/
def normalizedCircleMap {M : Type*} {h : M → ℂ} (hh : ∀ x : M, h x ≠ 0) (x : M) : Circle :=
  ⟨NormedSpace.normalize (h x), mem_sphere_zero_iff_norm.2 <|
    NormedSpace.norm_normalize_eq_one_iff.2 (hh x)⟩

theorem normalizedCircleMap_def {M : Type*} {h : M → ℂ} (hh : ∀ x : M, h x ≠ 0) (x : M) :
    normalizedCircleMap hh x =
      ⟨NormedSpace.normalize (h x), mem_sphere_zero_iff_norm.2 <|
        NormedSpace.norm_normalize_eq_one_iff.2 (hh x)⟩ := (rfl)

@[simp]
theorem coe_normalizedCircleMap {M : Type*} {h : M → ℂ} (hh : ∀ x : M, h x ≠ 0) (x : M) :
    (normalizedCircleMap hh x : ℂ) = NormedSpace.normalize (h x) := (rfl)

private lemma hasFDerivAt_normalize_ne {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {w : V} (hw : w ≠ 0) :
    HasFDerivAt (NormedSpace.normalize : V → V)
      (‖w‖⁻¹ • ContinuousLinearMap.id ℝ V -
        (‖w‖ ^ 3)⁻¹ • (innerSL ℝ w).smulRight w) w := by
  have hnorm := TauCeti.hasFDerivAt_norm_of_ne hw
  have hinv_norm : HasFDerivAt (fun y : V ↦ ‖y‖⁻¹)
      (-(‖w‖ ^ 2)⁻¹ • (‖w‖⁻¹ • innerSL ℝ w)) w :=
    (hasDerivAt_inv (norm_ne_zero_iff.mpr hw)).comp_hasFDerivAt w hnorm
  refine (hinv_norm.smul (hasFDerivAt_id w)).congr_fderiv ?_
  ext u
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, id_eq, smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul, smul_smul]; congr 2; ring

/-- Pointwise pullback identity on `S¹` (`eq:2000`): pulling back `TauCeti.circleAngularForm`
along `h / ‖h‖ : M → Circle` yields `(h_x dh_y - h_y dh_x) / (h_x² + h_y²)`. -/
theorem mpullback_circleAngularForm_normalizedCircleMap {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {h : M → ℂ} (hh : ∀ x : M, h x ≠ 0)
    (x : M) (hx : ContMDiffAt I 𝓘(ℝ, ℂ) 1 h x) (v : Fin 1 → TangentSpace I x) :
    TauCeti.mpullback I (𝓡 1) (normalizedCircleMap hh) TauCeti.circleAngularForm x v =
      (‖h x‖ ^ 2)⁻¹ *
        ((h x).re * (mfderiv I 𝓘(ℝ, ℂ) h x (v 0)).im -
          (h x).im * (mfderiv I 𝓘(ℝ, ℂ) h x (v 0)).re) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let U : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let g : M → U := fun y ↦ ⟨h y, hh y⟩
  have hg : ContMDiffAt I 𝓘(ℝ, ℂ) 1 g x := by
    rw [← TauCeti.ContMDiffAt.subtypeVal_comp_iff U g x]; exact hx
  have hn_cd : ContMDiffAt I (𝓡 1) 1 (normalizedCircleMap hh) x :=
    ((TauCeti.contMDiff_normalize_sphere (E := ℂ) (n := 1) (m := 1)).contMDiffAt).comp x hg
  have hn_md : MDifferentiableAt I (𝓡 1) (normalizedCircleMap hh) x :=
    hn_cd.mdifferentiableAt one_ne_zero
  have hι_cd : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 (fun z : Circle ↦ (z : ℂ)) :=
    contMDiff_coe_sphere (m := 1)
  have hι_md : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ))
      (normalizedCircleMap hh x) :=
    hι_cd.mdifferentiableAt one_ne_zero
  have hx_md : MDifferentiableAt I 𝓘(ℝ, ℂ) h x := hx.mdifferentiableAt one_ne_zero
  have hmv :
      mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) (normalizedCircleMap hh x)
          (mfderiv I (𝓡 1) (normalizedCircleMap hh) x (v 0)) =
        fderiv ℝ NormedSpace.normalize (h x) (mvfderiv I h x (v 0)) := by
    calc mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) (normalizedCircleMap hh x)
            (mfderiv I (𝓡 1) (normalizedCircleMap hh) x (v 0))
        = mvfderiv I ((fun z : Circle ↦ (z : ℂ)) ∘ normalizedCircleMap hh) x (v 0) :=
          (mvfderiv_comp_apply x hι_md hn_md (v 0)).symm
      _ = mvfderiv I (NormedSpace.normalize ∘ h) x (v 0) := rfl
      _ = fderiv ℝ NormedSpace.normalize (h x) (mvfderiv I h x (v 0)) :=
          TauCeti.mvfderiv_comp_apply_of_differentiableAt
            (hasFDerivAt_normalize_ne (hh x)).differentiableAt hx_md (v 0)
  rw [TauCeti.mpullback_apply, TauCeti.circleAngularForm_def, TauCeti.mpullback_apply]
  change (TauCeti.planeAngularForm (normalizedCircleMap hh x : ℂ) fun i ↦
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) (normalizedCircleMap hh x)
      (mfderiv I (𝓡 1) (normalizedCircleMap hh) x (v i))) = _
  rw [TauCeti.planeAngularForm_apply, coe_normalizedCircleMap, hmv,
    (hasFDerivAt_normalize_ne (hh x)).fderiv, ← mvfderiv_apply_eq_mfderiv_apply]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Complex.real_smul]
  rw [show NormedSpace.normalize (h x) = ‖h x‖⁻¹ • h x from rfl, Complex.real_smul]
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

/-- Normalize a nonvanishing `ℝ³`-valued map `h : M → EuclideanSpace ℝ (Fin 3)` to `S²`. -/
def sphereNormMap {M : Type*} {h : M → EuclideanSpace ℝ (Fin 3)} (hh : ∀ x : M, h x ≠ 0)
    (x : M) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨NormedSpace.normalize (h x), mem_sphere_zero_iff_norm.2 <|
    NormedSpace.norm_normalize_eq_one_iff.2 (hh x)⟩

theorem sphereNormMap_def {M : Type*} {h : M → EuclideanSpace ℝ (Fin 3)}
    (hh : ∀ x : M, h x ≠ 0) (x : M) :
    sphereNormMap hh x =
      ⟨NormedSpace.normalize (h x), mem_sphere_zero_iff_norm.2 <|
        NormedSpace.norm_normalize_eq_one_iff.2 (hh x)⟩ := (rfl)

@[simp]
theorem coe_sphereNormMap {M : Type*} {h : M → EuclideanSpace ℝ (Fin 3)}
    (hh : ∀ x : M, h x ≠ 0) (x : M) :
    (sphereNormMap hh x : EuclideanSpace ℝ (Fin 3)) = NormedSpace.normalize (h x) := (rfl)

theorem contMDiff_sphereNormMap {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {h : M → EuclideanSpace ℝ (Fin 3)} (hh : ∀ x : M, h x ≠ 0) {k : WithTop ℕ∞}
    (hs : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) k h) :
    ContMDiff I (𝓡 2) k (sphereNormMap hh) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hg : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) k
      (fun y : M ↦ (⟨h y, hh y⟩ :
        (⟨{0}ᶜ, isOpen_compl_singleton⟩ :
          TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))) :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 hs
  exact ((TauCeti.contMDiff_normalize_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
    (m := k)).comp hg).congr fun _ ↦ Subtype.ext rfl

/-- Pointwise cross-product pullback identity on `S²` (`eq:2022`): pulling back
`TauCeti.sphereAreaForm` along `h / ‖h‖ : M → S²` equals `(h / ‖h‖³) · (dh(v₀) × dh(v₁))`. -/
theorem mpullback_sphereAreaForm_sphereNormMap {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {h : M → EuclideanSpace ℝ (Fin 3)}
    (hh : ∀ x : M, h x ≠ 0) (x : M) (hx : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 h x)
    (v : Fin 2 → TangentSpace I x) :
    TauCeti.mpullback I (𝓡 2) (sphereNormMap hh) TauCeti.sphereAreaForm.1 x v =
      (‖h x‖ ^ 3)⁻¹ *
        (WithLp.ofLp (h x) ⬝ᵥ
          (WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) h x (v 0)) ⨯₃
            WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) h x (v 1)))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  have hg : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1
      (fun y : M ↦ (⟨h y, hh y⟩ :
        (⟨{0}ᶜ, isOpen_compl_singleton⟩ :
          TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))) x :=
    (TauCeti.ContMDiffAt.subtypeVal_comp_iff _ _ x).1 hx
  have hn_cd : ContMDiffAt I (𝓡 2) 1 (sphereNormMap hh) x :=
    (((TauCeti.contMDiff_normalize_sphere
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := 1)).contMDiffAt).comp x hg
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ Subtype.ext rfl)
  have hn_md : MDifferentiableAt I (𝓡 2) (sphereNormMap hh) x := hn_cd.mdifferentiableAt one_ne_zero
  have hι_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      (sphereNormMap hh x) :=
    (contMDiff_coe_sphere (n := 2) (m := 1)).mdifferentiableAt one_ne_zero
  have hx_md : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) h x :=
    hx.mdifferentiableAt one_ne_zero
  have hmv (i : Fin 2) :
      mvfderiv (𝓡 2)
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          (sphereNormMap hh x) (mfderiv I (𝓡 2) (sphereNormMap hh) x (v i)) =
        ‖h x‖⁻¹ • mvfderiv I h x (v i) -
          ((‖h x‖ ^ 3)⁻¹ * ⟪h x, mvfderiv I h x (v i)⟫_ℝ) • h x := by
    calc mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            (sphereNormMap hh x) (mfderiv I (𝓡 2) (sphereNormMap hh) x (v i))
        = mvfderiv I (((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) ∘ sphereNormMap hh) x (v i) :=
          (mvfderiv_comp_apply x hι_md hn_md (v i)).symm
      _ = mvfderiv I (NormedSpace.normalize ∘ h) x (v i) := rfl
      _ = fderiv ℝ NormedSpace.normalize (h x) (mvfderiv I h x (v i)) :=
          TauCeti.mvfderiv_comp_apply_of_differentiableAt
            (hasFDerivAt_normalize_ne (hh x)).differentiableAt hx_md (v i)
      _ = _ := by
          rw [(hasFDerivAt_normalize_ne (hh x)).fderiv]
          simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  rw [TauCeti.mpullback_apply]
  have hev := TauCeti.eval₂_sphereAreaForm (sphereNormMap hh x)
    (mfderiv I (𝓡 2) (sphereNormMap hh) x (v 0)) (mfderiv I (𝓡 2) (sphereNormMap hh) x (v 1))
  rw [TauCeti.SmoothBundleForm.eval₂_apply] at hev
  have hv_eq : (fun i ↦ mfderiv I (𝓡 2) (sphereNormMap hh) x (v i)) =
      ![mfderiv I (𝓡 2) (sphereNormMap hh) x (v 0),
        mfderiv I (𝓡 2) (sphereNormMap hh) x (v 1)] := by
    ext i; fin_cases i <;> rfl
  have hmv0 : WithLp.ofLp (mvfderiv I h x (v 0)) =
      WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) h x (v 0)) :=
    congrArg WithLp.ofLp (mvfderiv_apply_eq_mfderiv_apply h x (v 0))
  have hmv1 : WithLp.ofLp (mvfderiv I h x (v 1)) =
      WithLp.ofLp (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) h x (v 1)) :=
    congrArg WithLp.ofLp (mvfderiv_apply_eq_mfderiv_apply h x (v 1))
  rw [hv_eq, hev, hmv 0, hmv 1, coe_sphereNormMap]
  change WithLp.ofLp (‖h x‖⁻¹ • h x) ⬝ᵥ _ = _
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, hmv0, hmv1, cross_apply, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Global `S²` Brouwer degree cross-product integral formula (`eq:2022`). -/
theorem degreeAtRegularValue_sphereNormMap_eq_integralTopForm
    {h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)}
    (hh : ∀ x, h x ≠ 0) (hs : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ h)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hy : TauCeti.IsRegularValue (𝓡 2) (𝓡 2) (sphereNormMap hh) y) :
    (4 * Real.pi)⁻¹ *
        TauCeti.integralTopForm stdSphereOrientation
          (TauCeti.mpullback (𝓡 2) (𝓡 2) (sphereNormMap hh) TauCeti.sphereAreaForm.1) =
      (TauCeti.degreeAtRegularValue stdSphereOrientation stdSphereOrientation
        (sphereNormMap hh) y : ℝ) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.connectedSpace_euclideanSphere (by decide : 1 < 3)
  have hmem : TauCeti.sphereAreaForm ∈
      TauCeti.compactlySupportedForms (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 := by
    rw [TauCeti.compactlySupportedForms_eq_top]; trivial
  have hdeg := TauCeti.Manifold.Orientation.integralTopForm_mpullback_eq_degreeAtRegularValue_mul
    stdSphereOrientation stdSphereOrientation (contMDiff_sphereNormMap hh hs) hy
    TauCeti.sphereAreaForm hmem
  rw [TauCeti.SmoothForm.coe_mpullback] at hdeg
  rw [hdeg, stdSphereOrientation_def, Geometry.Manifold.integralTopForm_sphereAreaForm]
  field_simp [Real.pi_ne_zero]

end AppendixB

/-! ### Appendix C: Equatorial shallow-water reduction, Fredholm index, Kelvin & Yanai modes -/

/-- Spin-1 generator `S_1` coupling `δv` and `δh` in `shallowWaterOp` (`eq:appendix_SW`, L2049). -/
def shallowWaterS1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 0, 1, 0]

/-- Spin-1 generator `S_2` for the Coriolis term `f(y)` in `shallowWaterOp` (L2049). -/
def shallowWaterS2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]

/-- Spin-1 generator `S_3` for `c k_x` in `shallowWaterOp` (L2049). -/
def shallowWaterS3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]

theorem shallowWaterS1_def : shallowWaterS1 = !![0, 0, 0; 0, 0, 1; 0, 1, 0] := (rfl)
theorem shallowWaterS2_def :
    shallowWaterS2 = !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] := (rfl)
theorem shallowWaterS3_def : shallowWaterS3 = !![0, 0, 1; 0, 0, 0; 1, 0, 0] := (rfl)

/-- Cyclic `su(2)` commutation relations `[S_1, S_2] = i S_3`, `[S_2, S_3] = i S_1`,
`[S_3, S_1] = i S_2` for the shallow-water generators (L2051). -/
theorem shallowWaterS_comm :
    shallowWaterS1 * shallowWaterS2 - shallowWaterS2 * shallowWaterS1 = Complex.I • shallowWaterS3 ∧
      shallowWaterS2 * shallowWaterS3 - shallowWaterS3 * shallowWaterS2 =
        Complex.I • shallowWaterS1 ∧
      shallowWaterS3 * shallowWaterS1 - shallowWaterS1 * shallowWaterS3 =
        Complex.I • shallowWaterS2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [shallowWaterS1_def, shallowWaterS2_def, shallowWaterS3_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Decomposition `H_SW = (c k_x) S_3 + ((2Ω/R) y) S_2 + (c i ∂_y) S_1` (L2049). -/
theorem shallowWaterOp_eq_spin (c Ω R kx : ℝ) :
    shallowWaterOp c Ω R kx =
      spinMatrixOp shallowWaterS3 ((c * kx : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) +
        spinMatrixOp shallowWaterS2 ((2 * Ω / R : ℂ) • Analysis.Microlocal.posOp) +
        spinMatrixOp shallowWaterS1 (-(c : ℂ) • Analysis.Microlocal.momOp) := by
  rw [shallowWaterOp_def, shallowWaterS1_def, shallowWaterS2_def, shallowWaterS3_def]

private lemma shallowWaterU_conj_eq (M : Matrix (Fin 3) (Fin 3) ℂ) :
    shallowWaterU * M * star shallowWaterU =
      (2 : ℂ)⁻¹ • (!![1, 0, 1; 0, (Real.sqrt 2 : ℂ), 0; -1, 0, 1] * M *
        !![1, 0, -1; 0, (Real.sqrt 2 : ℂ), 0; 1, 0, 1]) := by
  have hs : star (!![1, 0, 1; 0, (Real.sqrt 2 : ℂ), 0; -1, 0, 1] : Matrix (Fin 3) (Fin 3) ℂ) =
      !![1, 0, -1; 0, (Real.sqrt 2 : ℂ), 0; 1, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [shallowWaterU_def, star_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal, hs,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hsq]

/-- `shallowWaterU` is unitary (`U ∈ U(3)`, L2058). -/
theorem shallowWaterU_mem_unitaryGroup :
    shallowWaterU ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 := shallowWaterU_conj_eq (1 : Matrix (Fin 3) (Fin 3) ℂ)
  rw [Matrix.mul_one] at h1; rw [h1]
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;> simp [hsq] <;> norm_num

/-- Unitary conjugations `U S₁ U† = S_x`, `U S₂ U† = S_y`, `U S₃ U† = S_z` in spin-1 (`N = 2`). -/
theorem shallowWaterU_conj_spin :
    shallowWaterU * shallowWaterS1 * star shallowWaterU = spinX 2 ∧
      shallowWaterU * shallowWaterS2 * star shallowWaterU = spinY 2 ∧
      shallowWaterU * shallowWaterS3 * star shallowWaterU = spinZ 2 := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hlw0 : (spinLadderWeight 2 0 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [spinLadderWeight_def]; norm_num
  have hlw1 : (spinLadderWeight 2 1 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [spinLadderWeight_def]; norm_num
  have inv2I : (2 * Complex.I)⁻¹ = -(Complex.I / 2) := by
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [shallowWaterU_conj_eq, shallowWaterS1_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinX_apply, spinPlus_apply, spinMinus_apply, hlw0, hlw1]
  · rw [shallowWaterU_conj_eq, shallowWaterS2_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinY_apply, spinPlus_apply, spinMinus_apply, hlw0, hlw1, inv2I] <;> ring
  · rw [shallowWaterU_conj_eq, shallowWaterS3_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinZ_apply, spinProj_def] <;> norm_num

private lemma spinMatrixOp_conj_id {N : ℕ} (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
    spinMatrixOp U (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) ∘L
        spinMatrixOp M T ∘L
        spinMatrixOp (star U) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) =
      spinMatrixOp (U * M * star U) T := by
  rw [spinMatrixOp_comp, spinMatrixOp_comp, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, Matrix.mul_assoc]

private lemma shallowWater_length_identities {c Ω R : ℝ} (hc : 0 < c) (hΩ : 0 < Ω) (hR : 0 < R) :
    let L : ℝ := c / (2 * Ω)
    let ℓ : ℝ := Real.sqrt (R * L)
    let α : ℝ := Real.sqrt (L / R)
    2 * Ω * α * ℓ⁻¹ = 2 * Ω / R ∧ 2 * Ω * α * ℓ = c := by
  intro L ℓ α
  have hL : 0 < L := by positivity
  have hα_eq : α = Real.sqrt L / Real.sqrt R := Real.sqrt_div hL.le R
  have hℓ_eq : ℓ = Real.sqrt R * Real.sqrt L := Real.sqrt_mul hR.le L
  have hR_ne : Real.sqrt R ≠ 0 := (Real.sqrt_pos.mpr hR).ne'
  have hL_ne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  constructor
  · calc 2 * Ω * α * ℓ⁻¹
        = 2 * Ω * (Real.sqrt L / Real.sqrt R) * (Real.sqrt R * Real.sqrt L)⁻¹ := by
          rw [hα_eq, hℓ_eq]
      _ = 2 * Ω / (Real.sqrt R * Real.sqrt R) := by field_simp [hR_ne, hL_ne]
      _ = 2 * Ω / R := by rw [Real.mul_self_sqrt hR.le]
  · calc 2 * Ω * α * ℓ
        = 2 * Ω * (Real.sqrt L / Real.sqrt R) * (Real.sqrt R * Real.sqrt L) := by
          rw [hα_eq, hℓ_eq]
      _ = 2 * Ω * (Real.sqrt L * Real.sqrt L) := by field_simp [hR_ne]
      _ = 2 * Ω * L := by rw [Real.mul_self_sqrt hL.le]
      _ = c := by dsimp only [L]; field_simp [hΩ.ne']

/-- Exact unitary conjugation of `shallowWaterOp` into the spin-1 `h · Ŝ` ladder form
(repairing L2070, L2077 `α = √(L/R)`, and L2090 `α / √2`). -/
theorem shallowWaterOp_conj_shallowWaterU {c Ω R : ℝ} (kx : ℝ) (hc : 0 < c) (hΩ : 0 < Ω)
    (hR : 0 < R) :
    let L : ℝ := c / (2 * Ω)
    let ℓ : ℝ := Real.sqrt (R * L)
    let α : ℝ := Real.sqrt (L / R)
    let lam : ℝ := c * kx / (2 * Ω)
    spinMatrixOp shallowWaterU (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) ∘L
        shallowWaterOp c Ω R kx ∘L
        spinMatrixOp (star shallowWaterU) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) =
      (2 * Ω : ℂ) •
        (spinMatrixOp !![(lam : ℂ), 0, 0; 0, 0, 0; 0, 0, -(lam : ℂ)]
            (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) -
          (Complex.I * (α / Real.sqrt 2 : ℝ) : ℂ) • spinMatrixOp (spinPlus 2) (scaledCreateOp ℓ) +
          (Complex.I * (α / Real.sqrt 2 : ℝ) : ℂ) •
            spinMatrixOp (spinMinus 2) (scaledAnnihilOp ℓ)) := by
  intro L ℓ α lam
  obtain ⟨h1, h2⟩ := shallowWater_length_identities hc hΩ hR
  have h1C : (2 * (Ω : ℂ)) * (α : ℂ) * (ℓ⁻¹ : ℂ) = (2 * Ω / R : ℂ) := by exact_mod_cast h1
  have h2C : (2 * (Ω : ℂ)) * (α : ℂ) * (ℓ : ℂ) = (c : ℂ) := by exact_mod_cast h2
  have hlam : (2 * (Ω : ℂ)) * (lam : ℂ) = (c * kx : ℂ) := by
    exact_mod_cast show 2 * Ω * (c * kx / (2 * Ω)) = c * kx by field_simp [hΩ.ne']
  have hℓC : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlw0 : (spinLadderWeight 2 0 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [spinLadderWeight_def]; norm_num
  have hlw1 : (spinLadderWeight 2 1 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [spinLadderWeight_def]; norm_num
  have inv2I : (2 * Complex.I)⁻¹ = -(Complex.I / 2) := by
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  obtain ⟨hU1, hU2, hU3⟩ := shallowWaterU_conj_spin
  rw [shallowWaterOp_eq_spin]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, spinMatrixOp_conj_id,
    hU1, hU2, hU3]
  ext ψ i y
  fin_cases i <;>
  · simp only [Nat.reduceAdd, Fin.isValue, add_apply, sub_apply, smul_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, spinMatrixOp_apply, Fin.sum_univ_three,
      spinZ_apply, spinProj_def, spinY_apply, spinX_apply, spinPlus_apply,
      spinMinus_apply, ContinuousLinearMap.id_apply, Analysis.Microlocal.posOp_apply,
      Analysis.Microlocal.momOp_apply, scaledCreateOp_apply, scaledAnnihilOp_apply,
      smul_eq_mul, inv2I]
    norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]
    try rw [← hlam]
    rw [← h1C, ← h2C]
    field_simp [hs2, hℓC]
    ring_nf
    simp only [hsq2, hlw0, hlw1]

/-- Shallow-water analytical Fredholm indices `ind(D_SW^{2 m_S}) = 2 m_S` (`2, 0, -2`) for
`m_S ∈ {1, 0, -1}` (`L2093–2106`), derived via `index_smul_ezawaComplexPow` and
`index_ezawaComplexPow`. -/
theorem shallowWater_fredholmIndex {c Ω R : ℝ} (hc : 0 < c) (hΩ : 0 < Ω) (hR : 0 < R) :
    let α : ℝ := Real.sqrt (c / (2 * Ω) / R)
    let cSW : ℂ := Complex.I * (α : ℂ)
    (ContinuousLinearMap.IsFredholm (cSW • ezawaComplexPow 2 1 2 0) ∧
        ContinuousLinearMap.index (cSW • ezawaComplexPow 2 1 2 0) = 2) ∧
      (ContinuousLinearMap.IsFredholm (ezawaComplexPow 2 1 0 1) ∧
        ContinuousLinearMap.index (ezawaComplexPow 2 1 0 1) = 0) ∧
      ((Module.finrank ℂ (LinearMap.ker (ezawaComplexAdjPow 2 1 2 0 :
          HermiteSobolev 2 →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ))) : ℤ) -
        (Module.finrank ℂ (LinearMap.ker (ezawaComplexPow 2 1 2 0 :
          HermiteSobolev 2 →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ))) : ℤ) = -2) := by
  intro α cSW
  have hc_ne : cSW ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have h1 := index_smul_ezawaComplexPow 2 1 0 (by decide) hc_ne
  have h0_f := isFredholm_ezawaComplexPow 2 1 1 (by decide)
  have h0_i := index_ezawaComplexPow 2 1 1 (by decide)
  have hker := finrank_ker_ezawaComplexPow 2 1 0 (by decide)
  have hker_adj := finrank_ker_ezawaComplexAdjPow 2 1 0 (by decide)
  simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one, Nat.sub_zero, Nat.sub_self,
    Nat.cast_zero] at h1 h0_f h0_i hker hker_adj
  refine ⟨h1, ⟨h0_f, h0_i⟩, ?_⟩
  rw [hker, hker_adj]; norm_num

/-- Repaired equatorial Kelvin mode `Ψ_K(y) = (1, 0, 1)^T φ₀(y / ℓ)` (repairing L2129 `-1` to `+1`),
satisfying `H_SW Ψ_K = (c k_x) Ψ_K`. -/
def shallowWaterKelvinMode (c Ω R : ℝ) (hc : 0 < c) (hΩ : 0 < Ω) (hR : 0 < R) :
    Fin 3 → 𝓢(ℝ, ℂ) :=
  let ℓ : ℝ := Real.sqrt (R * (c / (2 * Ω)))
  let hℓ : ℓ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  fun i ↦ ![(1 : ℂ), 0, 1] i • dilatedHermiteSchwartzC ℓ hℓ 0

/-- The repaired Kelvin mode is nonzero and is an eigenstate of `shallowWaterOp` with eigenvalue
`c k_x` (`L2125–2132`, repaired). -/
theorem shallowWaterOp_kelvinMode {c Ω R : ℝ} (kx : ℝ) (hc : 0 < c) (hΩ : 0 < Ω) (hR : 0 < R) :
    shallowWaterKelvinMode c Ω R hc hΩ hR ≠ 0 ∧
      shallowWaterOp c Ω R kx (shallowWaterKelvinMode c Ω R hc hΩ hR) =
        ((c * kx : ℝ) : ℂ) • shallowWaterKelvinMode c Ω R hc hΩ hR := by
  let ℓ : ℝ := Real.sqrt (R * (c / (2 * Ω)))
  have hℓ : ℓ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨fun hz ↦ dilatedHermiteSchwartzC_ne_zero ℓ hℓ 0 (by
    simpa [shallowWaterKelvinMode] using congrFun hz 0),
    funext fun i ↦ ?_⟩
  fin_cases i <;> ext y
  · simp [shallowWaterKelvinMode]
  · have hℓ2 : (c : ℂ) * ((Real.sqrt (R * (c / (2 * Ω))) : ℂ)⁻¹) ^ 2 = (2 * Ω / R : ℂ) := by
      exact_mod_cast show c * (ℓ⁻¹) ^ 2 = 2 * Ω / R by
        dsimp only [ℓ]; rw [inv_pow, Real.sq_sqrt (by positivity)]
        field_simp [hc.ne', hΩ.ne', hR.ne']
    rw [show (2 * Ω / R : ℂ) = 2 * (Ω : ℂ) * (R : ℂ)⁻¹ by ring] at hℓ2
    change shallowWaterOp c Ω R kx (shallowWaterKelvinMode c Ω R hc hΩ hR) 1 y =
      ((c * kx : ℝ) : ℂ) * shallowWaterKelvinMode c Ω R hc hΩ hR 1 y
    simp only [shallowWaterOp_apply_one, shallowWaterKelvinMode, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_smul, zero_smul, zero_apply, mul_zero]
    rw [deriv_dilatedHermiteSchwartzC_zero ℓ hℓ y]
    dsimp only [ℓ]
    set Z : ℂ := (y : ℂ) * dilatedHermiteSchwartzC (Real.sqrt (R * (c / (2 * Ω)))) hℓ 0 y
    have hmul : (c : ℂ) * (-((Real.sqrt (R * (c / (2 * Ω))) : ℂ)⁻¹ ^ 2) * Z) =
        -(2 * (Ω : ℂ) / (R : ℂ)) * Z := by
      calc (c : ℂ) * (-((Real.sqrt (R * (c / (2 * Ω))) : ℂ)⁻¹ ^ 2) * Z)
          = -((c : ℂ) * (Real.sqrt (R * (c / (2 * Ω))) : ℂ)⁻¹ ^ 2) * Z := by ring
        _ = -(2 * (Ω : ℂ) * (R : ℂ)⁻¹) * Z := by rw [hℓ2]
        _ = -(2 * (Ω : ℂ) / (R : ℂ)) * Z := by rw [div_eq_mul_inv]
    calc Complex.I * (2 * (Ω : ℂ) / (R : ℂ)) * Z +
        Complex.I * (c : ℂ) * (-((Real.sqrt (R * (c / (2 * Ω))) : ℂ)⁻¹ ^ 2) * Z)
        = Complex.I * (2 * (Ω : ℂ) / (R : ℂ)) * Z +
          Complex.I * (-(2 * (Ω : ℂ) / (R : ℂ)) * Z) := by rw [mul_assoc Complex.I (c : ℂ), hmul]
      _ = 0 := by ring
  · simp [shallowWaterKelvinMode]

/-- Dispersion branches `ω_Y^± = c k_x / 2 ± √((c k_x / 2)² + 2 Ω c / R)` of the equatorial
Yanai modes (`L2117–2140`). -/
def shallowWaterYanaiFreq (c Ω R kx s : ℝ) : ℝ :=
  c * kx / 2 + s * Real.sqrt ((c * kx / 2) ^ 2 + 2 * Ω * c / R)

theorem shallowWaterYanaiFreq_def (c Ω R kx s : ℝ) :
    shallowWaterYanaiFreq c Ω R kx s =
      c * kx / 2 + s * Real.sqrt ((c * kx / 2) ^ 2 + 2 * Ω * c / R) := (rfl)

/-- Rotated Yanai eigenstate `(ω φ₁, i (2 Ω α) φ₀, 0)^T` in the `U H_SW U†` basis (`eq:L2117`). -/
def shallowWaterRotatedYanaiMode (c Ω R kx s : ℝ) (hc : 0 < c) (hΩ : 0 < Ω) (hR : 0 < R) :
    Fin 3 → 𝓢(ℝ, ℂ) :=
  let L : ℝ := c / (2 * Ω)
  let ℓ : ℝ := Real.sqrt (R * L)
  let hℓ : ℓ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  let α : ℝ := Real.sqrt (L / R)
  let ω : ℝ := shallowWaterYanaiFreq c Ω R kx s
  ![(ω : ℂ) • dilatedHermiteSchwartzC ℓ hℓ 1,
    (Complex.I * (2 * Ω * α : ℝ) : ℂ) • dilatedHermiteSchwartzC ℓ hℓ 0, 0]

/-- Repaired Yanai eigenstate `U† Φ_Y` (`L2133–2140`), whose `δu` and `δh` components have the
same sign (`δu = δh = (ω / √2) φ₁`) rather than opposite signs. -/
def shallowWaterYanaiMode (c Ω R kx s : ℝ) (hc : 0 < c) (hΩ : 0 < Ω) (hR : 0 < R) :
    Fin 3 → 𝓢(ℝ, ℂ) :=
  spinMatrixOp (star shallowWaterU) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
    (shallowWaterRotatedYanaiMode c Ω R kx s hc hΩ hR)

/-- Componentwise expansion of `shallowWaterYanaiMode` showing `δu = δh` and `Ψ_Y ≠ 0`, plus the
exact eigenvalue equation `H_SW Ψ_Y = ω_Y^± Ψ_Y` for `s² = 1`. -/
theorem shallowWaterOp_yanaiMode {c Ω R : ℝ} (kx s : ℝ) (hs : s ^ 2 = 1) (hc : 0 < c)
    (hΩ : 0 < Ω) (hR : 0 < R) :
    let L : ℝ := c / (2 * Ω)
    let ℓ : ℝ := Real.sqrt (R * L)
    let hℓ : ℓ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    let α : ℝ := Real.sqrt (L / R)
    let ω : ℝ := shallowWaterYanaiFreq c Ω R kx s
    let Ψ := shallowWaterYanaiMode c Ω R kx s hc hΩ hR
    Ψ = ![((Real.sqrt 2 : ℂ)⁻¹ * (ω : ℂ)) • dilatedHermiteSchwartzC ℓ hℓ 1,
        (Complex.I * (2 * Ω * α : ℝ) : ℂ) • dilatedHermiteSchwartzC ℓ hℓ 0,
        ((Real.sqrt 2 : ℂ)⁻¹ * (ω : ℂ)) • dilatedHermiteSchwartzC ℓ hℓ 1] ∧
      Ψ ≠ 0 ∧ shallowWaterOp c Ω R kx Ψ = (ω : ℂ) • Ψ := by
  intro L ℓ hℓ α ω Ψ
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hΨ_eq :
      Ψ = ![((Real.sqrt 2 : ℂ)⁻¹ * (ω : ℂ)) • dilatedHermiteSchwartzC ℓ hℓ 1,
        (Complex.I * (2 * Ω * α : ℝ) : ℂ) • dilatedHermiteSchwartzC ℓ hℓ 0,
        ((Real.sqrt 2 : ℂ)⁻¹ * (ω : ℂ)) • dilatedHermiteSchwartzC ℓ hℓ 1] := by
    dsimp only [Ψ, shallowWaterYanaiMode, shallowWaterRotatedYanaiMode]
    ext i
    rw [spinMatrixOp_apply, Fin.sum_univ_three]
    fin_cases i <;>
      simp [shallowWaterU_def, ContinuousLinearMap.id_apply, smul_smul, Complex.conj_ofReal,
        L, ℓ, α, ω] <;>
      field_simp [hs2]
  have hne : Ψ ≠ 0 := by
    rw [hΨ_eq]; intro hz
    have h1 := congrFun hz 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, smul_eq_zero] at h1
    have hc1 : (Complex.I * ((2 * Ω * α : ℝ) : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos two_pos hΩ)
        (Real.sqrt_pos.mpr (by positivity))).ne')
    exact dilatedHermiteSchwartzC_ne_zero ℓ hℓ 0 (h1.resolve_left hc1)
  have hrot :
      (spinMatrixOp shallowWaterU (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) ∘L
          shallowWaterOp c Ω R kx ∘L
          spinMatrixOp (star shallowWaterU) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)))
          (shallowWaterRotatedYanaiMode c Ω R kx s hc hΩ hR) =
        (ω : ℂ) • shallowWaterRotatedYanaiMode c Ω R kx s hc hΩ hR := by
    rw [shallowWaterOp_conj_shallowWaterU kx hc hΩ hR]
    have hchar : ω * (ω - c * kx) = (2 * Ω * α) ^ 2 := by
      have hsq : Real.sqrt ((c * kx / 2) ^ 2 + 2 * Ω * c / R) ^ 2 =
          (c * kx / 2) ^ 2 + 2 * Ω * c / R := Real.sq_sqrt (by positivity)
      have hα2 : (2 * Ω * α) ^ 2 = 2 * Ω * c / R := by
        dsimp only [α, L]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hΩ.ne', hR.ne']
      have hdiff : ω * (ω - c * kx) =
          s ^ 2 * Real.sqrt ((c * kx / 2) ^ 2 + 2 * Ω * c / R) ^ 2 - (c * kx / 2) ^ 2 := by
        dsimp only [ω, shallowWaterYanaiFreq]; ring
      rw [hdiff, hs, one_mul, hsq, hα2]; ring
    have hcharC : ((ω : ℂ) * ((ω : ℂ) - (c * kx : ℂ))) = ((2 * Ω * α : ℝ) : ℂ) ^ 2 := by
      exact_mod_cast hchar
    have hlam : (2 * (Ω : ℂ)) * ((c * kx / (2 * Ω) : ℝ) : ℂ) = (c * kx : ℂ) := by
      exact_mod_cast show 2 * Ω * (c * kx / (2 * Ω)) = c * kx by field_simp [hΩ.ne']
    have hlw0 : (spinLadderWeight 2 0 : ℂ) = (Real.sqrt 2 : ℂ) := by
      rw [spinLadderWeight_def]; norm_num
    have hlw1 : (spinLadderWeight 2 1 : ℂ) = (Real.sqrt 2 : ℂ) := by
      rw [spinLadderWeight_def]; norm_num
    have hcr0 := scaledCreateOp_dilatedHermiteSchwartzC ℓ hℓ 0
    have han0 := scaledAnnihilOp_dilatedHermiteSchwartzC ℓ hℓ 0
    have han1 := scaledAnnihilOp_dilatedHermiteSchwartzC ℓ hℓ 1
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, Real.sqrt_zero, Complex.ofReal_zero,
      zero_smul, Complex.ofReal_one, one_smul, Nat.cast_one, Nat.sub_self] at hcr0 han0 han1
    dsimp only [L, ℓ] at hcr0 han0 han1
    have hs2_mul : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hs2
    let Hrot : (Fin 3 → 𝓢(ℝ, ℂ)) →L[ℂ] (Fin 3 → 𝓢(ℝ, ℂ)) :=
      (2 * Ω : ℂ) •
        (spinMatrixOp !![((c * kx / (2 * Ω) : ℝ) : ℂ), 0, 0;
            0, 0, 0; 0, 0, -((c * kx / (2 * Ω) : ℝ) : ℂ)]
            (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) -
          (Complex.I * (α / Real.sqrt 2 : ℝ) : ℂ) •
            spinMatrixOp (spinPlus 2) (scaledCreateOp ℓ) +
          (Complex.I * (α / Real.sqrt 2 : ℝ) : ℂ) •
            spinMatrixOp (spinMinus 2) (scaledAnnihilOp ℓ))
    change Hrot (shallowWaterRotatedYanaiMode c Ω R kx s hc hΩ hR) =
      (ω : ℂ) • shallowWaterRotatedYanaiMode c Ω R kx s hc hΩ hR
    have hcomp (k : Fin 3) :
        Hrot (shallowWaterRotatedYanaiMode c Ω R kx s hc hΩ hR) k =
          ((ω : ℂ) • shallowWaterRotatedYanaiMode c Ω R kx s hc hΩ hR) k := by
      have hlw0R : spinLadderWeight 2 0 = Real.sqrt 2 := by rw [spinLadderWeight_def]; norm_num
      fin_cases k
      · simp only [Hrot, smul_apply, add_apply, sub_apply, Pi.smul_apply, Pi.add_apply,
          Pi.sub_apply, spinMatrixOp_apply, Nat.reduceAdd, Fin.sum_univ_three,
          shallowWaterRotatedYanaiMode, spinPlus_apply, spinMinus_apply,
          ContinuousLinearMap.id_apply]
        norm_num [Matrix.of_apply]
        rw [hcr0, hlw0R]
        ext y
        simp only [smul_apply, sub_apply, Complex.real_smul, smul_eq_mul]
        dsimp only [L, α, ω] at hcharC
        have hΩC : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
        have hsqC : (2 * (Ω : ℂ)) *
            ((c : ℂ) * (kx : ℂ) / (2 * (Ω : ℂ)) * (shallowWaterYanaiFreq c Ω R kx s : ℂ) -
              Complex.I * ((Real.sqrt (c / (2 * Ω) / R) : ℂ) / (Real.sqrt 2 : ℂ)) *
                ((Real.sqrt 2 : ℂ) * (Complex.I * (2 * (Ω : ℂ) *
                  (Real.sqrt (c / (2 * Ω) / R) : ℂ))))) =
            (shallowWaterYanaiFreq c Ω R kx s : ℂ) *
              (shallowWaterYanaiFreq c Ω R kx s : ℂ) := by
          calc (2 * (Ω : ℂ)) *
                ((c : ℂ) * (kx : ℂ) / (2 * (Ω : ℂ)) * (shallowWaterYanaiFreq c Ω R kx s : ℂ) -
                  Complex.I * ((Real.sqrt (c / (2 * Ω) / R) : ℂ) / (Real.sqrt 2 : ℂ)) *
                    ((Real.sqrt 2 : ℂ) * (Complex.I * (2 * (Ω : ℂ) *
                      (Real.sqrt (c / (2 * Ω) / R) : ℂ)))))
              = (c * kx : ℂ) * (shallowWaterYanaiFreq c Ω R kx s : ℂ) +
                  ((2 * Ω * Real.sqrt (c / (2 * Ω) / R) : ℝ) : ℂ) ^ 2 := by
                push_cast; field_simp [hΩC, hs2]; rw [Complex.I_sq]; ring
            _ = (shallowWaterYanaiFreq c Ω R kx s : ℂ) *
                  (shallowWaterYanaiFreq c Ω R kx s : ℂ) := by linear_combination -hcharC
        calc 2 * (Ω : ℂ) *
              ((c : ℂ) * (kx : ℂ) / (2 * (Ω : ℂ)) *
                  ((shallowWaterYanaiFreq c Ω R kx s : ℂ) *
                    dilatedHermiteSchwartzC (Real.sqrt (R * (c / (2 * Ω)))) hℓ 1 y) -
                Complex.I * ((Real.sqrt (c / (2 * Ω) / R) : ℂ) / (Real.sqrt 2 : ℂ)) *
                  ((Real.sqrt 2 : ℂ) * (Complex.I * (2 * (Ω : ℂ) *
                      (Real.sqrt (c / (2 * Ω) / R) : ℂ)) *
                    dilatedHermiteSchwartzC (Real.sqrt (R * (c / (2 * Ω)))) hℓ 1 y)))
            = ((2 * (Ω : ℂ)) *
                ((c : ℂ) * (kx : ℂ) / (2 * (Ω : ℂ)) * (shallowWaterYanaiFreq c Ω R kx s : ℂ) -
                  Complex.I * ((Real.sqrt (c / (2 * Ω) / R) : ℂ) / (Real.sqrt 2 : ℂ)) *
                    ((Real.sqrt 2 : ℂ) * (Complex.I * (2 * (Ω : ℂ) *
                      (Real.sqrt (c / (2 * Ω) / R) : ℂ)))))) *
                dilatedHermiteSchwartzC (Real.sqrt (R * (c / (2 * Ω)))) hℓ 1 y := by ring
          _ = ((shallowWaterYanaiFreq c Ω R kx s : ℂ) *
                  (shallowWaterYanaiFreq c Ω R kx s : ℂ)) *
                dilatedHermiteSchwartzC (Real.sqrt (R * (c / (2 * Ω)))) hℓ 1 y := by rw [hsqC]
          _ = (shallowWaterYanaiFreq c Ω R kx s : ℂ) *
                ((shallowWaterYanaiFreq c Ω R kx s : ℂ) *
                  dilatedHermiteSchwartzC (Real.sqrt (R * (c / (2 * Ω)))) hℓ 1 y) := by ring
      · simp only [Hrot, smul_apply, add_apply, sub_apply, Pi.smul_apply, Pi.add_apply,
          Pi.sub_apply, spinMatrixOp_apply, Nat.reduceAdd, Fin.sum_univ_three,
          shallowWaterRotatedYanaiMode, spinPlus_apply, spinMinus_apply,
          ContinuousLinearMap.id_apply]
        norm_num [Matrix.of_apply]
        rw [han1, hlw0R]
        ext y
        simp only [smul_apply, Complex.real_smul, smul_eq_mul]
        dsimp only [L, α, ω]
        simp only [div_eq_mul_inv]
        field_simp [hs2]
      · simp [Hrot, spinMatrixOp_apply, Nat.reduceAdd, Fin.sum_univ_three,
          shallowWaterRotatedYanaiMode, spinPlus_apply, spinMinus_apply, han0, L, ℓ]
    exact funext hcomp
  have hunit :
      spinMatrixOp (star shallowWaterU) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) ∘L
          spinMatrixOp shallowWaterU (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) =
        ContinuousLinearMap.id ℂ (Fin 3 → 𝓢(ℝ, ℂ)) := by
    have hUU : star shallowWaterU * shallowWaterU = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp shallowWaterU_mem_unitaryGroup
    rw [spinMatrixOp_comp, ContinuousLinearMap.id_comp, hUU]
    ext φ j; simp [spinMatrixOp_apply, Matrix.one_apply]
  have hleft := congrArg (spinMatrixOp (star shallowWaterU) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)))
    hrot
  have hcomp_eq :
      spinMatrixOp (star shallowWaterU) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))
          ((spinMatrixOp shallowWaterU (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) ∘L
            shallowWaterOp c Ω R kx ∘L
            spinMatrixOp (star shallowWaterU) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)))
            (shallowWaterRotatedYanaiMode c Ω R kx s hc hΩ hR)) =
        shallowWaterOp c Ω R kx Ψ := by
    have h := congrArg (· (shallowWaterOp c Ω R kx Ψ)) hunit
    simpa [ContinuousLinearMap.comp_apply, Ψ, shallowWaterYanaiMode] using h
  rw [hcomp_eq, map_smul] at hleft
  exact ⟨hΨ_eq, hne, hleft⟩

/-! ### Case-1 Source Discrepancy Disproofs (Standard Lean Axioms Only) -/

/-- **Erratum (L248)**: `eq:anzatz_dirac` at `n = 0` yields `± √(λ² + 1)` with
`λ = ℓ k_y / √2`, NOT `± √(k_y² + 1)` when `ℓ² ≠ 2` (witness: `c = 1, β = 1/4, ħ = 1, k_y = 1`
gives `ℓ = 2`, `λ = √2`, and `√2` is not a sector eigenvalue of `ezawaOp 1 1 (2 * λ)`). -/
theorem erratum_L248_dirac_ground_energy_ne :
    (∀ ky ℓ : ℝ, ky ≠ 0 → ℓ ^ 2 ≠ 2 →
      Real.sqrt (ky ^ 2 + 1) ≠ Real.sqrt ((ℓ * ky / Real.sqrt 2) ^ 2 + 1)) ∧
    (let ℓ : ℝ := Real.sqrt ((1 : ℝ) / ((1 / 4 : ℝ) * 1))
     let lam : ℝ := ℓ * 1 / Real.sqrt 2
     Real.sqrt ((1 : ℝ) ^ 2 + 1) ≠ Real.sqrt (lam ^ 2 + 0 + 1) ∧
       ¬∃ α₁ α₀ : ℂ, (α₁ ≠ 0 ∨ α₀ ≠ 0) ∧
         ezawaOp 1 1 (2 * lam) ![α₁ • hermiteSchwartzC 1, α₀ • hermiteSchwartzC 0] =
           (Real.sqrt ((1 : ℝ) ^ 2 + 1) : ℂ) •
             ![α₁ • hermiteSchwartzC 1, α₀ • hermiteSchwartzC 0]) := by
  refine ⟨fun ky ℓ hky hℓ h ↦ ?_, ?_⟩
  · have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_pow,
      Real.sq_sqrt (by norm_num)] at hsq
    have hdiff : ky ^ 2 * (ℓ ^ 2 - 2) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · exact hky (sq_eq_zero_iff.mp h1)
    · exact hℓ (sub_eq_zero.mp h2)
  · intro ℓ lam
    have hlam2 : lam ^ 2 = 2 := by
      dsimp only [lam, ℓ]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hsq := congrArg (· ^ 2) h
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hlam2] at hsq
      norm_num at hsq
    · rw [ezawaOp_one_one_sector_eigenvalue_iff, Real.sq_sqrt (by positivity), hlam2]
      norm_num

private lemma fderiv_posX2D (u : 𝓢(ℝ × ℝ, ℂ)) (p v : ℝ × ℝ) :
    fderiv ℝ (posX2D u) p v = (v.1 : ℂ) * u p + (p.1 : ℂ) * fderiv ℝ u p v := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hmul := h1.mul (u.differentiableAt (x := p)).hasFDerivAt
  have hfun : ((fun q : ℝ × ℝ ↦ (q.1 : ℂ)) * (u : ℝ × ℝ → ℂ)) = (posX2D u : ℝ × ℝ → ℂ) :=
    funext fun q ↦ (posX2D_apply u q).symm
  rw [hfun] at hmul
  rw [hmul.fderiv]; simp [smul_eq_mul]; ring

private lemma fderiv_posY2D (u : 𝓢(ℝ × ℝ, ℂ)) (p v : ℝ × ℝ) :
    fderiv ℝ (posY2D u) p v = (v.2 : ℂ) * u p + (p.2 : ℂ) * fderiv ℝ u p v := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hmul := h1.mul (u.differentiableAt (x := p)).hasFDerivAt
  have hfun : ((fun q : ℝ × ℝ ↦ (q.2 : ℂ)) * (u : ℝ × ℝ → ℂ)) = (posY2D u : ℝ × ℝ → ℂ) :=
    funext fun q ↦ (posY2D_apply u q).symm
  rw [hfun] at hmul
  rw [hmul.fderiv]; simp [smul_eq_mul]; ring

/-- **Erratum (L332 footnote 2)**: defining `a_fn2 = a_y(ℓ_B) - i a_x(ℓ_B)` without the `1/√2`
prefactor and `√2 ℓ_B` scaling gives `[a_fn2, a_fn2†] = 2 Id ≠ Id` for every `ħ, e, B > 0`. -/
theorem erratum_L332_weyl_fn2_ccr_fails {hbar e B : ℝ} (hhbar : 0 < hbar) (he : 0 < e)
    (hB : 0 < B) :
    let ellB : ℝ := Real.sqrt (hbar / (e * B))
    let aX : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
      ((Real.sqrt 2 : ℂ)⁻¹) • ((ellB⁻¹ : ℂ) • posX2D + (ellB : ℂ) • dxOp2D)
    let aY : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
      ((Real.sqrt 2 : ℂ)⁻¹) • ((ellB⁻¹ : ℂ) • posY2D + (ellB : ℂ) • dyOp2D)
    let adX : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
      ((Real.sqrt 2 : ℂ)⁻¹) • ((ellB⁻¹ : ℂ) • posX2D - (ellB : ℂ) • dxOp2D)
    let adY : 𝓢(ℝ × ℝ, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
      ((Real.sqrt 2 : ℂ)⁻¹) • ((ellB⁻¹ : ℂ) • posY2D - (ellB : ℂ) • dyOp2D)
    (aY - Complex.I • aX) ∘L (adY + Complex.I • adX) -
        (adY + Complex.I • adX) ∘L (aY - Complex.I • aX) =
      (2 : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) ∧
    (aY - Complex.I • aX) ∘L (adY + Complex.I • adX) -
        (adY + Complex.I • adX) ∘L (aY - Complex.I • aX) ≠
      ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) := by
  intro ellB aX aY adX adY
  have hℓpos : 0 < ellB := Real.sqrt_pos.mpr (by positivity)
  have hℓc : (ellB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓpos.ne'
  have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hdx_x : dxOp2D ∘L posX2D - posX2D ∘L dxOp2D =
      ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) := by
    ext u p; simp [fderiv_posX2D]
  have hdy_y : dyOp2D ∘L posY2D - posY2D ∘L dyOp2D =
      ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) := by
    ext u p; simp [fderiv_posY2D]
  have hdx_y : dxOp2D ∘L posY2D - posY2D ∘L dxOp2D = 0 := by
    ext u p; simp [fderiv_posY2D]
  have hdy_x : dyOp2D ∘L posX2D - posX2D ∘L dyOp2D = 0 := by
    ext u p; simp [fderiv_posX2D]
  have hdx_dy : dxOp2D ∘L dyOp2D - dyOp2D ∘L dxOp2D = 0 := by
    have h1 : dxOp2D = LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ × ℝ, ℂ) ((1, 0) : ℝ × ℝ) := by
      ext u p; simp [LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have h2 : dyOp2D = LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ × ℝ, ℂ) ((0, 1) : ℝ × ℝ) := by
      ext u p; simp [LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [h1, h2]; ext u; simp [LineDeriv.lineDerivOpCLM_apply, SchwartzMap.lineDerivOp_comm]
  have hpx_py : posX2D ∘L posY2D - posY2D ∘L posX2D = 0 := by
    ext u p; simp [mul_left_comm]
  have hcXX : aX ∘L adX - adX ∘L aX = ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) := by
    rw [show aX = ((Real.sqrt 2 : ℂ)⁻¹) • ((ellB⁻¹ : ℂ) • posX2D + (ellB : ℂ) • dxOp2D) from rfl,
      show adX = ((Real.sqrt 2 : ℂ)⁻¹) • ((ellB⁻¹ : ℂ) • posX2D - (ellB : ℂ) • dxOp2D) from rfl,
      comm_add_sub_smul, hs2]
    have hc : ((ellB⁻¹ : ℂ) • posX2D) ∘L ((ellB : ℂ) • dxOp2D) -
        ((ellB : ℂ) • dxOp2D) ∘L ((ellB⁻¹ : ℂ) • posX2D) =
        -((ellB⁻¹ : ℂ) * (ellB : ℂ)) • (dxOp2D ∘L posX2D - posX2D ∘L dxOp2D) := by
      simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul,
        mul_comm (ellB : ℂ) (ellB⁻¹ : ℂ), ← smul_sub]
      rw [← neg_sub (dxOp2D ∘L posX2D), smul_neg, ← neg_smul]
    rw [hc, hdx_x, inv_mul_cancel₀ hℓc]
    simp only [neg_one_smul, smul_neg]
    norm_num
  have hcYY : aY ∘L adY - adY ∘L aY = ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) := by
    rw [show aY = ((Real.sqrt 2 : ℂ)⁻¹) • ((ellB⁻¹ : ℂ) • posY2D + (ellB : ℂ) • dyOp2D) from rfl,
      show adY = ((Real.sqrt 2 : ℂ)⁻¹) • ((ellB⁻¹ : ℂ) • posY2D - (ellB : ℂ) • dyOp2D) from rfl,
      comm_add_sub_smul, hs2]
    have hc : ((ellB⁻¹ : ℂ) • posY2D) ∘L ((ellB : ℂ) • dyOp2D) -
        ((ellB : ℂ) • dyOp2D) ∘L ((ellB⁻¹ : ℂ) • posY2D) =
        -((ellB⁻¹ : ℂ) * (ellB : ℂ)) • (dyOp2D ∘L posY2D - posY2D ∘L dyOp2D) := by
      simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul,
        mul_comm (ellB : ℂ) (ellB⁻¹ : ℂ), ← smul_sub]
      rw [← neg_sub (dyOp2D ∘L posY2D), smul_neg, ← neg_smul]
    rw [hc, hdy_y, inv_mul_cancel₀ hℓc]
    simp only [neg_one_smul, smul_neg]
    norm_num
  have hcXY : aX ∘L adY - adY ∘L aX = 0 := by
    ext u
    have h1' := sub_eq_zero.mp (by simpa using congrArg (· u) hdx_dy)
    have h4' := sub_eq_zero.mp (by simpa using congrArg (· u) hpx_py)
    have h5' := sub_eq_zero.mp (by simpa using congrArg (· u) hdx_y)
    have h6' := sub_eq_zero.mp (by simpa using congrArg (· u) hdy_x)
    simp only [aX, adY, sub_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      map_add, map_sub, map_smul, smul_add, smul_sub, h1', h4', h5', h6', zero_apply]
    module
  have hcYX : aY ∘L adX - adX ∘L aY = 0 := by
    ext u
    have h1' := sub_eq_zero.mp (by simpa using congrArg (· u) hdx_dy)
    have h4' := sub_eq_zero.mp (by simpa using congrArg (· u) hpx_py)
    have h5' := sub_eq_zero.mp (by simpa using congrArg (· u) hdx_y)
    have h6' := sub_eq_zero.mp (by simpa using congrArg (· u) hdy_x)
    simp only [aY, adX, sub_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      map_add, map_sub, map_smul, smul_add, smul_sub, h1', h4', h5', h6', zero_apply]
    module
  have hcomm :
      (aY - Complex.I • aX) ∘L (adY + Complex.I • adX) -
          (adY + Complex.I • adX) ∘L (aY - Complex.I • aX) =
        (2 : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ × ℝ, ℂ) := by
    ext u
    have hxx := eq_add_of_sub_eq' (by simpa using congrArg (· u) hcXX)
    have hyy := eq_add_of_sub_eq' (by simpa using congrArg (· u) hcYY)
    have hxy := sub_eq_zero.mp (by simpa using congrArg (· u) hcXY)
    have hyx := sub_eq_zero.mp (by simpa using congrArg (· u) hcYX)
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul,
      hxx, hyy, hxy, hyx]
    rw [Complex.I_mul_I]; module
  refine ⟨hcomm, fun h ↦ ?_⟩
  have hpt := congrArg (· (hermite2DSchwartzC (Real.sqrt 2 * ellB)
    (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' hℓpos.ne') 0 0)) (hcomm.symm.trans h)
  simp only [smul_apply, ContinuousLinearMap.id_apply] at hpt
  have hne : hermite2DSchwartzC (Real.sqrt 2 * ellB)
      (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' hℓpos.ne') 0 0 ≠ 0 :=
    hermite2DSchwartzC_ne_zero _ _ 0 0
  have hzero : ((2 : ℂ) - 1) • hermite2DSchwartzC (Real.sqrt 2 * ellB)
      (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' hℓpos.ne') 0 0 = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]; exact hpt
  exact hne ((smul_eq_zero.mp hzero).resolve_left (by norm_num))

end Papers.arxiv_2110_13024

end
