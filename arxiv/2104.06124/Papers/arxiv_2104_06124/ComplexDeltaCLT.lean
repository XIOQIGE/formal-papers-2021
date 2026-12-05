module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Confidence disc and square for Cauchy distributions", arXiv:2104.06124,
   https://arxiv.org/abs/2104.06124, DOI: https://doi.org/10.37863/umzh.v75i3.6797. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2104_06124.Defs

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Complex Central Limit Theorem, Holomorphic Delta Method, and Gaussian Region Coverage

Characteristic function of `ProbabilityTheory.stdComplexGaussianMeasure`, central limit theorem
for independent and identically distributed proper complex random variables, the complex
holomorphic delta method, standard real normal upper-quantile characterization, and coverage and
null-frontier identities for closed discs, confidence squares, and coordinate strips under
`ProbabilityTheory.stdComplexGaussianMeasure` for Yuichi Akaoka, Kazuki Okamura, and Yoshiki
Otobe, *"Confidence disc and square for Cauchy distributions"*, `arXiv:2104.06124`
(`3-confidence_disc-revised.tex`). All results in this module are
proved under standard Lean axioms.

## Main declarations

* `charFun_stdComplexGaussianMeasure`: characteristic function `exp (-‖t‖² / 4)` of
  `ProbabilityTheory.stdComplexGaussianMeasure`.
* `tendstoInDistribution_complex_iid`, `tendstoInDistribution_properComplex_iid`: central limit
  theorems for i.i.d. complex random variables with uncorrelated equal-variance real/imaginary
  parts and for centered-proper i.i.d. complex random variables.
* `tendstoInDistribution_holomorphic_delta`: complex holomorphic delta method for `b_n (X_n - m)`
  converging in distribution with `b_n > 0` and `b_n → ∞`.
* `integral_Iic_stdNormalUpperQuantile`, `eq_stdNormalUpperQuantile_of_integral_Iic`: integral
  characterization of `ProbabilityTheory.stdNormalUpperQuantile`.
* `stdComplexGaussianMeasure_closedBall`, `stdComplexGaussianMeasure_confidenceSquare`,
  `stdComplexGaussianMeasure_re_Icc`, `stdComplexGaussianMeasure_im_Icc`: exact `1 - α` coverage
  identities and null-frontier lemmas for `0 < α ≤ 1`, paired with Portmanteau convergence
  helpers `tendsto_measureReal_of_tendstoInDistribution`.

## Source correspondence

From `3-confidence_disc-revised.tex` (`arXiv:2104.06124`):
* Section 3 (`lines 443–456`): `charFun_stdComplexGaussianMeasure`,
  `tendstoInDistribution_complex_iid`, `tendstoInDistribution_properComplex_iid`.
* Section 3 Lemma 3.2 (`lines 480–492`): `tendstoInDistribution_holomorphic_delta_varying`,
  `tendstoInDistribution_holomorphic_delta`.
* Section 3 Proofs of Theorem 3.5 and Corollaries 3.6–3.7 (`lines 598–695`):
  `eq_stdNormalUpperQuantile_of_integral_Iic`, `stdComplexGaussianMeasure_closedBall`,
  `stdComplexGaussianMeasure_confidenceSquare`, `stdComplexGaussianMeasure_re_Icc`,
  `stdComplexGaussianMeasure_im_Icc`, `tendsto_measureReal_of_tendstoInDistribution`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Papers.arxiv_2104_06124

/-! ### 1. Characteristic Function and Rotation Invariance of `stdComplexGaussianMeasure` -/

/-- The characteristic function of `stdComplexGaussianMeasure` is `t ↦ exp (-‖t‖² / 4)`. -/
theorem charFun_stdComplexGaussianMeasure (t : ℂ) :
    charFun stdComplexGaussianMeasure t = Complex.exp (-(‖t‖ ^ 2 : ℝ) / 4) := by
  rw [charFun_apply]
  let φ : ℂ → ℝ × ℝ := fun z ↦ (z.re, z.im)
  let ψ : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp ((t.re : ℂ) * (p.1 : ℂ) * Complex.I) *
      Complex.exp ((t.im : ℂ) * (p.2 : ℂ) * Complex.I)
  have hφ_meas : Measurable φ := by fun_prop
  have hψ_cont : Continuous ψ := by fun_prop
  have hpt : ∀ z : ℂ, Complex.exp ((inner ℝ z t : ℂ) * Complex.I) = ψ (φ z) := fun z ↦ by
    simp only [φ, ψ, ← Complex.exp_add]; congr 1
    simp [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have h2 : (2⁻¹ : ℝ≥0) = (1 / 2 : ℝ≥0) := by ext; norm_num
  simp_rw [hpt]
  rw [← integral_map hφ_meas.aemeasurable hψ_cont.aestronglyMeasurable,
    map_re_im_stdComplexGaussianMeasure, h2,
    integral_prod_mul (fun x : ℝ ↦ Complex.exp ((t.re : ℂ) * (x : ℂ) * Complex.I))
      (fun y : ℝ ↦ Complex.exp ((t.im : ℂ) * (y : ℂ) * Complex.I)),
    ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal,
    charFun_gaussianReal, ← Complex.exp_add]
  congr 1; rw [Complex.sq_norm, Complex.normSq_apply]; push_cast; ring

/-- Unit-modulus rotation invariance for convergence in distribution to
`stdComplexGaussianMeasure`. -/
theorem tendstoInDistribution_mul_unit_stdComplexGaussianMeasure {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Z : (i : ι) → Ω i → ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (hZ : TendstoInDistribution Z l (id : ℂ → ℂ) P stdComplexGaussianMeasure) :
    TendstoInDistribution (fun i ω ↦ u * Z i ω) l (id : ℂ → ℂ) P stdComplexGaussianMeasure := by
  have hmul := hZ.continuous_comp (g := fun z : ℂ ↦ u * z) (continuous_const_mul u)
  refine ⟨hmul.forall_aemeasurable, aemeasurable_id, ?_⟩
  have heq : (⟨stdComplexGaussianMeasure.map ((fun z : ℂ ↦ u * z) ∘ id),
      (Measure.isProbabilityMeasure_map_iff
        ((continuous_const_mul u).measurable.aemeasurable)).mpr inferInstance⟩ :
      ProbabilityMeasure ℂ) =
      ⟨stdComplexGaussianMeasure.map id,
        (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩ := by
    ext1; simp [map_mul_stdComplexGaussianMeasure hu]
  exact heq ▸ hmul.tendsto

/-! ### 2. Central Limit Theorem for Proper i.i.d. Complex Random Variables -/

/-- Translation invariance of `complexVar` for integrable complex random variables on a
probability space. -/
theorem complexVar_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℂ} (hW : Integrable W P) (c : ℂ) :
    complexVar P (fun ω ↦ W ω - c) = complexVar P W := by
  rw [complexVar_def, complexVar_def, integral_sub hW (integrable_const c), integral_const,
    probReal_univ, one_smul]
  congr 1; ext ω
  rw [sub_sub_sub_cancel_right]

/-- If `W - m` is a proper complex random variable on a probability space, then `W ∈ L²(P)`. -/
theorem IsProperComplexRV.memLp_of_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℂ} {m : ℂ}
    (h : IsProperComplexRV P (fun ω ↦ W ω - m)) : MemLp W 2 P := by
  have hadd : MemLp (fun ω ↦ (W ω - m) + m) 2 P :=
    ((isProperComplexRV_iff _ _).mp h).1.add (memLp_const m)
  rwa [show (fun ω ↦ (W ω - m) + m) = W from funext fun ω ↦ sub_add_cancel (W ω) m] at hadd

/-- If `W - m` is a proper complex random variable on a probability space, then `E[W] = m`. -/
theorem IsProperComplexRV.integral_eq_of_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℂ} {m : ℂ}
    (h : IsProperComplexRV P (fun ω ↦ W ω - m)) : ∫ ω, W ω ∂P = m := by
  rcases (isProperComplexRV_iff _ _).mp h with ⟨hL2, h0, _⟩
  have heq : W = fun ω ↦ (W ω - m) + m := funext fun ω ↦ (sub_add_cancel (W ω) m).symm
  rw [heq, integral_add (hL2.integrable one_le_two) (integrable_const m), h0, integral_const,
    probReal_univ, one_smul, zero_add]

/-- If `W - m` is proper on a probability space, `complexVar P (W - m) = complexVar P W`. -/
theorem IsProperComplexRV.complexVar_sub_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℂ} {m : ℂ}
    (h : IsProperComplexRV P (fun ω ↦ W ω - m)) :
    complexVar P (fun ω ↦ W ω - m) = complexVar P W :=
  complexVar_sub_const (h.memLp_of_sub.integrable one_le_two) m

private lemma clt_sum_eq_mean {Ω : Type*} {v : ℝ} (hv : 0 < v) (m : ℂ) (Z : ℕ → Ω → ℂ)
    (N : ℕ) (ω : Ω) :
    ((Real.sqrt ((N : ℝ) * v) : ℝ) : ℂ)⁻¹ *
        ((∑ j ∈ Finset.range N, Z j ω) - (N : ℂ) * m) =
      ((Real.sqrt (N : ℝ) / Real.sqrt v : ℝ) : ℂ) *
        (((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, Z j ω) - m) := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hsqrtN : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hN_pos)
    have hsqrtv : (Real.sqrt v : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hv)
    have hsqN : (Real.sqrt (N : ℝ) : ℂ) ^ 2 = (N : ℂ) := mod_cast Real.sq_sqrt hN_pos.le
    rw [Real.sqrt_mul hN_pos.le v]; push_cast; field_simp [hN_c, hsqrtN, hsqrtv]; rw [hsqN]

/-- Central limit theorem (sum normalization) for i.i.d. complex random variables `Z_j` with
mean `m`, equal real and imaginary variances `v / 2` (`v > 0`), and zero real-imaginary
covariance. -/
theorem tendstoInDistribution_sum_complex_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ} {m : ℂ} {v : ℝ} (hv : 0 < v)
    (hindep : iIndepFun Z P) (hident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (hL2 : MemLp (Z 0) 2 P) (hmean : ∫ ω, Z 0 ω ∂P = m)
    (hvar_re : Var[fun ω ↦ (Z 0 ω).re; P] = v / 2)
    (hvar_im : Var[fun ω ↦ (Z 0 ω).im; P] = v / 2)
    (hcov : cov[fun ω ↦ (Z 0 ω).re, fun ω ↦ (Z 0 ω).im; P] = 0) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ ((Real.sqrt ((N : ℝ) * v) : ℝ) : ℂ)⁻¹ *
        ((∑ j ∈ Finset.range N, Z j ω) - (N : ℂ) * m))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  let W : ℕ → Ω → ℂ := fun j ω ↦ Z j ω - m
  let S : ℕ → Ω → ℂ := fun N ω ↦
    ((Real.sqrt ((N : ℝ) * v) : ℝ) : ℂ)⁻¹ * ((∑ j ∈ Finset.range N, Z j ω) - (N : ℂ) * m)
  have hW_meas : ∀ j, AEMeasurable (W j) P := fun j ↦ (hident j).aemeasurable_fst.sub_const m
  have hS_eq : ∀ N ω, S N ω = (Real.sqrt ((N : ℝ) * v))⁻¹ • ∑ j ∈ Finset.range N, W j ω := by
    intro N ω; simp only [S, W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Complex.real_smul, Complex.ofReal_inv]
  have hS_meas : ∀ N, AEMeasurable (S N) P := fun N ↦ by
    have hfun : S N = (Real.sqrt ((N : ℝ) * v))⁻¹ • ∑ j ∈ Finset.range N, W j := by
      ext ω; simp [hS_eq N, Finset.sum_apply]
    rw [hfun]; exact (Finset.aemeasurable_sum (Finset.range N) fun j _ ↦ hW_meas j).const_smul _
  refine TendstoInDistribution.of_tendsto_charFun hS_meas aemeasurable_id fun t ↦ ?_
  change Tendsto (fun N ↦ charFun (P.map (S N)) t) atTop _
  rw [Measure.map_id, charFun_stdComplexGaussianMeasure]
  by_cases ht : t = 0
  · subst ht
    have h0 : ∀ N, charFun (P.map (S N)) 0 = 1 := fun N ↦ by
      have : IsProbabilityMeasure (P.map (S N)) :=
        (Measure.isProbabilityMeasure_map_iff (hS_meas N)).mpr inferInstance
      rw [charFun_zero, probReal_univ, Complex.ofReal_one]
    simp_rw [h0]; norm_num
  · have ht_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
    have hv2_pos : 0 < v / 2 := half_pos hv
    let σt : ℝ := Real.sqrt (v / 2) * ‖t‖
    let Y₀ : Ω → ℝ := fun ω ↦ inner ℝ (W 0 ω) t / σt
    let s : ℝ := ‖t‖ / Real.sqrt 2
    have hZ0_re_L2 : MemLp (fun ω ↦ (Z 0 ω).re) 2 P := Complex.reCLM.comp_memLp' hL2
    have hZ0_im_L2 : MemLp (fun ω ↦ (Z 0 ω).im) 2 P := Complex.imCLM.comp_memLp' hL2
    have hU_L2 : MemLp (fun ω ↦ (W 0 ω).re) 2 P := hZ0_re_L2.sub (memLp_const m.re)
    have hV_L2 : MemLp (fun ω ↦ (W 0 ω).im) 2 P := hZ0_im_L2.sub (memLp_const m.im)
    have hZ0_int : Integrable (Z 0) P := hL2.integrable one_le_two
    have hmean_re : ∫ ω, (Z 0 ω).re ∂P = m.re := by simpa [hmean] using (integral_re hZ0_int)
    have hmean_im : ∫ ω, (Z 0 ω).im ∂P = m.im := by simpa [hmean] using (integral_im hZ0_int)
    have hU_mean : ∫ ω, (W 0 ω).re ∂P = 0 := by
      change ∫ ω, ((Z 0 ω).re - m.re) ∂P = 0
      rw [integral_sub (hZ0_re_L2.integrable one_le_two) (integrable_const m.re),
        hmean_re, integral_const, probReal_univ, one_smul, sub_self]
    have hV_mean : ∫ ω, (W 0 ω).im ∂P = 0 := by
      change ∫ ω, ((Z 0 ω).im - m.im) ∂P = 0
      rw [integral_sub (hZ0_im_L2.integrable one_le_two) (integrable_const m.im),
        hmean_im, integral_const, probReal_univ, one_smul, sub_self]
    have hU_sq : ∫ ω, (W 0 ω).re ^ 2 ∂P = v / 2 := by
      have hvU := variance_sub_const hZ0_re_L2.aestronglyMeasurable m.re
      rw [show (fun ω ↦ (Z 0 ω).re - m.re) = (fun ω ↦ (W 0 ω).re) from rfl,
        variance_eq_sub hU_L2, hU_mean] at hvU
      simpa [Pi.pow_apply, hvar_re] using hvU
    have hV_sq : ∫ ω, (W 0 ω).im ^ 2 ∂P = v / 2 := by
      have hvV := variance_sub_const hZ0_im_L2.aestronglyMeasurable m.im
      rw [show (fun ω ↦ (Z 0 ω).im - m.im) = (fun ω ↦ (W 0 ω).im) from rfl,
        variance_eq_sub hV_L2, hV_mean] at hvV
      simpa [Pi.pow_apply, hvar_im] using hvV
    have hUV_mul : ∫ ω, (W 0 ω).re * (W 0 ω).im ∂P = 0 := by
      have hcUV : cov[fun ω ↦ (W 0 ω).re, fun ω ↦ (W 0 ω).im; P] =
          cov[fun ω ↦ (Z 0 ω).re, fun ω ↦ (Z 0 ω).im; P] := by
        change cov[fun ω ↦ (Z 0 ω).re - m.re, fun ω ↦ (Z 0 ω).im - m.im; P] = _
        rw [covariance_sub_const_left (hZ0_re_L2.integrable one_le_two) m.re,
          covariance_sub_const_right (hZ0_im_L2.integrable one_le_two) m.im]
      rw [covariance_eq_sub hU_L2 hV_L2, hU_mean, hV_mean, mul_zero, sub_zero] at hcUV
      exact hcUV.trans hcov
    have hY0_eq : ∀ ω, Y₀ ω = (t.re * (W 0 ω).re + t.im * (W 0 ω).im) / σt := fun ω ↦ by
      simp only [Y₀, Complex.inner, div_eq_mul_inv, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]; ring
    have hY0_meas : AEMeasurable Y₀ P := by
      rw [funext hY0_eq]
      exact ((hU_L2.aemeasurable.const_mul t.re).add
        (hV_L2.aemeasurable.const_mul t.im)).div_const σt
    have hY0_mean : ∫ ω, Y₀ ω ∂P = 0 := by
      simp_rw [hY0_eq, div_eq_mul_inv]
      rw [integral_mul_const, integral_add ((hU_L2.integrable one_le_two).const_mul t.re)
        ((hV_L2.integrable one_le_two).const_mul t.im),
        integral_const_mul, integral_const_mul, hU_mean, hV_mean]; ring
    have hY0_sq : ∫ ω, (Y₀ ^ 2) ω ∂P = 1 := by
      have hpt : (Y₀ ^ 2) = fun ω ↦
          (t.re ^ 2 * (W 0 ω).re ^ 2 + 2 * t.re * t.im * ((W 0 ω).re * (W 0 ω).im) +
            t.im ^ 2 * (W 0 ω).im ^ 2) * (σt ^ 2)⁻¹ := by
        ext ω; simp only [Pi.pow_apply, hY0_eq ω]; ring
      have h1 : Integrable (fun ω ↦ t.re ^ 2 * (W 0 ω).re ^ 2) P :=
        hU_L2.integrable_sq.const_mul _
      have h2 : Integrable (fun ω ↦ 2 * t.re * t.im * ((W 0 ω).re * (W 0 ω).im)) P :=
        (hU_L2.integrable_mul hV_L2).const_mul _
      have h12 : Integrable
          (fun ω ↦ t.re ^ 2 * (W 0 ω).re ^ 2 + 2 * t.re * t.im * ((W 0 ω).re * (W 0 ω).im)) P :=
        h1.add h2
      have h3 : Integrable (fun ω ↦ t.im ^ 2 * (W 0 ω).im ^ 2) P :=
        hV_L2.integrable_sq.const_mul _
      rw [hpt, integral_mul_const, integral_add h12 h3, integral_add h1 h2,
        integral_const_mul, integral_const_mul, integral_const_mul, hU_sq, hUV_mul, hV_sq]
      have hσt_sq : σt ^ 2 = (v / 2) * ‖t‖ ^ 2 := by
        dsimp [σt]; rw [mul_pow, Real.sq_sqrt hv2_pos.le]
      have ht_sq : t.re ^ 2 + t.im ^ 2 = ‖t‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hσt_sq, show t.re ^ 2 * (v / 2) + 2 * t.re * t.im * 0 + t.im ^ 2 * (v / 2) =
        (v / 2) * (t.re ^ 2 + t.im ^ 2) by ring, ht_sq]
      exact mul_inv_cancel₀ (mul_ne_zero hv2_pos.ne' (pow_ne_zero 2 ht_pos.ne'))
    have hindepW : iIndepFun W P :=
      hindep.comp (fun _ z ↦ z - m) (fun _ ↦ measurable_sub_const m)
    have hidentW : ∀ j, IdentDistrib (W j) (W 0) P P := fun j ↦
      (hident j).comp (measurable_sub_const m)
    have hcf_eq : ∀ N : ℕ,
        charFun (P.map (S N)) t = (charFun (P.map Y₀) ((Real.sqrt (N : ℝ))⁻¹ * s)) ^ N := by
      intro N
      let cN : ℝ := (Real.sqrt ((N : ℝ) * v))⁻¹
      have hsum_meas : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range N, W j ω) P := by
        rw [← Finset.sum_fn]; exact Finset.aemeasurable_sum (Finset.range N) fun j _ ↦ hW_meas j
      rw [funext (hS_eq N), charFun_map_smul_comp hsum_meas cN t]
      have hrest : iIndepFun ((Finset.range N).restrict W) P :=
        iIndepFun_iff_finset.mp hindepW (Finset.range N)
      have hprod_eval :=
        congrFun (hrest.charFun_map_fun_finsetSum_eq_prod (fun j _ ↦ hW_meas j)) (cN • t)
      simp only [Finset.prod_apply] at hprod_eval
      rw [hprod_eval, Finset.prod_congr rfl (fun j _ ↦ by rw [(hidentW j).map_eq]),
        Finset.prod_const, Finset.card_range]
      congr 1
      rw [charFun_apply, charFun_apply_real,
        integral_map (hW_meas 0) (by fun_prop), integral_map hY0_meas (by fun_prop)]
      congr 1; ext ω; congr 1
      have hscale : ((Real.sqrt (N : ℝ))⁻¹ * s) * Y₀ ω = inner ℝ (W 0 ω) (cN • t) := by
        rw [inner_smul_right]; dsimp [s, Y₀, σt, cN]
        rw [Real.sqrt_mul (Nat.cast_nonneg N) v, Real.sqrt_div hv.le 2, mul_inv]
        field_simp [ht_pos.ne', Real.sqrt_ne_zero'.mpr two_pos, Real.sqrt_ne_zero'.mpr hv]
      rw [← hscale]; push_cast; rfl
    simp_rw [hcf_eq]
    convert ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow hY0_meas hY0_mean hY0_sq s using 2
    congr 1; dsimp [s]; push_cast
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc
      -(↑‖t‖ ^ 2) / 4 = -(↑‖t‖) ^ 2 / ((Real.sqrt 2 : ℂ) ^ 2 * 2) := by rw [hsq2]; ring
      _ = -(↑‖t‖ / ↑(Real.sqrt 2)) ^ 2 / 2 := by ring

/-- Central limit theorem (sample-mean normalization) for i.i.d. complex random variables `Z_j`
with mean `m`, equal real and imaginary variances `v / 2` (`v > 0`), and zero real-imaginary
covariance. -/
theorem tendstoInDistribution_complex_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ} {m : ℂ} {v : ℝ} (hv : 0 < v)
    (hindep : iIndepFun Z P) (hident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (hL2 : MemLp (Z 0) 2 P) (hmean : ∫ ω, Z 0 ω ∂P = m)
    (hvar_re : Var[fun ω ↦ (Z 0 ω).re; P] = v / 2)
    (hvar_im : Var[fun ω ↦ (Z 0 ω).im; P] = v / 2)
    (hcov : cov[fun ω ↦ (Z 0 ω).re, fun ω ↦ (Z 0 ω).im; P] = 0) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ ((Real.sqrt (N : ℝ) / Real.sqrt v : ℝ) : ℂ) *
        (((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, Z j ω) - m))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure :=
  (tendstoInDistribution_sum_complex_iid hv hindep hident hL2 hmean hvar_re hvar_im hcov).congr
    (fun N ↦ Filter.Eventually.of_forall (clt_sum_eq_mean hv m Z N)) Filter.EventuallyEq.rfl

/-- Central limit theorem (sum normalization) for i.i.d. complex random variables `Z_j` such
that `Z_0 - m` is proper (`IsProperComplexRV`) and `complexVar P (Z 0) = v > 0`. -/
theorem tendstoInDistribution_sum_properComplex_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ} {m : ℂ} {v : ℝ} (hv : 0 < v)
    (hindep : iIndepFun Z P) (hident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (hproper : IsProperComplexRV P (fun ω ↦ Z 0 ω - m)) (hvar : complexVar P (Z 0) = v) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ ((Real.sqrt ((N : ℝ) * v) : ℝ) : ℂ)⁻¹ *
        ((∑ j ∈ Finset.range N, Z j ω) - (N : ℂ) * m))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure := by
  have hL2 : MemLp (Z 0) 2 P := hproper.memLp_of_sub
  have hmean : ∫ ω, Z 0 ω ∂P = m := hproper.integral_eq_of_sub
  have hre_L2 : MemLp (fun ω ↦ (Z 0 ω).re) 2 P := Complex.reCLM.comp_memLp' hL2
  have him_L2 : MemLp (fun ω ↦ (Z 0 ω).im) 2 P := Complex.imCLM.comp_memLp' hL2
  have hvar_sub : complexVar P (fun ω ↦ Z 0 ω - m) = v := hproper.complexVar_sub_eq.trans hvar
  have hvar_re : Var[fun ω ↦ (Z 0 ω).re; P] = v / 2 := by
    rw [← variance_sub_const hre_L2.aestronglyMeasurable m.re]
    exact hproper.variance_re_eq_half.trans (by rw [hvar_sub])
  have hvar_im : Var[fun ω ↦ (Z 0 ω).im; P] = v / 2 := by
    rw [← variance_sub_const him_L2.aestronglyMeasurable m.im]
    exact hproper.variance_re_eq_im.symm.trans
      (hproper.variance_re_eq_half.trans (by rw [hvar_sub]))
  have hcov : cov[fun ω ↦ (Z 0 ω).re, fun ω ↦ (Z 0 ω).im; P] = 0 := by
    have hc := hproper.cov_re_im_eq_zero
    change cov[fun ω ↦ (Z 0 ω).re - m.re, fun ω ↦ (Z 0 ω).im - m.im; P] = 0 at hc
    rwa [covariance_sub_const_left (hre_L2.integrable one_le_two) m.re,
      covariance_sub_const_right (him_L2.integrable one_le_two) m.im] at hc
  exact tendstoInDistribution_sum_complex_iid hv hindep hident hL2 hmean hvar_re hvar_im hcov

/-- Central limit theorem (sample-mean normalization) for i.i.d. complex random variables `Z_j`
such that `Z_0 - m` is proper (`IsProperComplexRV`) and `complexVar P (Z 0) = v > 0`. -/
theorem tendstoInDistribution_properComplex_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ} {m : ℂ} {v : ℝ} (hv : 0 < v)
    (hindep : iIndepFun Z P) (hident : ∀ j, IdentDistrib (Z j) (Z 0) P P)
    (hproper : IsProperComplexRV P (fun ω ↦ Z 0 ω - m)) (hvar : complexVar P (Z 0) = v) :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ ((Real.sqrt (N : ℝ) / Real.sqrt v : ℝ) : ℂ) *
        (((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, Z j ω) - m))
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure :=
  (tendstoInDistribution_sum_properComplex_iid hv hindep hident hproper hvar).congr
    (fun N ↦ Filter.Eventually.of_forall (clt_sum_eq_mean hv m Z N)) Filter.EventuallyEq.rfl

/-! ### 3. Portmanteau Continuity-Set Helpers and Complex Holomorphic Delta Method -/

/-- Portmanteau convergence of real probabilities on continuity sets across varying probability
spaces. -/
theorem tendsto_measureReal_of_tendstoInDistribution_varying {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Ω' E : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E]
    [HasOuterApproxClosed E] {Z : (i : ι) → Ω i → E} {Z' : Ω' → E}
    (hZ : TendstoInDistribution Z l Z' P P') {S : Set E} (hS : MeasurableSet S)
    (hbdry : (P'.map Z') (frontier S) = 0) :
    Tendsto (fun i ↦ (P i).real {ω | Z i ω ∈ S}) l (𝓝 ((P'.map Z').real S)) := by
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hZ.tendsto
    (E := S) (by simpa using hbdry)
  have hreal : Tendsto (fun i ↦ ((P i).map (Z i)).real S) l (𝓝 ((P'.map Z').real S)) := by
    simpa only [Measure.real, Function.comp_def, ProbabilityMeasure.coe_mk] using
      (ENNReal.tendsto_toReal (measure_ne_top (P'.map Z') S)).comp hport
  exact hreal.congr fun i ↦ map_measureReal_apply_of_aemeasurable (hZ.forall_aemeasurable i) hS

/-- Portmanteau convergence of `P.real {ω | Z N ω ∈ S}` to `stdComplexGaussianMeasure.real S`
for measurable sets `S ⊆ ℂ` with null frontier under `stdComplexGaussianMeasure`. -/
theorem tendsto_measureReal_of_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ}
    (hZ : TendstoInDistribution Z atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure)
    {S : Set ℂ} (hS : MeasurableSet S) (hbdry : stdComplexGaussianMeasure (frontier S) = 0) :
    Tendsto (fun N ↦ P.real {ω | Z N ω ∈ S}) atTop (𝓝 (stdComplexGaussianMeasure.real S)) := by
  simpa only [Measure.map_id] using
    tendsto_measureReal_of_tendstoInDistribution_varying hZ hS (by simpa using hbdry)

/-- Complex holomorphic delta method across varying probability spaces: if `b n * (X n - m)`
converges in distribution to `Y` with `b n > 0` and `b n → ∞`, and `f : ℂ → ℂ` is measurable
and holomorphic on an open neighborhood `U` of `m`, then `b n * (f (X n) - f m)` converges in
distribution to `f'(m) * Y`. -/
theorem tendstoInDistribution_holomorphic_delta_varying {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : (n : ℕ) → Ω n → ℂ} {Y : Ω' → ℂ} {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) (hb_top : Tendsto b atTop atTop) {m : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hm : m ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hf_meas : Measurable f)
    (hconv : TendstoInDistribution (fun n ω ↦ (b n : ℂ) * (X n ω - m)) atTop Y P P') :
    TendstoInDistribution (fun n ω ↦ (b n : ℂ) * (f (X n ω) - f m)) atTop
      (fun ω' ↦ deriv f m * Y ω') P P' := by
  have hbn_ne : ∀ n, (b n : ℂ) ≠ 0 := fun n ↦ Complex.ofReal_ne_zero.mpr (hb_pos n).ne'
  have hX_meas : ∀ n, AEMeasurable (X n) (P n) := fun n ↦ by
    have heq : X n = fun ω ↦ (b n : ℂ)⁻¹ * ((b n : ℂ) * (X n ω - m)) + m := by
      ext ω; field_simp [hbn_ne n]; ring
    rw [heq]; exact ((hconv.forall_aemeasurable n).const_mul (b n : ℂ)⁻¹).add_const m
  have hbinv_zero : Tendsto (fun n ↦ (b n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hb_top
  have hbinv_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω : Ω n | ε ≤ dist ((b n : ℂ)⁻¹) 0}) atTop (𝓝 0) := by
    intro ε hε
    have hev : ∀ᶠ n in atTop, |(b n)⁻¹| < ε := by
      simpa [Real.dist_eq] using hbinv_zero.eventually (Metric.ball_mem_nhds 0 hε)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hemp : {ω : Ω n | ε ≤ dist ((b n : ℂ)⁻¹) 0} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, dist_zero_right,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, ← abs_inv]; exact hn
    rw [hemp, measureReal_empty]
  have hsub_conv : TendstoInDistribution (fun n ω ↦ X n ω - m) atTop
      (fun _ : Ω' ↦ (0 : ℂ)) P P' := by
    have hprod := hconv.continuous_comp_prodMk_of_tendsto_measure_dist_ge
      (W := fun n (_ : Ω n) ↦ (b n : ℂ)⁻¹) (c := (0 : ℂ)) (g := fun p : ℂ × ℂ ↦ p.1 * p.2)
      continuous_mul (fun _ ↦ aemeasurable_const) hbinv_prob
    refine hprod.congr (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ mul_zero _)
    dsimp; field_simp [hbn_ne n]
  have hsub_prob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (P n).real {ω : Ω n | δ ≤ ‖X n ω - m‖}) atTop (𝓝 0) := by
    intro δ hδ
    let F : Set ℂ := {z : ℂ | δ ≤ ‖z‖}
    have hF_meas : MeasurableSet F := measurableSet_le measurable_const continuous_norm.measurable
    have hF_closed : IsClosed F := isClosed_le continuous_const continuous_norm
    have h0_not_F : (0 : ℂ) ∉ F := by simp [F, not_le.mpr hδ]
    have h0_not_bdry : (0 : ℂ) ∉ frontier F := fun h0 ↦
      h0_not_F (hF_closed.closure_eq ▸ frontier_subset_closure h0)
    have hmap0 : P'.map (fun _ : Ω' ↦ (0 : ℂ)) = Measure.dirac 0 := by
      rw [Measure.map_const, measure_univ, one_smul]
    have hbdry : (P'.map (fun _ : Ω' ↦ (0 : ℂ))) (frontier F) = 0 := by
      rw [hmap0, Measure.dirac_apply' 0 isClosed_frontier.measurableSet,
        Set.indicator_of_notMem h0_not_bdry]
    have hlimF : (P'.map (fun _ : Ω' ↦ (0 : ℂ))).real F = 0 := by
      rw [hmap0, measureReal_def, Measure.dirac_apply' 0 hF_meas,
        Set.indicator_of_notMem h0_not_F, ENNReal.toReal_zero]
    simpa only [F, mem_ofPred_eq, hlimF] using
      tendsto_measureReal_of_tendstoInDistribution_varying hsub_conv hF_meas hbdry
  let g : ℂ → ℂ := fun z ↦ if z = m then 0 else (f z - f m) / (z - m) - deriv f m
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton m) measurable_const
      (((hf_meas.sub_const (f m)).div (measurable_id.sub_const m)).sub_const (deriv f m))
  have hd : HasDerivAt f (deriv f m) m := (hf.differentiableAt (hU.mem_nhds hm)).hasDerivAt
  have hg_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω : Ω n | ε ≤ dist (g (X n ω)) 0}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hd.isLittleO.bound (half_pos hε))
    have hbound : ∀ z : ℂ, ‖z - m‖ < δ → ‖g z‖ < ε := by
      intro z hz
      by_cases hzm : z = m
      · simp [g, hzm, hε]
      · have hne : z - m ≠ 0 := sub_ne_zero.mpr hzm
        have hle := hδ (by rwa [dist_eq_norm])
        simp only [smul_eq_mul] at hle
        have hgeq : g z = (f z - f m - (z - m) * deriv f m) / (z - m) := by
          simp only [g, ite_eq_right_iff.mpr fun h ↦ (hzm h).elim]; field_simp [hne]
        rw [hgeq, norm_div]
        linarith [(div_le_iff₀ (norm_pos_iff.mpr hne)).mpr hle]
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
      (hsub_prob δ hδ_pos)
    by_contra hlt
    simp only [mem_ofPred_eq, not_le] at hlt
    simp only [mem_ofPred_eq, dist_zero_right] at hω
    linarith [hbound (X n ω) hlt]
  have hmain := hconv.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun n ω ↦ g (X n ω)) (c := (0 : ℂ))
    (g := fun p : ℂ × ℂ ↦ deriv f m * p.1 + p.2 * p.1) (by fun_prop)
    (fun n ↦ hg_meas.comp_aemeasurable (hX_meas n)) hg_prob
  refine hmain.congr (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ by simp)
  dsimp
  by_cases hxm : X n ω = m
  · simp [hxm]
  · have hne : X n ω - m ≠ 0 := sub_ne_zero.mpr hxm
    simp only [g, ite_eq_right_iff.mpr fun h ↦ (hxm h).elim]; field_simp [hne]; ring

/-- Complex holomorphic delta method: if `b n * (X n - m)` converges in distribution to `Y`
with `b n > 0` and `b n → ∞`, and `f : ℂ → ℂ` is measurable and holomorphic on an open
neighborhood `U` of `m`, then `b n * (f (X n) - f m)` converges in distribution to
`f'(m) * Y`. -/
theorem tendstoInDistribution_holomorphic_delta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℂ} {Y : Ω' → ℂ} {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) (hb_top : Tendsto b atTop atTop) {m : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hm : m ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hf_meas : Measurable f)
    (hconv : TendstoInDistribution (fun n ω ↦ (b n : ℂ) * (X n ω - m)) atTop Y (fun _ ↦ P) P') :
    TendstoInDistribution (fun n ω ↦ (b n : ℂ) * (f (X n ω) - f m)) atTop
      (fun ω' ↦ deriv f m * Y ω') (fun _ ↦ P) P' :=
  tendstoInDistribution_holomorphic_delta_varying hb_pos hb_top hU hm hf hf_meas hconv

/-! ### 4. Standard Normal Upper Quantiles and `stdComplexGaussianMeasure` Coverage -/

private lemma integral_Iic_gaussianPDFReal_zero_one_eq_cdf (x : ℝ) :
    (∫ t in Iic x, gaussianPDFReal 0 1 t) = cdf (gaussianReal 0 1) x := by
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero x,
    TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero x]

/-- For `0 < u < 1`, the standard normal density integrated over `(-∞, ρ_u]` equals `1 - u`. -/
theorem integral_Iic_stdNormalUpperQuantile {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (∫ x in Iic (stdNormalUpperQuantile u), gaussianPDFReal 0 1 x) = 1 - u := by
  rw [integral_Iic_gaussianPDFReal_zero_one_eq_cdf,
    cdf_gaussianReal_stdNormalUpperQuantile hu0 hu1]

/-- Unique characterization of `stdNormalUpperQuantile u` (`0 < u < 1`) by the upper-tail
integral equation `∫ x in Iic ρ, gaussianPDFReal 0 1 x = 1 - u`. -/
theorem eq_stdNormalUpperQuantile_of_integral_Iic {u ρ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (∫ x in Iic ρ, gaussianPDFReal 0 1 x) = 1 - u ↔ ρ = stdNormalUpperQuantile u := by
  rw [integral_Iic_gaussianPDFReal_zero_one_eq_cdf,
    ← cdf_gaussianReal_stdNormalUpperQuantile hu0 hu1]
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0
    (one_ne_zero : (1 : ℝ≥0) ≠ 0)).injective.eq_iff

/-- For `0 < u ≤ 1 / 2`, `0 ≤ stdNormalUpperQuantile u`. -/
theorem stdNormalUpperQuantile_nonneg {u : ℝ} (hu0 : 0 < u) (hu_half : u ≤ 1 / 2) :
    0 ≤ stdNormalUpperQuantile u := by
  rw [← stdNormalQuantile_inv_two, stdNormalUpperQuantile_apply, stdNormalQuantile_eq_quantile,
    stdNormalQuantile_eq_quantile]
  exact Measure.monotoneOn_quantile (gaussianReal 0 1)
    ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- For `0 < u < 1 / 2`, `0 < stdNormalUpperQuantile u`. -/
theorem stdNormalUpperQuantile_pos {u : ℝ} (hu0 : 0 < u) (hu_half : u < 1 / 2) :
    0 < stdNormalUpperQuantile u := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← stdNormalQuantile_inv_two, stdNormalUpperQuantile_apply, stdNormalQuantile_eq_quantile,
    stdNormalQuantile_eq_quantile]
  exact Measure.strictMonoOn_quantile_of_noAtoms (gaussianReal 0 1)
    ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)

private lemma gaussianReal_half_measureReal_Icc {q : ℝ} (hq : 0 ≤ q) :
    (gaussianReal 0 (1 / 2)).real (Icc (-(q / Real.sqrt 2)) (q / Real.sqrt 2)) =
      2 * cdf (gaussianReal 0 1) q - 1 := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hr : 0 ≤ q / Real.sqrt 2 := div_nonneg hq (Real.sqrt_nonneg 2)
  have hmeas := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv
    (l := -(q / Real.sqrt 2)) (r := q / Real.sqrt 2)
    (s := Icc (-(q / Real.sqrt 2)) (q / Real.sqrt 2)) (by linarith) Ioo_subset_Icc_self Subset.rfl
  have hsqrt : Real.sqrt (((1 / 2 : ℝ≥0) : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [show (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 by norm_num, Real.sqrt_div zero_le_one 2,
      Real.sqrt_one, one_div]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hpos_arg : (q / Real.sqrt 2 - 0) / Real.sqrt (((1 / 2 : ℝ≥0) : ℝ)) = q := by
    rw [hsqrt]; field_simp [hsqrt2_ne]; ring
  have hneg_arg : (-(q / Real.sqrt 2) - 0) / Real.sqrt (((1 / 2 : ℝ≥0) : ℝ)) = -q := by
    rw [hsqrt]; field_simp [hsqrt2_ne]; ring
  rw [hmeas, hpos_arg, hneg_arg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]; ring

/-- For `0 < α ≤ 1`, the closed disc of radius `√(-log α)` at `0` has probability `1 - α`
under `stdComplexGaussianMeasure`. -/
theorem stdComplexGaussianMeasure_closedBall {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    stdComplexGaussianMeasure.real (Metric.closedBall 0 (Real.sqrt (-Real.log α))) = 1 - α := by
  let R : ℝ := Real.sqrt (-Real.log α)
  have hR_sq : R ^ 2 = -Real.log α :=
    Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos hα0.le hα1))
  have hpre : Metric.closedBall (0 : ℂ) R = (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' Iic (R ^ 2) := by
    ext z; simp only [Metric.mem_closedBall, dist_zero_right, mem_preimage, mem_Iic]
    exact ⟨fun hz ↦ pow_le_pow_left₀ (norm_nonneg z) hz 2,
      fun hz ↦ nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _) (by simpa [pow_two] using hz)⟩
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [show Metric.closedBall (0 : ℂ) (Real.sqrt (-Real.log α)) = Metric.closedBall 0 R from rfl,
    hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_norm_sq_stdComplexGaussianMeasure, ← cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one (R ^ 2), ite_eq_left_iff.mpr fun h ↦ (h (sq_nonneg R)).elim,
    one_mul, hR_sq, neg_neg, Real.exp_log hα0]

/-- Every sphere / frontier of a closed ball centered at `0` in `ℂ` has measure zero under
`stdComplexGaussianMeasure`. -/
theorem stdComplexGaussianMeasure_frontier_closedBall (R : ℝ) :
    stdComplexGaussianMeasure (frontier (Metric.closedBall 0 R)) = 0 := by
  by_cases hR : R < 0
  · rw [Metric.closedBall_eq_empty.mpr hR, frontier_empty, measure_empty]
  · push Not at hR
    have hsub : frontier (Metric.closedBall (0 : ℂ) R) ⊆ (fun z : ℂ ↦ ‖z‖ ^ 2) ⁻¹' {R ^ 2} := by
      intro z hz
      have hsp := Metric.frontier_closedBall_subset_sphere hz
      simp only [Metric.mem_sphere, dist_zero_right] at hsp; simp [hsp]
    refine measure_mono_null hsub ?_
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton (R ^ 2)),
      map_norm_sq_stdComplexGaussianMeasure]
    exact measure_singleton (R ^ 2)

/-- For `0 < α ≤ 1` and `β := (1 - √(1 - α)) / 2`, the centered confidence square of half-side
`stdNormalUpperQuantile β / √2` has probability `1 - α` under `stdComplexGaussianMeasure`. -/
theorem stdComplexGaussianMeasure_confidenceSquare {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    stdComplexGaussianMeasure.real
      (confidenceSquare 0
        (stdNormalUpperQuantile ((1 - Real.sqrt (1 - α)) / 2) / Real.sqrt 2)) = 1 - α := by
  let β : ℝ := (1 - Real.sqrt (1 - α)) / 2
  have h1α_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hsqrt_lt_one : Real.sqrt (1 - α) < 1 :=
    (Real.sqrt_lt_sqrt h1α_nonneg (by linarith)).trans_eq Real.sqrt_one
  have hβ0 : 0 < β := by dsimp [β]; linarith
  have hβ_half : β ≤ 1 / 2 := by dsimp [β]; linarith [Real.sqrt_nonneg (1 - α)]
  let q : ℝ := stdNormalUpperQuantile β
  let r : ℝ := q / Real.sqrt 2
  have hpre : confidenceSquare 0 r =
      (fun z : ℂ ↦ (z.re, z.im)) ⁻¹' (Icc (-r) r ×ˢ Icc (-r) r) := by
    ext z; simp [confidenceSquare_def, mem_Icc]; tauto
  have h2 : (2⁻¹ : ℝ≥0) = (1 / 2 : ℝ≥0) := by ext; norm_num
  rw [show confidenceSquare 0 (stdNormalUpperQuantile ((1 - Real.sqrt (1 - α)) / 2) /
      Real.sqrt 2) = confidenceSquare 0 r from rfl, hpre,
    ← map_measureReal_apply (by fun_prop) (measurableSet_Icc.prod measurableSet_Icc),
    map_re_im_stdComplexGaussianMeasure, h2, measureReal_prod_prod]
  dsimp [r]
  rw [gaussianReal_half_measureReal_Icc (stdNormalUpperQuantile_nonneg hβ0 hβ_half),
    cdf_gaussianReal_stdNormalUpperQuantile hβ0 (by linarith),
    show 2 * (1 - β) - 1 = Real.sqrt (1 - α) by dsimp [β]; ring, Real.mul_self_sqrt h1α_nonneg]

private lemma frontier_preimage_Icc_null {L : ℂ → ℝ} (hcont : Continuous L)
    (hlaw : HasLaw L (gaussianReal 0 (1 / 2)) stdComplexGaussianMeasure) (a b : ℝ) :
    stdComplexGaussianMeasure (frontier {z : ℂ | L z ∈ Icc a b}) = 0 := by
  have hclosed : IsClosed {z : ℂ | L z ∈ Icc a b} := isClosed_Icc.preimage hcont
  have hint : {z : ℂ | L z ∈ Ioo a b} ⊆ interior {z : ℂ | L z ∈ Icc a b} :=
    interior_maximal (fun _ hz ↦ Ioo_subset_Icc_self hz) (isOpen_Ioo.preimage hcont)
  have hsub : frontier {z : ℂ | L z ∈ Icc a b} ⊆ L ⁻¹' {a} ∪ L ⁻¹' {b} := by
    intro z hz; rw [frontier, hclosed.closure_eq] at hz
    rcases hz with ⟨⟨haz, hzb⟩, hnot⟩
    rcases eq_or_lt_of_le haz with hEq | hlt_a
    · exact Or.inl hEq.symm
    · rcases eq_or_lt_of_le hzb with hEq | hlt_b
      · exact Or.inr hEq
      · exact (hnot (hint ⟨hlt_a, hlt_b⟩)).elim
  have : NullSingletonClass (gaussianReal 0 (1 / 2)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hnull (c : ℝ) : stdComplexGaussianMeasure (L ⁻¹' {c}) = 0 := by
    rw [← Measure.map_apply hcont.measurable (measurableSet_singleton c), hlaw.map_eq]
    exact measure_singleton c
  exact measure_mono_null hsub (measure_union_null (hnull a) (hnull b))

private lemma measureReal_preimage_Icc_stdComplexGaussianMeasure {L : ℂ → ℝ} (hcont : Continuous L)
    (hlaw : HasLaw L (gaussianReal 0 (1 / 2)) stdComplexGaussianMeasure) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    stdComplexGaussianMeasure.real
      {z : ℂ | L z ∈ Icc (-(stdNormalUpperQuantile (α / 2) / Real.sqrt 2))
        (stdNormalUpperQuantile (α / 2) / Real.sqrt 2)} = 1 - α := by
  have hα2_pos : 0 < α / 2 := half_pos hα0
  change stdComplexGaussianMeasure.real (L ⁻¹' _) = 1 - α
  rw [← map_measureReal_apply hcont.measurable measurableSet_Icc, hlaw.map_eq,
    gaussianReal_half_measureReal_Icc (stdNormalUpperQuantile_nonneg hα2_pos (by linarith)),
    cdf_gaussianReal_stdNormalUpperQuantile hα2_pos (by linarith)]; ring

/-- The frontier of any `confidenceSquare p r` has measure zero under
`stdComplexGaussianMeasure`. -/
theorem stdComplexGaussianMeasure_frontier_confidenceSquare (p : ℂ) (r : ℝ) :
    stdComplexGaussianMeasure (frontier (confidenceSquare p r)) = 0 := by
  have hstd := (isStdComplexNormal_iff _ _).mp isStdComplexNormal_id
  have heq : confidenceSquare p r =
      {z : ℂ | z.re ∈ Icc (p.re - r) (p.re + r)} ∩
        {z : ℂ | z.im ∈ Icc (p.im - r) (p.im + r)} := by ext z; simp [confidenceSquare_def]
  rw [heq]; refine measure_mono_null (frontier_inter_subset _ _) ?_
  exact measure_union_null
    (measure_mono_null inter_subset_left
      (frontier_preimage_Icc_null Complex.continuous_re hstd.2.1 (p.re - r) (p.re + r)))
    (measure_mono_null inter_subset_right
      (frontier_preimage_Icc_null Complex.continuous_im hstd.2.2 (p.im - r) (p.im + r)))

/-- For `0 < α ≤ 1`, the symmetric real-part strip of half-width
`stdNormalUpperQuantile (α / 2) / √2` has probability `1 - α` under
`stdComplexGaussianMeasure`. -/
theorem stdComplexGaussianMeasure_re_Icc {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    stdComplexGaussianMeasure.real
      {z : ℂ | z.re ∈ Icc (-(stdNormalUpperQuantile (α / 2) / Real.sqrt 2))
        (stdNormalUpperQuantile (α / 2) / Real.sqrt 2)} = 1 - α :=
  measureReal_preimage_Icc_stdComplexGaussianMeasure Complex.continuous_re
    ((isStdComplexNormal_iff _ _).mp isStdComplexNormal_id).2.1 hα0 hα1

/-- For `0 < α ≤ 1`, the symmetric imaginary-part strip of half-width
`stdNormalUpperQuantile (α / 2) / √2` has probability `1 - α` under
`stdComplexGaussianMeasure`. -/
theorem stdComplexGaussianMeasure_im_Icc {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    stdComplexGaussianMeasure.real
      {z : ℂ | z.im ∈ Icc (-(stdNormalUpperQuantile (α / 2) / Real.sqrt 2))
        (stdNormalUpperQuantile (α / 2) / Real.sqrt 2)} = 1 - α :=
  measureReal_preimage_Icc_stdComplexGaussianMeasure Complex.continuous_im
    ((isStdComplexNormal_iff _ _).mp isStdComplexNormal_id).2.2 hα0 hα1

/-- The frontier of any vertical strip `{z : ℂ | z.re ∈ Icc (-r) r}` has measure zero under
`stdComplexGaussianMeasure`. -/
theorem stdComplexGaussianMeasure_frontier_re_Icc (r : ℝ) :
    stdComplexGaussianMeasure (frontier {z : ℂ | z.re ∈ Icc (-r) r}) = 0 :=
  frontier_preimage_Icc_null Complex.continuous_re
    ((isStdComplexNormal_iff _ _).mp isStdComplexNormal_id).2.1 (-r) r

/-- The frontier of any horizontal strip `{z : ℂ | z.im ∈ Icc (-r) r}` has measure zero under
`stdComplexGaussianMeasure`. -/
theorem stdComplexGaussianMeasure_frontier_im_Icc (r : ℝ) :
    stdComplexGaussianMeasure (frontier {z : ℂ | z.im ∈ Icc (-r) r}) = 0 :=
  frontier_preimage_Icc_null Complex.continuous_im
    ((isStdComplexNormal_iff _ _).mp isStdComplexNormal_id).2.2 (-r) r

/-- Asymptotic `1 - α` disc coverage under convergence to `stdComplexGaussianMeasure`. -/
theorem tendsto_measureReal_closedBall_of_tendstoInDistribution {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ}
    (hZ : TendstoInDistribution Z atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N ↦ P.real {ω | Z N ω ∈ Metric.closedBall 0 (Real.sqrt (-Real.log α))})
      atTop (𝓝 (1 - α)) := by
  let R : ℝ := Real.sqrt (-Real.log α)
  have hlim := tendsto_measureReal_of_tendstoInDistribution hZ (S := Metric.closedBall 0 R)
    Metric.isClosed_closedBall.measurableSet (stdComplexGaussianMeasure_frontier_closedBall R)
  rwa [stdComplexGaussianMeasure_closedBall hα0 hα1] at hlim

/-- Asymptotic `1 - α` square coverage under convergence to `stdComplexGaussianMeasure`. -/
theorem tendsto_measureReal_confidenceSquare_of_tendstoInDistribution {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ}
    (hZ : TendstoInDistribution Z atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N ↦ P.real {ω | Z N ω ∈ confidenceSquare 0
      (stdNormalUpperQuantile ((1 - Real.sqrt (1 - α)) / 2) / Real.sqrt 2)})
      atTop (𝓝 (1 - α)) := by
  let r : ℝ := stdNormalUpperQuantile ((1 - Real.sqrt (1 - α)) / 2) / Real.sqrt 2
  have hmeas : MeasurableSet (confidenceSquare 0 r) := by
    rw [confidenceSquare_def]
    exact (measurableSet_Icc.preimage Complex.continuous_re.measurable).inter
      (measurableSet_Icc.preimage Complex.continuous_im.measurable)
  have hlim := tendsto_measureReal_of_tendstoInDistribution hZ (S := confidenceSquare 0 r) hmeas
    (stdComplexGaussianMeasure_frontier_confidenceSquare 0 r)
  rwa [stdComplexGaussianMeasure_confidenceSquare hα0 hα1] at hlim

/-- Asymptotic `1 - α` real-part interval coverage under convergence to
`stdComplexGaussianMeasure`. -/
theorem tendsto_measureReal_re_Icc_of_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ}
    (hZ : TendstoInDistribution Z atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N ↦ P.real
      {ω | (Z N ω).re ∈ Icc (-(stdNormalUpperQuantile (α / 2) / Real.sqrt 2))
        (stdNormalUpperQuantile (α / 2) / Real.sqrt 2)}) atTop (𝓝 (1 - α)) := by
  let r : ℝ := stdNormalUpperQuantile (α / 2) / Real.sqrt 2
  have hlim := tendsto_measureReal_of_tendstoInDistribution hZ (S := {z : ℂ | z.re ∈ Icc (-r) r})
    (measurableSet_Icc.preimage Complex.continuous_re.measurable)
    (stdComplexGaussianMeasure_frontier_re_Icc r)
  rwa [stdComplexGaussianMeasure_re_Icc hα0 hα1] at hlim

/-- Asymptotic `1 - α` imaginary-part interval coverage under convergence to
`stdComplexGaussianMeasure`. -/
theorem tendsto_measureReal_im_Icc_of_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℂ}
    (hZ : TendstoInDistribution Z atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun N ↦ P.real
      {ω | (Z N ω).im ∈ Icc (-(stdNormalUpperQuantile (α / 2) / Real.sqrt 2))
        (stdNormalUpperQuantile (α / 2) / Real.sqrt 2)}) atTop (𝓝 (1 - α)) := by
  let r : ℝ := stdNormalUpperQuantile (α / 2) / Real.sqrt 2
  have hlim := tendsto_measureReal_of_tendstoInDistribution hZ (S := {z : ℂ | z.im ∈ Icc (-r) r})
    (measurableSet_Icc.preimage Complex.continuous_im.measurable)
    (stdComplexGaussianMeasure_frontier_im_Icc r)
  rwa [stdComplexGaussianMeasure_im_Icc hα0 hα1] at hlim

end Papers.arxiv_2104_06124

end
