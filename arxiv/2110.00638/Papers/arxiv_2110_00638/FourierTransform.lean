module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "A short study of
   generalized Dirichlet Integrals via tempered distributions", arXiv:2110.00638v1,
   https://arxiv.org/abs/2110.00638v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.Lizorkin
public import Papers.arxiv_2110_00638.Combinatorics
public import Papers.arxiv_2110_00638.Distributions
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Fourier Transforms of Tempered Distributions and Corollary 2.1

This module formalizes the Fourier-analytic machinery of Sections 1.1, 2, and Appendix A of
Cyril Belardinelli, *A short study of generalized Dirichlet Integrals via tempered
distributions*, `arXiv:2110.00638v1`:

1. **Paper Fourier transform (`paperFourierSchwartz`, `paperFourierDist`)**:
   $(\mathscr{F}\varphi)(k) = \int_{-\infty}^{\infty} e^{-ikx}\varphi(x)\,\mathrm{d}x$,
   reusing `SchwartzMap.fourierPhysCLM ℝ ℂ` and `TemperedDistribution.fourierPhysCLM ℝ ℂ` from
   `PaperLib.Analysis.Distribution.Lizorkin`.
2. **Derivative and Dirac rules (`Eqs. (2.2)–(2.3)`) and Corollary 2.1 (`Eq. (2.1)`)**:
   $$\mathscr{F}\left[\frac{\Theta(x)}{x^{n+1}}\right] =
     \frac{(-ik)^n}{n!}\left(\mathscr{F}\left[\frac{\Theta(x)}{x}\right] +
     \sum_{l=1}^n \frac{1}{l}\right).$$
3. **Section 1.1 scaled Dirichlet integral**:
   $\int_0^\infty \frac{\sin(kx)}{x}\,\mathrm{d}x = \frac{\pi}{2}\mathrm{sign}(k)$
   (connected to Eq. `(1.5)` and Eq. `(1.6)` in `AppendixFourierTransforms`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_00638

open Complex Filter FourierTransform LineDeriv MeasureTheory Set
open scoped BigOperators Finset SchwartzMap Topology

/-! ### 1. Paper Fourier Transform on `𝓢(ℝ, ℂ)` and `𝓢'(ℝ, ℂ)` -/

/-- The paper's angular-frequency Fourier transform on Schwartz functions
(`arXiv:2110.00638v1`, lines 129–134):
$(\mathscr{F}\varphi)(k) = \int_{-\infty}^\infty e^{-ikx}\varphi(x)\,\mathrm{d}x$,
reusing `SchwartzMap.fourierPhysCLM ℝ ℂ`. -/
noncomputable abbrev paperFourierSchwartz : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.fourierPhysCLM ℝ ℂ

theorem paperFourierSchwartz_apply (φ : 𝓢(ℝ, ℂ)) (k : ℝ) :
    paperFourierSchwartz φ k =
      ∫ x : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * φ x := by
  rw [paperFourierSchwartz, SchwartzMap.fourierPhysCLM_apply_eq_integral]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- The paper's Fourier transform on tempered distributions (`arXiv:2110.00638v1`, line 129):
$\mathscr{F}[T](\varphi) = T(\mathscr{F}\varphi)$,
reusing `TemperedDistribution.fourierPhysCLM ℝ ℂ`. -/
noncomputable abbrev paperFourierDist : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  TemperedDistribution.fourierPhysCLM ℝ ℂ

@[simp]
theorem paperFourierDist_apply (T : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    paperFourierDist T φ = T (paperFourierSchwartz φ) := rfl

theorem paperFourierDist_add (S T : 𝓢'(ℝ, ℂ)) :
    paperFourierDist (S + T) = paperFourierDist S + paperFourierDist T :=
  map_add paperFourierDist S T

theorem paperFourierDist_sub (S T : 𝓢'(ℝ, ℂ)) :
    paperFourierDist (S - T) = paperFourierDist S - paperFourierDist T :=
  map_sub paperFourierDist S T

theorem paperFourierDist_smul (c : ℂ) (T : 𝓢'(ℝ, ℂ)) :
    paperFourierDist (c • T) = c • paperFourierDist T :=
  map_smul paperFourierDist c T

/-! ### 2. Derivative Rules (`Eqs. (2.2)–(2.3)`) and Corollary 2.1 -/

private lemma hasTemperateGrowth_I_mul_coord :
    Function.HasTemperateGrowth (fun x : ℝ ↦ Complex.I * (x : ℂ)) :=
  (Function.HasTemperateGrowth.const Complex.I).mul Complex.hasTemperateGrowth_ofReal

private lemma hasTemperateGrowth_I_mul_coord_pow (n : ℕ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (Complex.I * (x : ℂ)) ^ n) :=
  hasTemperateGrowth_I_mul_coord.pow n

private lemma hasTemperateGrowth_neg_I_mul_coord_div_factorial (n : ℕ) :
    Function.HasTemperateGrowth
      (fun x : ℝ ↦ (-Complex.I * (x : ℂ)) ^ n / (n.factorial : ℂ)) := by
  have h1 : Function.HasTemperateGrowth (fun x : ℝ ↦ (-Complex.I * (x : ℂ)) ^ n) :=
    ((Function.HasTemperateGrowth.const (-Complex.I)).mul Complex.hasTemperateGrowth_ofReal).pow n
  have h2 := h1.mul (Function.HasTemperateGrowth.const ((n.factorial : ℂ)⁻¹))
  convert h2 using 1
  ext x
  simp [div_eq_mul_inv]

/-- Differentiation of `paperFourierSchwartz`:
$\partial_x (\mathscr{F}\varphi)(x) = -\mathscr{F}[y \mapsto i y \varphi(y)](x)$. -/
theorem lineDerivOp_paperFourierSchwartz (φ : 𝓢(ℝ, ℂ)) :
    ∂_{(1 : ℝ)} (paperFourierSchwartz φ) =
      -paperFourierSchwartz
        (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.I * (x : ℂ)) φ) := by
  change ∂_{(1 : ℝ)} (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))))
    (𝓕 φ)) = _
  rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, SchwartzMap.lineDerivOp_fourier_eq,
    ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), neg_smul, map_neg, map_neg]
  congr 1
  change SchwartzMap.fourierPhysCLM ℝ ℂ
    ((2 * (Real.pi : ℂ) * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ
        (inner ℝ · ((ContinuousLinearEquiv.smulLeft
          (Units.mk0 (2 * Real.pi)⁻¹
            (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)))) 1)) φ) = _
  congr 1
  ext x
  change (2 * (Real.pi : ℂ) * Complex.I) *
      (SchwartzMap.smulLeftCLM ℂ
        (inner ℝ · ((ContinuousLinearEquiv.smulLeft
          (Units.mk0 (2 * Real.pi)⁻¹
            (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)))) 1)) φ x) =
    (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.I * (x : ℂ)) φ x)
  have hunit :
      ((ContinuousLinearEquiv.smulLeft
        (Units.mk0 (2 * Real.pi)⁻¹
          (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))) : ℝ ≃L[ℝ] ℝ) 1) =
        (2 * Real.pi)⁻¹ := by
    change (Units.mk0 (2 * Real.pi)⁻¹
      (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))) • (1 : ℝ) = _
    simp [Units.smul_def]
  have htg_div : Function.HasTemperateGrowth (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * x) :=
    (Function.HasTemperateGrowth.const _).mul Function.HasTemperateGrowth.id
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hunit, SchwartzMap.smulLeftCLM_apply_apply htg_div,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_I_mul_coord,
    Complex.real_smul, smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Distributional derivative rule for `paperFourierDist`:
$\mathscr{F}[T'](x) = i x\,\mathscr{F}[T](x)$. -/
theorem paperFourierDist_lineDerivOp (T : 𝓢'(ℝ, ℂ)) :
    paperFourierDist (∂_{(1 : ℝ)} T) =
      TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ Complex.I * (x : ℂ))
        (paperFourierDist T) := by
  ext φ
  rw [paperFourierDist_apply, TemperedDistribution.lineDerivOp_apply_apply,
    lineDerivOp_paperFourierSchwartz, map_neg, map_neg, neg_neg,
    TemperedDistribution.smulLeftCLM_apply_apply, paperFourierDist_apply]

/-- Iterated distributional derivative rule (`arXiv:2110.00638v1`, Eq. `(2.2)`):
$\mathscr{F}[T^{(n)}](x) = (ix)^n \mathscr{F}[T](x)$. -/
theorem paperFourierDist_iteratedDeriv (T : 𝓢'(ℝ, ℂ)) (n : ℕ) :
    paperFourierDist ((LineDeriv.lineDerivOp (1 : ℝ))^[n] T) =
      TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (Complex.I * (x : ℂ)) ^ n)
        (paperFourierDist T) := by
  induction n generalizing T with
  | zero =>
    ext φ
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', paperFourierDist_lineDerivOp, ih]
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply,
      TemperedDistribution.smulLeftCLM_apply_apply,
      TemperedDistribution.smulLeftCLM_apply_apply]
    congr 1
    ext x
    simp only [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_I_mul_coord,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_I_mul_coord_pow n),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_I_mul_coord_pow (n + 1))]
    rw [pow_succ]
    ring

/-- **Equation `(2.2)`** (`arXiv:2110.00638v1`, Section 2, line 193):
$\mathscr{F}[(\Theta(x)/x)^{(n)}] = (ix)^n \mathscr{F}[\Theta(x)/x]$. -/
theorem paperFourierDist_iteratedDeriv_heavisideDivXDist (n : ℕ) :
    paperFourierDist ((LineDeriv.lineDerivOp (1 : ℝ))^[n] heavisideDivXDist) =
      TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ (Complex.I * (x : ℂ)) ^ n)
        (paperFourierDist heavisideDivXDist) :=
  paperFourierDist_iteratedDeriv heavisideDivXDist n

private lemma iteratedDeriv_paperFourierSchwartz (n : ℕ) (φ : 𝓢(ℝ, ℂ)) (k : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ paperFourierSchwartz φ t) k =
      ∫ x : ℝ, (-Complex.I * (x : ℂ)) ^ n *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * φ x := by
  induction n generalizing k with
  | zero =>
    rw [iteratedDeriv_zero, paperFourierSchwartz_apply]
    simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun :
        iteratedDeriv n (fun t : ℝ ↦ paperFourierSchwartz φ t) =
          fun t : ℝ ↦ ∫ x : ℝ, ((-Complex.I * (x : ℂ)) ^ n * φ x) *
            Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) := by
      ext t
      rw [ih t]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    rw [hfun]
    let g : ℝ → ℝ → ℂ := fun t x ↦
      ((-Complex.I * (x : ℂ)) ^ n * φ x) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))
    let g' : ℝ → ℝ → ℂ := fun t x ↦
      ((-Complex.I * (x : ℂ)) ^ (n + 1) * φ x) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))
    let bound : ℝ → ℝ := fun x ↦ |x| ^ (n + 1) * ‖φ x‖
    have hbound_int : Integrable bound volume := by
      have h1 := φ.integrable_pow_mul volume (n + 1)
      simpa [bound, mul_comm] using h1
    have hmeas : ∀ᶠ t in 𝓝 k, AEStronglyMeasurable (g t) volume :=
      Filter.Eventually.of_forall fun t ↦ by
        refine (((Complex.continuous_ofReal.const_mul (-Complex.I)).pow n).mul
          φ.continuous).mul ?_ |>.aestronglyMeasurable
        exact Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)
    have hmeas' : AEStronglyMeasurable (g' k) volume := by
      refine (((Complex.continuous_ofReal.const_mul (-Complex.I)).pow (n + 1)).mul
        φ.continuous).mul ?_ |>.aestronglyMeasurable
      exact Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)
    have hdom : ∀ᵐ x : ℝ ∂volume, ∀ t ∈ Metric.ball k 1, ‖g' t x‖ ≤ bound x :=
      Filter.Eventually.of_forall fun x t _ ↦ by
        dsimp only [g', bound]
        have hexp : ‖Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
          have harg : -Complex.I * (t : ℂ) * (x : ℂ) = ((-(t * x) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, hexp, mul_one, norm_mul, norm_pow, norm_mul, norm_neg,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hderiv : ∀ᵐ x : ℝ ∂volume, ∀ t ∈ Metric.ball k 1, HasDerivAt (fun s ↦ g s x) (g' t x) t :=
      Filter.Eventually.of_forall fun x t _ ↦ by
        dsimp only [g, g']
        have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ) * (x : ℂ))
            (-Complex.I * (x : ℂ)) t := by
          have hd := ((hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I)).mul_const (x : ℂ)
          convert hd using 1
          · ext s
            simp only [id_eq]
          · simp only [Complex.ofReal_one, mul_one]
        have hexp := (Complex.hasDerivAt_exp (-Complex.I * (t : ℂ) * (x : ℂ))).comp t hlin
        have hmul := hexp.const_mul ((-Complex.I * (x : ℂ)) ^ n * φ x)
        convert hmul using 1
        · rfl
        · rw [pow_succ]
          ring
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds k zero_lt_one) hmeas
      (by
        have h0 := φ.integrable_pow_mul volume n
        refine h0.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
        · exact ((((Complex.continuous_ofReal.const_mul (-Complex.I)).pow n).mul
            φ.continuous).mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
        · dsimp only [g]
          have hexp : ‖Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
            have harg : -Complex.I * (k : ℂ) * (x : ℂ) = ((-(k * x) : ℝ) : ℂ) * Complex.I := by
              push_cast
              ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hexp, mul_one, norm_mul, norm_pow, norm_mul, norm_neg,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm])
      hmeas' hdom hbound_int hderiv
    rw [hd.2.deriv]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [g']
    ring

/-- Fourier transform of the $n$-th derivative of the Dirac delta distribution:
$\mathscr{F}[\delta^{(n)}](\varphi) = \int_{-\infty}^\infty (ix)^n \varphi(x)\,\mathrm{d}x$. -/
theorem paperFourierDist_diracDeriv (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    paperFourierDist (diracDeriv n) φ =
      ∫ x : ℝ, (Complex.I * (x : ℂ)) ^ n * φ x := by
  rw [paperFourierDist_apply, diracDeriv_apply, iteratedDeriv_paperFourierSchwartz,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have hsign : (-1 : ℂ) ^ n * (-Complex.I * (x : ℂ)) ^ n = (Complex.I * (x : ℂ)) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    (-1 : ℂ) ^ n * ((-Complex.I * (x : ℂ)) ^ n * φ x)
      = ((-1 : ℂ) ^ n * (-Complex.I * (x : ℂ)) ^ n) * φ x := by ring
    _ = (Complex.I * (x : ℂ)) ^ n * φ x := by rw [hsign]

/-- **Equation `(2.3)`** (`arXiv:2110.00638v1`, Section 2, line 198):
$$\mathscr{F}\left[\left(\frac{\Theta(x)}{x}\right)^{(n)}\right] =
  -\left(\sum_{l=1}^n \frac{1}{l}\right)\mathscr{F}[\delta^{(n)}] +
  (-1)^n n!\,\mathscr{F}\left[\frac{\Theta(x)}{x^{n+1}}\right].$$ -/
theorem paperFourierDist_iteratedDeriv_heavisideDivXDist_eq_add (n : ℕ) :
    paperFourierDist ((LineDeriv.lineDerivOp (1 : ℝ))^[n] heavisideDivXDist) =
      -(∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℂ))) • paperFourierDist (diracDeriv n) +
        ((-1 : ℂ) ^ n * (n.factorial : ℂ)) • paperFourierDist (heavisideDivPowDist n) := by
  rw [iteratedDeriv_heavisideDivXDist, paperFourierDist_add, paperFourierDist_smul,
    paperFourierDist_smul]

/-- **Corollary 2.1** (`arXiv:2110.00638v1`, Section 2, Eq. `(2.1)`, lines 182–200):
$$\mathscr{F}\left[\frac{\Theta(x)}{x^{n+1}}\right](\varphi) =
  \mathscr{F}\left[\frac{\Theta(x)}{x}\right]\!\left(x \mapsto \frac{(-ix)^n}{n!}\varphi(x)\right) +
  \left(\sum_{l=1}^n \frac{1}{l}\right)
    \int_{-\infty}^\infty \frac{(-ix)^n}{n!}\varphi(x)\,\mathrm{d}x.$$ -/
theorem paperFourierDist_heavisideDivPowDist (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    paperFourierDist (heavisideDivPowDist n) φ =
      paperFourierDist heavisideDivXDist
        (SchwartzMap.smulLeftCLM ℂ
          (fun x : ℝ ↦ (-Complex.I * (x : ℂ)) ^ n / (n.factorial : ℂ)) φ) +
      (∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℂ))) *
        ∫ x : ℝ, ((-Complex.I * (x : ℂ)) ^ n / (n.factorial : ℂ)) * φ x := by
  have heq := congr_arg (fun T : 𝓢'(ℝ, ℂ) ↦ T φ)
    ((paperFourierDist_iteratedDeriv_heavisideDivXDist n).symm.trans
      (paperFourierDist_iteratedDeriv_heavisideDivXDist_eq_add n))
  simp only [TemperedDistribution.smulLeftCLM_apply_apply, add_apply, smul_apply, neg_smul,
    neg_apply, smul_eq_mul, paperFourierDist_diracDeriv] at heq
  have hfac : ((-1 : ℂ) ^ n * (n.factorial : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hdiv :
      paperFourierDist (heavisideDivPowDist n) φ =
        ((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
          (paperFourierDist heavisideDivXDist
              (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Complex.I * (x : ℂ)) ^ n) φ) +
            (∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℂ))) *
              ∫ x : ℝ, (Complex.I * (x : ℂ)) ^ n * φ x) := by
    have hm1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    calc
      paperFourierDist (heavisideDivPowDist n) φ
        = (((-1 : ℂ) ^ n * (n.factorial : ℂ)) * paperFourierDist (heavisideDivPowDist n) φ) /
            ((-1 : ℂ) ^ n * (n.factorial : ℂ)) := by field_simp [hfac]
      _ = (paperFourierDist heavisideDivXDist
              (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Complex.I * (x : ℂ)) ^ n) φ) +
            (∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℂ))) *
              ∫ x : ℝ, (Complex.I * (x : ℂ)) ^ n * φ x) /
            ((-1 : ℂ) ^ n * (n.factorial : ℂ)) := by
            congr 1
            linear_combination -heq
      _ = ((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
            (paperFourierDist heavisideDivXDist
                (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Complex.I * (x : ℂ)) ^ n) φ) +
              (∑ l ∈ Finset.range n, (1 / ((l + 1 : ℕ) : ℂ))) *
                ∫ x : ℝ, (Complex.I * (x : ℂ)) ^ n * φ x) := by
            have hinv : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
              symm
              exact @eq_inv_of_mul_eq_one_right ℂ _ ((-1 : ℂ) ^ n) ((-1 : ℂ) ^ n) hm1
            rw [div_eq_mul_inv, mul_inv, hinv]
            ring
  rw [hdiv, mul_add]
  congr 1
  · have hlin := map_smul (paperFourierDist heavisideDivXDist)
      ((-1 : ℂ) ^ n / (n.factorial : ℂ))
      (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Complex.I * (x : ℂ)) ^ n) φ)
    rw [smul_eq_mul] at hlin
    rw [← hlin]
    congr 1
    ext x
    change ((-1 : ℂ) ^ n / (n.factorial : ℂ)) *
        (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (Complex.I * (x : ℂ)) ^ n) φ x) =
      SchwartzMap.smulLeftCLM ℂ
        (fun x : ℝ ↦ (-Complex.I * (x : ℂ)) ^ n / (n.factorial : ℂ)) φ x
    simp only [
      SchwartzMap.smulLeftCLM_apply_apply (𝕜 := ℂ) (hasTemperateGrowth_I_mul_coord_pow n),
      SchwartzMap.smulLeftCLM_apply_apply (𝕜 := ℂ)
        (hasTemperateGrowth_neg_I_mul_coord_div_factorial n)]
    have hneg :
        (-Complex.I * (x : ℂ)) ^ n = (-1 : ℂ) ^ n * (Complex.I * (x : ℂ)) ^ n := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hneg]
    ring
  · rw [mul_left_comm, ← MeasureTheory.integral_const_mul]
    refine congr_arg _ (MeasureTheory.integral_congr_ae (μ := volume) (G := ℂ)
      (Filter.Eventually.of_forall fun x ↦ ?_))
    dsimp only
    have hneg :
        (-Complex.I * (x : ℂ)) ^ n = (-1 : ℂ) ^ n * (Complex.I * (x : ℂ)) ^ n := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hneg]
    ring

/-! ### 3. Section 1.1 Scaled Dirichlet Integral (`Eq. (1.5)`) -/

/-- **Section 1.1 scaled Dirichlet integral** (`arXiv:2110.00638v1`, Section 1.1,
line 140):
$$\lim_{R \to \infty} \int_0^R \frac{\sin(kx)}{x}\,\mathrm{d}x =
  \frac{\pi}{2}\mathrm{sign}(k)$$
for all $k \in \mathbb{R}$. -/
theorem tendsto_integral_sin_mul_div_x (k : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin (k * x) / x)
      atTop (𝓝 ((Real.pi / 2) * Real.sign k)) := by
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hpos : 0 < -k := neg_pos.mpr hk_neg
    have hlim := TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hpos
    have heq :
        (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin (k * x) / x) =
          fun R : ℝ ↦ -(∫ x in (0 : ℝ)..R, Real.sin ((-k) * x) / x) := by
      ext R
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [neg_mul, Real.sin_neg, neg_div, neg_neg]
    rw [heq, Real.sign_of_neg hk_neg, mul_neg_one]
    exact hlim.neg
  · simp
  · rw [Real.sign_of_pos hk_pos, mul_one]
    exact TauCeti.Contour.tendsto_integral_sin_mul_div_atTop hk_pos

/-- **Section 1.1 distributional evaluation** (`arXiv:2110.00638v1`, Eqs. `(1.5)`–`(1.6)`,
lines 129–140): evaluating
$\frac{1}{2i}\mathscr{F}[\Theta/x](-k) - \frac{1}{2i}\mathscr{F}[\Theta/x](k)$
using $\mathscr{F}[\Theta/x](k) = -\gamma - \ln(ik)$ yields
$\frac{\pi}{2}\mathrm{sign}(k)$. -/
theorem dirichletDistPairing_eq_pi_mul_sign {k : ℝ} (hk : k ≠ 0) :
    (1 / (2 * Complex.I)) *
        (-((Real.eulerMascheroniConstant : ℂ) + Complex.log (Complex.I * (-k : ℝ)))) -
      (1 / (2 * Complex.I)) *
        (-((Real.eulerMascheroniConstant : ℂ) + Complex.log (Complex.I * (k : ℝ)))) =
      (((Real.pi / 2) * Real.sign k : ℝ) : ℂ) := by
  have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
  rw [complex_log_I_mul_real hnk, complex_log_I_mul_real hk, abs_neg, Real.sign_neg]
  push_cast
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring_nf

end Papers.arxiv_2110_00638
