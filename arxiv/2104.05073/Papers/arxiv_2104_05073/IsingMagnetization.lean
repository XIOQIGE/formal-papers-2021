module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_05073.ClusterFunctions
public import Papers.arxiv_2104_05073.StripGeometry
public import Papers.arxiv_2104_05073.StripKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Order-`R⁻¹` Ising Magnetization Profile and Gaussian Rapidity Moments

This module formalizes Gaussian rapidity moment identities for `spectralFunctional` and the exact
order-`R⁻¹` magnetization profile of the planar Ising model on a phase-separated strip, together
with its probabilistic matching via the height-dependent structure amplitude `A_1(τ)`, from
Alessio Squarcini, *"Multipoint correlation functions at phase separation. Exact results from
field theory"*, `arXiv:2104.05073v1`, under standard Lean axioms.

## Main declarations

* **Gaussian rapidity moments**: `integrable_monomial_spectralKernel`,
  `spectralFunctional_add_of_integrable`, `spectralFunctional_const_mul`,
  `spectralFunctional_coord`, `spectralFunctional_coord_sq`, `spectralFunctional_coord_mul_of_ne`.
* **Order-`R⁻¹` Ising magnetization profile**: `isingFormFactor`, `isingFormFactor_neg`,
  `isBigO_coth_half_sub_laurent`, `isingKernelQNeg1`, `isingKernelQ1`,
  `integrableOn_isingKernelQNeg1_zero_eta`, `integrableOn_isingKernelQ1_zero_eta`,
  `setIntegral_isingKernelQNeg1_zero_eta`, `setIntegral_isingKernelQ1_zero_eta`,
  `spectralFunctional_one_finOne`, `spectralFunctional_diff_finOne`,
  `spectralFunctional_sq_sum_finOne`, `mul_I_intervalIntegral_spectralFunctional_one`,
  `mul_I_intervalIntegral_spectralFunctional_sq_sum`, `isingSpectralQNeg1`, `isingSpectralQ1`,
  `isingMagOrderInvR`, `isingMagOrderInvR_eq_spectral`, `isingStructureAmpA1`,
  `deriv_passageProb_one`, `isingStructureAmpA1_mul_deriv_passageProb`, `isingMagOrderInvR_eq_prob`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  Sec. 4.1 (`(A008)`, `(A007)`, `(A007b)`, `(11042021_1928)`): Ising two-particle form factor,
  small-rapidity kernels `Q_{-1}` and `Q_1`, 1-point Gaussian moments, antiderivative identities,
  cancellation of the extended error-function contribution, and matching with `A_1(y) ∂_x P_1`.

## Formalization notes

* In Sec. 4.1 of `arXiv:2104.05073v1` (`multipoint.tex`, line 2085, equation `(11042021_1928)`),
  the subleading `O(R⁻¹)` term omits the prefactor `1 / (√π * κ ^ 2)` present in equations
  `(A008)` and `(A007b)` and required to match `A_1(y) * ∂_x P_1(x, y)` in line 2096. The
  definition `isingMagOrderInvR` retains the exact `1 / (√π * κ ^ 2)` factor.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology intervalIntegral

namespace Papers.arxiv_2104_05073

/-! ### Auxiliary One-Dimensional Gaussian Fourier Moments -/

section AuxMoments

private abbrev fg1D (a s x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (s : ℂ) * (x : ℂ)) * Complex.exp (-((a : ℂ) * (x : ℂ) ^ 2))

private lemma spectralKernel_eq_fg1D {n : ℕ} (η τ : Fin n → ℝ) (θ : Fin (n + 1) → ℝ) :
    spectralKernel η τ θ =
      ∏ k : Fin (n + 1), fg1D (deltaTau τ k / 2) (etaAug η k.succ - etaAug η k.castSucc) (θ k) := by
  have hsum : (∑ j : Fin n, (θ j.castSucc - θ j.succ) * η j) =
      ∑ k : Fin (n + 1), (etaAug η k.succ - etaAug η k.castSucc) * θ k := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ j : Fin n, θ j.castSucc * η j) = ∑ k : Fin (n + 1), etaAug η k.succ * θ k := by
      rw [Fin.sum_univ_castSucc (f := fun k : Fin (n + 1) => etaAug η k.succ * θ k),
        show (Fin.last n).succ = Fin.last (n + 1) from rfl, etaAug_last, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [etaAug_castSucc_succ, mul_comm]
    have h2 : (∑ j : Fin n, θ j.succ * η j) = ∑ k : Fin (n + 1), etaAug η k.castSucc * θ k := by
      rw [Fin.sum_univ_succ (f := fun k : Fin (n + 1) => etaAug η k.castSucc * θ k),
        show (0 : Fin (n + 1)).castSucc = 0 from rfl, etaAug_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun j _ => by rw [etaAug_succ_castSucc, mul_comm]
    rw [h1, h2]
  have hexp_phase :
      (∏ j : Fin n, Complex.exp (Complex.I * ((θ j.castSucc - θ j.succ) * η j : ℝ))) =
      ∏ k : Fin (n + 1),
        Complex.exp (Complex.I * ((etaAug η k.succ - etaAug η k.castSucc : ℝ) : ℂ) *
          (θ k : ℂ)) := by
    rw [← Complex.exp_sum, ← Complex.exp_sum]; congr 1
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [spectralKernel_def, hexp_phase, mul_comm, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => by dsimp [fg1D]; congr 2; push_cast; ring

private lemma norm_fg1D (a s x : ℝ) : ‖fg1D a s x‖ = Real.exp (-a * x ^ 2) := by
  rw [fg1D, norm_mul,
    show Complex.I * (s : ℂ) * (x : ℂ) = ((s * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul,
    show -((a : ℂ) * (x : ℂ) ^ 2) = ((-a * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]

private lemma integrable_fg1D {a : ℝ} (ha : 0 < a) (s : ℝ) : Integrable (fg1D a s) :=
  (integrable_exp_neg_mul_sq ha).mono' (by fun_prop) (ae_of_all _ fun x => by rw [norm_fg1D])

private lemma integrable_sq_mul_fg1D {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Integrable (fun x : ℝ => (x : ℂ) ^ 2 * fg1D a s x) := by
  have h2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)
  refine h2.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_fg1D]

private lemma integrable_mul_fg1D {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Integrable (fun x : ℝ => (x : ℂ) * fg1D a s x) := by
  have h2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq ha (by norm_num : (-1 : ℝ) < 2)
  refine ((integrable_exp_neg_mul_sq ha).add h2).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_fg1D]
  have hle : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  dsimp only [Pi.add_apply]
  nlinarith [Real.exp_pos (-a * x ^ 2)]

private lemma tendsto_fg1D_atTop {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Tendsto (fg1D a s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [norm_fg1D]
  exact (exp_neg_mul_sq_isLittleO_exp_neg ha).tendsto_zero_of_tendsto
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

private lemma tendsto_fg1D_atBot {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Tendsto (fg1D a s) atBot (𝓝 0) := by
  refine ((tendsto_fg1D_atTop ha (-s)).comp tendsto_neg_atBot_atTop).congr fun x => ?_
  simp only [Function.comp_apply, fg1D]; congr 2 <;> push_cast <;> ring

private lemma tendsto_mul_fg1D_atTop {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ) * fg1D a s x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h0 : Tendsto (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 1 / 2) tendsto_id))).congr fun x => ?_
    simp only [Function.comp_apply, id_eq]; congr 1; ring
  refine ((rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha 1).tendsto_zero_of_tendsto h0).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, norm_fg1D, Real.rpow_one]

private lemma tendsto_mul_fg1D_atBot {a : ℝ} (ha : 0 < a) (s : ℝ) :
    Tendsto (fun x : ℝ => (x : ℂ) * fg1D a s x) atBot (𝓝 0) := by
  have h := ((tendsto_mul_fg1D_atTop ha (-s)).neg).comp tendsto_neg_atBot_atTop
  rw [neg_zero] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, fg1D]; push_cast; ring_nf

private lemma hasDerivAt_fg1D (a s x : ℝ) :
    HasDerivAt (fg1D a s) ((Complex.I * (s : ℂ) - 2 * (a : ℂ) * (x : ℂ)) * fg1D a s x) x := by
  have hp1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hp2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by simpa using hp1.fun_pow 2
  have hlin : HasDerivAt
      (fun t : ℝ => Complex.I * (s : ℂ) * (t : ℂ) - (a : ℂ) * (t : ℂ) ^ 2)
      (Complex.I * (s : ℂ) - 2 * (a : ℂ) * (x : ℂ)) x :=
    ((hp1.const_mul (Complex.I * (s : ℂ))).sub (hp2.const_mul (a : ℂ))).congr_deriv (by ring)
  have hEq : (fun t : ℝ => Complex.exp (Complex.I * (s : ℂ) * (t : ℂ) - (a : ℂ) * (t : ℂ) ^ 2)) =
      fg1D a s := by ext t; rw [sub_eq_add_neg, Complex.exp_add]
  have hexp := hlin.cexp; rw [hEq] at hexp
  exact hexp.congr_deriv (by rw [sub_eq_add_neg, Complex.exp_add]; ring)

private lemma integral_mul_fg1D {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (∫ x : ℝ, (x : ℂ) * fg1D a s x) =
      (Complex.I * ((s / (2 * a) : ℝ) : ℂ)) * ∫ x : ℝ, fg1D a s x := by
  have hint1 := (integrable_fg1D ha s).const_mul (Complex.I * (s : ℂ))
  have hint2 := (integrable_mul_fg1D ha s).const_mul (2 * (a : ℂ))
  have hEq : (fun x : ℝ => (Complex.I * (s : ℂ) - 2 * (a : ℂ) * (x : ℂ)) * fg1D a s x) =
      fun x => (Complex.I * (s : ℂ)) * fg1D a s x -
        (2 * (a : ℂ)) * ((x : ℂ) * fg1D a s x) := by ext x; ring
  have hzero : (∫ x : ℝ, (Complex.I * (s : ℂ) - 2 * (a : ℂ) * (x : ℂ)) * fg1D a s x) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto (hasDerivAt_fg1D a s) (hEq ▸ hint1.sub hint2)
      (tendsto_fg1D_atBot ha s) (tendsto_fg1D_atTop ha s)
  rw [hEq, integral_sub hint1 hint2, integral_const_mul, integral_const_mul] at hzero
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr ha.ne'] at hzero ⊢; linear_combination -hzero

private lemma integral_sq_mul_fg1D {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (∫ x : ℝ, (x : ℂ) ^ 2 * fg1D a s x) =
      (((2 * a - s ^ 2) / (4 * a ^ 2) : ℝ) : ℂ) * ∫ x : ℝ, fg1D a s x := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) * fg1D a s t)
      ((fg1D a s x + (Complex.I * (s : ℂ)) * ((x : ℂ) * fg1D a s x)) -
        (2 * (a : ℂ)) * ((x : ℂ) ^ 2 * fg1D a s x)) x := fun x =>
    (Complex.ofRealCLM.hasDerivAt.mul (hasDerivAt_fg1D a s x)).congr_deriv (by
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring)
  have hint1a : Integrable (fg1D a s) := integrable_fg1D ha s
  have hint1b : Integrable (fun x : ℝ => (Complex.I * (s : ℂ)) * ((x : ℂ) * fg1D a s x)) :=
    (integrable_mul_fg1D ha s).const_mul (Complex.I * (s : ℂ))
  have hint1 : Integrable (fun x : ℝ =>
      fg1D a s x + (Complex.I * (s : ℂ)) * ((x : ℂ) * fg1D a s x)) := hint1a.add hint1b
  have hint2 : Integrable (fun x : ℝ => (2 * (a : ℂ)) * ((x : ℂ) ^ 2 * fg1D a s x)) :=
    (integrable_sq_mul_fg1D ha s).const_mul (2 * (a : ℂ))
  have hzero : (∫ x : ℝ, ((fg1D a s x + (Complex.I * (s : ℂ)) * ((x : ℂ) * fg1D a s x)) -
      (2 * (a : ℂ)) * ((x : ℂ) ^ 2 * fg1D a s x))) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2)
      (tendsto_mul_fg1D_atBot ha s) (tendsto_mul_fg1D_atTop ha s)
  rw [integral_sub hint1 hint2, integral_add hint1a hint1b,
    integral_const_mul, integral_const_mul, integral_mul_fg1D ha s] at hzero
  let I0 : ℂ := ∫ x : ℝ, fg1D a s x
  let I2 : ℂ := ∫ x : ℝ, (x : ℂ) ^ 2 * fg1D a s x
  have hzero' : (2 * (a : ℂ)) *
      (I0 + Complex.I * (s : ℂ) * (Complex.I * ((s / (2 * a) : ℝ) : ℂ) * I0) -
        2 * (a : ℂ) * I2) = 0 := by rw [hzero, mul_zero]
  change I2 = (((2 * a - s ^ 2) / (4 * a ^ 2) : ℝ) : ℂ) * I0
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast at hzero' ⊢; field_simp [Complex.ofReal_ne_zero.mpr ha.ne'] at hzero' ⊢
  linear_combination (s : ℂ) ^ 2 * I0 * hI2 - hzero'

/-- Integrability of rapidity monomials of degree at most `2` per coordinate against
`spectralKernel`. -/
theorem integrable_monomial_spectralKernel {n : ℕ} (η τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (p : Fin (n + 1) → ℕ) (hp : ∀ k, p k ≤ 2) :
    Integrable (fun θ : Fin (n + 1) → ℝ =>
      (∏ k : Fin (n + 1), (θ k : ℂ) ^ (p k)) * spectralKernel η τ θ) := by
  have hEq : (fun θ : Fin (n + 1) → ℝ =>
      (∏ k : Fin (n + 1), (θ k : ℂ) ^ (p k)) * spectralKernel η τ θ) =
      fun θ => ∏ k : Fin (n + 1), (θ k : ℂ) ^ (p k) *
        fg1D (deltaTau τ k / 2) (etaAug η k.succ - etaAug η k.castSucc) (θ k) := by
    ext θ; rw [spectralKernel_eq_fg1D, ← Finset.prod_mul_distrib]
  rw [hEq]
  refine Integrable.fintype_prod (f := fun k (x : ℝ) =>
    (x : ℂ) ^ (p k) * fg1D (deltaTau τ k / 2) (etaAug η k.succ - etaAug η k.castSucc) x) fun k => ?_
  have hd : 0 < deltaTau τ k / 2 := half_pos (deltaTau_pos hτ_top hτ_anti hτ_bot k)
  have hpk := hp k
  interval_cases p k
  · simpa using integrable_fg1D hd _
  · simpa using integrable_mul_fg1D hd _
  · exact integrable_sq_mul_fg1D hd _

/-- Linearity of `spectralFunctional` over sums of integrable rapidity kernels. -/
theorem spectralFunctional_add_of_integrable {n : ℕ} (η τ : Fin n → ℝ)
    {Ψ₁ Ψ₂ : (Fin (n + 1) → ℝ) → ℂ}
    (h₁ : Integrable (fun θ => Ψ₁ θ * spectralKernel η τ θ))
    (h₂ : Integrable (fun θ => Ψ₂ θ * spectralKernel η τ θ)) :
    spectralFunctional η τ (fun θ => Ψ₁ θ + Ψ₂ θ) =
      spectralFunctional η τ Ψ₁ + spectralFunctional η τ Ψ₂ := by
  rw [spectralFunctional_def, spectralFunctional_def, spectralFunctional_def]
  have hEq : (fun θ : Fin (n + 1) → ℝ =>
      ((2 * Real.pi : ℝ) ^ (-(n + 1 : ℤ)) : ℂ) * (Ψ₁ θ + Ψ₂ θ) * spectralKernel η τ θ) =
      fun θ => ((2 * Real.pi : ℝ) ^ (-(n + 1 : ℤ)) : ℂ) * (Ψ₁ θ * spectralKernel η τ θ) +
        ((2 * Real.pi : ℝ) ^ (-(n + 1 : ℤ)) : ℂ) * (Ψ₂ θ * spectralKernel η τ θ) := by
    ext θ; ring
  rw [hEq, integral_add (h₁.const_mul _) (h₂.const_mul _)]; simp only [mul_assoc, mul_add]

/-- Complex scalar homogeneity of `spectralFunctional`. -/
theorem spectralFunctional_const_mul {n : ℕ} (η τ : Fin n → ℝ) (a : ℂ)
    (Ψ : (Fin (n + 1) → ℝ) → ℂ) :
    spectralFunctional η τ (fun θ => a * Ψ θ) = a * spectralFunctional η τ Ψ := by
  rw [spectralFunctional_def, spectralFunctional_def]
  have hEq : (fun θ : Fin (n + 1) → ℝ =>
      ((2 * Real.pi : ℝ) ^ (-(n + 1 : ℤ)) : ℂ) * (a * Ψ θ) * spectralKernel η τ θ) =
      fun θ => a * (((2 * Real.pi : ℝ) ^ (-(n + 1 : ℤ)) : ℂ) * Ψ θ * spectralKernel η τ θ) := by
    ext θ; ring
  rw [hEq, integral_const_mul, ← mul_assoc, mul_comm _ a, mul_assoc]

private lemma spectralFunctional_prod {n : ℕ} (η τ : Fin n → ℝ)
    (f : Fin (n + 1) → ℝ → ℂ) (c : Fin (n + 1) → ℂ)
    (hc : ∀ k, (∫ x : ℝ, f k x *
        fg1D (deltaTau τ k / 2) (etaAug η k.succ - etaAug η k.castSucc) x) =
      c k * ∫ x : ℝ, fg1D (deltaTau τ k / 2) (etaAug η k.succ - etaAug η k.castSucc) x) :
    spectralFunctional η τ (fun θ => ∏ k : Fin (n + 1), f k (θ k)) =
      (∏ k : Fin (n + 1), c k) * spectralFunctional η τ (fun _ => 1) := by
  rw [spectralFunctional_def, spectralFunctional_def]
  simp_rw [mul_one, mul_assoc ((2 * Real.pi : ℝ) ^ (-(n + 1 : ℤ)) : ℂ), integral_const_mul,
    spectralKernel_eq_fg1D, ← Finset.prod_mul_distrib]
  have h1 := MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun k (x : ℝ) =>
    f k x * fg1D (deltaTau τ k / 2) (etaAug η k.succ - etaAug η k.castSucc) x)
  have h2 := MeasureTheory.integral_fintype_prod_volume_eq_prod (f := fun k (x : ℝ) =>
    fg1D (deltaTau τ k / 2) (etaAug η k.succ - etaAug η k.castSucc) x)
  rw [h1, h2]; simp_rw [hc, Finset.prod_mul_distrib]; ring

private lemma spectralFunctional_single_coord {n : ℕ} (η τ : Fin n → ℝ)
    (m : Fin (n + 1)) (g : ℝ → ℂ) (cm : ℂ)
    (hcm : (∫ x : ℝ, g x * fg1D (deltaTau τ m / 2) (etaAug η m.succ - etaAug η m.castSucc) x) =
      cm * ∫ x : ℝ, fg1D (deltaTau τ m / 2) (etaAug η m.succ - etaAug η m.castSucc) x) :
    spectralFunctional η τ (fun θ => g (θ m)) = cm * spectralFunctional η τ (fun _ => 1) := by
  have hΨ : (fun θ : Fin (n + 1) → ℝ => g (θ m)) =
      fun θ => ∏ k : Fin (n + 1), (if k = m then g (θ k) else 1) := by
    ext θ; rw [Finset.prod_ite_eq' Finset.univ m fun k => g (θ k)]; simp
  rw [hΨ, spectralFunctional_prod η τ (fun k x => if k = m then g x else 1)
    (fun k => if k = m then cm else 1) (fun k => by
      by_cases hk : k = m
      · subst hk; simpa using hcm
      · simp [hk])]
  rw [Finset.prod_ite_eq' Finset.univ m]; simp

/-- First rapidity coordinate moment of `spectralFunctional`. -/
theorem spectralFunctional_coord {n : ℕ} (η τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (m : Fin (n + 1)) :
    spectralFunctional η τ (fun θ => (θ m : ℂ)) =
      Complex.I * (((etaAug η m.succ - etaAug η m.castSucc) / deltaTau τ m : ℝ) : ℂ) *
        spectralFunctional η τ (fun _ => 1) := by
  refine spectralFunctional_single_coord η τ m (fun x => (x : ℂ)) _ ?_
  have hd := deltaTau_pos hτ_top hτ_anti hτ_bot m
  simpa [show 2 * (deltaTau τ m / 2) = deltaTau τ m by ring] using
    integral_mul_fg1D (half_pos hd) (etaAug η m.succ - etaAug η m.castSucc)

/-- Second diagonal rapidity coordinate moment of `spectralFunctional`. -/
theorem spectralFunctional_coord_sq {n : ℕ} (η τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    (m : Fin (n + 1)) :
    spectralFunctional η τ (fun θ => (θ m : ℂ) ^ 2) =
      (((deltaTau τ m - (etaAug η m.succ - etaAug η m.castSucc) ^ 2) /
          deltaTau τ m ^ 2 : ℝ) : ℂ) * spectralFunctional η τ (fun _ => 1) := by
  refine spectralFunctional_single_coord η τ m (fun x => (x : ℂ) ^ 2) _ ?_
  have hd := deltaTau_pos hτ_top hτ_anti hτ_bot m
  have hsimp : (2 * (deltaTau τ m / 2) - (etaAug η m.succ - etaAug η m.castSucc) ^ 2) /
      (4 * (deltaTau τ m / 2) ^ 2) =
      (deltaTau τ m - (etaAug η m.succ - etaAug η m.castSucc) ^ 2) / deltaTau τ m ^ 2 := by
    field_simp [hd.ne']; ring
  simpa [hsimp] using integral_sq_mul_fg1D (half_pos hd) (etaAug η m.succ - etaAug η m.castSucc)

/-- Off-diagonal quadratic rapidity moment of `spectralFunctional` for `m ≠ ℓ`. -/
theorem spectralFunctional_coord_mul_of_ne {n : ℕ} (η τ : Fin n → ℝ)
    (hτ_top : ∀ hn : 0 < n, τ ⟨0, hn⟩ < 1) (hτ_anti : StrictAnti τ)
    (hτ_bot : ∀ hn : 0 < n, -1 < τ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
    {m ℓ : Fin (n + 1)} (hne : m ≠ ℓ) :
    spectralFunctional η τ (fun θ => (θ m : ℂ) * (θ ℓ : ℂ)) =
      -(((etaAug η m.succ - etaAug η m.castSucc) * (etaAug η ℓ.succ - etaAug η ℓ.castSucc) /
          (deltaTau τ m * deltaTau τ ℓ) : ℝ) : ℂ) * spectralFunctional η τ (fun _ => 1) := by
  let c : Fin (n + 1) → ℂ := fun k =>
    if k = m ∨ k = ℓ then
      Complex.I * (((etaAug η k.succ - etaAug η k.castSucc) / deltaTau τ k : ℝ) : ℂ) else 1
  have hΨ : (fun θ : Fin (n + 1) → ℝ => (θ m : ℂ) * (θ ℓ : ℂ)) =
      fun θ => ∏ k : Fin (n + 1), (if k = m ∨ k = ℓ then (θ k : ℂ) else 1) := by
    ext θ
    have hsplit : (fun k : Fin (n + 1) => if k = m ∨ k = ℓ then (θ k : ℂ) else 1) =
        fun k => (if k = m then (θ k : ℂ) else 1) * (if k = ℓ then (θ k : ℂ) else 1) := by
      ext k; by_cases h1 : k = m <;> by_cases h2 : k = ℓ <;> simp_all
    rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ m fun k => (θ k : ℂ),
      Finset.prod_ite_eq' Finset.univ ℓ fun k => (θ k : ℂ)]; simp
  rw [hΨ, spectralFunctional_prod η τ (fun k x => if k = m ∨ k = ℓ then (x : ℂ) else 1) c
    (fun k => by
      dsimp only [c]; split_ifs with hk
      · have hd := deltaTau_pos hτ_top hτ_anti hτ_bot k
        simpa [show 2 * (deltaTau τ k / 2) = deltaTau τ k by ring] using
          integral_mul_fg1D (half_pos hd) (etaAug η k.succ - etaAug η k.castSucc)
      · simp)]
  have hc_split : c = fun k => (if k = m then c k else 1) * (if k = ℓ then c k else 1) := by
    ext k; dsimp only [c]; by_cases h1 : k = m <;> by_cases h2 : k = ℓ <;> simp_all
  rw [hc_split, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ m c,
    Finset.prod_ite_eq' Finset.univ ℓ c]
  simp only [Finset.mem_univ, ↓reduceIte, c, true_or, or_true]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast
  linear_combination ((etaAug η m.succ - etaAug η m.castSucc : ℂ) / (deltaTau τ m : ℂ)) *
    ((etaAug η ℓ.succ - etaAug η ℓ.castSucc : ℂ) / (deltaTau τ ℓ : ℂ)) *
    spectralFunctional η τ (fun _ => 1) * hI2

end AuxMoments

/-! ### 1. Order-`R⁻¹` Ising Magnetization Profile -/

section IsingMagnetization

/-- Ising two-particle spin form factor `-I * M * coth (θ / 2)` for spontaneous magnetization
`M` and shifted rapidity difference `θ`. -/
def isingFormFactor (M : ℝ) (θ : ℂ) : ℂ :=
  -Complex.I * (M : ℂ) * Complex.coth (θ / 2)

/-- Definitional unfolding of `isingFormFactor`. -/
theorem isingFormFactor_def (M : ℝ) (θ : ℂ) :
    isingFormFactor M θ = -Complex.I * (M : ℂ) * Complex.coth (θ / 2) := by
  rfl

/-- Odd rapidity parity of `isingFormFactor`. -/
@[simp]
theorem isingFormFactor_neg (M : ℝ) (θ : ℂ) :
    isingFormFactor M (-θ) = -isingFormFactor M θ := by
  rw [isingFormFactor_def, isingFormFactor_def, neg_div, Complex.coth_neg]
  ring

/-- Restriction of `isingFormFactor` to real rapidities via `Real.coth`. -/
theorem isingFormFactor_ofReal (M θ : ℝ) :
    isingFormFactor M (θ : ℂ) = -Complex.I * ((M * Real.coth (θ / 2) : ℝ) : ℂ) := by
  rw [isingFormFactor_def, show (θ : ℂ) / 2 = ((θ / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.coth_ofReal]
  push_cast; ring

/-- Small-rapidity Laurent expansion `coth (u / 2) - (2 / u + u / 6) = O(u ^ 3)` on punctured
neighborhoods of the origin in `ℝ`. -/
theorem isBigO_coth_half_sub_laurent :
    (fun u : ℝ => Real.coth (u / 2) - (2 / u + u / 6)) =O[𝓝[≠] 0] (fun u => u ^ 3) := by
  have hmono : ∀ (b : ℝ) (f f' : ℝ → ℝ), 0 ≤ b → f 0 = 0 →
      (∀ t ∈ Icc (0 : ℝ) b, HasDerivAt f (f' t) t) → (∀ t ∈ Ioo (0 : ℝ) b, 0 ≤ f' t) →
      ∀ v ∈ Icc (0 : ℝ) b, 0 ≤ f v := fun b f f' hb hf0 hfd hf' v hv => by
    have hm : MonotoneOn f (Icc 0 b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
        (fun t ht => (hfd t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hfd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht; rw [(hfd t (Ioo_subset_Icc_self ht)).deriv]; exact hf' t ht)
    have h0 := hm (left_mem_Icc.mpr hb) hv hv.1; linarith
  have hsinh_ge : ∀ v : ℝ, 0 ≤ v → v ≤ Real.sinh v := fun v hv => by
    have h0 := hmono v (fun t => Real.sinh t - t) (fun t => Real.cosh t - 1) hv (by simp)
      (fun t _ => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t))
      (fun t _ => sub_nonneg.mpr (Real.one_le_cosh t)) v (right_mem_Icc.mpr hv)
    linarith
  have hsinh_le : ∀ v ∈ Icc (0 : ℝ) 1, Real.sinh v ≤ Real.cosh 1 * v := fun v hv => by
    have h0 := hmono 1 (fun t => Real.cosh 1 * t - Real.sinh t)
      (fun t => Real.cosh 1 - Real.cosh t) zero_le_one (by simp)
      (fun t _ => (((hasDerivAt_id' t).const_mul (Real.cosh 1)).sub
        (Real.hasDerivAt_sinh t)).congr_deriv (by ring))
      (fun t ht => by
        rw [sub_nonneg, Real.cosh_le_cosh, abs_of_pos ht.1, abs_of_pos one_pos]; exact ht.2.le)
      v hv
    linarith
  have hh_bound : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ v * Real.cosh v - Real.sinh v ∧
      v * Real.cosh v - Real.sinh v ≤ (Real.cosh 1 / 3) * v ^ 3 := fun v hv => by
    have hdh : ∀ t : ℝ, HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t :=
      fun t => (((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub
        (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
    have ha := hmono 1 (fun s => s * Real.cosh s - Real.sinh s) (fun s => s * Real.sinh s)
      zero_le_one (by simp) (fun t _ => hdh t)
      (fun t ht => mul_nonneg ht.1.le (Real.sinh_nonneg_iff.mpr ht.1.le)) v hv
    have hb := hmono 1 (fun s => (Real.cosh 1 / 3) * s ^ 3 - (s * Real.cosh s - Real.sinh s))
      (fun s => Real.cosh 1 * s ^ 2 - s * Real.sinh s) zero_le_one (by simp)
      (fun t _ => (((hasDerivAt_pow 3 t).const_mul (Real.cosh 1 / 3)).sub (hdh t)).congr_deriv
        (by ring))
      (fun t ht => by nlinarith [hsinh_le t (Ioo_subset_Icc_self ht), ht.1]) v hv
    exact ⟨ha, by linarith⟩
  have hG_bound : ∀ v ∈ Icc (0 : ℝ) 1,
      0 ≤ (3 + v ^ 2) * Real.sinh v - 3 * v * Real.cosh v ∧
        (3 + v ^ 2) * Real.sinh v - 3 * v * Real.cosh v ≤ (Real.cosh 1 / 15) * v ^ 5 :=
    fun v hv => by
      have hdG : ∀ t : ℝ, HasDerivAt (fun s => (3 + s ^ 2) * Real.sinh s - 3 * s * Real.cosh s)
          (t * (t * Real.cosh t - Real.sinh t)) t := fun t =>
        ((((hasDerivAt_pow 2 t).const_add 3).mul (Real.hasDerivAt_sinh t)).sub
          (((hasDerivAt_id' t).const_mul 3).mul (Real.hasDerivAt_cosh t))).congr_deriv (by ring)
      have ha := hmono 1 (fun s => (3 + s ^ 2) * Real.sinh s - 3 * s * Real.cosh s)
        (fun s => s * (s * Real.cosh s - Real.sinh s)) zero_le_one (by simp) (fun t _ => hdG t)
        (fun t ht => mul_nonneg ht.1.le (hh_bound t (Ioo_subset_Icc_self ht)).1) v hv
      have hb := hmono 1
        (fun s => (Real.cosh 1 / 15) * s ^ 5 - ((3 + s ^ 2) * Real.sinh s - 3 * s * Real.cosh s))
        (fun s => (Real.cosh 1 / 3) * s ^ 4 - s * (s * Real.cosh s - Real.sinh s))
        zero_le_one (by simp)
        (fun t _ => (((hasDerivAt_pow 5 t).const_mul (Real.cosh 1 / 15)).sub (hdG t)).congr_deriv
          (by ring))
        (fun t ht => by
          have hb' := (hh_bound t (Ioo_subset_Icc_self ht)).2
          nlinarith [mul_le_mul_of_nonneg_left hb' ht.1.le]) v hv
      exact ⟨ha, by linarith⟩
  refine IsBigO.of_bound (Real.cosh 1 / 360) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) two_pos)] with u hu_ne hu_ball
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu_ball
  let v : ℝ := |u| / 2
  have hv_pos : 0 < v := div_pos (abs_pos.mpr hu_ne) two_pos
  have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨hv_pos.le, by dsimp [v]; linarith⟩
  have hv_sinh : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv_pos
  have habs_eq : |Real.coth (u / 2) - (2 / u + u / 6)| = |Real.coth v - (1 / v + v / 3)| := by
    rcases lt_or_gt_of_ne hu_ne with hneg | hpos
    · have hv_eq : u / 2 = -v := by dsimp [v]; rw [abs_of_neg hneg]; ring
      have hu_eq : u = -2 * v := by dsimp [v]; rw [abs_of_neg hneg]; ring
      rw [hv_eq, hu_eq, Real.coth_neg]
      have hring : -Real.coth v - (2 / (-2 * v) + -2 * v / 6) =
          -(Real.coth v - (1 / v + v / 3)) := by field_simp [hv_pos.ne']; ring
      rw [hring, abs_neg]
    · have hv_eq : u / 2 = v := by dsimp [v]; rw [abs_of_pos hpos]
      have hu_eq : u = 2 * v := by dsimp [v]; rw [abs_of_pos hpos]; ring
      rw [hv_eq, hu_eq]; congr 1; field_simp [hv_pos.ne']; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, habs_eq, abs_pow, Real.coth_def]
  have hquot : Real.cosh v / Real.sinh v - (1 / v + v / 3) =
      -((3 + v ^ 2) * Real.sinh v - 3 * v * Real.cosh v) / (3 * v * Real.sinh v) := by
    field_simp [hv_pos.ne', hv_sinh.ne']; ring
  rw [hquot, abs_div, abs_neg, abs_of_nonneg (hG_bound v hv_mem).1,
    abs_of_pos (by positivity : 0 < 3 * v * Real.sinh v),
    div_le_iff₀ (by positivity : 0 < 3 * v * Real.sinh v)]
  have hden : 3 * v ^ 2 ≤ 3 * v * Real.sinh v := by nlinarith [hsinh_ge v hv_pos.le]
  have hnum := (hG_bound v hv_mem).2
  rw [show |u| ^ 3 = 8 * v ^ 3 by dsimp [v]; ring]
  have hpos_c : 0 ≤ Real.cosh 1 / 360 * (8 * v ^ 3) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hden hpos_c, Real.one_le_cosh 1, sq_nonneg v]

/-- Leading homogeneous rapidity kernel `Q_{-1}(θ) = 1 / (θ 0 - θ 1)` of degree `-1` for the
Ising magnetization profile. -/
def isingKernelQNeg1 (θ : Fin 2 → ℝ) : ℂ :=
  1 / ((θ 0 - θ 1 : ℝ) : ℂ)

/-- Definitional unfolding of `isingKernelQNeg1`. -/
theorem isingKernelQNeg1_def (θ : Fin 2 → ℝ) :
    isingKernelQNeg1 θ = 1 / ((θ 0 - θ 1 : ℝ) : ℂ) := by
  rfl

/-- Homogeneity of degree `-1` of `isingKernelQNeg1` under positive rapidity rescaling. -/
theorem isingKernelQNeg1_smul {α : ℝ} (hα : 0 < α) (θ : Fin 2 → ℝ) :
    isingKernelQNeg1 (α • θ) = ((α⁻¹ : ℝ) : ℂ) * isingKernelQNeg1 θ := by
  rw [isingKernelQNeg1_def, isingKernelQNeg1_def, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  by_cases h : θ 0 - θ 1 = 0
  · have h' : α * θ 0 - α * θ 1 = 0 := by linear_combination α * h
    simp [h, h']
  · have h_ne : ((θ 0 - θ 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    push_cast; field_simp [hα_ne, h_ne]

/-- Odd parity of `isingKernelQNeg1` under rapidity negation `θ ↦ -θ`. -/
@[simp]
theorem isingKernelQNeg1_neg (θ : Fin 2 → ℝ) :
    isingKernelQNeg1 (-θ) = -isingKernelQNeg1 θ := by
  rw [isingKernelQNeg1_def, isingKernelQNeg1_def, Pi.neg_apply, Pi.neg_apply]
  push_cast
  rw [show -(θ 0 : ℂ) - -(θ 1 : ℂ) = -((θ 0 : ℂ) - (θ 1 : ℂ)) by ring, div_neg]

/-- Subleading homogeneous rapidity kernel
`Q_1(θ) = f₂ * (θ 0 ^ 2 + θ 1 ^ 2) / (θ 0 - θ 1) + (1 / 12) * (θ 0 - θ 1)` of degree `+1`
for the Ising magnetization profile. -/
def isingKernelQ1 (f₂ : ℝ) (θ : Fin 2 → ℝ) : ℂ :=
  (f₂ : ℂ) * (((θ 0 ^ 2 + θ 1 ^ 2 : ℝ) : ℂ) / ((θ 0 - θ 1 : ℝ) : ℂ)) +
    (1 / 12 : ℂ) * ((θ 0 - θ 1 : ℝ) : ℂ)

/-- Definitional unfolding of `isingKernelQ1`. -/
theorem isingKernelQ1_def (f₂ : ℝ) (θ : Fin 2 → ℝ) :
    isingKernelQ1 f₂ θ =
      (f₂ : ℂ) * (((θ 0 ^ 2 + θ 1 ^ 2 : ℝ) : ℂ) / ((θ 0 - θ 1 : ℝ) : ℂ)) +
        (1 / 12 : ℂ) * ((θ 0 - θ 1 : ℝ) : ℂ) := by
  rfl

/-- Homogeneity of degree `+1` of `isingKernelQ1` under positive rapidity rescaling. -/
theorem isingKernelQ1_smul {α : ℝ} (hα : 0 < α) (f₂ : ℝ) (θ : Fin 2 → ℝ) :
    isingKernelQ1 f₂ (α • θ) = (α : ℂ) * isingKernelQ1 f₂ θ := by
  rw [isingKernelQ1_def, isingKernelQ1_def, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  by_cases h : θ 0 - θ 1 = 0
  · have h' : α * θ 0 - α * θ 1 = 0 := by linear_combination α * h
    simp [h, h']
  · have h_ne : ((θ 0 - θ 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    push_cast; field_simp [hα_ne, h_ne]

/-- Odd parity of `isingKernelQ1` under rapidity negation `θ ↦ -θ`. -/
@[simp]
theorem isingKernelQ1_neg (f₂ : ℝ) (θ : Fin 2 → ℝ) :
    isingKernelQ1 f₂ (-θ) = -isingKernelQ1 f₂ θ := by
  rw [isingKernelQ1_def, isingKernelQ1_def, Pi.neg_apply, Pi.neg_apply]
  push_cast
  rw [show -(θ 0 : ℂ) - -(θ 1 : ℂ) = -((θ 0 : ℂ) - (θ 1 : ℂ)) by ring,
    show (-(θ 0 : ℂ)) ^ 2 + (-(θ 1 : ℂ)) ^ 2 = (θ 0 : ℂ) ^ 2 + (θ 1 : ℂ) ^ 2 by ring, div_neg]
  ring

private lemma integrableOn_isingKernelQNeg1_mul {g : (Fin 2 → ℝ) → ℂ} (hg : Integrable g)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun θ : Fin 2 → ℝ => isingKernelQNeg1 θ * g θ)
      {θ : Fin 2 → ℝ | ε ≤ |θ 0 - θ 1|} volume := by
  let S : Set (Fin 2 → ℝ) := {θ : Fin 2 → ℝ | ε ≤ |θ 0 - θ 1|}
  have hmS : MeasurableSet S :=
    measurableSet_le measurable_const ((measurable_pi_apply 0).sub (measurable_pi_apply 1)).norm
  have hmQ : Measurable isingKernelQNeg1 :=
    measurable_const.div
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_pi_apply 0).sub (measurable_pi_apply 1)))
  refine ((hg.norm.const_mul ε⁻¹).restrict).mono'
    (hmQ.aestronglyMeasurable.mul hg.aestronglyMeasurable).restrict ?_
  filter_upwards [ae_restrict_mem hmS] with θ hθ
  rw [norm_mul, isingKernelQNeg1_def, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    one_div]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hθ) (norm_nonneg _)

private lemma integrable_monomial_spectralKernel_finOne (τ : Fin 1 → ℝ) (hτ : |τ 0| < 1)
    (p : Fin 2 → ℕ) (hp : ∀ k, p k ≤ 2) :
    Integrable (fun θ : Fin 2 → ℝ =>
      (∏ k : Fin 2, (θ k : ℂ) ^ (p k)) * spectralKernel 0 τ θ) :=
  integrable_monomial_spectralKernel 0 τ
    (fun _ => (abs_lt.mp hτ).2) (fun i j hij => by fin_cases i; fin_cases j; cases hij)
    (fun _ => (abs_lt.mp hτ).1) p hp

/-- For `|τ 0| < 1` and `0 < ε`, the truncated integrand `isingKernelQNeg1 * spectralKernel 0 τ`
is Lebesgue integrable on `{θ | ε ≤ |θ 0 - θ 1|}`. -/
theorem integrableOn_isingKernelQNeg1_zero_eta (τ : Fin 1 → ℝ) (hτ : |τ 0| < 1)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun θ : Fin 2 → ℝ => isingKernelQNeg1 θ * spectralKernel 0 τ θ)
      {θ : Fin 2 → ℝ | ε ≤ |θ 0 - θ 1|} volume := by
  have hint0 : Integrable (fun θ : Fin 2 → ℝ => spectralKernel 0 τ θ) := by
    simpa [Fin.prod_univ_two] using
      integrable_monomial_spectralKernel_finOne τ hτ ![0, 0] (fun i => by fin_cases i <;> simp)
  exact integrableOn_isingKernelQNeg1_mul hint0 hε

/-- For `|τ 0| < 1` and `0 < ε`, the truncated integrand `isingKernelQ1 f₂ * spectralKernel 0 τ`
is Lebesgue integrable on `{θ | ε ≤ |θ 0 - θ 1|}`. -/
theorem integrableOn_isingKernelQ1_zero_eta (f₂ : ℝ) (τ : Fin 1 → ℝ) (hτ : |τ 0| < 1)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun θ : Fin 2 → ℝ => isingKernelQ1 f₂ θ * spectralKernel 0 τ θ)
      {θ : Fin 2 → ℝ | ε ≤ |θ 0 - θ 1|} volume := by
  have hint10 : Integrable (fun θ : Fin 2 → ℝ => (θ 0 : ℂ) * spectralKernel 0 τ θ) := by
    simpa [Fin.prod_univ_two] using
      integrable_monomial_spectralKernel_finOne τ hτ ![1, 0] (fun i => by fin_cases i <;> simp)
  have hint01 : Integrable (fun θ : Fin 2 → ℝ => (θ 1 : ℂ) * spectralKernel 0 τ θ) := by
    simpa [Fin.prod_univ_two] using
      integrable_monomial_spectralKernel_finOne τ hτ ![0, 1] (fun i => by fin_cases i <;> simp)
  have hint20 : Integrable (fun θ : Fin 2 → ℝ => (θ 0 : ℂ) ^ 2 * spectralKernel 0 τ θ) := by
    simpa [Fin.prod_univ_two] using
      integrable_monomial_spectralKernel_finOne τ hτ ![2, 0] (fun i => by fin_cases i <;> simp)
  have hint02 : Integrable (fun θ : Fin 2 → ℝ => (θ 1 : ℂ) ^ 2 * spectralKernel 0 τ θ) := by
    simpa [Fin.prod_univ_two] using
      integrable_monomial_spectralKernel_finOne τ hτ ![0, 2] (fun i => by fin_cases i <;> simp)
  have hcomb : IntegrableOn
      (fun θ : Fin 2 → ℝ =>
        (f₂ : ℂ) * (isingKernelQNeg1 θ * ((θ 0 : ℂ) ^ 2 * spectralKernel 0 τ θ)) +
          (f₂ : ℂ) * (isingKernelQNeg1 θ * ((θ 1 : ℂ) ^ 2 * spectralKernel 0 τ θ)) +
          ((1 / 12 : ℂ) * ((θ 0 : ℂ) * spectralKernel 0 τ θ) -
            (1 / 12 : ℂ) * ((θ 1 : ℂ) * spectralKernel 0 τ θ)))
      {θ : Fin 2 → ℝ | ε ≤ |θ 0 - θ 1|} volume :=
    (((integrableOn_isingKernelQNeg1_mul hint20 hε).const_mul (f₂ : ℂ)).add
      ((integrableOn_isingKernelQNeg1_mul hint02 hε).const_mul (f₂ : ℂ))).add
      ((hint10.integrableOn.const_mul (1 / 12 : ℂ)).sub
        (hint01.integrableOn.const_mul (1 / 12 : ℂ)))
  refine hcomb.congr_fun (fun θ _ => ?_) (measurableSet_le measurable_const
    ((measurable_pi_apply 0).sub (measurable_pi_apply 1)).norm)
  dsimp only
  rw [isingKernelQ1_def, isingKernelQNeg1_def]
  push_cast; ring

private lemma setIntegral_odd_zero_eta {Ψ : (Fin 2 → ℝ) → ℂ}
    (hodd : ∀ θ, Ψ (-θ) = -Ψ θ) (τ : Fin 1 → ℝ) (ε : ℝ)
    (hint : IntegrableOn (fun θ => Ψ θ * spectralKernel 0 τ θ)
      {θ : Fin 2 → ℝ | ε ≤ |θ 0 - θ 1|} volume) :
    ∫ θ in {θ : Fin 2 → ℝ | ε ≤ |θ 0 - θ 1|}, Ψ θ * spectralKernel 0 τ θ = 0 := by
  let S : Set (Fin 2 → ℝ) := {θ : Fin 2 → ℝ | ε ≤ |θ 0 - θ 1|}
  let f : (Fin 2 → ℝ) → ℂ := fun θ => Ψ θ * spectralKernel 0 τ θ
  have hker_even : ∀ θ : Fin 2 → ℝ, spectralKernel 0 τ (-θ) = spectralKernel 0 τ θ := fun θ => by
    simp [spectralKernel_def]
  have hmp : MeasurePreserving (fun θ : Fin 2 → ℝ => -θ) volume volume :=
    MeasureTheory.volume_preserving_pi fun _ => Measure.measurePreserving_neg volume
  have hS : (fun θ : Fin 2 → ℝ => -θ) ⁻¹' S = S := by
    ext θ; change ε ≤ |-θ 0 - -θ 1| ↔ ε ≤ |θ 0 - θ 1|
    rw [show -θ 0 - -θ 1 = -(θ 0 - θ 1) by ring, abs_neg]
  have hinv : ∫ θ in S, f θ = ∫ θ in S, f (-θ) := by
    have hcomp := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (Fin 2 → ℝ)).measurableEmbedding
      f S
    rw [hS] at hcomp; exact hcomp.symm
  have hint_neg : IntegrableOn (fun θ => f (-θ)) S volume := by
    rw [show (fun θ => f (-θ)) = -f from funext fun θ => by simp [f, hodd θ, hker_even θ]]
    exact hint.neg
  have hsum : (∫ θ in S, f θ) + ∫ θ in S, f (-θ) = ∫ θ in S, (f θ + f (-θ)) :=
    (integral_add hint hint_neg).symm
  have hzero : ∫ θ in S, (f θ + f (-θ)) = 0 := by
    have hadd_zero : (fun θ => f θ + f (-θ)) = fun _ => 0 :=
      funext fun θ => by simp [f, hodd θ, hker_even θ]
    rw [hadd_zero, integral_zero]
  rw [← hinv, hzero] at hsum
  have h2 : (2 : ℂ) * ∫ θ in S, f θ = 0 := by linear_combination hsum
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- At `η = 0`, every symmetric Cauchy principal value truncation (`0 < ε`, `|τ 0| < 1`) of
`isingKernelQNeg1` against `spectralKernel 0 τ` vanishes identically by rapidity oddness. -/
theorem setIntegral_isingKernelQNeg1_zero_eta (τ : Fin 1 → ℝ) (hτ : |τ 0| < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ θ in {θ : Fin 2 → ℝ | ε ≤ |θ 0 - θ 1|},
      isingKernelQNeg1 θ * spectralKernel 0 τ θ = 0 :=
  setIntegral_odd_zero_eta isingKernelQNeg1_neg τ ε
    (integrableOn_isingKernelQNeg1_zero_eta τ hτ hε)

/-- At `η = 0`, every symmetric Cauchy principal value truncation (`0 < ε`, `|τ 0| < 1`) of
`isingKernelQ1` against `spectralKernel 0 τ` vanishes identically by rapidity oddness. -/
theorem setIntegral_isingKernelQ1_zero_eta (f₂ : ℝ) (τ : Fin 1 → ℝ) (hτ : |τ 0| < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ θ in {θ : Fin 2 → ℝ | ε ≤ |θ 0 - θ 1|},
      isingKernelQ1 f₂ θ * spectralKernel 0 τ θ = 0 :=
  setIntegral_odd_zero_eta (isingKernelQ1_neg f₂) τ ε
    (integrableOn_isingKernelQ1_zero_eta f₂ τ hτ hε)

/-- Exact 1-point Gaussian evaluation `Lbag 1 Rbag = 1 / (√π * κ) * exp (-χ ^ 2)`. -/
theorem spectralFunctional_one_finOne (c : StripConfig 1) :
    spectralFunctional c.eta c.tau (fun _ => 1) =
      ((1 / (√Real.pi * kappaFactor (c.tau 0)) * Real.exp (-(c.chi 0) ^ 2) : ℝ) : ℂ) := by
  rw [spectralFunctional_one_eq_passageProb c, passageProb_one c, pow_one]
  congr 1; field_simp [(corrScale_pos c.hR c.hm).ne']

private lemma finOne_params (c : StripConfig 1) :
    deltaTau c.tau 0 = 1 - c.tau 0 ∧ deltaTau c.tau 1 = 1 + c.tau 0 ∧
      (etaAug c.eta (0 : Fin 2).succ - etaAug c.eta (0 : Fin 2).castSucc = c.eta 0) ∧
      (etaAug c.eta (1 : Fin 2).succ - etaAug c.eta (1 : Fin 2).castSucc = -c.eta 0) ∧
      c.eta 0 = c.chi 0 * kappaFactor (c.tau 0) := by
  have hk_pos : 0 < kappaFactor (c.tau 0) := kappaFactor_pos (c.abs_tau_lt_one 0)
  refine ⟨by simp [deltaTau_def, tauAug_def], by simp [deltaTau_def, tauAug_def]; ring,
    by simp [etaAug_def], by simp [etaAug_def], ?_⟩
  rw [StripConfig.chi_def, chiVar_def, ← StripConfig.eta_def, ← StripConfig.tau_def,
    div_mul_cancel₀ _ hk_pos.ne']

/-- Exact 1-point Gaussian moment `Lbag θ_0 - θ_1 Rbag = I * 2 * χ / (√π * κ ^ 2) * exp (-χ ^ 2)`.
-/
theorem spectralFunctional_diff_finOne (c : StripConfig 1) :
    spectralFunctional c.eta c.tau (fun θ => ((θ 0 - θ 1 : ℝ) : ℂ)) =
      Complex.I *
        ((2 * c.chi 0 / (√Real.pi * kappaFactor (c.tau 0) ^ 2) *
          Real.exp (-(c.chi 0) ^ 2) : ℝ) : ℂ) := by
  have hint0 : Integrable (fun θ : Fin 2 → ℝ => (θ 0 : ℂ) * spectralKernel c.eta c.tau θ) := by
    simpa [Fin.prod_univ_two] using integrable_monomial_spectralKernel c.eta c.tau
      c.tau_top c.tau_strictAnti c.tau_bot ![1, 0] (fun i => by fin_cases i <;> simp)
  have hint1 : Integrable (fun θ : Fin 2 → ℝ => (θ 1 : ℂ) * spectralKernel c.eta c.tau θ) := by
    simpa [Fin.prod_univ_two] using integrable_monomial_spectralKernel c.eta c.tau
      c.tau_top c.tau_strictAnti c.tau_bot ![0, 1] (fun i => by fin_cases i <;> simp)
  have hsub : (fun θ : Fin 2 → ℝ => ((θ 0 - θ 1 : ℝ) : ℂ)) =
      fun θ => (θ 0 : ℂ) + (-1 : ℂ) * (θ 1 : ℂ) := by ext θ; push_cast; ring
  rw [hsub, spectralFunctional_add_of_integrable c.eta c.tau hint0
    (by simpa [mul_assoc] using hint1.const_mul (-1 : ℂ)), spectralFunctional_const_mul,
    spectralFunctional_coord c.eta c.tau c.tau_top c.tau_strictAnti c.tau_bot 0,
    spectralFunctional_coord c.eta c.tau c.tau_top c.tau_strictAnti c.tau_bot 1,
    spectralFunctional_one_finOne c]
  obtain ⟨hd0, hd1, he0, he1, hchi⟩ := finOne_params c
  have hτ_abs : |c.tau 0| < 1 := c.abs_tau_lt_one 0
  have hk_pos : 0 < kappaFactor (c.tau 0) := kappaFactor_pos hτ_abs
  have h1 : 1 - c.tau 0 ≠ 0 := by linarith [(abs_lt.mp hτ_abs).2]
  have h2 : 1 + c.tau 0 ≠ 0 := by linarith [(abs_lt.mp hτ_abs).1]
  rw [hd0, hd1, he0, he1]
  have hreal : (c.eta 0 / (1 - c.tau 0) - -c.eta 0 / (1 + c.tau 0)) *
      (1 / (√Real.pi * kappaFactor (c.tau 0)) * Real.exp (-c.chi 0 ^ 2)) =
      2 * c.chi 0 / (√Real.pi * kappaFactor (c.tau 0) ^ 2) * Real.exp (-c.chi 0 ^ 2) := by
    rw [hchi]; field_simp [h1, h2, hk_pos.ne', Real.sqrt_ne_zero'.mpr Real.pi_pos]
    rw [kappaFactor_sq hτ_abs.le]; ring
  rw [← hreal]; push_cast; ring

/-- Exact 1-point second Gaussian moment
`Lbag θ_0 ^ 2 + θ_1 ^ 2 Rbag = 2 / (√π * κ ^ 3) * (1 - (1 + τ ^ 2) * χ ^ 2) * exp (-χ ^ 2)`. -/
theorem spectralFunctional_sq_sum_finOne (c : StripConfig 1) :
    spectralFunctional c.eta c.tau (fun θ => ((θ 0 ^ 2 + θ 1 ^ 2 : ℝ) : ℂ)) =
      ((2 / (√Real.pi * kappaFactor (c.tau 0) ^ 3) *
        (1 - (1 + c.tau 0 ^ 2) * c.chi 0 ^ 2) * Real.exp (-(c.chi 0) ^ 2) : ℝ) : ℂ) := by
  have hint0 : Integrable (fun θ : Fin 2 → ℝ =>
      (θ 0 : ℂ) ^ 2 * spectralKernel c.eta c.tau θ) := by
    simpa [Fin.prod_univ_two] using integrable_monomial_spectralKernel c.eta c.tau
      c.tau_top c.tau_strictAnti c.tau_bot ![2, 0] (fun i => by fin_cases i <;> simp)
  have hint1 : Integrable (fun θ : Fin 2 → ℝ =>
      (θ 1 : ℂ) ^ 2 * spectralKernel c.eta c.tau θ) := by
    simpa [Fin.prod_univ_two] using integrable_monomial_spectralKernel c.eta c.tau
      c.tau_top c.tau_strictAnti c.tau_bot ![0, 2] (fun i => by fin_cases i <;> simp)
  have hadd : (fun θ : Fin 2 → ℝ => ((θ 0 ^ 2 + θ 1 ^ 2 : ℝ) : ℂ)) =
      fun θ => (θ 0 : ℂ) ^ 2 + (θ 1 : ℂ) ^ 2 := by ext θ; push_cast; ring
  rw [hadd, spectralFunctional_add_of_integrable c.eta c.tau hint0 hint1,
    spectralFunctional_coord_sq c.eta c.tau c.tau_top c.tau_strictAnti c.tau_bot 0,
    spectralFunctional_coord_sq c.eta c.tau c.tau_top c.tau_strictAnti c.tau_bot 1,
    spectralFunctional_one_finOne c]
  obtain ⟨hd0, hd1, he0, he1, hchi⟩ := finOne_params c
  have hτ_abs : |c.tau 0| < 1 := c.abs_tau_lt_one 0
  have hk_pos : 0 < kappaFactor (c.tau 0) := kappaFactor_pos hτ_abs
  have h1 : 1 - c.tau 0 ≠ 0 := by linarith [(abs_lt.mp hτ_abs).2]
  have h2 : 1 + c.tau 0 ≠ 0 := by linarith [(abs_lt.mp hτ_abs).1]
  rw [hd0, hd1, he0, he1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1; rw [hchi]
  field_simp [h1, h2, hk_pos.ne', Real.sqrt_ne_zero'.mpr Real.pi_pos]
  rw [kappaFactor_sq hτ_abs.le]; ring

private lemma config_at_eta (c : StripConfig 1) (η' : ℝ) :
    let c' := c.updateX 0 (η' * corrScale c.R c.m)
    c'.eta = (fun _ => η') ∧ c'.tau = c.tau ∧ c'.chi 0 = η' / kappaFactor (c.tau 0) := by
  have hlam : corrScale c.R c.m ≠ 0 := (corrScale_pos c.hR c.hm).ne'
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i; simp [StripConfig.eta_def, rescaledX_def, mul_div_cancel_right₀ _ hlam]
  · ext i; fin_cases i; simp [StripConfig.tau_def]
  · simp [StripConfig.chi_def, chiVar_def, rescaledX_def, StripConfig.tau_def,
      mul_div_cancel_right₀ _ hlam]

/-- Exact `η`-antiderivative identity
`I * ∫ η' in 0..η, Lbag 1 Rbag = (I / 2) * erf(χ)` for `c : StripConfig 1`. -/
theorem mul_I_intervalIntegral_spectralFunctional_one (c : StripConfig 1) :
    Complex.I * ∫ η' in (0 : ℝ)..(c.eta 0),
        spectralFunctional (fun _ => η') c.tau (fun _ => 1) =
      (Complex.I / 2) * ((TauCeti.Real.erf (c.chi 0) : ℝ) : ℂ) := by
  let κ : ℝ := kappaFactor (c.tau 0)
  have hk_pos : 0 < κ := kappaFactor_pos (c.abs_tau_lt_one 0)
  have hval : ∀ η' : ℝ,
      spectralFunctional (fun _ => η') c.tau (fun _ => 1) =
        Complex.ofRealCLM (1 / (√Real.pi * κ) * Real.exp (-(η' / κ) ^ 2)) := fun η' => by
    obtain ⟨he, hτ, hχ⟩ := config_at_eta c η'
    have h1 := spectralFunctional_one_finOne (c.updateX 0 (η' * corrScale c.R c.m))
    simpa [he, hτ, hχ, κ] using h1
  simp_rw [hval]
  rw [ContinuousLinearMap.intervalIntegral_comp_comm Complex.ofRealCLM]
  · let F : ℝ → ℝ := fun η' => (1 / 2 : ℝ) * TauCeti.Real.erf (η' / κ)
    have hderiv : ∀ η' ∈ uIcc (0 : ℝ) (c.eta 0),
        HasDerivAt F (1 / (√Real.pi * κ) * Real.exp (-(η' / κ) ^ 2)) η' := fun η' _ => by
      have hd1 : HasDerivAt (fun t : ℝ => t / κ) (1 / κ) η' := by
        simpa [one_div] using (hasDerivAt_id' η').div_const κ
      have hd2 := ((TauCeti.Real.hasDerivAt_erf (η' / κ)).comp η' hd1).const_mul (1 / 2 : ℝ)
      exact hd2.congr_deriv (by field_simp [hk_pos.ne', Real.sqrt_ne_zero'.mpr Real.pi_pos])
    have hint : IntervalIntegrable
        (fun η' : ℝ => 1 / (√Real.pi * κ) * Real.exp (-(η' / κ) ^ 2)) volume 0 (c.eta 0) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hF0 : F 0 = 0 := by simp [F, TauCeti.Real.erf_zero]
    have hF1 : F (c.eta 0) = (1 / 2 : ℝ) * TauCeti.Real.erf (c.chi 0) := by
      simp [F, κ, StripConfig.chi_def, chiVar_def, StripConfig.eta_def, StripConfig.tau_def]
    rw [hF0, hF1, sub_zero]; simp only [Complex.ofRealCLM_apply]; push_cast; ring
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _

/-- Exact `η`-antiderivative identity for the second rapidity moment
`I * ∫ η' in 0..η, Lbag θ_0 ^ 2 + θ_1 ^ 2 Rbag` on `StripConfig 1`. -/
theorem mul_I_intervalIntegral_spectralFunctional_sq_sum (c : StripConfig 1) :
    Complex.I * ∫ η' in (0 : ℝ)..(c.eta 0),
        spectralFunctional (fun _ => η') c.tau (fun θ => ((θ 0 ^ 2 + θ 1 ^ 2 : ℝ) : ℂ)) =
      (Complex.I / 2) * ((TauCeti.Real.erf (c.chi 0) : ℝ) : ℂ) +
        Complex.I *
          (((1 + c.tau 0 ^ 2) * c.chi 0 / (√Real.pi * kappaFactor (c.tau 0) ^ 2) *
            Real.exp (-(c.chi 0) ^ 2) : ℝ) : ℂ) := by
  let τ : ℝ := c.tau 0
  let κ : ℝ := kappaFactor τ
  have hτ_abs : |τ| < 1 := c.abs_tau_lt_one 0
  have hk_pos : 0 < κ := kappaFactor_pos hτ_abs
  have hk_sq : κ ^ 2 = 1 - τ ^ 2 := kappaFactor_sq hτ_abs.le
  let f : ℝ → ℝ := fun η' =>
    2 / (√Real.pi * κ ^ 3) * (1 - (1 + τ ^ 2) * (η' / κ) ^ 2) * Real.exp (-(η' / κ) ^ 2)
  have hval : ∀ η' : ℝ,
      spectralFunctional (fun _ => η') c.tau (fun θ => ((θ 0 ^ 2 + θ 1 ^ 2 : ℝ) : ℂ)) =
        Complex.ofRealCLM (f η') := fun η' => by
    obtain ⟨he, hτ, hχ⟩ := config_at_eta c η'
    have h1 := spectralFunctional_sq_sum_finOne (c.updateX 0 (η' * corrScale c.R c.m))
    simpa [he, hτ, hχ, τ, κ, f] using h1
  simp_rw [hval]
  rw [ContinuousLinearMap.intervalIntegral_comp_comm Complex.ofRealCLM]
  · let F : ℝ → ℝ := fun η' =>
      (1 / 2 : ℝ) * TauCeti.Real.erf (η' / κ) +
        (1 + τ ^ 2) * (η' / κ) / (√Real.pi * κ ^ 2) * Real.exp (-(η' / κ) ^ 2)
    have hderiv : ∀ η' ∈ uIcc (0 : ℝ) (c.eta 0), HasDerivAt F (f η') η' := fun η' _ => by
      have hdu : HasDerivAt (fun t : ℝ => t / κ) (1 / κ) η' := by
        simpa [one_div] using (hasDerivAt_id' η').div_const κ
      have hd_erf := ((TauCeti.Real.hasDerivAt_erf (η' / κ)).comp η' hdu).const_mul (1 / 2 : ℝ)
      have hd_exp : HasDerivAt (fun t : ℝ => Real.exp (-(t / κ) ^ 2))
          (Real.exp (-(η' / κ) ^ 2) * (-(2 * (η' / κ) * (1 / κ)))) η' := by
        simpa using ((hdu.fun_pow 2).fun_neg).exp
      have hd_lin : HasDerivAt
          (fun t : ℝ => (1 + τ ^ 2) * (t / κ) / (√Real.pi * κ ^ 2))
          ((1 + τ ^ 2) * (1 / κ) / (√Real.pi * κ ^ 2)) η' :=
        (hdu.const_mul (1 + τ ^ 2)).div_const (√Real.pi * κ ^ 2)
      refine (hd_erf.add (hd_lin.mul hd_exp)).congr_deriv ?_
      simp only [f]
      field_simp [hk_pos.ne', Real.sqrt_ne_zero'.mpr Real.pi_pos]
      rw [show κ ^ 4 = (κ ^ 2) ^ 2 by ring, hk_sq]; ring
    have hint : IntervalIntegrable f volume 0 (c.eta 0) :=
      (by fun_prop : Continuous f).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hF0 : F 0 = 0 := by simp [F, TauCeti.Real.erf_zero]
    have hchi_eq : c.eta 0 / κ = c.chi 0 := by
      simp [κ, τ, StripConfig.chi_def, chiVar_def, StripConfig.eta_def, StripConfig.tau_def]
    rw [hF0, sub_zero]
    simp only [F, hchi_eq, Complex.ofRealCLM_apply, τ, κ]
    push_cast; ring
  · exact (by fun_prop : Continuous f).intervalIntegrable _ _

/-- Leading integrated spectral functional `Lbag Q_{-1} Rbag` obtained by `η`-integration of
`Lbag 1 Rbag` from `0` to `c.eta 0`. -/
def isingSpectralQNeg1 (c : StripConfig 1) : ℂ :=
  Complex.I * ∫ η' in (0 : ℝ)..(c.eta 0), spectralFunctional (fun _ => η') c.tau (fun _ => 1)

/-- Definitional unfolding of `isingSpectralQNeg1`. -/
theorem isingSpectralQNeg1_def (c : StripConfig 1) :
    isingSpectralQNeg1 c =
      Complex.I *
        ∫ η' in (0 : ℝ)..(c.eta 0), spectralFunctional (fun _ => η') c.tau (fun _ => 1) := by
  rfl

/-- Subleading integrated spectral functional `Lbag Q_1 Rbag` combining the integrated
`(θ_0 ^ 2 + θ_1 ^ 2) / (θ_0 - θ_1)` channel and the `(1 / 12) * (θ_0 - θ_1)` moment. -/
def isingSpectralQ1 (f₂ : ℝ) (c : StripConfig 1) : ℂ :=
  (f₂ : ℂ) *
      (Complex.I *
        ∫ η' in (0 : ℝ)..(c.eta 0),
          spectralFunctional (fun _ => η') c.tau (fun θ => ((θ 0 ^ 2 + θ 1 ^ 2 : ℝ) : ℂ))) +
    (1 / 12 : ℂ) * spectralFunctional c.eta c.tau (fun θ => ((θ 0 - θ 1 : ℝ) : ℂ))

/-- Definitional unfolding of `isingSpectralQ1`. -/
theorem isingSpectralQ1_def (f₂ : ℝ) (c : StripConfig 1) :
    isingSpectralQ1 f₂ c =
      (f₂ : ℂ) *
          (Complex.I *
            ∫ η' in (0 : ℝ)..(c.eta 0),
              spectralFunctional (fun _ => η') c.tau
                (fun θ => ((θ 0 ^ 2 + θ 1 ^ 2 : ℝ) : ℂ))) +
        (1 / 12 : ℂ) * spectralFunctional c.eta c.tau (fun θ => ((θ 0 - θ 1 : ℝ) : ℂ)) := by
  rfl

/-- Exact cancellation of the extended `erf(χ)` contribution in the subtracted combination
`Lbag Q_1 Rbag - f₂ * Lbag Q_{-1} Rbag`, leaving a purely localized Gaussian derivative profile. -/
theorem isingSpectralQ1_sub_mul_isingSpectralQNeg1 (f₂ : ℝ) (c : StripConfig 1) :
    isingSpectralQ1 f₂ c - (f₂ : ℂ) * isingSpectralQNeg1 c =
      Complex.I *
        (((1 / 6 + f₂ * (1 + c.tau 0 ^ 2)) * c.chi 0 /
          (√Real.pi * kappaFactor (c.tau 0) ^ 2) *
          Real.exp (-(c.chi 0) ^ 2) : ℝ) : ℂ) := by
  rw [isingSpectralQ1_def, isingSpectralQNeg1_def,
    mul_I_intervalIntegral_spectralFunctional_sq_sum c,
    mul_I_intervalIntegral_spectralFunctional_one c,
    spectralFunctional_diff_finOne c]
  push_cast; ring

/-- Ising magnetization profile on a phase-separated strip up to and including order `R⁻¹`,
retaining the `1 / (√π * κ ^ 2)` prefactor from the spectral evaluation. -/
def isingMagOrderInvR (M f₂ : ℝ) (c : StripConfig 1) : ℝ :=
  M * TauCeti.Real.erf (c.chi 0) +
    M / (√Real.pi * kappaFactor (c.tau 0) ^ 2 * c.m * c.R) *
      (2 / 3 + 4 * f₂ * (1 + c.tau 0 ^ 2)) * c.chi 0 * Real.exp (-(c.chi 0) ^ 2)

/-- Definitional unfolding of `isingMagOrderInvR`. -/
theorem isingMagOrderInvR_def (M f₂ : ℝ) (c : StripConfig 1) :
    isingMagOrderInvR M f₂ c =
      M * TauCeti.Real.erf (c.chi 0) +
        M / (√Real.pi * kappaFactor (c.tau 0) ^ 2 * c.m * c.R) *
          (2 / 3 + 4 * f₂ * (1 + c.tau 0 ^ 2)) * c.chi 0 * Real.exp (-(c.chi 0) ^ 2) := by
  rfl

/-- Derivation of `isingMagOrderInvR` from the field-theoretic large-`R` spectral expansion
`-2 * I * M * (Lbag Q_{-1} Rbag + (2 / (m * R)) * (Lbag Q_1 Rbag - f₂ * Lbag Q_{-1} Rbag))`. -/
theorem isingMagOrderInvR_eq_spectral (M f₂ : ℝ) (c : StripConfig 1) :
    -2 * Complex.I * (M : ℂ) *
        (isingSpectralQNeg1 c +
          ((2 / (c.m * c.R) : ℝ) : ℂ) *
            (isingSpectralQ1 f₂ c - (f₂ : ℂ) * isingSpectralQNeg1 c)) =
      (isingMagOrderInvR M f₂ c : ℂ) := by
  rw [isingSpectralQ1_sub_mul_isingSpectralQNeg1, isingSpectralQNeg1_def,
    mul_I_intervalIntegral_spectralFunctional_one c, isingMagOrderInvR_def]
  let r1 : ℝ := (1 / 2) * TauCeti.Real.erf (c.chi 0)
  let r2 : ℝ := (2 / (c.m * c.R)) *
    ((1 / 6 + f₂ * (1 + c.tau 0 ^ 2)) * c.chi 0 /
      (√Real.pi * kappaFactor (c.tau 0) ^ 2) * Real.exp (-(c.chi 0) ^ 2))
  have hreal : (-2 : ℝ) * (-1) * M * (r1 + r2) =
      M * TauCeti.Real.erf (c.chi 0) +
        M / (√Real.pi * kappaFactor (c.tau 0) ^ 2 * c.m * c.R) *
          (2 / 3 + 4 * f₂ * (1 + c.tau 0 ^ 2)) * c.chi 0 * Real.exp (-(c.chi 0) ^ 2) := by
    dsimp [r1, r2]
    field_simp [c.hm.ne', c.hR.ne', Real.sqrt_ne_zero'.mpr Real.pi_pos,
      (kappaFactor_pos (c.abs_tau_lt_one 0)).ne']
    ring
  have hcomplex : -2 * Complex.I * (M : ℂ) *
      ((Complex.I / 2) * ((TauCeti.Real.erf (c.chi 0) : ℝ) : ℂ) +
        ((2 / (c.m * c.R) : ℝ) : ℂ) *
          (Complex.I *
            (((1 / 6 + f₂ * (1 + c.tau 0 ^ 2)) * c.chi 0 /
              (√Real.pi * kappaFactor (c.tau 0) ^ 2) *
              Real.exp (-(c.chi 0) ^ 2) : ℝ) : ℂ))) =
      (((-2 : ℝ) * (-1) * M * (r1 + r2) : ℝ) : ℂ) := by
    have h1 : (Complex.I / 2) * ((TauCeti.Real.erf (c.chi 0) : ℝ) : ℂ) = Complex.I * (r1 : ℂ) := by
      dsimp [r1]; simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]; ring
    have h2 : ((2 / (c.m * c.R) : ℝ) : ℂ) *
        (Complex.I *
          (((1 / 6 + f₂ * (1 + c.tau 0 ^ 2)) * c.chi 0 /
            (√Real.pi * kappaFactor (c.tau 0) ^ 2) *
            Real.exp (-(c.chi 0) ^ 2) : ℝ) : ℂ)) = Complex.I * (r2 : ℂ) := by
      dsimp [r2]; simp only [Complex.ofReal_mul]; ring
    rw [h1, h2]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    linear_combination (-2 * (M : ℂ) * ((r1 : ℂ) + (r2 : ℂ))) * Complex.I_sq
  rw [hcomplex]; exact congrArg Complex.ofReal hreal

/-- Effective `y`-dependent interface structure amplitude
`A_1(τ) = -(M / m ^ 2) * (1 / 6 + f₂ * (1 + τ ^ 2))` matching the `O(R⁻¹)` Ising profile. -/
def isingStructureAmpA1 (M m f₂ τ : ℝ) : ℝ :=
  -(M / m ^ 2) * (1 / 6 + f₂ * (1 + τ ^ 2))

/-- Definitional unfolding of `isingStructureAmpA1`. -/
theorem isingStructureAmpA1_def (M m f₂ τ : ℝ) :
    isingStructureAmpA1 M m f₂ τ = -(M / m ^ 2) * (1 / 6 + f₂ * (1 + τ ^ 2)) := by
  rfl

/-- Even parity of `isingStructureAmpA1` in the rescaled height `τ`. -/
@[simp]
theorem isingStructureAmpA1_neg (M m f₂ τ : ℝ) :
    isingStructureAmpA1 M m f₂ (-τ) = isingStructureAmpA1 M m f₂ τ := by
  simp [isingStructureAmpA1_def]

/-- Horizontal derivative of the one-point passage probability density `P_1`. -/
theorem deriv_passageProb_one (c : StripConfig 1) :
    deriv (fun t => passageProb (c.updateX 0 t)) (c.x 0) =
      -(4 * c.m * c.chi 0 / (√Real.pi * kappaFactor (c.tau 0) ^ 2 * c.R)) *
        Real.exp (-(c.chi 0) ^ 2) := by
  have hk_pos : 0 < kappaFactor (c.tau 0) := kappaFactor_pos (c.abs_tau_lt_one 0)
  have hlam_pos : 0 < corrScale c.R c.m := corrScale_pos c.hR c.hm
  have hlam_sq : corrScale c.R c.m ^ 2 = c.R / (2 * c.m) := corrScale_sq c.hR.le c.hm.le
  have hfun : (fun t : ℝ => passageProb (c.updateX 0 t)) =
      fun t : ℝ => 1 / (√Real.pi * kappaFactor (c.tau 0) * corrScale c.R c.m) *
        Real.exp (-(t / (kappaFactor (c.tau 0) * corrScale c.R c.m)) ^ 2) := by
    ext t
    rw [passageProb_one (c.updateX 0 t)]
    have hτ : (c.updateX 0 t).tau 0 = c.tau 0 := rfl
    have hχ : (c.updateX 0 t).chi 0 = t / (kappaFactor (c.tau 0) * corrScale c.R c.m) := by
      simp [StripConfig.chi_def, chiVar_def, rescaledX_def, StripConfig.tau_def, div_div, mul_comm]
    simp [hτ, hχ]
  rw [hfun]
  have hd_u : HasDerivAt (fun t : ℝ => t / (kappaFactor (c.tau 0) * corrScale c.R c.m))
      (1 / (kappaFactor (c.tau 0) * corrScale c.R c.m)) (c.x 0) := by
    simpa [one_div] using
      (hasDerivAt_id' (c.x 0)).div_const (kappaFactor (c.tau 0) * corrScale c.R c.m)
  have hd_sq : HasDerivAt (fun t : ℝ => -((t / (kappaFactor (c.tau 0) * corrScale c.R c.m)) ^ 2))
      (-(2 * (c.x 0 / (kappaFactor (c.tau 0) * corrScale c.R c.m)) *
        (1 / (kappaFactor (c.tau 0) * corrScale c.R c.m)))) (c.x 0) := by
    simpa using (hd_u.fun_pow 2).fun_neg
  rw [((hd_sq.exp).const_mul _).deriv]
  have hχ0 : c.x 0 / (kappaFactor (c.tau 0) * corrScale c.R c.m) = c.chi 0 := by
    simp [StripConfig.chi_def, chiVar_def, rescaledX_def, StripConfig.tau_def, div_div, mul_comm]
  rw [hχ0]
  field_simp [hk_pos.ne', hlam_pos.ne', c.hR.ne', c.hm.ne', Real.sqrt_ne_zero'.mpr Real.pi_pos]
  rw [hlam_sq]; field_simp [c.hm.ne']; ring

/-- Probabilistic matching at order `R⁻¹` for `n = 1`: `A_1(τ) * ∂_x P_1(x, y)` reproduces the
exact field-theoretic `O(R⁻¹)` Ising magnetization correction. -/
theorem isingStructureAmpA1_mul_deriv_passageProb (M f₂ : ℝ) (c : StripConfig 1) :
    isingStructureAmpA1 M c.m f₂ (c.tau 0) *
        deriv (fun t => passageProb (c.updateX 0 t)) (c.x 0) =
      M / (√Real.pi * kappaFactor (c.tau 0) ^ 2 * c.m * c.R) *
        (2 / 3 + 4 * f₂ * (1 + c.tau 0 ^ 2)) * c.chi 0 * Real.exp (-(c.chi 0) ^ 2) := by
  rw [isingStructureAmpA1_def, deriv_passageProb_one c]
  have hk_ne : kappaFactor (c.tau 0) ≠ 0 := (kappaFactor_pos (c.abs_tau_lt_one 0)).ne'
  field_simp [c.hm.ne', c.hR.ne', hk_ne, Real.sqrt_ne_zero'.mpr Real.pi_pos]
  ring

/-- Decomposition of `isingMagOrderInvR` into `M * stripClusterFun c + A_1(τ) * ∂_x P_1(x, y)`. -/
theorem isingMagOrderInvR_eq_prob (M f₂ : ℝ) (c : StripConfig 1) :
    isingMagOrderInvR M f₂ c =
      M * stripClusterFun c +
        isingStructureAmpA1 M c.m f₂ (c.tau 0) *
          deriv (fun t => passageProb (c.updateX 0 t)) (c.x 0) := by
  rw [isingMagOrderInvR_def, stripClusterFun_one_eq_erf c,
    isingStructureAmpA1_mul_deriv_passageProb]

end IsingMagnetization

end Papers.arxiv_2104_05073
