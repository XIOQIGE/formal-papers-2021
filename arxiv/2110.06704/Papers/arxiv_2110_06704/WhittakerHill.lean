module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Duong Ngoc Son, "An
   upper bound for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real
   hypersurfaces", arXiv:2110.06704, https://arxiv.org/abs/2110.06704, DOI:
   https://doi.org/10.1090/proc/16077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06704.ReinhardtHypersurface
public import Papers.arxiv_2110_06704.KohnLaplacian
public import Papers.arxiv_2110_06704.InceJacobiSpectrum

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Whittaker--Hill and Ince Spectral Reduction on Circular Generating Curves

Formalizes the Section 4 equality-case analysis of Dall'Ara and Son (*An upper bound for the
first positive eigenvalue of the Kohn Laplacian on Reinhardt real hypersurfaces*,
`arXiv:2110.06704v1`), proving under standard Lean axioms that every positive eigenvalue of
$B_{m,l}$ on a circular generating curve ($\kappa \equiv c > 0$) satisfies $\lambda \ge c / 2$.

## Main declarations

* `Papers.«arxiv-2110.06704».GeneratingCurve.circle_tangent_polar`: polar normal form of
  $(l q - m p, l p + m q)$ for nonzero modes $(m, l)$ on a circle.
* `Papers.«arxiv-2110.06704».whittakerHillOp`, `Papers.«arxiv-2110.06704».inceOp`,
  `Papers.«arxiv-2110.06704».whittakerHillOp_conj_exp`,
  `Papers.«arxiv-2110.06704».whittakerHillOp_of_modeSchrodinger`: Whittaker--Hill and Ince
  operators, conjugation $u(\tau) = w(\tau) e^{-a \cos \tau}$, and reduction of $B_{m,l}$ to
  `whittakerHillOp` with $E = 2 \lambda / c$.
* `Papers.«arxiv-2110.06704».sinCoeff`, `Papers.«arxiv-2110.06704».cosCoeff`,
  `Papers.«arxiv-2110.06704».constCoeff`, `Papers.«arxiv-2110.06704».sinCoeff_inceOp_eq_inceAction`,
  `Papers.«arxiv-2110.06704».cosCoeff_inceOp_eq_inceAction`,
  `Papers.«arxiv-2110.06704».constCoeff_inceOp`: Fourier parity decomposition, $\ell^2$ membership,
  completeness, integration by parts matching `inceAction a`, and $E d_0 = a d_1$.
* `Papers.«arxiv-2110.06704».inceOp_odd_to_even_coexistence` and
  `Papers.«arxiv-2110.06704».inceOp_even_to_odd_coexistence`: explicit coexistence correspondence
  between smooth $2\pi$-periodic odd and even eigenfunctions of $\mathrm{I}_a$ for $E > 0$.
* `Papers.«arxiv-2110.06704».inceOp_eigenvalue_ge_one`,
  `Papers.«arxiv-2110.06704».whittakerHill_eigenvalue_ge_one`,
  `Papers.«arxiv-2110.06704».circle_modeSchrodinger_zero_eigenvalue_ge`,
  `Papers.«arxiv-2110.06704».circle_modeSchrodinger_eigenvalue_ge`: spectral lower bounds
  $E \ge 1$ and $\lambda \ge c / 2$ for every mode $B_{m,l}$ on a circle.

## Source correspondence

`main.tex` (lines 404--447, 508):
* Polar parametrization (`411--415`) -> `circle_tangent_polar`,
  `whittakerHillOp_of_modeSchrodinger`.
* Conjugation (`416--426`) -> `whittakerHillOp`, `inceOp`, `whittakerHillOp_conj_exp`.
* Parity, Fourier IBP, coexistence (`427--446`) -> `oddPart`, `evenPart`,
  `sinCoeff_inceOp_eq_inceAction`, `cosCoeff_inceOp_eq_inceAction`, `constCoeff_inceOp`,
  `inceOp_odd_to_even_coexistence`, `inceOp_even_to_odd_coexistence`.
* Circle lower bound (`446, 508`) -> `inceOp_eigenvalue_ge_one`,
  `whittakerHill_eigenvalue_ge_one`, `circle_modeSchrodinger_eigenvalue_ge`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal Real

namespace Papers.arxiv_2110_06704

local instance instFactTwoPiPos' : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ## 1. Circle Tangent Normal Form -/

namespace GeneratingCurve

/-- On a generating curve of constant curvature `κ ≡ c`, `0 < c` and `c * γ.ell = 2π`. -/
theorem mul_ell_eq_two_pi_of_kappa_eq {γ : GeneratingCurve} {c : ℝ}
    (hκ : ∀ s, γ.kappa s = c) : 0 < c ∧ c * γ.ell = 2 * Real.pi := by
  have hc_pos : 0 < c := by rw [← hκ 0]; exact γ.kappa_pos 0
  have hint : ∫ s in (0 : ℝ)..γ.ell, γ.kappa s = c * γ.ell := by
    rw [intervalIntegral.integral_congr (fun s _ ↦ hκ s), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_comm]
  exact ⟨hc_pos, hint.symm.trans γ.integral_kappa_eq_two_pi⟩

/-- On a generating curve of constant curvature `κ ≡ c`, `γ.ell = 2π / c`. -/
theorem ell_eq_two_pi_div_of_kappa_eq {γ : GeneratingCurve} {c : ℝ}
    (hκ : ∀ s, γ.kappa s = c) : γ.ell = 2 * Real.pi / c := by
  obtain ⟨hc_pos, hmul⟩ := γ.mul_ell_eq_two_pi_of_kappa_eq hκ
  exact (eq_div_iff hc_pos.ne').mpr (by linarith)

/-- Polar normal form of `(l q - m p, l p + m q)` on a circular generating curve of constant
curvature `c > 0` for any nonzero mode `(m, l) ≠ (0, 0)`. -/
theorem circle_tangent_polar {γ : GeneratingCurve} {c : ℝ}
    (hκ : ∀ s, γ.kappa s = c) {m l : ℤ} (hml : (m, l) ≠ (0, 0)) :
    let a : ℝ := c⁻¹ * Real.sqrt ((m : ℝ) ^ 2 + (l : ℝ) ^ 2)
    0 < a ∧ ∃ φ : ℝ, ∀ s : ℝ,
      (l : ℝ) * γ.q s - (m : ℝ) * γ.p s = c * a * Real.cos (c * s + φ) ∧
      (l : ℝ) * γ.p s + (m : ℝ) * γ.q s = c * a * Real.sin (c * s + φ) := by
  have hc_pos : 0 < c := (γ.mul_ell_eq_two_pi_of_kappa_eq hκ).1
  have hml_pos : (0 : ℝ) < (m : ℝ) ^ 2 + (l : ℝ) ^ 2 := by
    by_cases hm : m = 0
    · have hl : l ≠ 0 := fun h ↦ hml (Prod.ext hm h)
      linarith [sq_pos_of_ne_zero (Int.cast_ne_zero (α := ℝ).mpr hl), sq_nonneg (m : ℝ)]
    · linarith [sq_pos_of_ne_zero (Int.cast_ne_zero (α := ℝ).mpr hm), sq_nonneg (l : ℝ)]
  let a : ℝ := c⁻¹ * Real.sqrt ((m : ℝ) ^ 2 + (l : ℝ) ^ 2)
  have ha_pos : 0 < a := mul_pos (inv_pos.mpr hc_pos) (Real.sqrt_pos.mpr hml_pos)
  refine ⟨ha_pos, ?_⟩
  let w : ℝ → ℂ := fun s ↦ (γ.p s : ℂ) - Complex.I * (γ.q s : ℂ)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (Complex.I * (c : ℂ) * w s) s := fun s ↦ by
    refine ((γ.p_differentiable s).hasDerivAt.ofReal_comp.sub
      ((γ.q_differentiable s).hasDerivAt.ofReal_comp.const_mul Complex.I)).congr_deriv ?_
    rw [γ.frenet_p_eq s, γ.frenet_q_eq s, hκ s]; dsimp only [w]; push_cast
    calc ((c : ℂ) * (γ.q s : ℂ) - Complex.I * (-(c : ℂ) * (γ.p s : ℂ)))
        = Complex.I * (c : ℂ) * (γ.p s : ℂ) - (Complex.I * Complex.I) * (c : ℂ) * (γ.q s : ℂ) := by
          rw [Complex.I_mul_I]; ring
      _ = Complex.I * (c : ℂ) * ((γ.p s : ℂ) - Complex.I * (γ.q s : ℂ)) := by ring
  have hw_exp : ∀ s : ℝ, w s = w 0 * Complex.exp (Complex.I * (c : ℂ) * (s : ℂ)) := fun s ↦ by
    let g : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ)) * w t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -Complex.I * (c : ℂ) * (r : ℂ))
          (-Complex.I * (c : ℂ)) t := by
        simpa using (hasDerivAt_id' t).ofReal_comp.const_mul (-Complex.I * (c : ℂ))
      exact (hlin.cexp.mul (hw_deriv t)).congr_deriv (by ring)
    have hmul := congrArg (Complex.exp (Complex.I * (c : ℂ) * (s : ℂ)) * ·)
      (is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
        (fun t ↦ (hg_deriv t).deriv) s 0)
    simp only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hmul
    rw [← mul_assoc, ← Complex.exp_add, show Complex.I * (c : ℂ) * (s : ℂ) +
        -Complex.I * (c : ℂ) * (s : ℂ) = 0 by ring, Complex.exp_zero, one_mul] at hmul
    rw [hmul, mul_comm]
  let coeff : ℂ := Complex.I * ((l : ℂ) + Complex.I * (m : ℂ))
  have hcw : ∀ t : ℝ, coeff * w t = (((l : ℝ) * γ.q t - (m : ℝ) * γ.p t : ℝ) : ℂ) +
      Complex.I * (((l : ℝ) * γ.p t + (m : ℝ) * γ.q t : ℝ) : ℂ) := fun t ↦ by
    dsimp only [coeff, w]; apply Complex.ext <;> simp <;> ring
  let z0 : ℂ := coeff * w 0
  have hz0_norm_sq : ‖z0‖ ^ 2 = (c * a) ^ 2 := by
    have hsq : ‖z0‖ ^ 2 = ((l : ℝ) * γ.q 0 - (m : ℝ) * γ.p 0) ^ 2 +
        ((l : ℝ) * γ.p 0 + (m : ℝ) * γ.q 0) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, show z0 = _ from hcw 0]; simp [sq]
    have hca : c * a = Real.sqrt ((m : ℝ) ^ 2 + (l : ℝ) ^ 2) := by
      dsimp only [a]; rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    rw [hsq, show ((l : ℝ) * γ.q 0 - (m : ℝ) * γ.p 0) ^ 2 +
        ((l : ℝ) * γ.p 0 + (m : ℝ) * γ.q 0) ^ 2 =
        ((m : ℝ) ^ 2 + (l : ℝ) ^ 2) * (γ.p 0 ^ 2 + γ.q 0 ^ 2) by ring,
      γ.unitSpeed_pq 0, mul_one, hca, Real.sq_sqrt hml_pos.le]
  have hz0_norm : ‖z0‖ = c * a :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_pos hc_pos ha_pos).le).mp hz0_norm_sq
  let φ : ℝ := Complex.arg z0
  have hz0_polar : z0 = ((c * a : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I z0
    rw [hz0_norm, mul_comm (φ : ℂ) Complex.I] at h; exact h.symm
  refine ⟨φ, fun s ↦ ?_⟩
  have hzs : coeff * w s = ((c * a : ℝ) : ℂ) * Complex.exp (((c * s + φ : ℝ) : ℂ) * Complex.I) := by
    calc coeff * w s = z0 * Complex.exp (Complex.I * (c : ℂ) * (s : ℂ)) := by
          dsimp only [z0]; rw [hw_exp s]; ring
      _ = ((c * a : ℝ) : ℂ) * Complex.exp (((c * s + φ : ℝ) : ℂ) * Complex.I) := by
          rw [hz0_polar, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hzs_rhs : ((c * a : ℝ) : ℂ) * Complex.exp (((c * s + φ : ℝ) : ℂ) * Complex.I) =
      ((c * a * Real.cos (c * s + φ) : ℝ) : ℂ) +
        Complex.I * ((c * a * Real.sin (c * s + φ) : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have heq := (hcw s).symm.trans (hzs.trans hzs_rhs)
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, zero_add, one_mul, add_zero] at hre him
  exact ⟨hre, him⟩

end GeneratingCurve

/-! ## 2. Whittaker--Hill and Ince Operators -/

/-- The Whittaker--Hill operator `\mathrm{WH}_a u(τ) = -u''(τ) + (a² sin²(τ) + a cos(τ)) u(τ)`. -/
def whittakerHillOp (a : ℝ) (u : ℝ → ℂ) (τ : ℝ) : ℂ :=
  -deriv (deriv u) τ + ((a ^ 2 * Real.sin τ ^ 2 + a * Real.cos τ : ℝ) : ℂ) * u τ

theorem whittakerHillOp_def (a : ℝ) (u : ℝ → ℂ) (τ : ℝ) : whittakerHillOp a u τ =
    -deriv (deriv u) τ + ((a ^ 2 * Real.sin τ ^ 2 + a * Real.cos τ : ℝ) : ℂ) * u τ := rfl

/-- The Ince operator `\mathrm{I}_a w(τ) = -w''(τ) - 2a sin(τ) w'(τ)`. -/
def inceOp (a : ℝ) (w : ℝ → ℂ) (τ : ℝ) : ℂ :=
  -deriv (deriv w) τ - (2 * a * Real.sin τ : ℂ) * deriv w τ

theorem inceOp_def (a : ℝ) (w : ℝ → ℂ) (τ : ℝ) :
    inceOp a w τ = -deriv (deriv w) τ - (2 * a * Real.sin τ : ℂ) * deriv w τ := rfl

private lemma contDiff_exp_real_cos {n : WithTop ℕ∞} (a : ℝ) :
    ContDiff ℝ n (fun τ : ℝ ↦ Complex.exp ((a * Real.cos τ : ℝ) : ℂ)) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_cos.of_le le_top))).cexp

private lemma hasDerivAt_exp_neg_cos (a τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-(a * Real.cos t : ℝ)))
      ((a * Real.sin τ : ℂ) * Complex.exp (-(a * Real.cos τ : ℝ))) τ := by
  have hr : HasDerivAt (fun t : ℝ ↦ -(a * Real.cos t)) (a * Real.sin τ) τ := by
    convert ((Real.hasDerivAt_cos τ).const_mul a).neg using 1; ring
  have hcos : HasDerivAt (fun t : ℝ ↦ (-(a * Real.cos t : ℝ) : ℂ)) (a * Real.sin τ : ℂ) τ := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_mul] using hr.ofReal_comp
  simpa [mul_comm] using hcos.cexp
private lemma hasDerivAt_mul_sin_exp_neg_cos (a τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a * Real.sin t : ℂ) * Complex.exp (-(a * Real.cos t : ℝ)))
      (((a * Real.cos τ + a ^ 2 * Real.sin τ ^ 2 : ℝ) : ℂ) * Complex.exp (-(a * Real.cos τ : ℝ)))
      τ := by
  have hsin : HasDerivAt (fun t : ℝ ↦ (a * Real.sin t : ℂ)) (a * Real.cos τ : ℂ) τ := by
    simpa only [Complex.ofReal_mul] using ((Real.hasDerivAt_sin τ).const_mul a).ofReal_comp
  refine (hsin.mul (hasDerivAt_exp_neg_cos a τ)).congr_deriv ?_
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]; ring

/-- Conjugation relating `\mathrm{WH}_a` and `\mathrm{I}_a`: for `C²` `u` and
`w(τ) = u(τ) exp(a cos τ)`, `w` is `C²` and
`\mathrm{WH}_a u(τ) = exp(-a cos τ) \mathrm{I}_a w(τ)`. -/
theorem whittakerHillOp_conj_exp (a : ℝ) (u : ℝ → ℂ) (hu : ContDiff ℝ 2 u) :
    let w : ℝ → ℂ := fun τ ↦ u τ * Complex.exp ((a * Real.cos τ : ℝ) : ℂ)
    ContDiff ℝ 2 w ∧
      ∀ τ : ℝ, whittakerHillOp a u τ = Complex.exp (-(a * Real.cos τ : ℝ)) * inceOp a w τ := by
  let w : ℝ → ℂ := fun τ ↦ u τ * Complex.exp ((a * Real.cos τ : ℝ) : ℂ)
  have hw_cd : ContDiff ℝ 2 w := hu.mul (contDiff_exp_real_cos a)
  refine ⟨hw_cd, fun τ ↦ ?_⟩
  have hu_eq : u = fun t ↦ w t * Complex.exp (-(a * Real.cos t : ℝ)) := funext fun t ↦ by
    dsimp only [w]; rw [mul_assoc, ← Complex.exp_add]; simp
  have hw_diff1 := hw_cd.differentiable (by norm_num)
  have hw_diff2 := hw_cd.deriv'.differentiable one_ne_zero
  have hdu_fun : deriv u = fun t ↦
      (deriv w t + (a * Real.sin t : ℂ) * w t) * Complex.exp (-(a * Real.cos t : ℝ)) := by
    ext t
    have hd : HasDerivAt (fun r : ℝ ↦ w r * Complex.exp (-(a * Real.cos r : ℝ)))
        ((deriv w t + (a * Real.sin t : ℂ) * w t) * Complex.exp (-(a * Real.cos t : ℝ))) t :=
      ((hw_diff1 t).hasDerivAt.fun_mul (hasDerivAt_exp_neg_cos a t)).congr_deriv (by ring)
    rw [hu_eq, hd.deriv]
  have hd2u : deriv (deriv u) τ =
      (deriv (deriv w) τ + (2 * a * Real.sin τ : ℂ) * deriv w τ +
        ((a ^ 2 * Real.sin τ ^ 2 + a * Real.cos τ : ℝ) : ℂ) * w τ) *
        Complex.exp (-(a * Real.cos τ : ℝ)) := by
    have hd1 : HasDerivAt (fun t ↦ deriv w t * Complex.exp (-(a * Real.cos t : ℝ)))
        ((deriv (deriv w) τ + (a * Real.sin τ : ℂ) * deriv w τ) *
          Complex.exp (-(a * Real.cos τ : ℝ))) τ :=
      ((hw_diff2 τ).hasDerivAt.fun_mul (hasDerivAt_exp_neg_cos a τ)).congr_deriv (by ring)
    have hd2 := (hw_diff1 τ).hasDerivAt.fun_mul (hasDerivAt_mul_sin_exp_neg_cos a τ)
    have hfun : (fun t ↦ (deriv w t + (a * Real.sin t : ℂ) * w t) *
        Complex.exp (-(a * Real.cos t : ℝ))) =
        fun t ↦ deriv w t * Complex.exp (-(a * Real.cos t : ℝ)) +
          w t * ((a * Real.sin t : ℂ) * Complex.exp (-(a * Real.cos t : ℝ))) :=
      funext fun t ↦ by ring
    have hsum : HasDerivAt (fun t ↦ deriv w t * Complex.exp (-(a * Real.cos t : ℝ)) +
          w t * ((a * Real.sin t : ℂ) * Complex.exp (-(a * Real.cos t : ℝ))))
        ((deriv (deriv w) τ + (2 * a * Real.sin τ : ℂ) * deriv w τ +
          ((a ^ 2 * Real.sin τ ^ 2 + a * Real.cos τ : ℝ) : ℂ) * w τ) *
          Complex.exp (-(a * Real.cos τ : ℝ))) τ :=
      (hd1.fun_add hd2).congr_deriv (by
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]; ring)
    rw [hdu_fun, hfun, hsum.deriv]
  rw [whittakerHillOp, inceOp, hd2u, show u τ = w τ * Complex.exp (-(a * Real.cos τ : ℝ)) from
    congrFun hu_eq τ]; ring

/-- Equivalence of eigenvalue equations under the Whittaker--Hill / Ince conjugation. -/
theorem whittakerHillOp_eq_iff_inceOp_eq (a : ℝ) (u : ℝ → ℂ) (hu : ContDiff ℝ 2 u) (E : ℂ)
    (τ : ℝ) : whittakerHillOp a u τ = E * u τ ↔
      inceOp a (fun t ↦ u t * Complex.exp ((a * Real.cos t : ℝ) : ℂ)) τ =
        E * (u τ * Complex.exp ((a * Real.cos τ : ℝ) : ℂ)) := by
  have hconj := (whittakerHillOp_conj_exp a u hu).2 τ
  have hu_eq : u τ =
      (u τ * Complex.exp ((a * Real.cos τ : ℝ) : ℂ)) * Complex.exp (-(a * Real.cos τ : ℝ)) := by
    rw [mul_assoc, ← Complex.exp_add]; simp
  rw [hconj]; nth_rw 1 [hu_eq]
  have hne : Complex.exp (-(a * Real.cos τ : ℝ)) ≠ 0 := Complex.exp_ne_zero _
  exact ⟨fun h ↦ mul_left_cancel₀ hne (by linear_combination h),
    fun h ↦ by linear_combination Complex.exp (-(a * Real.cos τ : ℝ)) * h⟩

/-- Reduction of the 1D mode Schr\"odinger eigenvalue equation `B_{m,l} v = λ v` on a circle of
constant curvature `c > 0` to `WH_a u = (2λ / c) u` with `u(τ) = v((τ - φ) / c)`. -/
theorem whittakerHillOp_of_modeSchrodinger {γ : GeneratingCurve} {c : ℝ}
    (hκ : ∀ s, γ.kappa s = c) {m l : ℤ} {a φ : ℝ}
    (hφ : ∀ s : ℝ,
      (l : ℝ) * γ.q s - (m : ℝ) * γ.p s = c * a * Real.cos (c * s + φ) ∧
      (l : ℝ) * γ.p s + (m : ℝ) * γ.q s = c * a * Real.sin (c * s + φ))
    {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v) (hv_per : Function.Periodic v γ.ell) {lam : ℝ}
    (h_eig : ∀ s : ℝ, ((2 * c)⁻¹ : ℂ) * (-deriv (deriv v) s +
      (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s) ^ 2 +
        c * ((l : ℝ) * γ.q s - (m : ℝ) * γ.p s) : ℝ) * v s) = (lam : ℂ) * v s) :
    let u : ℝ → ℂ := fun τ ↦ v ((τ - φ) / c)
    ContDiff ℝ 2 u ∧ Function.Periodic u (2 * Real.pi) ∧
      ∀ τ : ℝ, whittakerHillOp a u τ = ((2 * lam / c : ℝ) : ℂ) * u τ := by
  obtain ⟨hc_pos, hcell⟩ := γ.mul_ell_eq_two_pi_of_kappa_eq hκ
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_neC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
  let u : ℝ → ℂ := fun τ ↦ v ((τ - φ) / c)
  have hu_cd : ContDiff ℝ 2 u :=
    hv.comp (((contDiff_id.sub contDiff_const).div_const c).of_le le_top)
  have hu_per : Function.Periodic u (2 * Real.pi) := fun τ ↦ by
    dsimp only [u]; rw [show (τ + 2 * Real.pi - φ) / c = (τ - φ) / c + γ.ell from by
      rw [← hcell]; field_simp [hc_ne]; ring, hv_per]
  refine ⟨hu_cd, hu_per, fun τ ↦ ?_⟩
  have hlin : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ (r - φ) / c) c⁻¹ t := fun t ↦ by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' t).sub_const φ).mul_const c⁻¹
  have hdu_fun : deriv u = fun t ↦ (c⁻¹ : ℂ) * deriv v ((t - φ) / c) := funext fun t ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ v ((r - φ) / c)) (c⁻¹ • deriv v ((t - φ) / c)) t :=
      (hv.differentiable (by norm_num) ((t - φ) / c)).hasDerivAt.scomp t (hlin t)
    rw [hd.deriv, Complex.real_smul, Complex.ofReal_inv]
  have hd2u : deriv (deriv u) τ = (c⁻¹ : ℂ) ^ 2 * deriv (deriv v) ((τ - φ) / c) := by
    have hdv : HasDerivAt ((deriv v) ∘ fun r : ℝ ↦ (r - φ) / c)
        (c⁻¹ • deriv (deriv v) ((τ - φ) / c)) τ :=
      (hv.differentiable_deriv_two ((τ - φ) / c)).hasDerivAt.scomp τ (hlin τ)
    have hd := hdv.const_mul (c⁻¹ : ℂ)
    change HasDerivAt (fun r : ℝ ↦ (c⁻¹ : ℂ) * deriv v ((r - φ) / c)) _ τ at hd
    rw [hdu_fun, hd.deriv, Complex.real_smul, Complex.ofReal_inv]; ring
  let s : ℝ := (τ - φ) / c
  have hcs : c * s + φ = τ := by dsimp only [s]; field_simp [hc_ne]; ring
  have hpot : (a ^ 2 * Real.sin τ ^ 2 + a * Real.cos τ : ℝ) =
      c⁻¹ ^ 2 * (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s) ^ 2 +
        c * ((l : ℝ) * γ.q s - (m : ℝ) * γ.p s)) := by
    obtain ⟨hcos, hsin⟩ := hφ s; rw [hcs] at hcos hsin; rw [hcos, hsin]; field_simp [hc_ne]
  have heig_s := congrArg ((2 * (c⁻¹ : ℂ)) * ·) (h_eig s)
  have hLHS : 2 * (c⁻¹ : ℂ) * (((2 * c)⁻¹ : ℂ) * (-deriv (deriv v) s +
      ((((l : ℝ) * γ.p s + (m : ℝ) * γ.q s) ^ 2 +
        c * ((l : ℝ) * γ.q s - (m : ℝ) * γ.p s) : ℝ) : ℂ) * v s)) =
      (c⁻¹ : ℂ) ^ 2 * (-deriv (deriv v) s +
      ((((l : ℝ) * γ.p s + (m : ℝ) * γ.q s) ^ 2 +
        c * ((l : ℝ) * γ.q s - (m : ℝ) * γ.p s) : ℝ) : ℂ) * v s) := by field_simp [hc_neC]
  have hRHS : 2 * (c⁻¹ : ℂ) * ((lam : ℂ) * v s) = ((2 * lam / c : ℝ) : ℂ) * u τ := by
    dsimp only [u, s]; push_cast; ring
  rw [hLHS, hRHS] at heig_s; dsimp only [u, s] at heig_s ⊢; rw [whittakerHillOp, hd2u, hpot]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv] at heig_s ⊢
  linear_combination heig_s

/-! ## 3. ODE Smoothness Bootstrap and Parity Reduction -/

/-- Any `C²` solution of `u'' = q * u` with `C^∞` coefficient `q` is `C^∞`. -/
theorem contDiff_infty_of_deriv_deriv_eq_mul {u q : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (hq : ContDiff ℝ ∞ q) (heq : ∀ x : ℝ, deriv (deriv u) x = q x * u x) :
    ContDiff ℝ ∞ u := by
  have hnat : ∀ n : ℕ, ContDiff ℝ (n + 2 : ℕ) u := fun n ↦ by
    induction n with
    | zero => simpa using hu
    | succ n ih =>
      have hprod : ContDiff ℝ (n + 1 : ℕ) (deriv (deriv u)) := by
        rw [show deriv (deriv u) = fun x ↦ q x * u x from funext heq]
        exact (hq.of_le (by exact_mod_cast le_top)).mul
          (ih.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2)))
      have hd1 : ContDiff ℝ (n + 2 : ℕ) (deriv u) := by
        rw [show ((n + 2 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
          contDiff_succ_iff_deriv]
        exact ⟨hu.differentiable_deriv_two, fun h ↦ by simp at h, hprod⟩
      rw [show ((n + 1 + 2 : ℕ) : WithTop ℕ∞) = ((n + 2 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      exact ⟨ih.differentiable (by simp), fun h ↦ by simp at h, hd1⟩
  rw [contDiff_infty]
  exact fun m ↦ (hnat m).of_le (by exact_mod_cast (by omega : m ≤ m + 2))

/-- A `C²` solution of `WH_a u = E u` is automatically `C^∞`. -/
theorem whittakerHill_contDiff_infty {a E : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ 2 u)
    (heig : ∀ τ : ℝ, whittakerHillOp a u τ = (E : ℂ) * u τ) : ContDiff ℝ ∞ u := by
  let q : ℝ → ℂ := fun τ ↦ ((a ^ 2 * Real.sin τ ^ 2 + a * Real.cos τ - E : ℝ) : ℂ)
  have hq : ContDiff ℝ ∞ q := (Complex.ofRealCLM.contDiff.comp
    (((contDiff_const.mul (Real.contDiff_sin.pow 2)).add
      (contDiff_const.mul Real.contDiff_cos)).sub contDiff_const)).of_le le_top
  refine contDiff_infty_of_deriv_deriv_eq_mul hu hq fun τ ↦ ?_
  have h := heig τ; rw [whittakerHillOp] at h; dsimp only [q]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] at h ⊢
  linear_combination -h

private lemma modeSchrodinger_apply_eq (γ : GeneratingCurve) (m l : ℤ) (v : ℝ → ℂ) (s : ℝ) :
    modeSchrodinger γ m l v s = ((2 * γ.kappa s)⁻¹ : ℂ) * (-deriv (deriv v) s +
      ((((l : ℝ) * γ.p s + (m : ℝ) * γ.q s) ^ 2 +
        γ.kappa s * ((l : ℝ) * γ.q s - (m : ℝ) * γ.p s) : ℝ) : ℂ) * v s) := rfl

/-- A `C²` solution of `B_{m,l} v = λ v` is automatically `C^∞`. -/
theorem modeSchrodinger_contDiff_infty {γ : GeneratingCurve} {m l : ℤ} {lam : ℝ} {v : ℝ → ℂ}
    (hv : ContDiff ℝ 2 v) (heig : ∀ s : ℝ, modeSchrodinger γ m l v s = (lam : ℂ) * v s) :
    ContDiff ℝ ∞ v := by
  let q : ℝ → ℂ := fun s ↦ ((potentialML γ m l s - 2 * γ.kappa s * lam : ℝ) : ℂ)
  have hpot : ContDiff ℝ ∞ (potentialML γ m l) :=
    (((contDiff_const.mul γ.p_contDiff).add (contDiff_const.mul γ.q_contDiff)).pow 2).add
      (γ.kappa_contDiff.mul ((contDiff_const.mul γ.q_contDiff).sub
        (contDiff_const.mul γ.p_contDiff)))
  have hq : ContDiff ℝ ∞ q := Complex.ofRealCLM.contDiff.comp
    (hpot.sub ((contDiff_const.mul γ.kappa_contDiff).mul contDiff_const))
  refine contDiff_infty_of_deriv_deriv_eq_mul hv hq fun s ↦ ?_
  have h := congrArg ((2 * (γ.kappa s : ℂ)) * ·) (heig s)
  have hms : modeSchrodinger γ m l v s =
      ((2 * γ.kappa s)⁻¹ : ℂ) * (-deriv (deriv v) s + (potentialML γ m l s : ℂ) * v s) := rfl
  rw [hms, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr (γ.kappa_ne_zero s))), one_mul] at h
  dsimp only [q]; simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -h

/-- Odd part `w_odd(τ) = (w(τ) - w(-τ)) / 2`. -/
def oddPart (w : ℝ → ℂ) (τ : ℝ) : ℂ := (w τ - w (-τ)) / 2

/-- Even part `w_even(τ) = (w(τ) + w(-τ)) / 2`. -/
def evenPart (w : ℝ → ℂ) (τ : ℝ) : ℂ := (w τ + w (-τ)) / 2

@[simp] theorem oddPart_add_evenPart (w : ℝ → ℂ) (τ : ℝ) : oddPart w τ + evenPart w τ = w τ := by
  simp only [oddPart, evenPart]; ring
theorem oddPart_neg (w : ℝ → ℂ) (τ : ℝ) : oddPart w (-τ) = -oddPart w τ := by
  simp only [oddPart, neg_neg]; ring
theorem evenPart_neg (w : ℝ → ℂ) (τ : ℝ) : evenPart w (-τ) = evenPart w τ := by
  simp only [evenPart, neg_neg]; ring
theorem oddPart_contDiff {w : ℝ → ℂ} {n : WithTop ℕ∞} (hw : ContDiff ℝ n w) :
    ContDiff ℝ n (oddPart w) := (hw.sub (hw.comp contDiff_neg)).div_const 2
theorem evenPart_contDiff {w : ℝ → ℂ} {n : WithTop ℕ∞} (hw : ContDiff ℝ n w) :
    ContDiff ℝ n (evenPart w) := (hw.add (hw.comp contDiff_neg)).div_const 2

private lemma periodic_comp_neg_add {w : ℝ → ℂ} {T : ℝ} (hw : Function.Periodic w T) (τ : ℝ) :
    w (-(τ + T)) = w (-τ) := by
  have h := (hw (-(τ + T))).symm; rwa [show -(τ + T) + T = -τ by ring] at h

theorem oddPart_periodic {w : ℝ → ℂ} {T : ℝ} (hw : Function.Periodic w T) :
    Function.Periodic (oddPart w) T := fun τ ↦ by
  simp only [oddPart, hw τ, periodic_comp_neg_add hw]

theorem evenPart_periodic {w : ℝ → ℂ} {T : ℝ} (hw : Function.Periodic w T) :
    Function.Periodic (evenPart w) T := fun τ ↦ by
  simp only [evenPart, hw τ, periodic_comp_neg_add hw]

/-- Reflection invariance of `\mathrm{I}_a`: `\mathrm{I}_a (w ∘ (- ·))(τ) = \mathrm{I}_a w(-τ)`. -/
theorem inceOp_comp_neg (a : ℝ) {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) (τ : ℝ) :
    inceOp a (fun t ↦ w (-t)) τ = inceOp a w (-τ) := by
  have hd1_fun : deriv (fun t : ℝ ↦ w (-t)) = fun t ↦ -deriv w (-t) := funext fun t ↦ by
    simpa [Function.comp_def, smul_eq_mul] using
      (((hw.differentiable (by norm_num) (-t)).hasDerivAt).scomp t (hasDerivAt_neg t)).deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ w (-t))) τ = deriv (deriv w) (-τ) := by
    rw [hd1_fun]; simpa [Function.comp_def, smul_eq_mul] using
      (((hw.deriv'.differentiable one_ne_zero (-τ)).hasDerivAt.scomp τ
        (hasDerivAt_neg τ)).neg).deriv
  rw [inceOp, inceOp, hd2, hd1_fun, Real.sin_neg]; simp only [Complex.ofReal_neg]; ring

private lemma inceOp_linear (a : ℝ) {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (c₁ c₂ : ℂ) (τ : ℝ) :
    inceOp a (fun t ↦ c₁ * f t + c₂ * g t) τ = c₁ * inceOp a f τ + c₂ * inceOp a g τ := by
  have hd1 : deriv (fun t ↦ c₁ * f t + c₂ * g t) = fun t ↦ c₁ * deriv f t + c₂ * deriv g t :=
    funext fun t ↦ (((hf.differentiable (by norm_num) t).hasDerivAt.const_mul c₁).add
      ((hg.differentiable (by norm_num) t).hasDerivAt.const_mul c₂)).deriv
  have hd2 : deriv (deriv (fun t ↦ c₁ * f t + c₂ * g t)) τ =
      c₁ * deriv (deriv f) τ + c₂ * deriv (deriv g) τ := by
    rw [hd1]
    exact (((hf.deriv'.differentiable one_ne_zero τ).hasDerivAt.const_mul c₁).add
      ((hg.deriv'.differentiable one_ne_zero τ).hasDerivAt.const_mul c₂)).deriv
  rw [inceOp, hd2, hd1, inceOp, inceOp]; ring

/-- The Ince operator preserves oddness on `C²` functions. -/
theorem inceOp_oddPart (a : ℝ) {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) {E : ℂ}
    (heig : ∀ τ : ℝ, inceOp a w τ = E * w τ) (τ : ℝ) :
    inceOp a (oddPart w) τ = E * oddPart w τ := by
  have hr : ContDiff ℝ 2 (fun t ↦ w (-t)) := hw.comp contDiff_neg
  have hfun : oddPart w = fun t ↦ (1 / 2 : ℂ) * w t + (-1 / 2 : ℂ) * w (-t) :=
    funext fun t ↦ by simp [oddPart]; ring
  rw [hfun, inceOp_linear a hw hr (1 / 2) (-1 / 2) τ, inceOp_comp_neg a hw τ, heig τ, heig (-τ)]
  ring

/-- The Ince operator preserves evenness on `C²` functions. -/
theorem inceOp_evenPart (a : ℝ) {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w) {E : ℂ}
    (heig : ∀ τ : ℝ, inceOp a w τ = E * w τ) (τ : ℝ) :
    inceOp a (evenPart w) τ = E * evenPart w τ := by
  have hr : ContDiff ℝ 2 (fun t ↦ w (-t)) := hw.comp contDiff_neg
  have hfun : evenPart w = fun t ↦ (1 / 2 : ℂ) * w t + (1 / 2 : ℂ) * w (-t) :=
    funext fun t ↦ by simp [evenPart]; ring
  rw [hfun, inceOp_linear a hw hr (1 / 2) (1 / 2) τ, inceOp_comp_neg a hw τ, heig τ, heig (-τ)]
  ring

/-! ## 4. Fourier Sine/Cosine Coefficients and `inceAction` Coincidence -/

/-- The `k`-th Fourier sine coefficient `(π)⁻¹ ∫₀^{2π} f(τ) sin(kτ) dτ`. -/
def sinCoeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.sin ((k : ℝ) * τ) : ℂ)

/-- The `k`-th Fourier cosine coefficient `(π)⁻¹ ∫₀^{2π} f(τ) cos(kτ) dτ`. -/
def cosCoeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.cos ((k : ℝ) * τ) : ℂ)

/-- The zero-frequency mean `(2π)⁻¹ ∫₀^{2π} f(τ) dτ`. -/
def constCoeff (f : ℝ → ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..2 * Real.pi, f τ

theorem sinCoeff_def (f : ℝ → ℂ) (k : ℕ) : sinCoeff f k =
    (Real.pi : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.sin ((k : ℝ) * τ) : ℂ) := rfl

theorem cosCoeff_def (f : ℝ → ℂ) (k : ℕ) : cosCoeff f k =
    (Real.pi : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.cos ((k : ℝ) * τ) : ℂ) := rfl

theorem constCoeff_def (f : ℝ → ℂ) :
    constCoeff f = (2 * Real.pi : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..2 * Real.pi, f τ := rfl

private lemma fourier_two_pi_eq_cos_add_I_sin (n : ℤ) (τ : ℝ) :
    fourier (T := 2 * Real.pi) n (τ : AddCircle (2 * Real.pi)) =
      (Real.cos ((n : ℝ) * τ) : ℂ) + Complex.I * (Real.sin ((n : ℝ) * τ) : ℂ) := by
  rw [fourier_coe_apply]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (τ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      (((n : ℝ) * τ : ℝ) : ℂ) * Complex.I by push_cast; field_simp [hpi],
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma fourierCoeff_lift_zero {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi)) :
    fourierCoeff hper.lift 0 = constCoeff f := by
  rw [fourierCoeff_eq_intervalIntegral _ 0 0, zero_add, constCoeff]
  simp only [neg_zero, fourier_zero, smul_eq_mul, one_mul, Function.Periodic.lift_coe,
    one_div, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]

private lemma fourierCoeff_lift_natCast_pm {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (k : ℕ) :
    fourierCoeff hper.lift (k : ℤ) = (1 / 2 : ℂ) * cosCoeff f k - (Complex.I / 2) * sinCoeff f k ∧
      fourierCoeff hper.lift (-(k : ℤ)) =
        (1 / 2 : ℂ) * cosCoeff f k + (Complex.I / 2) * sinCoeff f k := by
  have hi1 : IntervalIntegrable (fun τ ↦ f τ * (Real.cos ((k : ℝ) * τ) : ℂ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun τ ↦ f τ * (Real.sin ((k : ℝ) * τ) : ℂ))
      volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  constructor
  · rw [fourierCoeff_eq_intervalIntegral _ (k : ℤ) 0, zero_add, one_div, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (fun τ : ℝ ↦ fourier (T := 2 * Real.pi) (-(k : ℤ)) (τ : AddCircle (2 * Real.pi)) •
        hper.lift (τ : AddCircle (2 * Real.pi))) = fun τ ↦ f τ * (Real.cos ((k : ℝ) * τ) : ℂ) -
          Complex.I * (f τ * (Real.sin ((k : ℝ) * τ) : ℂ)) from funext fun τ ↦ by
        rw [smul_eq_mul, Function.Periodic.lift_coe, fourier_two_pi_eq_cos_add_I_sin]
        simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, Real.sin_neg,
          Complex.ofReal_neg]; ring,
      intervalIntegral.integral_sub hi1 (hi2.const_mul Complex.I),
      intervalIntegral.integral_const_mul, cosCoeff, sinCoeff]; ring
  · rw [fourierCoeff_eq_intervalIntegral _ (-(k : ℤ)) 0, zero_add, one_div, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (fun τ : ℝ ↦ fourier (T := 2 * Real.pi) (-(-(k : ℤ))) (τ : AddCircle (2 * Real.pi)) •
        hper.lift (τ : AddCircle (2 * Real.pi))) = fun τ ↦ f τ * (Real.cos ((k : ℝ) * τ) : ℂ) +
          Complex.I * (f τ * (Real.sin ((k : ℝ) * τ) : ℂ)) from funext fun τ ↦ by
        rw [neg_neg, smul_eq_mul, Function.Periodic.lift_coe, fourier_two_pi_eq_cos_add_I_sin]
        simp only [Int.cast_natCast]; ring,
      intervalIntegral.integral_add hi1 (hi2.const_mul Complex.I),
      intervalIntegral.integral_const_mul, cosCoeff, sinCoeff]; ring

theorem cosCoeff_eq_fourierCoeff_add {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (k : ℕ) :
    cosCoeff f k = fourierCoeff hper.lift (k : ℤ) + fourierCoeff hper.lift (-(k : ℤ)) := by
  obtain ⟨h1, h2⟩ := fourierCoeff_lift_natCast_pm hf_cont hper k; rw [h1, h2]; ring

theorem sinCoeff_eq_I_mul_fourierCoeff_sub {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (k : ℕ) : sinCoeff f k =
      Complex.I * (fourierCoeff hper.lift (k : ℤ) - fourierCoeff hper.lift (-(k : ℤ))) := by
  obtain ⟨h1, h2⟩ := fourierCoeff_lift_natCast_pm hf_cont hper k
  rw [h1, h2]; ring_nf; rw [Complex.I_sq]; ring

/-- Polynomial decay of `sinCoeff f (n + 1)` and `cosCoeff f (n + 1)` for smooth periodic `f`. -/
theorem exists_pow_mul_norm_fourierTrig_le {f : ℝ → ℂ} {m : ℕ} (hf : ContDiff ℝ m f)
    (hper : Function.Periodic f (2 * Real.pi)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((n + 1 : ℝ) ^ m * ‖sinCoeff f (n + 1)‖ ≤ C ∧
        (n + 1 : ℝ) ^ m * ‖cosCoeff f (n + 1)‖ ≤ C) := by
  have hf_lift : ContDiff ℝ m fun x : ℝ ↦ hper.lift (x : AddCircle (2 * Real.pi)) := by
    simpa only [Function.Periodic.lift_coe] using hf
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le (T := 2 * Real.pi) hf_lift
  refine ⟨2 * C₀, mul_nonneg two_pos.le (le_trans (by positivity) (hC₀ 0)), fun n ↦ ?_⟩
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hC1 : (n + 1 : ℝ) ^ m * ‖fourierCoeff hper.lift ((n + 1 : ℕ) : ℤ)‖ ≤ C₀ := by
    simpa [abs_of_pos hpos] using hC₀ ((n : ℤ) + 1)
  have hC2 : (n + 1 : ℝ) ^ m * ‖fourierCoeff hper.lift (-((n + 1 : ℕ) : ℤ))‖ ≤ C₀ := by
    have h := hC₀ (-((n + 1 : ℕ) : ℤ))
    rwa [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.cast_add, Nat.cast_one,
      abs_of_pos hpos] at h
  have hsin_norm : ‖sinCoeff f (n + 1)‖ ≤ ‖fourierCoeff hper.lift ((n + 1 : ℕ) : ℤ)‖ +
      ‖fourierCoeff hper.lift (-((n + 1 : ℕ) : ℤ))‖ := by
    rw [sinCoeff_eq_I_mul_fourierCoeff_sub hf.continuous hper (n + 1), norm_mul,
      Complex.norm_I, one_mul]
    exact norm_sub_le _ _
  have hcos_norm : ‖cosCoeff f (n + 1)‖ ≤ ‖fourierCoeff hper.lift ((n + 1 : ℕ) : ℤ)‖ +
      ‖fourierCoeff hper.lift (-((n + 1 : ℕ) : ℤ))‖ := by
    rw [cosCoeff_eq_fourierCoeff_add hf.continuous hper (n + 1)]; exact norm_add_le _ _
  have hsum : (n + 1 : ℝ) ^ m * (‖fourierCoeff hper.lift ((n + 1 : ℕ) : ℤ)‖ +
      ‖fourierCoeff hper.lift (-((n + 1 : ℕ) : ℤ))‖) ≤ 2 * C₀ := by rw [mul_add]; linarith
  exact ⟨(mul_le_mul_of_nonneg_left hsin_norm (by positivity)).trans hsum,
    (mul_le_mul_of_nonneg_left hcos_norm (by positivity)).trans hsum⟩

/-- Square-summability of `sinCoeff f (n + 1)` and `cosCoeff f (n + 1)` for `C²` periodic `f`. -/
theorem memℓp_sinCoeff_and_cosCoeff {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    Memℓp (fun n : ℕ ↦ sinCoeff f (n + 1)) 2 ∧ Memℓp (fun n : ℕ ↦ cosCoeff f (n + 1)) 2 := by
  obtain ⟨C, _, hC⟩ := exists_pow_mul_norm_fourierTrig_le hf hper
  have hs_p4 : Summable (fun n : ℕ ↦ C ^ 2 / ((n + 1 : ℝ) ^ 4)) := by
    simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))).mul_left
        (C ^ 2)
  have hmem : ∀ (seq : ℕ → ℂ), (∀ n : ℕ, (n + 1 : ℝ) ^ 2 * ‖seq n‖ ≤ C) → Memℓp seq 2 :=
    fun seq hseq ↦ by
      refine memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs_p4)
      have h1 : ‖seq n‖ ≤ C / (n + 1 : ℝ) ^ 2 :=
        (le_div_iff₀' (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ 2)).mpr (hseq n)
      rw [ENNReal.toReal_ofNat, Real.rpow_two]
      calc ‖seq n‖ ^ 2 ≤ (C / (n + 1 : ℝ) ^ 2) ^ 2 := by gcongr
        _ = C ^ 2 / (n + 1 : ℝ) ^ 4 := by rw [div_pow, ← pow_mul]
  exact ⟨hmem _ (fun n ↦ (hC n).1), hmem _ (fun n ↦ (hC n).2)⟩

/-- Odd `ℓ²` Fourier sine sequence `n ↦ sinCoeff f (n + 1)`. -/
def sinSeqLp (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f (2 * Real.pi)) :
    lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ sinCoeff f (n + 1), (memℓp_sinCoeff_and_cosCoeff hf hper).1⟩

/-- Even `ℓ²` Fourier cosine sequence `n ↦ cosCoeff f (n + 1)`. -/
def cosSeqLp (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (hper : Function.Periodic f (2 * Real.pi)) :
    lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n ↦ cosCoeff f (n + 1), (memℓp_sinCoeff_and_cosCoeff hf hper).2⟩

@[simp] theorem sinSeqLp_apply (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) (n : ℕ) :
    sinSeqLp f hf hper n = sinCoeff f (n + 1) := rfl

@[simp] theorem cosSeqLp_apply (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) (n : ℕ) :
    cosSeqLp f hf hper n = cosCoeff f (n + 1) := rfl

private lemma sinSeqLp_coeFun (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    (⇑(sinSeqLp f hf hper) : ℕ → ℂ) = fun n ↦ sinCoeff f (n + 1) := rfl

private lemma cosSeqLp_coeFun (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    (⇑(cosSeqLp f hf hper) : ℕ → ℂ) = fun n ↦ cosCoeff f (n + 1) := rfl

private lemma integral_zero_two_pi_eq_zero_of_odd {g : ℝ → ℂ}
    (hper : Function.Periodic g (2 * Real.pi)) (hodd : ∀ τ : ℝ, g (-τ) = -g τ) :
    ∫ τ in (0 : ℝ)..2 * Real.pi, g τ = 0 := by
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) g
  simp only [neg_neg] at hcomp
  have hneg : ∫ τ in (-Real.pi)..Real.pi, g τ = -∫ τ in (-Real.pi)..Real.pi, g τ := calc
    ∫ τ in (-Real.pi)..Real.pi, g τ = ∫ τ in (-Real.pi)..Real.pi, g (-τ) := hcomp.symm
    _ = ∫ τ in (-Real.pi)..Real.pi, -g τ := intervalIntegral.integral_congr (fun τ _ ↦ hodd τ)
    _ = -∫ τ in (-Real.pi)..Real.pi, g τ := intervalIntegral.integral_neg
  exact hshift.trans ((mul_eq_zero.mp (by linear_combination hneg :
    (2 : ℂ) * ∫ τ in (-Real.pi)..Real.pi, g τ = 0)).resolve_left two_ne_zero)

theorem cosCoeff_eq_zero_of_odd {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hodd : ∀ τ : ℝ, f (-τ) = -f τ) (k : ℕ) : cosCoeff f k = 0 := by
  rw [cosCoeff, integral_zero_two_pi_eq_zero_of_odd
    (fun τ ↦ by rw [hper τ, mul_add, Real.cos_add_nat_mul_two_pi])
    (fun τ ↦ by rw [hodd τ, mul_neg, Real.cos_neg]; ring), mul_zero]

theorem constCoeff_eq_zero_of_odd {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (hodd : ∀ τ : ℝ, f (-τ) = -f τ) : constCoeff f = 0 := by
  rw [constCoeff, integral_zero_two_pi_eq_zero_of_odd hper hodd, mul_zero]

theorem sinCoeff_eq_zero_of_even {f : ℝ → ℂ} (hper : Function.Periodic f (2 * Real.pi))
    (heven : ∀ τ : ℝ, f (-τ) = f τ) (k : ℕ) : sinCoeff f k = 0 := by
  rw [sinCoeff, integral_zero_two_pi_eq_zero_of_odd
    (fun τ ↦ by rw [hper τ, mul_add, Real.sin_add_nat_mul_two_pi])
    (fun τ ↦ by rw [heven τ, mul_neg, Real.sin_neg, Complex.ofReal_neg]; ring), mul_zero]

private lemma eq_zero_of_forall_fourierCoeff_lift_eq_zero {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi))
    (hfc : ∀ n : ℤ, fourierCoeff hper.lift n = 0) : ∀ τ : ℝ, f τ = 0 := by
  have hg_cont : Continuous hper.lift := hf_cont.quotient_liftOn' _
  have hae : hper.lift =ᵐ[AddCircle.haarAddCircle] 0 :=
    (hg_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).ae_eq_zero_of_forall_fourierCoeff_eq_zero hfc
  have hae_vol : hper.lift =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ae_iff, AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi),
      smul_apply, smul_eq_mul, ae_iff.mp hae, mul_zero]
  exact fun τ ↦ congrFun ((hg_cont.ae_eq_iff_eq volume continuous_const).mp hae_vol)
    (τ : AddCircle (2 * Real.pi))

/-- Uniqueness for continuous `2π`-periodic odd functions from their Fourier sine coefficients. -/
theorem eq_zero_of_odd_of_forall_sinCoeff_eq_zero {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (hodd : ∀ τ : ℝ, f (-τ) = -f τ)
    (hsin : ∀ n : ℕ, sinCoeff f (n + 1) = 0) : ∀ τ : ℝ, f τ = 0 := by
  refine eq_zero_of_forall_fourierCoeff_lift_eq_zero hf_cont hper fun n ↦ ?_
  have hcos := cosCoeff_eq_zero_of_odd hper hodd
  have hsin_all : ∀ k : ℕ, sinCoeff f k = 0 := fun k ↦ k.casesOn (by simp [sinCoeff]) hsin
  rcases n with k | k
  · cases k with
    | zero => exact (fourierCoeff_lift_zero hper).trans (constCoeff_eq_zero_of_odd hper hodd)
    | succ m =>
      change fourierCoeff hper.lift ((m + 1 : ℕ) : ℤ) = 0
      rw [(fourierCoeff_lift_natCast_pm hf_cont hper (m + 1)).1, hcos (m + 1), hsin_all (m + 1)]
      ring
  · rw [Int.negSucc_eq, ← Nat.cast_succ, (fourierCoeff_lift_natCast_pm hf_cont hper (k + 1)).2,
      hcos (k + 1), hsin_all (k + 1)]; ring

/-- Uniqueness for continuous `2π`-periodic even functions from their constant and cosine
coefficients. -/
theorem eq_zero_of_even_of_forall_cosCoeff_eq_zero {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (heven : ∀ τ : ℝ, f (-τ) = f τ)
    (h0 : constCoeff f = 0) (hcos : ∀ n : ℕ, cosCoeff f (n + 1) = 0) : ∀ τ : ℝ, f τ = 0 := by
  refine eq_zero_of_forall_fourierCoeff_lift_eq_zero hf_cont hper fun n ↦ ?_
  have hsin := sinCoeff_eq_zero_of_even hper heven
  rcases n with k | k
  · cases k with
    | zero => exact (fourierCoeff_lift_zero hper).trans h0
    | succ m =>
      change fourierCoeff hper.lift ((m + 1 : ℕ) : ℤ) = 0
      rw [(fourierCoeff_lift_natCast_pm hf_cont hper (m + 1)).1, hcos m, hsin (m + 1)]; ring
  · rw [Int.negSucc_eq, ← Nat.cast_succ, (fourierCoeff_lift_natCast_pm hf_cont hper (k + 1)).2,
      hcos k, hsin (k + 1)]; ring

private lemma ibp_deriv_cos_eq {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) (m : ℕ) :
    ∫ τ in (0 : ℝ)..2 * Real.pi, deriv f τ * (Real.cos ((m : ℝ) * τ) : ℂ) =
      (m : ℂ) * ∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.sin ((m : ℝ) * τ) : ℂ) := by
  let F' : ℝ → ℂ := fun τ ↦
    deriv f τ * (Real.cos ((m : ℝ) * τ) : ℂ) - (m : ℂ) * (f τ * (Real.sin ((m : ℝ) * τ) : ℂ))
  have hF_deriv : ∀ τ : ℝ, HasDerivAt (fun τ ↦ f τ * (Real.cos ((m : ℝ) * τ) : ℂ)) (F' τ) τ :=
    fun τ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) τ := by
        simpa using (hasDerivAt_id' τ).const_mul (m : ℝ)
      refine (((hf.differentiable one_ne_zero τ).hasDerivAt).mul hlin.cos.ofReal_comp).congr_deriv
        (by dsimp only [F']; push_cast; ring)
  have hftc : ∫ τ in (0 : ℝ)..2 * Real.pi, F' τ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF_deriv τ)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      show f (2 * Real.pi) = f 0 by simpa only [zero_add] using hper 0,
      mul_zero, Real.cos_zero, Real.cos_nat_mul_two_pi, sub_self]
  rw [show F' = fun τ ↦ deriv f τ * (Real.cos ((m : ℝ) * τ) : ℂ) -
      (m : ℂ) * (f τ * (Real.sin ((m : ℝ) * τ) : ℂ)) from rfl,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hftc
  exact sub_eq_zero.mp hftc

private lemma ibp_deriv_sin_eq {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) (m : ℕ) :
    ∫ τ in (0 : ℝ)..2 * Real.pi, deriv f τ * (Real.sin ((m : ℝ) * τ) : ℂ) =
      -(m : ℂ) * ∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.cos ((m : ℝ) * τ) : ℂ) := by
  let F' : ℝ → ℂ := fun τ ↦
    deriv f τ * (Real.sin ((m : ℝ) * τ) : ℂ) + (m : ℂ) * (f τ * (Real.cos ((m : ℝ) * τ) : ℂ))
  have hF_deriv : ∀ τ : ℝ, HasDerivAt (fun τ ↦ f τ * (Real.sin ((m : ℝ) * τ) : ℂ)) (F' τ) τ :=
    fun τ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) (m : ℝ) τ := by
        simpa using (hasDerivAt_id' τ).const_mul (m : ℝ)
      refine (((hf.differentiable one_ne_zero τ).hasDerivAt).mul hlin.sin.ofReal_comp).congr_deriv
        (by dsimp only [F']; push_cast; ring)
  have hsin2 : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  have hftc : ∫ τ in (0 : ℝ)..2 * Real.pi, F' τ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF_deriv τ)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      show f (2 * Real.pi) = f 0 by simpa only [zero_add] using hper 0,
      mul_zero, Real.sin_zero, hsin2, sub_self]
  rw [show F' = fun τ ↦ deriv f τ * (Real.sin ((m : ℝ) * τ) : ℂ) +
      (m : ℂ) * (f τ * (Real.cos ((m : ℝ) * τ) : ℂ)) from rfl,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hftc
  simpa only [neg_mul] using eq_neg_of_add_eq_zero_left hftc

private lemma ibp_neg_deriv2_sin_eq {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) (k : ℕ) :
    ∫ τ in (0 : ℝ)..2 * Real.pi, -deriv (deriv f) τ * (Real.sin ((k : ℝ) * τ) : ℂ) =
      (k : ℂ) ^ 2 * ∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.sin ((k : ℝ) * τ) : ℂ) := by
  have hdf_per := periodic_deriv_complex (hf.differentiable (by norm_num)) hper
  rw [show (fun τ ↦ -deriv (deriv f) τ * (Real.sin ((k : ℝ) * τ) : ℂ)) =
      fun τ ↦ -(deriv (deriv f) τ * (Real.sin ((k : ℝ) * τ) : ℂ)) from funext fun _ ↦ by ring,
    intervalIntegral.integral_neg, ibp_deriv_sin_eq hf.deriv' hdf_per k, neg_mul, neg_neg,
    ibp_deriv_cos_eq (hf.of_le one_le_two) hper k]; ring

private lemma ibp_neg_deriv2_cos_eq {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) (k : ℕ) :
    ∫ τ in (0 : ℝ)..2 * Real.pi, -deriv (deriv f) τ * (Real.cos ((k : ℝ) * τ) : ℂ) =
      (k : ℂ) ^ 2 * ∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.cos ((k : ℝ) * τ) : ℂ) := by
  have hdf_per := periodic_deriv_complex (hf.differentiable (by norm_num)) hper
  rw [show (fun τ ↦ -deriv (deriv f) τ * (Real.cos ((k : ℝ) * τ) : ℂ)) =
      fun τ ↦ -(deriv (deriv f) τ * (Real.cos ((k : ℝ) * τ) : ℂ)) from funext fun _ ↦ by ring,
    intervalIntegral.integral_neg, ibp_deriv_cos_eq hf.deriv' hdf_per k,
    ibp_deriv_sin_eq (hf.of_le one_le_two) hper k]; ring

/-- Integration by parts for Fourier sine coefficients of `\mathrm{I}_a f`: for `C²`
`2π`-periodic `f`, `n ↦ sinCoeff f (n + 1)` transforms under `inceAction a`. -/
theorem sinCoeff_inceOp_eq_inceAction (a : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) (n : ℕ) :
    sinCoeff (inceOp a f) (n + 1) = inceAction a (fun m ↦ sinCoeff f (m + 1)) n := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hpt : (fun τ ↦ inceOp a f τ * (Real.sin (((n + 1 : ℕ) : ℝ) * τ) : ℂ)) = fun τ ↦
      (-deriv (deriv f) τ * (Real.sin (((n + 1 : ℕ) : ℝ) * τ) : ℂ)) +
        (-((2 * a * Real.sin τ : ℂ) * deriv f τ * (Real.sin (((n + 1 : ℕ) : ℝ) * τ) : ℂ))) :=
    funext fun τ ↦ by rw [inceOp]; ring
  have h2_pt : (fun τ : ℝ ↦
      -((2 * a * Real.sin τ : ℂ) * deriv f τ * (Real.sin (((n + 1 : ℕ) : ℝ) * τ) : ℂ))) =
      fun τ ↦ (a : ℂ) * (deriv f τ * (Real.cos (((n + 2 : ℕ) : ℝ) * τ) : ℂ) -
        deriv f τ * (Real.cos ((n : ℝ) * τ) : ℂ)) := funext fun τ ↦ by
    have htrigC := congrArg (fun r : ℝ ↦ (r : ℂ)) (show
        2 * Real.sin τ * Real.sin (((n + 1 : ℕ) : ℝ) * τ) =
          Real.cos ((n : ℝ) * τ) - Real.cos (((n + 2 : ℕ) : ℝ) * τ) by
      rw [show (n : ℝ) * τ = ((n + 1 : ℕ) : ℝ) * τ - τ by push_cast; ring,
        show ((n + 2 : ℕ) : ℝ) * τ = ((n + 1 : ℕ) : ℝ) * τ + τ by push_cast; ring,
        Real.cos_sub, Real.cos_add]; ring)
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] at htrigC
    linear_combination (-((a : ℂ) * deriv f τ)) * htrigC
  have h2_eval : ∫ τ in (0 : ℝ)..2 * Real.pi,
      -((2 * a * Real.sin τ : ℂ) * deriv f τ * (Real.sin (((n + 1 : ℕ) : ℝ) * τ) : ℂ)) =
      (a : ℂ) * (((n + 2 : ℕ) : ℂ) *
        (∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.sin (((n + 2 : ℕ) : ℝ) * τ) : ℂ)) -
        (n : ℂ) * (∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.sin ((n : ℝ) * τ) : ℂ))) := by
    rw [h2_pt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      ibp_deriv_cos_eq hf1 hper (n + 2), ibp_deriv_cos_eq hf1 hper n]
  rw [sinCoeff, hpt, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ibp_neg_deriv2_sin_eq hf hper (n + 1), h2_eval]
  cases n with
  | zero =>
    rw [inceAction_zero, sinCoeff, sinCoeff, show (0 : ℕ) + 2 = 1 + 1 from rfl]
    simp only [zero_add, Nat.cast_zero, zero_mul, Real.sin_zero, Complex.ofReal_zero, mul_zero,
      intervalIntegral.integral_zero, sub_zero, Nat.cast_one, one_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  | succ m =>
    rw [inceAction_succ, sinCoeff, sinCoeff, sinCoeff, show m + 1 + 2 = m + 2 + 1 by omega]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, Complex.ofReal_one, Nat.cast_add, Nat.cast_one]; ring

/-- Zero-frequency integration by parts for `\mathrm{I}_a`:
`(2π)⁻¹ ∫₀^{2π} \mathrm{I}_a f = a * cosCoeff f 1`. -/
theorem constCoeff_inceOp (a : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    constCoeff (inceOp a f) = (a : ℂ) * cosCoeff f 1 := by
  have hdf_per := periodic_deriv_complex (hf.differentiable (by norm_num)) hper
  have h0 : ∫ τ in (0 : ℝ)..2 * Real.pi, -deriv (deriv f) τ = 0 := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ (hf.deriv'.differentiable one_ne_zero τ).hasDerivAt)
        ((hf.deriv'.continuous_deriv le_rfl).intervalIntegrable _ _),
      show deriv f (2 * Real.pi) = deriv f 0 by simpa only [zero_add] using hdf_per 0,
      sub_self, neg_zero]
  have h1 : ∫ τ in (0 : ℝ)..2 * Real.pi, -(2 * a * Real.sin τ : ℂ) * deriv f τ =
      (2 * a : ℂ) * ∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.cos ((1 : ℕ) * τ) : ℂ) := by
    rw [show (fun τ : ℝ ↦ -(2 * a * Real.sin τ : ℂ) * deriv f τ) = fun τ ↦
        (-2 * (a : ℂ)) * (deriv f τ * (Real.sin ((1 : ℕ) * τ) : ℂ)) from funext fun τ ↦ by
        simp only [Nat.cast_one, one_mul]; ring,
      intervalIntegral.integral_const_mul, ibp_deriv_sin_eq (hf.of_le one_le_two) hper 1]
    simp only [Nat.cast_one]; ring
  rw [constCoeff]; simp_rw [show ∀ τ : ℝ, inceOp a f τ =
    -deriv (deriv f) τ + -(2 * a * Real.sin τ : ℂ) * deriv f τ from fun τ ↦ by rw [inceOp]; ring]
  rw [intervalIntegral.integral_add (f := fun τ ↦ -deriv (deriv f) τ)
      (g := fun τ ↦ -(2 * a * Real.sin τ : ℂ) * deriv f τ)
      ((hf.deriv'.continuous_deriv le_rfl).neg.intervalIntegrable _ _)
      (((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).neg.mul
        (hf.continuous_deriv one_le_two)).intervalIntegrable _ _), h0, zero_add, h1, cosCoeff]
  simp only [Nat.cast_one, one_mul]; ring

/-- Integration by parts for Fourier cosine coefficients of `\mathrm{I}_a f`: for `C²`
`2π`-periodic `f`, `n ↦ cosCoeff f (n + 1)` transforms under `inceAction a`. -/
theorem cosCoeff_inceOp_eq_inceAction (a : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) (n : ℕ) :
    cosCoeff (inceOp a f) (n + 1) = inceAction a (fun m ↦ cosCoeff f (m + 1)) n := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hpt : (fun τ ↦ inceOp a f τ * (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ)) = fun τ ↦
      (-deriv (deriv f) τ * (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ)) +
        (-((2 * a * Real.sin τ : ℂ) * deriv f τ * (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ))) :=
    funext fun τ ↦ by rw [inceOp]; ring
  have h2_pt : (fun τ : ℝ ↦
      -((2 * a * Real.sin τ : ℂ) * deriv f τ * (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ))) =
      fun τ ↦ (a : ℂ) * (deriv f τ * (Real.sin ((n : ℝ) * τ) : ℂ) -
        deriv f τ * (Real.sin (((n + 2 : ℕ) : ℝ) * τ) : ℂ)) := funext fun τ ↦ by
    have htrigC := congrArg (fun r : ℝ ↦ (r : ℂ)) (show
        2 * Real.sin τ * Real.cos (((n + 1 : ℕ) : ℝ) * τ) =
          Real.sin (((n + 2 : ℕ) : ℝ) * τ) - Real.sin ((n : ℝ) * τ) by
      rw [show (n : ℝ) * τ = ((n + 1 : ℕ) : ℝ) * τ - τ by push_cast; ring,
        show ((n + 2 : ℕ) : ℝ) * τ = ((n + 1 : ℕ) : ℝ) * τ + τ by push_cast; ring,
        Real.sin_add, Real.sin_sub]; ring)
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] at htrigC
    linear_combination (-((a : ℂ) * deriv f τ)) * htrigC
  have h2_eval : ∫ τ in (0 : ℝ)..2 * Real.pi,
      -((2 * a * Real.sin τ : ℂ) * deriv f τ * (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ)) =
      (a : ℂ) * (-(n : ℂ) *
        (∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.cos ((n : ℝ) * τ) : ℂ)) +
        ((n + 2 : ℕ) : ℂ) *
          (∫ τ in (0 : ℝ)..2 * Real.pi, f τ * (Real.cos (((n + 2 : ℕ) : ℝ) * τ) : ℂ))) := by
    rw [h2_pt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      ibp_deriv_sin_eq hf1 hper n, ibp_deriv_sin_eq hf1 hper (n + 2)]; ring
  rw [cosCoeff, hpt, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    ibp_neg_deriv2_cos_eq hf hper (n + 1), h2_eval]
  cases n with
  | zero =>
    rw [inceAction_zero, cosCoeff, cosCoeff, show (0 : ℕ) + 2 = 1 + 1 from rfl]
    simp only [zero_add, Nat.cast_zero, zero_mul, neg_zero, Nat.cast_one, one_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  | succ m =>
    rw [inceAction_succ, cosCoeff, cosCoeff, cosCoeff, show m + 1 + 2 = m + 2 + 1 by omega]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, Complex.ofReal_one, Nat.cast_add, Nat.cast_one]; ring

private lemma sinCoeff_smul (E : ℂ) (f : ℝ → ℂ) (k : ℕ) :
    sinCoeff (fun τ ↦ E * f τ) k = E * sinCoeff f k := by
  simp only [sinCoeff, mul_assoc, intervalIntegral.integral_const_mul]; ring

private lemma cosCoeff_smul (E : ℂ) (f : ℝ → ℂ) (k : ℕ) :
    cosCoeff (fun τ ↦ E * f τ) k = E * cosCoeff f k := by
  simp only [cosCoeff, mul_assoc, intervalIntegral.integral_const_mul]; ring

private lemma constCoeff_smul (E : ℂ) (f : ℝ → ℂ) :
    constCoeff (fun τ ↦ E * f τ) = E * constCoeff f := by
  simp only [constCoeff, intervalIntegral.integral_const_mul]; ring

/-- An odd smooth `2π`-periodic nonzero eigenfunction of `\mathrm{I}_a` produces a nonzero `ℓ²`
eigenvector of `inceAction a`. -/
theorem sinSeqLp_eigenvector_of_odd (a : ℝ) {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w)
    (hper : Function.Periodic w (2 * Real.pi)) (hodd : ∀ τ : ℝ, w (-τ) = -w τ)
    (hw_ne : ∃ τ : ℝ, w τ ≠ 0) {E : ℂ} (heig : ∀ τ : ℝ, inceOp a w τ = E * w τ) :
    sinSeqLp w hw hper ≠ 0 ∧
      ∀ n : ℕ, inceAction a (sinSeqLp w hw hper) n = E * sinSeqLp w hw hper n := by
  refine ⟨?_, fun n ↦ ?_⟩
  · intro h0; obtain ⟨τ, hτ⟩ := hw_ne; apply hτ
    refine eq_zero_of_odd_of_forall_sinCoeff_eq_zero hw.continuous hper hodd (fun n ↦ ?_) τ
    simpa [sinSeqLp_apply] using congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x n) h0
  · rw [sinSeqLp_coeFun, ← sinCoeff_inceOp_eq_inceAction a hw hper n,
      show inceOp a w = fun τ ↦ E * w τ from funext heig, sinCoeff_smul]

/-- An even smooth `2π`-periodic nonzero eigenfunction of `\mathrm{I}_a` with `E ≠ 0` satisfies
`E * d₀ = a * d₁` and produces a nonzero `ℓ²` eigenvector of `inceAction a`. -/
theorem cosSeqLp_eigenvector_of_even (a : ℝ) {w : ℝ → ℂ} (hw : ContDiff ℝ 2 w)
    (hper : Function.Periodic w (2 * Real.pi)) (heven : ∀ τ : ℝ, w (-τ) = w τ)
    (hw_ne : ∃ τ : ℝ, w τ ≠ 0) {E : ℂ} (hE : E ≠ 0) (heig : ∀ τ : ℝ, inceOp a w τ = E * w τ) :
    E * constCoeff w = (a : ℂ) * cosSeqLp w hw hper 0 ∧ cosSeqLp w hw hper ≠ 0 ∧
      ∀ n : ℕ, inceAction a (cosSeqLp w hw hper) n = E * cosSeqLp w hw hper n := by
  have hd0 : E * constCoeff w = (a : ℂ) * cosSeqLp w hw hper 0 := by
    rw [cosSeqLp_apply, ← constCoeff_inceOp a hw hper,
      show inceOp a w = fun τ ↦ E * w τ from funext heig, constCoeff_smul]
  refine ⟨hd0, ?_, fun n ↦ ?_⟩
  · intro h0; have hc0 : cosSeqLp w hw hper 0 = 0 := by simp [h0]
    rw [hc0, mul_zero] at hd0; obtain ⟨τ, hτ⟩ := hw_ne; apply hτ
    refine eq_zero_of_even_of_forall_cosCoeff_eq_zero hw.continuous hper heven
      ((mul_eq_zero.mp hd0).resolve_left hE) (fun n ↦ ?_) τ
    simpa [cosSeqLp_apply] using congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x n) h0
  · rw [cosSeqLp_coeFun, ← cosCoeff_inceOp_eq_inceAction a hw hper n,
      show inceOp a w = fun τ ↦ E * w τ from funext heig, cosCoeff_smul]

/-! ## 5. Coexistence Correspondence between Odd and Even Eigenfunctions -/

private lemma iteratedDeriv_cexp_real (c : ℂ) (k : ℕ) (τ : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) τ =
      c ^ k * Complex.exp (c * (τ : ℂ)) := by
  induction k generalizing τ with
  | zero => simp
  | succ k ih =>
    have hd : HasDerivAt (fun t : ℝ ↦ c ^ k * Complex.exp (c * (t : ℂ)))
        (c ^ (k + 1) * Complex.exp (c * (τ : ℂ))) τ :=
      (((hasDerivAt_id' τ).ofReal_comp.const_mul c).cexp.const_mul (c ^ k)).congr_deriv
        (by rw [Complex.ofReal_one, pow_succ]; ring)
    rw [iteratedDeriv_succ, funext ih, hd.deriv]

private lemma norm_iteratedDeriv_cexp_linComb_le {α β : ℂ} {m k : ℕ} (hα : ‖α‖ ≤ 1 / 2)
    (hβ : ‖β‖ ≤ 1 / 2) (τ : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ ↦ α * Complex.exp (((m : ℂ) * Complex.I) * (t : ℂ)) +
      β * Complex.exp ((-((m : ℂ) * Complex.I)) * (t : ℂ))) τ‖ ≤ (m : ℝ) ^ k := by
  have hterm : ∀ γ c : ℂ, ContDiffAt ℝ k (fun t : ℝ ↦ γ * Complex.exp (c * (t : ℂ))) τ :=
    fun γ c ↦ (contDiff_const.mul (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp).contDiffAt
  have hit : ∀ γ c : ℂ, iteratedDeriv k (fun t : ℝ ↦ γ * Complex.exp (c * (t : ℂ))) τ =
      γ * (c ^ k * Complex.exp (c * (τ : ℂ))) := fun γ c ↦ by
    rw [iteratedDeriv_const_mul_field (c := γ) (f := fun t : ℝ ↦ Complex.exp (c * (t : ℂ))),
      iteratedDeriv_cexp_real]
  change ‖iteratedDeriv k ((fun t : ℝ ↦ α * Complex.exp (((m : ℂ) * Complex.I) * (t : ℂ))) +
      (fun t : ℝ ↦ β * Complex.exp ((-((m : ℂ) * Complex.I)) * (t : ℂ)))) τ‖ ≤ (m : ℝ) ^ k
  rw [iteratedDeriv_add (hterm _ _) (hterm _ _), hit _ _, hit _ _]
  have hnorm : ∀ z : ℂ, ‖Complex.exp (z * (τ : ℂ))‖ = 1 →
      ∀ γ : ℂ, ‖γ * (z ^ k * Complex.exp (z * (τ : ℂ)))‖ = ‖γ‖ * ‖z‖ ^ k := by
    intro z hz γ; simp [norm_pow, hz]
  refine (norm_add_le _ _).trans ?_
  rw [hnorm _ (by rw [Complex.norm_exp]; simp), hnorm _ (by rw [Complex.norm_exp]; simp)]
  simp only [norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one]
  calc ‖α‖ * (m : ℝ) ^ k + ‖β‖ * (m : ℝ) ^ k ≤
        (1 / 2 : ℝ) * (m : ℝ) ^ k + (1 / 2 : ℝ) * (m : ℝ) ^ k := by gcongr
    _ = (m : ℝ) ^ k := by ring

private lemma norm_iteratedDeriv_cos_nat_le (m k : ℕ) (τ : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ ↦ (Real.cos ((m : ℝ) * t) : ℂ)) τ‖ ≤ (m : ℝ) ^ k := by
  rw [show (fun t : ℝ ↦ (Real.cos ((m : ℝ) * t) : ℂ)) =
      fun t : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (((m : ℂ) * Complex.I) * (t : ℂ)) +
        (1 / 2 : ℂ) * Complex.exp ((-((m : ℂ) * Complex.I)) * (t : ℂ)) from funext fun t ↦ by
    rw [Complex.ofReal_cos, Complex.cos]; simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
    ring_nf]
  exact norm_iteratedDeriv_cexp_linComb_le (by norm_num) (by norm_num) τ

private lemma norm_iteratedDeriv_sin_nat_le (m k : ℕ) (τ : ℝ) :
    ‖iteratedDeriv k (fun t : ℝ ↦ (Real.sin ((m : ℝ) * t) : ℂ)) τ‖ ≤ (m : ℝ) ^ k := by
  rw [show (fun t : ℝ ↦ (Real.sin ((m : ℝ) * t) : ℂ)) =
      fun t : ℝ ↦ (-(Complex.I / 2 : ℂ)) * Complex.exp (((m : ℂ) * Complex.I) * (t : ℂ)) +
        (Complex.I / 2 : ℂ) * Complex.exp ((-((m : ℂ) * Complex.I)) * (t : ℂ)) from
      funext fun t ↦ by
    rw [Complex.ofReal_sin, Complex.sin]; simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [show -((m : ℂ) * Complex.I) * (t : ℂ) = -((m : ℂ) * (t : ℂ) * Complex.I) by ring,
      show ((m : ℂ) * Complex.I) * (t : ℂ) = (m : ℂ) * (t : ℂ) * Complex.I by ring]; ring_nf]
  exact norm_iteratedDeriv_cexp_linComb_le (by simp [norm_neg])
    (by rw [norm_div, Complex.norm_I, Complex.norm_ofNat]) τ

private lemma summable_of_rapid_decay {c : ℕ → ℂ}
    (hc : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (n + 1 : ℝ) ^ p * ‖c n‖ ≤ C) (k : ℕ) :
    Summable fun n : ℕ ↦ ‖c n‖ * ((n + 1 : ℕ) : ℝ) ^ k := by
  obtain ⟨C, _, hC⟩ := hc (k + 2)
  have hs2 : Summable (fun n : ℕ ↦ C / ((n + 1 : ℝ) ^ 2)) := by
    simpa [div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hs2
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n + 1 : ℝ) ^ 2)]
  calc (‖c n‖ * ((n + 1 : ℕ) : ℝ) ^ k) * (n + 1 : ℝ) ^ 2
      = (n + 1 : ℝ) ^ (k + 2) * ‖c n‖ := by push_cast; ring
    _ ≤ C := hC n

private lemma rapid_decay_summable {c : ℕ → ℂ}
    (hc : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (n + 1 : ℝ) ^ p * ‖c n‖ ≤ C) :
    Summable fun n : ℕ ↦ ‖c n‖ := by
  simpa only [pow_zero, mul_one, Nat.cast_add, Nat.cast_one] using summable_of_rapid_decay hc 0

private lemma contDiff_tsum_trig {c : ℕ → ℂ}
    (hc : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (n + 1 : ℝ) ^ p * ‖c n‖ ≤ C)
    (g : ℕ → ℝ → ℂ) (hg_cd : ∀ n : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (g n))
    (hg_bd : ∀ k n : ℕ, ∀ τ : ℝ, ‖iteratedDeriv k (g n) τ‖ ≤ ((n + 1 : ℕ) : ℝ) ^ k) :
    ContDiff ℝ (∞ : WithTop ℕ∞) fun τ : ℝ ↦ ∑' n : ℕ, c n * g n τ := by
  refine contDiff_tsum (fun n ↦ contDiff_const.mul (hg_cd n))
    (fun k _ ↦ summable_of_rapid_decay hc k) fun k n τ _ ↦ ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, show iteratedDeriv k (fun t : ℝ ↦ c n * g n t) τ =
    c n * iteratedDeriv k (g n) τ by
    simpa only [smul_eq_mul] using iteratedDeriv_fun_const_smul_field (c n) (g n) (x := τ),
    norm_mul]
  exact mul_le_mul_of_nonneg_left (hg_bd k n τ) (norm_nonneg _)

private lemma fourierCoeff_linear_comb_fourier (α β : ℂ) (m : ℕ) (n : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ α * fourier (T := 2 * Real.pi) (m : ℤ) x +
      β * fourier (T := 2 * Real.pi) (-(m : ℤ)) x) n =
      α * (if (m : ℤ) = n then 1 else 0) + β * (if -(m : ℤ) = n then 1 else 0) := by
  have hint : ∀ z : ℤ, Integrable (fourier (T := 2 * Real.pi) z : AddCircle (2 * Real.pi) → ℂ)
      AddCircle.haarAddCircle := fun z ↦
    (fourier z).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show (fun x : AddCircle (2 * Real.pi) ↦ α * fourier (T := 2 * Real.pi) (m : ℤ) x +
      β * fourier (T := 2 * Real.pi) (-(m : ℤ)) x) =
      α • (fourier (T := 2 * Real.pi) (m : ℤ) : AddCircle _ → ℂ) +
        β • (fourier (T := 2 * Real.pi) (-(m : ℤ)) : AddCircle _ → ℂ) from rfl,
    fourierCoeff.add ((hint _).smul _) ((hint _).smul _), Pi.add_apply, fourierCoeff.const_smul,
    fourierCoeff.const_smul, fourierCoeff_fourier, fourierCoeff_fourier]
  simp [Pi.single_apply, smul_eq_mul, eq_comm]

private lemma integral_cos_nat_mul_cos_nat {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∫ τ in (0 : ℝ)..2 * Real.pi, (Real.cos ((m : ℝ) * τ) : ℂ) * (Real.cos ((k : ℝ) * τ) : ℂ) =
      if m = k then (Real.pi : ℂ) else 0 := by
  let Fm : AddCircle (2 * Real.pi) → ℂ := fun x ↦ (1 / 2 : ℂ) *
    fourier (T := 2 * Real.pi) (m : ℤ) x + (1 / 2 : ℂ) * fourier (T := 2 * Real.pi) (-(m : ℤ)) x
  have hFm_per : Function.Periodic (fun τ : ℝ ↦ (Real.cos ((m : ℝ) * τ) : ℂ)) (2 * Real.pi) :=
    fun τ ↦ by dsimp only; rw [mul_add, Real.cos_add_nat_mul_two_pi]
  have hFm_lift : hFm_per.lift = Fm := by
    ext x; induction x using QuotientAddGroup.induction_on with | H τ =>
    rw [Function.Periodic.lift_coe]; dsimp only [Fm]
    rw [fourier_two_pi_eq_cos_add_I_sin (m : ℤ) τ, fourier_two_pi_eq_cos_add_I_sin (-(m : ℤ)) τ]
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]; ring
  have hcos_eq := cosCoeff_eq_fourierCoeff_add (by fun_prop) hFm_per k
  rw [hFm_lift, fourierCoeff_linear_comb_fourier, fourierCoeff_linear_comb_fourier] at hcos_eq
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show ∫ τ in (0 : ℝ)..2 * Real.pi, (Real.cos ((m : ℝ) * τ) : ℂ) *
      (Real.cos ((k : ℝ) * τ) : ℂ) = (Real.pi : ℂ) *
      cosCoeff (fun τ ↦ (Real.cos ((m : ℝ) * τ) : ℂ)) k from by
    rw [cosCoeff, ← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul], hcos_eq]
  by_cases hmk : m = k
  · subst hmk; simp [show -(m : ℤ) ≠ (m : ℤ) by omega, show (m : ℤ) ≠ -(m : ℤ) by omega]; norm_num
  · simp [hmk, show (m : ℤ) ≠ (k : ℤ) by exact_mod_cast hmk, show -(m : ℤ) ≠ (k : ℤ) by omega,
      show (m : ℤ) ≠ -(k : ℤ) by omega, show -(m : ℤ) ≠ -(k : ℤ) by omega]

private lemma integral_sin_nat_mul_sin_nat {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∫ τ in (0 : ℝ)..2 * Real.pi, (Real.sin ((m : ℝ) * τ) : ℂ) * (Real.sin ((k : ℝ) * τ) : ℂ) =
      if m = k then (Real.pi : ℂ) else 0 := by
  let Fm : AddCircle (2 * Real.pi) → ℂ := fun x ↦ (1 / (2 * Complex.I) : ℂ) *
    fourier (T := 2 * Real.pi) (m : ℤ) x +
      (-(1 / (2 * Complex.I) : ℂ)) * fourier (T := 2 * Real.pi) (-(m : ℤ)) x
  have hFm_per : Function.Periodic (fun τ : ℝ ↦ (Real.sin ((m : ℝ) * τ) : ℂ)) (2 * Real.pi) :=
    fun τ ↦ by dsimp only; rw [mul_add, Real.sin_add_nat_mul_two_pi]
  have hFm_lift : hFm_per.lift = Fm := by
    ext x; induction x using QuotientAddGroup.induction_on with | H τ =>
    rw [Function.Periodic.lift_coe]; dsimp only [Fm]
    rw [fourier_two_pi_eq_cos_add_I_sin (m : ℤ) τ, fourier_two_pi_eq_cos_add_I_sin (-(m : ℤ)) τ]
    simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]; field_simp [Complex.I_ne_zero]; ring
  have hsin_eq := sinCoeff_eq_I_mul_fourierCoeff_sub (by fun_prop) hFm_per k
  rw [hFm_lift, fourierCoeff_linear_comb_fourier, fourierCoeff_linear_comb_fourier] at hsin_eq
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show ∫ τ in (0 : ℝ)..2 * Real.pi, (Real.sin ((m : ℝ) * τ) : ℂ) *
      (Real.sin ((k : ℝ) * τ) : ℂ) = (Real.pi : ℂ) *
      sinCoeff (fun τ ↦ (Real.sin ((m : ℝ) * τ) : ℂ)) k from by
    rw [sinCoeff, ← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul], hsin_eq]
  by_cases hmk : m = k
  · subst hmk; have hne : -(m : ℤ) ≠ (m : ℤ) := by omega
    simp only [↓reduceIte, hne, hne.symm, mul_one, mul_zero, add_zero, zero_add]
    field_simp [Complex.I_ne_zero]; ring
  · simp [hmk, show (m : ℤ) ≠ (k : ℤ) by exact_mod_cast hmk, show -(m : ℤ) ≠ (k : ℤ) by omega,
      show (m : ℤ) ≠ -(k : ℤ) by omega, show -(m : ℤ) ≠ -(k : ℤ) by omega]

private lemma integral_cos_nat_zero_two_pi {m : ℕ} (hm : 1 ≤ m) :
    ∫ τ in (0 : ℝ)..2 * Real.pi, (Real.cos ((m : ℝ) * τ) : ℂ) = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ ((Real.sin ((m : ℝ) * t) / m : ℝ) : ℂ))
      (Real.cos ((m : ℝ) * τ) : ℂ) τ := fun τ ↦
    ((((hasDerivAt_id' τ).const_mul (m : ℝ)).sin.div_const (m : ℝ)).congr_deriv (by
      simpa using mul_div_cancel_right₀ (Real.cos ((m : ℝ) * τ)) hm0)).ofReal_comp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv τ)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hsin2 : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
  simp [hsin2]

private lemma intervalIntegral_tsum_of_uniform_bound {F : ℕ → ℝ → ℂ} {M : ℕ → ℝ}
    (hF_cont : ∀ n : ℕ, Continuous (F n)) (hM_sum : Summable M)
    (hF_bd : ∀ n : ℕ, ∀ τ : ℝ, ‖F n τ‖ ≤ M n) :
    ∫ τ in (0 : ℝ)..2 * Real.pi, ∑' n : ℕ, F n τ =
      ∑' n : ℕ, ∫ τ in (0 : ℝ)..2 * Real.pi, F n τ := by
  have h_le := Real.two_pi_pos.le; simp_rw [intervalIntegral.integral_of_le h_le]
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦ (hF_cont n).integrableOn_Ioc
  have h_norm_sum : Summable (fun n : ℕ ↦ ∫ τ : ℝ, ‖F n τ‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hM_sum.mul_left (2 * Real.pi))
    calc ∫ τ : ℝ, ‖F n τ‖ ∂μ ≤ ∫ τ : ℝ, M n ∂μ :=
          integral_mono (hF_int n).norm (integrable_const (M n)) (hF_bd n)
      _ = (2 * Real.pi) * M n := by
          rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
            Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h_le]
  exact (integral_tsum_of_summable_integral_norm hF_int h_norm_sum).symm

private lemma contDiff_two_of_infty {f : ℝ → ℂ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))

private lemma continuous_inceOp {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (a : ℝ) :
    Continuous (inceOp a f) :=
  (hf.deriv'.continuous_deriv le_rfl).neg.sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).mul
      (hf.continuous_deriv one_le_two))
private lemma inceOp_sub_smul_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (a : ℝ) (E : ℂ) : ContDiff ℝ (∞ : WithTop ℕ∞) fun τ : ℝ ↦ inceOp a f τ - E * f τ := by
  have hdf1 := (contDiff_infty_iff_deriv.mp hf).2
  exact ((contDiff_infty_iff_deriv.mp hdf1).2.neg.sub
    (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin))).of_le le_top |>.mul
      hdf1)).sub (contDiff_const.mul hf)
private lemma inceOp_sub_smul_periodic {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * Real.pi)) (a : ℝ) (E : ℂ) :
    Function.Periodic (fun τ : ℝ ↦ inceOp a f τ - E * f τ) (2 * Real.pi) := fun τ ↦ by
  have h1 := periodic_deriv_complex (hf.differentiable (by norm_num)) hper
  dsimp only [inceOp]; rw [periodic_deriv_complex (hf.deriv'.differentiable one_ne_zero) h1 τ,
    h1 τ, Real.sin_add_two_pi, hper τ]
private lemma inceOp_even {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (heven : ∀ τ, f (-τ) = f τ)
    (a τ : ℝ) : inceOp a f (-τ) = inceOp a f τ := by
  rw [← inceOp_comp_neg a hf τ, show (fun t ↦ f (-t)) = f from funext heven]
private lemma inceOp_odd {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hodd : ∀ τ, f (-τ) = -f τ)
    (a τ : ℝ) : inceOp a f (-τ) = -inceOp a f τ := by
  have hlin := inceOp_linear a hf hf (-1) 0 τ; simp only [neg_one_mul, zero_mul, add_zero] at hlin
  rw [← inceOp_comp_neg a hf τ, show (fun t ↦ f (-t)) = fun t ↦ -f t from funext hodd, hlin]
private lemma constCoeff_sub_smul {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (a E : ℝ) :
    constCoeff (fun τ ↦ inceOp a f τ - (E : ℂ) * f τ) =
      constCoeff (inceOp a f) - constCoeff (fun τ ↦ (E : ℂ) * f τ) := by
  rw [constCoeff, constCoeff, constCoeff, intervalIntegral.integral_sub
    (f := fun τ ↦ inceOp a f τ) (g := fun τ ↦ (E : ℂ) * f τ)
    ((continuous_inceOp hf_cd a).intervalIntegrable 0 (2 * Real.pi))
    ((continuous_const.mul hf_cd.continuous).intervalIntegrable 0 (2 * Real.pi))]; ring
private lemma coeff_sub_smul_aux {f : ℝ → ℂ} (hf_cd : ContDiff ℝ 2 f) (a E : ℝ)
    (w : ℝ → ℝ) (hw : Continuous w) :
    ∫ τ in (0 : ℝ)..2 * Real.pi, (inceOp a f τ - (E : ℂ) * f τ) * (w τ : ℂ) =
      (∫ τ in (0 : ℝ)..2 * Real.pi, inceOp a f τ * (w τ : ℂ)) -
        (∫ τ in (0 : ℝ)..2 * Real.pi, ((E : ℂ) * f τ) * (w τ : ℂ)) := by
  rw [show (fun τ ↦ (inceOp a f τ - (E : ℂ) * f τ) * (w τ : ℂ)) = fun τ ↦
      inceOp a f τ * (w τ : ℂ) - ((E : ℂ) * f τ) * (w τ : ℂ) from funext fun τ ↦ by ring,
    intervalIntegral.integral_sub
      (f := fun τ ↦ inceOp a f τ * (w τ : ℂ)) (g := fun τ ↦ ((E : ℂ) * f τ) * (w τ : ℂ))
      (((continuous_inceOp hf_cd a).mul (Complex.continuous_ofReal.comp hw)).intervalIntegrable _ _)
      (((continuous_const.mul hf_cd.continuous).mul
        (Complex.continuous_ofReal.comp hw)).intervalIntegrable _ _)]
private lemma integral_tsum_orthog {c : ℕ → ℂ} (hc_sum : Summable fun n : ℕ ↦ ‖c n‖)
    {φ : ℕ → ℝ → ℝ} (hφ_cont : ∀ n : ℕ, Continuous (φ n))
    (hφ_bd : ∀ n : ℕ, ∀ τ : ℝ, |φ n τ| ≤ 1) (k : ℕ)
    (h_orth : ∀ n : ℕ, ∫ τ in (0 : ℝ)..2 * Real.pi, (φ n τ : ℂ) * (φ k τ : ℂ) =
      if n = k then (Real.pi : ℂ) else 0) :
    ∫ τ in (0 : ℝ)..2 * Real.pi, ∑' n : ℕ, c n * ((φ n τ : ℂ) * (φ k τ : ℂ)) =
      c k * (Real.pi : ℂ) := by
  have htsum_int := intervalIntegral_tsum_of_uniform_bound
    (F := fun n τ ↦ c n * ((φ n τ : ℂ) * (φ k τ : ℂ)))
    (fun n ↦ continuous_const.mul ((Complex.continuous_ofReal.comp (hφ_cont n)).mul
      (Complex.continuous_ofReal.comp (hφ_cont k)))) hc_sum fun n τ ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) (hφ_bd n τ)).trans (hφ_bd k τ))
  have hterm : ∀ n : ℕ, ∫ τ in (0 : ℝ)..2 * Real.pi, c n * ((φ n τ : ℂ) * (φ k τ : ℂ)) =
      if n = k then c k * (Real.pi : ℂ) else 0 := fun n ↦ by
    rw [intervalIntegral.integral_const_mul, h_orth n]; by_cases hnk : n = k <;> simp [hnk]
  rw [htsum_int]; simp_rw [hterm]; exact tsum_ite_eq k (fun _ ↦ c k * (Real.pi : ℂ))

private lemma rapid_decay_fourierTrig {f : ℝ → ℂ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hper : Function.Periodic f (2 * Real.pi)) (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (n + 1 : ℝ) ^ p * ‖sinCoeff f (n + 1)‖ ≤ C ∧
      (n + 1 : ℝ) ^ p * ‖cosCoeff f (n + 1)‖ ≤ C :=
  exists_pow_mul_norm_fourierTrig_le (hf.of_le (by exact_mod_cast le_top)) hper

/-- **Coexistence correspondence (odd to even)**: given any nonzero smooth `2π`-periodic odd
eigenfunction `wOdd` of `\mathrm{I}_a` with `E > 0`, the cosine series
`wEven(τ) = (a / E) sinCoeff wOdd 1 + ∑' n, sinCoeff wOdd (n + 1) cos((n + 1)τ)`
is a nonzero smooth `2π`-periodic even eigenfunction of `\mathrm{I}_a` with eigenvalue `E`
and matching coefficients. -/
theorem inceOp_odd_to_even_coexistence (a : ℝ) {wOdd : ℝ → ℂ}
    (hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) wOdd) (hw_per : Function.Periodic wOdd (2 * Real.pi))
    (hw_odd : ∀ τ : ℝ, wOdd (-τ) = -wOdd τ) (hw_ne : ∃ τ : ℝ, wOdd τ ≠ 0) {E : ℝ} (hE : 0 < E)
    (hw_eig : ∀ τ : ℝ, inceOp a wOdd τ = (E : ℂ) * wOdd τ) :
    let d0 : ℂ := ((a / E : ℝ) : ℂ) * sinCoeff wOdd 1
    let wEven : ℝ → ℂ := fun τ ↦
      d0 + ∑' n : ℕ, sinCoeff wOdd (n + 1) * (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ)
    ContDiff ℝ (∞ : WithTop ℕ∞) wEven ∧ Function.Periodic wEven (2 * Real.pi) ∧
      (∀ τ : ℝ, wEven (-τ) = wEven τ) ∧ (∃ τ : ℝ, wEven τ ≠ 0) ∧
      constCoeff wEven = d0 ∧ (∀ n : ℕ, cosCoeff wEven (n + 1) = sinCoeff wOdd (n + 1)) ∧
      (∀ τ : ℝ, inceOp a wEven τ = (E : ℂ) * wEven τ) := by
  let d0 : ℂ := ((a / E : ℝ) : ℂ) * sinCoeff wOdd 1
  let c : ℕ → ℂ := fun n ↦ sinCoeff wOdd (n + 1)
  let wEven : ℝ → ℂ := fun τ ↦ d0 + ∑' n : ℕ, c n * (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ)
  have hc_decay : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (n + 1 : ℝ) ^ p * ‖c n‖ ≤ C := fun p ↦
    let ⟨C, hC0, hC⟩ := rapid_decay_fourierTrig hw_cd hw_per p; ⟨C, hC0, fun n ↦ (hC n).1⟩
  have hsum_cd : ContDiff ℝ (∞ : WithTop ℕ∞)
      fun τ : ℝ ↦ ∑' n : ℕ, c n * (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ) :=
    contDiff_tsum_trig hc_decay (fun n τ ↦ (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ))
      (fun n ↦ (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp
        (contDiff_const.mul contDiff_id))).of_le le_top)
      (fun k n τ ↦ norm_iteratedDeriv_cos_nat_le (n + 1) k τ)
  have hwEven_cd : ContDiff ℝ (∞ : WithTop ℕ∞) wEven := contDiff_const.add hsum_cd
  have hwEven_per : Function.Periodic wEven (2 * Real.pi) := fun τ ↦ by
    simp only [wEven, mul_add, Real.cos_add_nat_mul_two_pi]
  have hwEven_even : ∀ τ : ℝ, wEven (-τ) = wEven τ := fun τ ↦ by
    simp only [wEven, mul_neg, Real.cos_neg]
  have hc_sum := rapid_decay_summable hc_decay
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hconst_eq : constCoeff wEven = d0 := by
    have htsum_int := intervalIntegral_tsum_of_uniform_bound
      (F := fun n τ ↦ c n * (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ))
      (fun n ↦ by fun_prop) hc_sum fun n τ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    have hzero : (∑' n : ℕ, ∫ τ in (0 : ℝ)..2 * Real.pi,
        c n * (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ)) = 0 := by
      simp_rw [intervalIntegral.integral_const_mul, integral_cos_nat_zero_two_pi (Nat.succ_pos _),
        mul_zero, tsum_zero]
    rw [constCoeff, show wEven = fun τ ↦ d0 + ∑' n : ℕ, c n *
        (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ) from rfl, intervalIntegral.integral_add
      intervalIntegrable_const (hsum_cd.continuous.intervalIntegrable _ _), htsum_int, hzero,
      add_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast; field_simp [hpi_ne]
  have hcos_eq : ∀ k : ℕ, cosCoeff wEven (k + 1) = c k := fun k ↦ by
    have hpt : (fun τ : ℝ ↦ wEven τ * (Real.cos (((k + 1 : ℕ) : ℝ) * τ) : ℂ)) =
        fun τ ↦ d0 * (Real.cos (((k + 1 : ℕ) : ℝ) * τ) : ℂ) + ∑' n : ℕ, c n *
          ((Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ) * (Real.cos (((k + 1 : ℕ) : ℝ) * τ) : ℂ)) := by
      ext τ; dsimp only [wEven]; rw [add_mul, ← tsum_mul_right]; congr 1
      exact tsum_congr fun n ↦ by ring
    have hint2 : IntervalIntegrable (fun τ : ℝ ↦ ∑' n : ℕ, c n * ((Real.cos (((n + 1 : ℕ) : ℝ) *
        τ) : ℂ) * (Real.cos (((k + 1 : ℕ) : ℝ) * τ) : ℂ))) volume 0 (2 * Real.pi) := by
      rw [show (fun τ : ℝ ↦ ∑' n : ℕ, c n * ((Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ) *
            (Real.cos (((k + 1 : ℕ) : ℝ) * τ) : ℂ))) = fun τ ↦ (∑' n : ℕ, c n *
          (Real.cos (((n + 1 : ℕ) : ℝ) * τ) : ℂ)) * (Real.cos (((k + 1 : ℕ) : ℝ) * τ) : ℂ) from
        funext fun τ ↦ by rw [← tsum_mul_right]; exact tsum_congr fun n ↦ by ring]
      exact (hsum_cd.continuous.mul (by fun_prop)).intervalIntegrable _ _
    have hsum_eval := integral_tsum_orthog hc_sum (φ := fun n τ ↦ Real.cos (((n + 1 : ℕ) : ℝ) * τ))
      (fun n ↦ by fun_prop) (fun n τ ↦ Real.abs_cos_le_one _) k fun n ↦ by
        simpa [Nat.succ_inj] using integral_cos_nat_mul_cos_nat (Nat.succ_pos n) (Nat.succ_pos k)
    rw [cosCoeff, hpt,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) hint2,
      intervalIntegral.integral_const_mul, integral_cos_nat_zero_two_pi (Nat.succ_pos k),
      mul_zero, zero_add, hsum_eval, mul_comm (c k), ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]
  have hwEven_ne : ∃ τ : ℝ, wEven τ ≠ 0 := by
    by_contra hall; push Not at hall; obtain ⟨τ, hτ⟩ := hw_ne
    exact hτ (eq_zero_of_odd_of_forall_sinCoeff_eq_zero hw_cd.continuous hw_per hw_odd (fun n ↦ by
      change c n = 0; rw [← hcos_eq n, cosCoeff]; simp [hall]) τ)
  have heig_diff : ∀ τ : ℝ, inceOp a wEven τ = (E : ℂ) * wEven τ := by
    let g : ℝ → ℂ := fun τ ↦ inceOp a wEven τ - (E : ℂ) * wEven τ
    have hw2 := contDiff_two_of_infty hwEven_cd
    have hg_const0 : constCoeff g = 0 := by
      rw [show constCoeff g = constCoeff (inceOp a wEven) -
          constCoeff (fun τ ↦ (E : ℂ) * wEven τ) from constCoeff_sub_smul hw2 a E,
        constCoeff_inceOp a hw2 hwEven_per, constCoeff_smul, hconst_eq, hcos_eq 0]
      dsimp only [d0, c]; push_cast; field_simp [hE.ne']; ring
    have hg_cos0 : ∀ n : ℕ, cosCoeff g (n + 1) = 0 := fun n ↦ by
      have hsub : cosCoeff g (n + 1) = cosCoeff (inceOp a wEven) (n + 1) -
          cosCoeff (fun τ ↦ (E : ℂ) * wEven τ) (n + 1) := by
        dsimp only [g, cosCoeff]
        rw [coeff_sub_smul_aux hw2 a E (fun τ ↦ Real.cos (((n + 1 : ℕ) : ℝ) * τ)) (by fun_prop)]
        ring
      rw [hsub, cosCoeff_inceOp_eq_inceAction a hw2 hwEven_per n,
        show (fun m ↦ cosCoeff wEven (m + 1)) = c from funext hcos_eq, cosCoeff_smul, hcos_eq n]
      have hodd_seq := (sinSeqLp_eigenvector_of_odd a (contDiff_two_of_infty hw_cd)
        hw_per hw_odd hw_ne hw_eig).2 n
      rw [sinSeqLp_coeFun] at hodd_seq; dsimp only [c]; rw [hodd_seq, sub_self]
    exact fun τ ↦ sub_eq_zero.mp (eq_zero_of_even_of_forall_cosCoeff_eq_zero
      (inceOp_sub_smul_contDiff hwEven_cd a (E : ℂ)).continuous
      (inceOp_sub_smul_periodic hw2 hwEven_per a (E : ℂ))
      (fun t ↦ by rw [inceOp_even hw2 hwEven_even a t, hwEven_even t])
      hg_const0 hg_cos0 τ)
  exact ⟨hwEven_cd, hwEven_per, hwEven_even, hwEven_ne, hconst_eq, hcos_eq, heig_diff⟩

/-- **Coexistence correspondence (even to odd)**: given any nonzero smooth `2π`-periodic even
eigenfunction `wEven` of `\mathrm{I}_a` with `E > 0`, the sine series
`wOdd(τ) = ∑' n, cosCoeff wEven (n + 1) sin((n + 1)τ)`
is a nonzero smooth `2π`-periodic odd eigenfunction of `\mathrm{I}_a` with eigenvalue `E`
and matching coefficients. -/
theorem inceOp_even_to_odd_coexistence (a : ℝ) {wEven : ℝ → ℂ}
    (hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) wEven) (hw_per : Function.Periodic wEven (2 * Real.pi))
    (hw_even : ∀ τ : ℝ, wEven (-τ) = wEven τ) (hw_ne : ∃ τ : ℝ, wEven τ ≠ 0) {E : ℝ} (hE : 0 < E)
    (hw_eig : ∀ τ : ℝ, inceOp a wEven τ = (E : ℂ) * wEven τ) :
    let wOdd : ℝ → ℂ := fun τ ↦
      ∑' n : ℕ, cosCoeff wEven (n + 1) * (Real.sin (((n + 1 : ℕ) : ℝ) * τ) : ℂ)
    ContDiff ℝ (∞ : WithTop ℕ∞) wOdd ∧ Function.Periodic wOdd (2 * Real.pi) ∧
      (∀ τ : ℝ, wOdd (-τ) = -wOdd τ) ∧ (∃ τ : ℝ, wOdd τ ≠ 0) ∧
      (∀ n : ℕ, sinCoeff wOdd (n + 1) = cosCoeff wEven (n + 1)) ∧
      (∀ τ : ℝ, inceOp a wOdd τ = (E : ℂ) * wOdd τ) := by
  let c : ℕ → ℂ := fun n ↦ cosCoeff wEven (n + 1)
  let wOdd : ℝ → ℂ := fun τ ↦ ∑' n : ℕ, c n * (Real.sin (((n + 1 : ℕ) : ℝ) * τ) : ℂ)
  have hc_decay : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (n + 1 : ℝ) ^ p * ‖c n‖ ≤ C := fun p ↦
    let ⟨C, hC0, hC⟩ := rapid_decay_fourierTrig hw_cd hw_per p; ⟨C, hC0, fun n ↦ (hC n).2⟩
  have hwOdd_cd : ContDiff ℝ (∞ : WithTop ℕ∞) wOdd :=
    contDiff_tsum_trig hc_decay (fun n τ ↦ (Real.sin (((n + 1 : ℕ) : ℝ) * τ) : ℂ))
      (fun n ↦ (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id))).of_le le_top)
      (fun k n τ ↦ norm_iteratedDeriv_sin_nat_le (n + 1) k τ)
  have hwOdd_per : Function.Periodic wOdd (2 * Real.pi) := fun τ ↦ by
    simp only [wOdd, mul_add, Real.sin_add_nat_mul_two_pi]
  have hwOdd_odd : ∀ τ : ℝ, wOdd (-τ) = -wOdd τ := fun τ ↦ by
    simp only [wOdd, mul_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, tsum_neg]
  have hc_sum := rapid_decay_summable hc_decay
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin_eq : ∀ k : ℕ, sinCoeff wOdd (k + 1) = c k := fun k ↦ by
    have hpt : (fun τ : ℝ ↦ wOdd τ * (Real.sin (((k + 1 : ℕ) : ℝ) * τ) : ℂ)) = fun τ ↦ ∑' n : ℕ,
        c n * ((Real.sin (((n + 1 : ℕ) : ℝ) * τ) : ℂ) * (Real.sin (((k + 1 : ℕ) : ℝ) * τ) : ℂ)) :=
      funext fun τ ↦ by dsimp only [wOdd]; rw [← tsum_mul_right]; exact tsum_congr fun n ↦ by ring
    have hsum_eval := integral_tsum_orthog hc_sum (φ := fun n τ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * τ))
      (fun n ↦ by fun_prop) (fun n τ ↦ Real.abs_sin_le_one _) k fun n ↦ by
        simpa [Nat.succ_inj] using integral_sin_nat_mul_sin_nat (Nat.succ_pos n) (Nat.succ_pos k)
    rw [sinCoeff, hpt, hsum_eval, mul_comm (c k), ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]
  have hwOdd_ne : ∃ τ : ℝ, wOdd τ ≠ 0 := by
    by_contra hall; push Not at hall
    have heig_ev := cosSeqLp_eigenvector_of_even a (contDiff_two_of_infty hw_cd) hw_per hw_even
      hw_ne (Complex.ofReal_ne_zero.mpr hE.ne') hw_eig
    apply heig_ev.2.1; ext n; simp only [cosSeqLp_apply, lp.coeFn_zero, Pi.zero_apply]
    change c n = 0; rw [← hsin_eq n, sinCoeff]; simp [hall]
  have heig_diff : ∀ τ : ℝ, inceOp a wOdd τ = (E : ℂ) * wOdd τ := by
    let g : ℝ → ℂ := fun τ ↦ inceOp a wOdd τ - (E : ℂ) * wOdd τ
    have hw2 := contDiff_two_of_infty hwOdd_cd
    have hg_sin0 : ∀ n : ℕ, sinCoeff g (n + 1) = 0 := fun n ↦ by
      have hsub : sinCoeff g (n + 1) = sinCoeff (inceOp a wOdd) (n + 1) -
          sinCoeff (fun τ ↦ (E : ℂ) * wOdd τ) (n + 1) := by
        dsimp only [g, sinCoeff]
        rw [coeff_sub_smul_aux hw2 a E (fun τ ↦ Real.sin (((n + 1 : ℕ) : ℝ) * τ)) (by fun_prop)]
        ring
      rw [hsub, sinCoeff_inceOp_eq_inceAction a hw2 hwOdd_per n,
        show (fun m ↦ sinCoeff wOdd (m + 1)) = c from funext hsin_eq, sinCoeff_smul, hsin_eq n]
      have hev_seq := (cosSeqLp_eigenvector_of_even a (contDiff_two_of_infty hw_cd)
        hw_per hw_even hw_ne (Complex.ofReal_ne_zero.mpr hE.ne') hw_eig).2.2 n
      rw [cosSeqLp_coeFun] at hev_seq; dsimp only [c]; rw [hev_seq, sub_self]
    exact fun τ ↦ sub_eq_zero.mp (eq_zero_of_odd_of_forall_sinCoeff_eq_zero
      (inceOp_sub_smul_contDiff hwOdd_cd a (E : ℂ)).continuous
      (inceOp_sub_smul_periodic hw2 hwOdd_per a (E : ℂ))
      (fun t ↦ by rw [inceOp_odd hw2 hwOdd_odd a t, hwOdd_odd t]; ring)
      hg_sin0 τ)
  exact ⟨hwOdd_cd, hwOdd_per, hwOdd_odd, hwOdd_ne, hsin_eq, heig_diff⟩

/-! ## 6. Main Section 4 Spectral Lower Bounds -/

/-- Every positive eigenvalue `E > 0` of `\mathrm{I}_a` on `C²` `2π`-periodic functions satisfies
`1 ≤ E`. -/
theorem inceOp_eigenvalue_ge_one_of_contDiff_two (a E : ℝ) (hE : 0 < E) {w : ℝ → ℂ}
    (hw_cd : ContDiff ℝ 2 w) (hw_per : Function.Periodic w (2 * Real.pi))
    (hw_ne : ∃ τ : ℝ, w τ ≠ 0) (hw_eig : ∀ τ : ℝ, inceOp a w τ = (E : ℂ) * w τ) : 1 ≤ E := by
  have hpart_ne : (∃ τ : ℝ, oddPart w τ ≠ 0) ∨ (∃ τ : ℝ, evenPart w τ ≠ 0) := by
    by_contra hboth; push Not at hboth; obtain ⟨τ, hτ⟩ := hw_ne
    exact hτ (by rw [← oddPart_add_evenPart w τ, hboth.1 τ, hboth.2 τ, add_zero])
  rcases hpart_ne with hodd_ne | heven_ne
  · obtain ⟨hc0, hc⟩ := sinSeqLp_eigenvector_of_odd a (oddPart_contDiff hw_cd)
      (oddPart_periodic hw_per) (oddPart_neg w) hodd_ne (inceOp_oddPart a hw_cd hw_eig)
    exact inceMatrix_real_eigenvalue_ge_one a E _ hc0 hc
  · obtain ⟨_, hc0, hc⟩ := cosSeqLp_eigenvector_of_even a (evenPart_contDiff hw_cd)
      (evenPart_periodic hw_per) (evenPart_neg w) heven_ne
      (Complex.ofReal_ne_zero.mpr hE.ne') (inceOp_evenPart a hw_cd hw_eig)
    exact inceMatrix_real_eigenvalue_ge_one a E _ hc0 hc

/-- Every positive eigenvalue `E > 0` of `\mathrm{I}_a` on smooth `2π`-periodic functions
satisfies `1 ≤ E`. -/
theorem inceOp_eigenvalue_ge_one (a E : ℝ) (hE : 0 < E) {w : ℝ → ℂ} (hw_cd : ContDiff ℝ ∞ w)
    (hw_per : Function.Periodic w (2 * Real.pi)) (hw_ne : ∃ τ : ℝ, w τ ≠ 0)
    (hw_eig : ∀ τ : ℝ, inceOp a w τ = (E : ℂ) * w τ) : 1 ≤ E :=
  inceOp_eigenvalue_ge_one_of_contDiff_two a E hE (hw_cd.of_le (by simp)) hw_per hw_ne hw_eig

/-- Every positive eigenvalue `E > 0` of `\mathrm{WH}_a` on `C²` `2π`-periodic functions satisfies
`1 ≤ E`. -/
theorem whittakerHill_eigenvalue_ge_one_of_contDiff_two (a E : ℝ) (hE : 0 < E) {u : ℝ → ℂ}
    (hu_cd : ContDiff ℝ 2 u) (hu_per : Function.Periodic u (2 * Real.pi))
    (hu_ne : ∃ τ : ℝ, u τ ≠ 0) (hu_eig : ∀ τ : ℝ, whittakerHillOp a u τ = (E : ℂ) * u τ) :
    1 ≤ E := by
  obtain ⟨τ₀, hτ₀⟩ := hu_ne
  exact inceOp_eigenvalue_ge_one_of_contDiff_two a E hE (hu_cd.mul (contDiff_exp_real_cos a))
    (fun τ ↦ by rw [hu_per τ, Real.cos_add_two_pi]) ⟨τ₀, mul_ne_zero hτ₀ (Complex.exp_ne_zero _)⟩
    (fun τ ↦ (whittakerHillOp_eq_iff_inceOp_eq a u hu_cd (E : ℂ) τ).mp (hu_eig τ))

/-- Every positive eigenvalue `E > 0` of `\mathrm{WH}_a` on smooth `2π`-periodic functions
satisfies `1 ≤ E`. -/
theorem whittakerHill_eigenvalue_ge_one (a E : ℝ) (hE : 0 < E) {u : ℝ → ℂ}
    (hu_cd : ContDiff ℝ ∞ u) (hu_per : Function.Periodic u (2 * Real.pi))
    (hu_ne : ∃ τ : ℝ, u τ ≠ 0) (hu_eig : ∀ τ : ℝ, whittakerHillOp a u τ = (E : ℂ) * u τ) :
    1 ≤ E :=
  whittakerHill_eigenvalue_ge_one_of_contDiff_two a E hE (hu_cd.of_le (by simp)) hu_per hu_ne hu_eig

private lemma circle_modeSchrodinger_polar_ge {γ : GeneratingCurve} {c : ℝ}
    (hκ : ∀ s, γ.kappa s = c) {m l : ℤ} {a φ : ℝ}
    (hφ : ∀ s : ℝ, (l : ℝ) * γ.q s - (m : ℝ) * γ.p s = c * a * Real.cos (c * s + φ) ∧
      (l : ℝ) * γ.p s + (m : ℝ) * γ.q s = c * a * Real.sin (c * s + φ))
    {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v) (hv_per : Function.Periodic v γ.ell)
    (hv_ne : ∃ s : ℝ, v s ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ s : ℝ, ((2 * c)⁻¹ : ℂ) * (-deriv (deriv v) s +
      (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s) ^ 2 +
        c * ((l : ℝ) * γ.q s - (m : ℝ) * γ.p s) : ℝ) * v s) = (lam : ℂ) * v s) :
    c / 2 ≤ lam := by
  obtain ⟨hc_pos, _⟩ := γ.mul_ell_eq_two_pi_of_kappa_eq hκ
  obtain ⟨hu_cd2, hu_per, hu_eig⟩ := whittakerHillOp_of_modeSchrodinger hκ hφ hv hv_per heig
  obtain ⟨s, hs⟩ := hv_ne
  have hu_ne : ∃ τ : ℝ, v ((τ - φ) / c) ≠ 0 :=
    ⟨c * s + φ, by simpa [add_sub_cancel_right, mul_div_cancel_left₀ _ hc_pos.ne'] using hs⟩
  have hmul := (le_div_iff₀ hc_pos).mp (whittakerHill_eigenvalue_ge_one_of_contDiff_two a
    (2 * lam / c) (div_pos (mul_pos two_pos hlam) hc_pos) hu_cd2 hu_per hu_ne hu_eig)
  linarith

/-- Zero-mode `(m, l) = (0, 0)` spectral lower bound on a circular generating curve of curvature
`c > 0`: any nonzero `C²` `γ.ell`-periodic solution of `-v'' / (2 c) = λ v` with `0 < λ` satisfies
`c / 2 ≤ λ`. -/
theorem circle_modeSchrodinger_zero_eigenvalue_ge {γ : GeneratingCurve} {c : ℝ}
    (hκ : ∀ s, γ.kappa s = c) {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v)
    (hv_per : Function.Periodic v γ.ell) (hv_ne : ∃ s : ℝ, v s ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ s : ℝ, ((2 * c)⁻¹ : ℂ) * (-deriv (deriv v) s) = (lam : ℂ) * v s) : c / 2 ≤ lam :=
  circle_modeSchrodinger_polar_ge (m := 0) (l := 0) (a := 0) (φ := 0) hκ (fun _ ↦ by simp) hv
    hv_per hv_ne hlam (fun s ↦ by simpa using heig s)

/-- Spectral lower bound on circular generating curves: for constant curvature `c > 0`, every
positive eigenvalue `λ > 0` of `modeSchrodinger γ m l` on `C²` `γ.ell`-periodic functions satisfies
`c / 2 ≤ λ`. -/
theorem circle_modeSchrodinger_eigenvalue_ge_of_contDiff_two {γ : GeneratingCurve} {c : ℝ}
    (hκ : ∀ s, γ.kappa s = c) (m l : ℤ) {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v)
    (hv_per : Function.Periodic v γ.ell) (hv_ne : ∃ s : ℝ, v s ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ s : ℝ, modeSchrodinger γ m l v s = (lam : ℂ) * v s) : c / 2 ≤ lam := by
  have heig' : ∀ s : ℝ, ((2 * c)⁻¹ : ℂ) * (-deriv (deriv v) s +
      (((l : ℝ) * γ.p s + (m : ℝ) * γ.q s) ^ 2 +
        c * ((l : ℝ) * γ.q s - (m : ℝ) * γ.p s) : ℝ) * v s) = (lam : ℂ) * v s :=
    fun s ↦ by simpa [modeSchrodinger_apply_eq, hκ s] using heig s
  by_cases hml : (m, l) = (0, 0)
  · rcases Prod.ext_iff.mp hml with ⟨rfl, rfl⟩
    exact circle_modeSchrodinger_zero_eigenvalue_ge hκ hv hv_per hv_ne hlam
      (fun s ↦ by simpa using heig' s)
  · obtain ⟨_, φ, hφ⟩ := γ.circle_tangent_polar hκ hml
    exact circle_modeSchrodinger_polar_ge hκ hφ hv hv_per hv_ne hlam heig'

/-- Smooth (`C^∞`) spectral lower bound on circular generating curves: for constant curvature
`c > 0`, every positive eigenvalue `λ > 0` of `modeSchrodinger γ m l` on smooth `γ.ell`-periodic
functions satisfies `c / 2 ≤ λ`. -/
theorem circle_modeSchrodinger_eigenvalue_ge {γ : GeneratingCurve} {c : ℝ}
    (hκ : ∀ s, γ.kappa s = c) (m l : ℤ) {v : ℝ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hv_per : Function.Periodic v γ.ell) (hv_ne : ∃ s : ℝ, v s ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    (heig : ∀ s : ℝ, modeSchrodinger γ m l v s = (lam : ℂ) * v s) : c / 2 ≤ lam :=
  circle_modeSchrodinger_eigenvalue_ge_of_contDiff_two hκ m l (hv.of_le (by simp)) hv_per hv_ne hlam
    heig

/-- `SmoothPeriodic1D` spectral lower bound on circular generating curves of constant curvature
`c > 0`. -/
theorem circle_modeSchrodinger_eigenvalue_ge_smooth {γ : GeneratingCurve} {c : ℝ}
    (hκ : ∀ s, γ.kappa s = c) (m l : ℤ) {v : SmoothPeriodic1D γ} (hv_ne : v ≠ 0) {lam : ℝ}
    (hlam : 0 < lam) (heig : v.modeSchrodinger γ m l = (lam : ℂ) • v) : c / 2 ≤ lam := by
  have hpt_ne : ∃ s : ℝ, v.toFun s ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (SmoothPeriodic1D.ext (funext hall))
  exact circle_modeSchrodinger_eigenvalue_ge hκ m l v.contDiff v.periodic hpt_ne hlam
    (fun s ↦ congrFun (congrArg SmoothPeriodic1D.toFun heig) s)

end Papers.arxiv_2110_06704
end
