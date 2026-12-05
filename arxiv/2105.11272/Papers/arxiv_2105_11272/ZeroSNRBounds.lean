module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang, "A Practical Consideration on Convex
Mutual Information", arXiv:2105.11272 (v1), https://arxiv.org/abs/2105.11272. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2105_11272.MutualInformation

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Zero-SNR Quadratic Upper Bound, Positivity, and Unit-SNR Lower Bound

This module formalizes the zero-SNR quadratic upper bound, strict positivity for positive SNR,
and an explicit rational lower bound at unit SNR for the low-level QPSK AWGN mutual information
$\mathcal{I}^L(\gamma)$.

## Main declarations

- `Papers.arxiv_2105_11272.integrable_id_gaussianReal_half`,
  `Papers.arxiv_2105_11272.integrable_sq_gaussianReal_half`,
  `Papers.arxiv_2105_11272.integral_sq_gaussianReal_half`,
  `Papers.arxiv_2105_11272.integral_const_gaussianReal_half`,
  `Papers.arxiv_2105_11272.integrable_pow_four_gaussianReal_half`: reusable integrability and
  moment lemmas for $\mathcal{N}(0, 1/2)$.
- `Papers.arxiv_2105_11272.qpskLowMutualInfo_le_sq`: quadratic zero-SNR upper bound
  $\mathcal{I}^L(\gamma) \le \frac{3}{2 \ln 2} \gamma^2$ for $\gamma \ge 0$.
- `Papers.arxiv_2105_11272.qpskLowMutualInfo_pos`: strict positivity
  $0 < \mathcal{I}^L(\gamma)$ for $\gamma > 0$.
- `Papers.arxiv_2105_11272.one_div_80000_lt_qpskLowMutualInfo_one`: explicit numerical lower
  bound $1 / 80000 < \mathcal{I}^L(1)$.

## Source correspondence

Formalizes the zero-SNR analytical bounds for $\mathcal{I}^L(\gamma)$ in Section I and Section II-A
of `arXiv:2105.11272v1` (`convex-09.tex`, Eqs. ``
and ``):

- Quadratic zero-SNR upper bound $\mathcal{I}^L(\gamma) \le \frac{3}{2\ln 2}\gamma^2$:
  `qpskLowMutualInfo_le_sq`.
- Strict positivity $0 < \mathcal{I}^L(\gamma)$ for $\gamma > 0$: `qpskLowMutualInfo_pos`.
- Explicit unit-SNR lower bound $1/80000 < \mathcal{I}^L(1)$:
  `one_div_80000_lt_qpskLowMutualInfo_one`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_11272

open MeasureTheory ProbabilityTheory Real Filter
open scoped ComplexOrder ENNReal NNReal Topology

/-! ### Part A: Zero-SNR Quadratic Upper Bound, Positivity, and Unit-SNR Lower Bound -/

section ZeroSNRBoundsPartA

private lemma log_two_add_half_le_log_one_add_exp (t : ℝ) :
    Real.log 2 + t / 2 ≤ Real.log (1 + Real.exp t) := by
  have hexp_pos : 0 < 2 * Real.exp (t / 2) := by positivity
  have hlog := Real.log_le_log hexp_pos (calc
    2 * Real.exp (t / 2) ≤ 2 * Real.exp (t / 2) * Real.cosh (t / 2) :=
      le_mul_of_one_le_right hexp_pos.le (Real.one_le_cosh (t / 2))
    _ = Real.exp (t / 2) * Real.exp (t / 2) + Real.exp (t / 2) * Real.exp (-(t / 2)) := by
      rw [Real.cosh_eq]; ring
    _ = 1 + Real.exp t := by
      rw [← Real.exp_add, ← Real.exp_add, add_halves, add_neg_cancel, Real.exp_zero, add_comm])
  rwa [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hlog

private lemma mul_cosh_sub_sinh_nonneg_of_nonneg {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ y * Real.cosh y - Real.sinh y := by
  let f : ℝ → ℝ := fun u ↦ u * Real.cosh u - Real.sinh u
  have hf : ∀ u : ℝ, HasDerivAt f (u * Real.sinh u) u := fun u ↦ by
    convert! ((hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)).sub (Real.hasDerivAt_sinh u) using 1
    simp
  have hmono : Monotone f := monotone_of_hasDerivAt_nonneg hf fun u ↦ by
    rcases le_total 0 u with hu | hu
    · exact mul_nonneg hu (Real.sinh_nonneg_iff.mpr hu)
    · exact mul_nonneg_of_nonpos_of_nonpos hu (Real.sinh_nonpos_iff.mpr hu)
  simpa [f] using hmono hy

/-- Quadratic upper bound $\ln \cosh y \le y^2 / 2$ for all $y \in \mathbb{R}$. -/
theorem log_cosh_le_sq_div_two (y : ℝ) : Real.log (Real.cosh y) ≤ y ^ 2 / 2 := by
  suffices h : ∀ u : ℝ, 0 ≤ u → Real.cosh u ≤ Real.exp (u ^ 2 / 2) by
    rcases le_total 0 y with hy | hy
    · have hlog := Real.log_le_log (Real.cosh_pos y) (h y hy); rwa [Real.log_exp] at hlog
    · have hlog := Real.log_le_log (Real.cosh_pos (-y)) (h (-y) (neg_nonneg.mpr hy))
      rwa [Real.cosh_neg, Real.log_exp, neg_sq] at hlog
  intro u hu
  let g : ℝ → ℝ := fun t ↦ -(Real.exp (-t ^ 2 / 2) * Real.cosh t)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by dsimp [g]; fun_prop)
      (f' := fun t ↦ Real.exp (-t ^ 2 / 2) * (t * Real.cosh t - Real.sinh t))
      (fun t _ ↦ ?_) fun t ht ↦ mul_nonneg (Real.exp_pos _).le
        (mul_cosh_sub_sinh_nonneg_of_nonneg (by simpa using ht : (0 : ℝ) < t).le)
    have hpoly : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-t) t := by
      convert! ((hasDerivAt_pow 2 t).neg.div_const 2) using 1; ring
    refine HasDerivAt.hasDerivWithinAt ?_
    convert! (hpoly.exp.mul (Real.hasDerivAt_cosh t)).neg using 1; ring
  have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  dsimp [g] at hle; norm_num at hle
  calc Real.cosh u = Real.exp (u ^ 2 / 2) * (Real.exp (-u ^ 2 / 2) * Real.cosh u) := by
        rw [← mul_assoc, ← Real.exp_add, show u ^ 2 / 2 + -u ^ 2 / 2 = 0 by ring,
          Real.exp_zero, one_mul]
    _ ≤ Real.exp (u ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = Real.exp (u ^ 2 / 2) := mul_one _

/-- Fourth-order lower bound $x^2 / 2 - x^4 / 12 \le \ln \cosh x$ for all $x \in \mathbb{R}$. -/
theorem sq_div_two_sub_pow_four_div_twelve_le_log_cosh (x : ℝ) :
    x ^ 2 / 2 - x ^ 4 / 12 ≤ Real.log (Real.cosh x) := by
  suffices h : ∀ u : ℝ, 0 ≤ u → u ^ 2 / 2 - u ^ 4 / 12 ≤ Real.log (Real.cosh u) by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have hneg := h (-x) (neg_nonneg.mpr hx); rw [Real.cosh_neg] at hneg
      rwa [show (-x) ^ 2 / 2 - (-x) ^ 4 / 12 = x ^ 2 / 2 - x ^ 4 / 12 by ring] at hneg
  intro u hu
  let f₅ : ℝ → ℝ := fun t ↦ t * Real.cosh t - (1 - t ^ 2 / 3) * Real.sinh t
  have hf₅_mono : Monotone f₅ := by
    refine monotone_of_hasDerivAt_nonneg
      (f' := fun t ↦ (t ^ 2 / 3) * Real.cosh t + (5 * t / 3) * Real.sinh t) (fun t ↦ ?_)
      fun t ↦ add_nonneg (mul_nonneg (by positivity) (Real.cosh_pos t).le) ?_
    · convert! ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
        ((((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 3))).mul
          (Real.hasDerivAt_sinh t)) using 1
      dsimp; ring
    · rcases le_total 0 t with ht | ht
      · exact mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr ht)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (Real.sinh_nonpos_iff.mpr ht)
  let f₄ : ℝ → ℝ := fun t ↦ Real.sinh t - (t - t ^ 3 / 3) * Real.cosh t
  have hf₄_mono : MonotoneOn f₄ (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by dsimp [f₄]; fun_prop)
      (f' := fun t ↦ t * f₅ t) (fun t _ ↦ ?_) fun t ht ↦ ?_
    · have hfull : HasDerivAt f₄ (t * f₅ t) t := by
        convert! (Real.hasDerivAt_sinh t).sub
          (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).mul
            (Real.hasDerivAt_cosh t)) using 1
        dsimp [f₅]; ring
      exact hfull.hasDerivWithinAt
    · have ht0 : 0 < t := by simpa using ht
      exact mul_nonneg ht0.le (by simpa [f₅] using hf₅_mono ht0.le)
  let f₃ : ℝ → ℝ := fun t ↦ Real.log (Real.cosh t) - (t ^ 2 / 2 - t ^ 4 / 12)
  have hf₃_mono : MonotoneOn f₃ (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (ContinuousOn.sub (Continuous.continuousOn
        (Real.continuous_cosh.log fun t ↦ (Real.cosh_pos t).ne')) (by fun_prop))
      (f' := fun t ↦ f₄ t / Real.cosh t) (fun t _ ↦ ?_) fun t ht ↦ ?_
    · have hfull : HasDerivAt f₃ (f₄ t / Real.cosh t) t := by
        convert! ((Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne').sub
          (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 4 t).div_const 12)) using 1
        have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'; dsimp [f₄]; field_simp [hc]; ring
      exact hfull.hasDerivWithinAt
    · have ht0 : 0 < t := by simpa using ht
      exact div_nonneg (by simpa [f₄] using hf₄_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht0.le ht0.le)
        (Real.cosh_pos t).le
  have hle : f₃ 0 ≤ f₃ u := hf₃_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hu hu
  dsimp [f₃] at hle; norm_num at hle; linarith

/-- Integrability of the identity function under $\mathcal{N}(0, 1/2)$. -/
theorem integrable_id_gaussianReal_half :
    Integrable (fun z : ℝ ↦ z) (gaussianReal 0 (1 / 2 : ℝ≥0)) :=
  (memLp_id_gaussianReal (μ := 0) (v := (1 / 2 : ℝ≥0)) 1).integrable le_rfl

/-- Integrability of $z \mapsto z^2$ under $\mathcal{N}(0, 1/2)$. -/
theorem integrable_sq_gaussianReal_half :
    Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  simpa using (memLp_id_gaussianReal (μ := 0) (v := (1 / 2 : ℝ≥0)) 2).integrable_sq

/-- Second moment $\int z^2 \, d\mathcal{N}(0, 1/2)(z) = 1/2$. -/
theorem integral_sq_gaussianReal_half :
    ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 (1 / 2 : ℝ≥0) = 1 / 2 := by
  rw [TauCeti.Probability.integral_sq_gaussianReal]; norm_num

/-- Integral of a constant under $\mathcal{N}(0, 1/2)$. -/
theorem integral_const_gaussianReal_half (c : ℝ) :
    ∫ _ : ℝ, c ∂gaussianReal 0 (1 / 2 : ℝ≥0) = c := by
  rw [integral_const, Measure.real, (measure_univ : gaussianReal 0 (1 / 2 : ℝ≥0) Set.univ = 1),
    ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- Integrability of $v \mapsto v^4$ under $\mathcal{N}(0, 1/2)$. -/
theorem integrable_pow_four_gaussianReal_half :
    Integrable (fun v : ℝ ↦ v ^ 4) (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  refine (((integrable_exp_mul_gaussianReal 1).add
    (integrable_exp_mul_gaussianReal (-1))).const_mul 24).mono' (by fun_prop)
    (ae_of_all _ fun v ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
  have hpow4 : ∀ z : ℝ, 0 ≤ z → z ^ 4 ≤ 24 * Real.exp z := fun z hz ↦ by
    have hsum := Real.sum_le_exp_of_nonneg hz 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
      Nat.factorial_succ, Nat.reduceMul] at hsum
    linarith [show (0 : ℝ) ≤ z ^ 2 / 2 by positivity, show (0 : ℝ) ≤ z ^ 3 / 6 by positivity]
  rcases le_total 0 v with hv | hv
  · have hle := hpow4 v hv
    rw [show v = 1 * v by ring] at hle; linarith [Real.exp_pos ((-1) * v)]
  · have hle := hpow4 (-v) (neg_nonneg.mpr hv)
    rw [neg_pow, show (-1 : ℝ) ^ 4 = 1 by norm_num, one_mul, show -v = (-1) * v by ring] at hle
    linarith [Real.exp_pos (1 * v)]

/-- Quadratic zero-SNR upper bound on low-level QPSK mutual information: for all $\gamma \ge 0$,
$\mathcal{I}^L(\gamma) \le \frac{3}{2 \ln 2} \gamma^2$. -/
theorem qpskLowMutualInfo_le_sq {γ : ℝ} (hγ : 0 ≤ γ) :
    qpskLowMutualInfo γ ≤ (3 / (2 * Real.log 2)) * γ ^ 2 := by
  rw [qpskLowMutualInfo_eq_realGaussian hγ]
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  let ν : Measure (ℝ × ℝ) := μ₀.prod μ₀
  let s : ℝ := Real.sqrt γ
  have hs2 : s ^ 2 = γ := Real.sq_sqrt hγ
  let G : ℝ × ℝ → ℝ := fun p ↦
    Real.logb 2 (1 + Real.cosh (2 * s * p.2) / Real.cosh (2 * s * p.1 + 2 * γ))
  let φ₁ : ℝ → ℝ := fun u ↦ -((2 * s * u + 2 * γ) ^ 2) / (4 * Real.log 2)
  let φ₂ : ℝ → ℝ := fun v ↦ ((2 * s * v) ^ 2 / 2 - (2 * s * v) ^ 4 / 12) / (2 * Real.log 2)
  let F : ℝ × ℝ → ℝ := fun p ↦ 1 + φ₁ p.1 + φ₂ p.2
  have hpoint : ∀ p : ℝ × ℝ, F p ≤ G p := fun p ↦ by
    set X : ℝ := 2 * s * p.1 + 2 * γ; set Y : ℝ := 2 * s * p.2
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 := log_two_add_half_le_log_one_add_exp (Real.log (Real.cosh Y) - Real.log (Real.cosh X))
    rw [show Real.log (1 + Real.exp (Real.log (Real.cosh Y) - Real.log (Real.cosh X))) =
        Real.log (1 + Real.cosh Y / Real.cosh X) by
      congr 2; rw [Real.exp_sub, Real.exp_log (Real.cosh_pos Y), Real.exp_log (Real.cosh_pos X)]]
      at h1
    have h2 := log_cosh_le_sq_div_two X; have h3 := sq_div_two_sub_pow_four_div_twelve_le_log_cosh Y
    rw [show F p = (Real.log 2 + ((Y ^ 2 / 2 - Y ^ 4 / 12) - X ^ 2 / 2) / 2) / Real.log 2 by
      dsimp [F, φ₁, φ₂, X, Y]; field_simp [hlog2_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
  have hint_v4 : Integrable (fun v : ℝ ↦ v ^ 4) μ₀ := integrable_pow_four_gaussianReal_half
  have hint_φ₁ : Integrable φ₁ μ₀ := by
    rw [show φ₁ = fun u : ℝ ↦ (-4 * s ^ 2 * u ^ 2 - 8 * s * γ * u - 4 * γ ^ 2) / (4 * Real.log 2)
      by ext u; dsimp [φ₁]; ring]
    exact (((integrable_sq_gaussianReal_half.const_mul (-4 * s ^ 2)).sub
      (integrable_id_gaussianReal_half.const_mul (8 * s * γ))).sub
      (integrable_const (4 * γ ^ 2))).div_const (4 * Real.log 2)
  have hint_φ₂ : Integrable φ₂ μ₀ := by
    rw [show φ₂ = fun v : ℝ ↦ (2 * s ^ 2 * v ^ 2 - (4 / 3 : ℝ) * s ^ 4 * v ^ 4) / (2 * Real.log 2)
      by ext v; dsimp [φ₂]; ring]
    exact ((integrable_sq_gaussianReal_half.const_mul (2 * s ^ 2)).sub
      (hint_v4.const_mul ((4 / 3 : ℝ) * s ^ 4))).div_const (2 * Real.log 2)
  have ha1 := hint_φ₁.comp_fst μ₀
  have ha2 := hint_φ₂.comp_snd μ₀
  have h1a1 : Integrable (fun p : ℝ × ℝ ↦ 1 + φ₁ p.1) ν := (integrable_const (1 : ℝ)).add ha1
  have hint_G : Integrable G ν := by
    refine ((((integrable_const (Real.log 3)).add
      ((integrable_id_gaussianReal_half.norm.comp_snd μ₀).const_mul (2 * s))).add
      ((integrable_id_gaussianReal_half.norm.comp_fst μ₀).const_mul (2 * s))).add
      (integrable_const (2 * γ))).div_const (Real.log 2) |>.mono'
      ((Measurable.log (by fun_prop)).div_const (Real.log 2) :
        Measurable G).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have hG0 : 0 ≤ G p := Real.logb_nonneg one_lt_two
      (by linarith [div_pos (Real.cosh_pos (2 * s * p.2)) (Real.cosh_pos (2 * s * p.1 + 2 * γ))])
    rw [Real.norm_of_nonneg hG0]; dsimp [G]; rw [Real.logb]
    refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
    have hs0 : 0 ≤ 2 * s := by positivity
    have hratio : Real.cosh (2 * s * p.2) / Real.cosh (2 * s * p.1 + 2 * γ) ≤
        2 * Real.exp (2 * s * |p.2| + 2 * s * |p.1| + 2 * γ) := by
      rw [div_le_iff₀ (Real.cosh_pos _)]
      have hc1 : Real.cosh (2 * s * p.2) ≤ Real.exp (2 * s * |p.2|) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self p.2) hs0),
          Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (neg_le_abs p.2) hs0] :
            -(2 * s * p.2) ≤ 2 * s * |p.2|)]
      have hc2 : (1 / 2 : ℝ) * Real.exp (-(2 * s * |p.1| + 2 * γ)) ≤
          Real.cosh (2 * s * p.1 + 2 * γ) := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.mpr
          (by linarith [mul_le_mul_of_nonneg_left (neg_le_abs p.1) hs0] :
            -(2 * s * |p.1| + 2 * γ) ≤ 2 * s * p.1 + 2 * γ),
          Real.exp_pos (-(2 * s * p.1 + 2 * γ))]
      have hm : 2 * Real.exp (2 * s * |p.2| + 2 * s * |p.1| + 2 * γ) *
          ((1 / 2 : ℝ) * Real.exp (-(2 * s * |p.1| + 2 * γ))) = Real.exp (2 * s * |p.2|) := by
        rw [show 2 * Real.exp (2 * s * |p.2| + 2 * s * |p.1| + 2 * γ) *
            ((1 / 2 : ℝ) * Real.exp (-(2 * s * |p.1| + 2 * γ))) = Real.exp (2 * s * |p.2| +
              2 * s * |p.1| + 2 * γ) * Real.exp (-(2 * s * |p.1| + 2 * γ)) by ring,
          ← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (2 * s * |p.2| + 2 * s * |p.1| + 2 * γ)]
    have hlog := Real.log_le_log (by positivity)
      (by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * s * |p.2| + 2 * s * |p.1| + 2 * γ)] :
        1 + Real.cosh (2 * s * p.2) / Real.cosh (2 * s * p.1 + 2 * γ) ≤
          3 * Real.exp (2 * s * |p.2| + 2 * s * |p.1| + 2 * γ))
    rwa [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp, ← add_assoc, ← add_assoc]
      at hlog
  have hint_le := integral_mono (h1a1.add ha2) hint_G hpoint
  have hv4 : ∫ v : ℝ, v ^ 4 ∂μ₀ = 3 / 4 := by
    have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal (0 : ℝ) (1 / 2 : ℝ≥0)
    simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h4; linarith
  have hIφ₁ : ∫ p : ℝ × ℝ, φ₁ p.1 ∂ν = -(γ + 2 * γ ^ 2) / (2 * Real.log 2) := by
    rw [integral_prod (fun p : ℝ × ℝ ↦ φ₁ p.1) ha1]
    simp_rw [integral_const, Measure.real, (measure_univ : μ₀ Set.univ = 1), ENNReal.toReal_one,
      smul_eq_mul, one_mul]
    have ha := integrable_sq_gaussianReal_half.const_mul (-4 * s ^ 2)
    have hb := integrable_id_gaussianReal_half.const_mul (8 * s * γ)
    rw [show (∫ u : ℝ, φ₁ u ∂μ₀) =
        ∫ u : ℝ, ((-4 * s ^ 2 * u ^ 2 - 8 * s * γ * u) - 4 * γ ^ 2) * (4 * Real.log 2)⁻¹ ∂μ₀
        from integral_congr_ae (ae_of_all _ fun u ↦ by dsimp [φ₁]; ring),
      integral_mul_const,
      integral_sub (f := fun u : ℝ ↦ -4 * s ^ 2 * u ^ 2 - 8 * s * γ * u)
        (g := fun _ : ℝ ↦ 4 * γ ^ 2) (ha.sub hb) (integrable_const (4 * γ ^ 2)),
      integral_sub (f := fun u : ℝ ↦ -4 * s ^ 2 * u ^ 2) (g := fun u : ℝ ↦ 8 * s * γ * u) ha hb,
      integral_const_mul, integral_const_mul, integral_const_gaussianReal_half,
      integral_id_gaussianReal, integral_sq_gaussianReal_half, hs2]; ring
  have hIφ₂ : ∫ p : ℝ × ℝ, φ₂ p.2 ∂ν = (γ - γ ^ 2) / (2 * Real.log 2) := by
    rw [integral_prod_symm (fun p : ℝ × ℝ ↦ φ₂ p.2) ha2]
    simp_rw [integral_const, Measure.real, (measure_univ : μ₀ Set.univ = 1), ENNReal.toReal_one,
      smul_eq_mul, one_mul]
    have hs4 : s ^ 4 = γ ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
    rw [show (∫ v : ℝ, φ₂ v ∂μ₀) =
        ∫ v : ℝ, (2 * s ^ 2 * v ^ 2 - (4 / 3 : ℝ) * s ^ 4 * v ^ 4) * (2 * Real.log 2)⁻¹ ∂μ₀
        from integral_congr_ae (ae_of_all _ fun v ↦ by dsimp [φ₂]; ring),
      integral_mul_const,
      integral_sub (f := fun v : ℝ ↦ 2 * s ^ 2 * v ^ 2)
        (g := fun v : ℝ ↦ (4 / 3 : ℝ) * s ^ 4 * v ^ 4)
        (integrable_sq_gaussianReal_half.const_mul (2 * s ^ 2))
        (hint_v4.const_mul ((4 / 3 : ℝ) * s ^ 4)),
      integral_const_mul, integral_const_mul, integral_sq_gaussianReal_half, hv4, hs2, hs4]; ring
  change ∫ p : ℝ × ℝ, F p ∂ν ≤ _ at hint_le
  rw [show (∫ p : ℝ × ℝ, F p ∂ν) = 1 - (3 / (2 * Real.log 2)) * γ ^ 2 by
    change ∫ p : ℝ × ℝ, (1 + φ₁ p.1) + φ₂ p.2 ∂ν = _
    rw [integral_add h1a1 ha2, integral_add (integrable_const (1 : ℝ)) ha1, integral_const,
      Measure.real, (measure_univ : ν Set.univ = 1), ENNReal.toReal_one, smul_eq_mul, one_mul,
      hIφ₁, hIφ₂]; ring] at hint_le
  linarith

private lemma log_two_sub_binary_entropy_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 / 4 : ℝ) * (a - b) ^ 2 / (a + b) ≤
      ((a + b) / 2) * Real.log 2 -
        (1 / 2 : ℝ) * (a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b)) := by
  have hab : 0 < a + b := add_pos ha hb
  let δ : ℝ := (a - b) / (a + b)
  have hδ_lt_one : δ < 1 := (div_lt_one hab).mpr (by linarith)
  have h1pδ : 1 + δ = 2 * a / (a + b) := by dsimp [δ]; field_simp [hab.ne']; ring
  have h1mδ : 1 - δ = 2 * b / (a + b) := by dsimp [δ]; field_simp [hab.ne']; ring
  have ha_log : a * Real.log ((a + b) / a) =
      ((a + b) / 2) * ((1 + δ) * (Real.log 2 - Real.log (1 + δ))) := by
    rw [show (a + b) / a = 2 / (1 + δ) by rw [h1pδ]; field_simp [hab.ne', ha.ne'],
      Real.log_div (by norm_num) (by rw [h1pδ]; positivity)]
    have ha_eq : a = ((a + b) / 2) * (1 + δ) := by rw [h1pδ]; field_simp [hab.ne']
    (conv_lhs => lhs; rw [ha_eq]); ring
  have hb_log : b * Real.log ((a + b) / b) =
      ((a + b) / 2) * ((1 - δ) * (Real.log 2 - Real.log (1 - δ))) := by
    rw [show (a + b) / b = 2 / (1 - δ) by rw [h1mδ]; field_simp [hab.ne', hb.ne'],
      Real.log_div (by norm_num) (by rw [h1mδ]; positivity)]
    have hb_eq : b = ((a + b) / 2) * (1 - δ) := by rw [h1mδ]; field_simp [hab.ne']
    (conv_lhs => lhs; rw [hb_eq]); ring
  rw [show ((a + b) / 2) * Real.log 2 -
      (1 / 2 : ℝ) * (a * Real.log ((a + b) / a) + b * Real.log ((a + b) / b)) =
      ((a + b) / 4) * ((1 + δ) * Real.log (1 + δ) + (1 - δ) * Real.log (1 - δ)) by
      rw [ha_log, hb_log]; ring,
    show (1 / 4 : ℝ) * (a - b) ^ 2 / (a + b) = ((a + b) / 4) * δ ^ 2 by
      dsimp [δ]; field_simp [hab.ne']]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  suffices h : ∀ t : ℝ, 0 ≤ t → t < 1 →
      t ^ 2 ≤ (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) by
    rcases le_total 0 δ with hδ | hδ
    · exact h δ hδ hδ_lt_one
    · have hneg := h (-δ) (neg_nonneg.mpr hδ)
        (by linarith [((lt_div_iff₀ hab).mpr (by linarith) : -1 < δ)])
      have heq2 : (1 + -δ) * Real.log (1 + -δ) + (1 - -δ) * Real.log (1 - -δ) =
          (1 + δ) * Real.log (1 + δ) + (1 - δ) * Real.log (1 - δ) := by ring_nf
      linarith [neg_sq δ]
  intro t ht0 ht1
  let η : ℝ → ℝ := fun z ↦ Real.log (1 + z) - Real.log (1 - z) - 2 * z
  have hη_mono : MonotoneOn η (Set.Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
      (ContinuousOn.sub (ContinuousOn.sub
        (ContinuousOn.log (by fun_prop) fun z hz ↦ by linarith [hz.1])
        (ContinuousOn.log (by fun_prop) fun z hz ↦ by linarith [hz.2])) (by fun_prop))
      (f' := fun z ↦ 2 * z ^ 2 / (1 - z ^ 2)) (fun z hz ↦ ?_) fun z hz ↦ ?_
    · rw [interior_Ico] at hz
      have hz1 : 1 + z ≠ 0 := by linarith [hz.1]
      have hz2 : 1 - z ≠ 0 := by linarith [hz.2]
      refine HasDerivAt.hasDerivWithinAt ?_
      convert! ((((hasDerivAt_const z 1).add (hasDerivAt_id z)).log hz1).sub
        (((hasDerivAt_const z 1).sub (hasDerivAt_id z)).log hz2)).sub
        ((hasDerivAt_id z).const_mul 2) using 1
      have h1z2 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
      dsimp; field_simp [hz1, hz2, h1z2]; ring
    · rw [interior_Ico] at hz
      have h1z2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      positivity
  let ψ : ℝ → ℝ := fun z ↦ (1 + z) * Real.log (1 + z) + (1 - z) * Real.log (1 - z) - z ^ 2
  have hψ_mono : MonotoneOn ψ (Set.Ico 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico (0 : ℝ) 1)
      (ContinuousOn.sub (ContinuousOn.add
        (ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun z hz ↦ by
          linarith [hz.1]))
        (ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun z hz ↦ by
          linarith [hz.2]))) (by fun_prop))
      (f' := η) (fun z hz ↦ ?_) fun z hz ↦ ?_
    · rw [interior_Ico] at hz
      have hz1 : 1 + z ≠ 0 := by linarith [hz.1]
      have hz2 : 1 - z ≠ 0 := by linarith [hz.2]
      refine HasDerivAt.hasDerivWithinAt ?_
      convert! ((((hasDerivAt_const z 1).add (hasDerivAt_id z)).mul
          (((hasDerivAt_const z 1).add (hasDerivAt_id z)).log hz1)).add
        (((hasDerivAt_const z 1).sub (hasDerivAt_id z)).mul
          (((hasDerivAt_const z 1).sub (hasDerivAt_id z)).log hz2))).sub
        (hasDerivAt_pow 2 z) using 1
      dsimp [η]; field_simp [hz1, hz2]; ring
    · rw [interior_Ico] at hz
      simpa [η] using hη_mono ⟨le_rfl, zero_lt_one⟩ ⟨hz.1.le, hz.2⟩ hz.1.le
  have hle : ψ 0 ≤ ψ t := hψ_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp [ψ] at hle; norm_num at hle; linarith

private def qpskLowIntegrand (A σ : ℝ) (y : ℂ) : ℝ :=
  (1 / 2 : ℝ) * (qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y -
    (qpskLowCondPDFReal A σ false y * qpskLowLogRatio A σ false y +
      qpskLowCondPDFReal A σ true y * qpskLowLogRatio A σ true y))

private lemma continuous_qpskLowIntegrand (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (qpskLowIntegrand A σ) := by
  have hpdf : ∀ vL : Bool, Continuous (qpskLowCondPDFReal A σ vL) := fun vL ↦ by
    rw [show qpskLowCondPDFReal A σ vL = fun y ↦ (1 / 2 : ℝ) *
        ((1 / (Real.pi * σ ^ 2)) * Real.exp (-‖y - qpskMap A vL false‖ ^ 2 / σ ^ 2) +
          (1 / (Real.pi * σ ^ 2)) * Real.exp (-‖y - qpskMap A vL true‖ ^ 2 / σ ^ 2)) by
      ext y
      rw [qpskLowCondPDFReal_def, complexGaussian1DPDFReal_def, complexGaussian1DPDFReal_def]]
    fun_prop
  have hlog : ∀ vL : Bool, Continuous (qpskLowLogRatio A σ vL) := fun vL ↦ by
    rw [show qpskLowLogRatio A σ vL = fun y ↦
        Real.log ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
          qpskLowCondPDFReal A σ vL y) / Real.log 2 from
      funext fun y ↦ by rw [qpskLowLogRatio_def, Real.logb]]
    exact Continuous.div_const (Continuous.log (((hpdf false).add (hpdf true)).div (hpdf vL)
      fun y ↦ (qpskLowCondPDFReal_pos A hσ.ne' vL y).ne') fun y ↦
      (div_pos (add_pos (qpskLowCondPDFReal_pos A hσ.ne' false y)
        (qpskLowCondPDFReal_pos A hσ.ne' true y)) (qpskLowCondPDFReal_pos A hσ.ne' vL y)).ne') _
  exact ((hpdf false).add (hpdf true) |>.sub
    (((hpdf false).mul (hlog false)).add ((hpdf true).mul (hlog true)))).const_mul (1 / 2)

private lemma integrable_qpskLowIntegrand (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (qpskLowIntegrand A σ) :=
  (((integrable_qpskLowCondPDFReal A hσ false).add (integrable_qpskLowCondPDFReal A hσ true)).sub
    ((integrable_qpskLowCondPDFReal_mul_logRatio A hσ false false).add
      (integrable_qpskLowCondPDFReal_mul_logRatio A hσ true true))).const_mul (1 / 2)

private lemma qpskLowChannelMutualInfo_eq_integral_qpskLowIntegrand
    (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    qpskLowChannelMutualInfo A σ = ∫ y : ℂ, qpskLowIntegrand A σ y := by
  have hint_add : Integrable (fun y : ℂ ↦ qpskLowCondPDFReal A σ false y +
      qpskLowCondPDFReal A σ true y) :=
    (integrable_qpskLowCondPDFReal A hσ false).add (integrable_qpskLowCondPDFReal A hσ true)
  have hint_sum : Integrable (fun y : ℂ ↦
      qpskLowCondPDFReal A σ false y * qpskLowLogRatio A σ false y +
        qpskLowCondPDFReal A σ true y * qpskLowLogRatio A σ true y) := by
    rw [show (fun y : ℂ ↦ qpskLowCondPDFReal A σ false y * qpskLowLogRatio A σ false y +
        qpskLowCondPDFReal A σ true y * qpskLowLogRatio A σ true y) =
        fun y : ℂ ↦ (qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) -
          2 * qpskLowIntegrand A σ y by ext y; dsimp [qpskLowIntegrand]; ring]
    exact hint_add.sub ((integrable_qpskLowIntegrand A hσ).const_mul 2)
  rw [qpskLowChannelMutualInfo_def, show (fun y : ℂ ↦ ∑ d : Bool, qpskLowCondPDFReal A σ d y *
      Real.logb 2 ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
        qpskLowCondPDFReal A σ d y)) =
      fun y : ℂ ↦ qpskLowCondPDFReal A σ false y * qpskLowLogRatio A σ false y +
        qpskLowCondPDFReal A σ true y * qpskLowLogRatio A σ true y by
      ext y; rw [Fintype.sum_bool, add_comm, qpskLowLogRatio_def, qpskLowLogRatio_def]]
  conv_lhs =>
    lhs
    rw [show (1 : ℝ) = (1 / 2 : ℝ) *
        ∫ y : ℂ, (qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) by
      rw [integral_add (integrable_qpskLowCondPDFReal A hσ false)
          (integrable_qpskLowCondPDFReal A hσ true),
        integral_qpskLowCondPDFReal_eq_one A hσ false,
        integral_qpskLowCondPDFReal_eq_one A hσ true]; norm_num]
  rw [← mul_sub, ← integral_sub hint_add hint_sum, ← integral_const_mul]; rfl

private lemma qpskLowIntegrand_ge_sq_div {A σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    (1 / (4 * Real.log 2)) * (qpskLowCondPDFReal A σ false y - qpskLowCondPDFReal A σ true y) ^ 2 /
        (qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) ≤
      qpskLowIntegrand A σ y := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv := div_le_div_of_nonneg_right (log_two_sub_binary_entropy_ge
    (qpskLowCondPDFReal_pos A hσ.ne' false y) (qpskLowCondPDFReal_pos A hσ.ne' true y))
    hlog2_pos.le
  rw [show (((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) / 2) * Real.log 2 -
      (1 / 2 : ℝ) * (qpskLowCondPDFReal A σ false y *
        Real.log ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
          qpskLowCondPDFReal A σ false y) +
        qpskLowCondPDFReal A σ true y *
          Real.log ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
            qpskLowCondPDFReal A σ true y))) / Real.log 2 = qpskLowIntegrand A σ y by
      dsimp [qpskLowIntegrand]; rw [qpskLowLogRatio_def, qpskLowLogRatio_def, Real.logb, Real.logb]
      field_simp [hlog2_pos.ne'],
    show ((1 / 4 : ℝ) * (qpskLowCondPDFReal A σ false y - qpskLowCondPDFReal A σ true y) ^ 2 /
      (qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y)) / Real.log 2 =
      (1 / (4 * Real.log 2)) *
        (qpskLowCondPDFReal A σ false y - qpskLowCondPDFReal A σ true y) ^ 2 /
        (qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) by ring] at hdiv
  exact hdiv

private lemma qpskLowIntegrand_nonneg {A σ : ℝ} (hσ : 0 < σ) (y : ℂ) :
    0 ≤ qpskLowIntegrand A σ y :=
  (div_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (add_pos (qpskLowCondPDFReal_pos A hσ.ne' false y)
      (qpskLowCondPDFReal_pos A hσ.ne' true y)).le).trans (qpskLowIntegrand_ge_sq_div hσ y)

/-- Strict positivity of `Papers.arxiv_2105_11272.qpskLowMutualInfo γ` for every strictly
positive SNR $\gamma > 0$. -/
theorem qpskLowMutualInfo_pos {γ : ℝ} (hγ : 0 < γ) : 0 < qpskLowMutualInfo γ := by
  set A : ℝ := Real.sqrt γ
  have hA : 0 < A := Real.sqrt_pos.mpr hγ
  have hγ_eq : A ^ 2 / (1 : ℝ) ^ 2 = γ := by rw [Real.sq_sqrt hγ.le, one_pow, div_one]
  rw [← hγ_eq, ← qpskLowChannelMutualInfo_eq hA zero_lt_one,
    qpskLowChannelMutualInfo_eq_integral_qpskLowIntegrand A zero_lt_one]
  refine integral_pos_of_integrable_nonneg_ne_zero
    (continuous_qpskLowIntegrand A zero_lt_one) (integrable_qpskLowIntegrand A zero_lt_one)
    (qpskLowIntegrand_nonneg zero_lt_one) (x := (1 : ℂ)) ?_
  have hne : qpskLowCondPDFReal A 1 false (1 : ℂ) ≠ qpskLowCondPDFReal A 1 true (1 : ℂ) := by
    rw [qpskLowCondPDFReal_false, qpskLowCondPDFReal_true,
      show ‖(1 : ℂ) - qpskPoint A 0‖ ^ 2 = (1 - A) ^ 2 by
        rw [qpskPoint_zero, Complex.sq_norm, Complex.normSq_apply]; simp; ring,
      show ‖(1 : ℂ) - qpskPoint A 2‖ ^ 2 = (1 + A) ^ 2 by
        rw [qpskPoint_two, Complex.sq_norm, Complex.normSq_apply]; simp; ring,
      show ‖(1 : ℂ) - qpskPoint A 1‖ ^ 2 = 1 + A ^ 2 by
        rw [qpskPoint_one, Complex.sq_norm, Complex.normSq_apply]; simp; ring,
      show ‖(1 : ℂ) - qpskPoint A 3‖ ^ 2 = 1 + A ^ 2 by
        rw [qpskPoint_three, Complex.sq_norm, Complex.normSq_apply]; simp; ring]
    simp only [one_pow, div_one]
    rw [show -(1 - A) ^ 2 = -(1 + A ^ 2) + 2 * A by ring,
      show -(1 + A) ^ 2 = -(1 + A ^ 2) + -(2 * A) by ring,
      Real.exp_add, Real.exp_add, ← mul_add, ← two_mul (Real.exp _),
      show Real.exp (2 * A) + Real.exp (-(2 * A)) = 2 * Real.cosh (2 * A) by
        rw [Real.cosh_eq]; ring]
    have hc : 0 < (1 / (2 * Real.pi * (1 : ℝ)) : ℝ) * Real.exp (-(1 + A ^ 2)) * 2 := by positivity
    intro heq; linarith [Real.one_lt_cosh.mpr (by positivity : 2 * A ≠ 0),
      mul_left_cancel₀ hc.ne' (by linarith :
        ((1 / (2 * Real.pi * (1 : ℝ)) : ℝ) * Real.exp (-(1 + A ^ 2)) * 2) * Real.cosh (2 * A) =
        ((1 / (2 * Real.pi * (1 : ℝ)) : ℝ) * Real.exp (-(1 + A ^ 2)) * 2) * 1)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact (div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    (add_pos (qpskLowCondPDFReal_pos A one_ne_zero false (1 : ℂ))
      (qpskLowCondPDFReal_pos A one_ne_zero true (1 : ℂ))) |>.trans_le
    (qpskLowIntegrand_ge_sq_div zero_lt_one (1 : ℂ))).ne'

/-- Explicit numerical lower bound at unit SNR ($\gamma = 1$):
$1 / 80000 < \mathcal{I}^L(1)$. -/
theorem one_div_80000_lt_qpskLowMutualInfo_one : (1 / 80000 : ℝ) < qpskLowMutualInfo 1 := by
  have h1_eq : (1 : ℝ) ^ 2 / (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [← h1_eq, ← qpskLowChannelMutualInfo_eq zero_lt_one zero_lt_one,
    qpskLowChannelMutualInfo_eq_integral_qpskLowIntegrand 1 zero_lt_one]
  let sx : Set ℝ := Set.Icc (1 : ℝ) (5 / 4); let sy : Set ℝ := Set.Icc (-1 / 4 : ℝ) (1 / 4)
  let R : Set ℂ := sx ×ℂ sy
  have hR_meas : MeasurableSet R :=
    (Complex.continuous_re.measurable measurableSet_Icc).inter
      (Complex.continuous_im.measurable measurableSet_Icc)
  have hpoint : ∀ y ∈ R, (1 / 9999 : ℝ) ≤ qpskLowIntegrand 1 1 y := by
    intro y hy; rw [Complex.mem_reProdIm] at hy; rcases hy with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have hp0_lb : 7 / (16 * Real.pi) ≤ qpskLowCondPDFReal 1 1 false y := by
      rw [qpskLowCondPDFReal_false]; simp only [one_pow, div_one]
      have n0 : ‖y - qpskPoint 1 0‖ ^ 2 ≤ 1 / 8 := by
        rw [qpskPoint_zero, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
      have hexp0 : (7 / 8 : ℝ) ≤ Real.exp (-‖y - qpskPoint 1 0‖ ^ 2) :=
        (by linarith [Real.add_one_le_exp (-1 / 8 : ℝ)] : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8)).trans
          (Real.exp_le_exp.mpr (by linarith))
      calc 7 / (16 * Real.pi) = (1 / (2 * Real.pi * 1)) * (7 / 8) := by ring
        _ ≤ (1 / (2 * Real.pi * 1)) * (Real.exp (-‖y - qpskPoint 1 0‖ ^ 2) +
            Real.exp (-‖y - qpskPoint 1 2‖ ^ 2)) := mul_le_mul_of_nonneg_left
            (by linarith [Real.exp_pos (-‖y - qpskPoint 1 2‖ ^ 2)]) (by positivity)
    have hexp_ub : Real.exp (-25 / 16) ≤ 16 / 41 := by
      rw [show (-25 / 16 : ℝ) = -(25 / 16) by ring, Real.exp_neg]
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 41 / 16)
        (by linarith [Real.add_one_le_exp (25 / 16 : ℝ)] : (41 / 16 : ℝ) ≤ Real.exp (25 / 16))
    have hp1_ub : qpskLowCondPDFReal 1 1 true y ≤ 16 / (41 * Real.pi) := by
      rw [qpskLowCondPDFReal_true]; simp only [one_pow, div_one]
      have n1 : (25 / 16 : ℝ) ≤ ‖y - qpskPoint 1 1‖ ^ 2 := by
        rw [qpskPoint_one, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
      have n3 : (25 / 16 : ℝ) ≤ ‖y - qpskPoint 1 3‖ ^ 2 := by
        rw [qpskPoint_three, Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
      calc (1 / (2 * Real.pi * 1)) *
            (Real.exp (-‖y - qpskPoint 1 1‖ ^ 2) + Real.exp (-‖y - qpskPoint 1 3‖ ^ 2))
          ≤ (1 / (2 * Real.pi * 1)) * (16 / 41 + 16 / 41) := mul_le_mul_of_nonneg_left
            (add_le_add ((Real.exp_le_exp.mpr (by linarith)).trans hexp_ub)
              ((Real.exp_le_exp.mpr (by linarith)).trans hexp_ub)) (by positivity)
        _ = 16 / (41 * Real.pi) := by ring
    have hpi := Real.pi_pos; have hlog2_pos := Real.log_pos one_lt_two
    have hdiff_lb : 31 / (656 * Real.pi) ≤
        qpskLowCondPDFReal 1 1 false y - qpskLowCondPDFReal 1 1 true y := by
      linarith [show (7 / (16 * Real.pi) : ℝ) - 16 / (41 * Real.pi) = 31 / (656 * Real.pi) by
        field_simp [hpi.ne']; ring]
    have hsum_ub :
        qpskLowCondPDFReal 1 1 false y + qpskLowCondPDFReal 1 1 true y ≤ 2 / Real.pi := by
      rw [qpskLowCondPDFReal_false, qpskLowCondPDFReal_true]; simp only [one_pow, div_one]
      have hle1 : ∀ z : ℂ, Real.exp (-‖z‖ ^ 2) ≤ 1 :=
        fun z ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
      calc (1 / (2 * Real.pi * 1)) *
            (Real.exp (-‖y - qpskPoint 1 0‖ ^ 2) + Real.exp (-‖y - qpskPoint 1 2‖ ^ 2)) +
          (1 / (2 * Real.pi * 1)) *
            (Real.exp (-‖y - qpskPoint 1 1‖ ^ 2) + Real.exp (-‖y - qpskPoint 1 3‖ ^ 2))
          ≤ (1 / (2 * Real.pi * 1)) * (1 + 1) + (1 / (2 * Real.pi * 1)) * (1 + 1) := by
            gcongr <;> exact hle1 _
        _ = 2 / Real.pi := by ring
    have hconst_lb : (1 / 9999 : ℝ) ≤
        (1 / (4 * Real.log 2)) * (31 / (656 * Real.pi)) ^ 2 / (2 / Real.pi) := by
      rw [show (1 / (4 * Real.log 2)) * (31 / (656 * Real.pi)) ^ 2 / (2 / Real.pi) =
          961 / (3442688 * Real.pi * Real.log 2) by field_simp [hpi.ne', hlog2_pos.ne']; ring,
        le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_lt_four, Real.log_two_lt_d9]
    refine hconst_lb.trans ((div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiff_lb 2) (by positivity))
      (add_pos (qpskLowCondPDFReal_pos 1 one_ne_zero false y)
        (qpskLowCondPDFReal_pos 1 one_ne_zero true y)) hsum_ub).trans
      (qpskLowIntegrand_ge_sq_div zero_lt_one y))
  have hvol : (volume : Measure ℂ) R = ENNReal.ofReal (1 / 8 : ℝ) := by
    rw [show (volume : Measure ℂ) R = (volume : Measure (ℝ × ℝ)) (sx ×ˢ sy) by
        rw [← Complex.volume_preserving_equiv_real_prod.map_eq,
          Measure.map_apply Complex.measurableEquivRealProd.measurable
            (measurableSet_Icc.prod measurableSet_Icc),
          show Complex.measurableEquivRealProd ⁻¹' (sx ×ˢ sy) = R by
            ext z; simp [R, Complex.mem_reProdIm]],
      Measure.volume_eq_prod, Measure.prod_prod,
      show (volume : Measure ℝ) sx = ENNReal.ofReal (1 / 4 : ℝ) by
        dsimp [sx]; rw [Real.volume_Icc]; norm_num,
      show (volume : Measure ℝ) sy = ENNReal.ofReal (1 / 2 : ℝ) by
        dsimp [sy]; rw [Real.volume_Icc]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hset_le := setIntegral_mono_on
    (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
    (integrable_qpskLowIntegrand 1 zero_lt_one).integrableOn hR_meas hpoint
  have htot_le : ∫ y in R, qpskLowIntegrand 1 1 y ≤ ∫ y : ℂ, qpskLowIntegrand 1 1 y :=
    setIntegral_le_integral (integrable_qpskLowIntegrand 1 zero_lt_one)
      (ae_of_all _ (qpskLowIntegrand_nonneg zero_lt_one))
  rw [setIntegral_const, Measure.real, hvol, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    at hset_le
  have hlow : (1 / 80000 : ℝ) < (1 / 8 : ℝ) * (1 / 9999 : ℝ) := by norm_num
  linarith

end ZeroSNRBoundsPartA

end Papers.arxiv_2105_11272
