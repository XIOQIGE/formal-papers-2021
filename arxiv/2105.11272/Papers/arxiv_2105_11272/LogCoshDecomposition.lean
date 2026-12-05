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

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Log-Cosh Decomposition of Low-Level QPSK Mutual Information

This module formalizes the exact decomposition of low-level QPSK AWGN mutual information into
one-dimensional Gaussian log-cosh expectations:
$$\mathcal{I}^L(\gamma) = \mathcal{E}_{\mathrm{BPSK}}(\gamma) -
2\,\mathcal{E}_{\mathrm{BPSK}}(\gamma/2)$$
for all $\gamma \ge 0$, together with reusable Gaussian and hyperbolic integrability helpers for
$\mathcal{N}(0, 1/2)$.

## Main declarations

- `Papers.arxiv_2105_11272.bpskLogCoshExp`,
  `Papers.arxiv_2105_11272.bpskLogCoshExp_def`,
  `Papers.arxiv_2105_11272.bpskLogCoshExp_zero`: 1D Gaussian log-cosh expectation
  $\mathcal{E}_{\mathrm{BPSK}}(\gamma)$, its definitional unfolding, and vanishing at $\gamma = 0$.
- `Papers.arxiv_2105_11272.abs_tanh_le_one`,
  `Papers.arxiv_2105_11272.inv_cosh_pow_le_one`,
  `Papers.arxiv_2105_11272.integrable_inv_cosh_pow_gaussianReal`,
  `Papers.arxiv_2105_11272.integrable_tanh_gaussianReal`,
  `Papers.arxiv_2105_11272.integrable_logb_cosh_gaussianReal`: reusable hyperbolic bounds and
  integrability lemmas with respect to $\mathcal{N}(0, 1/2)$.
- `Papers.arxiv_2105_11272.qpskLowMutualInfo_eq_bpskLogCoshExp`: exact decomposition
  $\mathcal{I}^L(\gamma) = \mathcal{E}_{\mathrm{BPSK}}(\gamma) -
  2\,\mathcal{E}_{\mathrm{BPSK}}(\gamma/2)$ for $\gamma \ge 0$.

## Source correspondence

Formalizes the 1D Gaussian log-cosh decomposition in Section II-A of `arXiv:2105.11272v1`
(`convex-09.tex`, lines 180–196):

- Definition of $\mathcal{E}_{\mathrm{BPSK}}(\gamma)$ and decomposition
  $\mathcal{I}^L(\gamma) = \mathcal{E}_{\mathrm{BPSK}}(\gamma) -
  2\,\mathcal{E}_{\mathrm{BPSK}}(\gamma/2)$: `bpskLogCoshExp`, `bpskLogCoshExp_def`,
  `bpskLogCoshExp_zero`, `qpskLowMutualInfo_eq_bpskLogCoshExp`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_11272

open MeasureTheory ProbabilityTheory Real Filter
open scoped ComplexOrder ENNReal NNReal Topology

/-! ### 1D Gaussian Log-Cosh Decomposition -/

section LogCoshDecomposition

/-- One-dimensional Gaussian log-cosh expectation
$\mathcal{E}_{\mathrm{BPSK}}(\gamma) = \mathbb{E}[\log_2 \cosh(2\sqrt{\gamma} Z + 2\gamma)]$
for $Z \sim \mathcal{N}(0, 1/2)$. -/
@[expose] def bpskLogCoshExp (γ : ℝ) : ℝ :=
  ∫ z : ℝ, Real.logb 2 (Real.cosh (2 * Real.sqrt γ * z + 2 * γ)) ∂gaussianReal 0 (1 / 2 : ℝ≥0)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.bpskLogCoshExp`. -/
theorem bpskLogCoshExp_def (γ : ℝ) :
    bpskLogCoshExp γ =
      ∫ z : ℝ, Real.logb 2 (Real.cosh (2 * Real.sqrt γ * z + 2 * γ))
        ∂gaussianReal 0 (1 / 2 : ℝ≥0) := rfl

/-- Vanishing of `Papers.arxiv_2105_11272.bpskLogCoshExp` at zero SNR. -/
@[simp] theorem bpskLogCoshExp_zero : bpskLogCoshExp 0 = 0 := by
  rw [bpskLogCoshExp_def]; simp

/-- Uniform unit bound $|\tanh t| \le 1$ for all $t \in \mathbb{R}$. -/
lemma abs_tanh_le_one (t : ℝ) : |Real.tanh t| ≤ 1 := (Real.abs_tanh_lt_one t).le

private lemma integrable_id_gaussianReal_half :
    Integrable (fun z : ℝ ↦ z) (gaussianReal 0 (1 / 2 : ℝ≥0)) :=
  (memLp_id_gaussianReal (μ := 0) (v := (1 / 2 : ℝ≥0)) 1).integrable le_rfl

private lemma integral_const_gaussianReal_half (c : ℝ) :
    ∫ _ : ℝ, c ∂gaussianReal 0 (1 / 2 : ℝ≥0) = c := by
  rw [integral_const, Measure.real, (measure_univ : gaussianReal 0 (1 / 2 : ℝ≥0) Set.univ = 1),
    ENNReal.toReal_one, smul_eq_mul, one_mul]

/-- Uniform unit bound $\cosh(t)^{-n} \le 1$ for all $t \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
lemma inv_cosh_pow_le_one (t : ℝ) (n : ℕ) : (Real.cosh t)⁻¹ ^ n ≤ 1 := by
  rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh t))

/-- Integrability of $z \mapsto \cosh(a z + b)^{-n}$ under $\mathcal{N}(0, 1/2)$. -/
lemma integrable_inv_cosh_pow_gaussianReal (a b : ℝ) (n : ℕ) :
    Integrable (fun z : ℝ ↦ (Real.cosh (a * z + b))⁻¹ ^ n) (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le) n)]
  exact inv_cosh_pow_le_one _ n

/-- Integrability of $z \mapsto \tanh(a z + b)$ under $\mathcal{N}(0, 1/2)$. -/
lemma integrable_tanh_gaussianReal (a b : ℝ) :
    Integrable (fun z : ℝ ↦ Real.tanh (a * z + b)) (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_tanh_le_one _

private lemma cosh_add_cosh_eq_two_mul_cosh_mul_cosh (s u v : ℝ) :
    Real.cosh (2 * s * u + 2 * s ^ 2) + Real.cosh (2 * s * v) =
      2 * Real.cosh (s * (u + v) + s ^ 2) * Real.cosh (s * (u - v) + s ^ 2) := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.cosh_eq, Real.cosh_eq,
    show 2 * s * u + 2 * s ^ 2 = (s * u + s * u) + (s ^ 2 + s ^ 2) by ring,
    show 2 * s * v = s * v + s * v by ring,
    show s * (u + v) + s ^ 2 = (s * u + s * v) + s ^ 2 by ring,
    show s * (u - v) + s ^ 2 = (s * u + -(s * v)) + s ^ 2 by ring]
  simp only [Real.exp_neg, Real.exp_add]
  have h1 : Real.exp (s * u) ≠ 0 := Real.exp_ne_zero _
  have h2 : Real.exp (s * v) ≠ 0 := Real.exp_ne_zero _
  have h3 : Real.exp (s ^ 2) ≠ 0 := Real.exp_ne_zero _
  field_simp [h1, h2, h3]; ring

private lemma charFunDual_prod_gaussianReal_half (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) L =
      Complex.exp (-(((L (1, 0)) ^ 2 + (L (0, 1)) ^ 2) / 4 : ℝ)) := by
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  rw [charFunDual_apply]
  have hL : ∀ p : ℝ × ℝ, L p = p.1 * L (1, 0) + p.2 * L (0, 1) := fun p ↦ by
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hexp : (fun p : ℝ × ℝ ↦ Complex.exp ((L p : ℂ) * Complex.I)) =
      fun p : ℝ × ℝ ↦ Complex.exp ((p.1 * L (1, 0) : ℂ) * Complex.I) *
        Complex.exp ((p.2 * L (0, 1) : ℂ) * Complex.I) := by
    ext p; rw [hL p]; push_cast
    rw [show ((p.1 : ℂ) * L (1, 0) + (p.2 : ℂ) * L (0, 1)) * Complex.I =
      (p.1 : ℂ) * L (1, 0) * Complex.I + (p.2 : ℂ) * L (0, 1) * Complex.I by ring,
      Complex.exp_add]
  rw [hexp, integral_prod_mul (f := fun u : ℝ ↦ Complex.exp ((u * L (1, 0) : ℂ) * Complex.I))
      (g := fun v : ℝ ↦ Complex.exp ((v * L (0, 1) : ℂ) * Complex.I)) (μ := μ₀) (ν := μ₀)]
  have h1 : (∫ u : ℝ, Complex.exp ((u * L (1, 0) : ℂ) * Complex.I) ∂μ₀) =
      charFun μ₀ (L (1, 0)) := by
    rw [charFun_apply_real]; simp only [mul_comm (L (1, 0) : ℂ)]
  have h2 : (∫ v : ℝ, Complex.exp ((v * L (0, 1) : ℂ) * Complex.I) ∂μ₀) =
      charFun μ₀ (L (0, 1)) := by
    rw [charFun_apply_real]; simp only [mul_comm (L (0, 1) : ℂ)]
  rw [h1, h2, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma map_rot45_prod_gaussianReal :
    ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))).map
        (fun p : ℝ × ℝ ↦ ((p.1 + p.2) / Real.sqrt 2, (p.1 - p.2) / Real.sqrt 2)) =
      (gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  let ν : Measure (ℝ × ℝ) := μ₀.prod μ₀
  let T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    { toLinearMap :=
        { toFun := fun p ↦ ((p.1 + p.2) / Real.sqrt 2, (p.1 - p.2) / Real.sqrt 2)
          map_add' := fun p q ↦ by ext <;> simp <;> ring
          map_smul' := fun r p ↦ by ext <;> simp <;> ring }
      cont := by fun_prop }
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop)]
  change charFunDual ν (L.comp T) = charFunDual ν L
  rw [charFunDual_prod_gaussianReal_half (L.comp T), charFunDual_prod_gaussianReal_half L]
  congr 2
  have h1 : (L.comp T) (1, 0) = (L (1, 0) + L (0, 1)) / Real.sqrt 2 := by
    have hT10 : T (1, 0) = (1 / Real.sqrt 2) • ((1, 0) + (0, 1)) := by
      ext <;> simp [T, div_eq_inv_mul]
    rw [ContinuousLinearMap.comp_apply, hT10, map_smul, map_add, smul_eq_mul, div_eq_inv_mul]
    ring
  have h2 : (L.comp T) (0, 1) = (L (1, 0) - L (0, 1)) / Real.sqrt 2 := by
    have hT01 : T (0, 1) = (1 / Real.sqrt 2) • ((1, 0) - (0, 1)) := by
      ext <;> simp [T, div_eq_inv_mul, sub_eq_add_neg]
    rw [ContinuousLinearMap.comp_apply, hT01, map_smul, map_sub, smul_eq_mul, div_eq_inv_mul]
    ring
  rw [h1, h2, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf

/-- Integrability of $z \mapsto \log_2 \cosh(a z + b)$ under $\mathcal{N}(0, 1/2)$. -/
lemma integrable_logb_cosh_gaussianReal (a b : ℝ) :
    Integrable (fun z : ℝ ↦ Real.logb 2 (Real.cosh (a * z + b)))
      (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  refine (((integrable_id_gaussianReal_half.norm.const_mul |a|).add
    (integrable_const |b|)).div_const (Real.log 2)).mono'
    ((Measurable.log (Real.continuous_cosh.measurable.comp (by fun_prop))).div_const
      (Real.log 2)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have hnonneg : 0 ≤ Real.logb 2 (Real.cosh (a * z + b)) :=
    Real.logb_nonneg one_lt_two (Real.one_le_cosh _)
  rw [Real.norm_of_nonneg hnonneg, Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have hcosh_le : Real.cosh (a * z + b) ≤ Real.exp |a * z + b| := by
    rw [Real.cosh_eq]
    linarith [Real.exp_le_exp.mpr (le_abs_self (a * z + b)),
      Real.exp_le_exp.mpr (neg_le_abs (a * z + b))]
  have hlog := (Real.log_le_log (Real.cosh_pos _) hcosh_le).trans_eq (Real.log_exp _)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  exact hlog.trans ((abs_add_le _ _).trans_eq (by rw [abs_mul]))

/-- Exact decomposition of low-level QPSK mutual information into one-dimensional Gaussian
log-cosh expectations:
$\mathcal{I}^L(\gamma) = \mathcal{E}_{\mathrm{BPSK}}(\gamma) -
2\,\mathcal{E}_{\mathrm{BPSK}}(\gamma/2)$
for all $\gamma \ge 0$. -/
theorem qpskLowMutualInfo_eq_bpskLogCoshExp {γ : ℝ} (hγ : 0 ≤ γ) :
    qpskLowMutualInfo γ = bpskLogCoshExp γ - 2 * bpskLogCoshExp (γ / 2) := by
  rw [qpskLowMutualInfo_eq_realGaussian hγ]
  let μ₀ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  let ν : Measure (ℝ × ℝ) := μ₀.prod μ₀
  let s : ℝ := Real.sqrt γ
  have hs2 : s ^ 2 = γ := Real.sq_sqrt hγ
  have hs_half : Real.sqrt (γ / 2) = s / Real.sqrt 2 := Real.sqrt_div hγ 2
  let g₁ : ℝ → ℝ := fun u ↦ Real.logb 2 (Real.cosh (2 * Real.sqrt (γ / 2) * u + 2 * (γ / 2)))
  let g₃ : ℝ → ℝ := fun u ↦ Real.logb 2 (Real.cosh (2 * s * u + 2 * γ))
  have hg₁ : Integrable g₁ μ₀ := integrable_logb_cosh_gaussianReal _ _
  have hg₃ : Integrable g₃ μ₀ := integrable_logb_cosh_gaussianReal _ _
  let f₁ : ℝ × ℝ → ℝ := fun p ↦ g₁ p.1
  let f₂ : ℝ × ℝ → ℝ := fun p ↦ g₁ p.2
  let f₃ : ℝ × ℝ → ℝ := fun p ↦ g₃ p.1
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ ((p.1 + p.2) / Real.sqrt 2, (p.1 - p.2) / Real.sqrt 2)
  have hm₁ : Integrable f₁ (ν.map T) := by
    rw [map_rot45_prod_gaussianReal]; exact hg₁.comp_fst μ₀
  have hm₂ : Integrable f₂ (ν.map T) := by
    rw [map_rot45_prod_gaussianReal]; exact hg₁.comp_snd μ₀
  have hint1 : Integrable (f₁ ∘ T) ν :=
    (integrable_map_measure hm₁.aestronglyMeasurable (by fun_prop)).mp hm₁
  have hint2 : Integrable (f₂ ∘ T) ν :=
    (integrable_map_measure hm₂.aestronglyMeasurable (by fun_prop)).mp hm₂
  have hint3 : Integrable f₃ ν := hg₃.comp_fst μ₀
  have hpoint : (fun p : ℝ × ℝ ↦
      Real.logb 2 (1 + Real.cosh (2 * s * p.2) / Real.cosh (2 * s * p.1 + 2 * γ))) =
      fun p : ℝ × ℝ ↦ (1 + (f₁ (T p) + f₂ (T p))) - f₃ p := by
    ext p
    have harg1 : 2 * Real.sqrt (γ / 2) * (T p).1 + 2 * (γ / 2) = s * (p.1 + p.2) + s ^ 2 := by
      dsimp [T]; rw [hs_half, hs2]; field_simp [Real.sqrt_ne_zero'.mpr two_pos]
      rw [Real.sq_sqrt zero_le_two]; ring
    have harg2 : 2 * Real.sqrt (γ / 2) * (T p).2 + 2 * (γ / 2) = s * (p.1 - p.2) + s ^ 2 := by
      dsimp [T]; rw [hs_half, hs2]; field_simp [Real.sqrt_ne_zero'.mpr two_pos]
      rw [Real.sq_sqrt zero_le_two]; ring
    have harg3 : 2 * s * p.1 + 2 * γ = 2 * s * p.1 + 2 * s ^ 2 := by rw [hs2]
    have hc1 := Real.cosh_pos (s * (p.1 + p.2) + s ^ 2)
    have hc2 := Real.cosh_pos (s * (p.1 - p.2) + s ^ 2)
    have hc3 := Real.cosh_pos (2 * s * p.1 + 2 * s ^ 2)
    rw [show 1 + Real.cosh (2 * s * p.2) / Real.cosh (2 * s * p.1 + 2 * γ) =
        (2 * Real.cosh (s * (p.1 + p.2) + s ^ 2) * Real.cosh (s * (p.1 - p.2) + s ^ 2)) /
          Real.cosh (2 * s * p.1 + 2 * s ^ 2) by
      rw [harg3, one_add_div hc3.ne', cosh_add_cosh_eq_two_mul_cosh_mul_cosh],
      Real.logb_div (by positivity) hc3.ne', Real.logb_mul (by positivity) hc2.ne',
      Real.logb_mul two_ne_zero hc1.ne', Real.logb_self_eq_one one_lt_two]
    dsimp [f₁, f₂, f₃, g₁, g₃]; rw [harg1, harg2, harg3]; ring
  rw [hpoint,
    integral_sub (f := fun p : ℝ × ℝ ↦ 1 + (f₁ (T p) + f₂ (T p))) (g := f₃)
      ((integrable_const (1 : ℝ)).add (hint1.add hint2)) hint3,
    integral_add (f := fun _ : ℝ × ℝ ↦ (1 : ℝ)) (g := fun p : ℝ × ℝ ↦ f₁ (T p) + f₂ (T p))
      (integrable_const (1 : ℝ)) (hint1.add hint2),
    integral_add (f := fun p : ℝ × ℝ ↦ f₁ (T p)) (g := fun p : ℝ × ℝ ↦ f₂ (T p)) hint1 hint2,
    integral_const, Measure.real, (measure_univ : ν Set.univ = 1), ENNReal.toReal_one,
    smul_eq_mul, one_mul]
  have hI1 : ∫ p : ℝ × ℝ, f₁ (T p) ∂ν = bpskLogCoshExp (γ / 2) := by
    calc ∫ p : ℝ × ℝ, f₁ (T p) ∂ν
        = ∫ q : ℝ × ℝ, f₁ q ∂(ν.map T) :=
            (integral_map (by fun_prop) hm₁.aestronglyMeasurable).symm
      _ = ∫ q : ℝ × ℝ, f₁ q ∂ν := by rw [map_rot45_prod_gaussianReal]
      _ = ∫ x : ℝ, g₁ x ∂μ₀ := by
            rw [integral_prod f₁ (hg₁.comp_fst μ₀)]; dsimp only [f₁]
            simp_rw [show μ₀ = gaussianReal 0 (1 / 2 : ℝ≥0) from rfl,
              integral_const_gaussianReal_half]
      _ = bpskLogCoshExp (γ / 2) := rfl
  have hI2 : ∫ p : ℝ × ℝ, f₂ (T p) ∂ν = bpskLogCoshExp (γ / 2) := by
    calc ∫ p : ℝ × ℝ, f₂ (T p) ∂ν
        = ∫ q : ℝ × ℝ, f₂ q ∂(ν.map T) :=
            (integral_map (by fun_prop) hm₂.aestronglyMeasurable).symm
      _ = ∫ q : ℝ × ℝ, f₂ q ∂ν := by rw [map_rot45_prod_gaussianReal]
      _ = ∫ y : ℝ, g₁ y ∂μ₀ := by
            rw [integral_prod_symm f₂ (hg₁.comp_snd μ₀)]; dsimp only [f₂]
            simp_rw [show μ₀ = gaussianReal 0 (1 / 2 : ℝ≥0) from rfl,
              integral_const_gaussianReal_half]
      _ = bpskLogCoshExp (γ / 2) := rfl
  have hI3 : ∫ p : ℝ × ℝ, f₃ p ∂ν = bpskLogCoshExp γ := by
    rw [integral_prod f₃ hint3]; dsimp only [f₃]
    simp_rw [show μ₀ = gaussianReal 0 (1 / 2 : ℝ≥0) from rfl, integral_const_gaussianReal_half]
    rfl
  rw [hI1, hI2, hI3]; ring

end LogCoshDecomposition

end Papers.arxiv_2105_11272
