module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mania and R. Tevzadze, "Martingale
   Transformations of Brownian Motion with Application to Functional Equations",
   arXiv:2108.06694v1, https://arxiv.org/abs/2108.06694. Original paper copyright (c) 2021
   M. Mania and R. Tevzadze, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.DAlembert
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2108_06694.GaussianHeat
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Quadratic Integrability, Exponential Cauchy Regularity, and Forward Martingale Transforms

This module develops the functional-analytic and probabilistic foundations for Section 3 of
M. Mania and R. Tevzadze, *"Martingale Transformations of Brownian Motion with Application to
Functional Equations"* (`arXiv:2108.06694v1`):

1. **Quadratic functional equation (`Papers.arxiv_2108_06694.IsQuadraticEq`)**: definition, basic
   algebraic API,
   zero-preservation, evenness, integer and rational quadratic homogeneity
   `f (r * x) = r ^ 2 * f x`, and quadratic polynomial evaluation on `ℚ` and under continuity.
2. **Gaussian and local integrability of measurable quadratic solutions**: rational approximation,
   Fubini–Tonelli scaling (`|f (t * x)| = t ^ 2 * |f x|` almost everywhere), Gaussian density
   rescaling to prove `Integrable f (gaussianReal μ v)` for every `μ : ℝ` and `v : ℝ≥0`,
   local Lebesgue integrability, continuity of measurable solutions via Gaussian convolution, and
   integrability of `f (x + W_t)`.
3. **Forward martingale implication for the quadratic functional equation**: for any Lebesgue
   measurable (`AEMeasurable f volume`) solution `f` of `Papers.arxiv_2108_06694.IsQuadraticEq`,
   the expectation additivity identity
   `E[f (x + W_t)] = E[f (W_t - W_s)] + E[f (x + W_s)]`, continuity of `f`, the martingale
   property of `f (W_t) - E[f (W_t)]`, and almost-sure path continuity.
4. **Exponential Cauchy equation on `ℝ≥0` and forward martingale implication for d'Alembert's
   equation**: Steinhaus exponential-growth bound and Gaussian integrability for every measurable
   strictly positive solution of `Real.IsDAlembert`, measurable and locally positively lower-bounded
   classifications of `g (s + t) = g s * g t` on `ℝ≥0` (together with a Hamel-basis counterexample
   showing that a bare global nonnegativity / boundedness-from-below hypothesis without local
   positivity or measurability fails), continuity of `f`, the martingale property of
   `f (W_t) / E[f (W_t)]`, and almost-sure path continuity.

## Main declarations

* `Papers.arxiv_2108_06694.IsQuadraticEq`, `Papers.arxiv_2108_06694.isQuadraticEq_def`,
  `Papers.arxiv_2108_06694.isQuadraticEq_iff`,
  `Papers.arxiv_2108_06694.isQuadraticEq_congr`,
  `Papers.arxiv_2108_06694.IsQuadraticEq.map_zero`,
  `Papers.arxiv_2108_06694.IsQuadraticEq.even`,
  `Papers.arxiv_2108_06694.IsQuadraticEq.map_intCast_mul`,
  `Papers.arxiv_2108_06694.IsQuadraticEq.map_rat_mul`,
  `Papers.arxiv_2108_06694.IsQuadraticEq.abs_map_rat_mul`,
  `Papers.arxiv_2108_06694.IsQuadraticEq.map_rat`,
  `Papers.arxiv_2108_06694.isQuadraticEq_const_mul_sq`,
  `Papers.arxiv_2108_06694.IsQuadraticEq.eq_const_mul_sq_of_continuous`.
* `Papers.arxiv_2108_06694.IsQuadraticEq.ae_eq_abs_mul_volume`,
  `Papers.arxiv_2108_06694.IsQuadraticEq.ae_eq_abs_mul_of_hasLaw_std`,
  `Papers.arxiv_2108_06694.IsQuadraticEq.integrable_gaussianReal`,
  `Papers.arxiv_2108_06694.IsQuadraticEq.integrable_of_hasLaw_gaussianReal`,
  `Papers.arxiv_2108_06694.IsQuadraticEq.locallyIntegrable`,
  `Papers.arxiv_2108_06694.IsQuadraticEq.continuous_of_measurable`,
  `integrable_const_add_of_isQuadraticEq`,
  `integrable_eval_of_isQuadraticEq`.
* `integral_const_add_of_isQuadraticEq`,
  `martingale_sub_integral_of_isQuadraticEq`,
  `martingale_and_continuous_of_isQuadraticEq`.
* `Papers.arxiv_2108_06694.exists_exp_mul_of_add_eq_mul_nnreal_of_measurable`,
  `Papers.arxiv_2108_06694.exists_exp_mul_of_add_eq_mul_nnreal_of_bddBelow_pos`,
  `Papers.arxiv_2108_06694.exists_exp_mul_of_add_eq_mul_nnreal_of_bddAbove`,
  `Papers.arxiv_2108_06694.exists_add_eq_mul_nnreal_pos_not_exp`.
* `exists_exp_abs_bound_of_measurable_of_pos`,
  `integrable_gaussianReal_of_pos`,
  `integrable_of_hasLaw_gaussianReal_of_pos`,
  `continuous_of_measurable_of_pos`,
  `integrable_const_add_of_isDAlembert`,
  `integrable_eval_of_isDAlembert`,
  `integral_const_add_of_isDAlembert`,
  `exists_integral_comp_eval_eq_exp_of_isDAlembert`,
  `martingale_div_integral_of_isDAlembert`,
  `martingale_div_integral_and_continuous_of_isDAlembert`.

## Source correspondence

* `main.tex` (`arXiv:2108.06694v1`), Section 3:
  * Quadratic functional equation and rational homogeneity (Eqs. (21), (25)):
    `Papers.arxiv_2108_06694.IsQuadraticEq`,
    `Papers.arxiv_2108_06694.IsQuadraticEq.map_rat_mul`,
    `Papers.arxiv_2108_06694.IsQuadraticEq.map_rat`.
  * Lemma 2 (Eqs. (26)–(29)):
    `Papers.arxiv_2108_06694.IsQuadraticEq.ae_eq_abs_mul_of_hasLaw_std`,
    `Papers.arxiv_2108_06694.IsQuadraticEq.integrable_gaussianReal`,
    `Papers.arxiv_2108_06694.IsQuadraticEq.integrable_of_hasLaw_gaussianReal`,
    `integrable_const_add_of_isQuadraticEq`.
  * Remark 1: `Papers.arxiv_2108_06694.IsQuadraticEq.locallyIntegrable`.
  * Forward direction (`i) → ii)`) and converse (`iii) → i)`) of the quadratic martingale
    characterization (Theorem 3, Eqs. (31)–(35)):
    `Papers.arxiv_2108_06694.IsQuadraticEq.continuous_of_measurable`,
    `integral_const_add_of_isQuadraticEq`,
    `martingale_and_continuous_of_isQuadraticEq`,
    `Papers.arxiv_2108_06694.isQuadraticEq_const_mul_sq`.
  * Forward direction (`i) → ii)`) of the d'Alembert martingale characterization
    (Theorem 4, Eqs. (36), (38)–(43)):
    `exists_exp_abs_bound_of_measurable_of_pos`,
    `integrable_gaussianReal_of_pos`,
    `Papers.arxiv_2108_06694.exists_exp_mul_of_add_eq_mul_nnreal_of_measurable`,
    `Papers.arxiv_2108_06694.exists_exp_mul_of_add_eq_mul_nnreal_of_bddBelow_pos`,
    `exists_integral_comp_eval_eq_exp_of_isDAlembert`,
    `martingale_div_integral_and_continuous_of_isDAlembert`.

## Formalization notes

* Proof-step discrepancy in Section 3 (`main.tex`, proof of Theorem 4, lines 685–691): the paper
  asserts that any bounded-from-below solution of `g t = g (t - s) * g s` (`s ≤ t`) on `[0, ∞)` is
  of the form `g t = exp (c * t)`, and infers integrability of `f (W t)` from `g t = exp (c * t)`.
  Both steps require additional regularity:
  1. A Hamel-basis additive map `h : ℝ →+ ℝ` with `h 1 = 0` and `h (√2) = 1` yields
     `g t := exp (h t)`, which is strictly positive (hence globally bounded below by `0`) and
     satisfies `g (s + t) = g s * g t` on `ℝ≥0` without having the form `exp (c * t)`
     (`Papers.arxiv_2108_06694.exists_add_eq_mul_nnreal_pos_not_exp`). Aczél's characterization
     requires measurability
     or a strictly positive lower bound on a nondegenerate interval
     (`Papers.arxiv_2108_06694.exists_exp_mul_of_add_eq_mul_nnreal_of_measurable`,
     `Papers.arxiv_2108_06694.exists_exp_mul_of_add_eq_mul_nnreal_of_bddBelow_pos`).
  2. Before `E[f (W t)]` is known to be finite, `g t = E[f (W t)]` is only defined in `[0, ∞]`, so
     finiteness of `g t` must be established separately. Using Steinhaus's sumset theorem and
     `f (x + y) ≤ 2 * f x * f y`, we prove `f x ≤ A * exp (B * |x|)` for all `x : ℝ`
     (`exists_exp_abs_bound_of_measurable_of_pos`), giving Gaussian integrability
     and measurability of `g` (`StronglyMeasurable.integral_prod_right'`) prior to invoking the
     exponential Cauchy classification.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_06694

/-! ### 1. Quadratic Functional Equation and Rational Homogeneity -/


/-- A function `f : ℝ → ℝ` satisfies the **quadratic functional equation** (parallelogram law)
if `f (x + y) + f (x - y) = 2 * f x + 2 * f y` for all `x, y : ℝ`. -/
def IsQuadraticEq (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f (x + y) + f (x - y) = 2 * f x + 2 * f y

/-- Definitional equality for `Papers.arxiv_2108_06694.IsQuadraticEq`. -/
theorem isQuadraticEq_def (f : ℝ → ℝ) :
    IsQuadraticEq f = ∀ x y : ℝ, f (x + y) + f (x - y) = 2 * f x + 2 * f y := by
  unfold IsQuadraticEq; rfl

/-- Characterization of `Papers.arxiv_2108_06694.IsQuadraticEq` by the parallelogram functional
equation. -/
theorem isQuadraticEq_iff (f : ℝ → ℝ) :
    IsQuadraticEq f ↔ ∀ x y : ℝ, f (x + y) + f (x - y) = 2 * f x + 2 * f y := Iff.rfl

/-- Congruence for `Papers.arxiv_2108_06694.IsQuadraticEq` under pointwise equality of functions.
-/
theorem isQuadraticEq_congr {f g : ℝ → ℝ} (h : ∀ x, f x = g x) :
    IsQuadraticEq f ↔ IsQuadraticEq g := by
  simp only [isQuadraticEq_iff, h]

private lemma isSMulRegular_two_real : IsSMulRegular ℝ (2 : ℕ) :=
  fun a b hab ↦ by simp only [nsmul_eq_mul, Nat.cast_ofNat] at hab; linarith

private lemma IsQuadraticEq.parallelogram {f : ℝ → ℝ} (hq : IsQuadraticEq f) (x y : ℝ) :
    f (x + y) + f (x - y) = (2 : ℕ) • f x + (2 : ℕ) • f y := by
  simpa only [nsmul_eq_mul, Nat.cast_ofNat] using hq x y

/-- Any solution of the quadratic functional equation vanishes at `0`. -/
theorem IsQuadraticEq.map_zero {f : ℝ → ℝ} (hq : IsQuadraticEq f) : f 0 = 0 :=
  TauCeti.QuadraticMap.map_zero_of_parallelogram isSMulRegular_two_real hq.parallelogram

/-- Every solution of the quadratic functional equation is an even function. -/
theorem IsQuadraticEq.even {f : ℝ → ℝ} (hq : IsQuadraticEq f) : Function.Even f :=
  TauCeti.QuadraticMap.map_neg_of_parallelogram hq.parallelogram

/-- Every solution of the quadratic functional equation satisfies `f (n * x) = n ^ 2 * f x` for
all integers `n : ℤ` and `x : ℝ`. -/
theorem IsQuadraticEq.map_intCast_mul {f : ℝ → ℝ} (hq : IsQuadraticEq f) (n : ℤ) (x : ℝ) :
    f ((n : ℝ) * x) = (n : ℝ) ^ 2 * f x := by
  have hz := TauCeti.QuadraticMap.map_zsmul_of_parallelogram hq.map_zero hq.parallelogram n x
  simpa only [zsmul_eq_mul, sq, Int.cast_mul] using hz

/-- Rational homogeneity of solutions of the quadratic functional equation:
`f (r * x) = r ^ 2 * f x` for all `r : ℚ` and `x : ℝ`. -/
theorem IsQuadraticEq.map_rat_mul {f : ℝ → ℝ} (hq : IsQuadraticEq f) (r : ℚ) (x : ℝ) :
    f ((r : ℝ) * x) = (r : ℝ) ^ 2 * f x := by
  let y : ℝ := x / (r.den : ℝ)
  have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hx : x = ((r.den : ℤ) : ℝ) * y := by
    dsimp [y]; push_cast; rw [mul_div_cancel₀ x hden_ne]
  have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  have hrx : (r : ℝ) * x = (r.num : ℝ) * y := by
    dsimp [y]; rw [hr]; ring
  have h1 : f x = (r.den : ℝ) ^ 2 * f y := by
    conv_lhs => rw [hx]
    simpa only [Int.cast_natCast] using hq.map_intCast_mul (r.den : ℤ) y
  have h2 : f ((r : ℝ) * x) = (r.num : ℝ) ^ 2 * f y := by
    rw [hrx]; exact hq.map_intCast_mul r.num y
  rw [h2, h1, hr, div_pow]
  field_simp [hden_ne]

/-- Absolute-value rational homogeneity: `|f (r * x)| = r ^ 2 * |f x|` for all `r : ℚ` and
`x : ℝ`. -/
theorem IsQuadraticEq.abs_map_rat_mul {f : ℝ → ℝ} (hq : IsQuadraticEq f) (r : ℚ) (x : ℝ) :
    |f ((r : ℝ) * x)| = (r : ℝ) ^ 2 * |f x| := by
  rw [hq.map_rat_mul, abs_mul, abs_sq]

/-- On the rationals, any solution of the quadratic functional equation satisfies
`f r = f 1 * r ^ 2`. -/
theorem IsQuadraticEq.map_rat {f : ℝ → ℝ} (hq : IsQuadraticEq f) (r : ℚ) :
    f (r : ℝ) = f 1 * (r : ℝ) ^ 2 := by
  have h := hq.map_rat_mul r 1
  rw [mul_one, mul_comm] at h
  exact h

/-- Every quadratic monomial `x ↦ a * x ^ 2` satisfies the quadratic functional equation. -/
theorem isQuadraticEq_const_mul_sq (a : ℝ) : IsQuadraticEq (fun x ↦ a * x ^ 2) := by
  intro x y; ring

/-- Every continuous solution of the quadratic functional equation is of the form
`x ↦ f 1 * x ^ 2`. -/
theorem IsQuadraticEq.eq_const_mul_sq_of_continuous {f : ℝ → ℝ} (hq : IsQuadraticEq f)
    (hc : Continuous f) (x : ℝ) : f x = f 1 * x ^ 2 := by
  have hq_fun : EqOn f (fun z ↦ f 1 * z ^ 2) (range ((↑) : ℚ → ℝ)) := by
    rintro _ ⟨r, rfl⟩; exact hq.map_rat r
  have heq : f = fun z ↦ f 1 * z ^ 2 :=
    hc.ext_on Rat.denseRange_cast (continuous_const.mul (continuous_pow 2)) hq_fun
  exact congrFun heq x

/-! ### 2. Lemma 2 and Remark 1: Gaussian and Local Integrability -/

private lemma ae_eq_zero_of_forall_continuous_bdd_integral_mul_eq_zero {h : ℝ → ℝ}
    (hint : Integrable h volume)
    (horth : ∀ φ : ℝ → ℝ, Continuous φ → (∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M) →
      ∫ x : ℝ, φ x * h x = 0) :
    h =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hint fun s hs ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp
  · let φ : ℕ → ℝ → ℝ := fun n x ↦ max 0 (1 - ((n : ℝ) + 1) * Metric.infDist x s)
    have hφ_cont : ∀ n : ℕ, Continuous (φ n) := fun n ↦ by
      dsimp [φ]; fun_prop
    have hφ_bd : ∀ n : ℕ, ∀ x : ℝ, |φ n x| ≤ 1 := fun n x ↦ by
      have h0 : 0 ≤ φ n x := le_max_left _ _
      have h1 : φ n x ≤ 1 := max_le zero_le_one (by
        have hd : 0 ≤ Metric.infDist x s := Metric.infDist_nonneg
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity])
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hφ_lim : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ φ n x) atTop (𝓝 (s.indicator 1 x)) := by
      intro x
      by_cases hx : x ∈ s
      · have hd : Metric.infDist x s = 0 := Metric.infDist_zero_of_mem hx
        have hconst : (fun n : ℕ ↦ φ n x) = fun _ ↦ (1 : ℝ) := by
          ext n; dsimp [φ]; rw [hd, mul_zero, sub_zero, max_eq_right zero_le_one]
        rw [hconst, indicator_of_mem hx, Pi.one_apply]
        exact tendsto_const_nhds
      · have hd_pos : 0 < Metric.infDist x s := (hs.notMem_iff_infDist_pos hs_ne).mp hx
        have hev : ∀ᶠ n : ℕ in atTop, φ n x = 0 := by
          obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x s)⁻¹
          refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
          have h1 : 1 < ((n : ℝ) + 1) * Metric.infDist x s := by
            have hn_gt : (Metric.infDist x s)⁻¹ < (n : ℝ) + 1 :=
              lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
            calc (1 : ℝ) = (Metric.infDist x s)⁻¹ * Metric.infDist x s :=
                  (inv_mul_cancel₀ hd_pos.ne').symm
              _ < ((n : ℝ) + 1) * Metric.infDist x s := mul_lt_mul_of_pos_right hn_gt hd_pos
          dsimp [φ]; exact max_eq_left (by linarith)
        rw [indicator_of_notMem hx]
        exact (tendsto_const_nhds (x := (0 : ℝ))).congr' (hev.mono fun _ hn ↦ hn.symm)
    have hF_lim : ∀ x : ℝ,
        Tendsto (fun n : ℕ ↦ φ n x * h x) atTop (𝓝 (s.indicator 1 x * h x)) := fun x ↦
      (hφ_lim x).mul tendsto_const_nhds
    have hF_int : Tendsto (fun n : ℕ ↦ ∫ x : ℝ, φ n x * h x) atTop
        (𝓝 (∫ x : ℝ, s.indicator 1 x * h x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖h x‖) ?_ hint.norm ?_
        (Eventually.of_forall hF_lim)
      · intro n
        exact ((hφ_cont n).measurable.aestronglyMeasurable.mul hint.aestronglyMeasurable)
      · intro n; filter_upwards with x
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (hφ_bd n x) (abs_nonneg _)).trans_eq (one_mul _)
    have hzero : (fun n : ℕ ↦ ∫ x : ℝ, φ n x * h x) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ horth (φ n) (hφ_cont n) ⟨1, hφ_bd n⟩
    rw [hzero] at hF_int
    have hind_zero : ∫ x : ℝ, s.indicator 1 x * h x = 0 :=
      tendsto_nhds_unique hF_int tendsto_const_nhds
    have heq_ind : (fun x : ℝ ↦ s.indicator 1 x * h x) = s.indicator h := by
      ext x; by_cases hx : x ∈ s <;> simp [hx]
    rw [← integral_indicator hs.measurableSet, ← heq_ind]
    exact hind_zero

private lemma exists_rat_seq_tendsto_ne_zero {t : ℝ} (ht : t ≠ 0) :
    ∃ r : ℕ → ℚ, Tendsto (fun n : ℕ ↦ (r n : ℝ)) atTop (𝓝 t) ∧
      ∀ n : ℕ, |t| / 2 < |(r n : ℝ)| ∧ |(r n : ℝ)| < 2 * |t| := by
  have ht_abs : 0 < |t| := abs_pos.mpr ht
  let δ : ℕ → ℝ := fun n ↦ min (|t| / 2) (((n : ℝ) + 1)⁻¹)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ lt_min (half_pos ht_abs) (by positivity)
  have hex : ∀ n : ℕ, ∃ q : ℚ, t - δ n < (q : ℝ) ∧ (q : ℝ) < t + δ n := fun n ↦
    exists_rat_btwn (by linarith [hδ_pos n])
  choose r hr_lo hr_hi using hex
  refine ⟨r, ?_, fun n ↦ ?_⟩
  · have hδ_lim : Tendsto δ atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
        (fun n ↦ (hδ_pos n).le) (fun n ↦ min_le_right _ _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using tendsto_const_nhds.sub hδ_lim)
      (by simpa only [add_zero] using tendsto_const_nhds.add hδ_lim)
      (fun n ↦ (hr_lo n).le) (fun n ↦ (hr_hi n).le)
  · have hdist : |(r n : ℝ) - t| < |t| / 2 :=
      abs_sub_lt_iff.mpr ⟨by linarith [hr_hi n, min_le_left (|t| / 2) (((n : ℝ) + 1)⁻¹)],
        by linarith [hr_lo n, min_le_left (|t| / 2) (((n : ℝ) + 1)⁻¹)]⟩
    have h1 : |t| - |(r n : ℝ)| ≤ |t - (r n : ℝ)| := abs_sub_abs_le_abs_sub t (r n : ℝ)
    have h2 : |(r n : ℝ)| - |t| ≤ |(r n : ℝ) - t| := abs_sub_abs_le_abs_sub (r n : ℝ) t
    rw [abs_sub_comm] at h1
    exact ⟨by linarith, by linarith⟩

private lemma ae_eq_comp_mul_left {f g : ℝ → ℝ} (hae : f =ᵐ[volume] g) {t : ℝ} (ht : t ≠ 0) :
    (fun x : ℝ ↦ f (t * x)) =ᵐ[volume] fun x : ℝ ↦ g (t * x) := by
  rw [Filter.EventuallyEq, ae_iff]
  have h0 : volume {x : ℝ | f x ≠ g x} = 0 := ae_iff.mp hae
  have heq : {x : ℝ | f (t * x) ≠ g (t * x)} = (fun x ↦ t * x) ⁻¹' {x : ℝ | f x ≠ g x} := rfl
  rw [heq, Real.volume_preimage_mul_left ht, h0, mul_zero]

private lemma aemeasurable_comp_mul_left {f : ℝ → ℝ} (hf : AEMeasurable f volume) {t : ℝ}
    (ht : t ≠ 0) : AEMeasurable (fun x : ℝ ↦ f (t * x)) volume :=
  ⟨fun x ↦ hf.mk f (t * x), hf.measurable_mk.comp (measurable_const_mul t),
    ae_eq_comp_mul_left hf.ae_eq_mk ht⟩

private lemma exp_neg_sq_mul_abs_integral_eq {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hq : IsQuadraticEq f) {t : ℝ} (ht : t ≠ 0) {φ : ℝ → ℝ} (hφc : Continuous φ)
    {M : ℝ} (hφb : ∀ x : ℝ, |φ x| ≤ M) :
    ∫ x : ℝ, φ x * Real.exp (-t ^ 2 * |f x|) * gaussianPDFReal 0 1 x =
      ∫ x : ℝ, φ x * Real.exp (-|f (t * x)|) * gaussianPDFReal 0 1 x := by
  obtain ⟨r, hr_lim, hr_bd⟩ := exists_rat_seq_tendsto_ne_zero ht
  have hM_nn : 0 ≤ M := (abs_nonneg (φ 0)).trans (hφb 0)
  have heq_n : ∀ n : ℕ,
      ∫ x : ℝ, φ x * Real.exp (-(r n : ℝ) ^ 2 * |f x|) * gaussianPDFReal 0 1 x =
        ∫ x : ℝ, φ x * Real.exp (-|f ((r n : ℝ) * x)|) * gaussianPDFReal 0 1 x := fun n ↦ by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hq.abs_map_rat_mul (r n) x, neg_mul]
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ ∫ x : ℝ, φ x * Real.exp (-(r n : ℝ) ^ 2 * |f x|) * gaussianPDFReal 0 1 x)
      atTop (𝓝 (∫ x : ℝ, φ x * Real.exp (-t ^ 2 * |f x|) * gaussianPDFReal 0 1 x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ M * gaussianPDFReal 0 1 x)
      (fun n ↦ (((hφc.measurable.aemeasurable.mul (Real.measurable_exp.comp_aemeasurable
        (aemeasurable_const.mul (continuous_abs.measurable.comp_aemeasurable hf)))).mul
        (measurable_gaussianPDFReal 0 1).aemeasurable)).aestronglyMeasurable)
      ((integrable_gaussianPDFReal 0 1).const_mul M)
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
        abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      have hexp : Real.exp (-(r n : ℝ) ^ 2 * |f x|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (abs_nonneg _))
      calc |φ x| * Real.exp (-(r n : ℝ) ^ 2 * |f x|) * gaussianPDFReal 0 1 x
          ≤ M * 1 * gaussianPDFReal 0 1 x :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hφb x) hexp (Real.exp_nonneg _) hM_nn)
              (gaussianPDFReal_nonneg _ _ _)
        _ = M * gaussianPDFReal 0 1 x := by ring
    · have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(r n : ℝ) ^ 2 * |f x|)) atTop
          (𝓝 (Real.exp (-t ^ 2 * |f x|))) :=
        Real.continuous_exp.continuousAt.tendsto.comp (((hr_lim.pow 2).neg).mul tendsto_const_nhds)
      exact ((tendsto_const_nhds (x := φ x)).mul hexp_lim).mul tendsto_const_nhds
  have ht_abs : 0 < |t| := abs_pos.mpr ht
  let K : ℝ := M * (√(2 * π))⁻¹
  let β : ℝ := (2 * (2 * |t|) ^ 2)⁻¹
  have hβ_pos : 0 < β := by positivity
  let bound : ℝ → ℝ := fun y ↦ K * Real.exp (-β * y ^ 2)
  have hbound_int : Integrable bound volume := (integrable_exp_neg_mul_sq hβ_pos).const_mul K
  have hcov : ∀ c : ℝ, c ≠ 0 →
      (∫ x : ℝ, φ x * Real.exp (-|f (c * x)|) * gaussianPDFReal 0 1 x) =
        |c⁻¹| * ∫ y : ℝ, φ (c⁻¹ * y) * Real.exp (-|f y|) * gaussianPDFReal 0 1 (c⁻¹ * y) := by
    intro c hc
    let g : ℝ → ℝ := fun y ↦ φ (c⁻¹ * y) * Real.exp (-|f y|) * gaussianPDFReal 0 1 (c⁻¹ * y)
    have hid : (fun x : ℝ ↦ φ x * Real.exp (-|f (c * x)|) * gaussianPDFReal 0 1 x) =
        fun x ↦ g (c * x) := by
      ext x; dsimp [g]; rw [inv_mul_cancel_left₀ hc]
    rw [hid, Measure.integral_comp_mul_left g c, smul_eq_mul]
  have hrhs_lim : Tendsto
      (fun n : ℕ ↦ ∫ y : ℝ,
        φ ((r n : ℝ)⁻¹ * y) * Real.exp (-|f y|) * gaussianPDFReal 0 1 ((r n : ℝ)⁻¹ * y))
      atTop
      (𝓝 (∫ y : ℝ, φ (t⁻¹ * y) * Real.exp (-|f y|) * gaussianPDFReal 0 1 (t⁻¹ * y))) := by
    refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
    · intro n
      exact (((hφc.comp (continuous_const.mul continuous_id)).measurable.aemeasurable.mul
        (Real.measurable_exp.comp_aemeasurable
          (continuous_abs.measurable.comp_aemeasurable hf).neg)).mul
        ((measurable_gaussianPDFReal 0 1).comp
          (measurable_const_mul _)).aemeasurable).aestronglyMeasurable
    · intro n
      filter_upwards with y
      have hbd := hr_bd n
      have hc_pos : 0 < |(r n : ℝ)| := lt_trans (half_pos ht_abs) hbd.1
      have hsq_le : (r n : ℝ) ^ 2 ≤ (2 * |t|) ^ 2 := by
        rw [← sq_abs (r n : ℝ)]; exact pow_le_pow_left₀ hc_pos.le hbd.2.le 2
      have hdiv_le : β * y ^ 2 ≤ ((r n : ℝ)⁻¹ * y) ^ 2 / 2 := by
        have hpos_rn : 0 < 2 * (r n : ℝ) ^ 2 := by
          have : 0 < (r n : ℝ) ^ 2 := sq_pos_iff.mpr (abs_pos.mp hc_pos)
          positivity
        have h1 : (2 * (2 * |t|) ^ 2)⁻¹ ≤ (2 * (r n : ℝ) ^ 2)⁻¹ :=
          inv_anti₀ hpos_rn (by linarith)
        calc β * y ^ 2 = (2 * (2 * |t|) ^ 2)⁻¹ * y ^ 2 := rfl
          _ ≤ (2 * (r n : ℝ) ^ 2)⁻¹ * y ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg y)
          _ = ((r n : ℝ)⁻¹ * y) ^ 2 / 2 := by rw [mul_pow, inv_pow]; ring
      have hpdf_le : gaussianPDFReal 0 1 ((r n : ℝ)⁻¹ * y) ≤
          (√(2 * π))⁻¹ * Real.exp (-β * y ^ 2) := by
        rw [congrFun (gaussianPDFReal_def 0 1) _]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
        abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      have hexp1 : Real.exp (-|f y|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
      calc |φ ((r n : ℝ)⁻¹ * y)| * Real.exp (-|f y|) * gaussianPDFReal 0 1 ((r n : ℝ)⁻¹ * y)
          ≤ M * 1 * ((√(2 * π))⁻¹ * Real.exp (-β * y ^ 2)) :=
            mul_le_mul (mul_le_mul (hφb _) hexp1 (Real.exp_nonneg _) hM_nn) hpdf_le
              (gaussianPDFReal_nonneg _ _ _) (by positivity)
        _ = bound y := by dsimp [bound, K]; ring
    · filter_upwards with y
      have hinv : Tendsto (fun n : ℕ ↦ (r n : ℝ)⁻¹ * y) atTop (𝓝 (t⁻¹ * y)) :=
        (hr_lim.inv₀ ht).mul tendsto_const_nhds
      have hgcont : Continuous (gaussianPDFReal 0 1) := by
        rw [gaussianPDFReal_def]; fun_prop
      exact (((hφc.continuousAt.tendsto.comp hinv).mul tendsto_const_nhds).mul
        (hgcont.continuousAt.tendsto.comp hinv))
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ ∫ x : ℝ, φ x * Real.exp (-|f ((r n : ℝ) * x)|) * gaussianPDFReal 0 1 x)
      atTop (𝓝 (∫ x : ℝ, φ x * Real.exp (-|f (t * x)|) * gaussianPDFReal 0 1 x)) := by
    have hr_ne : ∀ n : ℕ, (r n : ℝ) ≠ 0 := fun n ↦
      abs_pos.mp (lt_trans (half_pos (abs_pos.mpr ht)) (hr_bd n).1)
    have hfun : (fun n : ℕ ↦ ∫ x : ℝ,
        φ x * Real.exp (-|f ((r n : ℝ) * x)|) * gaussianPDFReal 0 1 x) =
        fun n : ℕ ↦ |(r n : ℝ)⁻¹| * ∫ y : ℝ,
          φ ((r n : ℝ)⁻¹ * y) * Real.exp (-|f y|) * gaussianPDFReal 0 1 ((r n : ℝ)⁻¹ * y) :=
      funext fun n ↦ hcov (r n : ℝ) (hr_ne n)
    rw [hfun, hcov t ht]
    exact ((hr_lim.inv₀ ht).abs).mul hrhs_lim
  simp_rw [heq_n] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Lebesgue almost-everywhere scaling identity (`|f (t * x)| = t ^ 2 * |f x|`) for any Lebesgue
measurable (`AEMeasurable f volume`) solution `f` of the quadratic functional equation. -/
theorem IsQuadraticEq.ae_eq_abs_mul_volume {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hq : IsQuadraticEq f) (t : ℝ) :
    (fun x : ℝ ↦ |f (t * x)|) =ᵐ[volume] fun x : ℝ ↦ t ^ 2 * |f x| := by
  by_cases ht : t = 0
  · subst ht; filter_upwards with x; simp [hq.map_zero]
  · let h : ℝ → ℝ := fun x ↦
      (Real.exp (-t ^ 2 * |f x|) - Real.exp (-|f (t * x)|)) * gaussianPDFReal 0 1 x
    have hf_mul : AEMeasurable (fun x : ℝ ↦ f (t * x)) volume :=
      aemeasurable_comp_mul_left hf ht
    have hh_meas : AEMeasurable h volume :=
      (((Real.measurable_exp.comp_aemeasurable
          (aemeasurable_const.mul (continuous_abs.measurable.comp_aemeasurable hf))).sub
        (Real.measurable_exp.comp_aemeasurable
          ((continuous_abs.measurable.comp_aemeasurable hf_mul).neg))).mul
        (measurable_gaussianPDFReal 0 1).aemeasurable)
    have hh_int : Integrable h volume := by
      refine ((integrable_gaussianPDFReal 0 1).const_mul 2).mono' hh_meas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      have h1 : Real.exp (-t ^ 2 * |f x|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg t)) (abs_nonneg _))
      have h2 : Real.exp (-|f (t * x)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
      have habs : |Real.exp (-t ^ 2 * |f x|) - Real.exp (-|f (t * x)|)| ≤ 2 := by
        calc |Real.exp (-t ^ 2 * |f x|) - Real.exp (-|f (t * x)|)|
            ≤ |Real.exp (-t ^ 2 * |f x|)| + |Real.exp (-|f (t * x)|)| := abs_sub _ _
          _ = Real.exp (-t ^ 2 * |f x|) + Real.exp (-|f (t * x)|) := by
              rw [abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
          _ ≤ 1 + 1 := add_le_add h1 h2
          _ = 2 := by norm_num
      exact mul_le_mul_of_nonneg_right habs (gaussianPDFReal_nonneg _ _ _)
    have hh_orth : ∀ φ : ℝ → ℝ, Continuous φ → (∃ M : ℝ, ∀ x : ℝ, |φ x| ≤ M) →
        ∫ x : ℝ, φ x * h x = 0 := by
      rintro φ hφc ⟨M, hφb⟩
      have h1_int : Integrable
          (fun x : ℝ ↦ φ x * Real.exp (-t ^ 2 * |f x|) * gaussianPDFReal 0 1 x) volume := by
        refine ((integrable_gaussianPDFReal 0 1).const_mul (max M 0)).mono'
          (((hφc.measurable.aemeasurable.mul (Real.measurable_exp.comp_aemeasurable
            (aemeasurable_const.mul (continuous_abs.measurable.comp_aemeasurable hf)))).mul
            (measurable_gaussianPDFReal 0 1).aemeasurable)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
          abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        have hexp : Real.exp (-t ^ 2 * |f x|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (sq_nonneg t)) (abs_nonneg _))
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul ((hφb x).trans (le_max_left M 0)) hexp (Real.exp_nonneg _)
            (le_max_right M 0)).trans_eq (mul_one _))
          (gaussianPDFReal_nonneg _ _ _)
      have h2_int : Integrable
          (fun x : ℝ ↦ φ x * Real.exp (-|f (t * x)|) * gaussianPDFReal 0 1 x) volume := by
        refine ((integrable_gaussianPDFReal 0 1).const_mul (max M 0)).mono'
          (((hφc.measurable.aemeasurable.mul (Real.measurable_exp.comp_aemeasurable
            (continuous_abs.measurable.comp_aemeasurable hf_mul).neg)).mul
            (measurable_gaussianPDFReal 0 1).aemeasurable)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _),
          abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
        have hexp : Real.exp (-|f (t * x)|) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul ((hφb x).trans (le_max_left M 0)) hexp (Real.exp_nonneg _)
            (le_max_right M 0)).trans_eq (mul_one _))
          (gaussianPDFReal_nonneg _ _ _)
      have hsplit : (fun x : ℝ ↦ φ x * h x) =
          fun x ↦ (φ x * Real.exp (-t ^ 2 * |f x|) * gaussianPDFReal 0 1 x) -
            (φ x * Real.exp (-|f (t * x)|) * gaussianPDFReal 0 1 x) := by
        ext x; dsimp [h]; ring
      rw [hsplit, integral_sub h1_int h2_int,
        exp_neg_sq_mul_abs_integral_eq hf hq ht hφc hφb, sub_self]
    have hh_zero := ae_eq_zero_of_forall_continuous_bdd_integral_mul_eq_zero hh_int hh_orth
    filter_upwards [hh_zero] with x hx
    have hexp_eq : Real.exp (-t ^ 2 * |f x|) = Real.exp (-|f (t * x)|) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right
        (gaussianPDFReal_pos 0 1 x one_ne_zero).ne')
    linarith [Real.exp_injective hexp_eq]

/-- Standard-normal almost-sure scaling identity: if `ξ ~ gaussianReal 0 1` and `f` is a Lebesgue
measurable (`AEMeasurable f volume`) solution of the quadratic functional equation, then
`|f (t * ξ)| =ᵐ[P] t ^ 2 * |f ξ|` for all `t : ℝ`. -/
theorem IsQuadraticEq.ae_eq_abs_mul_of_hasLaw_std {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : Ω → ℝ} {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hq : IsQuadraticEq f)
    (hξ : HasLaw ξ (gaussianReal 0 1) P) (t : ℝ) :
    (fun ω ↦ |f (t * ξ ω)|) =ᵐ[P] fun ω ↦ t ^ 2 * |f (ξ ω)| := by
  have hae : (fun x : ℝ ↦ |f (t * x)|) =ᵐ[gaussianReal 0 1] fun x : ℝ ↦ t ^ 2 * |f x| :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (hq.ae_eq_abs_mul_volume hf t)
  rw [← hξ.map_eq] at hae
  exact ae_of_ae_map hξ.aemeasurable hae

private lemma gaussianPDFReal_le_const_mul_inv_mul {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    {γ : ℝ} (hγ : 1 < γ) (z : ℝ) :
    gaussianPDFReal μ v z ≤
      Real.exp (μ ^ 2 * (γ - 1) / (2 * (v : ℝ) * (γ + 1))) *
        gaussianPDFReal μ v (γ⁻¹ * z) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  have hγ1_pos : 0 < γ + 1 := by linarith
  have hsq_diff : -(z - μ) ^ 2 + (γ⁻¹ * z - μ) ^ 2 ≤ μ ^ 2 * (γ - 1) / (γ + 1) := by
    have hcoeff : 0 < 1 - γ⁻¹ ^ 2 := by
      have hinv_lt : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
      nlinarith [inv_pos.mpr hγ_pos]
    have hid : μ ^ 2 * (γ - 1) / (γ + 1) - (-(z - μ) ^ 2 + (γ⁻¹ * z - μ) ^ 2) =
        (1 - γ⁻¹ ^ 2) * (z - μ * γ / (γ + 1)) ^ 2 := by
      field_simp [hγ_pos.ne', hγ1_pos.ne']; ring
    nlinarith [sq_nonneg (z - μ * γ / (γ + 1))]
  have hexp_le : -(z - μ) ^ 2 / (2 * (v : ℝ)) ≤
      μ ^ 2 * (γ - 1) / (2 * (v : ℝ) * (γ + 1)) + -(γ⁻¹ * z - μ) ^ 2 / (2 * (v : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hsq_diff (by positivity : 0 ≤ 2 * (v : ℝ))
    have heq1 : (-(z - μ) ^ 2 + (γ⁻¹ * z - μ) ^ 2) / (2 * (v : ℝ)) =
        -(z - μ) ^ 2 / (2 * (v : ℝ)) - -(γ⁻¹ * z - μ) ^ 2 / (2 * (v : ℝ)) := by ring
    have heq2 : μ ^ 2 * (γ - 1) / (γ + 1) / (2 * (v : ℝ)) =
        μ ^ 2 * (γ - 1) / (2 * (v : ℝ) * (γ + 1)) := by field_simp [hγ1_pos.ne', hv_pos.ne']
    linarith
  rw [congrFun (gaussianPDFReal_def μ v) z, congrFun (gaussianPDFReal_def μ v) (γ⁻¹ * z)]
  calc (√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(z - μ) ^ 2 / (2 * (v : ℝ)))
      ≤ (√(2 * π * (v : ℝ)))⁻¹ * Real.exp (μ ^ 2 * (γ - 1) / (2 * (v : ℝ) * (γ + 1)) +
          -(γ⁻¹ * z - μ) ^ 2 / (2 * (v : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    _ = Real.exp (μ ^ 2 * (γ - 1) / (2 * (v : ℝ) * (γ + 1))) *
          ((√(2 * π * (v : ℝ)))⁻¹ * Real.exp (-(γ⁻¹ * z - μ) ^ 2 / (2 * (v : ℝ)))) := by
        rw [Real.exp_add]; ring

/-- **Lemma 2 (`arXiv:2108.06694v1`)**: Any Lebesgue measurable (`AEMeasurable f volume`) solution
of the quadratic functional equation is integrable with respect to every Gaussian distribution
`gaussianReal μ v` (`μ : ℝ`, `v : ℝ≥0`). -/
theorem IsQuadraticEq.integrable_gaussianReal {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hq : IsQuadraticEq f) (μ : ℝ) (v : ℝ≥0) :
    Integrable f (gaussianReal μ v) := by
  by_cases hv : v = 0
  · subst hv; rw [gaussianReal_zero_var]; exact integrable_dirac (by simp)
  · let f₀ : ℝ → ℝ := hf.mk f
    have hf₀_meas : Measurable f₀ := hf.measurable_mk
    have hae_f : f =ᵐ[volume] f₀ := hf.ae_eq_mk
    let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | |f₀ (p.2 * p.1)| = p.2 ^ 2 * |f₀ p.1|}
    have hA_meas : MeasurableSet A := measurableSet_eq_fun
      (continuous_abs.measurable.comp (hf₀_meas.comp (measurable_snd.mul measurable_fst)))
      ((measurable_snd.pow_const 2).mul (continuous_abs.measurable.comp
        (hf₀_meas.comp measurable_fst)))
    have hyx : ∀ᵐ y ∂volume, ∀ᵐ x ∂volume, |f₀ (y * x)| = y ^ 2 * |f₀ x| := by
      have hne0 : ∀ᵐ y ∂volume, (y : ℝ) ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with y hy
      filter_upwards [hq.ae_eq_abs_mul_volume hf y, hae_f, ae_eq_comp_mul_left hae_f hy]
        with x hx hfx hxmul
      rw [← hxmul, ← hfx, hx]
    have hxy : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, |f₀ (y * x)| = y ^ 2 * |f₀ x| :=
      (Measure.ae_ae_comm (μ := volume) (ν := volume) hA_meas).mpr hyx
    have hgood : ∀ᵐ x ∂volume, Integrable (fun y ↦ f₀ (y * x)) (gaussianReal μ v) := by
      filter_upwards [hxy] with x hx
      have hx_gauss : (fun y ↦ |f₀ (y * x)|) =ᵐ[gaussianReal μ v] fun y ↦ y ^ 2 * |f₀ x| :=
        (gaussianReal_absolutelyContinuous μ hv).ae_le hx
      have hsq_int : Integrable (fun y : ℝ ↦ y ^ 2 * |f₀ x|) (gaussianReal μ v) :=
        ((memLp_id_gaussianReal' 2 (by simp)).integrable_sq).mul_const |f₀ x|
      refine (integrable_norm_iff (hf₀_meas.comp (measurable_mul_const x)).aestronglyMeasurable).mp
        ?_
      simpa only [Real.norm_eq_abs, Function.comp_def] using hsq_int.congr hx_gauss.symm
    have hne : ({x : ℝ | Integrable (fun y ↦ f₀ (y * x)) (gaussianReal μ v)} ∩ Ioi 1).Nonempty := by
      refine nonempty_of_measure_ne_zero (μ := volume) ?_
      rw [inter_comm, measure_inter_conull hgood, Real.volume_Ioi]
      exact ENNReal.top_ne_zero
    obtain ⟨γ, hγ_int, hγ_gt⟩ := hne
    have hγ_ne : γ ≠ 0 := (zero_lt_one.trans hγ_gt).ne'
    have hvol_γ : Integrable (fun y ↦ gaussianPDFReal μ v y * f₀ (y * γ)) volume := by
      simpa only [smul_eq_mul] using
        (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp
          hγ_int
    have hvol_inv : Integrable (fun z ↦ gaussianPDFReal μ v (γ⁻¹ * z) * f₀ z) volume := by
      refine (integrable_comp_mul_left_iff
        (fun z ↦ gaussianPDFReal μ v (γ⁻¹ * z) * f₀ z) hγ_ne).mp ?_
      refine hvol_γ.congr (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [inv_mul_cancel_left₀ hγ_ne, mul_comm γ y]
    let C : ℝ := Real.exp (μ ^ 2 * (γ - 1) / (2 * (v : ℝ) * (γ + 1)))
    have hvol_f₀ : Integrable (fun z ↦ gaussianPDFReal μ v z * f₀ z) volume := by
      refine (hvol_inv.norm.const_mul C).mono'
        ((measurable_gaussianPDFReal μ v).mul hf₀_meas).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      calc gaussianPDFReal μ v z * |f₀ z|
          ≤ (C * gaussianPDFReal μ v (γ⁻¹ * z)) * |f₀ z| :=
            mul_le_mul_of_nonneg_right (gaussianPDFReal_le_const_mul_inv_mul hv hγ_gt z)
              (abs_nonneg _)
        _ = C * (gaussianPDFReal μ v (γ⁻¹ * z) * |f₀ z|) := by ring
    have hf₀_gauss : Integrable f₀ (gaussianReal μ v) :=
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mpr
        (by simpa only [smul_eq_mul] using hvol_f₀)
    exact hf₀_gauss.congr ((gaussianReal_absolutelyContinuous μ hv).ae_le hae_f.symm)

private lemma integrable_comp_of_integrable_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P)
    (hInt : Integrable f (gaussianReal μ v)) :
    Integrable (fun ω ↦ f (X ω)) P := by
  by_cases hv : v = 0
  · subst hv
    have hX_ae : X =ᵐ[P] fun _ ↦ μ := by
      rw [Filter.EventuallyEq, ae_iff]
      have hmeas : MeasurableSet ({μ} : Set ℝ)ᶜ := (measurableSet_singleton μ).compl
      change P (X ⁻¹' {μ}ᶜ) = 0
      rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas, hX.map_eq,
        gaussianReal_zero_var, Measure.dirac_apply' _ hmeas]; simp
    have := hX.isProbabilityMeasure
    exact (integrable_const (f μ)).congr (hX_ae.mono fun ω hω ↦ by simp [hω])
  · have hf_gauss : AEStronglyMeasurable f (P.map X) :=
      hX.map_eq ▸ (hf.mono_ac (gaussianReal_absolutelyContinuous μ hv)).aestronglyMeasurable
    exact (integrable_map_measure hf_gauss hX.aemeasurable).mp (hX.map_eq ▸ hInt)

/-- Any random variable with a Gaussian law composed with a Lebesgue measurable
(`AEMeasurable f volume`) solution of the quadratic functional equation is integrable. -/
theorem IsQuadraticEq.integrable_of_hasLaw_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hq : IsQuadraticEq f)
    {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    Integrable (fun ω ↦ f (X ω)) P :=
  integrable_comp_of_integrable_gaussianReal hf hX (hq.integrable_gaussianReal hf μ v)

/-- **Remark 1 (`arXiv:2108.06694v1`)**: Any Lebesgue measurable (`AEMeasurable f volume`)
solution of the quadratic functional equation is locally Lebesgue integrable on `ℝ`. -/
theorem IsQuadraticEq.locallyIntegrable {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hq : IsQuadraticEq f) :
    LocallyIntegrable f volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  obtain ⟨R, hKR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hK.isBounded
  have hpdf_int : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * f x) volume := by
    simpa only [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp (hq.integrable_gaussianReal hf 0 1)
  let c : ℝ := (√(2 * π))⁻¹ * Real.exp (-R ^ 2 / 2)
  have hc_pos : 0 < c := by positivity
  refine (hpdf_int.norm.const_mul c⁻¹).integrableOn.mono' hf.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have hxR : |x| ≤ R := by
    have hmem := hKR hx
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  have hsq_le : x ^ 2 ≤ R ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hxR 2
  have hc_le : c ≤ gaussianPDFReal 0 1 x := by
    rw [congrFun (gaussianPDFReal_def 0 1) x]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  calc |f x| = c⁻¹ * (c * |f x|) := by field_simp [hc_pos.ne']
    _ ≤ c⁻¹ * (gaussianPDFReal 0 1 x * |f x|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_le (abs_nonneg _))
          (inv_pos.mpr hc_pos).le

/-- Every Lebesgue measurable (`AEMeasurable f volume`) solution of the quadratic functional
equation is continuous on `ℝ` (and hence of the form `x ↦ f 1 * x ^ 2`). -/
theorem IsQuadraticEq.continuous_of_measurable {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hq : IsQuadraticEq f) : Continuous f := by
  have hint_std : Integrable f (gaussianReal 0 1) := hq.integrable_gaussianReal hf 0 1
  have hf_gauss1 : AEStronglyMeasurable f (gaussianReal 0 1) :=
    (hf.mono_ac (gaussianReal_absolutelyContinuous 0 one_ne_zero)).aestronglyMeasurable
  let c : ℝ := ∫ y : ℝ, f y ∂(gaussianReal 0 1)
  have hrepr : ∀ x : ℝ, f x = backwardHeatConv f ((2 : ℝ≥0) - 1) x - c := fun x ↦ by
    have hadd_law : HasLaw (fun y : ℝ ↦ x + y) (gaussianReal x 1) (gaussianReal 0 1) := by
      simpa only [zero_add, id_eq] using
        gaussianReal_const_add (HasLaw.id (μ := gaussianReal 0 1)) x
    have hsub_law : HasLaw (fun y : ℝ ↦ x - y) (gaussianReal x 1) (gaussianReal 0 1) := by
      simpa only [sub_zero, id_eq] using
        gaussianReal_const_sub (HasLaw.id (μ := gaussianReal 0 1)) x
    have hf_gaussx : AEStronglyMeasurable f (gaussianReal x 1) :=
      (hf.mono_ac (gaussianReal_absolutelyContinuous x one_ne_zero)).aestronglyMeasurable
    have hint_add : Integrable (fun y : ℝ ↦ f (x + y)) (gaussianReal 0 1) :=
      hq.integrable_of_hasLaw_gaussianReal hf hadd_law
    have hint_sub : Integrable (fun y : ℝ ↦ f (x - y)) (gaussianReal 0 1) :=
      hq.integrable_of_hasLaw_gaussianReal hf hsub_law
    have heq_int : ∫ y : ℝ, f (x - y) ∂(gaussianReal 0 1) =
        ∫ y : ℝ, f (x + y) ∂(gaussianReal 0 1) := by
      have h1 := hsub_law.integral_comp hf_gaussx
      have h2 := hadd_law.integral_comp hf_gaussx
      dsimp only [Function.comp_def] at h1 h2
      exact h1.trans h2.symm
    have hlaw_eq :
        2 * ∫ y : ℝ, f (x + y) ∂(gaussianReal 0 1) = 2 * f x + 2 * c := by
      have hfun : (fun y : ℝ ↦ f (x + y) + f (x - y)) = fun y : ℝ ↦ 2 * f x + 2 * f y :=
        funext fun y ↦ hq x y
      have hI1 : ∫ y : ℝ, (f (x + y) + f (x - y)) ∂(gaussianReal 0 1) =
          (∫ y : ℝ, f (x + y) ∂(gaussianReal 0 1)) + ∫ y : ℝ, f (x - y) ∂(gaussianReal 0 1) :=
        integral_add hint_add hint_sub
      have hI2 : ∫ y : ℝ, (2 * f x + 2 * f y) ∂(gaussianReal 0 1) = 2 * f x + 2 * c := by
        rw [integral_add (integrable_const _) (hint_std.const_mul 2), integral_const,
          probReal_univ, one_smul, integral_const_mul]
      rw [hfun, hI2] at hI1; linarith [heq_int]
    have hconv : ∫ y : ℝ, f (x + y) ∂(gaussianReal 0 1) =
        backwardHeatConv f ((2 : ℝ≥0) - 1) x := by
      have h21 : Real.toNNReal (((2 : ℝ≥0) : ℝ) - 1) = 1 := by ext; norm_num
      have hcomp := hadd_law.integral_comp hf_gaussx
      dsimp only [Function.comp_def] at hcomp
      have hsmul := integral_gaussianReal_eq_integral_smul (μ := x) (v := 1) (f := f) one_ne_zero
      simp only [smul_eq_mul] at hsmul
      rw [backwardHeatConv_apply, h21, ← hsmul, ← hcomp]
    linarith [hconv]
  let f₀ : ℝ → ℝ := hf.mk f
  have hconv_eq : (fun x : ℝ ↦ backwardHeatConv f ((2 : ℝ≥0) - 1) x) =
      fun x : ℝ ↦ backwardHeatConv f₀ ((2 : ℝ≥0) - 1) x := by
    ext x; simp only [backwardHeatConv_apply]
    exact integral_congr_ae (hf.ae_eq_mk.mono fun y hy ↦ by dsimp only; rw [hy])
  have hInt2₀ : Integrable f₀ (gaussianReal 0 2) :=
    (hq.integrable_gaussianReal hf 0 2).congr
      ((gaussianReal_absolutelyContinuous 0 (by norm_num)).ae_le hf.ae_eq_mk)
  have hcont_conv : Continuous (fun x : ℝ ↦ backwardHeatConv f ((2 : ℝ≥0) - 1) x) := by
    rw [hconv_eq]
    exact continuous_backwardHeatConv_space (T := 2) zero_lt_two hf.measurable_mk hInt2₀
      zero_lt_one one_lt_two
  rw [funext hrepr]; exact hcont_conv.sub continuous_const


section QuadraticPreBrownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- For a pre-Brownian motion `W` and a Lebesgue measurable (`AEMeasurable f volume`) solution `f`
of `Papers.arxiv_2108_06694.IsQuadraticEq`, `f (x + W t)` is `P`-integrable for all `t : ℝ≥0` and
`x : ℝ`. -/
theorem integrable_const_add_of_isQuadraticEq (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hq : IsQuadraticEq f) (t : ℝ≥0) (x : ℝ) :
    Integrable (fun ω ↦ f (x + W t ω)) P :=
  hq.integrable_of_hasLaw_gaussianReal hf
    (by simpa only [zero_add] using gaussianReal_const_add (hW.hasLaw_eval t) x)

/-- For a pre-Brownian motion `W` and a Lebesgue measurable (`AEMeasurable f volume`) solution `f`
of `Papers.arxiv_2108_06694.IsQuadraticEq`, `f (W t)` is `P`-integrable for all `t : ℝ≥0`. -/
theorem integrable_eval_of_isQuadraticEq (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hq : IsQuadraticEq f) (t : ℝ≥0) :
    Integrable (fun ω ↦ f (W t ω)) P :=
  hq.integrable_of_hasLaw_gaussianReal hf (hW.hasLaw_eval t)

/-- Expectation additivity for shifted pre-Brownian motion under a Lebesgue measurable
(`AEMeasurable f volume`) solution of `Papers.arxiv_2108_06694.IsQuadraticEq`:
`E[f (x + W t)] = E[f (W t - W s)] + E[f (x + W s)]` for `s ≤ t`. -/
theorem integral_const_add_of_isQuadraticEq (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hq : IsQuadraticEq f) {s t : ℝ≥0} (hst : s ≤ t)
    (x : ℝ) :
    ∫ ω, f (x + W t ω) ∂P = ∫ ω, f (W t ω - W s ω) ∂P + ∫ ω, f (x + W s ω) ∂P := by
  have hf_meas : Measurable f := (hq.continuous_of_measurable hf).measurable
  have hlaw_t : HasLaw (fun ω ↦ x + W t ω) (gaussianReal x t) P := by
    simpa only [zero_add] using gaussianReal_const_add (hW.hasLaw_eval t) x
  have hlaw_refl : HasLaw (fun ω ↦ 2 * W s ω - W t ω + x) (gaussianReal x t) P := by
    simpa only [zero_add] using gaussianReal_add_const (hasLaw_two_mul_sub_of_le hW hst) x
  have hint_t : Integrable (fun ω ↦ f (x + W t ω)) P :=
    hq.integrable_of_hasLaw_gaussianReal hf hlaw_t
  have hint_refl : Integrable (fun ω ↦ f (2 * W s ω - W t ω + x)) P :=
    hq.integrable_of_hasLaw_gaussianReal hf hlaw_refl
  have hint_inc : Integrable (fun ω ↦ f (W t ω - W s ω)) P :=
    hq.integrable_of_hasLaw_gaussianReal hf (hW.hasLaw_sub_of_le hst)
  have hint_s : Integrable (fun ω ↦ f (x + W s ω)) P :=
    integrable_const_add_of_isQuadraticEq hW hf hq s x
  have heq_refl : ∫ ω, f (2 * W s ω - W t ω + x) ∂P = ∫ ω, f (x + W t ω) ∂P := by
    have h1 := hlaw_refl.integral_comp hf_meas.aestronglyMeasurable
    have h2 := hlaw_t.integral_comp hf_meas.aestronglyMeasurable
    dsimp only [Function.comp_def] at h1 h2; exact h1.trans h2.symm
  have hpw : ∀ ω : Ω,
      f (x + W t ω) + f (2 * W s ω - W t ω + x) =
        2 * f (W t ω - W s ω) + 2 * f (x + W s ω) := fun ω ↦ by
    have hqω := hq (W t ω - W s ω) (x + W s ω)
    have h1 : (W t ω - W s ω) + (x + W s ω) = x + W t ω := by ring
    have h2 : (W t ω - W s ω) - (x + W s ω) = -(2 * W s ω - W t ω + x) := by ring
    rw [h1, h2, hq.even] at hqω; exact hqω
  have hI1 : ∫ ω, (f (x + W t ω) + f (2 * W s ω - W t ω + x)) ∂P =
      (∫ ω, f (x + W t ω) ∂P) + ∫ ω, f (2 * W s ω - W t ω + x) ∂P :=
    integral_add hint_t hint_refl
  have hI2 : ∫ ω, (2 * f (W t ω - W s ω) + 2 * f (x + W s ω)) ∂P =
      2 * ∫ ω, f (W t ω - W s ω) ∂P + 2 * ∫ ω, f (x + W s ω) ∂P := by
    rw [integral_add (hint_inc.const_mul 2) (hint_s.const_mul 2),
      integral_const_mul, integral_const_mul]
  rw [funext hpw, hI2] at hI1; linarith [heq_refl]

end QuadraticPreBrownian

/-! ### 3. Forward Martingale Implication for the Quadratic Equation -/

section QuadraticMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- If `W` is an `ℱ`-filtered pre-Brownian motion and `f` is a Lebesgue measurable
(`AEMeasurable f volume`) solution of `Papers.arxiv_2108_06694.IsQuadraticEq`, then
`t ↦ f (W t) - E[f (W t)]` is an `ℱ`-martingale. -/
theorem martingale_sub_integral_of_isQuadraticEq (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hq : IsQuadraticEq f) :
    Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P := by
  have := (hWF.hasLaw_eval 0).isProbabilityMeasure
  have hf_meas : Measurable f := (hq.continuous_of_measurable hf).measurable
  refine ⟨fun t ↦ ((hf_meas.comp (hWF.adapted t)).sub measurable_const).stronglyMeasurable,
    fun s t hst ↦ ?_⟩
  have hint_t : Integrable (fun ω ↦ f (W t ω)) P :=
    integrable_eval_of_isQuadraticEq hWF.toIsPreBrownianReal hf hq t
  have hint_s : Integrable (fun ω ↦ f (W s ω)) P :=
    integrable_eval_of_isQuadraticEq hWF.toIsPreBrownianReal hf hq s
  have hint_refl : Integrable (fun ω ↦ f (2 * W s ω - W t ω)) P :=
    (integrable_comp_two_mul_sub_iff hWF.toIsPreBrownianReal hf_meas hst).mpr hint_t
  have hint_inc : Integrable (fun ω ↦ f (W t ω - W s ω)) P :=
    hq.integrable_of_hasLaw_gaussianReal hf (hWF.hasLaw_sub_of_le hst)
  have hce_refl := condExp_comp_two_mul_sub_ae_eq hWF hf_meas hst hint_t hint_refl
  have hce_inc : P[fun ω ↦ f (W t ω - W s ω) | ℱ s] =ᵐ[P]
      fun _ ↦ ∫ ω', f (W t ω' - W s ω') ∂P :=
    hWF.condExp_comp_sub_eq_integral hst hf_meas.stronglyMeasurable
  have hce_s : P[fun ω ↦ f (W s ω) | ℱ s] =ᵐ[P] fun ω ↦ f (W s ω) :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
      (hf_meas.comp (hWF.adapted s)).stronglyMeasurable hint_s)
  have hpw : (fun ω ↦ f (W t ω) + f (2 * W s ω - W t ω)) =
      fun ω ↦ 2 * f (W t ω - W s ω) + 2 * f (W s ω) := by
    ext ω
    have hqω := hq (W t ω - W s ω) (W s ω)
    have h1 : (W t ω - W s ω) + W s ω = W t ω := by ring
    have h2 : (W t ω - W s ω) - W s ω = -(2 * W s ω - W t ω) := by ring
    rw [h1, h2, hq.even] at hqω; exact hqω
  have hadd_lhs := condExp_add (m := ℱ s) hint_t hint_refl
  have hadd_rhs := condExp_add (m := ℱ s) (hint_inc.const_mul 2) (hint_s.const_mul 2)
  have hmul_inc := condExp_smul (μ := P) (2 : ℝ) (fun ω ↦ f (W t ω - W s ω)) (ℱ s)
  have hmul_s := condExp_smul (μ := P) (2 : ℝ) (fun ω ↦ f (W s ω)) (ℱ s)
  have hsub_t := MeasureTheory.condExp_sub (m := ℱ s) hint_t
    (integrable_const (∫ ω', f (W t ω') ∂P))
  have hconst_t := condExp_const (μ := P) (ℱ.le s) (∫ ω', f (W t ω') ∂P)
  have hint_add := integral_const_add_of_isQuadraticEq hWF.toIsPreBrownianReal hf hq hst 0
  simp only [zero_add] at hint_add
  filter_upwards [hce_refl, hce_inc, hce_s, hadd_lhs, hadd_rhs, hmul_inc, hmul_s, hsub_t]
    with ω hrefl hinc hs hL hR hm1 hm2 hsub
  change P[fun ω' ↦ f (W t ω') + f (2 * W s ω' - W t ω') | ℱ s] ω =
    P[fun ω' ↦ f (W t ω') | ℱ s] ω + P[fun ω' ↦ f (2 * W s ω' - W t ω') | ℱ s] ω at hL
  change P[fun ω' ↦ 2 * f (W t ω' - W s ω') + 2 * f (W s ω') | ℱ s] ω =
    P[fun ω' ↦ 2 * f (W t ω' - W s ω') | ℱ s] ω + P[fun ω' ↦ 2 * f (W s ω') | ℱ s] ω at hR
  change P[fun ω' ↦ 2 * f (W t ω' - W s ω') | ℱ s] ω =
    2 * P[fun ω' ↦ f (W t ω' - W s ω') | ℱ s] ω at hm1
  change P[fun ω' ↦ 2 * f (W s ω') | ℱ s] ω = 2 * P[fun ω' ↦ f (W s ω') | ℱ s] ω at hm2
  change P[fun ω' ↦ f (W t ω') - ∫ ω'', f (W t ω'') ∂P | ℱ s] ω =
    P[fun ω' ↦ f (W t ω') | ℱ s] ω - P[fun _ ↦ ∫ ω'', f (W t ω'') ∂P | ℱ s] ω at hsub
  have heq_cond : P[fun ω' ↦ f (W t ω') + f (2 * W s ω' - W t ω') | ℱ s] ω =
      P[fun ω' ↦ 2 * f (W t ω' - W s ω') + 2 * f (W s ω') | ℱ s] ω := by rw [hpw]
  rw [hL, hR, hrefl, hm1, hm2, hinc, hs] at heq_cond
  have hce_t : P[fun ω' ↦ f (W t ω') | ℱ s] ω =
      (∫ ω', f (W t ω' - W s ω') ∂P) + f (W s ω) := by linarith
  rw [hsub, hce_t, hconst_t, hint_add]; ring

/-- **Forward direction (`i) → ii)`) of the martingale characterization of the quadratic
functional equation**: if `f : ℝ → ℝ` is Lebesgue measurable (`AEMeasurable f volume`) and satisfies
`Papers.arxiv_2108_06694.IsQuadraticEq`,
then `f 0 = 0`, `f` is even and continuous, `f (W t)` is integrable for all `t ≥ 0`,
`f (W t) - E[f (W t)]` is an `ℱ`-martingale, and its sample paths are `P`-a.s. continuous. -/
theorem martingale_and_continuous_of_isQuadraticEq
    {W : ℝ≥0 → Ω → ℝ} (hWF : IsFilteredPreBrownianReal ℱ W P) (hW : IsBrownianReal W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hq : IsQuadraticEq f) :
    f 0 = 0 ∧ Function.Even f ∧ Continuous f ∧
      (∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) ∧
      Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P)) := by
  have hf_cont : Continuous f := hq.continuous_of_measurable hf
  have hmean : ∀ t : ℝ≥0, ∫ ω', f (W t ω') ∂P = f 1 * (t : ℝ) := fun t ↦ by
    have h1 := (hW.hasLaw_eval t).integral_comp hf_cont.measurable.aestronglyMeasurable
    dsimp only [Function.comp_def] at h1
    have h2 : ∫ x : ℝ, f x ∂(gaussianReal 0 t) =
        ∫ x : ℝ, f 1 * x ^ 2 ∂(gaussianReal 0 t) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ hq.eq_const_mul_sq_of_continuous hf_cont x)
    rw [h1, h2, integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal]; simp
  have hmean_cont : Continuous (fun t : ℝ≥0 ↦ ∫ ω', f (W t ω') ∂P) := by
    simp_rw [hmean]; exact continuous_const.mul NNReal.continuous_coe
  refine ⟨hq.map_zero, hq.even, hf_cont,
    fun t ↦ integrable_eval_of_isQuadraticEq hW.toIsPreBrownianReal hf hq t,
    martingale_sub_integral_of_isQuadraticEq hWF hf hq, ?_⟩
  filter_upwards [hW.cont] with ω hω
  exact (hf_cont.comp hω).sub hmean_cont

end QuadraticMartingale

/-! ### 4. Exponential Cauchy Equation on `ℝ≥0` and Forward d'Alembert Martingale -/


private def extendLogHom {g : ℝ≥0 → ℝ} (hg_pos : ∀ t : ℝ≥0, 0 < g t)
    (hg_mul : ∀ s t : ℝ≥0, g (s + t) = g s * g t) : ℝ →+ ℝ where
  toFun x := if 0 ≤ x then Real.log (g x.toNNReal) else -Real.log (g (-x).toNNReal)
  map_zero' := by
    have hg0 : g 0 = 1 := by
      have h00 := hg_mul 0 0
      rw [add_zero] at h00
      exact mul_right_cancel₀ (hg_pos 0).ne' (by linarith)
    simp [hg0]
  map_add' x y := by
    have hlog_nonneg : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
        Real.log (g (u + v).toNNReal) =
          Real.log (g u.toNNReal) + Real.log (g v.toNNReal) := fun u v hu hv ↦ by
      have hnn : (u + v).toNNReal = u.toNNReal + v.toNNReal := by
        ext; simp [Real.coe_toNNReal _ hu, Real.coe_toNNReal _ hv,
          Real.coe_toNNReal _ (add_nonneg hu hv)]
      rw [hnn, hg_mul, Real.log_mul (hg_pos _).ne' (hg_pos _).ne']
    rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
    · simp only [hx, hy, add_nonneg hx hy, ↓reduceIte]; exact hlog_nonneg x y hx hy
    · rcases le_or_gt 0 (x + y) with hxy | hxy
      · simp only [hx, not_le.mpr hy, hxy, ↓reduceIte]
        have h := hlog_nonneg (x + y) (-y) hxy (neg_nonneg.mpr hy.le)
        rw [show x + y + -y = x by ring] at h; linarith
      · simp only [hx, not_le.mpr hy, not_le.mpr hxy, ↓reduceIte]
        have h := hlog_nonneg x (-(x + y)) hx (neg_nonneg.mpr hxy.le)
        rw [show x + -(x + y) = -y by ring] at h; linarith
    · rcases le_or_gt 0 (x + y) with hxy | hxy
      · simp only [not_le.mpr hx, hy, hxy, ↓reduceIte]
        have h := hlog_nonneg (x + y) (-x) hxy (neg_nonneg.mpr hx.le)
        rw [show x + y + -x = y by ring] at h; linarith
      · simp only [not_le.mpr hx, hy, not_le.mpr hxy, ↓reduceIte]
        have h := hlog_nonneg y (-(x + y)) hy (neg_nonneg.mpr hxy.le)
        rw [show y + -(x + y) = -x by ring] at h; linarith
    · have hxy : ¬ 0 ≤ x + y := not_le.mpr (add_neg hx hy)
      simp only [not_le.mpr hx, not_le.mpr hy, hxy, ↓reduceIte]
      have h := hlog_nonneg (-x) (-y) (neg_nonneg.mpr hx.le) (neg_nonneg.mpr hy.le)
      rw [show -x + -y = -(x + y) by ring] at h; linarith

private lemma extendLogHom_apply_coe {g : ℝ≥0 → ℝ} (hg_pos : ∀ t : ℝ≥0, 0 < g t)
    (hg_mul : ∀ s t : ℝ≥0, g (s + t) = g s * g t) (t : ℝ≥0) :
    extendLogHom hg_pos hg_mul (t : ℝ) = Real.log (g t) := by
  change (if 0 ≤ (t : ℝ) then Real.log (g (t : ℝ).toNNReal)
    else -Real.log (g (-(t : ℝ)).toNNReal)) = Real.log (g t)
  simp only [t.coe_nonneg, ↓reduceIte, Real.toNNReal_coe]

private lemma mem_toNNReal_Ioo {a b x : ℝ≥0} (hx : (x : ℝ) ∈ Set.Ioo (a : ℝ) (b : ℝ)) :
    x ∈ Set.Ioo a b :=
  ⟨NNReal.coe_lt_coe.mp hx.1, NNReal.coe_lt_coe.mp hx.2⟩

/-- **Measurable Exponential Cauchy Classification on `ℝ≥0`**: any measurable strictly positive
function `g : ℝ≥0 → ℝ` satisfying `g (s + t) = g s * g t` for all `s, t : ℝ≥0` is of the form
`g t = Real.exp (c * t)` for some `c : ℝ`. -/
theorem exists_exp_mul_of_add_eq_mul_nnreal_of_measurable {g : ℝ≥0 → ℝ}
    (hg_meas : Measurable g) (hg_pos : ∀ t : ℝ≥0, 0 < g t)
    (hg_mul : ∀ s t : ℝ≥0, g (s + t) = g s * g t) :
    ∃ c : ℝ, ∀ t : ℝ≥0, g t = Real.exp (c * (t : ℝ)) := by
  let φ := extendLogHom hg_pos hg_mul
  have hφ_meas : Measurable φ := by
    refine Measurable.ite measurableSet_Ici ?_ ?_
    · exact Real.measurable_log.comp (hg_meas.comp measurable_real_toNNReal)
    · exact (Real.measurable_log.comp
        (hg_meas.comp (measurable_real_toNNReal.comp measurable_neg))).neg
  refine ⟨φ 1, fun t ↦ ?_⟩
  have hφt := eq_mul_one_of_measurable hφ_meas (t : ℝ)
  have hval := extendLogHom_apply_coe hg_pos hg_mul t
  change φ (t : ℝ) = Real.log (g t) at hval
  rw [hval] at hφt
  rw [← hφt, Real.exp_log (hg_pos t)]

/-- **Aczél's Locally Positively Lower-Bounded Exponential Cauchy Classification on `ℝ≥0`**: any
strictly positive solution `g : ℝ≥0 → ℝ` of `g (s + t) = g s * g t` bounded below by a strictly
positive constant `(m : ℝ) > 0` on a nondegenerate open interval `Ioo a b` is of the form
`g t = Real.exp (c * t)`. -/
theorem exists_exp_mul_of_add_eq_mul_nnreal_of_bddBelow_pos {g : ℝ≥0 → ℝ}
    (hg_pos : ∀ t : ℝ≥0, 0 < g t) (hg_mul : ∀ s t : ℝ≥0, g (s + t) = g s * g t)
    {a b m : ℝ≥0} (hab : a < b) (hm : 0 < m) (hbdd : ∀ t ∈ Set.Ioo a b, (m : ℝ) ≤ g t) :
    ∃ c : ℝ, ∀ t : ℝ≥0, g t = Real.exp (c * (t : ℝ)) := by
  let φ := extendLogHom hg_pos hg_mul
  have hφ_bdd : ∀ x ∈ Set.Ioo (a : ℝ) (b : ℝ), Real.log (m : ℝ) ≤ φ x := by
    rintro x ⟨hax, hxb⟩
    have hx_nn : 0 ≤ x := le_trans a.coe_nonneg hax.le
    let t : ℝ≥0 := x.toNNReal
    have ht_coe : (t : ℝ) = x := Real.coe_toNNReal x hx_nn
    have hmem : t ∈ Set.Ioo a b := mem_toNNReal_Ioo (ht_coe ▸ ⟨hax, hxb⟩)
    have hval := extendLogHom_apply_coe hg_pos hg_mul t
    rw [ht_coe] at hval
    change φ x = Real.log (g t) at hval
    rw [hval]
    exact Real.log_le_log (NNReal.coe_pos.mpr hm) (hbdd t hmem)
  refine ⟨φ 1, fun t ↦ ?_⟩
  have hφt := eq_mul_one_of_bddBelow_Ioo (NNReal.coe_lt_coe.mpr hab) hφ_bdd (t : ℝ)
  have hval := extendLogHom_apply_coe hg_pos hg_mul t
  change φ (t : ℝ) = Real.log (g t) at hval
  rw [hval] at hφt
  rw [← hφt, Real.exp_log (hg_pos t)]

/-- **Locally Upper-Bounded Exponential Cauchy Classification on `ℝ≥0`**: any strictly positive
solution `g : ℝ≥0 → ℝ` of `g (s + t) = g s * g t` bounded above on a nondegenerate open interval
`Ioo a b` is of the form `g t = Real.exp (c * t)`. -/
theorem exists_exp_mul_of_add_eq_mul_nnreal_of_bddAbove {g : ℝ≥0 → ℝ}
    (hg_pos : ∀ t : ℝ≥0, 0 < g t) (hg_mul : ∀ s t : ℝ≥0, g (s + t) = g s * g t)
    {a b : ℝ≥0} {M : ℝ} (hab : a < b) (hbdd : ∀ t ∈ Set.Ioo a b, g t ≤ M) :
    ∃ c : ℝ, ∀ t : ℝ≥0, g t = Real.exp (c * (t : ℝ)) := by
  let φ := extendLogHom hg_pos hg_mul
  have hφ_bdd : ∀ x ∈ Set.Ioo (a : ℝ) (b : ℝ), φ x ≤ Real.log (max M 1) := by
    rintro x ⟨hax, hxb⟩
    have hx_nn : 0 ≤ x := le_trans a.coe_nonneg hax.le
    let t : ℝ≥0 := x.toNNReal
    have ht_coe : (t : ℝ) = x := Real.coe_toNNReal x hx_nn
    have hmem : t ∈ Set.Ioo a b := mem_toNNReal_Ioo (ht_coe ▸ ⟨hax, hxb⟩)
    have hval := extendLogHom_apply_coe hg_pos hg_mul t
    rw [ht_coe] at hval
    change φ x = Real.log (g t) at hval
    rw [hval]
    exact Real.log_le_log (hg_pos t) ((hbdd t hmem).trans (le_max_left M 1))
  refine ⟨φ 1, fun t ↦ ?_⟩
  have hφt := eq_mul_one_of_bddAbove_Ioo (NNReal.coe_lt_coe.mpr hab) hφ_bdd (t : ℝ)
  have hval := extendLogHom_apply_coe hg_pos hg_mul t
  change φ (t : ℝ) = Real.log (g t) at hval
  rw [hval] at hφt
  rw [← hφt, Real.exp_log (hg_pos t)]

/-- **Hamel-basis counterexample to unregularized boundedness from below**: there exists a
strictly positive (hence globally bounded below by `0`) function `g : ℝ≥0 → ℝ` satisfying
`g (s + t) = g s * g t` for all `s, t : ℝ≥0` which is not of the form `Real.exp (c * t)` for any
`c : ℝ`. -/
theorem exists_add_eq_mul_nnreal_pos_not_exp :
    ∃ g : ℝ≥0 → ℝ, (∀ t : ℝ≥0, 0 ≤ g t) ∧ (∀ t : ℝ≥0, 0 < g t) ∧
      (∀ s t : ℝ≥0, g (s + t) = g s * g t) ∧
      ¬ ∃ c : ℝ, ∀ t : ℝ≥0, g t = Real.exp (c * (t : ℝ)) := by
  obtain ⟨h, hh1, hhsqrt⟩ := exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one
  refine ⟨fun t ↦ Real.exp (h (t : ℝ)), fun t ↦ Real.exp_nonneg _, fun t ↦ Real.exp_pos _,
    fun s t ↦ by simp only [NNReal.coe_add, map_add, Real.exp_add], ?_⟩
  rintro ⟨c, hc⟩
  have h1 : Real.exp (h 1) = Real.exp (c * 1) := by simpa using hc 1
  have hc0 : c = 0 := by
    have h' := Real.exp_injective h1
    rw [hh1, mul_one] at h'
    exact h'.symm
  have hsqrt : Real.exp (h (√2)) = Real.exp (c * √2) := by
    have hs := hc ⟨√2, Real.sqrt_nonneg 2⟩
    change Real.exp (h (√2)) = Real.exp (c * √2) at hs
    exact hs
  have heq := Real.exp_injective hsqrt
  rw [hhsqrt, hc0, zero_mul] at heq
  exact one_ne_zero heq

/-- **Exponential growth bound for measurable positive solutions of d'Alembert's equation** via
Steinhaus's sumset theorem: any Lebesgue measurable (`AEMeasurable f volume`) strictly positive
solution `f` of `Real.IsDAlembert` satisfies `f x ≤ A * Real.exp (B * |x|)` for some `A > 0` and
`B ≥ 0`. -/
theorem exists_exp_abs_bound_of_measurable_of_pos {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hd : IsDAlembert f) :
    ∃ A > 0, ∃ B ≥ 0, ∀ x : ℝ, f x ≤ A * Real.exp (B * |x|) := by
  have hsub_le : ∀ x y : ℝ, f (x - y) ≤ 2 * f x * f y := fun x y ↦ by
    have hxy := (isDAlembert_iff f).mp hd x y; linarith [hf_pos (x + y)]
  have hadd_le : ∀ x y : ℝ, f (x + y) ≤ 2 * f x * f y := fun x y ↦ by
    have hxy := (isDAlembert_iff f).mp hd x y; linarith [hf_pos (x - y)]
  have hf0 : f 0 = 1 := hd.apply_zero_eq_zero_or_one.resolve_left (hf_pos 0).ne'
  let g : ℝ → ℝ := hf.mk f
  let N₀ : Set ℝ := toMeasurable volume {x : ℝ | f x ≠ g x}
  have hN₀_meas : MeasurableSet N₀ := measurableSet_toMeasurable volume _
  have hN₀_zero : volume N₀ = 0 := (measure_toMeasurable _).trans hf.ae_eq_mk
  let S : ℕ → Set ℝ := fun n ↦ {x : ℝ | g x ≤ (n : ℝ)} \ N₀
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    (measurableSet_le hf.measurable_mk measurable_const).diff hN₀_meas
  have hNc_inf : volume N₀ᶜ = ⊤ := by
    have huniv : volume (univ : Set ℝ) = ⊤ := Real.volume_univ
    rw [← union_compl_self N₀, measure_union disjoint_compl_right hN₀_meas.compl, hN₀_zero,
      zero_add] at huniv
    exact huniv
  have hpos_ex : ∃ N : ℕ, 0 < volume (S N) := by
    by_contra hall; push Not at hall
    have hcov : N₀ᶜ ⊆ ⋃ n : ℕ, S n := fun x hx ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge (g x); exact mem_iUnion.mpr ⟨n, hn, hx⟩
    have h0 := measure_mono_null hcov (measure_iUnion_null fun n ↦ le_antisymm (hall n) zero_le)
    rw [hNc_inf] at h0; exact ENNReal.top_ne_zero h0
  obtain ⟨N, hN_pos⟩ := hpos_ex
  obtain ⟨a, b, hab, hsub⟩ :=
    exists_Ioo_subset_add_of_volume_pos (hS_meas N).nullMeasurableSet (hS_meas N).nullMeasurableSet
      hN_pos hN_pos
  let c : ℝ := (a + b) / 2
  let δ : ℝ := (b - a) / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hc_mem : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hIoo_le : ∀ z ∈ Ioo a b, f z ≤ 2 * (N : ℝ) ^ 2 := fun z hz ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := hsub hz
    have hfu : f u = g u := by by_contra hne; exact hu.2 (subset_toMeasurable volume _ hne)
    have hfv : f v = g v := by by_contra hne; exact hv.2 (subset_toMeasurable volume _ hne)
    calc f (u + v) ≤ 2 * f u * f v := hadd_le u v
      _ ≤ 2 * (N : ℝ) * (N : ℝ) := mul_le_mul
          (mul_le_mul_of_nonneg_left (hfu ▸ hu.1) zero_le_two) (hfv ▸ hv.1) (hf_pos v).le
          (by positivity)
      _ = 2 * (N : ℝ) ^ 2 := by ring
  let M : ℝ := max 1 (2 * (2 * (N : ℝ) ^ 2) ^ 2)
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hM_loc : ∀ z : ℝ, |z| ≤ δ → f z ≤ M := fun z hz ↦ by
    have hcz : c + z ∈ Ioo a b := by
      have hbd := abs_le.mp hz
      exact ⟨by dsimp [c, δ] at hbd ⊢; linarith, by dsimp [c, δ] at hbd ⊢; linarith⟩
    calc f z = f ((c + z) - c) := by ring_nf
      _ ≤ 2 * f (c + z) * f c := hsub_le (c + z) c
      _ ≤ 2 * (2 * (N : ℝ) ^ 2) * (2 * (N : ℝ) ^ 2) := mul_le_mul
          (mul_le_mul_of_nonneg_left (hIoo_le (c + z) hcz) zero_le_two) (hIoo_le c hc_mem)
          (hf_pos c).le (by positivity)
      _ = 2 * (2 * (N : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ M := le_max_right _ _
  have hstep : ∀ k : ℕ, ∀ x : ℝ, |x| ≤ (k : ℝ) * δ → f x ≤ M * (2 * M) ^ k := by
    intro k; have h2M_ge_one : 1 ≤ 2 * M := by linarith
    induction k with
    | zero =>
      intro x hx
      have hx0 : x = 0 := abs_eq_zero.mp (le_antisymm (by simpa using hx) (abs_nonneg x))
      rw [hx0, hf0, pow_zero, mul_one]; exact hM_ge_one
    | succ k ih =>
      intro x hx
      by_cases hle : |x| ≤ δ
      · exact (hM_loc x hle).trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ h2M_ge_one))
      · push Not at hle
        let s : ℝ := if 0 ≤ x then δ else -δ
        have hs_abs : |s| ≤ δ := by by_cases hx0 : 0 ≤ x <;> simp [s, hx0, abs_of_pos hδ_pos]
        have hxs_le : |x - s| ≤ (k : ℝ) * δ := by
          push_cast at hx
          by_cases hx0 : 0 ≤ x
          · simp only [s, hx0, ↓reduceIte]; rw [abs_of_nonneg hx0] at hx hle
            rw [abs_of_nonneg (by linarith)]; linarith
          · simp only [s, hx0, ↓reduceIte, sub_neg_eq_add]
            rw [abs_of_neg (not_le.mp hx0)] at hx hle
            rw [abs_of_nonpos (by linarith)]; linarith
        calc f x = f ((x - s) + s) := by ring_nf
          _ ≤ 2 * f (x - s) * f s := hadd_le (x - s) s
          _ ≤ 2 * (M * (2 * M) ^ k) * M := mul_le_mul
              (mul_le_mul_of_nonneg_left (ih (x - s) hxs_le) zero_le_two) (hM_loc s hs_abs)
              (hf_pos s).le (by positivity)
          _ = M * (2 * M) ^ (k + 1) := by rw [pow_succ]; ring
  let B : ℝ := Real.log (2 * M) / δ
  have h2M_pos : 0 < 2 * M := by linarith
  have h2M_gt_one : 1 < 2 * M := by linarith
  refine ⟨2 * M ^ 2, by positivity, B, div_nonneg (Real.log_pos h2M_gt_one).le hδ_pos.le,
    fun x ↦ ?_⟩
  let k : ℕ := Nat.floor (|x| / δ) + 1
  have hk_gt : |x| ≤ (k : ℝ) * δ := by
    have hlt : |x| / δ < (k : ℝ) := by dsimp [k]; push_cast; exact Nat.lt_floor_add_one (|x| / δ)
    exact (div_lt_iff₀ hδ_pos).mp hlt |>.le
  have hk_le : (k : ℝ) ≤ |x| / δ + 1 := by
    dsimp [k]; push_cast; linarith [Nat.floor_le (div_nonneg (abs_nonneg x) hδ_pos.le)]
  calc f x ≤ M * (2 * M) ^ k := hstep k x hk_gt
    _ = M * Real.exp ((k : ℝ) * Real.log (2 * M)) := by rw [Real.exp_nat_mul, Real.exp_log h2M_pos]
    _ = M * Real.exp (Real.log (2 * M) * (k : ℝ)) := by rw [mul_comm (k : ℝ)]
    _ ≤ M * Real.exp (Real.log (2 * M) * (|x| / δ + 1)) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk_le (Real.log_pos h2M_gt_one).le))
        (by positivity)
    _ = (2 * M ^ 2) * Real.exp (B * |x|) := by
        rw [mul_add, mul_one, Real.exp_add, Real.exp_log h2M_pos]
        have harg : Real.log (2 * M) * (|x| / δ) = B * |x| := by dsimp [B]; ring
        rw [harg]; ring

/-- Every Lebesgue measurable (`AEMeasurable f volume`) strictly positive solution of d'Alembert's
functional equation is integrable against every Gaussian law `gaussianReal μ v`. -/
theorem integrable_gaussianReal_of_pos {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hd : IsDAlembert f) (μ : ℝ) (v : ℝ≥0) :
    Integrable f (gaussianReal μ v) := by
  by_cases hv : v = 0
  · subst hv; rw [gaussianReal_zero_var]; exact integrable_dirac (by simp)
  · obtain ⟨A, _, B, _, hbd⟩ := exists_exp_abs_bound_of_measurable_of_pos hf hf_pos hd
    have hdom : Integrable (fun x : ℝ ↦ A * (Real.exp (B * x) + Real.exp (-B * x)))
        (gaussianReal μ v) :=
      ((integrable_exp_mul_gaussianReal B).add (integrable_exp_mul_gaussianReal (-B))).const_mul A
    refine hdom.mono' (hf.mono_ac (gaussianReal_absolutelyContinuous μ hv)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hf_pos x)]
    refine (hbd x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases abs_choice x with hx | hx <;> rw [hx]
    · linarith [Real.exp_pos (-B * x)]
    · rw [show B * -x = -B * x by ring]; linarith [Real.exp_pos (B * x)]

/-- Every random variable with a Gaussian law composed with a Lebesgue measurable
(`AEMeasurable f volume`) strictly positive solution of d'Alembert's functional equation is
integrable. -/
theorem integrable_of_hasLaw_gaussianReal_of_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hd : IsDAlembert f) {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) :
    Integrable (fun ω ↦ f (X ω)) P :=
  integrable_comp_of_integrable_gaussianReal hf hX (integrable_gaussianReal_of_pos hf hf_pos hd μ v)

/-- Every Lebesgue measurable (`AEMeasurable f volume`) strictly positive solution of d'Alembert's
functional equation is continuous on `ℝ`. -/
theorem continuous_of_measurable_of_pos {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hd : IsDAlembert f) : Continuous f := by
  have hint_std : Integrable f (gaussianReal 0 1) :=
    integrable_gaussianReal_of_pos hf hf_pos hd 0 1
  let c : ℝ := ∫ y : ℝ, f y ∂(gaussianReal 0 1)
  have hc_pos : 0 < c := by
    have hsupp : Function.support f = univ := eq_univ_iff_forall.mpr fun y ↦ (hf_pos y).ne'
    dsimp [c]
    rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hf_pos y).le) hint_std, hsupp, measure_univ]
    exact zero_lt_one
  have hrepr : ∀ x : ℝ, f x = c⁻¹ * backwardHeatConv f ((2 : ℝ≥0) - 1) x := fun x ↦ by
    have hadd_law : HasLaw (fun y : ℝ ↦ x + y) (gaussianReal x 1) (gaussianReal 0 1) := by
      simpa only [zero_add, id_eq] using
        gaussianReal_const_add (HasLaw.id (μ := gaussianReal 0 1)) x
    have hsub_law : HasLaw (fun y : ℝ ↦ x - y) (gaussianReal x 1) (gaussianReal 0 1) := by
      simpa only [sub_zero, id_eq] using
        gaussianReal_const_sub (HasLaw.id (μ := gaussianReal 0 1)) x
    have hf_gaussx : AEStronglyMeasurable f (gaussianReal x 1) :=
      (hf.mono_ac (gaussianReal_absolutelyContinuous x one_ne_zero)).aestronglyMeasurable
    have hint_add : Integrable (fun y : ℝ ↦ f (x + y)) (gaussianReal 0 1) :=
      integrable_of_hasLaw_gaussianReal_of_pos hf hf_pos hd hadd_law
    have hint_sub : Integrable (fun y : ℝ ↦ f (x - y)) (gaussianReal 0 1) :=
      integrable_of_hasLaw_gaussianReal_of_pos hf hf_pos hd hsub_law
    have heq_int : ∫ y : ℝ, f (x - y) ∂(gaussianReal 0 1) =
        ∫ y : ℝ, f (x + y) ∂(gaussianReal 0 1) := by
      have h1 := hsub_law.integral_comp hf_gaussx
      have h2 := hadd_law.integral_comp hf_gaussx
      dsimp only [Function.comp_def] at h1 h2; exact h1.trans h2.symm
    have hmul_eq : 2 * ∫ y : ℝ, f (x + y) ∂(gaussianReal 0 1) = 2 * f x * c := by
      have hfun : (fun y : ℝ ↦ f (x + y) + f (x - y)) = fun y : ℝ ↦ (2 * f x) * f y :=
        funext fun y ↦ by simpa only [mul_assoc] using (isDAlembert_iff f).mp hd x y
      have hI1 : ∫ y : ℝ, (f (x + y) + f (x - y)) ∂(gaussianReal 0 1) =
          (∫ y : ℝ, f (x + y) ∂(gaussianReal 0 1)) + ∫ y : ℝ, f (x - y) ∂(gaussianReal 0 1) :=
        integral_add hint_add hint_sub
      have hI2 : ∫ y : ℝ, ((2 * f x) * f y) ∂(gaussianReal 0 1) = (2 * f x) * c :=
        integral_const_mul _ _
      rw [hfun, hI2] at hI1; linarith [heq_int]
    have hconv : ∫ y : ℝ, f (x + y) ∂(gaussianReal 0 1) =
        backwardHeatConv f ((2 : ℝ≥0) - 1) x := by
      have h21 : Real.toNNReal (((2 : ℝ≥0) : ℝ) - 1) = 1 := by ext; norm_num
      have hcomp := hadd_law.integral_comp hf_gaussx
      dsimp only [Function.comp_def] at hcomp
      have hsmul := integral_gaussianReal_eq_integral_smul (μ := x) (v := 1) (f := f) one_ne_zero
      simp only [smul_eq_mul] at hsmul
      rw [backwardHeatConv_apply, h21, ← hsmul, ← hcomp]
    rw [← hconv]; have hhalf : ∫ y : ℝ, f (x + y) ∂(gaussianReal 0 1) = f x * c := by linarith
    rw [hhalf]; field_simp [hc_pos.ne']
  let f₀ : ℝ → ℝ := hf.mk f
  have hconv_eq : (fun x : ℝ ↦ backwardHeatConv f ((2 : ℝ) - 1) x) =
      fun x : ℝ ↦ backwardHeatConv f₀ ((2 : ℝ) - 1) x := by
    ext x; simp only [backwardHeatConv_apply]
    exact integral_congr_ae (hf.ae_eq_mk.mono fun y hy ↦ by dsimp only; rw [hy])
  have hInt2₀ : Integrable f₀ (gaussianReal 0 2) :=
    (integrable_gaussianReal_of_pos hf hf_pos hd 0 2).congr
      ((gaussianReal_absolutelyContinuous 0 (by norm_num)).ae_le hf.ae_eq_mk)
  rw [funext hrepr]
  refine continuous_const.mul ?_
  change Continuous (fun x : ℝ ↦ backwardHeatConv f ((2 : ℝ) - 1) x)
  rw [hconv_eq]
  exact continuous_backwardHeatConv_space (T := 2) zero_lt_two hf.measurable_mk hInt2₀
    zero_lt_one one_lt_two

section DAlembertPreBrownian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- For a pre-Brownian motion `W` and a Lebesgue measurable (`AEMeasurable f volume`) strictly
positive solution `f` of `Real.IsDAlembert`, `f (x + W t)` is `P`-integrable for all `t : ℝ≥0`
and `x : ℝ`. -/
theorem integrable_const_add_of_isDAlembert (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hf_pos : ∀ x : ℝ, 0 < f x) (hd : Real.IsDAlembert f)
    (t : ℝ≥0) (x : ℝ) :
    Integrable (fun ω ↦ f (x + W t ω)) P :=
  integrable_of_hasLaw_gaussianReal_of_pos hf hf_pos hd
    (by simpa only [zero_add] using gaussianReal_const_add (hW.hasLaw_eval t) x)

/-- For a pre-Brownian motion `W` and a Lebesgue measurable (`AEMeasurable f volume`) strictly
positive solution `f` of `Real.IsDAlembert`, `f (W t)` is `P`-integrable for all `t : ℝ≥0`. -/
theorem integrable_eval_of_isDAlembert (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hf_pos : ∀ x : ℝ, 0 < f x) (hd : Real.IsDAlembert f)
    (t : ℝ≥0) :
    Integrable (fun ω ↦ f (W t ω)) P :=
  integrable_of_hasLaw_gaussianReal_of_pos hf hf_pos hd (hW.hasLaw_eval t)

/-- Expectation multiplicativity for shifted pre-Brownian motion under a Lebesgue measurable
(`AEMeasurable f volume`) strictly positive solution `f` of `Real.IsDAlembert`:
`E[f (x + W t)] = E[f (W t - W s)] * E[f (x + W s)]` for `s ≤ t`. -/
theorem integral_const_add_of_isDAlembert (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hf_pos : ∀ x : ℝ, 0 < f x) (hd : Real.IsDAlembert f)
    {s t : ℝ≥0} (hst : s ≤ t) (x : ℝ) :
    ∫ ω, f (x + W t ω) ∂P = (∫ ω, f (W t ω - W s ω) ∂P) * ∫ ω, f (x + W s ω) ∂P := by
  have hf_meas : Measurable f := (continuous_of_measurable_of_pos hf hf_pos hd).measurable
  have hlaw_t : HasLaw (fun ω ↦ x + W t ω) (gaussianReal x t) P := by
    simpa only [zero_add] using gaussianReal_const_add (hW.hasLaw_eval t) x
  have hlaw_refl : HasLaw (fun ω ↦ 2 * W s ω - W t ω + x) (gaussianReal x t) P := by
    simpa only [zero_add] using gaussianReal_add_const (hasLaw_two_mul_sub_of_le hW hst) x
  have hint_t : Integrable (fun ω ↦ f (x + W t ω)) P :=
    integrable_of_hasLaw_gaussianReal_of_pos hf hf_pos hd hlaw_t
  have hint_refl : Integrable (fun ω ↦ f (2 * W s ω - W t ω + x)) P :=
    integrable_of_hasLaw_gaussianReal_of_pos hf hf_pos hd hlaw_refl
  have heq_refl : ∫ ω, f (2 * W s ω - W t ω + x) ∂P = ∫ ω, f (x + W t ω) ∂P := by
    have h1 := hlaw_refl.integral_comp hf_meas.aestronglyMeasurable
    have h2 := hlaw_t.integral_comp hf_meas.aestronglyMeasurable
    dsimp only [Function.comp_def] at h1 h2; exact h1.trans h2.symm
  have hind : (W t - W s) ⟂ᵢ[P] (W s) :=
    (hW.hasIndepIncrements.indepFun_eval_sub (bot_le : (0 : ℝ≥0) ≤ s) hst
      hW.eval_zero_ae_eq_zero).symm
  have hind_prod : ∫ ω, f (W t ω - W s ω) * f (x + W s ω) ∂P =
      (∫ ω, f (W t ω - W s ω) ∂P) * ∫ ω, f (x + W s ω) ∂P :=
    hind.integral_fun_comp_mul_comp (hW.hasLaw_sub_of_le hst).aemeasurable
      (hW.hasLaw_eval s).aemeasurable hf_meas.aestronglyMeasurable
      (hf_meas.comp (measurable_const_add x)).aestronglyMeasurable
  have hpw : ∀ ω : Ω,
      f (x + W t ω) + f (2 * W s ω - W t ω + x) =
        2 * (f (W t ω - W s ω) * f (x + W s ω)) := fun ω ↦ by
    have hdω := (Real.isDAlembert_iff f).mp hd (W t ω - W s ω) (x + W s ω)
    have h1 : (W t ω - W s ω) + (x + W s ω) = x + W t ω := by ring
    have h2 : (W t ω - W s ω) - (x + W s ω) = -(2 * W s ω - W t ω + x) := by ring
    rw [h1, h2, hd.even] at hdω; linarith
  have hI1 : ∫ ω, (f (x + W t ω) + f (2 * W s ω - W t ω + x)) ∂P =
      (∫ ω, f (x + W t ω) ∂P) + ∫ ω, f (2 * W s ω - W t ω + x) ∂P :=
    integral_add hint_t hint_refl
  have hI2 : ∫ ω, (2 * (f (W t ω - W s ω) * f (x + W s ω))) ∂P =
      2 * ∫ ω, f (W t ω - W s ω) * f (x + W s ω) ∂P :=
    integral_const_mul _ _
  rw [funext hpw, hI2, hind_prod] at hI1; linarith [heq_refl]

/-- For a pre-Brownian motion `W` and a Lebesgue measurable (`AEMeasurable f volume`) strictly
positive solution `f` of `Real.IsDAlembert`, the expectation `t ↦ E[f (W t)]` is exponential:
`∃ c : ℝ, ∀ t : ℝ≥0, ∫ ω, f (W t ω) ∂P = Real.exp (c * t)`. -/
theorem exists_integral_comp_eval_eq_exp_of_isDAlembert
    (hW : IsPreBrownianReal W P) {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hf_pos : ∀ x : ℝ, 0 < f x) (hd : Real.IsDAlembert f) :
    ∃ c : ℝ, ∀ t : ℝ≥0, ∫ ω, f (W t ω) ∂P = Real.exp (c * (t : ℝ)) := by
  have hf_meas : Measurable f := (continuous_of_measurable_of_pos hf hf_pos hd).measurable
  let g : ℝ≥0 → ℝ := fun t ↦ ∫ ω, f (W t ω) ∂P
  have hg_eq : g = fun t : ℝ≥0 ↦ ∫ z : ℝ, f (√(t : ℝ) * z) ∂(gaussianReal 0 1) := by
    ext t
    have hlaw_t : HasLaw (fun z : ℝ ↦ √(t : ℝ) * z) (gaussianReal 0 t) (gaussianReal 0 1) := by
      have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) √(t : ℝ)
      have hvar : NNReal.mk (√(t : ℝ) ^ 2) (sq_nonneg _) * 1 = t := by
        ext; simp [Real.sq_sqrt t.coe_nonneg]
      simpa only [mul_zero, id_eq, hvar] using h
    have h1 := (hW.hasLaw_eval t).integral_comp hf_meas.aestronglyMeasurable
    have h2 := hlaw_t.integral_comp hf_meas.aestronglyMeasurable
    dsimp only [Function.comp_def] at h1 h2; exact h1.trans h2.symm
  have hg_meas : Measurable g := by
    rw [hg_eq]
    have hjoint : Measurable (fun p : ℝ≥0 × ℝ ↦ f (√(p.1 : ℝ) * p.2)) :=
      hf_meas.comp
        (((Real.continuous_sqrt.comp NNReal.continuous_coe).measurable.comp measurable_fst).mul
          measurable_snd)
    exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
  have hg_pos : ∀ t : ℝ≥0, 0 < g t := fun t ↦
    integral_comp_eval_pos hW hf_pos (integrable_eval_of_isDAlembert hW hf hf_pos hd t)
  have hg_mul : ∀ s t : ℝ≥0, g (s + t) = g s * g t := fun s t ↦ by
    have hm := integral_const_add_of_isDAlembert hW hf hf_pos hd
      (le_add_right (le_refl s) : s ≤ s + t) 0
    simp only [zero_add] at hm
    have hinc_eq : ∫ ω, f (W (s + t) ω - W s ω) ∂P = g t := by
      have hlaw0 : HasLaw (fun ω ↦ W (s + t) ω - W s ω) (gaussianReal 0 (s + t - s)) P :=
        hW.hasLaw_sub_of_le (le_add_right (le_refl s))
      have hlaw1 : HasLaw (fun ω ↦ W (s + t) ω - W s ω) (gaussianReal 0 t) P := by
        simpa only [add_tsub_cancel_left] using hlaw0
      have h1 := hlaw1.integral_comp hf_meas.aestronglyMeasurable
      have h2 := (hW.hasLaw_eval t).integral_comp hf_meas.aestronglyMeasurable
      dsimp only [Function.comp_def] at h1 h2; exact h1.trans h2.symm
    change g (s + t) = (∫ ω, f (W (s + t) ω - W s ω) ∂P) * g s at hm
    rw [hm, hinc_eq, mul_comm]
  exact exists_exp_mul_of_add_eq_mul_nnreal_of_measurable hg_meas hg_pos hg_mul

end DAlembertPreBrownian

section DAlembertMartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- If `W` is an `ℱ`-filtered pre-Brownian motion and `f` is a Lebesgue measurable
(`AEMeasurable f volume`) strictly positive solution of `Real.IsDAlembert`, then
`t ↦ f (W t) / E[f (W t)]` is an `ℱ`-martingale. -/
theorem martingale_div_integral_of_isDAlembert (hWF : IsFilteredPreBrownianReal ℱ W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hf_pos : ∀ x : ℝ, 0 < f x)
    (hd : Real.IsDAlembert f) :
    Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P := by
  have := (hWF.hasLaw_eval 0).isProbabilityMeasure
  have hf_meas : Measurable f := (continuous_of_measurable_of_pos hf hf_pos hd).measurable
  refine ⟨fun t ↦ ((hf_meas.comp (hWF.adapted t)).div_const _).stronglyMeasurable,
    fun s t hst ↦ ?_⟩
  have hint_t : Integrable (fun ω ↦ f (W t ω)) P :=
    integrable_eval_of_isDAlembert hWF.toIsPreBrownianReal hf hf_pos hd t
  have hint_s : Integrable (fun ω ↦ f (W s ω)) P :=
    integrable_eval_of_isDAlembert hWF.toIsPreBrownianReal hf hf_pos hd s
  have hint_refl : Integrable (fun ω ↦ f (2 * W s ω - W t ω)) P :=
    (integrable_comp_two_mul_sub_iff hWF.toIsPreBrownianReal hf_meas hst).mpr hint_t
  have hint_inc : Integrable (fun ω ↦ f (W t ω - W s ω)) P :=
    integrable_of_hasLaw_gaussianReal_of_pos hf hf_pos hd (hWF.hasLaw_sub_of_le hst)
  have hpw : (fun ω ↦ f (W t ω) + f (2 * W s ω - W t ω)) =
      fun ω ↦ (2 * f (W s ω)) * f (W t ω - W s ω) := by
    ext ω
    have hdω := (Real.isDAlembert_iff f).mp hd (W t ω - W s ω) (W s ω)
    have h1 : (W t ω - W s ω) + W s ω = W t ω := by ring
    have h2 : (W t ω - W s ω) - W s ω = -(2 * W s ω - W t ω) := by ring
    rw [h1, h2, hd.even] at hdω; linarith
  have hint_prod : Integrable (fun ω ↦ (2 * f (W s ω)) * f (W t ω - W s ω)) P := by
    rw [← hpw]; exact hint_t.add hint_refl
  have hce_refl := condExp_comp_two_mul_sub_ae_eq hWF hf_meas hst hint_t hint_refl
  have hce_inc : P[fun ω ↦ f (W t ω - W s ω) | ℱ s] =ᵐ[P]
      fun _ ↦ ∫ ω', f (W t ω' - W s ω') ∂P :=
    hWF.condExp_comp_sub_eq_integral hst hf_meas.stronglyMeasurable
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ s)
    ((hf_meas.comp (hWF.adapted s)).const_mul 2).stronglyMeasurable hint_prod hint_inc
  have hadd_lhs := condExp_add (m := ℱ s) hint_t hint_refl
  have hsmul_t := condExp_smul (μ := P) ((∫ ω', f (W t ω') ∂P)⁻¹) (fun ω ↦ f (W t ω)) (ℱ s)
  have hg_mul := integral_const_add_of_isDAlembert hWF.toIsPreBrownianReal hf hf_pos hd hst 0
  simp only [zero_add] at hg_mul
  have hg_t_pos : 0 < ∫ ω', f (W t ω') ∂P :=
    integral_comp_eval_pos hWF.toIsPreBrownianReal hf_pos hint_t
  have hg_s_pos : 0 < ∫ ω', f (W s ω') ∂P :=
    integral_comp_eval_pos hWF.toIsPreBrownianReal hf_pos hint_s
  have hg_inc_pos : 0 < ∫ ω', f (W t ω' - W s ω') ∂P := by
    have hsupp : Function.support (fun ω' ↦ f (W t ω' - W s ω')) = univ :=
      eq_univ_iff_forall.mpr fun ω' ↦ (hf_pos _).ne'
    rw [integral_pos_iff_support_of_nonneg (fun ω' ↦ (hf_pos _).le) hint_inc, hsupp, measure_univ]
    exact zero_lt_one
  filter_upwards [hce_refl, hce_inc, hpull, hadd_lhs, hsmul_t]
    with ω hrefl hinc hp hL hdiv
  change P[fun ω' ↦ f (W t ω') + f (2 * W s ω' - W t ω') | ℱ s] ω =
    P[fun ω' ↦ f (W t ω') | ℱ s] ω + P[fun ω' ↦ f (2 * W s ω' - W t ω') | ℱ s] ω at hL
  change P[fun ω' ↦ 2 * f (W s ω') * f (W t ω' - W s ω') | ℱ s] ω =
    2 * f (W s ω) * P[fun ω' ↦ f (W t ω' - W s ω') | ℱ s] ω at hp
  change P[fun ω' ↦ (∫ ω'', f (W t ω'') ∂P)⁻¹ * f (W t ω') | ℱ s] ω =
    (∫ ω'', f (W t ω'') ∂P)⁻¹ * P[fun ω' ↦ f (W t ω') | ℱ s] ω at hdiv
  have heq_cond : P[fun ω' ↦ f (W t ω') + f (2 * W s ω' - W t ω') | ℱ s] ω =
      P[fun ω' ↦ 2 * f (W s ω') * f (W t ω' - W s ω') | ℱ s] ω := by rw [hpw]
  rw [hL, hrefl, hp, hinc] at heq_cond
  have hce_t : P[fun ω' ↦ f (W t ω') | ℱ s] ω =
      f (W s ω) * ∫ ω', f (W t ω' - W s ω') ∂P := by linarith
  have hdiv_eq : (fun ω' ↦ f (W t ω') / ∫ ω'', f (W t ω'') ∂P) =
      fun ω' ↦ (∫ ω'', f (W t ω'') ∂P)⁻¹ * f (W t ω') := by ext ω'; rw [div_eq_inv_mul]
  rw [hdiv_eq, hdiv, hce_t, hg_mul]
  field_simp [hg_t_pos.ne', hg_s_pos.ne', hg_inc_pos.ne']

/-- **Forward direction (`i) → ii)`) of the martingale characterization of d'Alembert's
functional equation**: if `f : ℝ → ℝ` is Lebesgue measurable (`AEMeasurable f volume`), strictly
positive, and satisfies `Real.IsDAlembert`, then `f 0 = 1`, `f` is even and continuous, `f (W t)`
is integrable with exponential expectation `Real.exp (c * t)`, `f (W t) / E[f (W t)]` is an
`ℱ`-martingale, and its sample paths are `P`-a.s. continuous. -/
theorem martingale_div_integral_and_continuous_of_isDAlembert
    {W : ℝ≥0 → Ω → ℝ} (hWF : IsFilteredPreBrownianReal ℱ W P) (hW : IsBrownianReal W P)
    {f : ℝ → ℝ} (hf : AEMeasurable f volume) (hf_pos : ∀ x : ℝ, 0 < f x)
    (hd : Real.IsDAlembert f) :
    f 0 = 1 ∧ Function.Even f ∧ (∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) ∧
      (∃ c : ℝ, ∀ t : ℝ≥0, ∫ ω, f (W t ω) ∂P = Real.exp (c * (t : ℝ))) ∧
      Continuous f ∧
      Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P)) := by
  have hf0 : f 0 = 1 := hd.apply_zero_eq_zero_or_one.resolve_left (hf_pos 0).ne'
  have hf_cont : Continuous f := continuous_of_measurable_of_pos hf hf_pos hd
  obtain ⟨c, hc⟩ :=
    exists_integral_comp_eval_eq_exp_of_isDAlembert hW.toIsPreBrownianReal hf hf_pos hd
  have hmean_cont : Continuous (fun t : ℝ≥0 ↦ ∫ ω', f (W t ω') ∂P) := by
    simp_rw [hc]; exact Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
  have hmean_ne : ∀ t : ℝ≥0, ∫ ω', f (W t ω') ∂P ≠ 0 := fun t ↦ by
    rw [hc t]; exact (Real.exp_pos _).ne'
  refine ⟨hf0, hd.even,
    fun t ↦ integrable_eval_of_isDAlembert hW.toIsPreBrownianReal hf hf_pos hd t,
    ⟨c, hc⟩, hf_cont, martingale_div_integral_of_isDAlembert hWF hf hf_pos hd, ?_⟩
  filter_upwards [hW.cont] with ω hω
  exact (hf_cont.comp hω).div hmean_cont hmean_ne

end DAlembertMartingale

end Papers.arxiv_2108_06694
