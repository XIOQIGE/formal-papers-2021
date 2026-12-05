module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emanuele Dolera and Stefano Favaro, "A compound Poisson perspective of Ewens-Pitman sampling
model", arXiv:2111.02731, https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import PaperLib.Probability.Distributions.ChenStein.Approximation
import PaperLib.Probability.Distributions.ChenStein.MagicFactor
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Concentration
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Asymptotic, Special-Function, and Total-Variation Helpers

This module establishes the real Gamma ratio asymptotics, regularized upper incomplete Gamma
shape-divergence limits, Euler reflection identities and tail bounds for shifted ascending
Pochhammer ratios, rescaled Poisson concentration at a point mass, and square-root rate-difference
total-variation bounds for Poisson laws used in the asymptotic analysis of the negative-binomial
compound Poisson and Ewens–Pitman sampling models (`arXiv:2111.02731v1`).

## Main declarations

* `Papers.arxiv_2111_02731.tendsto_gamma_add_div_gamma_add_mul_rpow`,
  `Papers.arxiv_2111_02731.tendsto_gamma_sub_two_mul_div_gamma_sub`,
  `Papers.arxiv_2111_02731.tendsto_descFactorial_mul_ascPochhammer_ratio`,
  `Papers.arxiv_2111_02731.tendsto_gamma_add_div_gamma_mul_rpow`: real Gamma and ascending
  Pochhammer ratio asymptotics along `ℕ`.
* `Papers.arxiv_2111_02731.tendsto_regularizedUpperGamma_nat_atTop`: shape limit
  `Real.regularizedUpperGamma (n : ℝ) x → 1` as `n → ∞` for `0 ≤ x`.
* `Papers.arxiv_2111_02731.ascPochhammer_neg_mul_eq_gamma_sin`,
  `Papers.arxiv_2111_02731.abs_ascPochhammer_neg_mul_div_le`,
  `Papers.arxiv_2111_02731.summable_pow_mul_gamma_div_factorial`,
  `Papers.arxiv_2111_02731.tendsto_sum_ascPochhammer_tail_zero`: Euler reflection formula, uniform
  Gamma convexity-monotonicity ratio bound, Wright-type series summability, and vanishing
  alternating tail limit for `(-i α)_(n) / (-α)_(n)`.
* `Papers.arxiv_2111_02731.tendsto_shifted_poisson_div_rpow`,
  `Papers.arxiv_2111_02731.tvDist_poissonMeasure_le_div_sqrt`: weak law of large numbers for
  shifted Poisson laws `(1 + P_{t n^α}) / n^α → δ_t` and Chen–Stein `O((b - a) / √a)`
  total-variation bound between Poisson distributions.

## Source correspondence

* Supports Theorem 1 (Eqs. (10)–(11)) and Theorem 4 (Eqs. (24)–(25)) of `arXiv:2111.02731v1`.
-/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Nat Topology

namespace Papers.arxiv_2111_02731

/-! ### 1. Real Gamma and Ascending Pochhammer Ratio Asymptotics -/

/-- Asymptotic equivalence `Γ(n + a) / Γ(n + b) / n ^ (a - b) → 1` as `n → ∞` for arbitrary real
shifts `a, b : ℝ`. -/
theorem tendsto_gamma_add_div_gamma_add_mul_rpow (a b : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b) / (n : ℝ) ^ (a - b))
      atTop (𝓝 1) := by
  let R : ℝ := max |a| |b|
  have hR : 0 ≤ R := le_trans (abs_nonneg a) (le_max_left _ _)
  let C : ℝ := 16 + 12 * R ^ 2 + 4 * R
  let N₀ : ℕ := max 1 ⌈8 + 6 * R ^ 2 + 2 * R⌉₊
  have hzero : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ hzero)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnR : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have ha : ‖(a : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_max_left _ _
  have hb : ‖(b : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_max_right _ _
  have hbound := PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le hR hnR ha hb
  have hcast :
      (Complex.Gamma ((n : ℂ) + (a : ℂ)) / Complex.Gamma ((n : ℂ) + (b : ℂ)) /
          ((n : ℂ) ^ ((a : ℂ) - (b : ℂ))) - 1) =
        ((Real.Gamma ((n : ℝ) + a) / Real.Gamma ((n : ℝ) + b) /
          (n : ℝ) ^ (a - b) - 1 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, ← Complex.ofReal_add,
      ← Complex.ofReal_sub, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_cpow hn_pos.le,
      Complex.ofReal_one]
  rwa [hcast, Complex.norm_real] at hbound

/-- For `0 < α`, the shifted Gamma ratio `Γ(n - 2α) / Γ(n - α)` tends to `0` as `n → ∞`. -/
theorem tendsto_gamma_sub_two_mul_div_gamma_sub {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ Real.Gamma ((n : ℝ) - 2 * α) / Real.Gamma ((n : ℝ) - α)) atTop (𝓝 0) := by
  simpa only [sub_eq_add_neg] using
    Real.tendsto_Gamma_natCast_add_div_Gamma_natCast_add_atTop (a := -(2 * α)) (b := -α)
      (by linarith)

/-- For `α ∈ (0, 1)` and `d : ℕ`, the falling-factorial rescaled ascending Pochhammer ratio
`n.descFactorial d * ((-α)_(n - d) / (-α)_(n))` tends to `1` as `n → ∞`. -/
theorem tendsto_descFactorial_mul_ascPochhammer_ratio {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial d : ℝ) *
      ((ascPochhammer ℝ (n - d)).eval (-α) /
        (ascPochhammer ℝ n).eval (-α))) atTop (𝓝 1) := by
  have hneg_ne : ∀ k : ℕ, -α ≠ -(k : ℝ) := by
    intro k hk
    have hαk : α = (k : ℝ) := neg_inj.mp hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.cast_zero] at hαk; linarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      linarith
  have hGα : Real.Gamma (-α) ≠ 0 := Real.Gamma_ne_zero hneg_ne
  have h1 := tendsto_gamma_add_div_gamma_add_mul_rpow (1 : ℝ) ((1 : ℝ) - (d : ℝ))
  have h2 := tendsto_gamma_add_div_gamma_add_mul_rpow (-(d : ℝ) - α) (-α)
  have hmul : Tendsto (fun n : ℕ ↦
      (Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + (1 - (d : ℝ))) /
        (n : ℝ) ^ ((1 : ℝ) - (1 - (d : ℝ)))) *
      (Real.Gamma ((n : ℝ) + (-(d : ℝ) - α)) / Real.Gamma ((n : ℝ) + -α) /
        (n : ℝ) ^ ((-(d : ℝ) - α) - -α))) atTop (𝓝 1) := by
    simpa only [mul_one] using h1.mul h2
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (d + 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnd : d ≤ n := by omega
  have hdesc : (n.descFactorial d : ℝ) =
      Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + (1 - (d : ℝ))) := by
    have hfac := Nat.factorial_mul_descFactorial hnd
    have hcast : (((n - d)! : ℝ)) * (n.descFactorial d : ℝ) = (n ! : ℝ) := by exact_mod_cast hfac
    have hsub_arg : (n : ℝ) + (1 - (d : ℝ)) = ((n - d : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hnd]; ring
    rw [hsub_arg, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, ← hcast]
    have hnd_fac : (((n - d)! : ℝ)) ≠ 0 := by positivity
    field_simp [hnd_fac]
  have hp1 : (ascPochhammer ℝ (n - d)).eval (-α) =
      Real.Gamma (-α + ((n - d : ℕ) : ℝ)) / Real.Gamma (-α) :=
    (Real.Gamma_add_nat_div_Gamma_eq (-α) hneg_ne).symm
  have hp2 : (ascPochhammer ℝ n).eval (-α) =
      Real.Gamma (-α + (n : ℝ)) / Real.Gamma (-α) :=
    (Real.Gamma_add_nat_div_Gamma_eq (-α) hneg_ne).symm
  have hp_ratio :
      (ascPochhammer ℝ (n - d)).eval (-α) /
          (ascPochhammer ℝ n).eval (-α) =
        Real.Gamma ((n : ℝ) + (-(d : ℝ) - α)) / Real.Gamma ((n : ℝ) + -α) := by
    rw [hp1, hp2, div_div_div_cancel_right₀ hGα]
    congr 1
    · congr 1; rw [Nat.cast_sub hnd]; ring
    · congr 1; ring
  have hrpow_mul :
      (n : ℝ) ^ ((1 : ℝ) - (1 - (d : ℝ))) * (n : ℝ) ^ ((-(d : ℝ) - α) - -α) = 1 := by
    rw [← Real.rpow_add hn_pos,
      show ((1 : ℝ) - (1 - (d : ℝ))) + ((-(d : ℝ) - α) - -α) = 0 by ring, Real.rpow_zero]
  rw [hdesc, hp_ratio]
  have hr1 : (n : ℝ) ^ ((1 : ℝ) - (1 - (d : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hr2 : (n : ℝ) ^ ((-(d : ℝ) - α) - -α) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  calc
    (Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + (1 - (d : ℝ))) /
        (n : ℝ) ^ ((1 : ℝ) - (1 - (d : ℝ)))) *
      (Real.Gamma ((n : ℝ) + (-(d : ℝ) - α)) / Real.Gamma ((n : ℝ) + -α) /
        (n : ℝ) ^ ((-(d : ℝ) - α) - -α))
      = (Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + (1 - (d : ℝ)))) *
          (Real.Gamma ((n : ℝ) + (-(d : ℝ) - α)) / Real.Gamma ((n : ℝ) + -α)) /
          ((n : ℝ) ^ ((1 : ℝ) - (1 - (d : ℝ))) * (n : ℝ) ^ ((-(d : ℝ) - α) - -α)) := by
        ring
    _ = (Real.Gamma ((n : ℝ) + 1) / Real.Gamma ((n : ℝ) + (1 - (d : ℝ)))) *
          (Real.Gamma ((n : ℝ) + (-(d : ℝ) - α)) / Real.Gamma ((n : ℝ) + -α)) := by
        rw [hrpow_mul, div_one]

/-- Asymptotic equivalence `Γ(n + θ) / (Γ(n) * n ^ θ) → 1` as `n → ∞` for arbitrary `θ : ℝ`. -/
theorem tendsto_gamma_add_div_gamma_mul_rpow (θ : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + θ) / (Real.Gamma (n : ℝ) * (n : ℝ) ^ θ))
      atTop (𝓝 1) := by
  refine (tendsto_gamma_add_div_gamma_add_mul_rpow θ 0).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [add_zero, sub_zero, div_div]

/-! ### 2. Regularized Upper Incomplete Gamma Shape Limit -/

/-- For `0 ≤ x`, the regularized upper incomplete Gamma value `Q(n, x)` tends to `1` as the
natural shape parameter `n` tends to infinity. -/
theorem tendsto_regularizedUpperGamma_nat_atTop {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ Real.regularizedUpperGamma (n : ℝ) x) atTop (𝓝 1) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp x
  have hsum : Tendsto (fun n : ℕ ↦ Real.exp (-x) * ∑ k ∈ Finset.range n, x ^ k / (k ! : ℝ))
      atTop (𝓝 1) := by
    have h1 := (hexp.tendsto_sum_nat).const_mul (Real.exp (-x))
    rwa [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (Real.regularizedUpperGamma_natCast hn hx).symm

/-! ### 3. Reflection-Formula Identity, Convexity-Monotonicity Bound, and Tail Limit -/

/-- Euler reflection identity for the ascending Pochhammer symbol at `-i α`: for `α ∈ (0, 1)` and
`1 ≤ i ≤ n`, `(-i α)_(n) = - Γ(n - i α) * (sin (i π α) / π) * Γ(i α + 1)`. Both sides vanish when
`i α` is a positive integer below `n`. -/
theorem ascPochhammer_neg_mul_eq_gamma_sin {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n i : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) :
    (ascPochhammer ℝ n).eval (-(i : ℝ) * α) =
      -(Real.Gamma ((n : ℝ) - (i : ℝ) * α) * (Real.sin ((i : ℝ) * Real.pi * α) / Real.pi) *
        Real.Gamma ((i : ℝ) * α + 1)) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hiα_pos : 0 < (i : ℝ) * α := mul_pos hi_pos hα0
  have hiα_lt_n : (i : ℝ) * α < (n : ℝ) := by
    have hin' : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
    nlinarith
  by_cases hnat : ∃ m : ℕ, (i : ℝ) * α = (m : ℝ)
  · obtain ⟨m, hm⟩ := hnat
    have hm_lt_n : m < n := by exact_mod_cast hm ▸ hiα_lt_n
    have hlhs : (ascPochhammer ℝ n).eval (-(i : ℝ) * α) = 0 := by
      have hprod : ∀ d : ℕ, (ascPochhammer ℝ d).eval (-(m : ℝ)) =
          ∏ j ∈ Finset.range d, (-(m : ℝ) + (j : ℝ)) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_X, Polynomial.eval_natCast, Finset.prod_range_succ, ih]
      rw [show -(i : ℝ) * α = -(m : ℝ) by linarith, hprod n]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hm_lt_n) (by ring)
    have hsin : Real.sin ((i : ℝ) * Real.pi * α) = 0 := by
      rw [show (i : ℝ) * Real.pi * α = ((i : ℝ) * α) * Real.pi by ring, hm,
        show (m : ℝ) * Real.pi = ((m : ℤ) : ℝ) * Real.pi by simp, Real.sin_int_mul_pi]
    rw [hlhs, hsin, zero_div, mul_zero, zero_mul, neg_zero]
  · push Not at hnat
    have hne_neg : ∀ k : ℕ, -(i : ℝ) * α ≠ -(k : ℝ) := by
      intro k hk
      exact hnat k (by linarith)
    have hp := Real.Gamma_add_nat_div_Gamma_eq (-(i : ℝ) * α) hne_neg (n := n)
    have hG_ne : Real.Gamma (-(i : ℝ) * α) ≠ 0 := Real.Gamma_ne_zero hne_neg
    have hlhs : (ascPochhammer ℝ n).eval (-(i : ℝ) * α) =
        Real.Gamma ((n : ℝ) - (i : ℝ) * α) / Real.Gamma (-(i : ℝ) * α) := by
      rw [← hp]; congr 2; ring
    have href := Real.Gamma_mul_Gamma_one_sub (-(i : ℝ) * α)
    have h1sub : 1 - (-(i : ℝ) * α) = (i : ℝ) * α + 1 := by ring
    have hsin_arg : Real.pi * (-(i : ℝ) * α) = -((i : ℝ) * Real.pi * α) := by ring
    rw [h1sub, hsin_arg, Real.sin_neg, div_neg] at href
    have hsin_ne : Real.sin ((i : ℝ) * Real.pi * α) ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨z, hz⟩ := h0
      have hz_pos : (0 : ℝ) < (z : ℝ) := by
        have hpi_pos : 0 < (z : ℝ) * Real.pi := by
          rw [hz]
          exact mul_pos (mul_pos hi_pos Real.pi_pos) hα0
        exact pos_of_mul_pos_left hpi_pos Real.pi_pos.le
      have hz_nat : 0 ≤ z := Int.cast_nonneg_iff.mp hz_pos.le
      lift z to ℕ using hz_nat
      refine hnat z ?_
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      refine mul_left_cancel₀ hpi_ne ?_
      calc
        Real.pi * ((i : ℝ) * α) = (i : ℝ) * Real.pi * α := by ring
        _ = ((z : ℕ) : ℝ) * Real.pi := hz.symm
        _ = Real.pi * ((z : ℕ) : ℝ) := by ring
    rw [hlhs, div_eq_iff hG_ne]
    calc
      Real.Gamma ((n : ℝ) - (i : ℝ) * α)
        = Real.Gamma ((n : ℝ) - (i : ℝ) * α) * ((Real.sin ((i : ℝ) * Real.pi * α) / Real.pi) *
            (Real.pi / Real.sin ((i : ℝ) * Real.pi * α))) := by
          field_simp [Real.pi_ne_zero, hsin_ne]
          have hsin_ne' : Real.sin ((i : ℝ) * α * Real.pi) ≠ 0 := by
            convert hsin_ne using 2; ring
          exact (div_self hsin_ne').symm
      _ = -(Real.Gamma ((n : ℝ) - (i : ℝ) * α) * (Real.sin ((i : ℝ) * Real.pi * α) / Real.pi) *
            (Real.Gamma (-(i : ℝ) * α) * Real.Gamma ((i : ℝ) * α + 1))) := by
          have href' : Real.pi / Real.sin ((i : ℝ) * Real.pi * α) =
              -(Real.Gamma (-(i : ℝ) * α) * Real.Gamma ((i : ℝ) * α + 1)) := by linarith
          rw [href']; ring
      _ = -(Real.Gamma ((n : ℝ) - (i : ℝ) * α) * (Real.sin ((i : ℝ) * Real.pi * α) / Real.pi) *
            Real.Gamma ((i : ℝ) * α + 1)) * Real.Gamma (-(i : ℝ) * α) := by
          ring

private lemma gamma_le_of_one_le_of_two_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : 2 ≤ y) :
    Real.Gamma x ≤ Real.Gamma y := by
  have hG2 : Real.Gamma 2 = 1 := Real.Gamma_two
  rcases le_or_gt x 2 with hx2 | hx2
  · have hconv := Real.convexOn_Gamma.2 (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr zero_lt_two)
      (by linarith : 0 ≤ 2 - x) (by linarith : 0 ≤ x - 1) (by ring)
    simp only [smul_eq_mul, Real.Gamma_one, hG2, mul_one] at hconv
    rw [show (2 - x) + (x - 1) * 2 = x by ring] at hconv
    have hx_le_one : Real.Gamma x ≤ 1 := by linarith
    have h2_le_y : 1 ≤ Real.Gamma y :=
      hG2 ▸ Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
    exact hx_le_one.trans h2_le_y
  · exact Real.Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.mpr hx2.le) (mem_Ici.mpr hy) hxy

/-- Uniform Gamma ratio bound for the ascending Pochhammer quotient `(-i α)_(n) / (-α)_(n)`: for
`α ∈ (0, 1)`, `n > 1 / (1 - α)`, `4 ≤ n`, and `2 ≤ i ≤ n`,
`|(-i α)_(n) / (-α)_(n)| ≤ (|Γ(-α)| / π) * (Γ(n - 2α) / Γ(n - α)) * Γ(i α + 1)`. -/
theorem abs_ascPochhammer_neg_mul_div_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n i : ℕ}
    (hn1 : 1 / (1 - α) < (n : ℝ)) (hn2 : 4 ≤ n) (hi : 2 ≤ i) (hin : i ≤ n) :
    |(ascPochhammer ℝ n).eval (-(i : ℝ) * α) /
        (ascPochhammer ℝ n).eval (-α)| ≤
      (|Real.Gamma (-α)| / Real.pi) *
        (Real.Gamma ((n : ℝ) - 2 * α) / Real.Gamma ((n : ℝ) - α)) *
        Real.Gamma ((i : ℝ) * α + 1) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hi_ge2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hin_le : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
  have hneg_ne : ∀ k : ℕ, -α ≠ -(k : ℝ) := by
    intro k hk
    have hαk : α = (k : ℝ) := neg_inj.mp hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.cast_zero] at hαk; linarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      linarith
  have hGα_ne : Real.Gamma (-α) ≠ 0 := Real.Gamma_ne_zero hneg_ne
  have hnα_pos : 0 < (n : ℝ) - α := by linarith
  have hGnα_pos : 0 < Real.Gamma ((n : ℝ) - α) := Real.Gamma_pos_of_pos hnα_pos
  have hp_num := ascPochhammer_neg_mul_eq_gamma_sin hα0 hα1 (by omega : 1 ≤ i) hin
  have hp_den : (ascPochhammer ℝ n).eval (-α) =
      Real.Gamma ((n : ℝ) - α) / Real.Gamma (-α) := by
    rw [← Real.Gamma_add_nat_div_Gamma_eq (-α) hneg_ne]; congr 2; ring
  have hquot :
      (ascPochhammer ℝ n).eval (-(i : ℝ) * α) /
          (ascPochhammer ℝ n).eval (-α) =
        -(Real.Gamma (-α) * (Real.sin ((i : ℝ) * Real.pi * α) / Real.pi) *
          (Real.Gamma ((n : ℝ) - (i : ℝ) * α) / Real.Gamma ((n : ℝ) - α)) *
          Real.Gamma ((i : ℝ) * α + 1)) := by
    rw [hp_num, hp_den]
    field_simp [hGα_ne, hGnα_pos.ne', Real.pi_ne_zero]
  have hniα_ge1 : 1 ≤ (n : ℝ) - (i : ℝ) * α := by
    have hmul : 1 < (n : ℝ) * (1 - α) := (div_lt_iff₀ h1α).mp hn1
    nlinarith
  have hn2α_ge2 : 2 ≤ (n : ℝ) - 2 * α := by linarith
  have hni_le_n2 : (n : ℝ) - (i : ℝ) * α ≤ (n : ℝ) - 2 * α := by nlinarith
  have hGamma_le : Real.Gamma ((n : ℝ) - (i : ℝ) * α) ≤ Real.Gamma ((n : ℝ) - 2 * α) :=
    gamma_le_of_one_le_of_two_le hniα_ge1 hni_le_n2 hn2α_ge2
  have hGi_pos : 0 < Real.Gamma ((i : ℝ) * α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hGn_pos : 0 < Real.Gamma ((n : ℝ) - (i : ℝ) * α) := Real.Gamma_pos_of_pos (by linarith)
  rw [hquot, abs_neg, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos Real.pi_pos,
    abs_of_pos (div_pos hGn_pos hGnα_pos), abs_of_pos hGi_pos]
  calc
    |Real.Gamma (-α)| * (|Real.sin ((i : ℝ) * Real.pi * α)| / Real.pi) *
        (Real.Gamma ((n : ℝ) - (i : ℝ) * α) / Real.Gamma ((n : ℝ) - α)) *
        Real.Gamma ((i : ℝ) * α + 1)
      ≤ |Real.Gamma (-α)| * (1 / Real.pi) *
          (Real.Gamma ((n : ℝ) - 2 * α) / Real.Gamma ((n : ℝ) - α)) *
          Real.Gamma ((i : ℝ) * α + 1) := by
        gcongr
        exact Real.abs_sin_le_one _
    _ = (|Real.Gamma (-α)| / Real.pi) *
          (Real.Gamma ((n : ℝ) - 2 * α) / Real.Gamma ((n : ℝ) - α)) *
          Real.Gamma ((i : ℝ) * α + 1) := by
        ring

/-- For `α ∈ (0, 1)` and arbitrary `t : ℝ`, the Wright-type power series
`∑' i, |t| ^ i * Γ(i α + 1) / i!` is summable. -/
theorem summable_pow_mul_gamma_div_factorial {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    Summable (fun i : ℕ ↦ |t| ^ i * Real.Gamma ((i : ℝ) * α + 1) / (i ! : ℝ)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let B : ℝ := 2 * Real.exp 1 * (|t| + 1)
  have hB_pos : 0 < B := by positivity
  have hlim0 : Tendsto (fun i : ℕ ↦ B * (i : ℝ) ^ (α - 1)) atTop (𝓝 0) := by
    have hr := (tendsto_rpow_neg_atTop h1α).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, show -(1 - α) = α - 1 by ring, mul_zero] using hr.const_mul B
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hlim0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let N : ℕ := max N₀ 1
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) _)
      (Real.Gamma_pos_of_pos (by positivity)).le) (by positivity))
    (fun k ↦ ?_) ((summable_geometric_two).mul_left (Real.sqrt 2 * (1 / 2) ^ N))
  set m : ℕ := k + N
  have hm_ge_N : N ≤ m := Nat.le_add_left N k
  have hm1 : 1 ≤ m := le_trans (le_max_right N₀ 1) hm_ge_N
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_small : (B * (m : ℝ) ^ (α - 1)) ≤ 1 / 2 :=
    (hN₀ m (le_trans (le_max_left N₀ 1) hm_ge_N)).le
  have hs_pos : 0 < (m : ℝ) * α + 1 := by positivity
  have hs_le : (m : ℝ) * α + 1 ≤ 2 * (m : ℝ) := by
    have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    nlinarith
  have hG_up : Real.Gamma ((m : ℝ) * α + 1) ≤
      Real.sqrt (2 * Real.pi) * (2 * (m : ℝ)) ^ ((m : ℝ) * α + 1 / 2) *
        Real.exp (-((m : ℝ) * α)) := by
    have hst := (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hs_pos).le
    have h12 : 1 / (12 * ((m : ℝ) * α + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [mul_pos hm_pos hα0]
    have hexp_prod : Real.exp (-((m : ℝ) * α + 1)) * Real.exp (1 / (12 * ((m : ℝ) * α + 1))) ≤
        Real.exp (-((m : ℝ) * α)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hrpow_le : ((m : ℝ) * α + 1) ^ ((m : ℝ) * α + 1 - 1 / 2) ≤
        (2 * (m : ℝ)) ^ ((m : ℝ) * α + 1 / 2) := by
      rw [show (m : ℝ) * α + 1 - 1 / 2 = (m : ℝ) * α + 1 / 2 by ring]
      exact Real.rpow_le_rpow hs_pos.le hs_le (by positivity)
    calc
      Real.Gamma ((m : ℝ) * α + 1)
        ≤ Real.sqrt (2 * Real.pi) * ((m : ℝ) * α + 1) ^ ((m : ℝ) * α + 1 - 1 / 2) *
            (Real.exp (-((m : ℝ) * α + 1)) * Real.exp (1 / (12 * ((m : ℝ) * α + 1)))) := by
          linarith [hst]
      _ ≤ Real.sqrt (2 * Real.pi) * (2 * (m : ℝ)) ^ ((m : ℝ) * α + 1 / 2) *
            Real.exp (-((m : ℝ) * α)) := by
          gcongr
  have hfac_low :
      Real.sqrt (2 * Real.pi) * (m : ℝ) ^ ((m : ℝ) + 1 / 2) * Real.exp (-(m : ℝ)) ≤
        (m ! : ℝ) := by
    have hst := Real.sqrt_two_pi_mul_rpow_le_Gamma hm_pos
    have hm_fac : (m ! : ℝ) = (m : ℝ) * Real.Gamma (m : ℝ) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨j, hj⟩
      rw [hj, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      rw [Real.Gamma_nat_eq_factorial]
    rw [hm_fac]
    calc
      Real.sqrt (2 * Real.pi) * (m : ℝ) ^ ((m : ℝ) + 1 / 2) * Real.exp (-(m : ℝ))
        = (m : ℝ) * (Real.sqrt (2 * Real.pi) * (m : ℝ) ^ ((m : ℝ) - 1 / 2) *
            Real.exp (-(m : ℝ))) := by
          have hp : (m : ℝ) ^ ((m : ℝ) + 1 / 2) = (m : ℝ) * (m : ℝ) ^ ((m : ℝ) - 1 / 2) := by
            rw [show (m : ℝ) + 1 / 2 = 1 + ((m : ℝ) - 1 / 2) by ring, Real.rpow_add hm_pos,
              Real.rpow_one]
          rw [hp]; ring
      _ ≤ (m : ℝ) * Real.Gamma (m : ℝ) := mul_le_mul_of_nonneg_left hst hm_pos.le
  have hden_pos : 0 < Real.sqrt (2 * Real.pi) * (m : ℝ) ^ ((m : ℝ) + 1 / 2) *
      Real.exp (-(m : ℝ)) := by positivity
  have h2m_le : (2 * (m : ℝ)) ^ ((m : ℝ) * α + 1 / 2) ≤
      Real.sqrt 2 * (2 : ℝ) ^ m * (m : ℝ) ^ ((m : ℝ) * α) * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hsplit : (2 * (m : ℝ)) ^ ((m : ℝ) * α + 1 / 2) =
        Real.sqrt 2 * (2 : ℝ) ^ ((m : ℝ) * α) * (m : ℝ) ^ ((m : ℝ) * α) *
          (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_add (by positivity : (0 : ℝ) < 2 * (m : ℝ)),
        Real.mul_rpow zero_le_two hm_pos.le, Real.mul_rpow zero_le_two hm_pos.le,
        Real.sqrt_eq_rpow]
      ring
    have h2pow : (2 : ℝ) ^ ((m : ℝ) * α) ≤ (2 : ℝ) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    rw [hsplit]
    gcongr
  have hexp_le : Real.exp (-((m : ℝ) * α)) / Real.exp (-(m : ℝ)) ≤ (Real.exp 1) ^ m := by
    rw [← Real.exp_sub, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hm_ratio : (m : ℝ) ^ ((m : ℝ) * α) / (m : ℝ) ^ (m : ℝ) = ((m : ℝ) ^ (α - 1)) ^ m := by
    rw [← Real.rpow_sub hm_pos, show (m : ℝ) * α - (m : ℝ) = (α - 1) * (m : ℝ) by ring,
      Real.rpow_mul hm_pos.le, Real.rpow_natCast]
  have ht_le : |t| ^ m ≤ (|t| + 1) ^ m :=
    pow_le_pow_left₀ (abs_nonneg t) (by linarith) m
  have hquot_eq :
      |t| ^ m * (Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * (2 : ℝ) ^ m * (m : ℝ) ^ ((m : ℝ) * α) *
        (m : ℝ) ^ (1 / 2 : ℝ)) * Real.exp (-((m : ℝ) * α))) /
        (Real.sqrt (2 * Real.pi) * (m : ℝ) ^ ((m : ℝ) + 1 / 2) * Real.exp (-(m : ℝ))) =
      Real.sqrt 2 * |t| ^ m * (2 : ℝ) ^ m *
        (Real.exp (-((m : ℝ) * α)) / Real.exp (-(m : ℝ))) *
        ((m : ℝ) ^ ((m : ℝ) * α) / (m : ℝ) ^ (m : ℝ)) := by
    rw [Real.rpow_add hm_pos (m : ℝ) (1 / 2)]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hm12 : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    have hmm : (m : ℝ) ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    have hexpm : Real.exp (-(m : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hpi, hm12, hmm, hexpm]
  calc
    |t| ^ m * Real.Gamma ((m : ℝ) * α + 1) / (m ! : ℝ)
      ≤ |t| ^ m * (Real.sqrt (2 * Real.pi) * (2 * (m : ℝ)) ^ ((m : ℝ) * α + 1 / 2) *
          Real.exp (-((m : ℝ) * α))) /
          (Real.sqrt (2 * Real.pi) * (m : ℝ) ^ ((m : ℝ) + 1 / 2) * Real.exp (-(m : ℝ))) := by
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hG_up (pow_nonneg (abs_nonneg t) _)) hden_pos hfac_low
    _ ≤ |t| ^ m * (Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * (2 : ℝ) ^ m * (m : ℝ) ^ ((m : ℝ) * α) *
          (m : ℝ) ^ (1 / 2 : ℝ)) * Real.exp (-((m : ℝ) * α))) /
          (Real.sqrt (2 * Real.pi) * (m : ℝ) ^ ((m : ℝ) + 1 / 2) * Real.exp (-(m : ℝ))) := by
        gcongr
    _ = Real.sqrt 2 * |t| ^ m * (2 : ℝ) ^ m *
          (Real.exp (-((m : ℝ) * α)) / Real.exp (-(m : ℝ))) *
          ((m : ℝ) ^ ((m : ℝ) * α) / (m : ℝ) ^ (m : ℝ)) := hquot_eq
    _ ≤ Real.sqrt 2 * (|t| + 1) ^ m * (2 : ℝ) ^ m * (Real.exp 1) ^ m *
          ((m : ℝ) ^ (α - 1)) ^ m := by
        rw [hm_ratio]
        have h1 : Real.sqrt 2 * |t| ^ m * (2 : ℝ) ^ m ≤
            Real.sqrt 2 * (|t| + 1) ^ m * (2 : ℝ) ^ m := by gcongr
        have h2 : Real.sqrt 2 * |t| ^ m * (2 : ℝ) ^ m *
              (Real.exp (-((m : ℝ) * α)) / Real.exp (-(m : ℝ))) ≤
            Real.sqrt 2 * (|t| + 1) ^ m * (2 : ℝ) ^ m * (Real.exp 1) ^ m :=
          mul_le_mul h1 hexp_le (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = Real.sqrt 2 * (B * (m : ℝ) ^ (α - 1)) ^ m := by
        dsimp only [B]
        rw [mul_pow, mul_pow, mul_pow]
        ring
    _ ≤ Real.sqrt 2 * (1 / 2 : ℝ) ^ m := by
        gcongr
    _ = Real.sqrt 2 * (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k := by
        dsimp only [m]
        rw [pow_add]
        ring

/-- Main alternating Pochhammer tail limit: for `α ∈ (0, 1)` and `t : ℝ`,
`∑ i ∈ Icc 2 n, (-1)^i * ((-i α)_(n) / (-α)_(n)) * Q(n - i + 1, t) * (t^i / i!) → 0` as `n → ∞`. -/
theorem tendsto_sum_ascPochhammer_tail_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 2 n,
      (-1 : ℝ) ^ i * ((ascPochhammer ℝ n).eval (-(i : ℝ) * α) /
        (ascPochhammer ℝ n).eval (-α)) *
        Real.regularizedUpperGamma (n - i + 1 : ℕ) t * (t ^ i / (i ! : ℝ)))
      atTop (𝓝 0) := by
  have hsum := summable_pow_mul_gamma_div_factorial hα0 hα1 t
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑' i : ℕ, |t| ^ i * Real.Gamma ((i : ℝ) * α + 1) / (i ! : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (|Real.Gamma (-α)| / Real.pi) * S := ⟨_, rfl⟩
  have hzero : Tendsto (fun n : ℕ ↦ K * (Real.Gamma ((n : ℝ) - 2 * α) / Real.Gamma ((n : ℝ) - α)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_gamma_sub_two_mul_div_gamma_sub hα0).const_mul K
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero)
  let N₀ : ℕ := max 4 (⌊1 / (1 - α)⌋₊ + 1)
  filter_upwards [eventually_ge_atTop N₀] with n hn
  have hn2 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 / (1 - α) < (n : ℝ) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  rw [sub_zero, Real.norm_eq_abs]
  calc
    |∑ i ∈ Finset.Icc 2 n,
        (-1 : ℝ) ^ i * ((ascPochhammer ℝ n).eval (-(i : ℝ) * α) /
          (ascPochhammer ℝ n).eval (-α)) *
          Real.regularizedUpperGamma (n - i + 1 : ℕ) t * (t ^ i / (i ! : ℝ))|
      ≤ ∑ i ∈ Finset.Icc 2 n,
          |(-1 : ℝ) ^ i * ((ascPochhammer ℝ n).eval (-(i : ℝ) * α) /
            (ascPochhammer ℝ n).eval (-α)) *
            Real.regularizedUpperGamma (n - i + 1 : ℕ) t * (t ^ i / (i ! : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc 2 n,
          ((|Real.Gamma (-α)| / Real.pi) *
            (Real.Gamma ((n : ℝ) - 2 * α) / Real.Gamma ((n : ℝ) - α))) *
            (|t| ^ i * Real.Gamma ((i : ℝ) * α + 1) / (i ! : ℝ)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rcases Finset.mem_Icc.mp hi with ⟨hi2, hin⟩
        have hQ_nn : 0 ≤ Real.regularizedUpperGamma (n - i + 1 : ℕ) t :=
          Real.regularizedUpperGamma_nonneg _ _
        have hQ_le : Real.regularizedUpperGamma (n - i + 1 : ℕ) t ≤ 1 :=
          Real.regularizedUpperGamma_le_one _ _
        have hp_le := abs_ascPochhammer_neg_mul_div_le hα0 hα1 hn1 hn2 hi2 hin
        have h2 : |t ^ i / (i ! : ℝ)| = |t| ^ i / (i ! : ℝ) := by
          rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (i ! : ℝ))]
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg hQ_nn, h2]
        calc
          |(ascPochhammer ℝ n).eval (-(i : ℝ) * α) /
              (ascPochhammer ℝ n).eval (-α)| *
              Real.regularizedUpperGamma (n - i + 1 : ℕ) t * (|t| ^ i / (i ! : ℝ))
            ≤ ((|Real.Gamma (-α)| / Real.pi) *
                (Real.Gamma ((n : ℝ) - 2 * α) / Real.Gamma ((n : ℝ) - α)) *
                Real.Gamma ((i : ℝ) * α + 1)) * 1 * (|t| ^ i / (i ! : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hp_le hQ_le hQ_nn (le_trans (abs_nonneg _) hp_le)) (by positivity)
          _ = ((|Real.Gamma (-α)| / Real.pi) *
                (Real.Gamma ((n : ℝ) - 2 * α) / Real.Gamma ((n : ℝ) - α))) *
                (|t| ^ i * Real.Gamma ((i : ℝ) * α + 1) / (i ! : ℝ)) := by
              ring
    _ = ((|Real.Gamma (-α)| / Real.pi) *
          (Real.Gamma ((n : ℝ) - 2 * α) / Real.Gamma ((n : ℝ) - α))) *
          ∑ i ∈ Finset.Icc 2 n, (|t| ^ i * Real.Gamma ((i : ℝ) * α + 1) / (i ! : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ ((|Real.Gamma (-α)| / Real.pi) *
          (Real.Gamma ((n : ℝ) - 2 * α) / Real.Gamma ((n : ℝ) - α))) * S := by
        have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hG1 : 0 ≤ Real.Gamma ((n : ℝ) - 2 * α) := (Real.Gamma_pos_of_pos (by linarith)).le
        have hG2 : 0 ≤ Real.Gamma ((n : ℝ) - α) := (Real.Gamma_pos_of_pos (by linarith)).le
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hS]
        exact hsum.sum_le_tsum (Finset.Icc 2 n) fun j _ ↦
          div_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) _)
            (Real.Gamma_pos_of_pos (by positivity)).le) (by positivity)
    _ = K * (Real.Gamma ((n : ℝ) - 2 * α) / Real.Gamma ((n : ℝ) - α)) := by
        rw [hK]; ring

/-! ### 4. Rescaled Shifted Poisson Concentration and Total-Variation Rate Perturbation -/

/-- Weak law of large numbers for rescaled shifted Poisson laws: for `0 < α` and `0 < t`, the
distribution of `(1 + P_{t n^α}) / n^α` converges weakly in `ProbabilityMeasure ℝ` to `δ_t` as
`n → ∞`. -/
theorem tendsto_shifted_poisson_div_rpow {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦
      (((ProbabilityTheory.poissonMeasure (Real.toNNReal (t * (n : ℝ) ^ α))).map
        (fun k : ℕ ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α)).toProbabilityMeasure))
      atTop (𝓝 ((Measure.dirac t).toProbabilityMeasure)) := by
  let r : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (t * (n : ℝ) ^ α)
  let psi : ℕ → ℕ → ℝ := fun n k ↦ ((1 + k : ℕ) : ℝ) / (n : ℝ) ^ α
  have hmem : ∀ n : ℕ,
      MemLp (fun y : ℝ ↦ dist y t) 2 ((ProbabilityTheory.poissonMeasure (r n)).map (psi n)) := by
    intro n
    have hcomp : ((fun y : ℝ ↦ dist y t) ∘ psi n) = fun k : ℕ ↦ |psi n k - t| := by
      ext k; simp [Real.dist_eq]
    rw [memLp_map_measure_iff (by fun_prop) (Measurable.of_discrete.aemeasurable), hcomp]
    have hk_lp : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (ProbabilityTheory.poissonMeasure (r n)) := by
      have h := TauCeti.Probability.memLp_id_map_cast_poissonMeasure (r n) 2
      rwa [memLp_map_measure_iff (by fun_prop) (by fun_prop)] at h
    have haff : MemLp (fun k : ℕ ↦ psi n k - t) 2 (ProbabilityTheory.poissonMeasure (r n)) := by
      have h1 : (fun k : ℕ ↦ psi n k - t) =
          fun k : ℕ ↦ (1 / (n : ℝ) ^ α) * (k : ℝ) + (1 / (n : ℝ) ^ α - t) := by
        ext k; dsimp only [psi]; push_cast; ring
      rw [h1]
      exact (hk_lp.const_mul (1 / (n : ℝ) ^ α)).add (memLp_const _)
    exact haff.norm
  refine ProbabilityMeasure.tendsto_dirac_of_integral_dist_sq_tendsto_zero hmem ?_
  have hrpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hinv_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ α)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hrpow_atTop
  have hlim_bound : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ α)⁻¹ ^ 2 + t * ((n : ℝ) ^ α)⁻¹)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ α)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using hinv_zero.pow 2
    have h2 : Tendsto (fun n : ℕ ↦ t * ((n : ℝ) ^ α)⁻¹) atTop (𝓝 0) := by
      simpa using hinv_zero.const_mul t
    simpa using h1.add h2
  refine hlim_bound.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_pos α
  have hr_coe : (r n : ℝ) = t * (n : ℝ) ^ α := Real.coe_toNNReal _ (by positivity)
  change ((n : ℝ) ^ α)⁻¹ ^ 2 + t * ((n : ℝ) ^ α)⁻¹ =
    ∫ y : ℝ, dist y t ^ 2 ∂((ProbabilityTheory.poissonMeasure (r n)).map (psi n))
  rw [integral_map (Measurable.of_discrete.aemeasurable) (by fun_prop)]
  have hpoint : (fun k : ℕ ↦ dist (psi n k) t ^ 2) =
      fun k : ℕ ↦ ((n : ℝ) ^ α)⁻¹ ^ 2 * ((1 : ℝ) + 2 * ((k : ℝ) - (r n : ℝ)) +
        ((k : ℝ) ^ 2 - 2 * (r n : ℝ) * (k : ℝ) + (r n : ℝ) ^ 2)) := by
    ext k
    rw [Real.dist_eq, sq_abs]
    dsimp only [psi]
    rw [hr_coe]
    push_cast
    field_simp [hna_pos.ne']
    ring
  rw [hpoint, integral_const_mul]
  have hk1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (ProbabilityTheory.poissonMeasure (r n)) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (r n) zero_le_one
  have hk2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (ProbabilityTheory.poissonMeasure (r n)) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (r n) zero_le_two
  have hint_mean : ∫ k : ℕ, (k : ℝ) ∂ProbabilityTheory.poissonMeasure (r n) = (r n : ℝ) :=
    TauCeti.Probability.integral_natCast_poissonMeasure (r n)
  have hint_sq :
      ∫ k : ℕ, (k : ℝ) ^ 2 ∂ProbabilityTheory.poissonMeasure (r n) = (r n : ℝ) ^ 2 + (r n : ℝ) := by
    have h := TauCeti.Probability.integral_sq_map_cast_poissonMeasure (r n)
    rwa [integral_map (by fun_prop) (by fun_prop)] at h
  have hlin1 : Integrable (fun k : ℕ ↦ 2 * ((k : ℝ) - (r n : ℝ)))
      (ProbabilityTheory.poissonMeasure (r n)) :=
    (hk1.sub (integrable_const _)).const_mul 2
  have hsub_int : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (r n : ℝ) * (k : ℝ))
      (ProbabilityTheory.poissonMeasure (r n)) :=
    hk2.sub (hk1.const_mul (2 * (r n : ℝ)))
  have hlin2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2 - 2 * (r n : ℝ) * (k : ℝ) + (r n : ℝ) ^ 2)
      (ProbabilityTheory.poissonMeasure (r n)) :=
    hsub_int.add (integrable_const _)
  have hint1 : Integrable (fun k : ℕ ↦ (1 : ℝ) + 2 * ((k : ℝ) - (r n : ℝ)))
      (ProbabilityTheory.poissonMeasure (r n)) :=
    (integrable_const (1 : ℝ)).add hlin1
  have hint1_val : ∫ k : ℕ, ((1 : ℝ) + 2 * ((k : ℝ) - (r n : ℝ)))
      ∂ProbabilityTheory.poissonMeasure (r n) = 1 := by
    rw [integral_add (integrable_const (1 : ℝ)) hlin1, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_sub hk1 (integrable_const _), hint_mean, integral_const,
      probReal_univ, one_smul, sub_self, mul_zero, add_zero]
  have hint2_val :
      ∫ k : ℕ, ((k : ℝ) ^ 2 - 2 * (r n : ℝ) * (k : ℝ) + (r n : ℝ) ^ 2)
        ∂ProbabilityTheory.poissonMeasure (r n) = (r n : ℝ) := by
    rw [integral_add hsub_int (integrable_const _),
      integral_sub hk2 (hk1.const_mul (2 * (r n : ℝ))), integral_const_mul, hint_sq, hint_mean,
      integral_const, probReal_univ, one_smul]
    ring
  rw [integral_add hint1 hlin2, hint1_val, hint2_val, hr_coe]
  field_simp [hna_pos.ne']

/-- Chen-Stein square-root rate-perturbation bound for Poisson laws: for `a, b : ℝ≥0` with `0 < a`
and `a ≤ b`, `tvDist (poissonMeasure a) (poissonMeasure b) ≤ 8 * (b - a) / √a`. -/
theorem tvDist_poissonMeasure_le_div_sqrt {a b : ℝ≥0} (ha : 0 < a) (hab : a ≤ b) :
    MeasureTheory.tvDist (ProbabilityTheory.poissonMeasure a)
        (ProbabilityTheory.poissonMeasure b) ≤
      8 * ((b : ℝ) - (a : ℝ)) / Real.sqrt (a : ℝ) := by
  have ha_ne : a ≠ 0 := ha.ne'
  have ha_pos : 0 < (a : ℝ) := NNReal.coe_pos.mpr ha
  have hdiff_nn : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hint_b : Integrable (fun k : ℕ ↦ (k : ℝ)) (ProbabilityTheory.poissonMeasure b) := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure b zero_le_one
  rw [MeasureTheory.tvDist_comm]
  refine (PaperLib.ProbabilityTheory.tvDist_poissonMeasure_le_of_forall_poissonSteinOp_le ha_ne
    hint_b (c := 4 * ((b : ℝ) - (a : ℝ)) / Real.sqrt (a : ℝ)) ?_).trans_eq (by ring)
  intro g hg_sup _
  have hstein_b :
      ∫ k : ℕ, ProbabilityTheory.poissonSteinOp b g k ∂ProbabilityTheory.poissonMeasure b = 0 :=
    (ProbabilityTheory.satisfiesPoissonStein_iff.mp
      (ProbabilityTheory.satisfiesPoissonStein_poissonMeasure b)).2 g
      ⟨min 1 (4 / Real.sqrt (a : ℝ)), hg_sup⟩
  have hg1_int : Integrable (fun k : ℕ ↦ g (k + 1)) (ProbabilityTheory.poissonMeasure b) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (min 1 (4 / Real.sqrt (a : ℝ)))
      (Eventually.of_forall fun k ↦ by rw [Real.norm_eq_abs]; exact hg_sup (k + 1))
  have hkg_int : Integrable (fun k : ℕ ↦ (k : ℝ) * g k) (ProbabilityTheory.poissonMeasure b) :=
    (hint_b.const_mul (min 1 (4 / Real.sqrt (a : ℝ)))).mono'
      Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_sup k) (Nat.cast_nonneg k))
  have hdiff_stein :
      ∫ k : ℕ, ProbabilityTheory.poissonSteinOp a g k ∂ProbabilityTheory.poissonMeasure b =
        ((a : ℝ) - (b : ℝ)) * ∫ k : ℕ, g (k + 1) ∂ProbabilityTheory.poissonMeasure b := by
    have hsub : (fun k : ℕ ↦ ProbabilityTheory.poissonSteinOp a g k) =
        fun k : ℕ ↦ ((a : ℝ) - (b : ℝ)) * g (k + 1) +
          ProbabilityTheory.poissonSteinOp b g k := by
      ext k; simp only [ProbabilityTheory.poissonSteinOp_apply]; ring
    have hstein_b_int : Integrable (ProbabilityTheory.poissonSteinOp b g)
        (ProbabilityTheory.poissonMeasure b) := by
      rw [ProbabilityTheory.poissonSteinOp_def]
      exact (hg1_int.const_mul (b : ℝ)).sub hkg_int
    rw [hsub, integral_add (hg1_int.const_mul _) hstein_b_int, integral_const_mul, hstein_b,
      add_zero]
  rw [hdiff_stein, abs_mul, abs_sub_comm, abs_of_nonneg hdiff_nn]
  have hg_int_le :
      |∫ k : ℕ, g (k + 1) ∂ProbabilityTheory.poissonMeasure b| ≤ 4 / Real.sqrt (a : ℝ) := by
    calc
      |∫ k : ℕ, g (k + 1) ∂ProbabilityTheory.poissonMeasure b|
        ≤ ∫ k : ℕ, |g (k + 1)| ∂ProbabilityTheory.poissonMeasure b := abs_integral_le_integral_abs
      _ ≤ ∫ _ : ℕ, (4 / Real.sqrt (a : ℝ)) ∂ProbabilityTheory.poissonMeasure b :=
          integral_mono hg1_int.abs (integrable_const _) fun k ↦
            (hg_sup (k + 1)).trans (min_le_right _ _)
      _ = 4 / Real.sqrt (a : ℝ) := by simp [probReal_univ]
  calc
    ((b : ℝ) - (a : ℝ)) * |∫ k : ℕ, g (k + 1) ∂ProbabilityTheory.poissonMeasure b|
      ≤ ((b : ℝ) - (a : ℝ)) * (4 / Real.sqrt (a : ℝ)) :=
        mul_le_mul_of_nonneg_left hg_int_le hdiff_nn
    _ = 4 * ((b : ℝ) - (a : ℝ)) / Real.sqrt (a : ℝ) := by ring

end Papers.arxiv_2111_02731
