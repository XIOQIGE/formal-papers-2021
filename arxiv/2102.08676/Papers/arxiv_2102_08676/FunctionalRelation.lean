module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Buzzegoli, "Functional relations for
   hyperbolic cosecant series", arXiv:2102.08676v1, https://arxiv.org/abs/2102.08676. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08676.BinomialCoeffs
public import Papers.arxiv_2102_08676.GammaBernoulli
public import Papers.arxiv_2102_08676.HyperbolicSeries
public import Papers.arxiv_2102_08676.LambertSeries
public import Papers.arxiv_2102_08676.TransitionPolynomials
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2102_08676.BernoulliIdentities
import Papers.arxiv_2102_08676.LambertFunctional
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Modular Functional Relations for Hyperbolic Cosecant Series

This module formalizes, under standard Lean axioms, the general finite Lambert-series
decompositions of $S_{2m+2}^{(\gamma)}(\phi)$ and $S_{2m+2}^{(\sinh,\gamma)}(\phi)$ alongside the
hyperbolic cotangent series bridge to $\mathcal{L}_{e^{-\phi}}(-2m-1)$, the modular functional
relation for $S_{2m+2}(\phi)$ on $\mathrm{Re}(\phi) \neq 0$, its exact agreement with the printed
$\sigma/(m+2)$ formula for $m \le 1$, the explicit polynomials $\mathcal{B}_{2m+2}(\phi)$ for
$m \le 3$, the explicit functional equations for $S_2(\phi)$ and $S_4(\phi)$, and a non-degenerate
complex witness from M. Buzzegoli, *Functional relations for hyperbolic cosecant series*
(`arXiv:2102.08676`, `arXiv:2102.08676v1`).

## Main declarations

* `Papers.«arxiv-2102.08676».cosh_div_sinh_eq_one_add_two_div`,
  `tsum_cosh_div_sinh_eq_zeta_add_two_mul_lambertSeries`: hyperbolic cotangent identity
  $\coth x = 1 + 2/(e^{2x} - 1)$ and series relation to
  $\zeta(2m+1) + 2\mathcal{L}_{e^{-\phi}}(-2m-1)$ for $m \ge 1$.
* `Papers.«arxiv-2102.08676».hyperbolicCoshSeries_eq_sum_lambertSeries`,
  `hyperbolicSinhSeries_two_mul_eq_sum_lambertSeries`,
  `hyperbolicSinhSeries_two_mul_add_one_eq_sum_lambertSeries`: finite Lambert-series linear
  combinations for general $\gamma < m + 1$.
* `Papers.«arxiv-2102.08676».hyperbolicSeries_sub_asymp_lambert_eq`,
  `hyperbolicSeries_functional_relation`,
  `hyperbolicSeries_functional_relation_printed_of_le_one`: repaired functional relation for
  $S_{2m+2}(\phi)$ on $\mathrm{Re}(\phi) \neq 0$ and verbatim printed specialization for $m \le 1$.
* `Papers.«arxiv-2102.08676».eval_hyperbolicBernoulliPoly_zero` ..
  `eval_hyperbolicBernoulliPoly_three`, `hyperbolicSeries_zero_functional_eq`,
  `hyperbolicSeries_one_functional_eq`, `exists_nondegenerate_hyperbolic_functional_witness`:
  explicit evaluations of $\mathcal{B}_2, \mathcal{B}_4, \mathcal{B}_6, \mathcal{B}_8$, explicit
  $S_2$ and $S_4$ functional equations, and a non-degenerate complex witness at $m = 2$,
  $\phi = 1 + i$.

## Source correspondence

* Section 1 display identities (lines 172–184): `cosh_div_sinh_eq_one_add_two_div`,
  `tsum_cosh_div_sinh_eq_zeta_add_two_mul_lambertSeries`.
* `prop:LambertRel` (general $\gamma < m + 1$, lines 516–530):
  `hyperbolicCoshSeries_eq_sum_lambertSeries`, `hyperbolicSinhSeries_two_mul_eq_sum_lambertSeries`,
  `hyperbolicSinhSeries_two_mul_add_one_eq_sum_lambertSeries`.
* `thm:funcrelS` / `eq:funcrelS` / `eq:almostRel`, lines 203–222 & 2059–2099:
  `hyperbolicSeries_sub_asymp_lambert_eq`, `hyperbolicSeries_functional_relation`,
  `hyperbolicSeries_functional_relation_printed_of_le_one`.
* Explicit $\mathcal{B}_{2m+2}(\phi)$ and $S_2, S_4$ formulas, lines 1833–1864 & 2132–2156:
  `eval_hyperbolicBernoulliPoly_zero` .. `exists_nondegenerate_hyperbolic_functional_witness`.

## Formalization notes

* `thm:funcrelS` (`eq:funcrelS`, `eq:almostRel`, lines 210, 1804, 2062, 2085 of
  `arXiv:2102.08676v1`): the $\phi^{2m+1}$ term equals
  $(-1)^{m+1} \frac{2^{2m+1}(m!)^2}{(2m+1)!}\sigma\phi^{2m+1}$, which coincides with the printed
  $(-1)^{m+1}\frac{4\sigma}{m+2}\phi^{2m+1}$ for $m = 0, 1$
  (`hyperbolicSeries_functional_relation_printed_of_le_one`) and differs for $m \ge 2$ (disproved
  at $m = 2$ in `Papers.«arxiv-2102.08676».HyperbolicAsymptotics`).
-/

public section

namespace Papers.arxiv_2102_08676

open scoped BigOperators Nat Polynomial

/-! ### 0. Hyperbolic cotangent bridge and general $\gamma < m + 1$ Lambert decompositions -/

/-- Algebraic hyperbolic cotangent identity $\frac{\cosh x}{\sinh x} = 1 + \frac{2}{e^{2x} - 1}$
for $x \in \mathbb{C}$ with $e^{2x} \neq 1$. -/
theorem cosh_div_sinh_eq_one_add_two_div {x : ℂ} (hx : Complex.exp (2 * x) ≠ 1) :
    Complex.cosh x / Complex.sinh x = 1 + 2 / (Complex.exp (2 * x) - 1) := by
  have he_ne : Complex.exp x ≠ 0 := Complex.exp_ne_zero x
  have he2 : Complex.exp (2 * x) = Complex.exp x ^ 2 := by
    rw [two_mul, Complex.exp_add, sq]
  have hsub_ne : Complex.exp x ^ 2 - 1 ≠ 0 := by
    rw [← he2]; exact sub_ne_zero.mpr hx
  have hsinh_ne : Complex.exp x - Complex.exp (-x) ≠ 0 := by
    intro h0
    apply hsub_ne
    rw [Complex.exp_neg] at h0
    have hmul := congrArg (fun z : ℂ ↦ Complex.exp x * z) h0
    rw [mul_sub, ← sq, mul_inv_cancel₀ he_ne, mul_zero] at hmul
    exact hmul
  rw [Complex.cosh, Complex.sinh, he2, Complex.exp_neg]
  field_simp [he_ne, hsub_ne, hsinh_ne]
  ring

/-- For $m \ge 1$ and $\phi \in \mathbb{C}$ with $\mathrm{Re}(\phi) > 0$, the hyperbolic cotangent
series satisfies $\sum_{n=1}^\infty \frac{\coth(n\phi/2)}{n^{2m+1}} =
\zeta(2m+1) + 2\mathcal{L}_{e^{-\phi}}(-2m-1)$. -/
theorem tsum_cosh_div_sinh_eq_zeta_add_two_mul_lambertSeries {m : ℕ} (hm : 1 ≤ m) {ϕ : ℂ}
    (hϕ : 0 < ϕ.re) :
    (∑' n : ℕ,
        (Complex.cosh (((n + 1 : ℕ) : ℂ) * ϕ / 2) /
          Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2)) /
          ((n + 1 : ℕ) : ℂ) ^ (2 * m + 1)) =
      riemannZeta ((2 * m + 1 : ℕ) : ℂ) +
        2 * lambertSeries (Complex.exp (-ϕ)) (-((2 * m + 1 : ℕ) : ℂ)) := by
  set q : ℂ := Complex.exp (-ϕ)
  have hq_norm : ‖q‖ < 1 := by
    dsimp only [q]
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff, neg_lt_zero]
    exact hϕ
  have hterm (n : ℕ) :
      (Complex.cosh (((n + 1 : ℕ) : ℂ) * ϕ / 2) /
          Complex.sinh (((n + 1 : ℕ) : ℂ) * ϕ / 2)) /
          ((n + 1 : ℕ) : ℂ) ^ (2 * m + 1) =
        1 / ((n + 1 : ℕ) : ℂ) ^ (((2 * m + 1 : ℕ) : ℂ)) +
          2 * (((n + 1 : ℕ) : ℂ) ^ (-((2 * m + 1 : ℕ) : ℂ)) * q ^ (n + 1) /
            (1 - q ^ (n + 1))) := by
    have h2 : 2 * (((n + 1 : ℕ) : ℂ) * ϕ / 2) = ((n + 1 : ℕ) : ℂ) * ϕ := by ring
    have hexp_gt : 1 < ‖Complex.exp (((n + 1 : ℕ) : ℂ) * ϕ)‖ := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
        sub_zero, Real.one_lt_exp_iff]
      exact mul_pos (by positivity) hϕ
    have hexp_ne : Complex.exp (2 * (((n + 1 : ℕ) : ℂ) * ϕ / 2)) ≠ 1 := by
      rw [h2]; intro h1; rw [h1, norm_one] at hexp_gt; exact lt_irrefl 1 hexp_gt
    rw [cosh_div_sinh_eq_one_add_two_div hexp_ne, h2, add_div]
    have hpow_nat : ((n + 1 : ℕ) : ℂ) ^ (((2 * m + 1 : ℕ) : ℂ)) =
        ((n + 1 : ℕ) : ℂ) ^ (2 * m + 1) := Complex.cpow_natCast _ _
    have hpow_neg : ((n + 1 : ℕ) : ℂ) ^ (-((2 * m + 1 : ℕ) : ℂ)) =
        (((n + 1 : ℕ) : ℂ) ^ (2 * m + 1))⁻¹ := by
      rw [Complex.cpow_neg, hpow_nat]
    have hq_pow : q ^ (n + 1) = (Complex.exp (((n + 1 : ℕ) : ℂ) * ϕ))⁻¹ := by
      dsimp only [q]
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; ring
    have h1_sub_ne : 1 - q ^ (n + 1) ≠ 0 := by
      intro h0
      have hlt : ‖q ^ (n + 1)‖ < 1 :=
        (norm_pow q _).le.trans_lt (pow_lt_one₀ (norm_nonneg q) hq_norm (Nat.succ_ne_zero n))
      rw [sub_eq_zero.mp h0 |>.symm, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hexp_sub_ne : Complex.exp (((n + 1 : ℕ) : ℂ) * ϕ) - 1 ≠ 0 := by
      rw [← h2]; exact sub_ne_zero.mpr hexp_ne
    have hn_ne : ((n + 1 : ℕ) : ℂ) ^ (2 * m + 1) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    rw [hpow_nat, hpow_neg, hq_pow]
    congr 1
    field_simp [hexp_sub_ne, h1_sub_ne, hn_ne, Complex.exp_ne_zero (((n + 1 : ℕ) : ℂ) * ϕ)]
  have hsum_zeta : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℂ) ^ (((2 * m + 1 : ℕ) : ℂ)) := by
    have hnorm : ∀ n : ℕ,
        ‖(1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (((2 * m + 1 : ℕ) : ℂ))‖ =
          1 / ((n + 1 : ℕ) : ℝ) ^ (2 * m + 1) := fun n ↦ by
      rw [Complex.cpow_natCast, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    refine Summable.of_norm ?_
    simp_rw [hnorm]
    exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by omega))
  have hsum_lam :
      Summable fun n : ℕ ↦
        2 * (((n + 1 : ℕ) : ℂ) ^ (-((2 * m + 1 : ℕ) : ℂ)) * q ^ (n + 1) /
          (1 - q ^ (n + 1))) :=
    (summable_lambertSeries_term hq_norm (-((2 * m + 1 : ℕ) : ℂ))).mul_left 2
  simp_rw [hterm]
  rw [Summable.tsum_add hsum_zeta hsum_lam, tsum_mul_left, ← lambertSeries_def]
  have hre : 1 < (((2 * m + 1 : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]; exact_mod_cast (show 1 < 2 * m + 1 by omega)
  have hcast_n : (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℂ) ^ (((2 * m + 1 : ℕ) : ℂ))) =
      fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (((2 * m + 1 : ℕ) : ℂ)) := by
    ext n; push_cast; rfl
  rw [hcast_n, ← zeta_eq_tsum_one_div_nat_add_one_cpow hre]

/-- Finite linear-combination decomposition of $S_{2m+2}^{(\gamma)}(\phi)$ ($\gamma < m + 1$,
$\mathrm{Re}(\phi) \neq 0$) in terms of odd-argument Lambert series. -/
theorem hyperbolicCoshSeries_eq_sum_lambertSeries {m γ : ℕ} (hγ : γ < m + 1) {ϕ : ℂ}
    (hϕ : ϕ.re ≠ 0) :
    hyperbolicCoshSeries m γ ϕ =
      ∑ l ∈ Finset.range (γ + 1),
        (γ.choose l : ℂ) * 2 ^ l * ϕ ^ (2 * l) *
          ((2 * ϕ) ^ (2 * (m - l) + 2) / ((2 * (m - l) + 1).factorial : ℂ) *
            ∑ i ∈ Finset.range (m - l + 1),
              (binomLinCoeffC (m - l) (2 * i + 1) : ℂ) *
                lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * ϕ)) (2 * i + 1)) := by
  rw [hyperbolicCoshSeries_eq_sum hγ hϕ]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hyperbolicSeries_eq_sum_lambertSeries (m - l) hϕ]

/-- Finite linear-combination decomposition of $S_{2m+2}^{(\sinh,2p)}(\phi)$ ($2p < m + 1$,
$\mathrm{Re}(\phi) \neq 0$) in terms of odd-argument Lambert series. -/
theorem hyperbolicSinhSeries_two_mul_eq_sum_lambertSeries {m p : ℕ} (hp : 2 * p < m + 1) {ϕ : ℂ}
    (hϕ : ϕ.re ≠ 0) :
    hyperbolicSinhSeries m (2 * p) ϕ =
      4 ^ p * ∑ l ∈ Finset.range (p + 1),
        (p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l) *
          ((2 * ϕ) ^ (2 * (m + l - 2 * p) + 2) /
            ((2 * (m + l - 2 * p) + 1).factorial : ℂ) *
            ∑ i ∈ Finset.range (m + l - 2 * p + 1),
              (binomLinCoeffC (m + l - 2 * p) (2 * i + 1) : ℂ) *
                lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * ϕ)) (2 * i + 1)) := by
  rw [hyperbolicSinhSeries_two_mul_eq_sum hp hϕ]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [hyperbolicSeries_eq_sum_lambertSeries (m + l - 2 * p) hϕ]

/-- Finite linear-combination decomposition of $S_{2m+2}^{(\sinh,2p+1)}(\phi)$ ($2p + 1 < m + 1$,
$\mathrm{Re}(\phi) \neq 0$) in terms of even-argument Lambert series. -/
theorem hyperbolicSinhSeries_two_mul_add_one_eq_sum_lambertSeries {m p : ℕ}
    (hp : 2 * p + 1 < m + 1) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    hyperbolicSinhSeries m (2 * p + 1) ϕ =
      4 ^ p * ∑ l ∈ Finset.range (p + 1),
        (p.choose l : ℂ) * ϕ ^ (4 * p - 2 * l) *
          ((2 * (reSign ϕ : ℂ) * ϕ) ^ (2 * (m + l - 2 * p) + 1) * ϕ /
            ((2 * (m + l - 2 * p)).factorial : ℂ) *
            ∑ i ∈ Finset.range (m + l - 2 * p + 1),
              (binomLinCoeffD (m + l - 2 * p) (2 * i) : ℂ) *
                lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * ϕ)) (2 * i)) := by
  rw [hyperbolicSinhSeries_two_mul_add_one_eq_sum hp hϕ]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [hyperbolicSinhSeries_one_eq_sum_lambertSeries (by omega) hϕ]

/-! ### 1. Functional relation for $S_{2m+2}(\phi)$ -/

/-- Repaired intermediate Lambert-series identity: for $m \in \mathbb{N}$ and $\phi \in \mathbb{C}$
with $\mathrm{Re}(\phi) \neq 0$,
$S_{2m+2}(\phi) = A_{2m+2}(\phi) + (-1)^{m+1} \frac{2^{2m+1}(m!)^2}{(2m+1)!} \sigma \phi^{2m+1} -
\frac{(2\phi)^{2m+2}}{(2m+1)!} \sum_{i=0}^m c_{2i+1}^{(m)} \frac{(-1)^i (2\pi)^{2i+2}}{\phi^{2i+2}}
\mathcal{L}_{e^{-4\pi^2\sigma/\phi}}(2i+1)$. -/
theorem hyperbolicSeries_sub_asymp_lambert_eq (m : ℕ) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    hyperbolicSeries m ϕ =
      (asympPolyA m).eval ϕ +
        (-1 : ℂ) ^ (m + 1) *
          (((2 : ℂ) ^ (2 * m + 1) * ((m.factorial : ℂ) ^ 2)) / ((2 * m + 1).factorial : ℂ)) *
          (reSign ϕ : ℂ) * ϕ ^ (2 * m + 1) -
        (2 * ϕ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ) *
          ∑ i ∈ Finset.range (m + 1),
            (binomLinCoeffC m (2 * i + 1) : ℂ) *
              ((-1 : ℂ) ^ i * (2 * (Real.pi : ℂ)) ^ (2 * i + 2) / ϕ ^ (2 * i + 2)) *
              lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * (4 * (Real.pi : ℂ) ^ 2 / ϕ)))
                (2 * i + 1 : ℂ) := by
  have hϕ_ne : ϕ ≠ 0 := fun h ↦ hϕ (by simp [h])
  have hfac : ((2 * m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hyperbolicSeries_eq_sum_lambertSeries m hϕ]
  have hsub :
      (∑ i ∈ Finset.range (m + 1),
          (binomLinCoeffC m (2 * i + 1) : ℂ) *
            lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * ϕ)) (2 * i + 1 : ℂ)) =
        (∑ i ∈ Finset.range (m + 1),
            (binomLinCoeffC m (2 * i + 1) : ℂ) *
              ((1 / 2 : ℂ) * ((bernoulli (2 * i + 2) : ℂ) / ((2 * i + 2 : ℕ) : ℂ)) *
                (1 + (-1 : ℂ) ^ i * (2 * (Real.pi : ℂ)) ^ (2 * i + 2) / ϕ ^ (2 * i + 2)))) -
          (binomLinCoeffC m 1 : ℂ) * ((reSign ϕ : ℂ) / (2 * ϕ)) -
          ∑ i ∈ Finset.range (m + 1),
            (binomLinCoeffC m (2 * i + 1) : ℂ) *
              ((-1 : ℂ) ^ i * (2 * (Real.pi : ℂ)) ^ (2 * i + 2) / ϕ ^ (2 * i + 2)) *
              lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * (4 * (Real.pi : ℂ) ^ 2 / ϕ)))
                (2 * i + 1 : ℂ) := by
    have hsplit (i : ℕ) :
        (binomLinCoeffC m (2 * i + 1) : ℂ) *
            lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * ϕ)) (2 * i + 1 : ℂ) =
          (binomLinCoeffC m (2 * i + 1) : ℂ) *
              ((1 / 2 : ℂ) * ((bernoulli (2 * i + 2) : ℂ) / ((2 * i + 2 : ℕ) : ℂ)) *
                (1 + (-1 : ℂ) ^ i * (2 * (Real.pi : ℂ)) ^ (2 * i + 2) / ϕ ^ (2 * i + 2))) -
            (if i = 0 then (binomLinCoeffC m 1 : ℂ) * ((reSign ϕ : ℂ) / (2 * ϕ)) else 0) -
            (binomLinCoeffC m (2 * i + 1) : ℂ) *
              ((-1 : ℂ) ^ i * (2 * (Real.pi : ℂ)) ^ (2 * i + 2) / ϕ ^ (2 * i + 2)) *
              lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * (4 * (Real.pi : ℂ) ^ 2 / ϕ)))
                (2 * i + 1 : ℂ) := by
      rw [lambertSeries_exp_neg_reSign_mul_odd_functional_eq i hϕ]
      have hdivpow : (2 * (Real.pi : ℂ) / ϕ) ^ (2 * i + 2) =
          (2 * (Real.pi : ℂ)) ^ (2 * i + 2) / ϕ ^ (2 * i + 2) := div_pow _ _ _
      rw [hdivpow]
      split_ifs with hi0
      · subst hi0; simp only [Nat.mul_zero, zero_add]; ring
      · ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h0
    · rfl
    · exact absurd (Nat.zero_lt_succ m) h0
  have h2pow : (2 : ℂ) ^ (2 * m + 2) = 2 * (2 : ℂ) ^ (2 * m + 1) := by
    have hsucc : 2 * m + 2 = (2 * m + 1) + 1 := by omega
    rw [hsucc, pow_succ]; ring
  have hA :
      (2 * ϕ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ) *
          (∑ i ∈ Finset.range (m + 1),
            (binomLinCoeffC m (2 * i + 1) : ℂ) *
              ((1 / 2 : ℂ) * ((bernoulli (2 * i + 2) : ℂ) / ((2 * i + 2 : ℕ) : ℂ)) *
                (1 + (-1 : ℂ) ^ i * (2 * (Real.pi : ℂ)) ^ (2 * i + 2) / ϕ ^ (2 * i + 2)))) =
        (asympPolyA m).eval ϕ := by
    rw [eval_asympPolyA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff_c := congrArg (algebraMap ℚ ℂ)
      (binomLinCoeffC_two_mul_add_one_eq_higherOrderBernoulli him)
    simp only [eq_ratCast] at hcoeff_c
    push_cast at hcoeff_c
    have hm1 : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; rfl
    have hfac2i : ((2 * i + 2).factorial : ℂ) =
        ((2 * i + 2 : ℕ) : ℂ) * ((2 * i + 1).factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ (2 * i + 1)
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * i + 2) =
        -((-1 : ℂ) ^ i * (2 * (Real.pi : ℂ)) ^ (2 * i + 2)) := by
      rw [mul_pow, show 2 * i + 2 = 2 * (i + 1) by omega, pow_mul Complex.I 2 (i + 1),
        Complex.I_sq, pow_succ]
      ring
    have hpow_sum : ϕ ^ (2 * m + 2) = ϕ ^ (2 * (m - i)) * ϕ ^ (2 * i + 2) := by
      rw [← pow_add, show 2 * (m - i) + (2 * i + 2) = 2 * m + 2 by omega]
    have hfac_2i : ((2 * i + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_sub : ((2 * m - 2 * i).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2i2_ne : ((2 * i + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hϕ_pow_ne : ϕ ^ (2 * i + 2) ≠ 0 := pow_ne_zero (2 * i + 2) hϕ_ne
    rw [hm1, hcoeff_c, hfac2i, h2piI, mul_pow, h2pow]
    field_simp [hfac, hfac_2i, hfac_sub, h2i2_ne, hϕ_pow_ne]
    rw [hpow_sum]
    ring
  have hmid :
      -((2 * ϕ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ) *
          ((binomLinCoeffC m 1 : ℂ) * ((reSign ϕ : ℂ) / (2 * ϕ)))) =
        (-1 : ℂ) ^ (m + 1) *
          (((2 : ℂ) ^ (2 * m + 1) * ((m.factorial : ℂ) ^ 2)) / ((2 * m + 1).factorial : ℂ)) *
          (reSign ϕ : ℂ) * ϕ ^ (2 * m + 1) := by
    have hc1 := congrArg (algebraMap ℚ ℂ) (binomLinCoeffC_one m)
    simp only [eq_ratCast] at hc1
    push_cast at hc1
    have hϕ_pow : ϕ ^ (2 * m + 2) = ϕ * ϕ ^ (2 * m + 1) := by rw [pow_succ']
    have hneg : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by rw [pow_succ]; ring
    rw [hc1, mul_pow, h2pow, hϕ_pow, hneg]
    field_simp [hϕ_ne, hfac]
  rw [hsub, mul_sub, mul_sub, hA]
  linear_combination hmid

/-- Repaired modular functional relation for $S_{2m+2}(\phi)$ on $\mathrm{Re}(\phi) \neq 0$:
$S_{2m+2}(\phi) - \sum_{k=0}^m \mathcal{S}_k^{(m)}(\phi) S_{2k+2}(4\pi^2/\phi) =
\mathcal{B}_{2m+2}(\phi) + (-1)^{m+1} \frac{2^{2m+1}(m!)^2}{(2m+1)!} \sigma \phi^{2m+1}$. -/
theorem hyperbolicSeries_functional_relation (m : ℕ) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    hyperbolicSeries m ϕ -
        ∑ k ∈ Finset.range (m + 1),
          (hyperbolicTransitionPoly m k).eval ϕ *
            hyperbolicSeries k (4 * (Real.pi : ℂ) ^ 2 / ϕ) =
      (hyperbolicBernoulliPoly m).eval ϕ +
        (-1 : ℂ) ^ (m + 1) *
          (((2 : ℂ) ^ (2 * m + 1) * ((m.factorial : ℂ) ^ 2)) / ((2 * m + 1).factorial : ℂ)) *
          (reSign ϕ : ℂ) * ϕ ^ (2 * m + 1) := by
  have hϕ_ne : ϕ ≠ 0 := fun h ↦ hϕ (by simp [h])
  rw [hyperbolicSeries_sub_asymp_lambert_eq m hϕ, asympPolyA_eq_hyperbolicBernoulliPoly m]
  suffices hsum :
      -((2 * ϕ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ) *
          ∑ i ∈ Finset.range (m + 1),
            (binomLinCoeffC m (2 * i + 1) : ℂ) *
              ((-1 : ℂ) ^ i * (2 * (Real.pi : ℂ)) ^ (2 * i + 2) / ϕ ^ (2 * i + 2)) *
              lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * (4 * (Real.pi : ℂ) ^ 2 / ϕ)))
                (2 * i + 1 : ℂ)) =
        ∑ k ∈ Finset.range (m + 1),
          (hyperbolicTransitionPoly m k).eval ϕ *
            hyperbolicSeries k (4 * (Real.pi : ℂ) ^ 2 / ϕ) by
    linear_combination hsum
  let g : ℕ → ℕ → ℂ := fun i k ↦
    (-((2 : ℂ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ)) *
      (binomLinCoeffC m (2 * i + 1) : ℂ) * (-1 : ℂ) ^ i *
      (2 * (Real.pi : ℂ)) ^ (2 * i + 2) * (lambertInvCoeff i k : ℂ)) *
      ϕ ^ (2 * m + 2 - 2 * i + 2 * k) *
      hyperbolicSeries k (4 * (Real.pi : ℂ) ^ 2 / ϕ)
  have hsubst :
      -((2 * ϕ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ) *
          ∑ i ∈ Finset.range (m + 1),
            (binomLinCoeffC m (2 * i + 1) : ℂ) *
              ((-1 : ℂ) ^ i * (2 * (Real.pi : ℂ)) ^ (2 * i + 2) / ϕ ^ (2 * i + 2)) *
              lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * (4 * (Real.pi : ℂ) ^ 2 / ϕ)))
                (2 * i + 1 : ℂ)) =
        ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (i + 1), g i k := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [lambertSeries_exp_neg_four_pi_sq_div_eq_sum i hϕ, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : ϕ ^ (2 * m + 2) / ϕ ^ (2 * i + 2) * ϕ ^ (2 * k + 2) =
        ϕ ^ (2 * m + 2 - 2 * i + 2 * k) := by
      have h1 : ϕ ^ (2 * m + 2) = ϕ ^ (2 * m + 2 - (2 * i + 2)) * ϕ ^ (2 * i + 2) := by
        rw [← pow_add, show 2 * m + 2 - (2 * i + 2) + (2 * i + 2) = 2 * m + 2 by omega]
      rw [h1, mul_div_cancel_right₀ _ (pow_ne_zero _ hϕ_ne), ← pow_add,
        show 2 * m + 2 - (2 * i + 2) + (2 * k + 2) = 2 * m + 2 - 2 * i + 2 * k by omega]
    dsimp only [g]
    rw [← hpow, mul_pow]
    ring
  have hswap :
      (∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (i + 1), g i k) =
        ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc k m, g i k := by
    have h1 :
        (∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (i + 1), g i k) =
          ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
            (if k ≤ i then g i k else 0) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Finset.sum_filter]
      have hset : Finset.range (i + 1) = (Finset.range (m + 1)).filter (fun k ↦ k ≤ i) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      exact Finset.sum_congr hset fun _ _ ↦ rfl
    have h2 :
        (∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.Icc k m, g i k) =
          ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1),
            (if k ≤ i then g i k else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Finset.sum_filter]
      have hset : Finset.Icc k m = (Finset.range (m + 1)).filter (fun i ↦ k ≤ i) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        omega
      exact Finset.sum_congr hset fun _ _ ↦ rfl
    rw [h1, h2, Finset.sum_comm]
  rw [hsubst, hswap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_hyperbolicTransitionPoly, Finset.sum_mul]

/-- For $m \le 1$ ($S_2$ and $S_4$), $\frac{2^{2m+1} (m!)^2}{(2m+1)!} = \frac{4}{m + 2}$, so the
printed functional equation holds verbatim. -/
theorem hyperbolicSeries_functional_relation_printed_of_le_one {m : ℕ} (hm : m ≤ 1)
    {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    hyperbolicSeries m ϕ -
        ∑ k ∈ Finset.range (m + 1),
          (hyperbolicTransitionPoly m k).eval ϕ *
            hyperbolicSeries k (4 * (Real.pi : ℂ) ^ 2 / ϕ) =
      (hyperbolicBernoulliPoly m).eval ϕ +
        (-1 : ℂ) ^ (m + 1) * (4 * (reSign ϕ : ℂ) / ((m + 2 : ℕ) : ℂ)) * ϕ ^ (2 * m + 1) := by
  rw [hyperbolicSeries_functional_relation m hϕ]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · simp only [Nat.zero_add, Nat.mul_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
      pow_one, one_pow, mul_one, div_one]
    ring
  · simp only [Nat.mul_one, show (1 : ℕ) + 1 = 2 by rfl, show 2 + 1 = 3 by rfl,
      show (3 : ℕ).factorial = 6 by rfl, show (1 : ℕ).factorial = 1 by rfl]
    push_cast; ring

/-! ### 2. Explicit $\mathcal{B}_{2m+2}(\phi)$ ($m \le 3$), $S_2$/$S_4$ equations, and witness -/

private lemma bernoulli_four_local : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

private lemma bernoulli_six_local : bernoulli 6 = 1 / 42 := by
  have hb5 : bernoulli' 5 = 0 := by
    rw [← bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    exact bernoulli_eq_zero_of_odd (by decide) (by decide)
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli'_zero,
    bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, hb5]
  norm_num [Nat.choose]

private lemma bernoulli_eight_local : bernoulli 8 = -1 / 30 := by
  have hb5 : bernoulli' 5 = 0 := by
    rw [← bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    exact bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb7 : bernoulli' 7 = 0 := by
    rw [← bernoulli_eq_bernoulli'_of_ne_one (by decide)]
    exact bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb6 : bernoulli' 6 = 1 / 42 := by
    rw [← bernoulli_eq_bernoulli'_of_ne_one (by decide)]; exact bernoulli_six_local
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli'_zero,
    bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, hb5, hb6, hb7]
  norm_num [Nat.choose]

private lemma two_pi_I_pow_two_mul (k : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k) =
      (-1 : ℂ) ^ k * (2 * (Real.pi : ℂ)) ^ (2 * k) := by
  rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq, mul_comm]

/-- Explicit evaluation $\mathcal{B}_2(\phi) = \frac{\phi^2}{6} + \frac{2\pi^2}{3}$. -/
theorem eval_hyperbolicBernoulliPoly_zero (ϕ : ℂ) :
    (hyperbolicBernoulliPoly 0).eval ϕ = ϕ ^ 2 / 6 + 2 * (Real.pi : ℂ) ^ 2 / 3 := by
  rw [← asympPolyA_eq_hyperbolicBernoulliPoly, eval_asympPolyA, Finset.sum_range_one]
  simp only [Nat.mul_zero, zero_add, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_zero, _root_.bernoulli_two, show (2 : ℕ).factorial = 2 from rfl,
    Polynomial.higherOrderBernoulli_zero_right, Polynomial.eval_one, Rat.cast_one, mul_pow,
    Complex.I_sq]
  push_cast; ring

/-- Explicit evaluation $\mathcal{B}_4(\phi) = -\frac{11\phi^4}{90} - \frac{4\pi^2\phi^2}{9} +
\frac{8\pi^4}{45}$. -/
theorem eval_hyperbolicBernoulliPoly_one (ϕ : ℂ) :
    (hyperbolicBernoulliPoly 1).eval ϕ =
      -(11 * ϕ ^ 4 / 90) - 4 * (Real.pi : ℂ) ^ 2 * ϕ ^ 2 / 9 + 8 * (Real.pi : ℂ) ^ 4 / 45 := by
  rw [← asympPolyA_eq_hyperbolicBernoulliPoly, eval_asympPolyA, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.mul_zero, show 2 * 1 + 1 = 3 from rfl,
    show 2 * 1 + 2 = 4 from rfl, show 2 * (1 - 0) = 2 from rfl, show 2 * 1 - 2 * 0 = 2 from rfl,
    Nat.sub_self, show (2 : ℕ).factorial = 2 from rfl, show (4 : ℕ).factorial = 24 from rfl,
    higherOrderBernoulli_eval_zero_deg, higherOrderBernoulli_eval_two_deg]
  rw [bernoulli_four_local, _root_.bernoulli_two]
  have hI2 : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) := by
    have h := two_pi_I_pow_two_mul 1
    rw [Nat.mul_one] at h
    rw [h]; ring
  have hI4 : (2 * (Real.pi : ℂ) * Complex.I) ^ 4 = 16 * (Real.pi : ℂ) ^ 4 := by
    have h := two_pi_I_pow_two_mul 2
    rw [show 2 * 2 = 4 from rfl] at h
    rw [h]; ring
  rw [pow_zero, hI2, hI4]
  push_cast; ring

/-- Explicit evaluation $\mathcal{B}_6(\phi) = \frac{191\phi^6}{1890} + \frac{16\pi^2\phi^4}{45} -
\frac{8\pi^4\phi^2}{45} + \frac{64\pi^6}{945}$. -/
theorem eval_hyperbolicBernoulliPoly_two (ϕ : ℂ) :
    (hyperbolicBernoulliPoly 2).eval ϕ =
      191 * ϕ ^ 6 / 1890 + 16 * (Real.pi : ℂ) ^ 2 * ϕ ^ 4 / 45 -
        8 * (Real.pi : ℂ) ^ 4 * ϕ ^ 2 / 45 + 64 * (Real.pi : ℂ) ^ 6 / 945 := by
  rw [← asympPolyA_eq_hyperbolicBernoulliPoly, eval_asympPolyA, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.mul_zero, show 2 * 2 + 1 = 5 from rfl,
    show 2 * 2 + 2 = 6 from rfl, show 2 * 2 = 4 from rfl,
    show 2 * (2 - 1) = 2 from rfl, show 4 - 0 = 4 from rfl, show 4 - 2 = 2 from rfl,
    Nat.sub_self, show (2 : ℕ).factorial = 2 from rfl, show (4 : ℕ).factorial = 24 from rfl,
    show (6 : ℕ).factorial = 720 from rfl, higherOrderBernoulli_eval_zero_deg,
    higherOrderBernoulli_eval_two_deg, higherOrderBernoulli_eval_four_deg]
  rw [bernoulli_six_local, bernoulli_four_local, _root_.bernoulli_two]
  have hI2 : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * 1) = -(4 * (Real.pi : ℂ) ^ 2) := by
    rw [two_pi_I_pow_two_mul 1]; ring
  have hI4 : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * 2) = 16 * (Real.pi : ℂ) ^ 4 := by
    rw [two_pi_I_pow_two_mul 2]; ring
  have hI6 : (2 * (Real.pi : ℂ) * Complex.I) ^ 6 = -(64 * (Real.pi : ℂ) ^ 6) := by
    have h := two_pi_I_pow_two_mul 3
    rw [show 2 * 3 = 6 from rfl] at h
    rw [h]; ring
  rw [pow_zero, hI2, hI4, hI6]
  push_cast; ring

/-- Explicit evaluation $\mathcal{B}_8(\phi) = -\frac{2497\phi^8}{28350} -
\frac{32\pi^2\phi^6}{105} + \frac{112\pi^4\phi^4}{675} - \frac{256\pi^6\phi^2}{2835} +
\frac{128\pi^8}{4725}$. -/
theorem eval_hyperbolicBernoulliPoly_three (ϕ : ℂ) :
    (hyperbolicBernoulliPoly 3).eval ϕ =
      -(2497 * ϕ ^ 8 / 28350) - 32 * (Real.pi : ℂ) ^ 2 * ϕ ^ 6 / 105 +
        112 * (Real.pi : ℂ) ^ 4 * ϕ ^ 4 / 675 -
        256 * (Real.pi : ℂ) ^ 6 * ϕ ^ 2 / 2835 + 128 * (Real.pi : ℂ) ^ 8 / 4725 := by
  rw [← asympPolyA_eq_hyperbolicBernoulliPoly, eval_asympPolyA, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.mul_zero, show 2 * 3 + 1 = 7 from rfl,
    show 2 * 3 + 2 = 8 from rfl, show 2 * 3 = 6 from rfl, show 2 * 2 = 4 from rfl,
    show 2 * (3 - 2) = 2 from rfl, show 6 - 0 = 6 from rfl, show 6 - 2 = 4 from rfl,
    show 6 - 4 = 2 from rfl, Nat.sub_self, show (2 : ℕ).factorial = 2 from rfl,
    show (4 : ℕ).factorial = 24 from rfl, show (6 : ℕ).factorial = 720 from rfl,
    show (8 : ℕ).factorial = 40320 from rfl, higherOrderBernoulli_eval_zero_deg,
    higherOrderBernoulli_eval_two_deg, higherOrderBernoulli_eval_four_deg,
    higherOrderBernoulli_eval_six_deg]
  rw [bernoulli_eight_local, bernoulli_six_local, bernoulli_four_local, _root_.bernoulli_two]
  have hI2 : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * 1) = -(4 * (Real.pi : ℂ) ^ 2) := by
    rw [two_pi_I_pow_two_mul 1]; ring
  have hI4 : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * 2) = 16 * (Real.pi : ℂ) ^ 4 := by
    rw [two_pi_I_pow_two_mul 2]; ring
  have hI6 : (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * 3) = -(64 * (Real.pi : ℂ) ^ 6) := by
    rw [two_pi_I_pow_two_mul 3]; ring
  have hI8 : (2 * (Real.pi : ℂ) * Complex.I) ^ 8 = 256 * (Real.pi : ℂ) ^ 8 := by
    have h := two_pi_I_pow_two_mul 4
    rw [show 2 * 4 = 8 from rfl] at h
    rw [h]; ring
  rw [pow_zero, hI2, hI4, hI6, hI8]
  push_cast; ring

/-- Explicit functional equation for $S_2(\phi)$ on $\mathrm{Re}(\phi) \neq 0$:
$S_2(\phi) + \frac{\phi^2}{4\pi^2} S_2\left(\frac{4\pi^2}{\phi}\right) =
\frac{\phi^2}{6} + \frac{2\pi^2}{3} - 2\sigma\phi$. -/
theorem hyperbolicSeries_zero_functional_eq {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    hyperbolicSeries 0 ϕ + ϕ ^ 2 / (4 * (Real.pi : ℂ) ^ 2) *
        hyperbolicSeries 0 (4 * (Real.pi : ℂ) ^ 2 / ϕ) =
      ϕ ^ 2 / 6 + 2 * (Real.pi : ℂ) ^ 2 / 3 - 2 * (reSign ϕ : ℂ) * ϕ := by
  have h := hyperbolicSeries_functional_relation_printed_of_le_one (m := 0) (by omega) hϕ
  rw [Finset.sum_range_one, eval_hyperbolicTransitionPoly_zero_zero,
    eval_hyperbolicBernoulliPoly_zero] at h
  linear_combination h

/-- Right-half-plane ($0 < \mathrm{Re}(\phi)$) functional equation for $S_2(\phi)$:
$S_2(\phi) + \frac{\phi^2}{4\pi^2} S_2\left(\frac{4\pi^2}{\phi}\right) =
\frac{\phi^2}{6} + \frac{2\pi^2}{3} - 2\phi$. -/
theorem hyperbolicSeries_zero_functional_eq_pos {ϕ : ℂ} (hϕ : 0 < ϕ.re) :
    hyperbolicSeries 0 ϕ + ϕ ^ 2 / (4 * (Real.pi : ℂ) ^ 2) *
        hyperbolicSeries 0 (4 * (Real.pi : ℂ) ^ 2 / ϕ) =
      ϕ ^ 2 / 6 + 2 * (Real.pi : ℂ) ^ 2 / 3 - 2 * ϕ := by
  have h := hyperbolicSeries_zero_functional_eq hϕ.ne'
  rwa [reSign_of_re_pos hϕ, Complex.ofReal_one, mul_one] at h

/-- Explicit functional equation for $S_4(\phi)$ on $\mathrm{Re}(\phi) \neq 0$:
$S_4(\phi) - \frac{\phi^4}{16\pi^4} S_4\left(\frac{4\pi^2}{\phi}\right) -
\left(\frac{\phi^4}{6\pi^2} + \frac{2\phi^2}{3}\right) S_2\left(\frac{4\pi^2}{\phi}\right) =
-\frac{11\phi^4}{90} - \frac{4\pi^2\phi^2}{9} + \frac{8\pi^4}{45} +
\frac{4\sigma\phi^3}{3}$. -/
theorem hyperbolicSeries_one_functional_eq {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    hyperbolicSeries 1 ϕ -
        ϕ ^ 4 / (16 * (Real.pi : ℂ) ^ 4) * hyperbolicSeries 1 (4 * (Real.pi : ℂ) ^ 2 / ϕ) -
        (ϕ ^ 4 / (6 * (Real.pi : ℂ) ^ 2) + 2 * ϕ ^ 2 / 3) *
          hyperbolicSeries 0 (4 * (Real.pi : ℂ) ^ 2 / ϕ) =
      -(11 * ϕ ^ 4 / 90) - 4 * (Real.pi : ℂ) ^ 2 * ϕ ^ 2 / 9 + 8 * (Real.pi : ℂ) ^ 4 / 45 +
        4 * (reSign ϕ : ℂ) * ϕ ^ 3 / 3 := by
  have h := hyperbolicSeries_functional_relation_printed_of_le_one (m := 1) le_rfl hϕ
  rw [Finset.sum_range_succ, Finset.sum_range_one, eval_hyperbolicTransitionPoly_one_zero,
    eval_hyperbolicTransitionPoly_one_one, eval_hyperbolicBernoulliPoly_one] at h
  linear_combination h

/-- Right-half-plane ($0 < \mathrm{Re}(\phi)$) functional equation for $S_4(\phi)$:
$S_4(\phi) - \frac{\phi^4}{16\pi^4} S_4\left(\frac{4\pi^2}{\phi}\right) -
\left(\frac{\phi^4}{6\pi^2} + \frac{2\phi^2}{3}\right) S_2\left(\frac{4\pi^2}{\phi}\right) =
-\frac{11\phi^4}{90} - \frac{4\pi^2\phi^2}{9} + \frac{8\pi^4}{45} + \frac{4\phi^3}{3}$. -/
theorem hyperbolicSeries_one_functional_eq_pos {ϕ : ℂ} (hϕ : 0 < ϕ.re) :
    hyperbolicSeries 1 ϕ -
        ϕ ^ 4 / (16 * (Real.pi : ℂ) ^ 4) * hyperbolicSeries 1 (4 * (Real.pi : ℂ) ^ 2 / ϕ) -
        (ϕ ^ 4 / (6 * (Real.pi : ℂ) ^ 2) + 2 * ϕ ^ 2 / 3) *
          hyperbolicSeries 0 (4 * (Real.pi : ℂ) ^ 2 / ϕ) =
      -(11 * ϕ ^ 4 / 90) - 4 * (Real.pi : ℂ) ^ 2 * ϕ ^ 2 / 9 + 8 * (Real.pi : ℂ) ^ 4 / 45 +
        4 * ϕ ^ 3 / 3 := by
  have h := hyperbolicSeries_one_functional_eq hϕ.ne'
  rwa [reSign_of_re_pos hϕ, Complex.ofReal_one, mul_one] at h

/-- Non-degenerate complex intended-domain witness at $m = 2$, $\phi = 1 + i$: verifies
$\mathrm{Re}(\phi) \neq 0$, $\mathrm{Im}(\phi) \neq 0$, $\deg \mathcal{S}_0^{(2)} = 6$, and the
repaired functional relation for $S_6(1 + i)$. -/
theorem exists_nondegenerate_hyperbolic_functional_witness :
    ∃ ϕ : ℂ, ϕ.re ≠ 0 ∧ ϕ.im ≠ 0 ∧
      (hyperbolicTransitionPoly 2 0).natDegree = 6 ∧
      hyperbolicSeries 2 ϕ -
          ∑ k ∈ Finset.range 3,
            (hyperbolicTransitionPoly 2 k).eval ϕ *
              hyperbolicSeries k (4 * (Real.pi : ℂ) ^ 2 / ϕ) =
        (hyperbolicBernoulliPoly 2).eval ϕ +
          (-1 : ℂ) ^ 3 *
            (((2 : ℂ) ^ 5 * ((Nat.factorial 2 : ℂ) ^ 2)) / ((Nat.factorial 5 : ℂ))) *
            (reSign ϕ : ℂ) * ϕ ^ 5 := by
  refine ⟨1 + Complex.I, by simp, by simp, ?_, ?_⟩
  · simp
  · simpa only [show 2 + 1 = 3 by rfl, show 2 * 2 + 1 = 5 by rfl, Nat.cast_ofNat] using
      hyperbolicSeries_functional_relation 2 (ϕ := 1 + Complex.I) (by simp)

end Papers.arxiv_2102_08676
