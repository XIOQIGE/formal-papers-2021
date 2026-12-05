module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashi Chourasiya, Md Kashif Jamal,
   Bibekananda Maji, "A new Ramanujan-type identity for $L(2k+1,\chi_1)$", arXiv:2112.09322,
   https://arxiv.org/abs/2112.09322, DOI: https://doi.org/10.1007/s11139-022-00661-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.Ramanujan
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

import PaperLib.NumberTheory.LSeries.Dilate
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Preliminaries, Character-Twisted Lambert Series, and Zeta-L Functional Identities

This module develops the arithmetic sequences, character-twisted divisor sums, upper-half-plane
Lambert generating series, principal Dirichlet $L$-function evaluations, and Mellin/Dirichlet
series identities underlying the formalization of Chourasiya, Jamal, and Maji
(`arXiv:2112.09322`) under standard Lean axioms:

* the prime weight sequence `ramanujanCoeffA p n` ($a_n = 1$ when $\gcd(n, p) = 1$ and
  $a_n = 1 - p$ when $\gcd(n, p) = p$), its divisibility and coprime-factor invariance at primes,
  its $p = 2$ alternating sign evaluation $(-1)^{n - 1}$, and archimedean norm bounds;
* the character-twisted complex divisor sum `charDivisorSigma χ w n`
  ($\sigma_{w, \chi}(n) = \sum_{d \mid n} \chi(d)\,d^w$) and its negative-exponent quotient forms;
* the classical divisor Lambert series `divisorLambertF w z` ($F_w(z)$) and the character-weighted
  Grosswald series `grosswaldCharSeries p w z` ($\mathfrak{F}_{w, \chi_1}(z)$) on $\mathrm{Im}(z) >
  0$, their Lambert resummation, imaginary-axis specialization at $z = i x / \pi$, three-term
  decomposition in $F_w(z)$, $F_w(p z)$, and $F_w(p^2 z)$, and $p = 2$ Fermi-Dirac specialization;
* explicit Euler-factor and negative-odd-integer Bernoulli formulas for the principal Dirichlet
  $L$-function modulo a prime $p$;
* the shifted Gamma-zeta functional relation and the Dirichlet-series factorization of
  $\sum_{n=1}^\infty a_n \sigma_{-(2k+1), \chi_1}(n) n^{-s}$ on $\mathrm{Re}(s) > \max(1, -2k)$.

## Main declarations

In `namespace Papers.arxiv_2112_09322`:
* `ramanujanCoeffA`, `ramanujanCoeffA_prime`, `ramanujanCoeffA_prime_mul_of_coprime`,
  `ramanujanCoeffA_two_of_ne_zero`, `norm_ramanujanCoeffA_le`: prime weight sequence $a_n$.
* `charDivisorSigma`, `charDivisorSigma_neg_eq_sum_div`,
  `charDivisorSigma_neg_intCast_eq_sum_zpow`: character-twisted divisor power sum
  $\sigma_{w, \chi}(n)$.
* `divisorLambertF`, `grosswaldCharSeries`, `summable_divisorLambertF`,
  `summable_grosswaldCharSeries`, `divisorLambertF_eq_tsum_div_exp`,
  `divisorLambertF_imag_eq_tsum_div_exp`, `grosswaldCharSeries_eq_linear_comb`,
  `grosswaldCharSeries_two_imag_eq`: upper-half-plane Lambert series, three-term prime
  decomposition, and $p = 2$ Fermi-Dirac reduction.
* `LFunction_trivChar_prime_eq`, `LFunction_trivChar_prime_neg_odd`: principal $L$-function
  modulo $p$ away from $s = 1$ and at negative odd integers $-(2k + 1)$.
* `gamma_mul_zeta_mul_zeta_shift`, `summable_ramanujanCoeffA_div_cpow`,
  `tsum_ramanujanCoeffA_div_cpow_eq`: shifted Gamma-zeta functional equation and Dirichlet-series
  evaluation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09322`):
* Section 1, p. 3 (`F_k(z)`): `divisorLambertF`, `summable_divisorLambertF`,
  `divisorLambertF_eq_tsum_div_exp`, `divisorLambertF_imag_eq_tsum_div_exp`.
* Section 2, Eq. (2.6): `ramanujanCoeffA`, `ramanujanCoeffA_of_coprime`,
  `ramanujanCoeffA_of_gcd_eq`, `ramanujanCoeffA_prime`, `ramanujanCoeffA_prime_sub`,
  `ramanujanCoeffA_prime_mul_of_coprime`, `ramanujanCoeffA_two_of_ne_zero`,
  `norm_ramanujanCoeffA_le`.
* Section 2.1, Eq. (2.13): `charDivisorSigma`, `grosswaldCharSeries`,
  `summable_grosswaldCharSeries`, `grosswaldCharSeries_imag_eq_tsum_exp`,
  `grosswaldCharSeries_eq_linear_comb`, `grosswaldCharSeries_two_imag_eq`.
* Section 3, Lemma 3.1 (`\label{Use of functional equation}`, Eq. (3.4) `\label{lem_feq}`):
  `gamma_mul_zeta_mul_zeta_shift`.
* Section 3, Lemma 3.2 (`\label{lem_zeta_l_sum}`, Eq. (3.5)) and Section 4 principal character
  identities: `LFunction_trivChar_prime_eq`, `LFunction_trivChar_prime_neg_odd`,
  `summable_ramanujanCoeffA_div_cpow`, `tsum_ramanujanCoeffA_div_cpow_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_09322

open Finset Filter
open scoped Topology LSeries.notation

/-! ### Section 1: Prime weight sequence $a_n$ -/

/-- The arithmetic weight $a_n$ associated with a modulus $p$: equal to $1$ when $\gcd(n, p) = 1$,
$1 - p$ when $\gcd(n, p) = p$ (and $\gcd(n, p) \ne 1$), and $0$ otherwise. -/
def ramanujanCoeffA (p n : ℕ) : ℤ :=
  if Nat.gcd n p = 1 then 1 else if Nat.gcd n p = p then 1 - (p : ℤ) else 0

/-- Definitional unfolding of `ramanujanCoeffA`. -/
theorem ramanujanCoeffA_def (p n : ℕ) :
    ramanujanCoeffA p n =
      if Nat.gcd n p = 1 then 1 else if Nat.gcd n p = p then 1 - (p : ℤ) else 0 := rfl

/-- When $n$ and $p$ are coprime, $a_n = 1$. -/
@[grind =]
theorem ramanujanCoeffA_of_coprime {p n : ℕ} (h : Nat.Coprime n p) :
    ramanujanCoeffA p n = 1 := by simp [ramanujanCoeffA, h.gcd_eq_one]

/-- When $p \ne 1$ and $\gcd(n, p) = p$, $a_n = 1 - p$. -/
@[simp, grind =]
theorem ramanujanCoeffA_of_gcd_eq {p n : ℕ} (hp : p ≠ 1) (h : Nat.gcd n p = p) :
    ramanujanCoeffA p n = 1 - (p : ℤ) := by simp [ramanujanCoeffA, h, hp]

/-- For a prime $p$, $a_n$ equals $1 - p$ if $p \mid n$ and $1$ otherwise. -/
theorem ramanujanCoeffA_prime {p n : ℕ} (hp : p.Prime) :
    ramanujanCoeffA p n = if p ∣ n then 1 - (p : ℤ) else 1 := by
  by_cases hpn : p ∣ n
  · simp [hpn, ramanujanCoeffA_of_gcd_eq hp.ne_one (Nat.gcd_eq_right hpn)]
  · simp [hpn, ramanujanCoeffA_of_coprime (hp.coprime_iff_not_dvd.mpr hpn).symm]

/-- Additive indicator form $a_n = 1 - p \cdot \mathbf{1}_{p \mid n}$ for prime $p$. -/
theorem ramanujanCoeffA_prime_sub {p n : ℕ} (hp : p.Prime) :
    ramanujanCoeffA p n = 1 - if p ∣ n then (p : ℤ) else 0 := by
  rw [ramanujanCoeffA_prime hp]; split_ifs <;> ring

/-- Multiplying $r$ by a factor $d$ coprime to a prime $p$ leaves $a_r$ unchanged. -/
theorem ramanujanCoeffA_prime_mul_of_coprime {p d r : ℕ} (hp : p.Prime) (hd : Nat.Coprime d p) :
    ramanujanCoeffA p (d * r) = ramanujanCoeffA p r := by
  rw [ramanujanCoeffA_prime hp, ramanujanCoeffA_prime hp]
  simp [show p ∣ d * r ↔ p ∣ r from ⟨hd.symm.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h d⟩]

/-- At $p = 2$, $a_n = (-1)^{n - 1}$ for every nonzero natural number $n$. -/
theorem ramanujanCoeffA_two_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ramanujanCoeffA 2 n = (-1 : ℤ) ^ (n - 1) := by
  rw [ramanujanCoeffA_prime Nat.prime_two]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : 2 ∣ m + m := ⟨m, by omega⟩
    have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
    simp [h2, hodd.neg_one_pow]
  · simp [show ¬ 2 ∣ 2 * m + 1 by omega]

/-- For every modulus $p \ge 1$ and $n \in \mathbb{N}$, $\lvert a_n \rvert \le p$ in
$\mathbb{C}$. -/
theorem norm_ramanujanCoeffA_le {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    ‖(ramanujanCoeffA p n : ℂ)‖ ≤ p := by
  rw [ramanujanCoeffA]
  split_ifs
  · simpa using (Nat.one_le_cast.mpr hp : (1 : ℝ) ≤ p)
  · rw [Complex.norm_intCast, Int.cast_sub, Int.cast_one, Int.cast_natCast, abs_sub_comm,
      abs_of_nonneg (by have : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; linarith)]
    linarith
  · simp

/-- Unconditional archimedean bound $\lvert a_n \rvert \le p + 1$ for all $p, n \in \mathbb{N}$. -/
theorem norm_ramanujanCoeffA_le_add_one (p n : ℕ) :
    ‖(ramanujanCoeffA p n : ℂ)‖ ≤ p + 1 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [ramanujanCoeffA]; split_ifs <;> simp
  · exact (norm_ramanujanCoeffA_le (Nat.one_le_iff_ne_zero.mpr hp0) n).trans (by linarith)

/-! ### Section 2: Character-twisted divisor power sum $\sigma_{w, \chi}(n)$ -/

/-- Character-twisted complex divisor power sum
$\sigma_{w, \chi}(n) = \sum_{d \mid n} \chi(d)\,d^w$. -/
noncomputable def charDivisorSigma {N : ℕ} (χ : DirichletCharacter ℂ N) (w : ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, χ d * (d : ℂ) ^ w

/-- Function-level definition of `charDivisorSigma`. -/
theorem charDivisorSigma_def {N : ℕ} (χ : DirichletCharacter ℂ N) (w : ℂ) :
    charDivisorSigma χ w = fun (n : ℕ) ↦ ∑ d ∈ n.divisors, χ d * (d : ℂ) ^ w := rfl

/-- Pointwise evaluation of `charDivisorSigma χ w n`. -/
@[grind =]
theorem charDivisorSigma_apply {N : ℕ} (χ : DirichletCharacter ℂ N) (w : ℂ) (n : ℕ) :
    charDivisorSigma χ w n = ∑ d ∈ n.divisors, χ d * (d : ℂ) ^ w := rfl

/-- Evaluating `charDivisorSigma` at $n = 0$ yields $0$. -/
@[simp, grind =]
theorem charDivisorSigma_zero {N : ℕ} (χ : DirichletCharacter ℂ N) (w : ℂ) :
    charDivisorSigma χ w 0 = 0 := by simp [charDivisorSigma]

/-- Evaluating `charDivisorSigma` at $n = 1$ yields $1$. -/
@[simp, grind =]
theorem charDivisorSigma_one {N : ℕ} (χ : DirichletCharacter ℂ N) (w : ℂ) :
    charDivisorSigma χ w 1 = 1 := by simp [charDivisorSigma]

/-- Quotient divisor-sum representation of $\sigma_{-w, \chi}(n)$. -/
theorem charDivisorSigma_neg_eq_sum_div {N : ℕ} (χ : DirichletCharacter ℂ N) (w : ℂ) (n : ℕ) :
    charDivisorSigma χ (-w) n = ∑ d ∈ n.divisors, χ d / (d : ℂ) ^ w := by
  rw [charDivisorSigma]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Complex.cpow_neg, div_eq_mul_inv]

/-- Integer-power quotient representation of $\sigma_{-m, \chi}(n)$ for $m \in \mathbb{Z}$. -/
theorem charDivisorSigma_neg_intCast_eq_sum_zpow {N : ℕ} (χ : DirichletCharacter ℂ N) (m : ℤ)
    (n : ℕ) :
    charDivisorSigma χ (-(m : ℂ)) n = ∑ d ∈ n.divisors, χ d / (d : ℂ) ^ m := by
  rw [charDivisorSigma_neg_eq_sum_div]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [Complex.cpow_intCast]

/-! ### Section 3: Divisor Lambert series $F_w(z)$ and Grosswald series
$\mathfrak{F}_{w, \chi_1}(z)$ -/

/-- Upper-half-plane divisor Lambert series
$F_w(z) = \sum_{n=1}^\infty \sigma_{-w}(n)\,e^{2\pi i n z}$. -/
noncomputable def divisorLambertF (w z : ℂ) : ℂ :=
  ∑' n : ℕ+, ArithmeticFunction.complexSigma (-w) n *
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)

/-- Definitional unfolding of `divisorLambertF`. -/
theorem divisorLambertF_def (w z : ℂ) :
    divisorLambertF w z =
      ∑' n : ℕ+, ArithmeticFunction.complexSigma (-w) n *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := rfl

/-- Character-weighted Grosswald Lambert series
$\mathfrak{F}_{w, \chi_1}(z) = \sum_{n=1}^\infty a_n\,\sigma_{-w, \chi_1}(n)\,e^{2\pi i n z}$
associated with the principal character modulo $p$. -/
noncomputable def grosswaldCharSeries (p : ℕ) (w z : ℂ) : ℂ :=
  ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
    charDivisorSigma (1 : DirichletCharacter ℂ p) (-w) n *
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)

/-- Definitional unfolding of `grosswaldCharSeries`. -/
theorem grosswaldCharSeries_def (p : ℕ) (w z : ℂ) :
    grosswaldCharSeries p w z =
      ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
        charDivisorSigma (1 : DirichletCharacter ℂ p) (-w) n *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := rfl

private lemma exp_two_pi_I_nat_mul (m : ℕ) (z : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * z) =
      Complex.exp (2 * Real.pi * Complex.I * z) ^ m := by
  rw [← Complex.exp_nat_mul]; congr 1; ring

private lemma norm_exp_two_pi_I_lt_one {z : ℂ} (hz : 0 < z.im) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ < 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * z).re = -2 * Real.pi * z.im := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * z = ((2 * Real.pi : ℝ) : ℂ) * (Complex.I * z) by
      push_cast; ring, Complex.re_ofReal_mul, Complex.I_mul_re]
    ring
  rw [hre, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

private lemma norm_pnat_cpow_le_pow (d : ℕ+) (w : ℂ) :
    ‖((d : ℕ) : ℂ) ^ w‖ ≤ (d : ℝ) ^ (Nat.ceil |w.re|) := by
  have hd_ge : (1 : ℝ) ≤ (d : ℕ) := Nat.one_le_cast.mpr d.pos
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr d.pos)]
  exact (Real.rpow_le_rpow_of_exponent_le hd_ge
    ((le_abs_self w.re).trans (Nat.le_ceil |w.re|))).trans_eq (Real.rpow_natCast _ _)

private lemma summable_prod_cpow_norm_of_lt_one {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    Summable fun x : ℕ+ × ℕ+ ↦ (x.1 : ℝ) ^ (Nat.ceil |w.re|) * ‖q‖ ^ ((x.1 : ℕ) * (x.2 : ℕ)) := by
  have hr : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg _)]
  exact ((summable_prod_mul_pow (Nat.ceil |w.re|) hr).prod_symm).congr fun x ↦ by
    simp [mul_comm (x.2 : ℕ) (x.1 : ℕ)]

private lemma summable_and_tsum_divisors_eq_prod {f : ℕ → ℕ → ℂ}
    (hf : Summable fun x : ℕ+ × ℕ+ ↦ ‖f ((x.1 : ℕ) * (x.2 : ℕ)) x.1‖) :
    Summable (fun n : ℕ+ ↦ ∑ d ∈ (n : ℕ).divisors, f n d) ∧
      (∑' n : ℕ+, ∑ d ∈ (n : ℕ).divisors, f n d) =
        ∑' x : ℕ+ × ℕ+, f ((x.1 : ℕ) * (x.2 : ℕ)) x.1 := by
  let g : (Σ n : ℕ+, (n : ℕ).divisorsAntidiagonal) → ℂ := fun c ↦ f (c.1 : ℕ) c.2.1.1
  have hg_eq : ∀ c, g c =
      f (((sigmaAntidiagonalEquivProd c).1 : ℕ) * ((sigmaAntidiagonalEquivProd c).2 : ℕ))
        (sigmaAntidiagonalEquivProd c).1 := by
    rintro ⟨n, ⟨d, r⟩, hdr⟩
    simp only [g, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors, Equiv.coe_fn_mk,
      PNat.mk_coe, (Nat.mem_divisorsAntidiagonal.mp hdr).1]
  have hg_norm : Summable fun c ↦ ‖g c‖ := by
    rw [show (fun c ↦ ‖g c‖) = _ from funext fun c ↦ congrArg norm (hg_eq c)]
    exact sigmaAntidiagonalEquivProd.summable_iff.mpr hf
  have h_inner_eq : ∀ n : ℕ+,
      (∑ d ∈ (n : ℕ).divisors, f n d) = ∑' x : (n : ℕ).divisorsAntidiagonal, g ⟨n, x⟩ := fun n ↦ by
    rw [tsum_fintype, Finset.univ_eq_attach,
      ← Nat.sum_divisorsAntidiagonal (f := fun d _ ↦ f n d),
      ← (n : ℕ).divisorsAntidiagonal.sum_attach (fun p ↦ f n p.1)]
  have h_sum_outer : Summable fun n : ℕ+ ↦ ∑ d ∈ (n : ℕ).divisors, f n d := by
    refine Summable.of_norm <| ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp hg_norm).2
      |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [h_inner_eq n, tsum_fintype, tsum_fintype]; exact norm_sum_le _ _
  refine ⟨h_sum_outer, ?_⟩
  rw [funext h_inner_eq, ← hg_norm.of_norm.tsum_sigma, funext hg_eq]
  exact sigmaAntidiagonalEquivProd.tsum_eq (fun x : ℕ+ × ℕ+ ↦ f ((x.1 : ℕ) * (x.2 : ℕ)) x.1)

private lemma summable_prod_cpow_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    Summable fun x : ℕ+ × ℕ+ ↦ ‖((x.1 : ℕ) : ℂ) ^ w * q ^ ((x.1 : ℕ) * (x.2 : ℕ))‖ := by
  refine (summable_prod_cpow_norm_of_lt_one hq w).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_pnat_cpow_le_pow x.1 w) (by positivity)

/-- For every $w \in \mathbb{C}$ and $z$ in the upper half-plane ($\mathrm{Im}(z) > 0$), the
defining series of `divisorLambertF w z` converges unconditionally. -/
theorem summable_divisorLambertF (w : ℂ) {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ+ ↦
      ArithmeticFunction.complexSigma (-w) n *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
  have hprod : Summable fun x : ℕ+ × ℕ+ ↦
      ‖((x.1 : ℕ) : ℂ) ^ (-w) *
        Complex.exp (2 * Real.pi * Complex.I * (((x.1 : ℕ) * (x.2 : ℕ) : ℕ) : ℂ) * z)‖ :=
    (summable_prod_cpow_mul_pow (norm_exp_two_pi_I_lt_one hz) (-w)).congr fun x ↦ by
      rw [exp_two_pi_I_nat_mul]
  refine (summable_and_tsum_divisors_eq_prod
    (f := fun n d ↦ (d : ℂ) ^ (-w) * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z))
    hprod).1.congr fun n ↦ by rw [ArithmeticFunction.complexSigma_apply, Finset.sum_mul]

/-- For every $p \in \mathbb{N}$, $w \in \mathbb{C}$, and $z$ with $\mathrm{Im}(z) > 0$, the
defining series of `grosswaldCharSeries p w z` converges unconditionally. -/
theorem summable_grosswaldCharSeries (p : ℕ) (w : ℂ) {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ+ ↦
      (ramanujanCoeffA p n : ℂ) * charDivisorSigma (1 : DirichletCharacter ℂ p) (-w) n *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z) := by
  have hprod : Summable fun x : ℕ+ × ℕ+ ↦
      ‖(ramanujanCoeffA p ((x.1 : ℕ) * (x.2 : ℕ)) : ℂ) *
        ((1 : DirichletCharacter ℂ p) (x.1 : ℕ) * ((x.1 : ℕ) : ℂ) ^ (-w)) *
        Complex.exp (2 * Real.pi * Complex.I * (((x.1 : ℕ) * (x.2 : ℕ) : ℕ) : ℂ) * z)‖ := by
    refine ((summable_prod_cpow_norm_of_lt_one (norm_exp_two_pi_I_lt_one hz) (-w)).mul_left
      ((p : ℝ) + 1)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, exp_two_pi_I_nat_mul, norm_pow, mul_assoc]
    refine mul_le_mul (norm_ramanujanCoeffA_le_add_one p _) ?_ (by positivity) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using mul_le_mul (DirichletCharacter.norm_le_one _ _) (norm_pnat_cpow_le_pow x.1 (-w))
      (norm_nonneg _) zero_le_one
  refine (summable_and_tsum_divisors_eq_prod
    (f := fun n d ↦ (ramanujanCoeffA p n : ℂ) *
      ((1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (-w)) *
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z))
    hprod).1.congr fun n ↦ by rw [charDivisorSigma_apply, Finset.mul_sum, Finset.sum_mul]

/-- For $x > 0$, the point $i x / \pi$ lies in the upper half-plane $\mathrm{Im}(z) > 0$. -/
theorem im_I_mul_ofReal_div_pi {x : ℝ} (hx : 0 < x) :
    0 < (Complex.I * (x : ℂ) / Real.pi).im := by
  rw [show Complex.I * (x : ℂ) / Real.pi = ((x / Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.im_ofReal_mul, Complex.I_im, mul_one]
  exact div_pos hx Real.pi_pos

/-- Algebraic simplification $2 \pi i y (i x / \pi) = -2 y x$ in $\mathbb{C}$. -/
theorem two_pi_I_mul_I_div_pi (y x : ℂ) :
    2 * Real.pi * Complex.I * y * (Complex.I * x / Real.pi) = -2 * y * x := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc 2 * (Real.pi : ℂ) * Complex.I * y * (Complex.I * x / Real.pi)
      = 2 * y * x * (Complex.I * Complex.I) * ((Real.pi : ℂ) / Real.pi) := by ring
    _ = -2 * y * x := by rw [Complex.I_mul_I, div_self hpi]; ring

/-- At $z = i x / \pi$ ($x \in \mathbb{R}$) and $w = 2 k + 1$ ($k \in \mathbb{Z}$),
`grosswaldCharSeries p (2 * k + 1) (I * x / π)` agrees with the real-exponential series
$\sum_{n=1}^\infty a_n \bigl(\sum_{d \mid n} \chi_1(d) / d^{2k+1}\bigr) e^{-2 n x}$. -/
theorem grosswaldCharSeries_imag_eq_tsum_exp (p : ℕ) (k : ℤ) (x : ℝ) :
    grosswaldCharSeries p (2 * k + 1) (Complex.I * (x : ℂ) / Real.pi) =
      ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * k + 1)) *
        Complex.exp (-2 * (n : ℂ) * x) := by
  rw [grosswaldCharSeries_def]
  exact tsum_congr fun n ↦ by
    rw [show -(2 * (k : ℂ) + 1) = -((2 * k + 1 : ℤ) : ℂ) by push_cast; ring,
      charDivisorSigma_neg_intCast_eq_sum_zpow, two_pi_I_mul_I_div_pi]

/-- For every $p \in \mathbb{N}$, $k \in \mathbb{Z}$, and $x > 0$, the real-exponential series
$\sum_{n=1}^\infty a_n \bigl(\sum_{d \mid n} \chi_1(d) / d^{2k+1}\bigr) e^{-2 n x}$ is summable. -/
theorem summable_grosswaldCharSeries_exp (p : ℕ) (k : ℤ) {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ+ ↦
      (ramanujanCoeffA p n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * k + 1)) *
        Complex.exp (-2 * (n : ℂ) * x) :=
  (summable_grosswaldCharSeries p (2 * (k : ℂ) + 1) (im_I_mul_ofReal_div_pi hx)).congr fun n ↦ by
    rw [show -(2 * (k : ℂ) + 1) = -((2 * k + 1 : ℤ) : ℂ) by push_cast; ring,
      charDivisorSigma_neg_intCast_eq_sum_zpow, two_pi_I_mul_I_div_pi]

/-- Lambert-series resummation of $F_w(z)$ on the upper half-plane $\mathrm{Im}(z) > 0$. -/
theorem divisorLambertF_eq_tsum_div_exp (w : ℂ) {z : ℂ} (hz : 0 < z.im) :
    divisorLambertF w z =
      ∑' d : ℕ+, (d : ℂ) ^ (-w) *
        (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * z) /
          (1 - Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * z))) := by
  let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hz
  have hprod := summable_prod_cpow_mul_pow hq (-w)
  have hfub := (summable_and_tsum_divisors_eq_prod
    (f := fun n d ↦ (d : ℂ) ^ (-w) * q ^ n) hprod).2
  have hlhs : divisorLambertF w z =
      ∑' n : ℕ+, ∑ d ∈ (n : ℕ).divisors, (d : ℂ) ^ (-w) * q ^ (n : ℕ) := by
    rw [divisorLambertF_def]
    exact tsum_congr fun n ↦ by
      rw [ArithmeticFunction.complexSigma_apply, exp_two_pi_I_nat_mul, Finset.sum_mul]
  rw [hlhs, hfub, hprod.of_norm.tsum_prod]
  refine tsum_congr fun d ↦ ?_
  have hqd : ‖q ^ (d : ℕ)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq d.ne_zero
  have hinner : (∑' r : ℕ+, ((d : ℕ) : ℂ) ^ (-w) * q ^ ((d : ℕ) * (r : ℕ))) =
      ((d : ℕ) : ℂ) ^ (-w) * ∑' m : ℕ, q ^ (d : ℕ) * (q ^ (d : ℕ)) ^ m := by
    rw [tsum_mul_left, tsum_pnat_eq_tsum_succ (f := fun r ↦ q ^ ((d : ℕ) * r))]
    exact congrArg _ (tsum_congr fun m ↦ by rw [pow_mul, pow_succ'])
  rw [hinner, tsum_mul_left, tsum_geometric_of_norm_lt_one hqd, ← div_eq_mul_inv,
    exp_two_pi_I_nat_mul]

private lemma one_lt_norm_exp_two_mul (d : ℕ+) {x : ℝ} (hx : 0 < x) :
    1 < ‖Complex.exp (2 * (d : ℂ) * x)‖ := by
  rw [show 2 * ((d : ℕ) : ℂ) * (x : ℂ) = ((2 * (d : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp, Complex.ofReal_re, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos two_pos (Nat.cast_pos.mpr d.pos)) hx

/-- Summability of the Lambert series $\sum_{d=1}^\infty d^{-w} / (e^{2 d x} - 1)$ for $x > 0$. -/
theorem summable_divisorLambertF_imag_div_exp (w : ℂ) {x : ℝ} (hx : 0 < x) :
    Summable fun d : ℕ+ ↦ ((d : ℕ) : ℂ) ^ (-w) / (Complex.exp (2 * (d : ℂ) * x) - 1) := by
  let r : ℝ := Real.exp (-2 * x)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]; linarith
  have hdom := (summable_norm_pow_mul_geometric_div_one_sub (Nat.ceil |(-w).re|) hr).comp_injective
    PNat.coe_injective
  refine Summable.of_norm <| hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun d ↦ ?_
  have hrd : r ^ (d : ℕ) = (Real.exp (2 * (d : ℝ) * x))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; ring
  have hpos : 0 < Real.exp (2 * (d : ℝ) * x) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (mul_pos two_pos (Nat.cast_pos.mpr d.pos)) hx))
  have hden : ‖Complex.exp (2 * (d : ℂ) * x) - 1‖ = Real.exp (2 * (d : ℝ) * x) - 1 := by
    rw [show 2 * ((d : ℕ) : ℂ) * (x : ℂ) = ((2 * (d : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  rw [norm_div, hden, Function.comp_apply, hrd]
  calc ‖((d : ℕ) : ℂ) ^ (-w)‖ / (Real.exp (2 * (d : ℝ) * x) - 1)
      ≤ (d : ℝ) ^ (Nat.ceil |(-w).re|) / (Real.exp (2 * (d : ℝ) * x) - 1) :=
        div_le_div_of_nonneg_right (norm_pnat_cpow_le_pow d (-w)) hpos.le
    _ = (d : ℝ) ^ (Nat.ceil |(-w).re|) * (Real.exp (2 * (d : ℝ) * x))⁻¹ /
          (1 - (Real.exp (2 * (d : ℝ) * x))⁻¹) := by
        have hexp0 : Real.exp (2 * (d : ℝ) * x) ≠ 0 := (Real.exp_pos _).ne'
        have h1inv : 1 - (Real.exp (2 * (d : ℝ) * x))⁻¹ ≠ 0 :=
          sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ (by linarith)).ne'
        have hexp1 : Real.exp (2 * (d : ℝ) * x) - 1 ≠ 0 := hpos.ne'
        field_simp

/-- Imaginary-axis Lambert resummation
$F_w(i x / \pi) = \sum_{d=1}^\infty d^{-w} / (e^{2 d x} - 1)$ for $x > 0$. -/
theorem divisorLambertF_imag_eq_tsum_div_exp (w : ℂ) {x : ℝ} (hx : 0 < x) :
    divisorLambertF w (Complex.I * (x : ℂ) / Real.pi) =
      ∑' d : ℕ+, ((d : ℕ) : ℂ) ^ (-w) / (Complex.exp (2 * (d : ℂ) * x) - 1) := by
  rw [divisorLambertF_eq_tsum_div_exp w (im_I_mul_ofReal_div_pi hx)]
  refine tsum_congr fun d ↦ ?_
  rw [two_pi_I_mul_I_div_pi, show (-2 * ((d : ℕ) : ℂ) * (x : ℂ)) = -(2 * (d : ℂ) * x) by ring,
    Complex.exp_neg]
  let E : ℂ := Complex.exp (2 * (d : ℂ) * x)
  have hE0 : E ≠ 0 := Complex.exp_ne_zero _
  have hEnorm : 1 < ‖E‖ := one_lt_norm_exp_two_mul d hx
  have hE1 : E - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by rw [h, norm_one] at hEnorm; exact lt_irrefl _ hEnorm
  have hEinv : 1 - E⁻¹ ≠ 0 := sub_ne_zero.mpr fun h ↦ hE1 <| sub_eq_zero.mpr <| by
    simpa [inv_mul_cancel₀ hE0] using congrArg (· * E) h
  change ((d : ℕ) : ℂ) ^ (-w) * (E⁻¹ / (1 - E⁻¹)) = ((d : ℕ) : ℂ) ^ (-w) / (E - 1)
  field_simp

private lemma trivChar_prime_natCast {p : ℕ} (hp : p.Prime) (d : ℕ) :
    (1 : DirichletCharacter ℂ p) d = if p ∣ d then 0 else 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hpd : p ∣ d
  · simp only [hpd, ↓reduceIte]
    change (1 : DirichletCharacter ℂ p) (d : ZMod p) = 0
    rw [(ZMod.natCast_eq_zero_iff d p).mpr hpd]
    exact MulChar.map_nonunit _ not_isUnit_zero
  · simp only [hpd, ↓reduceIte]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (mt (ZMod.natCast_eq_zero_iff d p).mp hpd))

private lemma ramanujanCoeffA_mul_trivChar_prime {p : ℕ} (hp : p.Prime) (d r : ℕ) :
    (ramanujanCoeffA p (d * r) : ℂ) * (1 : DirichletCharacter ℂ p) d =
      1 - (if p ∣ d ∧ 1 ∣ r then (1 : ℂ) else 0) -
        (p : ℂ) * (if 1 ∣ d ∧ p ∣ r then (1 : ℂ) else 0) +
        (p : ℂ) * (if p ∣ d ∧ p ∣ r then (1 : ℂ) else 0) := by
  rw [trivChar_prime_natCast hp d]
  by_cases hpd : p ∣ d
  · simp [hpd]
  · rw [ramanujanCoeffA_prime_mul_of_coprime hp (hp.coprime_iff_not_dvd.mpr hpd).symm,
      ramanujanCoeffA_prime_sub hp]
    by_cases hpr : p ∣ r <;> simp [hpd, hpr]

private lemma pnat_mul_left_injective (m : ℕ+) : Function.Injective (fun u : ℕ+ ↦ m * u) :=
  fun _ _ h ↦ PNat.coe_injective (mul_right_injective₀ m.ne_zero (congrArg PNat.val h))

private lemma divisorLambertF_nat_mul_eq_tsum_prod (w : ℂ) (m : ℕ+) {z : ℂ} (hz : 0 < z.im) :
    divisorLambertF w ((m : ℂ) * z) =
      ∑' x : ℕ+ × ℕ+, ((x.1 : ℕ) : ℂ) ^ (-w) *
        Complex.exp (2 * Real.pi * Complex.I * z) ^ ((m : ℕ) * ((x.1 : ℕ) * (x.2 : ℕ))) := by
  have hmz : 0 < (((m : ℕ) : ℂ) * z).im := by
    rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]
    exact mul_pos (Nat.cast_pos.mpr m.pos) hz
  let qm : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * z))
  have hprod := summable_prod_cpow_mul_pow (norm_exp_two_pi_I_lt_one hmz) (-w)
  have hfub := (summable_and_tsum_divisors_eq_prod
    (f := fun n d ↦ (d : ℂ) ^ (-w) * qm ^ n) hprod).2
  have hlhs : divisorLambertF w ((m : ℂ) * z) =
      ∑' n : ℕ+, ∑ d ∈ (n : ℕ).divisors, (d : ℂ) ^ (-w) * qm ^ (n : ℕ) := by
    rw [divisorLambertF_def]
    exact tsum_congr fun n ↦ by
      rw [ArithmeticFunction.complexSigma_apply, exp_two_pi_I_nat_mul, Finset.sum_mul]
  rw [hlhs, hfub]
  exact tsum_congr fun x ↦ by dsimp only [qm]; rw [← mul_assoc, exp_two_pi_I_nat_mul, ← pow_mul]

private lemma tsum_prod_dvd_ind (m₁ m₂ : ℕ+) (w q : ℂ) :
    (∑' x : ℕ+ × ℕ+,
        (if (m₁ : ℕ) ∣ (x.1 : ℕ) ∧ (m₂ : ℕ) ∣ (x.2 : ℕ) then (1 : ℂ) else 0) *
          (((x.1 : ℕ) : ℂ) ^ (-w) * q ^ ((x.1 : ℕ) * (x.2 : ℕ)))) =
      ((m₁ : ℕ) : ℂ) ^ (-w) *
        ∑' u : ℕ+ × ℕ+,
          ((u.1 : ℕ) : ℂ) ^ (-w) * q ^ (((m₁ : ℕ) * (m₂ : ℕ)) * ((u.1 : ℕ) * (u.2 : ℕ))) := by
  have hinj : Function.Injective (fun u : ℕ+ × ℕ+ ↦ (m₁ * u.1, m₂ * u.2)) :=
    (pnat_mul_left_injective m₁).prodMap (pnat_mul_left_injective m₂)
  have hsupp : Function.support
      (fun x : ℕ+ × ℕ+ ↦
        (if (m₁ : ℕ) ∣ (x.1 : ℕ) ∧ (m₂ : ℕ) ∣ (x.2 : ℕ) then (1 : ℂ) else 0) *
          (((x.1 : ℕ) : ℂ) ^ (-w) * q ^ ((x.1 : ℕ) * (x.2 : ℕ)))) ⊆
      Set.range (fun u : ℕ+ × ℕ+ ↦ (m₁ * u.1, m₂ * u.2)) := by
    intro x hx
    rw [Function.mem_support] at hx
    have hd : (m₁ : ℕ) ∣ (x.1 : ℕ) ∧ (m₂ : ℕ) ∣ (x.2 : ℕ) := by
      by_contra hndvd; exact hx (by simp [hndvd])
    obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hd
    exact ⟨(⟨k1, Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk1⟩,
      ⟨k2, Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk2⟩),
      Prod.ext (PNat.coe_injective hk1.symm) (PNat.coe_injective hk2.symm)⟩
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun u ↦ ?_
  have hd : (m₁ : ℕ) ∣ ((m₁ * u.1 : ℕ+) : ℕ) ∧ (m₂ : ℕ) ∣ ((m₂ * u.2 : ℕ+) : ℕ) :=
    ⟨⟨u.1, rfl⟩, ⟨u.2, rfl⟩⟩
  dsimp only; simp only [hd, and_self, ↓reduceIte, one_mul]
  change (((m₁ : ℕ) * (u.1 : ℕ) : ℕ) : ℂ) ^ (-w) *
    q ^ (((m₁ : ℕ) * (u.1 : ℕ)) * ((m₂ : ℕ) * (u.2 : ℕ))) = _
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, mul_assoc,
    show ((m₁ : ℕ) * (u.1 : ℕ)) * ((m₂ : ℕ) * (u.2 : ℕ)) =
      ((m₁ : ℕ) * (m₂ : ℕ)) * ((u.1 : ℕ) * (u.2 : ℕ)) by ring]

/-- **Three-term decomposition of $\mathfrak{F}_{w, \chi_1}(z)$**: for any prime $p$, $w \in
\mathbb{C}$, and $z$ in the upper half-plane $\mathrm{Im}(z) > 0$,
$\mathfrak{F}_{w, \chi_1}(z) = F_w(z) - (p + p^{-w}) F_w(p z) + p^{1 - w} F_w(p^2 z)$. -/
theorem grosswaldCharSeries_eq_linear_comb {p : ℕ} [Fact p.Prime] (w : ℂ) {z : ℂ}
    (hz : 0 < z.im) :
    grosswaldCharSeries p w z =
      divisorLambertF w z -
        ((p : ℂ) + (p : ℂ) ^ (-w)) * divisorLambertF w ((p : ℂ) * z) +
        (p : ℂ) ^ (1 - w) * divisorLambertF w ((p : ℂ) ^ 2 * z) := by
  have hp : p.Prime := Fact.out
  let pp : ℕ+ := ⟨p, hp.pos⟩
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * z) with hq_def
  have hbase_norm := summable_prod_cpow_mul_pow (norm_exp_two_pi_I_lt_one hz) (-w)
  have hdom : ∀ (m₁ m₂ : ℕ+), Summable fun x : ℕ+ × ℕ+ ↦
      (if (m₁ : ℕ) ∣ (x.1 : ℕ) ∧ (m₂ : ℕ) ∣ (x.2 : ℕ) then (1 : ℂ) else 0) *
        (((x.1 : ℕ) : ℂ) ^ (-w) * q ^ ((x.1 : ℕ) * (x.2 : ℕ))) := fun m₁ m₂ ↦
    Summable.of_norm <| hbase_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (by split_ifs <;> simp)
  have hs1 := hbase_norm.of_norm
  have hs2 := hdom pp 1
  have hs3 := (hdom 1 pp).mul_left (p : ℂ)
  have hs4 := (hdom pp pp).mul_left (p : ℂ)
  have hprod : Summable fun x : ℕ+ × ℕ+ ↦
      ‖(ramanujanCoeffA p ((x.1 : ℕ) * (x.2 : ℕ)) : ℂ) *
        ((1 : DirichletCharacter ℂ p) (x.1 : ℕ) * ((x.1 : ℕ) : ℂ) ^ (-w)) *
        q ^ ((x.1 : ℕ) * (x.2 : ℕ))‖ := by
    refine (hbase_norm.mul_left ((p : ℝ) + 1)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul (norm_ramanujanCoeffA_le_add_one p _) ?_ (by positivity) (by positivity)
    rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) (DirichletCharacter.norm_le_one _ _)
  have hfub := (summable_and_tsum_divisors_eq_prod
    (f := fun n d ↦ (ramanujanCoeffA p n : ℂ) *
      ((1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (-w)) * q ^ n) hprod).2
  have hlhs1 : grosswaldCharSeries p w z =
      ∑' n : ℕ+, ∑ d ∈ (n : ℕ).divisors,
        (ramanujanCoeffA p n : ℂ) * ((1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (-w)) *
          q ^ (n : ℕ) := by
    rw [grosswaldCharSeries_def]
    exact tsum_congr fun n ↦ by
      rw [charDivisorSigma_apply, hq_def, exp_two_pi_I_nat_mul, Finset.mul_sum, Finset.sum_mul]
  have hlhs2 : (∑' x : ℕ+ × ℕ+,
      (ramanujanCoeffA p ((x.1 : ℕ) * (x.2 : ℕ)) : ℂ) *
        ((1 : DirichletCharacter ℂ p) (x.1 : ℕ) * ((x.1 : ℕ) : ℂ) ^ (-w)) *
        q ^ ((x.1 : ℕ) * (x.2 : ℕ))) =
      ∑' x : ℕ+ × ℕ+,
        ((((x.1 : ℕ) : ℂ) ^ (-w) * q ^ ((x.1 : ℕ) * (x.2 : ℕ))) -
          (if (pp : ℕ) ∣ (x.1 : ℕ) ∧ ((1 : ℕ+) : ℕ) ∣ (x.2 : ℕ) then (1 : ℂ) else 0) *
            (((x.1 : ℕ) : ℂ) ^ (-w) * q ^ ((x.1 : ℕ) * (x.2 : ℕ))) -
          (p : ℂ) * ((if ((1 : ℕ+) : ℕ) ∣ (x.1 : ℕ) ∧ (pp : ℕ) ∣ (x.2 : ℕ) then (1 : ℂ) else 0) *
            (((x.1 : ℕ) : ℂ) ^ (-w) * q ^ ((x.1 : ℕ) * (x.2 : ℕ)))) +
          (p : ℂ) * ((if (pp : ℕ) ∣ (x.1 : ℕ) ∧ (pp : ℕ) ∣ (x.2 : ℕ) then (1 : ℂ) else 0) *
            (((x.1 : ℕ) : ℂ) ^ (-w) * q ^ ((x.1 : ℕ) * (x.2 : ℕ))))) := by
    refine tsum_congr fun x ↦ ?_
    have hcoeff := ramanujanCoeffA_mul_trivChar_prime hp x.1 x.2
    calc (ramanujanCoeffA p ((x.1 : ℕ) * (x.2 : ℕ)) : ℂ) *
            ((1 : DirichletCharacter ℂ p) (x.1 : ℕ) * ((x.1 : ℕ) : ℂ) ^ (-w)) *
            q ^ ((x.1 : ℕ) * (x.2 : ℕ))
        = ((ramanujanCoeffA p ((x.1 : ℕ) * (x.2 : ℕ)) : ℂ) *
            (1 : DirichletCharacter ℂ p) (x.1 : ℕ)) *
            (((x.1 : ℕ) : ℂ) ^ (-w) * q ^ ((x.1 : ℕ) * (x.2 : ℕ))) := by ring
      _ = _ := by
        by_cases h1 : p ∣ (x.1 : ℕ) <;> by_cases h2 : p ∣ (x.2 : ℕ) <;>
          simp [pp, hcoeff, h1, h2]; ring
  have h1 : (∑' x : ℕ+ × ℕ+, ((x.1 : ℕ) : ℂ) ^ (-w) * q ^ ((x.1 : ℕ) * (x.2 : ℕ))) =
      divisorLambertF w z := by
    simpa [hq_def] using (divisorLambertF_nat_mul_eq_tsum_prod w 1 hz).symm
  have hp_lam : (∑' u : ℕ+ × ℕ+,
      ((u.1 : ℕ) : ℂ) ^ (-w) * q ^ (p * ((u.1 : ℕ) * (u.2 : ℕ)))) =
      divisorLambertF w ((p : ℂ) * z) := by
    simpa [pp, hq_def] using (divisorLambertF_nat_mul_eq_tsum_prod w pp hz).symm
  have hp2_lam : (∑' u : ℕ+ × ℕ+,
      ((u.1 : ℕ) : ℂ) ^ (-w) * q ^ ((p * p) * ((u.1 : ℕ) * (u.2 : ℕ)))) =
      divisorLambertF w ((p : ℂ) ^ 2 * z) := by
    have hpp_sq : (((pp * pp : ℕ+) : ℕ) : ℂ) * z = (p : ℂ) ^ 2 * z := by
      change ((p * p : ℕ) : ℂ) * z = (p : ℂ) ^ 2 * z; push_cast; ring
    rw [← hpp_sq, hq_def]
    exact (divisorLambertF_nat_mul_eq_tsum_prod w (pp * pp) hz).symm
  have hp_cpow : (p : ℂ) * (p : ℂ) ^ (-w) = (p : ℂ) ^ (1 - w) := by
    rw [sub_eq_add_neg, Complex.cpow_add 1 (-w) (Nat.cast_ne_zero.mpr hp.ne_zero), Complex.cpow_one]
  rw [hlhs1, hfub, hlhs2, Summable.tsum_add ((hs1.sub hs2).sub hs3) hs4,
    Summable.tsum_sub (hs1.sub hs2) hs3, Summable.tsum_sub hs1 hs2,
    tsum_mul_left, tsum_mul_left, h1,
    tsum_prod_dvd_ind pp 1 w q, tsum_prod_dvd_ind 1 pp w q, tsum_prod_dvd_ind pp pp w q]
  simp only [pp, PNat.mk_coe, PNat.one_coe, mul_one, one_mul, Nat.cast_one, Complex.one_cpow,
    hp_lam, hp2_lam]
  rw [← mul_assoc (p : ℂ), hp_cpow]; ring

private lemma summable_and_divisorLambertF_sub_two_mul_imag (w : ℂ) {y : ℝ} (hy : 0 < y) :
    Summable (fun d : ℕ+ ↦ ((d : ℕ) : ℂ) ^ (-w) / (Complex.exp (2 * (d : ℂ) * y) + 1)) ∧
      divisorLambertF w (Complex.I * (y : ℂ) / Real.pi) -
        2 * divisorLambertF w (Complex.I * ((2 * y : ℝ) : ℂ) / Real.pi) =
        ∑' d : ℕ+, ((d : ℕ) : ℂ) ^ (-w) / (Complex.exp (2 * (d : ℂ) * y) + 1) := by
  have hs1 := summable_divisorLambertF_imag_div_exp w hy
  have hs2 := summable_divisorLambertF_imag_div_exp w (mul_pos two_pos hy)
  have hpoint : ∀ d : ℕ+,
      ((d : ℕ) : ℂ) ^ (-w) / (Complex.exp (2 * (d : ℂ) * y) - 1) -
        2 * (((d : ℕ) : ℂ) ^ (-w) / (Complex.exp (2 * (d : ℂ) * ((2 * y : ℝ) : ℂ)) - 1)) =
        ((d : ℕ) : ℂ) ^ (-w) / (Complex.exp (2 * (d : ℂ) * y) + 1) := fun d ↦ by
    let E : ℂ := Complex.exp (2 * (d : ℂ) * y)
    have hE2 : Complex.exp (2 * (d : ℂ) * ((2 * y : ℝ) : ℂ)) = E ^ 2 := by
      dsimp only [E]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hEnorm : 1 < ‖E‖ := one_lt_norm_exp_two_mul d hy
    have hEm1 : E - 1 ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ by rw [h, norm_one] at hEnorm; exact lt_irrefl _ hEnorm
    have hEp1 : E + 1 ≠ 0 := fun h ↦ by
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_one] at hEnorm; exact lt_irrefl _ hEnorm
    have hEsq : E ^ 2 - 1 ≠ 0 :=
      (show E ^ 2 - 1 = (E - 1) * (E + 1) by ring) ▸ mul_ne_zero hEm1 hEp1
    rw [hE2]
    change ((d : ℕ) : ℂ) ^ (-w) / (E - 1) - 2 * (((d : ℕ) : ℂ) ^ (-w) / (E ^ 2 - 1)) =
      ((d : ℕ) : ℂ) ^ (-w) / (E + 1)
    field_simp; ring
  refine ⟨(hs1.sub (hs2.mul_left 2)).congr hpoint, ?_⟩
  rw [divisorLambertF_imag_eq_tsum_div_exp w hy,
    divisorLambertF_imag_eq_tsum_div_exp w (mul_pos two_pos hy), ← tsum_mul_left,
    ← Summable.tsum_sub hs1 (hs2.mul_left 2)]
  exact tsum_congr hpoint

/-- Summability of the odd Fermi-Dirac series
$\sum_{m=0}^\infty (2 m + 1)^{-w} / (e^{2 (2 m + 1) x} + 1)$ for $x > 0$. -/
theorem summable_fermiDirac_odd (w : ℂ) {x : ℝ} (hx : 0 < x) :
    Summable fun m : ℕ ↦
      ((2 * m + 1 : ℂ) ^ (-w)) / (Complex.exp (2 * (2 * m + 1 : ℂ) * x) + 1) := by
  have hpnat := (summable_and_divisorLambertF_sub_two_mul_imag w hx).1
  let oddPNat : ℕ → ℕ+ := fun m ↦ ⟨2 * m + 1, by omega⟩
  have hinj : Function.Injective oddPNat := fun a b h ↦
    Nat.mul_left_cancel two_pos (Nat.add_right_cancel (congrArg PNat.val h))
  refine (hpnat.comp_injective hinj).congr fun m ↦ ?_
  change ((2 * m + 1 : ℕ) : ℂ) ^ (-w) / (Complex.exp (2 * ((2 * m + 1 : ℕ) : ℂ) * x) + 1) = _
  push_cast; rfl

/-- **$p = 2$ Fermi-Dirac specialization of $\mathfrak{F}_{w, \chi_1}$**: for every $w \in
\mathbb{C}$ and real $x > 0$,
$\mathfrak{F}_{w, \chi_1}(i x / \pi) = \sum_{m=0}^\infty (2 m + 1)^{-w} / (e^{2(2m+1)x} + 1)$. -/
theorem grosswaldCharSeries_two_imag_eq (w : ℂ) {x : ℝ} (hx : 0 < x) :
    grosswaldCharSeries 2 w (Complex.I * (x : ℂ) / Real.pi) =
      ∑' m : ℕ, ((2 * m + 1 : ℂ) ^ (-w)) / (Complex.exp (2 * (2 * m + 1 : ℂ) * x) + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let z : ℂ := Complex.I * (x : ℂ) / Real.pi
  have hz : 0 < z.im := im_I_mul_ofReal_div_pi hx
  have h2z : ((2 : ℕ) : ℂ) * z = Complex.I * ((2 * x : ℝ) : ℂ) / Real.pi := by
    dsimp only [z]; push_cast; ring
  have h4z : ((2 : ℕ) : ℂ) ^ 2 * z = Complex.I * ((2 * (2 * x) : ℝ) : ℂ) / Real.pi := by
    dsimp only [z]; push_cast; ring
  have h2pow : ((2 : ℕ) : ℂ) ^ (1 - w) = 2 * ((2 : ℕ) : ℂ) ^ (-w) := by
    rw [Nat.cast_two, sub_eq_add_neg, Complex.cpow_add 1 (-w) two_ne_zero, Complex.cpow_one]
  have hcomb : grosswaldCharSeries 2 w z =
      (divisorLambertF w z - 2 * divisorLambertF w (((2 : ℕ) : ℂ) * z)) -
        ((2 : ℕ) : ℂ) ^ (-w) *
          (divisorLambertF w (((2 : ℕ) : ℂ) * z) -
            2 * divisorLambertF w (((2 : ℕ) : ℂ) ^ 2 * z)) := by
    rw [grosswaldCharSeries_eq_linear_comb w hz, h2pow]; ring
  obtain ⟨hsum1, heq1⟩ := summable_and_divisorLambertF_sub_two_mul_imag w hx
  obtain ⟨_, heq2⟩ := summable_and_divisorLambertF_sub_two_mul_imag w (mul_pos two_pos hx)
  let H : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else (n : ℂ) ^ (-w) / (Complex.exp (2 * (n : ℂ) * x) + 1)
  have hH_supp_iff : ∀ n ∉ Set.range (PNat.val : ℕ+ → ℕ), H n = 0 := fun n hn ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [H]
    · exact absurd ⟨⟨n, Nat.pos_of_ne_zero hn0⟩, rfl⟩ hn
  have hH_has := (PNat.coe_injective.hasSum_iff hH_supp_iff).mp
    (hsum1.hasSum.congr_fun fun d ↦ by simp [H, d.ne_zero])
  have hH_even : (∑' k : ℕ, H (2 * k)) =
      ((2 : ℕ) : ℂ) ^ (-w) * ∑' d : ℕ+,
        ((d : ℕ) : ℂ) ^ (-w) / (Complex.exp (2 * (d : ℂ) * ((2 * x : ℝ) : ℂ)) + 1) := by
    have hsupp2 : Function.support (fun k : ℕ ↦ H (2 * k)) ⊆ Set.range (PNat.val : ℕ+ → ℕ) :=
      fun k hk ↦ ⟨⟨k, Nat.pos_of_ne_zero fun h ↦ hk (by simp [H, h])⟩, rfl⟩
    rw [← PNat.coe_injective.tsum_eq hsupp2, ← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    dsimp only [H]; simp only [mul_ne_zero two_ne_zero d.ne_zero, ↓reduceIte]
    rw [show ((2 * (d : ℕ) : ℕ) : ℂ) ^ (-w) = ((2 : ℕ) : ℂ) ^ (-w) * ((d : ℕ) : ℂ) ^ (-w) by
      rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow],
      show 2 * ((2 * (d : ℕ) : ℕ) : ℂ) * (x : ℂ) =
        2 * ((d : ℕ) : ℂ) * ((2 * x : ℝ) : ℂ) by push_cast; ring, mul_div_assoc]
  have hH_odd : (∑' m : ℕ, H (2 * m + 1)) =
      ∑' m : ℕ, ((2 * m + 1 : ℂ) ^ (-w)) / (Complex.exp (2 * (2 * m + 1 : ℂ) * x) + 1) :=
    tsum_congr fun m ↦ by
      dsimp only [H]; simp only [show 2 * m + 1 ≠ 0 by omega, ↓reduceIte]; push_cast; rfl
  have hsplit := tsum_even_add_odd
    (hH_has.summable.comp_injective (mul_right_injective₀ two_ne_zero))
    (hH_has.summable.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega)
  change grosswaldCharSeries 2 w z = _
  rw [hcomb, h2z, h4z, heq1, heq2, ← hH_has.tsum_eq, ← hH_even, ← hH_odd, ← hsplit]; ring

/-! ### Section 4: Principal Dirichlet $L$-function identities modulo a prime -/

/-- Away from $s = 1$, the principal Dirichlet $L$-function modulo a prime $p$ satisfies
$L(s, \chi_1) = (1 - p^{-s})\,\zeta(s)$. -/
theorem LFunction_trivChar_prime_eq {p : ℕ} [Fact p.Prime] {s : ℂ} (hs : s ≠ 1) :
    (1 : DirichletCharacter ℂ p).LFunction s = (1 - (p : ℂ) ^ (-s)) * riemannZeta s := by
  rw [← DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs,
    (Fact.out : p.Prime).primeFactors, Finset.prod_singleton]

/-- At negative odd integers $-(2k + 1)$ ($k \in \mathbb{N}$), the principal Dirichlet
$L$-function modulo a prime $p$ evaluates to $(p^{2k+1} - 1)\,B_{2k+2} / (2k + 2)$. -/
theorem LFunction_trivChar_prime_neg_odd {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (1 : DirichletCharacter ℂ p).LFunction (-(2 * (k : ℂ) + 1)) =
      ((p : ℂ) ^ (2 * k + 1) - 1) * ((bernoulli (2 * k + 2) : ℂ) / (2 * (k : ℂ) + 2)) := by
  have hs : -(2 * (k : ℂ) + 1) ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero,
      Complex.one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  rw [LFunction_trivChar_prime_eq hs,
    show - -(2 * (k : ℂ) + 1) = ((2 * k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast,
    show -(2 * (k : ℂ) + 1) = -((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
    riemannZeta_neg_nat_eq_bernoulli (2 * k + 1), hodd.neg_one_pow,
    show 2 * k + 1 + 1 = 2 * k + 2 by omega,
    show (((2 * k + 1 : ℕ) : ℂ) + 1) = 2 * (k : ℂ) + 2 by push_cast; ring]
  ring

/-! ### Section 5: Shifted Gamma-zeta functional equation and Dirichlet-series factorization -/

private lemma complex_cos_add_int_mul_pi (z : ℂ) (k : ℤ) :
    Complex.cos (z + (k : ℂ) * Real.pi) = (-1 : ℂ) ^ k * Complex.cos z := by
  have hsin : Complex.sin ((k : ℂ) * Real.pi) = 0 := by
    rw [show (k : ℂ) * (Real.pi : ℂ) = ((k * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]
  have hcos : Complex.cos ((k : ℂ) * Real.pi) = (-1 : ℂ) ^ k := by
    rw [show (k : ℂ) * (Real.pi : ℂ) = ((k * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos]
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show ((m + m : ℤ) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_int_mul_two_pi, Complex.ofReal_one, ← two_mul, zpow_mul,
        show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    · rw [show ((2 * m + 1 : ℤ) : ℝ) * Real.pi = Real.pi + (m : ℝ) * (2 * Real.pi) by
          push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one,
        zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num,
        one_zpow, zpow_one, one_mul]
  rw [Complex.cos_add, hcos, hsin]; ring

/-- **Shifted Gamma-zeta functional equation**: for every $k \in \mathbb{Z}$ and non-integer
$s \in \mathbb{C} \setminus \mathbb{Z}$,
$\Gamma(s)\,\zeta(s)\,\zeta(s + 2k + 1) =
(-1)^k (2\pi)^{2s + 2k} \Gamma(-s - 2k)\,\zeta(1 - s)\,\zeta(-s - 2k)$. -/
theorem gamma_mul_zeta_mul_zeta_shift (k : ℤ) {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) :
    Complex.Gamma s * riemannZeta s * riemannZeta (s + 2 * k + 1) =
      (-1 : ℂ) ^ k * (2 * Real.pi : ℂ) ^ (2 * s + 2 * k) *
        Complex.Gamma (-s - 2 * k) * riemannZeta (1 - s) * riemannZeta (-s - 2 * k) := by
  have hs_nat : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ hs (-(n : ℤ)) (by simpa using h)
  have hs_one : s ≠ 1 := by simpa using hs 1
  have hu_nat : ∀ n : ℕ, -s - 2 * (k : ℂ) ≠ -(n : ℂ) := fun n h ↦
    hs ((n : ℤ) - 2 * k) (by push_cast; linear_combination -h)
  have hu_one : -s - 2 * (k : ℂ) ≠ 1 := fun h ↦
    hs (-2 * k - 1) (by push_cast; linear_combination -h)
  have eq1 := riemannZeta_one_sub hs_nat hs_one
  have eq2 := riemannZeta_one_sub hu_nat hu_one
  rw [show 1 - (-s - 2 * (k : ℂ)) = s + 2 * (k : ℂ) + 1 by ring,
    show -(-s - 2 * (k : ℂ)) = s + 2 * (k : ℂ) by ring] at eq2
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow_eq : (2 * (Real.pi : ℂ)) ^ (s + 2 * (k : ℂ)) =
      (2 * (Real.pi : ℂ)) ^ (2 * s + 2 * (k : ℂ)) * (2 * (Real.pi : ℂ)) ^ (-s) := by
    rw [← Complex.cpow_add _ _ h2pi_ne]; congr 1; ring
  have hcos : Complex.cos ((Real.pi : ℂ) * (-s - 2 * (k : ℂ)) / 2) =
      (-1 : ℂ) ^ k * Complex.cos ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * (-s - 2 * (k : ℂ)) / 2 =
        -(((Real.pi : ℂ) * s / 2) + (k : ℂ) * Real.pi) by ring,
      Complex.cos_neg, complex_cos_add_int_mul_pi]
  rw [eq2, eq1, hcos, hpow_eq]
  ring

private lemma ramanujanCoeffA_convolution_eq {p : ℕ} (hp : p.Prime) (k : ℤ) {n : ℕ}
    (hn : n ≠ 0) :
    (((fun d : ℕ ↦ (1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (-(2 * (k : ℂ) + 1))) ⍟
        ((1 : ℕ → ℂ) - (p : ℂ) • LSeries.dilate p (1 : ℕ → ℂ))) n) =
      (ramanujanCoeffA p n : ℂ) *
        ∑ d ∈ n.divisors, (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * k + 1) := by
  rw [congrFun (LSeries.convolution_def _ _) n,
    Nat.sum_divisorsAntidiagonal (f := fun d r ↦
      ((1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (-(2 * (k : ℂ) + 1))) *
        ((1 : ℕ → ℂ) - (p : ℂ) • LSeries.dilate p (1 : ℕ → ℂ)) r),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hr0 : n / d ≠ 0 := fun h ↦ hn (by rw [← Nat.mul_div_cancel' hdn, h, mul_zero])
  have hf_eq : ((1 : ℕ → ℂ) - (p : ℂ) • LSeries.dilate p (1 : ℕ → ℂ)) (n / d) =
      (ramanujanCoeffA p (n / d) : ℂ) := by
    rw [Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, ramanujanCoeffA_prime_sub hp,
      Int.cast_sub, Int.cast_one]
    by_cases hpr : p ∣ n / d
    · rw [LSeries.dilate_of_dvd hr0 hpr, Pi.one_apply, mul_one]; simp [hpr]
    · rw [LSeries.dilate_of_not_dvd hpr, mul_zero]; simp [hpr]
  have hzpow : (d : ℂ) ^ (-(2 * (k : ℂ) + 1)) = ((d : ℂ) ^ (2 * k + 1))⁻¹ := by
    rw [show -(2 * (k : ℂ) + 1) = -((2 * k + 1 : ℤ) : ℂ) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_intCast]
  rw [hf_eq, hzpow, div_eq_mul_inv]
  by_cases hpd : p ∣ d
  · simp [trivChar_prime_natCast hp d, hpd]
  · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have ha_eq : ramanujanCoeffA p (n / d) = ramanujanCoeffA p n := by
      conv_rhs => rw [← hmul]
      exact (ramanujanCoeffA_prime_mul_of_coprime hp hcop).symm
    rw [ha_eq]; ring

private lemma lseriesHasSum_ramanujanCoeffA_conv {p : ℕ} [Fact p.Prime] (k : ℤ) {s : ℂ}
    (hs : max 1 (-2 * (k : ℝ)) < s.re) :
    LSeriesHasSum
      ((fun d : ℕ ↦ (1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (-(2 * (k : ℂ) + 1))) ⍟
        ((1 : ℕ → ℂ) - (p : ℂ) • LSeries.dilate p (1 : ℕ → ℂ))) s
      ((1 : DirichletCharacter ℂ p).LFunction (s + 2 * k + 1) *
        riemannZeta s * (1 - (p : ℂ) ^ (1 - s))) := by
  have hp : p.Prime := Fact.out
  obtain ⟨hs1, hsk⟩ := max_lt_iff.mp hs
  have hs_shift : 1 < (s + (2 * (k : ℂ) + 1)).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.intCast_re,
      Complex.im_ofNat, Complex.intCast_im, mul_zero, sub_zero, Complex.one_re]; linarith
  let f : ℕ → ℂ := (1 : ℕ → ℂ) - (p : ℂ) • LSeries.dilate p (1 : ℕ → ℂ)
  let g : ℕ → ℂ := fun d ↦ (1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (-(2 * (k : ℂ) + 1))
  have hf : LSeriesSummable f s :=
    LSeriesSummable.sub_smul_dilate hp.ne_zero (p : ℂ) (LSeriesSummable_one_iff.mpr hs1)
  have hg : LSeriesSummable g s :=
    (TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff_dilate
      (fun d ↦ (1 : DirichletCharacter ℂ p) d) (2 * (k : ℂ) + 1) s).mpr
      (DirichletCharacter.LSeriesSummable_of_one_lt_re _ hs_shift)
  have hLf : LSeries f s = (1 - (p : ℂ) ^ (1 - s)) * riemannZeta s := by
    rw [LSeries_sub_smul_dilate hp.ne_zero (p : ℂ) (LSeriesSummable_one_iff.mpr hs1),
      LSeries_one_eq_riemannZeta hs1,
      show (p : ℂ) * (p : ℂ) ^ (-s) = (p : ℂ) ^ (1 - s) by
        rw [sub_eq_add_neg, Complex.cpow_add 1 (-s) (Nat.cast_ne_zero.mpr hp.ne_zero),
          Complex.cpow_one]]
  have hLg : LSeries g s = (1 : DirichletCharacter ℂ p).LFunction (s + 2 * k + 1) := by
    rw [TauCeti.LSeries.LSeries_mul_natCast_cpow_neg,
      ← DirichletCharacter.LFunction_eq_LSeries _ hs_shift, ← add_assoc]
  have hconv := hg.LSeriesHasSum.convolution hf.LSeriesHasSum
  rwa [hLg, hLf, show (1 : DirichletCharacter ℂ p).LFunction (s + 2 * k + 1) *
      ((1 - (p : ℂ) ^ (1 - s)) * riemannZeta s) =
      (1 : DirichletCharacter ℂ p).LFunction (s + 2 * k + 1) *
        riemannZeta s * (1 - (p : ℂ) ^ (1 - s)) by ring] at hconv

/-- For a prime $p$, integer $k \in \mathbb{Z}$, and $\mathrm{Re}(s) > \max(1, -2k)$, the
Dirichlet series $\sum_{n=1}^\infty a_n \bigl(\sum_{d \mid n} \chi_1(d) / d^{2k+1}\bigr) / n^s$ is
summable. -/
theorem summable_ramanujanCoeffA_div_cpow {p : ℕ} [Fact p.Prime] (k : ℤ) {s : ℂ}
    (hs : max 1 (-2 * (k : ℝ)) < s.re) :
    Summable fun n : ℕ+ ↦
      (ramanujanCoeffA p n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors,
          (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * k + 1)) /
        (n : ℂ) ^ s := by
  have hp : p.Prime := Fact.out
  refine ((lseriesHasSum_ramanujanCoeffA_conv (p := p) k hs).LSeriesSummable.comp_injective
    PNat.coe_injective).congr fun n ↦ ?_
  simp only [Function.comp_apply, LSeries.term_of_ne_zero n.ne_zero]
  rw [ramanujanCoeffA_convolution_eq hp k n.ne_zero]

/-- **Dirichlet-series factorization of $a_n \sigma_{-(2k+1), \chi_1}(n)$**: for a prime $p$,
$k \in \mathbb{Z}$, and $\mathrm{Re}(s) > \max(1, -2k)$,
$\sum_{n=1}^\infty a_n \bigl(\sum_{d \mid n} \chi_1(d) / d^{2k+1}\bigr) / n^s =
L(s + 2k + 1, \chi_1)\,\zeta(s)\,(1 - p^{1 - s})$. -/
theorem tsum_ramanujanCoeffA_div_cpow_eq {p : ℕ} [Fact p.Prime] (k : ℤ) {s : ℂ}
    (hs : max 1 (-2 * (k : ℝ)) < s.re) :
    (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors,
          (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * k + 1)) /
        (n : ℂ) ^ s) =
      (1 : DirichletCharacter ℂ p).LFunction (s + 2 * k + 1) *
        riemannZeta s * (1 - (p : ℂ) ^ (1 - s)) := by
  have hp : p.Prime := Fact.out
  have hhas := lseriesHasSum_ramanujanCoeffA_conv (p := p) k hs
  have hsupp : Function.support
      (LSeries.term
        ((fun d : ℕ ↦ (1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (-(2 * (k : ℂ) + 1))) ⍟
          ((1 : ℕ → ℂ) - (p : ℂ) • LSeries.dilate p (1 : ℕ → ℂ))) s) ⊆
      Set.range (PNat.val : ℕ+ → ℕ) :=
    fun n hn ↦ ⟨⟨n, Nat.pos_of_ne_zero fun h ↦ hn (by simp [h])⟩, rfl⟩
  rw [← hhas.LSeries_eq, LSeries, ← PNat.coe_injective.tsum_eq hsupp]
  exact tsum_congr fun n ↦ by
    rw [LSeries.term_of_ne_zero n.ne_zero, ramanujanCoeffA_convolution_eq hp k n.ne_zero]

end Papers.arxiv_2112_09322
