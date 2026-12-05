module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Dmitry V. Dolgy,
Hye-Kyung Kim, Hyunseok Lee, and Taekyun Kim, "A New Approach to Bell and poly-Bell
Numbers and Polynomials", arXiv:2106.14751 (v1), https://arxiv.org/abs/2106.14751v1.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2106_14751.Preliminaries

/-!
# Bell Numbers and Polynomials of the Second Kind

Formalization of Section 2 of Kim, Dolgy, Kim, Lee, and Kim (`arXiv:2106.14751v1`), introducing
the Bell numbers of the second kind $\mathrm{bel}_n$ via the compositional inverse
$\log(1 + \log(1 + t))$ of $e^{e^t - 1} - 1$ and the Bell polynomials of the second kind
$\mathrm{bel}_n(x)$, together with their exponential generating series, differential equations,
and identities with Stirling numbers of both kinds and derangement numbers.

## Main declarations

- `PowerSeries.exp_subst_exp_sub_one_sub_one`: reduced exponential generating series
  $e^{e^X - 1} - 1 = \sum_{n=1}^{\infty} \mathrm{Bel}_n \frac{X^n}{n!}$.
- `PowerSeries.subst_log_log_exp_exp_sub_one`, `PowerSeries.subst_exp_exp_sub_one_log_log`,
  `Real.log_one_add_log_one_add_exp_exp_sub_one`,
  `Real.exp_exp_sub_one_log_one_add_log_one_add`: formal and real mutual compositional inversions
  between $e^{e^t - 1} - 1$ and $\log(1 + \log(1 + t))$.
- `bellSecondNumber`, `PowerSeries.log_subst_log`, `PowerSeries.log_subst_log_eq_mk`,
  `bellSecondNumber_eq_sum_signedStirlingFirst`, `neg_one_pow_mul_bellSecondNumber`: Bell numbers
  of the second kind $\mathrm{bel}_n$, their exponential generating series, and their signed and
  unsigned Stirling expansions.
- `Polynomial.bellSecond`, `Polynomial.eval_bellSecond_one`, `PowerSeries.log_subst_C_mul_log`,
  `PowerSeries.log_subst_X_mul_log`, `PowerSeries.log_subst_C_mul_log_real`: Bell polynomials of
  the second kind $\mathrm{bel}_n(X)$ and their exponential generating series
  $\log(1 + x \log(1 + X))$.
- `PowerSeries.derivative_log_subst_C_mul_log`,
  `PowerSeries.one_add_C_mul_log_mul_one_add_X_mul_derivative`,
  `PowerSeries.derivative_log_subst_C_mul_log_eq_inv`,
  `PowerSeries.C_mul_exp_neg_div_one_add_C_mul_X`,
  `PowerSeries.neg_inv_one_sub_X_mul_exp_neg`,
  `sum_eval_bellSecond_neg_one_mul_stirlingSecond`: derivative identity, Stirling convolution
  generating series, and the derangement identity $\sum_{k=0}^{n} \mathrm{bel}_{k+1}(-1) S_2(n, k)
  = -d_n$.
- `PowerSeries.X_eq_mk_sum_sum_bellSecondNumber_mul_stirlingSecond`,
  `sum_sum_bellSecondNumber_mul_stirlingSecond`: double Stirling convolution identity
  $\sum_{j=1}^{n} \sum_{k=1}^{j} \mathrm{bel}_k S_2(j, k) S_2(n, j) = 0$ for $n \ge 2$.
- `PowerSeries.log_subst_C_mul_X_eq_mk_sum_bellSecond`, `PowerSeries.log_subst_C_mul_X`,
  `Polynomial.X_pow_eq_sum_bellSecond_mul_stirlingSecond`,
  `pow_eq_sum_eval_bellSecond_mul_stirlingSecond`,
  `one_eq_sum_bellSecondNumber_mul_stirlingSecond`: monomial expansion of $x^n$ in terms of
  $\mathrm{bel}_k(x) S_2(n, k)$ and its $x = 1$ specialization.

## Source correspondence

Source file: `main.tex` (Section 2, lines 146--250):

- Eq. (13): `PowerSeries.exp_subst_exp_sub_one_sub_one`.
- Eq. (14): `PowerSeries.subst_log_log_exp_exp_sub_one`,
  `PowerSeries.subst_exp_exp_sub_one_log_log`,
  `Real.log_one_add_log_one_add_exp_exp_sub_one`,
  `Real.exp_exp_sub_one_log_one_add_log_one_add`.
- Eq. (15): `bellSecondNumber`, `bellSecondNumber_def`, `bellSecondNumber_zero`,
  `bellSecondNumber_one`, `PowerSeries.log_subst_log`, `PowerSeries.log_subst_log_eq_mk`.
- Eq. (16): `PowerSeries.coeff_log_subst_log`,
  `bellSecondNumber_eq_sum_signedStirlingFirst`.
- Theorem 1 (`lines 171--176`): `neg_one_pow_mul_bellSecondNumber`.
- Eq. (17): `Polynomial.bellSecond`, `Polynomial.bellSecond_def`,
  `Polynomial.bellSecond_zero`, `Polynomial.bellSecond_one`, `Polynomial.eval_bellSecond`,
  `Polynomial.aeval_bellSecond`, `Polynomial.coeff_bellSecond`.
- Eqs. (18)--(19): `PowerSeries.log_subst_C_mul_log`,
  `PowerSeries.log_subst_X_mul_log`, `PowerSeries.log_subst_C_mul_log_real`,
  `Polynomial.eval_bellSecond_one`.
- Eq. (20): `PowerSeries.derivative_log_subst_C_mul_log`,
  `PowerSeries.one_add_C_mul_log_mul_one_add_X_mul_derivative`,
  `PowerSeries.isUnit_one_add_C_mul_log_mul_one_add_X`,
  `PowerSeries.derivative_log_subst_C_mul_log_eq_inv`.
- Eq. (21): `PowerSeries.isUnit_one_add_C_mul_X`,
  `PowerSeries.C_mul_exp_neg_div_one_add_C_mul_X`.
- Eq. (22): `PowerSeries.isUnit_one_sub_X`,
  `PowerSeries.neg_inv_one_sub_X_mul_exp_neg`.
- Theorem 2 (`lines 210--215`): `sum_eval_bellSecond_neg_one_mul_stirlingSecond`.
- Eq. (23): `PowerSeries.X_eq_mk_sum_sum_bellSecondNumber_mul_stirlingSecond`.
- Theorem 3 (`lines 223--228`): `sum_sum_bellSecondNumber_mul_stirlingSecond`,
  `bellSecondNumber_one`.
- Eq. (24): `PowerSeries.log_subst_C_mul_X_eq_mk_sum_bellSecond`,
  `PowerSeries.log_subst_C_mul_X_eq_mk_sum_bellSecond_real`.
- Eq. (25): `PowerSeries.log_subst_C_mul_X`, `PowerSeries.log_subst_C_mul_X_real`.
- Theorem 4 (`lines 240--249`): `Polynomial.X_pow_eq_sum_bellSecond_mul_stirlingSecond`,
  `pow_eq_sum_eval_bellSecond_mul_stirlingSecond`,
  `one_eq_sum_bellSecondNumber_mul_stirlingSecond`.

## Formalization notes

None.
-/

@[expose] public section

open Finset
open scoped Polynomial PowerSeries

namespace Papers.arxiv_2106_14751

/-! ### Reduced Bell exponential generating series and compositional inversion -/

namespace PowerSeries
open _root_.PowerSeries

private lemma subst_one_eq {R : Type*} [CommRing R] {g : R⟦X⟧} (hg : HasSubst g) :
    (1 : R⟦X⟧).subst g = 1 := by
  rw [← coe_substAlgHom hg]
  exact map_one _

/-- Reduced exponential generating series
$e^{e^X - 1} - 1 = \sum_{n=1}^{\infty} \mathrm{Bel}_n \frac{X^n}{n!}$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem exp_subst_exp_sub_one_sub_one :
    (exp ℝ).subst (exp ℝ - 1) - 1 =
      mk fun n ↦ if n = 0 then 0 else (Nat.bell n : ℝ) / (n.factorial : ℝ) := by
  ext n
  rw [map_sub, exp_subst_exp_sub_one, coeff_mk, coeff_one, coeff_mk]
  split_ifs with hn
  · subst hn; simp
  · simp

section FormalInversion

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private lemma constantCoeff_exp_subst_exp_sub_one_sub_one :
    constantCoeff ((exp A).subst (exp A - 1) - 1) = 0 := by
  have h0 : constantCoeff (exp A - 1) = 0 := by simp
  rw [map_sub, map_one, constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero h0,
    constantCoeff_exp, map_one, sub_self]

private lemma hasSubst_exp_subst_exp_sub_one_sub_one :
    HasSubst ((exp A).subst (exp A - 1) - 1) :=
  HasSubst.of_constantCoeff_zero' constantCoeff_exp_subst_exp_sub_one_sub_one

private lemma constantCoeff_log_subst_log :
    constantCoeff ((log A).subst (log A)) = 0 := by
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero constantCoeff_log,
    constantCoeff_log, map_zero]

private lemma hasSubst_log_subst_log :
    HasSubst ((log A).subst (log A)) :=
  HasSubst.of_constantCoeff_zero' constantCoeff_log_subst_log

private lemma subst_exp_sub_one_log :
    (exp A - 1).subst (log A) = X := by
  rw [subst_sub HasSubst.log, subst_exp_log A, subst_one_eq HasSubst.log, add_sub_cancel_left]

/-- Formal left compositional inverse identity
$\log(1 + \log(1 + (e^{e^X - 1} - 1))) = X$ in $A\llbracket X \rrbracket$ over any commutative
$\mathbb{Q}$-algebra $A$. -/
theorem subst_log_log_exp_exp_sub_one :
    PowerSeries.subst ((exp A).subst (exp A - 1) - 1 : A⟦X⟧) ((log A).subst (log A)) = X := by
  have hE1 : HasSubst (exp A - 1) := HasSubst.exp_sub_one
  have hE2 : HasSubst ((exp A).subst (exp A - 1) - 1) := hasSubst_exp_subst_exp_sub_one_sub_one
  have hinner : ((exp A).subst (exp A - 1) - 1 : A⟦X⟧) = (exp A - 1).subst (exp A - 1) := by
    rw [subst_sub hE1, subst_one_eq hE1]
  rw [subst_comp_subst_apply HasSubst.log hE2, hinner, ← subst_comp_subst_apply hE1 hE1,
    subst_log_exp_sub_one A, subst_X hE1, subst_log_exp_sub_one A]

/-- Formal right compositional inverse identity
$e^{e^{\log(1 + \log(1 + X))} - 1} - 1 = X$ in $A\llbracket X \rrbracket$ over any commutative
$\mathbb{Q}$-algebra $A$. -/
theorem subst_exp_exp_sub_one_log_log :
    PowerSeries.subst ((log A).subst (log A) : A⟦X⟧) ((exp A).subst (exp A - 1) - 1) = X := by
  have hE1 : HasSubst (exp A - 1) := HasSubst.exp_sub_one
  have hLL : HasSubst ((log A).subst (log A)) := hasSubst_log_subst_log
  have houter : ((exp A).subst (exp A - 1) - 1 : A⟦X⟧) = (exp A - 1).subst (exp A - 1) := by
    rw [subst_sub hE1, subst_one_eq hE1]
  rw [houter, subst_comp_subst_apply hE1 hLL,
    ← subst_comp_subst_apply HasSubst.log HasSubst.log (exp A - 1),
    subst_exp_sub_one_log, subst_X HasSubst.log, subst_exp_sub_one_log]

end FormalInversion

end PowerSeries

namespace Real
open _root_.Real

/-- Real left compositional inverse identity
$\log(1 + \log(1 + (e^{e^t - 1} - 1))) = t$ for all $t \in \mathbb{R}$. -/
theorem log_one_add_log_one_add_exp_exp_sub_one (t : ℝ) :
    Real.log (1 + Real.log (1 + (Real.exp (Real.exp t - 1) - 1))) = t := by
  rw [add_sub_cancel, Real.log_exp, add_sub_cancel, Real.log_exp]

/-- Real right compositional inverse identity
$e^{e^{\log(1 + \log(1 + t))} - 1} - 1 = t$ on its natural domain $t > e^{-1} - 1$. -/
theorem exp_exp_sub_one_log_one_add_log_one_add {t : ℝ} (ht : Real.exp (-1) - 1 < t) :
    Real.exp (Real.exp (Real.log (1 + Real.log (1 + t))) - 1) - 1 = t := by
  have ht1_gt : Real.exp (-1) < 1 + t := by linarith
  have ht1_pos : 0 < 1 + t := (Real.exp_pos (-1)).trans ht1_gt
  have hlog_gt : -1 < Real.log (1 + t) := by
    have h := Real.log_lt_log (Real.exp_pos (-1)) ht1_gt
    rwa [Real.log_exp] at h
  have ht2_pos : 0 < 1 + Real.log (1 + t) := by linarith
  rw [Real.exp_log ht2_pos, add_sub_cancel_left, Real.exp_log ht1_pos, add_sub_cancel_left]

end Real

/-! ### Bell numbers of the second kind and Theorem 1 -/

/-- The $n$-th Bell number of the second kind $\mathrm{bel}_n \in \mathbb{R}$, defined as the
$n$-th exponential generating coefficient $n!\, [X^n] \log(1 + \log(1 + X))$. -/
noncomputable def bellSecondNumber (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n ((PowerSeries.log ℝ).subst (PowerSeries.log ℝ))

/-- Unfolding identity for `bellSecondNumber`. -/
theorem bellSecondNumber_def (n : ℕ) :
    bellSecondNumber n =
      (n.factorial : ℝ) * PowerSeries.coeff n ((PowerSeries.log ℝ).subst (PowerSeries.log ℝ)) :=
  rfl

@[simp, grind =] theorem bellSecondNumber_zero : bellSecondNumber 0 = 0 := by
  rw [bellSecondNumber_def, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_log_subst_log, mul_zero]

@[simp, grind =] theorem bellSecondNumber_one : bellSecondNumber 1 = 1 := by
  rw [bellSecondNumber_def, Nat.factorial_one, Nat.cast_one, one_mul,
    PowerSeries.coeff_subst_eq_sum_Icc (PowerSeries.log ℝ) (PowerSeries.log ℝ)
      PowerSeries.constantCoeff_log le_rfl,
    Finset.Icc_self, Finset.sum_singleton, pow_one, PowerSeries.coeff_one_log, mul_one]

namespace PowerSeries
open _root_.PowerSeries

/-- Exponential generating series
$\log(1 + \log(1 + X)) = \sum_{n=0}^{\infty} \mathrm{bel}_n \frac{X^n}{n!}$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem log_subst_log :
    (log ℝ).subst (log ℝ) = mk fun n ↦ bellSecondNumber n / (n.factorial : ℝ) := by
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_mk, bellSecondNumber_def, mul_div_cancel_left₀ _ hn]

private lemma map_subst_of_constantCoeff_zero {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (F G : R⟦X⟧) (hG : constantCoeff G = 0) :
    map f (F.subst G) = (map f F).subst (map f G) := by
  have hG' : constantCoeff (map f G) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hG,
      map_zero]
  ext n
  rw [coeff_map, coeff_subst_eq_sum_range F hG n, coeff_subst_eq_sum_range _ hG' n, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [smul_eq_mul, smul_eq_mul, map_mul, coeff_map, ← map_pow, coeff_map]

/-- Exponential generating series
$\log(1 + \log(1 + X)) = \sum_{n=0}^{\infty} \mathrm{bel}_n \frac{X^n}{n!}$ in
$A\llbracket X \rrbracket$ over any commutative $\mathbb{R}$-algebra $A$. -/
theorem log_subst_log_eq_mk (A : Type*) [CommRing A] [Algebra ℚ A] [Algebra ℝ A] :
    (log A).subst (log A) =
      mk fun n ↦ algebraMap ℝ A (bellSecondNumber n / (n.factorial : ℝ)) := by
  have hmap := congrArg (map (algebraMap ℝ A)) log_subst_log
  rw [map_subst_of_constantCoeff_zero (algebraMap ℝ A) _ _ constantCoeff_log, map_log] at hmap
  refine hmap.trans (ext fun n ↦ ?_)
  rw [coeff_map, coeff_mk, coeff_mk]

/-- Positive-degree logarithmic expansion
$[X^n] \log(1 + \log(1 + X)) = \sum_{k=1}^{n} \frac{(-1)^{k-1}}{k} [X^n] (\log(1 + X))^k$ in
$A\llbracket X \rrbracket$ for $n \ge 1$. -/
theorem coeff_log_subst_log {A : Type*} [CommRing A] [Algebra ℚ A] {n : ℕ} (hn : 1 ≤ n) :
    coeff n ((log A).subst (log A)) =
      ∑ k ∈ Finset.Icc 1 n,
        algebraMap ℚ A ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * coeff n ((log A) ^ k) := by
  rw [coeff_subst_eq_sum_Icc (log A) (log A) constantCoeff_log hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : k ≠ 0 := by omega
  have hpow : (-1 : ℚ) ^ (k + 1) = (-1 : ℚ) ^ (k - 1) := by
    rw [show k + 1 = k - 1 + 2 by omega, pow_add]; norm_num
  rw [coeff_log, ite_eq_right hk0, hpow]

end PowerSeries

private lemma neg_one_pow_div_mul_factorial {k : ℕ} (hk : 1 ≤ k) :
    (-1 : ℝ) ^ (k - 1) / (k : ℝ) * (k.factorial : ℝ) =
      (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 m, Nat.add_sub_cancel, Nat.factorial_succ]
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [hm1]

/-- Explicit expansion of `bellSecondNumber n` for $n \ge 1$ in terms of signed Stirling numbers of
the first kind: $\mathrm{bel}_n = \sum_{k=1}^{n} (-1)^{k-1} (k - 1)!\, s(n, k)$. -/
theorem bellSecondNumber_eq_sum_signedStirlingFirst {n : ℕ} (hn : 1 ≤ n) :
    bellSecondNumber n =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * (Nat.signedStirlingFirst n k : ℝ) := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [bellSecondNumber_def, PowerSeries.coeff_log_subst_log hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingFirstPow, smul_eq_mul]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast,
    Rat.cast_intCast]
  calc
    (n.factorial : ℝ) * ((-1 : ℝ) ^ (k - 1) / (k : ℝ) *
        ((k.factorial : ℝ) * ((Nat.signedStirlingFirst n k : ℝ) / (n.factorial : ℝ))))
        = ((-1 : ℝ) ^ (k - 1) / (k : ℝ) * (k.factorial : ℝ)) *
            ((n.factorial : ℝ) * ((Nat.signedStirlingFirst n k : ℝ) / (n.factorial : ℝ))) := by
          ring
    _ = (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * (Nat.signedStirlingFirst n k : ℝ) := by
          rw [neg_one_pow_div_mul_factorial hk1, mul_div_cancel₀ _ hfac]

/-- Unsigned Stirling formula $(-1)^{n-1} \mathrm{bel}_n = \sum_{k=1}^{n} (k - 1)!
\genfrac{[}{]}{0pt}{}{n}{k}$ for all $n \ge 1$. -/
theorem neg_one_pow_mul_bellSecondNumber {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ (n - 1) * bellSecondNumber n =
      ∑ k ∈ Finset.Icc 1 n, ((k - 1).factorial : ℝ) * (Nat.stirlingFirst n k : ℝ) := by
  rw [bellSecondNumber_eq_sum_signedStirlingFirst hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  rw [Nat.signedStirlingFirst_def]
  push_cast
  have hsign : (-1 : ℝ) ^ (n - 1) * ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (n - k)) = 1 := by
    rw [← pow_add, ← pow_add, show n - 1 + (k - 1 + (n - k)) = 2 * (n - 1) by omega, pow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ (n - 1) * ((-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) *
        ((-1 : ℝ) ^ (n - k) * (Nat.stirlingFirst n k : ℝ)))
        = ((-1 : ℝ) ^ (n - 1) * ((-1 : ℝ) ^ (k - 1) * (-1 : ℝ) ^ (n - k))) *
            (((k - 1).factorial : ℝ) * (Nat.stirlingFirst n k : ℝ)) := by ring
    _ = ((k - 1).factorial : ℝ) * (Nat.stirlingFirst n k : ℝ) := by rw [hsign, one_mul]

/-! ### Bell polynomials of the second kind and exponential generating series -/

namespace Polynomial
open _root_.Polynomial

/-- The $n$-th Bell polynomial of the second kind
$\mathrm{bel}_n(X) = \sum_{k=1}^{n} (-1)^{k-1} (k - 1)!\, s(n, k) X^k \in \mathbb{R}[X]$, with
$\mathrm{bel}_0(X) = 0$. -/
noncomputable def bellSecond (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.Icc 1 n,
    C ((-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * (Nat.signedStirlingFirst n k : ℝ)) * X ^ k

/-- Unfolding identity for `Polynomial.bellSecond`. -/
theorem bellSecond_def (n : ℕ) :
    bellSecond n = ∑ k ∈ Finset.Icc 1 n,
      C ((-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * (Nat.signedStirlingFirst n k : ℝ)) *
        X ^ k :=
  rfl

@[simp, grind =] theorem bellSecond_zero : bellSecond 0 = 0 := by simp [bellSecond_def]

@[simp, grind =] theorem bellSecond_one : bellSecond 1 = X := by simp [bellSecond_def]

/-- Evaluation of `Polynomial.bellSecond n` at $x \in \mathbb{R}$ as
$\sum_{k=1}^{n} (-1)^{k-1} (k - 1)!\, s(n, k) x^k$. -/
@[grind =] theorem eval_bellSecond (n : ℕ) (x : ℝ) :
    (bellSecond n).eval x = ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * (Nat.signedStirlingFirst n k : ℝ) * x ^ k := by
  simp [bellSecond_def, eval_finsetSum]

@[simp] theorem aeval_bellSecond {A : Type*} [CommRing A] [Algebra ℝ A] (x : A) (n : ℕ) :
    aeval x (bellSecond n) = ∑ k ∈ Finset.Icc 1 n,
      (-1 : A) ^ (k - 1) * ((k - 1).factorial : A) * (Nat.signedStirlingFirst n k : A) * x ^ k := by
  simp [bellSecond_def, map_sum]

/-- Coefficient formula for `Polynomial.bellSecond n` at degree $k$. -/
@[simp, grind =] theorem coeff_bellSecond (n k : ℕ) :
    (bellSecond n).coeff k = if k = 0 then 0 else
      (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) * (Nat.signedStirlingFirst n k : ℝ) := by
  rw [bellSecond_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_Icc]
  split_ifs with hk h0
  · omega
  · rfl
  · rfl
  · rw [Nat.signedStirlingFirst_eq_zero_of_lt (by omega : n < k)]; simp

/-- Evaluating `Polynomial.bellSecond n` at $1$ recovers `bellSecondNumber n` for all $n \in
\mathbb{N}$. -/
@[simp, grind =] theorem eval_bellSecond_one (n : ℕ) :
    (bellSecond n).eval 1 = bellSecondNumber n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [eval_bellSecond, bellSecondNumber_eq_sum_signedStirlingFirst (Nat.le_add_left 1 m)]
    simp

end Polynomial

namespace PowerSeries
open _root_.PowerSeries

/-- Exponential generating series
$\log(1 + x \log(1 + X)) = \sum_{n=0}^{\infty} \mathrm{bel}_n(x) \frac{X^n}{n!}$ in
$A\llbracket X \rrbracket$ over any commutative $\mathbb{R}$-algebra $A$. -/
theorem log_subst_C_mul_log {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] (x : A) :
    (log A).subst (C x * log A) =
      mk fun n ↦ ((n.factorial : ℝ)⁻¹ : ℝ) • Polynomial.aeval x (Polynomial.bellSecond n) := by
  have hG0 : constantCoeff (C x * log A) = 0 := by simp
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero hG0, constantCoeff_log, map_zero, coeff_mk,
      Polynomial.bellSecond_zero, map_zero, smul_zero]
  | succ m =>
    have hn1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hfac : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    rw [coeff_subst_eq_sum_Icc (log A) (C x * log A) hG0 hn1, coeff_mk,
      Polynomial.aeval_bellSecond, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := by omega
    have hpow : (-1 : ℚ) ^ (k + 1) = (-1 : ℚ) ^ (k - 1) := by
      rw [show k + 1 = k - 1 + 2 by omega, pow_add]; norm_num
    rw [mul_pow, ← map_pow, coeff_C_mul, log_pow_eq_factorial_smul_stirlingFirstPow, coeff_smul,
      coeff_stirlingFirstPow, coeff_log, ite_eq_right hk0, hpow, smul_eq_mul]
    have hrat : ∀ q : ℚ, algebraMap ℚ A q = algebraMap ℝ A (algebraMap ℚ ℝ q) := fun q ↦
      (RingHom.map_rat_algebraMap (algebraMap ℝ A) q).symm
    rw [hrat, hrat, ← map_natCast (algebraMap ℝ A) k.factorial, Algebra.smul_def]
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_natCast, Rat.cast_intCast]
    have hcoeff :
        ((-1 : ℝ) ^ (k - 1) / (k : ℝ)) *
          ((k.factorial : ℝ) * ((Nat.signedStirlingFirst (m + 1) k : ℝ) /
            ((m + 1).factorial : ℝ))) =
          (((m + 1).factorial : ℝ)⁻¹) *
            ((-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) *
              (Nat.signedStirlingFirst (m + 1) k : ℝ)) := by
      calc
        ((-1 : ℝ) ^ (k - 1) / (k : ℝ)) *
            ((k.factorial : ℝ) * ((Nat.signedStirlingFirst (m + 1) k : ℝ) /
              ((m + 1).factorial : ℝ)))
            = ((-1 : ℝ) ^ (k - 1) / (k : ℝ) * (k.factorial : ℝ)) *
                ((Nat.signedStirlingFirst (m + 1) k : ℝ) / ((m + 1).factorial : ℝ)) := by ring
        _ = (((m + 1).factorial : ℝ)⁻¹) *
              ((-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) *
                (Nat.signedStirlingFirst (m + 1) k : ℝ)) := by
              rw [neg_one_pow_div_mul_factorial hk1, div_eq_inv_mul]; ring
    have hcast :
        algebraMap ℝ A ((-1 : ℝ) ^ (k - 1) / (k : ℝ)) *
          (x ^ k * (algebraMap ℝ A (k.factorial : ℝ) *
            algebraMap ℝ A ((Nat.signedStirlingFirst (m + 1) k : ℝ) /
              ((m + 1).factorial : ℝ)))) =
          algebraMap ℝ A (((-1 : ℝ) ^ (k - 1) / (k : ℝ)) *
            ((k.factorial : ℝ) * ((Nat.signedStirlingFirst (m + 1) k : ℝ) /
              ((m + 1).factorial : ℝ)))) * x ^ k := by
      simp only [map_mul]; ring
    rw [hcast, hcoeff, map_mul, mul_assoc]
    congr 1
    simp [map_mul]

/-- Universal polynomial exponential generating series
$\log(1 + X \log(1 + T)) = \sum_{n=0}^{\infty} \mathrm{bel}_n(X) \frac{T^n}{n!}$ in
$\mathbb{R}[X]\llbracket X \rrbracket$. -/
theorem log_subst_X_mul_log :
    (log ℝ[X]).subst (C Polynomial.X * log ℝ[X]) =
      mk fun n ↦ ((n.factorial : ℝ)⁻¹ : ℝ) • Polynomial.bellSecond n := by
  simpa [Polynomial.aeval_X_left_apply] using log_subst_C_mul_log (Polynomial.X : ℝ[X])

/-- Real exponential generating series
$\log(1 + x \log(1 + X)) = \sum_{n=0}^{\infty} \mathrm{bel}_n(x) \frac{X^n}{n!}$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem log_subst_C_mul_log_real (x : ℝ) :
    (log ℝ).subst (C x * log ℝ) =
      mk fun n ↦ (Polynomial.bellSecond n).eval x / (n.factorial : ℝ) := by
  refine (log_subst_C_mul_log x).trans (ext fun n ↦ ?_)
  rw [coeff_mk, coeff_mk, Polynomial.aeval_bellSecond, ← Polynomial.eval_bellSecond, smul_eq_mul,
    div_eq_inv_mul]

/-! ### Derivative identity, Stirling--Bell convolution, and derangements (Theorem 2) -/

/-- Derivative generating series
$\frac{\mathrm{d}}{\mathrm{d}X} \log(1 + x \log(1 + X)) = \sum_{n=0}^{\infty}
\mathrm{bel}_{n+1}(x) \frac{X^n}{n!}$ in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem derivative_log_subst_C_mul_log (x : ℝ) :
    d⁄dX ((log ℝ).subst (C x * log ℝ)) =
      mk fun n ↦ (Polynomial.bellSecond (n + 1)).eval x / (n.factorial : ℝ) := by
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [log_subst_C_mul_log_real, coeff_derivative, coeff_mk, coeff_mk, Nat.factorial_succ]
  push_cast
  field_simp [hn, hn1]

/-- Cleared-denominator differential identity
$(1 + x \log(1 + X))(1 + X)\, \frac{\mathrm{d}}{\mathrm{d}X} \log(1 + x \log(1 + X)) = x$ in
$A\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra $A$. -/
theorem one_add_C_mul_log_mul_one_add_X_mul_derivative {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : A) :
    (1 + C x * log A) * (1 + X) * d⁄dX ((log A).subst (C x * log A)) = C x := by
  have hsub : HasSubst (C x * log A) := HasSubst.log.mul_right
  have hlog_inv : (d⁄dX (log A)).subst (C x * log A) * (1 + C x * log A) = 1 := by
    have h := congrArg (subst (C x * log A : A⟦X⟧)) (derivative_log_mul_one_add_X (A := A))
    rwa [subst_mul hsub, subst_add hsub, subst_one_eq hsub, subst_X hsub] at h
  rw [derivative_subst hsub, Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]
  calc
    (1 + C x * log A) * (1 + X) * ((d⁄dX (log A)).subst (C x * log A) * (C x * d⁄dX (log A)))
        = ((d⁄dX (log A)).subst (C x * log A) * (1 + C x * log A)) * C x *
            (d⁄dX (log A) * (1 + X)) := by ring
    _ = C x := by rw [hlog_inv, derivative_log_mul_one_add_X, one_mul, mul_one]

/-- For every $x \in \mathbb{R}$, $(1 + x \log(1 + X))(1 + X)$ is a unit in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem isUnit_one_add_C_mul_log_mul_one_add_X (x : ℝ) :
    IsUnit ((1 + C x * log ℝ) * (1 + X)) := by
  rw [isUnit_iff_constantCoeff]
  simp

/-- Unit-inverse derivative formula
$\frac{\mathrm{d}}{\mathrm{d}X} \log(1 + x \log(1 + X)) = x ((1 + x \log(1 + X))(1 + X))^{-1}$
in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem derivative_log_subst_C_mul_log_eq_inv (x : ℝ) :
    d⁄dX ((log ℝ).subst (C x * log ℝ)) = C x * ((1 + C x * log ℝ) * (1 + X))⁻¹ := by
  have hc : constantCoeff ((1 + C x * log ℝ) * (1 + X)) ≠ 0 := by simp
  rw [eq_mul_inv_iff_mul_eq hc, mul_comm]
  exact one_add_C_mul_log_mul_one_add_X_mul_derivative x

/-- For every $x \in \mathbb{R}$, $1 + x X$ is a unit in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem isUnit_one_add_C_mul_X (x : ℝ) : IsUnit (1 + C x * X : ℝ⟦X⟧) := by
  rw [isUnit_iff_constantCoeff]
  simp

/-- The series $1 - X$ is a unit in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem isUnit_one_sub_X : IsUnit (1 - X : ℝ⟦X⟧) := by
  rw [isUnit_iff_constantCoeff]
  simp

private lemma exp_mul_exp_subst_neg_X :
    (exp ℝ) * (exp ℝ).subst (-X) = 1 := by
  have hneg : (-X : ℝ⟦X⟧) = (-1 : ℝ) • X := by simp
  have h1 : exp ℝ * rescale (-1 : ℝ) (exp ℝ) = 1 := by
    have h := exp_mul_exp_eq_exp_add (1 : ℝ) (-1 : ℝ)
    simpa [add_neg_cancel] using h
  rwa [hneg, ← rescale_eq_subst]

/-- Exponential generating series
$\frac{x}{1 + x X} e^{-X} = \sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} \mathrm{bel}_{k+1}(x)
S_2(n, k)\right) \frac{X^n}{n!}$ in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem C_mul_exp_neg_div_one_add_C_mul_X (x : ℝ) :
    (C x * (1 + C x * X)⁻¹) * (exp ℝ).subst (-X) =
      mk fun n ↦
        (∑ k ∈ Finset.range (n + 1),
          (Polynomial.bellSecond (k + 1)).eval x * (Nat.stirlingSecond n k : ℝ)) /
            (n.factorial : ℝ) := by
  let H : ℝ⟦X⟧ := d⁄dX ((log ℝ).subst (C x * log ℝ))
  have hE : HasSubst (exp ℝ - 1) := HasSubst.exp_sub_one
  have hE0 : constantCoeff (exp ℝ - 1) = 0 := by simp
  have hsub_eq : (1 + C x * X) * exp ℝ * H.subst (exp ℝ - 1) = C x := by
    have h := congrArg (subst (exp ℝ - 1 : ℝ⟦X⟧))
      (one_add_C_mul_log_mul_one_add_X_mul_derivative x)
    rw [subst_mul hE, subst_mul hE, subst_add hE, subst_mul hE, subst_add hE, subst_one_eq hE,
      subst_C, subst_log_exp_sub_one ℝ, subst_X hE, add_sub_cancel] at h
    exact h
  have hc : constantCoeff (1 + C x * X : ℝ⟦X⟧) ≠ 0 := by simp
  have hlhs : (C x * (1 + C x * X)⁻¹) * (exp ℝ).subst (-X) = H.subst (exp ℝ - 1) := by
    calc
      (C x * (1 + C x * X)⁻¹) * (exp ℝ).subst (-X)
          = (((1 + C x * X) * exp ℝ * H.subst (exp ℝ - 1)) * (1 + C x * X)⁻¹) *
              (exp ℝ).subst (-X) := by rw [hsub_eq]
      _ = ((1 + C x * X) * (1 + C x * X)⁻¹) * (exp ℝ * (exp ℝ).subst (-X)) *
            H.subst (exp ℝ - 1) := by ring
      _ = H.subst (exp ℝ - 1) := by
            rw [PowerSeries.mul_inv_cancel _ hc, exp_mul_exp_subst_neg_X, mul_one, one_mul]
  rw [hlhs]
  ext n
  rw [coeff_subst_eq_sum_range H hE0 n, coeff_mk, sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [smul_eq_mul, show H = d⁄dX ((log ℝ).subst (C x * log ℝ)) from rfl,
    derivative_log_subst_C_mul_log, coeff_mk,
    exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, coeff_smul, coeff_stirlingSecondPow,
    smul_eq_mul]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]
  field_simp [hk0]

/-- Derangement exponential generating series
$-(1 - X)^{-1} e^{-X} = -\sum_{n=0}^{\infty} d_n \frac{X^n}{n!}$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem neg_inv_one_sub_X_mul_exp_neg :
    -(1 - X : ℝ⟦X⟧)⁻¹ * (exp ℝ).subst (-X) =
      -mk fun n ↦ (numDerangements n : ℝ) / (n.factorial : ℝ) := by
  have hinv : (1 - X : ℝ⟦X⟧)⁻¹ = mk 1 := by
    symm
    exact (eq_inv_iff_mul_eq_one (by simp : constantCoeff (1 - X : ℝ⟦X⟧) ≠ 0)).mpr
      (mk_one_mul_one_sub_eq_one ℝ)
  have hneg : (-X : ℝ⟦X⟧) = (-1 : ℝ) • X := by simp
  rw [neg_mul, hinv, hneg, ← rescale_eq_subst]
  congr 1
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦
    coeff i (rescale (-1 : ℝ) (exp ℝ)) * coeff j (mk 1 : ℝ⟦X⟧), coeff_mk,
    Nat.numDerangements_eq_factorial_mul_altSum_real, mul_div_cancel_left₀ _ hn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_mk, Pi.one_apply, mul_one, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv]

end PowerSeries

/-- Evaluation of the Stirling convolution $\sum_{k=0}^{n} \mathrm{bel}_{k+1}(-1) S_2(n, k) = -d_n$
for all $n \in \mathbb{N}$ in terms of the derangement numbers `numDerangements n`. -/
theorem sum_eval_bellSecond_neg_one_mul_stirlingSecond (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (Polynomial.bellSecond (k + 1)).eval (-1) * (Nat.stirlingSecond n k : ℝ) =
        -(numDerangements n : ℝ) := by
  have h1 := PowerSeries.C_mul_exp_neg_div_one_add_C_mul_X (-1 : ℝ)
  have hsub : (PowerSeries.C (-1 : ℝ) * (1 + PowerSeries.C (-1 : ℝ) * PowerSeries.X)⁻¹) *
      (PowerSeries.exp ℝ).subst (-PowerSeries.X) =
      -(1 - PowerSeries.X : ℝ⟦X⟧)⁻¹ * (PowerSeries.exp ℝ).subst (-PowerSeries.X) := by
    have hx : (1 + PowerSeries.C (-1 : ℝ) * PowerSeries.X : ℝ⟦X⟧) = 1 - PowerSeries.X := by
      rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
    rw [hx, map_neg, map_one, neg_one_mul]
  rw [hsub, PowerSeries.neg_inv_one_sub_X_mul_exp_neg] at h1
  have hc := congrArg (PowerSeries.coeff n) h1
  rw [map_neg, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hc
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn] at hc
  linarith

/-! ### Iterated Stirling convolution of Bell numbers of the second kind (Theorem 3) -/

namespace PowerSeries
open _root_.PowerSeries

/-- Formal generating series identity
$X = \sum_{n=1}^{\infty} \left(\sum_{j=1}^{n} \sum_{k=1}^{j} \mathrm{bel}_k S_2(j, k) S_2(n, j)
\right) \frac{X^n}{n!}$ in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem X_eq_mk_sum_sum_bellSecondNumber_mul_stirlingSecond :
    (X : ℝ⟦X⟧) = mk fun n ↦
      (∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j,
        bellSecondNumber k * (Nat.stirlingSecond j k : ℝ) * (Nat.stirlingSecond n j : ℝ)) /
          (n.factorial : ℝ) := by
  let E1 : ℝ⟦X⟧ := exp ℝ - 1
  let E2 : ℝ⟦X⟧ := (exp ℝ).subst E1 - 1
  have hE1 : HasSubst E1 := HasSubst.exp_sub_one
  have hE1_0 : constantCoeff E1 = 0 := by simp [E1]
  have hE2_0 : constantCoeff E2 = 0 := constantCoeff_exp_subst_exp_sub_one_sub_one
  have hE2_eq : E2 = E1.subst E1 := by
    dsimp [E2, E1]
    rw [subst_sub hE1, subst_one_eq hE1]
  rw [← subst_log_log_exp_exp_sub_one (A := ℝ)]
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero hE2_0, constantCoeff_log_subst_log, map_zero,
      coeff_mk]
    simp
  | succ m =>
    have hn1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [show (exp ℝ).subst (exp ℝ - 1) - 1 = E2 from rfl,
      coeff_subst_eq_sum_Icc ((log ℝ).subst (log ℝ)) E2 hE2_0 hn1, coeff_mk, sum_div]
    have hstep1 :
        ∑ k ∈ Finset.Icc 1 (m + 1), coeff k ((log ℝ).subst (log ℝ)) * coeff (m + 1) (E2 ^ k) =
          ∑ k ∈ Finset.Icc 1 (m + 1), ∑ j ∈ Finset.Icc 1 (m + 1),
            bellSecondNumber k * (Nat.stirlingSecond j k : ℝ) *
              (Nat.stirlingSecond (m + 1) j : ℝ) / ((m + 1).factorial : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hpow : E2 ^ k = (E1 ^ k).subst E1 := by rw [hE2_eq, subst_pow hE1]
      rw [log_subst_log, coeff_mk, hpow, coeff_subst_eq_sum_Icc (E1 ^ k) E1 hE1_0 hn1,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      dsimp [E1]
      rw [exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
        exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, coeff_smul, coeff_smul,
        coeff_stirlingSecondPow, coeff_stirlingSecondPow, smul_eq_mul, smul_eq_mul]
      simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast]
      field_simp [hk0, hj0]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [sum_div]
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hj).2)
      fun k hk hkj ↦ ?_).symm
    have hjk : j < k := by
      simp only [Finset.mem_Icc] at hk hkj
      omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hjk]
    simp

end PowerSeries

/-- Vanishing of the iterated Stirling convolution
$\sum_{j=1}^{n} \sum_{k=1}^{j} \mathrm{bel}_k S_2(j, k) S_2(n, j) = 0$ for all $n \ge 2$. -/
theorem sum_sum_bellSecondNumber_mul_stirlingSecond {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j,
      bellSecondNumber k * (Nat.stirlingSecond j k : ℝ) * (Nat.stirlingSecond n j : ℝ) = 0 := by
  have hc := congrArg (PowerSeries.coeff n)
    PowerSeries.X_eq_mk_sum_sum_bellSecondNumber_mul_stirlingSecond
  rw [PowerSeries.coeff_X, ite_eq_right (by omega : n ≠ 1), PowerSeries.coeff_mk] at hc
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact (div_eq_zero_iff.mp hc.symm).resolve_right hfac

/-! ### Monomial inversion via Bell polynomials of the second kind (Theorem 4) -/

namespace PowerSeries
open _root_.PowerSeries

/-- Stirling convolution generating series
$\log(1 + x X) = \sum_{n=0}^{\infty} \left(\sum_{k=1}^{n} \mathrm{bel}_k(x) S_2(n, k)\right)
\frac{X^n}{n!}$ in $A\llbracket X \rrbracket$ over any commutative $\mathbb{R}$-algebra $A$. -/
theorem log_subst_C_mul_X_eq_mk_sum_bellSecond {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    (x : A) :
    (log A).subst (C x * X) = mk fun n ↦
      ((n.factorial : ℝ)⁻¹ : ℝ) •
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.aeval x (Polynomial.bellSecond k) * (Nat.stirlingSecond n k : A) := by
  have hsub1 : HasSubst (C x * log A) := HasSubst.log.mul_right
  have hE : HasSubst (exp A - 1) := HasSubst.exp_sub_one
  have hE0 : constantCoeff (exp A - 1) = 0 := by simp
  have hcomp : PowerSeries.subst (exp A - 1 : A⟦X⟧) ((log A).subst (C x * log A)) =
      (log A).subst (C x * X) := by
    rw [subst_comp_subst_apply hsub1 hE, subst_mul hE, subst_C, subst_log_exp_sub_one A]
    rfl
  rw [← hcomp]
  ext n
  cases n with
  | zero =>
    have h0 : constantCoeff ((log A).subst (C x * log A)) = 0 := by
      have hc : constantCoeff (C x * log A) = 0 := by simp
      rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hc, constantCoeff_log,
        map_zero]
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero hE0, h0, map_zero, coeff_mk]
    simp
  | succ m =>
    have hn1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [coeff_subst_eq_sum_Icc _ _ hE0 hn1, coeff_mk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hrat : ∀ q : ℚ, algebraMap ℚ A q = algebraMap ℝ A (algebraMap ℚ ℝ q) := fun q ↦
      (RingHom.map_rat_algebraMap (algebraMap ℝ A) q).symm
    rw [log_subst_C_mul_log, coeff_mk, exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
      coeff_smul, coeff_stirlingSecondPow, smul_eq_mul, hrat,
      ← map_natCast (algebraMap ℝ A) k.factorial,
      ← map_natCast (algebraMap ℝ A) (Nat.stirlingSecond (m + 1) k)]
    simp only [Algebra.smul_def, eq_ratCast, Rat.cast_div, Rat.cast_natCast]
    have hcalc :
        algebraMap ℝ A ((k.factorial : ℝ)⁻¹) * Polynomial.aeval x (Polynomial.bellSecond k) *
          (algebraMap ℝ A (k.factorial : ℝ) *
            algebraMap ℝ A ((Nat.stirlingSecond (m + 1) k : ℝ) / ((m + 1).factorial : ℝ))) =
          algebraMap ℝ A (((k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)) *
            (((m + 1).factorial : ℝ)⁻¹)) *
            (Polynomial.aeval x (Polynomial.bellSecond k) *
              algebraMap ℝ A (Nat.stirlingSecond (m + 1) k : ℝ)) := by
      rw [div_eq_mul_inv]
      simp only [map_mul]
      ring
    rw [hcalc, inv_mul_cancel₀ hk0, one_mul]

/-- Real specialization
$\log(1 + x X) = \sum_{n=0}^{\infty} \left(\sum_{k=1}^{n} \mathrm{bel}_k(x) S_2(n, k)\right)
\frac{X^n}{n!}$ in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem log_subst_C_mul_X_eq_mk_sum_bellSecond_real (x : ℝ) :
    (log ℝ).subst (C x * X) = mk fun n ↦
      (∑ k ∈ Finset.Icc 1 n,
        (Polynomial.bellSecond k).eval x * (Nat.stirlingSecond n k : ℝ)) / (n.factorial : ℝ) := by
  refine (log_subst_C_mul_X_eq_mk_sum_bellSecond x).trans (ext fun n ↦ ?_)
  rw [coeff_mk, coeff_mk, smul_eq_mul, div_eq_inv_mul]
  simp_rw [Polynomial.aeval_bellSecond, ← Polynomial.eval_bellSecond]

/-- Direct power series expansion
$\log(1 + x X) = \sum_{n=1}^{\infty} \frac{(-1)^{n-1}}{n} x^n X^n$ in
$A\llbracket X \rrbracket$ over any commutative $\mathbb{R}$-algebra $A$. -/
theorem log_subst_C_mul_X {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] (x : A) :
    (log A).subst (C x * X) =
      mk fun n ↦ if n = 0 then 0 else algebraMap ℝ A ((-1 : ℝ) ^ (n - 1) / (n : ℝ)) * x ^ n := by
  rw [← smul_eq_C_mul, ← rescale_eq_subst]
  ext n
  cases n with
  | zero => simp
  | succ m =>
    have hpow : (-1 : ℚ) ^ (m + 1 + 1) = (-1 : ℚ) ^ m := by
      rw [show m + 1 + 1 = m + 2 by omega, pow_add]; norm_num
    rw [coeff_rescale, coeff_log, ite_eq_right (Nat.succ_ne_zero m), coeff_mk,
      ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, hpow,
      ← RingHom.map_rat_algebraMap (algebraMap ℝ A)]
    simp [mul_comm]

/-- Real power series expansion
$\log(1 + x X) = \sum_{n=1}^{\infty} \frac{(-1)^{n-1}}{n} x^n X^n$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem log_subst_C_mul_X_real (x : ℝ) :
    (log ℝ).subst (C x * X) =
      mk fun n ↦ if n = 0 then 0 else (-1 : ℝ) ^ (n - 1) / (n : ℝ) * x ^ n := by
  simpa using log_subst_C_mul_X x

end PowerSeries

section
open _root_.Polynomial

/-- Polynomial monomial expansion
$X^n = \frac{(-1)^{n-1}}{(n - 1)!} \sum_{k=1}^{n} \mathrm{bel}_k(X) S_2(n, k)$ in
$\mathbb{R}[X]$ for all $n \ge 1$. -/
theorem Polynomial.X_pow_eq_sum_bellSecond_mul_stirlingSecond {n : ℕ} (hn : 1 ≤ n) :
    (X : ℝ[X]) ^ n =
      ((-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ)) •
        ∑ k ∈ Finset.Icc 1 n,
          Polynomial.bellSecond k * C (Nat.stirlingSecond n k : ℝ) := by
  have heq := (PowerSeries.log_subst_C_mul_X (Polynomial.X : ℝ[X])).symm.trans
    (PowerSeries.log_subst_C_mul_X_eq_mk_sum_bellSecond (Polynomial.X : ℝ[X]))
  have hc := congrArg (PowerSeries.coeff n) heq
  have hn0 : n ≠ 0 := by omega
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right hn0] at hc
  have hsum : ∑ k ∈ Finset.Icc 1 n,
      Polynomial.aeval (X : ℝ[X]) (Polynomial.bellSecond k) * (Nat.stirlingSecond n k : ℝ[X]) =
      ∑ k ∈ Finset.Icc 1 n, Polynomial.bellSecond k * C (Nat.stirlingSecond n k : ℝ) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.aeval_X_left_apply, C_eq_natCast]
  rw [hsum, ← Algebra.smul_def] at hc
  have hscale := congrArg (fun p : ℝ[X] ↦ ((-1 : ℝ) ^ (n - 1) * (n : ℝ)) • p) hc
  rw [smul_smul, smul_smul] at hscale
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, Nat.add_sub_cancel] at hscale ⊢
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h1 : ((-1 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) = 1 := by
    calc
      ((-1 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ))
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by ring
      _ = 1 := by rw [hsign, div_self hm1, one_mul]
  have h2 : ((-1 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ)) * (((m + 1).factorial : ℝ)⁻¹) =
      (-1 : ℝ) ^ m / (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hm1, hmfac]
  rwa [h1, one_smul, h2] at hscale

end

/-- Monomial expansion
$x^n = \frac{(-1)^{n-1}}{(n - 1)!} \sum_{k=1}^{n} \mathrm{bel}_k(x) S_2(n, k)$ for all
$x \in \mathbb{R}$ and $n \ge 1$. -/
theorem pow_eq_sum_eval_bellSecond_mul_stirlingSecond (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    x ^ n =
      (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
        ∑ k ∈ Finset.Icc 1 n,
          (Polynomial.bellSecond k).eval x * (Nat.stirlingSecond n k : ℝ) := by
  have h := congrArg (Polynomial.eval x) (Polynomial.X_pow_eq_sum_bellSecond_mul_stirlingSecond hn)
  simpa [Polynomial.eval_smul, Polynomial.eval_finsetSum, smul_eq_mul] using h

/-- Unit specialization
$1 = \frac{(-1)^{n-1}}{(n - 1)!} \sum_{k=1}^{n} \mathrm{bel}_k S_2(n, k)$ for all $n \ge 1$. -/
theorem one_eq_sum_bellSecondNumber_mul_stirlingSecond {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) =
      (-1 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) *
        ∑ k ∈ Finset.Icc 1 n, bellSecondNumber k * (Nat.stirlingSecond n k : ℝ) := by
  simpa using pow_eq_sum_eval_bellSecond_mul_stirlingSecond 1 hn

end Papers.arxiv_2106_14751
