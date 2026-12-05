module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hacène Belbachir, Yahia Djemmada, and Slimane Hadj-Brahim, "Unified Bernoulli-Euler polynomials of
Apostol type", arXiv:2102.00137 (v1), https://arxiv.org/abs/2102.00137. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_2102_00137.BasicAndGenerating

/-!
# Determinantal Monomial Representations and Generalized Raabe Formulas

This module formalizes Sections 2–4 of Belbachir, Djemmada, and Hadj-Brahim, *Unified
Bernoulli-Euler polynomials of Apostol type* (`arXiv:2102.00137v1`):
* the determinantal representation of monomials $x^n$ in terms of the $2 \times 2$
  Apostol–Bernoulli–Euler determinants `Papers.arxiv_2102_00137.apostolDet`
  ($\Delta_{n+1-k,k}(x,\lambda)$) and weights `Papers.arxiv_2102_00137.lambdaCoeff`
  ($\Lambda_{n,k}$) for $\lambda \ne -1$, together with the unnormalized binomial-sum form and the
  $\lambda = 1$ classical Bernoulli–Euler determinant identity;
* the resulting expansion of the unified Apostol–Bernoulli–Euler polynomials
  $\mathfrak{V}_n(x; \lambda; \mu)$ in terms of `Papers.arxiv_2102_00137.unifiedApostolNumber`
  and `Papers.arxiv_2102_00137.apostolDet`;
* the generalized Raabe multiplication identity for $\mathfrak{V}_n(x; 1 - \mu; \mu)$ at odd
  positive moduli $m$ and $\mu \ne 1$, alongside the classical Raabe multiplication formulas for
  `bernoulliFun` and `eulerFun`.

## Main declarations

- `Papers.arxiv_2102_00137.apostolDet_zero_zero`,
  `Papers.arxiv_2102_00137.sum_choose_mul_apostolDet`,
  `Papers.arxiv_2102_00137.pow_eq_sum_lambdaCoeff_mul_apostolDet`,
  `Papers.arxiv_2102_00137.real_pow_eq_sum_lambdaCoeff_mul_apostolDet`,
  `Papers.arxiv_2102_00137.real_pow_eq_sum_lambdaCoeff_mul_apostolDet_of_pos`: determinantal
  monomial identities over characteristic-zero fields and $\mathbb{R}$
- `Papers.arxiv_2102_00137.real_pow_eq_sum_bernoulli_euler_det`,
  `Papers.arxiv_2102_00137.real_pow_eq_sum_bernoulliFun_eulerFun`: classical $\lambda = 1$
  Bernoulli–Euler determinantal representation of $x^n$
- `Papers.arxiv_2102_00137.unifiedApostol_eval_eq_sum_lambdaCoeff_apostolDet`,
  `Papers.arxiv_2102_00137.unifiedApostolFun_eq_sum_lambdaCoeff_apostolDet`,
  `Papers.arxiv_2102_00137.unifiedApostolFun_eq_sum_lambdaCoeff_apostolDet_of_pos`:
  determinantal expansion of $\mathfrak{V}_n(x; \lambda; \mu)$
- `Papers.arxiv_2102_00137.sum_neg_one_pow_eval_unifiedApostol_raabe`,
  `Papers.arxiv_2102_00137.sum_neg_one_pow_unifiedApostolFun_raabe`,
  `Papers.arxiv_2102_00137.sum_neg_one_pow_unifiedApostolFun_raabe_of_one_le`: generalized Raabe
  multiplication formula for $\mathfrak{V}_n(x; 1 - \mu; \mu)$ at odd $m$ and $\mu \ne 1$
- `Papers.arxiv_2102_00137.sum_bernoulliFun_raabe`,
  `Papers.arxiv_2102_00137.sum_bernoulliFun_raabe_of_one_le`,
  `Papers.arxiv_2102_00137.sum_neg_one_pow_eulerFun_raabe`: Raabe multiplication formulas for
  Bernoulli and Euler polynomials

## Source correspondence

All references are to `ijpa_12_Sep_2020.tex`:
- Section 2 Theorem 1 (``,
  ``, lines 83–113):
  `Papers.arxiv_2102_00137.apostolDet_zero_zero`,
  `Papers.arxiv_2102_00137.sum_choose_mul_apostolDet`,
  `Papers.arxiv_2102_00137.pow_eq_sum_lambdaCoeff_mul_apostolDet`,
  `Papers.arxiv_2102_00137.real_pow_eq_sum_lambdaCoeff_mul_apostolDet`,
  `Papers.arxiv_2102_00137.real_pow_eq_sum_lambdaCoeff_mul_apostolDet_of_pos`
- Section 2 Corollary 1 (lines 116–124):
  `Papers.arxiv_2102_00137.real_pow_eq_sum_bernoulli_euler_det`,
  `Papers.arxiv_2102_00137.real_pow_eq_sum_bernoulliFun_eulerFun`
- Section 3 Proposition (lines 201–206):
  `Papers.arxiv_2102_00137.unifiedApostol_eval_eq_sum_lambdaCoeff_apostolDet`,
  `Papers.arxiv_2102_00137.unifiedApostolFun_eq_sum_lambdaCoeff_apostolDet`,
  `Papers.arxiv_2102_00137.unifiedApostolFun_eq_sum_lambdaCoeff_apostolDet_of_pos`
- Section 4 Theorem 3 (``, lines 209–226):
  `Papers.arxiv_2102_00137.sum_neg_one_pow_eval_unifiedApostol_raabe`,
  `Papers.arxiv_2102_00137.sum_neg_one_pow_unifiedApostolFun_raabe`,
  `Papers.arxiv_2102_00137.sum_neg_one_pow_unifiedApostolFun_raabe_of_one_le`
- Section 4 Raabe multiplication formulas (lines 227–234):
  `Papers.arxiv_2102_00137.sum_bernoulliFun_raabe`,
  `Papers.arxiv_2102_00137.sum_bernoulliFun_raabe_of_one_le`,
  `Papers.arxiv_2102_00137.sum_neg_one_pow_eulerFun_raabe`

## Formalization Notes

- Over general characteristic-zero fields, the Apostol–Euler generating series has a pole at
  $\lambda = -1$ (excluded on the paper's standing domain $\lambda \in \mathbb{R}_+^*$), so field
  statements assume $\lambda \ne -1$, and $B_{n-(k-1)}$ in Section 2 Corollary 1 is written with
  index `n + 1 - k` to avoid truncated natural subtraction at $k = 0$.
- In Section 4 (``, lines 210–213, and line 229),
  the factor $\frac{1}{m^{n-1}}$ is expressed using integer exponent `(m : ℝ) ^ (1 - (n : ℤ))` so
  that $n = 0$ evaluates to $m$ rather than $1 / m^0 = 1$ under natural subtraction (with
  `1 / (m : ℝ) ^ (n - 1)` corollaries for $1 \le n$). Moreover, setting $\mu = 2$ in the
  generalized Raabe identity gives $\lambda = 1 - \mu = -1$ (an alternating sum for
  $\mathfrak{B}_n(\cdot; -1)$) rather than the non-alternating classical Bernoulli Raabe identity
  at $\lambda = 1$; `sum_bernoulliFun_raabe` is proved directly for all $m > 0$ (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2102_00137

open Finset Polynomial

/-! ### Section 2: Determinantal Representation of Monomials -/

section DeterminantalMonomial

variable {K : Type*} [Field K] [CharZero K]

private lemma choose_eq_factorial_div {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : K) = (n.factorial : K) / ((k.factorial : K) * ((n - k).factorial : K)) := by
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hk_ne, hnk_ne]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

private lemma C_mul_exp_sub_one_ne_zero (lam : K) :
    PowerSeries.C lam * PowerSeries.exp K - 1 ≠ 0 := by
  intro hz
  by_cases hlam : lam = 1
  · subst hlam
    have h1 := congr_arg (PowerSeries.coeff 1) hz
    simp only [map_one, one_mul, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one,
      Nat.factorial_one, Nat.cast_one, div_one, one_ne_zero, ↓reduceIte, sub_zero,
      map_zero] at h1
  · have h0 := congr_arg PowerSeries.constantCoeff hz
    simp only [map_sub, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
      mul_one, map_one, map_zero, sub_eq_zero] at h0
    exact hlam h0

private lemma C_mul_exp_add_one_ne_zero {lam : K} (hlam : lam ≠ -1) :
    PowerSeries.C lam * PowerSeries.exp K + 1 ≠ 0 := by
  intro hz
  have h0 := congr_arg PowerSeries.constantCoeff hz
  simp only [map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_exp,
    mul_one, map_one, map_zero] at h0
  exact hlam (eq_neg_of_add_eq_zero_left h0)

private lemma coeff_apostolBernoulliPoly_mul_apostolEulerPoly (lam y : K) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.apostolBernoulliPoly lam y *
        PowerSeries.apostolEulerPoly lam y) =
      (m.factorial : K)⁻¹ *
        ∑ k ∈ range (m + 1),
          (m.choose k : K) * (Polynomial.apostolBernoulli lam (m - k)).eval y *
            (Polynomial.apostolEuler lam k).eval y := by
  rw [mul_comm (PowerSeries.apostolBernoulliPoly lam y), PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  simp only [PowerSeries.coeff_apostolEulerPoly, PowerSeries.coeff_apostolBernoulliPoly]
  rw [choose_eq_factorial_div (K := K) hk]
  have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk_ne : ((m - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  field_simp [hm_ne, hk_ne, hmk_ne]

private lemma apostolProduct_shift_sub {lam : K} (hlam : lam ≠ -1) (x : K) :
    PowerSeries.C (lam ^ 2) *
        (PowerSeries.apostolBernoulliPoly lam (x + 1) *
          PowerSeries.apostolEulerPoly lam (x + 1)) -
      PowerSeries.apostolBernoulliPoly lam x * PowerSeries.apostolEulerPoly lam x =
      (2 : PowerSeries K) * PowerSeries.X * PowerSeries.rescale (2 * x) (PowerSeries.exp K) := by
  set D1 : PowerSeries K := PowerSeries.C lam * PowerSeries.exp K - 1
  set D2 : PowerSeries K := PowerSeries.C lam * PowerSeries.exp K + 1
  have hD : D1 * D2 ≠ 0 := mul_ne_zero (C_mul_exp_sub_one_ne_zero lam)
    (C_mul_exp_add_one_ne_zero hlam)
  have hD_eq : D1 * D2 = PowerSeries.C (lam ^ 2) * PowerSeries.exp K ^ 2 - 1 := by
    simp only [D1, D2, sq, map_mul]
    ring
  have hT : ∀ y : K,
      (D1 * D2) * (PowerSeries.apostolBernoulliPoly lam y * PowerSeries.apostolEulerPoly lam y) =
        (2 : PowerSeries K) * PowerSeries.X * PowerSeries.rescale (2 * y) (PowerSeries.exp K) := by
    intro y
    have hB := PowerSeries.mul_apostolBernoulliPoly lam y
    have hE := PowerSeries.mul_apostolEulerPoly hlam y
    have hprod :
        (D1 * D2) * (PowerSeries.apostolBernoulliPoly lam y * PowerSeries.apostolEulerPoly lam y) =
          (D1 * PowerSeries.apostolBernoulliPoly lam y) *
            (D2 * PowerSeries.apostolEulerPoly lam y) := by ring
    have hexp2 : PowerSeries.rescale y (PowerSeries.exp K) *
        PowerSeries.rescale y (PowerSeries.exp K) =
        PowerSeries.rescale (2 * y) (PowerSeries.exp K) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add, two_mul]
    rw [hprod, hB, hE]
    calc
      (PowerSeries.X * PowerSeries.rescale y (PowerSeries.exp K)) *
          ((2 : PowerSeries K) * PowerSeries.rescale y (PowerSeries.exp K))
          = (2 : PowerSeries K) * PowerSeries.X *
              (PowerSeries.rescale y (PowerSeries.exp K) *
                PowerSeries.rescale y (PowerSeries.exp K)) := by ring
      _ = (2 : PowerSeries K) * PowerSeries.X *
            PowerSeries.rescale (2 * y) (PowerSeries.exp K) := by rw [hexp2]
  have hexp_shift : PowerSeries.rescale (2 * (x + 1)) (PowerSeries.exp K) =
      PowerSeries.rescale (2 * x) (PowerSeries.exp K) * PowerSeries.exp K ^ 2 := by
    have h2 : (2 : K) * (x + 1) = 2 * x + (1 + 1) := by ring
    rw [h2, ← PowerSeries.exp_mul_exp_eq_exp_add, ← PowerSeries.exp_mul_exp_eq_exp_add,
      PowerSeries.rescale_one, RingHom.id_apply, sq]
  apply mul_left_cancel₀ hD
  have hlhs :
      (D1 * D2) * (PowerSeries.C (lam ^ 2) *
          (PowerSeries.apostolBernoulliPoly lam (x + 1) *
            PowerSeries.apostolEulerPoly lam (x + 1)) -
        PowerSeries.apostolBernoulliPoly lam x * PowerSeries.apostolEulerPoly lam x) =
      PowerSeries.C (lam ^ 2) *
          ((D1 * D2) * (PowerSeries.apostolBernoulliPoly lam (x + 1) *
            PowerSeries.apostolEulerPoly lam (x + 1))) -
        (D1 * D2) *
          (PowerSeries.apostolBernoulliPoly lam x * PowerSeries.apostolEulerPoly lam x) := by
    ring
  rw [hlhs, hT (x + 1), hT x, hexp_shift, hD_eq]
  ring

/-- At indices $(0, 0)$, the determinant `apostolDet lam 0 0 x` vanishes identically. -/
@[grind =]
theorem apostolDet_zero_zero (lam x : K) : apostolDet lam 0 0 x = 0 := by
  rw [apostolDet_eq, Polynomial.apostolBernoulli_zero, Polynomial.eval_C, Polynomial.eval_C]
  split_ifs with hlam
  · subst hlam
    rw [Polynomial.apostolEuler_zero (by norm_num : (1 : K) ≠ -1), Polynomial.eval_C,
      Polynomial.eval_C]
    ring
  · ring

/-- Unnormalized binomial-sum form of the determinantal monomial identity over a
characteristic-zero field $K$ for $\lambda \ne -1$:
$\sum_{k=0}^{n+1} \binom{n+1}{k} \Delta_{n+1-k, k}(x, \lambda) = (n + 1) 2^{n+1} x^n$. -/
theorem sum_choose_mul_apostolDet {lam : K} (hlam : lam ≠ -1) (x : K) (n : ℕ) :
    ∑ k ∈ range (n + 2), ((n + 1).choose k : K) * apostolDet lam (n + 1 - k) k x =
      ((n + 1 : ℕ) : K) * (2 : K) ^ (n + 1) * x ^ n := by
  have hc := congr_arg (PowerSeries.coeff (n + 1)) (apostolProduct_shift_sub hlam x)
  rw [map_sub, PowerSeries.coeff_C_mul, coeff_apostolBernoulliPoly_mul_apostolEulerPoly,
    coeff_apostolBernoulliPoly_mul_apostolEulerPoly] at hc
  have hrhs : PowerSeries.coeff (n + 1)
      ((2 : PowerSeries K) * PowerSeries.X * PowerSeries.rescale (2 * x) (PowerSeries.exp K)) =
      2 * ((2 * x) ^ n * (n.factorial : K)⁻¹) := by
    rw [mul_assoc, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]
  rw [hrhs] at hc
  have hlhs : lam ^ 2 * (((n + 1).factorial : K)⁻¹ *
        ∑ k ∈ range (n + 2),
          ((n + 1).choose k : K) * (Polynomial.apostolBernoulli lam (n + 1 - k)).eval (x + 1) *
            (Polynomial.apostolEuler lam k).eval (x + 1)) -
      ((n + 1).factorial : K)⁻¹ *
        ∑ k ∈ range (n + 2),
          ((n + 1).choose k : K) * (Polynomial.apostolBernoulli lam (n + 1 - k)).eval x *
            (Polynomial.apostolEuler lam k).eval x =
      ((n + 1).factorial : K)⁻¹ *
        ∑ k ∈ range (n + 2), ((n + 1).choose k : K) * apostolDet lam (n + 1 - k) k x := by
    rw [← mul_left_comm (((n + 1).factorial : K)⁻¹), ← mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [apostolDet_eq]
    ring
  rw [hlhs] at hc
  have hfac_n : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_succ : ((n + 1).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hfac_eq : ((n + 1).factorial : K) = ((n + 1 : ℕ) : K) * (n.factorial : K) := by
    exact_mod_cast Nat.factorial_succ n
  have hmul := congr_arg (((n + 1).factorial : K) * ·) hc
  rw [mul_inv_cancel_left₀ hfac_succ] at hmul
  rw [hmul, hfac_eq, mul_pow, pow_succ' (2 : K) n]
  field_simp [hfac_n]

/-- Determinantal representation of $x^n$ over any characteristic-zero field $K$ for
$\lambda \ne -1$:
$x^n = \sum_{k=0}^{n+1} \Lambda_{n, k} \Delta_{n+1-k, k}(x, \lambda)$. -/
theorem pow_eq_sum_lambdaCoeff_mul_apostolDet {lam : K} (hlam : lam ≠ -1) (x : K) (n : ℕ) :
    x ^ n = ∑ k ∈ range (n + 2), lambdaCoeff K n k * apostolDet lam (n + 1 - k) k x := by
  have hsum : ∑ k ∈ range (n + 2), lambdaCoeff K n k * apostolDet lam (n + 1 - k) k x =
      (1 / ((2 : K) ^ (n + 1) * ((n + 1 : ℕ) : K))) *
        ∑ k ∈ range (n + 2), ((n + 1).choose k : K) * apostolDet lam (n + 1 - k) k x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lambdaCoeff_def, mul_assoc]
  rw [hsum, sum_choose_mul_apostolDet hlam x n]
  have h2 : (2 : K) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) two_ne_zero
  have hn1 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [h2, hn1]

/-- Real determinantal representation of $x^n$ for $\lambda \in \mathbb{R}$ with $\lambda \ne -1$:
$x^n = \sum_{k=0}^{n+1} \Lambda_{n, k} \Delta_{n+1-k, k}(x, \lambda)$. -/
theorem real_pow_eq_sum_lambdaCoeff_mul_apostolDet {lam : ℝ} (hlam : lam ≠ -1) (x : ℝ) (n : ℕ) :
    x ^ n = ∑ k ∈ range (n + 2), lambdaCoeff ℝ n k * apostolDet lam (n + 1 - k) k x :=
  pow_eq_sum_lambdaCoeff_mul_apostolDet hlam x n

/-- Real determinantal representation of $x^n$ on the positive parameter domain $\lambda > 0$:
$x^n = \sum_{k=0}^{n+1} \Lambda_{n, k} \Delta_{n+1-k, k}(x, \lambda)$. -/
theorem real_pow_eq_sum_lambdaCoeff_mul_apostolDet_of_pos {lam : ℝ} (hlam : 0 < lam) (x : ℝ)
    (n : ℕ) :
    x ^ n = ∑ k ∈ range (n + 2), lambdaCoeff ℝ n k * apostolDet lam (n + 1 - k) k x :=
  real_pow_eq_sum_lambdaCoeff_mul_apostolDet (by linarith) x n

/-- Classical Bernoulli–Euler $2 \times 2$ determinantal representation of $x^n$ ($\lambda = 1$):
$x^n = \frac{1}{2^{n+1}(n+1)} \sum_{k=0}^{n+1} \binom{n+1}{k}
\det \begin{pmatrix} B_{n+1-k}(x+1) & E_k(x) \\ B_{n+1-k}(x) & E_k(x+1) \end{pmatrix}$. -/
theorem real_pow_eq_sum_bernoulli_euler_det (x : ℝ) (n : ℕ) :
    x ^ n =
      (1 / ((2 : ℝ) ^ (n + 1) * ((n + 1 : ℕ) : ℝ))) *
        ∑ k ∈ range (n + 2),
          ((n + 1).choose k : ℝ) *
            (mat2x2 (bernoulliFun (n + 1 - k) (x + 1)) (eulerFun k x)
              (bernoulliFun (n + 1 - k) x) (eulerFun k (x + 1))).det := by
  rw [real_pow_eq_sum_lambdaCoeff_mul_apostolDet (lam := 1) (by norm_num) x n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lambdaCoeff_def, mul_assoc, apostolDet_def, apostolDetMatrix_def, one_mul, one_mul,
    ← apostolBernoulliFun_def, ← apostolBernoulliFun_def, apostolBernoulliFun_one,
    apostolBernoulliFun_one, ← apostolEulerFun_def, ← apostolEulerFun_def,
    apostolEulerFun_one, apostolEulerFun_one]

/-- Expanded classical Bernoulli–Euler determinantal representation of $x^n$ ($\lambda = 1$):
$x^n = \frac{1}{2^{n+1}(n+1)} \sum_{k=0}^{n+1} \binom{n+1}{k}
\bigl(B_{n+1-k}(x + 1) E_k(x + 1) - B_{n+1-k}(x) E_k(x)\bigr)$. -/
theorem real_pow_eq_sum_bernoulliFun_eulerFun (x : ℝ) (n : ℕ) :
    x ^ n =
      (1 / ((2 : ℝ) ^ (n + 1) * ((n + 1 : ℕ) : ℝ))) *
        ∑ k ∈ range (n + 2),
          ((n + 1).choose k : ℝ) *
            (bernoulliFun (n + 1 - k) (x + 1) * eulerFun k (x + 1) -
              bernoulliFun (n + 1 - k) x * eulerFun k x) := by
  rw [real_pow_eq_sum_bernoulli_euler_det x n]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [det_mat2x2]
  ring

end DeterminantalMonomial

/-! ### Section 3: Determinantal Expansion of Unified Apostol–Bernoulli–Euler Polynomials -/

section UnifiedDeterminantExpansion

/-- Representation of `unifiedApostol lam mu n` evaluated at $x \in K$ in terms of
`unifiedApostolNumber` and `apostolDet` over a characteristic-zero field $K$ for $\lambda \ne -1$:
$\mathfrak{V}_n(x; \lambda; \mu) = \sum_{k=0}^n \binom{n}{k} \mathfrak{V}_{n-k}(\lambda; \mu)
\sum_{j=0}^{k+1} \Lambda_{k, j} \Delta_{k+1-j, j}(x, \lambda)$. -/
theorem unifiedApostol_eval_eq_sum_lambdaCoeff_apostolDet {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ -1) (mu x : K) (n : ℕ) :
    (unifiedApostol lam mu n).eval x =
      ∑ k ∈ range (n + 1),
        (n.choose k : K) * unifiedApostolNumber lam mu (n - k) *
          ∑ j ∈ range (k + 2),
            lambdaCoeff K k j *
              apostolDet lam (k + 1 - j) j x := by
  rw [eval_unifiedApostol,
    ← Finset.sum_range_reflect
      (fun k ↦ (n.choose k : K) * unifiedApostolNumber lam mu k * x ^ (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, Nat.choose_symm hkle, Nat.sub_sub_self hkle,
    pow_eq_sum_lambdaCoeff_mul_apostolDet hlam x k]

/-- Real determinantal expansion of `unifiedApostolFun` for $\lambda \ne -1$:
$\mathfrak{V}_n(x; \lambda; \mu) = \sum_{k=0}^n \binom{n}{k} \mathfrak{V}_{n-k}(\lambda; \mu)
\sum_{j=0}^{k+1} \Lambda_{k, j} \Delta_{k+1-j, j}(x, \lambda)$. -/
theorem unifiedApostolFun_eq_sum_lambdaCoeff_apostolDet {lam : ℝ} (hlam : lam ≠ -1) (n : ℕ)
    (x mu : ℝ) :
    unifiedApostolFun n x lam mu =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * unifiedApostolNumber lam mu (n - k) *
          ∑ j ∈ range (k + 2),
            lambdaCoeff ℝ k j *
              apostolDet lam (k + 1 - j) j x := by
  rw [unifiedApostolFun_def]
  exact unifiedApostol_eval_eq_sum_lambdaCoeff_apostolDet hlam mu x n

/-- Real determinantal expansion of `unifiedApostolFun` on the positive parameter domain
$\lambda > 0$:
$\mathfrak{V}_n(x; \lambda; \mu) = \sum_{k=0}^n \binom{n}{k} \mathfrak{V}_{n-k}(\lambda; \mu)
\sum_{j=0}^{k+1} \Lambda_{k, j} \Delta_{k+1-j, j}(x, \lambda)$. -/
theorem unifiedApostolFun_eq_sum_lambdaCoeff_apostolDet_of_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ)
    (x mu : ℝ) :
    unifiedApostolFun n x lam mu =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * unifiedApostolNumber lam mu (n - k) *
          ∑ j ∈ range (k + 2),
            lambdaCoeff ℝ k j *
              apostolDet lam (k + 1 - j) j x :=
  unifiedApostolFun_eq_sum_lambdaCoeff_apostolDet (by linarith) n x mu

end UnifiedDeterminantExpansion

/-! ### Section 4: Generalized Raabe Multiplication Theorem and Corollaries -/

section GeneralizedRaabe

section FieldHelpers

variable {K : Type*} [Field K]

private lemma rescale_C_eq (a c : K) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_rescale, pow_zero, PowerSeries.coeff_zero_C, one_mul]
  | succ n =>
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), mul_zero]

private lemma zpow_one_sub_intCast_eq_div {a : K} (ha : a ≠ 0) (n : ℕ) :
    a ^ (1 - (n : ℤ)) = a / a ^ n := by
  rw [zpow_sub₀ ha, zpow_one, zpow_natCast]

private lemma zpow_one_sub_intCast_of_one_le {a : K} {n : ℕ} (hn : 1 ≤ n) :
    a ^ (1 - (n : ℤ)) = 1 / a ^ (n - 1) := by
  have hexp : (1 - (n : ℤ)) = -(((n - 1 : ℕ) : ℤ)) := by omega
  rw [hexp, zpow_neg, zpow_natCast, one_div]

end FieldHelpers

section CharZeroHelpers

variable {K : Type*} [Field K] [CharZero K]

private lemma rescale_natCast_exp (d : ℕ) :
    PowerSeries.rescale (d : K) (PowerSeries.exp K) = PowerSeries.exp K ^ d := by
  induction d with
  | zero =>
    ext n
    cases n with
    | zero =>
      simp only [Nat.cast_zero, PowerSeries.coeff_rescale, pow_zero, one_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_exp, map_one]
    | succ n =>
      rw [Nat.cast_zero, PowerSeries.coeff_rescale, zero_pow (Nat.succ_ne_zero n), zero_mul,
        pow_zero, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n))]
  | succ d ih =>
    rw [Nat.cast_succ, ← PowerSeries.exp_mul_exp_eq_exp_add, ih, PowerSeries.rescale_one,
      RingHom.id_apply, pow_succ]

private lemma exp_pow_add_one_ne_zero (m : ℕ) :
    PowerSeries.exp K ^ m + 1 ≠ 0 := by
  intro hz
  have h0 := congr_arg PowerSeries.constantCoeff hz
  simp only [map_add, map_pow, PowerSeries.constantCoeff_exp, one_pow, map_one, map_zero,
    one_add_one_eq_two] at h0
  exact two_ne_zero h0

end CharZeroHelpers

section RingHelpers

private lemma add_one_mul_sum_neg_pow {R : Type*} [CommRing R] (u : R) (m : ℕ) :
    (u + 1) * (∑ k ∈ range m, (-u) ^ k) = 1 - (-u) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma add_one_mul_sum_neg_pow_of_odd {R : Type*} [CommRing R] (u : R) {m : ℕ}
    (hm : Odd m) :
    (u + 1) * (∑ k ∈ range m, (-u) ^ k) = u ^ m + 1 := by
  rw [add_one_mul_sum_neg_pow, hm.neg_pow]
  ring

end RingHelpers

private lemma raabe_powerSeries_eq {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : Odd m)
    {mu : K} (hmu : mu ≠ 1) (x : K) :
    (∑ k ∈ range m,
        PowerSeries.C ((-1 : K) ^ k) *
          PowerSeries.rescale (m : K)
            (unifiedApostolPoly (1 - mu) mu ((x + (k : K)) / (m : K)))) =
      PowerSeries.C ((1 - (m : K)) * ((mu - 2) / (2 * (mu - 1)))) * PowerSeries.eulerPoly x +
        PowerSeries.C (m : K) * unifiedApostolPoly (1 - mu) mu x := by
  have hm_pos : 0 < m := by rcases hm with ⟨r, rfl⟩; omega
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have h1mu : 1 - mu ≠ 0 := sub_ne_zero.mpr hmu.symm
  have hmu1 : mu - 1 ≠ 0 := sub_ne_zero.mpr hmu
  have hlam : 1 - mu ≠ mu - 1 := fun h ↦ hmu1 <| by
    have h2 : (2 : K) * (mu - 1) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  set E : PowerSeries K := PowerSeries.exp K
  set F : ℕ → PowerSeries K := fun k ↦
    PowerSeries.rescale (m : K)
      (unifiedApostolPoly (1 - mu) mu ((x + (k : K)) / (m : K)))
  set S : PowerSeries K := ∑ k ∈ range m, PowerSeries.C ((-1 : K) ^ k) * F k
  have hFk : ∀ k : ℕ,
      PowerSeries.C (1 - mu) * (E ^ m + 1) * F k =
        (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2 * (m : K)) * PowerSeries.X) *
          PowerSeries.rescale x E * E ^ k := by
    intro k
    have hmul := congr_arg (PowerSeries.rescale (m : K))
      (mul_unifiedApostolPoly (Or.inl hlam) ((x + (k : K)) / (m : K)))
    simp only [map_mul, map_add, rescale_C_eq, PowerSeries.rescale_X,
      PowerSeries.rescale_rescale] at hmul
    rw [div_mul_cancel₀ _ hmK, ← PowerSeries.exp_mul_exp_eq_exp_add, rescale_natCast_exp,
      rescale_natCast_exp] at hmul
    change (PowerSeries.C (1 - mu) * E ^ m + PowerSeries.C (1 - mu)) * F k =
      (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * (PowerSeries.C (m : K) * PowerSeries.X)) *
        (PowerSeries.rescale x E * E ^ k) at hmul
    have hden : PowerSeries.C (1 - mu) * E ^ m + PowerSeries.C (1 - mu) =
        PowerSeries.C (1 - mu) * (E ^ m + 1) := by ring
    have hnum : (PowerSeries.C (2 - mu) +
          PowerSeries.C (mu / 2) * (PowerSeries.C (m : K) * PowerSeries.X)) *
        (PowerSeries.rescale x E * E ^ k) =
        (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2 * (m : K)) * PowerSeries.X) *
          PowerSeries.rescale x E * E ^ k := by
      rw [← mul_assoc (PowerSeries.C (mu / 2)), ← map_mul]
      ring
    rw [← hden, hmul, hnum]
  have hS_em : PowerSeries.C (1 - mu) * (E ^ m + 1) * S =
      (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2 * (m : K)) * PowerSeries.X) *
        PowerSeries.rescale x E * (∑ k ∈ range m, (-E) ^ k) := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomm : PowerSeries.C (1 - mu) * (E ^ m + 1) * (PowerSeries.C ((-1 : K) ^ k) * F k) =
        PowerSeries.C ((-1 : K) ^ k) * (PowerSeries.C (1 - mu) * (E ^ m + 1) * F k) := by ring
    have hnegE : PowerSeries.C ((-1 : K) ^ k) * E ^ k = (-E) ^ k := by
      rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
    rw [hcomm, hFk k]
    calc
      PowerSeries.C ((-1 : K) ^ k) *
          ((PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2 * (m : K)) * PowerSeries.X) *
            PowerSeries.rescale x E * E ^ k)
          = (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2 * (m : K)) * PowerSeries.X) *
              PowerSeries.rescale x E * (PowerSeries.C ((-1 : K) ^ k) * E ^ k) := by ring
      _ = (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2 * (m : K)) * PowerSeries.X) *
            PowerSeries.rescale x E * (-E) ^ k := by rw [hnegE]
  have hS_e1 : PowerSeries.C (1 - mu) * (E + 1) * S =
      (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2 * (m : K)) * PowerSeries.X) *
        PowerSeries.rescale x E := by
    apply mul_left_cancel₀ (exp_pow_add_one_ne_zero (K := K) m)
    calc
      (E ^ m + 1) * (PowerSeries.C (1 - mu) * (E + 1) * S)
          = (E + 1) * (PowerSeries.C (1 - mu) * (E ^ m + 1) * S) := by ring
      _ = (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2 * (m : K)) * PowerSeries.X) *
            PowerSeries.rescale x E * ((E + 1) * ∑ k ∈ range m, (-E) ^ k) := by
          rw [hS_em]; ring
      _ = (E ^ m + 1) *
            ((PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2 * (m : K)) * PowerSeries.X) *
              PowerSeries.rescale x E) := by
          rw [add_one_mul_sum_neg_pow_of_odd E hm]; ring
  set R : PowerSeries K :=
    PowerSeries.C ((1 - (m : K)) * ((mu - 2) / (2 * (mu - 1)))) * PowerSeries.eulerPoly x +
      PowerSeries.C (m : K) * unifiedApostolPoly (1 - mu) mu x
  have hR_e1 : PowerSeries.C (1 - mu) * (E + 1) * R =
      (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2 * (m : K)) * PowerSeries.X) *
        PowerSeries.rescale x E := by
    have heul := PowerSeries.exp_add_one_mul_eulerPoly x
    have huni := mul_unifiedApostolPoly (Or.inl hlam) x
    have huni' : PowerSeries.C (1 - mu) * (E + 1) *
        unifiedApostolPoly (1 - mu) mu x =
        (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X) *
          PowerSeries.rescale x E := by
      have hd : PowerSeries.C (1 - mu) * (E + 1) =
          PowerSeries.C (1 - mu) * E + PowerSeries.C (1 - mu) := by ring
      rw [hd]; exact huni
    have hce : (1 - mu) * ((1 - (m : K)) * ((mu - 2) / (2 * (mu - 1)))) * 2 =
        (1 - (m : K)) * (2 - mu) := by
      field_simp [hmu1]
      ring
    have hterm1 : PowerSeries.C (1 - mu) * (E + 1) *
        (PowerSeries.C ((1 - (m : K)) * ((mu - 2) / (2 * (mu - 1)))) * PowerSeries.eulerPoly x) =
        PowerSeries.C ((1 - (m : K)) * (2 - mu)) * PowerSeries.rescale x E := by
      calc
        PowerSeries.C (1 - mu) * (E + 1) *
            (PowerSeries.C ((1 - (m : K)) * ((mu - 2) / (2 * (mu - 1)))) *
              PowerSeries.eulerPoly x)
            = PowerSeries.C (1 - mu) *
                PowerSeries.C ((1 - (m : K)) * ((mu - 2) / (2 * (mu - 1)))) *
                ((E + 1) * PowerSeries.eulerPoly x) := by ring
        _ = PowerSeries.C ((1 - mu) * ((1 - (m : K)) * ((mu - 2) / (2 * (mu - 1))))) *
              ((2 : PowerSeries K) * PowerSeries.rescale x E) := by
            rw [← map_mul, heul]
        _ = (PowerSeries.C ((1 - mu) * ((1 - (m : K)) * ((mu - 2) / (2 * (mu - 1))))) *
              PowerSeries.C (2 : K)) * PowerSeries.rescale x E := by
            rw [map_ofNat]; ring
        _ = PowerSeries.C ((1 - (m : K)) * (2 - mu)) * PowerSeries.rescale x E := by
            rw [← map_mul, hce]
    have hterm2 : PowerSeries.C (1 - mu) * (E + 1) *
        (PowerSeries.C (m : K) * unifiedApostolPoly (1 - mu) mu x) =
        PowerSeries.C (m : K) *
          ((PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X) *
            PowerSeries.rescale x E) := by
      calc
        PowerSeries.C (1 - mu) * (E + 1) *
            (PowerSeries.C (m : K) * unifiedApostolPoly (1 - mu) mu x)
            = PowerSeries.C (m : K) *
                (PowerSeries.C (1 - mu) * (E + 1) *
                  unifiedApostolPoly (1 - mu) mu x) := by ring
        _ = PowerSeries.C (m : K) *
              ((PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X) *
                PowerSeries.rescale x E) := by rw [huni']
    rw [mul_add, hterm1, hterm2]
    have hc1 : (1 - (m : K)) * (2 - mu) + (m : K) * (2 - mu) = 2 - mu := by ring
    have hc2 : (m : K) * (mu / 2) = mu / 2 * (m : K) := by ring
    have hlin : PowerSeries.C ((1 - (m : K)) * (2 - mu)) +
        PowerSeries.C (m : K) * (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X) =
        PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2 * (m : K)) * PowerSeries.X := by
      rw [mul_add, ← map_mul, ← mul_assoc, ← map_mul, ← add_assoc, ← map_add, hc1, hc2]
    rw [← mul_assoc (PowerSeries.C (m : K)), ← add_mul, hlin]
  have hden_ne : PowerSeries.C (1 - mu) * (E + 1) ≠ 0 :=
    mul_ne_zero (fun hz ↦ h1mu (by simpa using congr_arg PowerSeries.constantCoeff hz))
      (by simpa only [E, pow_one] using exp_pow_add_one_ne_zero (K := K) 1)
  exact mul_left_cancel₀ hden_ne (hS_e1.trans hR_e1.symm)

/-- Generalized Raabe multiplication formula over any characteristic-zero field $K$: for every odd
$m \in \mathbb{N}$, $\mu \in K$ with $\mu \ne 1$, $n \in \mathbb{N}$, and $x \in K$,
$\sum_{k=0}^{m-1} (-1)^k \mathfrak{V}_n\!\left(\frac{x + k}{m}; 1 - \mu; \mu\right) =
\frac{1 - m}{m^n} \frac{\mu - 2}{2(\mu - 1)} E_n(x) + m^{1 - n} \mathfrak{V}_n(x; 1 - \mu; \mu)$. -/
theorem sum_neg_one_pow_eval_unifiedApostol_raabe {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (hm : Odd m) {mu : K} (hmu : mu ≠ 1) (n : ℕ) (x : K) :
    ∑ k ∈ range m,
        (-1 : K) ^ k *
          (unifiedApostol (1 - mu) mu n).eval ((x + (k : K)) / (m : K)) =
      (1 - (m : K)) / (m : K) ^ n * ((mu - 2) / (2 * (mu - 1))) *
          Polynomial.aeval x (Polynomial.euler n) +
        (m : K) ^ (1 - (n : ℤ)) * (unifiedApostol (1 - mu) mu n).eval x := by
  have hm_pos : 0 < m := by rcases hm with ⟨r, rfl⟩; omega
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hc := congr_arg (PowerSeries.coeff n) (raabe_powerSeries_eq hm hmu x)
  have hcS : PowerSeries.coeff n
      (∑ k ∈ range m,
        PowerSeries.C ((-1 : K) ^ k) *
          PowerSeries.rescale (m : K)
            (unifiedApostolPoly (1 - mu) mu ((x + (k : K)) / (m : K)))) =
      (n.factorial : K)⁻¹ * ((m : K) ^ n *
        ∑ k ∈ range m,
          (-1 : K) ^ k *
            (unifiedApostol (1 - mu) mu n).eval ((x + (k : K)) / (m : K))) := by
    simp only [map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      coeff_unifiedApostolPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hcR : PowerSeries.coeff n
      (PowerSeries.C ((1 - (m : K)) * ((mu - 2) / (2 * (mu - 1)))) * PowerSeries.eulerPoly x +
        PowerSeries.C (m : K) * unifiedApostolPoly (1 - mu) mu x) =
      (n.factorial : K)⁻¹ *
        ((1 - (m : K)) * ((mu - 2) / (2 * (mu - 1))) * Polynomial.aeval x (Polynomial.euler n) +
          (m : K) * (unifiedApostol (1 - mu) mu n).eval x) := by
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_eulerPoly,
      coeff_unifiedApostolPoly, Algebra.smul_def, map_inv₀, map_natCast]
    ring
  rw [hcS, hcR] at hc
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpoly := mul_left_cancel₀ (inv_ne_zero hfac) hc
  have hmn : (m : K) ^ n ≠ 0 := pow_ne_zero n hmK
  rw [zpow_one_sub_intCast_eq_div hmK n]
  apply mul_left_cancel₀ hmn
  rw [hpoly]
  field_simp [hmn]

/-- Generalized Raabe multiplication formula on $\mathbb{R}$ for odd $m \in \mathbb{N}$ and
$\mu \ne 1$:
$\sum_{k=0}^{m-1} (-1)^k \mathfrak{V}_n\!\left(\frac{x + k}{m}; 1 - \mu; \mu\right) =
\frac{1 - m}{m^n} \frac{\mu - 2}{2(\mu - 1)} E_n(x) + m^{1 - n} \mathfrak{V}_n(x; 1 - \mu; \mu)$. -/
theorem sum_neg_one_pow_unifiedApostolFun_raabe {m : ℕ} (hm : Odd m) {mu : ℝ} (hmu : mu ≠ 1)
    (n : ℕ) (x : ℝ) :
    ∑ k ∈ range m, (-1 : ℝ) ^ k * unifiedApostolFun n ((x + (k : ℝ)) / (m : ℝ)) (1 - mu) mu =
      (1 - (m : ℝ)) / (m : ℝ) ^ n * ((mu - 2) / (2 * (mu - 1))) * eulerFun n x +
        (m : ℝ) ^ (1 - (n : ℤ)) * unifiedApostolFun n x (1 - mu) mu := by
  simp only [unifiedApostolFun_def, eulerFun_def]
  exact sum_neg_one_pow_eval_unifiedApostol_raabe hm hmu n x

/-- Generalized Raabe multiplication formula on $\mathbb{R}$ written with $\frac{1}{m^{n-1}}$ for
$n \ge 1$, odd $m \in \mathbb{N}$, and $\mu \ne 1$. -/
theorem sum_neg_one_pow_unifiedApostolFun_raabe_of_one_le {m : ℕ} (hm : Odd m) {mu : ℝ}
    (hmu : mu ≠ 1) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ range m, (-1 : ℝ) ^ k * unifiedApostolFun n ((x + (k : ℝ)) / (m : ℝ)) (1 - mu) mu =
      (1 - (m : ℝ)) / (m : ℝ) ^ n * ((mu - 2) / (2 * (mu - 1))) * eulerFun n x +
        (1 / (m : ℝ) ^ (n - 1)) * unifiedApostolFun n x (1 - mu) mu := by
  rw [sum_neg_one_pow_unifiedApostolFun_raabe hm hmu n x, zpow_one_sub_intCast_of_one_le hn]

/-- Classical Raabe multiplication formula for real Bernoulli polynomials (`bernoulliFun`): for
every positive modulus $m > 0$, $n \in \mathbb{N}$, and $x \in \mathbb{R}$,
$\sum_{k=0}^{m-1} B_n\!\left(\frac{x + k}{m}\right) = m^{1 - n} B_n(x)$. -/
theorem sum_bernoulliFun_raabe {m : ℕ} (hm : 0 < m) (n : ℕ) (x : ℝ) :
    ∑ k ∈ range m, bernoulliFun n ((x + (k : ℝ)) / (m : ℝ)) =
      (m : ℝ) ^ (1 - (n : ℤ)) * bernoulliFun n x := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmn : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n hmR
  have hmul := bernoulliFun_mul n hm.ne' (x / (m : ℝ))
  rw [mul_div_cancel₀ _ hmR] at hmul
  have hsum : ∑ k ∈ range m, bernoulliFun n (x / (m : ℝ) + (k : ℝ) / (m : ℝ)) =
      ∑ k ∈ range m, bernoulliFun n ((x + (k : ℝ)) / (m : ℝ)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [add_div]
  rw [hsum] at hmul
  rw [zpow_one_sub_intCast_eq_div hmR n, hmul]
  field_simp [hmR, hmn]

/-- Classical Raabe multiplication formula for `bernoulliFun` written with $\frac{1}{m^{n-1}}$ for
$n \ge 1$ and $m > 0$:
$\sum_{k=0}^{m-1} B_n\!\left(\frac{x + k}{m}\right) = \frac{1}{m^{n-1}} B_n(x)$. -/
theorem sum_bernoulliFun_raabe_of_one_le {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ range m, bernoulliFun n ((x + (k : ℝ)) / (m : ℝ)) =
      (1 / (m : ℝ) ^ (n - 1)) * bernoulliFun n x := by
  rw [sum_bernoulliFun_raabe hm n x, zpow_one_sub_intCast_of_one_le hn]

/-- Classical Raabe alternating multiplication formula for real Euler polynomials (`eulerFun`),
deduced as the $\mu = 0$ specialization of `sum_neg_one_pow_unifiedApostolFun_raabe`: for every odd
$m \in \mathbb{N}$, $n \in \mathbb{N}$, and $x \in \mathbb{R}$,
$\sum_{k=0}^{m-1} (-1)^k E_n\!\left(\frac{x + k}{m}\right) = \frac{1}{m^n} E_n(x)$. -/
theorem sum_neg_one_pow_eulerFun_raabe {m : ℕ} (hm : Odd m) (n : ℕ) (x : ℝ) :
    ∑ k ∈ range m, (-1 : ℝ) ^ k * eulerFun n ((x + (k : ℝ)) / (m : ℝ)) =
      (1 / (m : ℝ) ^ n) * eulerFun n x := by
  have hm_pos : 0 < m := by rcases hm with ⟨r, rfl⟩; omega
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hmn : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n hmR
  have h := sum_neg_one_pow_unifiedApostolFun_raabe hm (by norm_num : (0 : ℝ) ≠ 1) n x
  simp only [sub_zero, unifiedApostolFun_one_zero] at h
  have hc : ((0 : ℝ) - 2) / (2 * (0 - 1)) = 1 := by norm_num
  rw [hc, mul_one, zpow_one_sub_intCast_eq_div hmR n] at h
  rw [h]
  field_simp [hmn]
  ring

end GeneralizedRaabe

end Papers.arxiv_2102_00137
