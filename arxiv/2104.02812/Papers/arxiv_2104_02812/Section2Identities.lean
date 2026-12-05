module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Certain
   study of generalized Apostol-Bernoulli poly-daehee polynomials and its properties",
   arXiv:2104.02812 (v1), https://arxiv.org/abs/2104.02812. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02812.ApostolGABPDP

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2 Identities and Concrete Evaluations for GABPDP

Generating-series factorizations, convolution identities, forward-difference recurrences,
falling-factorial shift formulas, poly-Bernoulli exchange relations, second-kind poly-Bernoulli
inversion, and concrete intended-domain evaluations for the generalized Apostol–Bernoulli
poly-Daehee polynomials (GABPDP) ${_{\mathfrak{B}} \mathfrak{D}_{n, a}^{[k, m-1]}}(\gamma, \eta;
\lambda)$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_02812.gabpdpSeries_eq_mul_genApostolBernoulliSeries`,
  `Papers.arxiv_2104_02812.eq_2_2`, `Papers.arxiv_2104_02812.gabpdn_eq_sum`:
  poly-Daehee / generalized Apostol–Bernoulli series factorization and binomial convolution.
- `Papers.arxiv_2104_02812.gabpdpSeries_gamma_add_one_sub`,
  `Papers.arxiv_2104_02812.mul_gabpdp_eq_gamma_add_one_sub`,
  `Papers.arxiv_2104_02812.eq_2_3`: forward-difference recurrence in $\gamma$.
- `Papers.arxiv_2104_02812.descPochhammer_eval_eq_falling_prod`,
  `Papers.arxiv_2104_02812.gabpdpSeries_gamma_add`, `Papers.arxiv_2104_02812.eq_2_4`,
  `Papers.arxiv_2104_02812.eq_2_4_falling_prod`: falling-factorial shift formula in
  $\gamma + \omega$.
- `Papers.arxiv_2104_02812.intPolyBernoulliCSeries_mul_gabpdpSeries`,
  `Papers.arxiv_2104_02812.eq_2_6`, `Papers.arxiv_2104_02812.eq_2_7`,
  `Papers.arxiv_2104_02812.eq_2_5`: poly-Bernoulli and classical Bernoulli convolution exchange.
- `Papers.arxiv_2104_02812.polyBernoulliSecondKindSeries_mul_gabpdpSeries`,
  `Papers.arxiv_2104_02812.eq_2_8`: second-kind poly-Bernoulli kernel cancellation and inversion.
- `Papers.arxiv_2104_02812.polyDaeheePoly_zero`, `Papers.arxiv_2104_02812.gabpdp_zero`,
  `Papers.arxiv_2104_02812.polyBernoulliNumber_two_one`,
  `Papers.arxiv_2104_02812.polyDaeheeNumber_two_one`,
  `Papers.arxiv_2104_02812.polyBernoulliSecondKind_two_zero_one`,
  `Papers.arxiv_2104_02812.gabpdp_two_two_half_zero`,
  `Papers.arxiv_2104_02812.gabpdp_two_two_half_zero_ne_zero`,
  `Papers.arxiv_2104_02812.gabpdp_two_two_half_one`,
  `Papers.arxiv_2104_02812.gabpdp_two_two_half_one_ne_zero`,
  `Papers.arxiv_2104_02812.gabpdp_two_one_one_two_one`,
  `Papers.arxiv_2104_02812.gabpdp_two_one_one_two_one_ne_zero`,
  `Papers.arxiv_2104_02812.gabpdp_one_zero_half_zero`,
  `Papers.arxiv_2104_02812.gabpdp_one_zero_half_zero_ne_zero`,
  `Papers.arxiv_2104_02812.gabpdp_one_zero_half_one`,
  `Papers.arxiv_2104_02812.gabpdp_one_zero_half_one_ne_zero`: closed-form degree-0 and
  degree-1 evaluations and nonzero witnesses across all `IsRegularOrder` regimes.

## Source correspondence

- `main.tex` (`arXiv:2104.02812v1`), Section 2 (lines 282–407):
  - Theorem 2.1: `gabpdpSeries_eq_mul_genApostolBernoulliSeries`, `eq_2_2`,
    `gabpdn_eq_sum`.
  - Theorem 2.2: `gabpdpSeries_gamma_add_one_sub`,
    `mul_gabpdp_eq_gamma_add_one_sub`, `eq_2_3`.
  - Theorem 2.3: `descPochhammer_eval_eq_falling_prod`, `gabpdpSeries_gamma_add`,
    `eq_2_4`, `eq_2_4_falling_prod`.
  - Theorem 2.4:
    `intPolyBernoulliCSeries_mul_gabpdpSeries`, `eq_2_6`, `eq_2_7`, `eq_2_5`.
  - Theorem 2.5: `polyBernoulliSecondKindSeries_mul_gabpdpSeries`, `eq_2_8`.

## Formalization Notes

None in the Section 2 identities (on the regularity domain `IsRegularOrder` of `\eqref{e2.1}`).
-/

public section

namespace Papers.arxiv_2104_02812

open Finset PowerSeries

/-! ### Poly-Daehee and generalized Apostol–Bernoulli convolution -/

/-- The GABPDP generating series factors as the product of the poly-Daehee generating series
$(1 + X)^{\gamma} \frac{\log(1 + X)}{\mathrm{Li}_k(1 - e^{-X})}$ and the generalized
Apostol–Bernoulli generating series. -/
theorem gabpdpSeries_eq_mul_genApostolBernoulliSeries (k : ℤ) (m : ℕ) (a γ η lam : ℂ) :
    gabpdpSeries k m a γ η lam =
      (PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k) *
        genApostolBernoulliSeries m a η lam := by
  rw [gabpdpSeries_def, genApostolBernoulliSeries_def]; ring

/-- Binomial convolution expressing GABPDP in terms of poly-Daehee polynomials
$\mathfrak{D}_{n - j}^{(k)}(\gamma)$ and generalized Apostol–Bernoulli polynomials
$\mathfrak{B}_{j, a}^{[m-1]}(\eta; \lambda)$. -/
theorem eq_2_2 (k : ℤ) (m : ℕ) (a γ η lam : ℂ) (n : ℕ) :
    gabpdp k m a γ η lam n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * polyDaeheePoly k γ (n - j) * genApostolBernoulliPoly m a η lam j := by
  rw [gabpdp_def, gabpdpSeries_eq_mul_genApostolBernoulliSeries, factorial_mul_coeff_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← polyDaeheePoly_def, ← genApostolBernoulliPoly_def]

/-- Specialization of the poly-Daehee / generalized Apostol–Bernoulli convolution at
$\gamma = \eta = 0$, expressing GABPDN in terms of `polyDaeheeNumber` and
`genApostolBernoulliNumber`. -/
theorem gabpdn_eq_sum (k : ℤ) (m : ℕ) (a lam : ℂ) (n : ℕ) :
    gabpdn k m a lam n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * polyDaeheeNumber k (n - j) * genApostolBernoulliNumber m a lam j := by
  rw [gabpdn_def, eq_2_2]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← polyDaeheeNumber_def, ← genApostolBernoulliNumber_def]

/-! ### Forward difference in the first variable -/

/-- Forward-difference identity for `gabpdpSeries` under shifting $\gamma \mapsto \gamma + 1$:
multiplying $(1 + X)^{\gamma}$ by $(1 + X) - 1 = X$ shifts the generating series by $X$. -/
theorem gabpdpSeries_gamma_add_one_sub (k : ℤ) (m : ℕ) (a γ η lam : ℂ) :
    gabpdpSeries k m a (γ + 1) η lam - gabpdpSeries k m a γ η lam =
      PowerSeries.X * gabpdpSeries k m a γ η lam := by
  have hbin1 : PowerSeries.binomialSeries ℂ (1 : ℂ) = 1 + PowerSeries.X := by
    simpa using PowerSeries.binomialSeries_nat (A := ℂ) (R := ℂ) 1
  rw [gabpdpSeries_def, gabpdpSeries_def, PowerSeries.binomialSeries_add, hbin1]; ring

/-- Polynomial forward-difference recurrence
$(n + 1)\,{_{\mathfrak{B}} \mathfrak{D}_{n, a}^{[k, m-1]}}(\gamma, \eta; \lambda) =
{_{\mathfrak{B}} \mathfrak{D}_{n + 1, a}^{[k, m-1]}}(\gamma + 1, \eta; \lambda) -
{_{\mathfrak{B}} \mathfrak{D}_{n + 1, a}^{[k, m-1]}}(\gamma, \eta; \lambda)$. -/
theorem mul_gabpdp_eq_gamma_add_one_sub (k : ℤ) (m : ℕ) (a γ η lam : ℂ) (n : ℕ) :
    (n + 1 : ℂ) * gabpdp k m a γ η lam n =
      gabpdp k m a (γ + 1) η lam (n + 1) - gabpdp k m a γ η lam (n + 1) := by
  have hcoeff := congrArg (coeff (n + 1)) (gabpdpSeries_gamma_add_one_sub k m a γ η lam)
  rw [map_sub, coeff_succ_X_mul] at hcoeff
  have hmul := congrArg (((n + 1).factorial : ℂ) * ·) hcoeff
  rw [mul_sub, ← gabpdp_def, ← gabpdp_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_assoc, ← gabpdp_def] at hmul
  exact hmul.symm

/-- Divided forward-difference identity expressing
${_{\mathfrak{B}} \mathfrak{D}_{n, a}^{[k, m-1]}}(\gamma, \eta; \lambda)$ as
$\bigl({_{\mathfrak{B}} \mathfrak{D}_{n + 1, a}^{[k, m-1]}}(\gamma + 1, \eta; \lambda) -
{_{\mathfrak{B}} \mathfrak{D}_{n + 1, a}^{[k, m-1]}}(\gamma, \eta; \lambda)\bigr) / (n + 1)$. -/
theorem eq_2_3 (k : ℤ) (m : ℕ) (a γ η lam : ℂ) (n : ℕ) :
    gabpdp k m a γ η lam n =
      (gabpdp k m a (γ + 1) η lam (n + 1) - gabpdp k m a γ η lam (n + 1)) / ((n : ℂ) + 1) := by
  have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [← mul_gabpdp_eq_gamma_add_one_sub, mul_div_cancel_left₀ _ hne]

/-! ### Falling-factorial shift formula in the first variable -/

/-- Evaluation of the descending Pochhammer polynomial `descPochhammer ℂ j` at $\omega \in
\mathbb{C}$ equals the falling-factorial product $\prod_{i=0}^{j-1} (\omega - i)$. -/
theorem descPochhammer_eval_eq_falling_prod (ω : ℂ) (j : ℕ) :
    (descPochhammer ℂ j).eval ω = ∏ i ∈ Finset.range j, (ω - (i : ℂ)) := by
  induction j with
  | zero => simp [descPochhammer_zero]
  | succ j ih => rw [descPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Shifting the first parameter $\gamma \mapsto \gamma + \omega$ multiplies `gabpdpSeries` by the
binomial generating series $(1 + X)^{\omega}$. -/
theorem gabpdpSeries_gamma_add (k : ℤ) (m : ℕ) (a γ η ω lam : ℂ) :
    gabpdpSeries k m a (γ + ω) η lam =
      gabpdpSeries k m a γ η lam * PowerSeries.binomialSeries ℂ ω := by
  rw [gabpdpSeries_def, gabpdpSeries_def, PowerSeries.binomialSeries_add]; ring

/-- Falling-factorial addition theorem for GABPDP in the first variable $\gamma + \omega$. -/
theorem eq_2_4 (k : ℤ) (m : ℕ) (a γ η ω lam : ℂ) (n : ℕ) :
    gabpdp k m a (γ + ω) η lam n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * gabpdp k m a γ η lam (n - j) * (descPochhammer ℂ j).eval ω := by
  rw [gabpdp_def, gabpdpSeries_gamma_add, factorial_mul_coeff_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← gabpdp_def, PowerSeries.factorial_mul_coeff_binomialSeries]

/-- Falling-factorial addition theorem written explicitly with the product
$\prod_{i=0}^{j-1} (\omega - i)$. -/
theorem eq_2_4_falling_prod (k : ℤ) (m : ℕ) (a γ η ω lam : ℂ) (n : ℕ) :
    gabpdp k m a (γ + ω) η lam n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * gabpdp k m a γ η lam (n - j) * ∏ i ∈ Finset.range j, (ω - (i : ℂ)) := by
  rw [eq_2_4]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [descPochhammer_eval_eq_falling_prod]

/-! ### Poly-Bernoulli and classical Bernoulli exchange identity -/

private lemma factorial_mul_coeff_map_intPolyBernoulliCSeries (k : ℤ) (j : ℕ) :
    (j.factorial : ℂ) *
      coeff j (PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.intPolyBernoulliCSeries k)) =
        polyBernoulliNumber k j := by
  rw [coeff_map, coeff_intPolyBernoulliCSeries, map_div₀, map_natCast, ← polyBernoulliNumber_def,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]

private lemma map_intPolyBernoulliCSeries_one :
    PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.intPolyBernoulliCSeries 1) =
      bernoulliPowerSeries ℂ := by
  ext n
  rw [coeff_map, coeff_intPolyBernoulliCSeries, Bernoulli.intPolyBernoulliC_one_left]
  simp [bernoulliPowerSeries, div_eq_mul_inv]

/-- Multiplying `gabpdpSeries k m a γ η lam` by the poly-Bernoulli series
$\frac{\mathrm{Li}_k(1 - e^{-X})}{e^X - 1}$ cancels the polylogarithm factor and yields the
$k$-independent series `bernoulliPowerSeries ℂ * gabpdpSeries 1 m a γ η lam` representing
$(1 + X)^{\gamma} \frac{\log(1 + X)}{e^X - 1} e^{\eta X}
\left(\frac{X^m}{\lambda e^X - \sum_{l=0}^{m-1} \frac{X^l}{l!}}\right)^a$. -/
theorem intPolyBernoulliCSeries_mul_gabpdpSeries (k : ℤ) (m : ℕ) (a γ η lam : ℂ) :
    PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.intPolyBernoulliCSeries k) *
      gabpdpSeries k m a γ η lam =
        bernoulliPowerSeries ℂ * gabpdpSeries 1 m a γ η lam := by
  let Ck := PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.intPolyBernoulliCSeries k)
  have hck : Ck = bernoulliPowerSeries ℂ * polylogOneSubExpNegOverX ℂ k := by
    rw [polylogOneSubExpNegOverX_def, ← mul_assoc, mul_comm (bernoulliPowerSeries ℂ),
      hypergeomExpTail_one_mul_bernoulliPowerSeries, one_mul]
  have hkern : Ck * polyDaeheeKernel ℂ k = bernoulliPowerSeries ℂ * polyDaeheeKernel ℂ 1 := by
    calc
      Ck * polyDaeheeKernel ℂ k
          = bernoulliPowerSeries ℂ * (polyDaeheeKernel ℂ k * polylogOneSubExpNegOverX ℂ k) := by
            rw [hck]; ring
      _ = bernoulliPowerSeries ℂ * polyDaeheeKernel ℂ 1 := by
            rw [polyDaeheeKernel_mul_polylogOneSubExpNegOverX, polyDaeheeKernel_one]
  calc
    Ck * gabpdpSeries k m a γ η lam
        = (Ck * polyDaeheeKernel ℂ k) * (PowerSeries.binomialSeries ℂ γ *
            PowerSeries.rescale η (PowerSeries.exp ℂ) * apostolKernelPow m a lam) := by
          rw [gabpdpSeries_def]; ring
    _ = bernoulliPowerSeries ℂ * gabpdpSeries 1 m a γ η lam := by
          rw [hkern, gabpdpSeries_def]; ring

/-- Exponential generating coefficient expansion of the common intermediate series
`bernoulliPowerSeries ℂ * gabpdpSeries 1 m a γ η lam` in terms of `polyBernoulliNumber k` and
`gabpdp k`. -/
theorem eq_2_6 (k : ℤ) (m : ℕ) (a γ η lam : ℂ) (n : ℕ) :
    (n.factorial : ℂ) * coeff n (bernoulliPowerSeries ℂ * gabpdpSeries 1 m a γ η lam) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * polyBernoulliNumber k j * gabpdp k m a γ η lam (n - j) := by
  rw [← intPolyBernoulliCSeries_mul_gabpdpSeries k m a γ η lam,
    mul_comm _ (gabpdpSeries k m a γ η lam), factorial_mul_coeff_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← gabpdp_def, factorial_mul_coeff_map_intPolyBernoulliCSeries]; ring

/-- Exponential generating coefficient expansion of the common intermediate series
`bernoulliPowerSeries ℂ * gabpdpSeries 1 m a γ η lam` in terms of classical Bernoulli numbers
`bernoulli j` and the $k = 1$ Daehee specialization `gabpdp 1`. -/
theorem eq_2_7 (m : ℕ) (a γ η lam : ℂ) (n : ℕ) :
    (n.factorial : ℂ) * coeff n (bernoulliPowerSeries ℂ * gabpdpSeries 1 m a γ η lam) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * (_root_.bernoulli j : ℂ) * gabpdp 1 m a γ η lam (n - j) := by
  rw [← map_intPolyBernoulliCSeries_one, mul_comm _ (gabpdpSeries 1 m a γ η lam),
    factorial_mul_coeff_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [← gabpdp_def, factorial_mul_coeff_map_intPolyBernoulliCSeries, polyBernoulliNumber_one]
    ring

/-- Convolution exchange identity equating the `polyBernoulliNumber k` convolution against
`gabpdp k` with the classical Bernoulli convolution against `gabpdp 1`. -/
theorem eq_2_5 (k : ℤ) (m : ℕ) (a γ η lam : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℂ) * polyBernoulliNumber k j * gabpdp k m a γ η lam (n - j) =
    ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℂ) * (_root_.bernoulli j : ℂ) * gabpdp 1 m a γ η lam (n - j) := by
  rw [← eq_2_6, eq_2_7]

/-! ### Second-kind poly-Bernoulli inversion to generalized Apostol–Bernoulli polynomials -/

/-- Multiplying `gabpdpSeries k m a γ η lam` by the second-kind poly-Bernoulli generating series
$(1 + X)^{-\gamma} \frac{\mathrm{Li}_k(1 - e^{-X})}{\log(1 + X)}$ cancels the poly-Daehee factor
and recovers `genApostolBernoulliSeries m a η lam`. -/
theorem polyBernoulliSecondKindSeries_mul_gabpdpSeries (k : ℤ) (m : ℕ) (a γ η lam : ℂ) :
    (PowerSeries.binomialSeries ℂ (-γ) * polylogOneSubExpNegOverX ℂ k *
      PowerSeries.invOfUnit (PowerSeries.daehee ℂ) 1) *
        gabpdpSeries k m a γ η lam = genApostolBernoulliSeries m a η lam := by
  let S := PowerSeries.binomialSeries ℂ (-γ) * polylogOneSubExpNegOverX ℂ k *
    PowerSeries.invOfUnit (PowerSeries.daehee ℂ) 1
  have hcancel : S * (PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k) = 1 := by
    trans (PowerSeries.binomialSeries ℂ (-γ) * PowerSeries.binomialSeries ℂ γ) *
      ((polyDaeheeKernel ℂ k * polylogOneSubExpNegOverX ℂ k) *
        PowerSeries.invOfUnit (PowerSeries.daehee ℂ) 1)
    · dsimp only [S]; ring
    · rw [← PowerSeries.binomialSeries_add, neg_add_cancel, PowerSeries.binomialSeries_zero,
        polyDaeheeKernel_mul_polylogOneSubExpNegOverX,
        PowerSeries.mul_invOfUnit _ 1 (by simp [constantCoeff_daehee]), one_mul]
  rw [gabpdpSeries_eq_mul_genApostolBernoulliSeries, ← mul_assoc, hcancel, one_mul]

/-- Inversion identity expressing `genApostolBernoulliPoly m a η lam n` as a binomial convolution
of second-kind poly-Bernoulli polynomials $\mathfrak{b}_j^{(k)}(-\gamma)$ and GABPDP. -/
theorem eq_2_8 (k : ℤ) (m : ℕ) (a γ η lam : ℂ) (n : ℕ) :
    genApostolBernoulliPoly m a η lam n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * polyBernoulliSecondKind k (-γ) j * gabpdp k m a γ η lam (n - j) := by
  rw [genApostolBernoulliPoly_def, ← polyBernoulliSecondKindSeries_mul_gabpdpSeries k m a γ η lam,
    mul_comm _ (gabpdpSeries k m a γ η lam), factorial_mul_coeff_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← gabpdp_def, ← polyBernoulliSecondKind_def]; ring

/-! ### Concrete degree-0 and degree-1 evaluations and intended-domain non-vacuity witnesses -/

/-- At degree $n = 0$, every poly-Daehee polynomial evaluates to $1$. -/
theorem polyDaeheePoly_zero (k : ℤ) (γ : ℂ) : polyDaeheePoly k γ 0 = 1 := by
  rw [polyDaeheePoly_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    coeff_zero_eq_constantCoeff, map_mul, PowerSeries.binomialSeries_constantCoeff,
    constantCoeff_polyDaeheeKernel, mul_one]

/-- At degree $n = 0$, every poly-Daehee number equals $1$. -/
theorem polyDaeheeNumber_zero (k : ℤ) : polyDaeheeNumber k 0 = 1 := by
  rw [polyDaeheeNumber_def, polyDaeheePoly_zero]

/-- At degree $n = 0$, every second-kind poly-Bernoulli polynomial evaluates to $1$. -/
theorem polyBernoulliSecondKind_zero (k : ℤ) (γ : ℂ) : polyBernoulliSecondKind k γ 0 = 1 := by
  rw [polyBernoulliSecondKind_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    coeff_zero_eq_constantCoeff, map_mul, map_mul, PowerSeries.binomialSeries_constantCoeff,
    constantCoeff_polylogOneSubExpNegOverX, PowerSeries.constantCoeff_invOfUnit,
    inv_one, Units.val_one, mul_one, mul_one]

/-- At degree $n = 0$, `gabpdp k m a γ η lam 0` coincides with the constant coefficient of
`apostolKernelPow m a lam` (independent of $k$, $\gamma$, and $\eta$). -/
theorem gabpdp_zero (k : ℤ) (m : ℕ) (a γ η lam : ℂ) :
    gabpdp k m a γ η lam 0 = constantCoeff (apostolKernelPow m a lam) := by
  rw [eq_2_2, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
    Nat.sub_zero, polyDaeheePoly_zero, one_mul, one_mul, genApostolBernoulliPoly_def,
    genApostolBernoulliSeries_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
    pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_exp, one_mul]

/-- Closed-form degree-$0$ evaluation at $\lambda = 1$:
${_{\mathfrak{B}} \mathfrak{D}_{0, a}^{[k, m-1]}}(\gamma, \eta; 1) = (m!)^a$. -/
theorem gabpdp_lam_one_zero (k : ℤ) (m : ℕ) (a γ η : ℂ) :
    gabpdp k m a γ η 1 0 = (m.factorial : ℂ) ^ a := by
  rw [gabpdp_zero, apostolKernelPow_lam_one, map_mul, constantCoeff_C,
    PowerSeries.constantCoeff_oneAddPow a
      (by rw [map_sub, PowerSeries.constantCoeff_hypergeomBernoulli, map_one, sub_self]),
    mul_one]

/-- Closed-form degree-$0$ evaluation for $\lambda \ne 1$, $m \ge 1$, and positive integer order
$r \ge 1$: ${_{\mathfrak{B}} \mathfrak{D}_{0, r}^{[k, m-1]}}(\gamma, \eta; \lambda) = 0$. -/
theorem gabpdp_of_ne_one_pos_zero (k : ℤ) {m : ℕ} (hm : 1 ≤ m) {r : ℕ} (hr : 1 ≤ r)
    (γ η : ℂ) {lam : ℂ} (hlam : lam ≠ 1) :
    gabpdp k m (r : ℂ) γ η lam 0 = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [gabpdp_zero, apostolKernelPow_of_ne_one_natCast hm hlam, map_pow, map_mul,
    pow_add (PowerSeries.X : PowerSeries ℂ) 1 m', pow_one, map_mul, constantCoeff_X, zero_mul,
    zero_mul, zero_pow (by omega)]

/-- Explicit value of the poly-Bernoulli number $\mathfrak{B}_1^{(2)} = -3/4$. -/
theorem polyBernoulliNumber_two_one : polyBernoulliNumber 2 1 = -3 / 4 := by
  have hrel := Bernoulli.intPolyBernoulli_succ_eq_add_intPolyBernoulliC 2 0
  rw [Bernoulli.intPolyBernoulli_two_one, Bernoulli.intPolyBernoulliC_zero_right] at hrel
  have hc : Bernoulli.intPolyBernoulliC 2 1 = -3 / 4 := by linarith
  rw [polyBernoulliNumber_def, hc]; norm_num

/-- Explicit value of the poly-Daehee number $\mathfrak{D}_1^{(2)} = -1/4$. -/
theorem polyDaeheeNumber_two_one : polyDaeheeNumber 2 1 = -1 / 4 := by
  have hex := eq_2_5 2 1 0 0 0 1 1
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at hex
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    one_mul, special_case_4, polyDaeheePoly_one, polyDaeheePoly_zero, daeheePoly_zero_left,
    daeheeNumber_one, bernoulli_zero, bernoulli_one] at hex
  rw [← polyDaeheeNumber_def, polyBernoulliNumber_def 2 0, Bernoulli.intPolyBernoulliC_zero_right,
    polyBernoulliNumber_two_one] at hex
  norm_num at hex; linear_combination hex

/-- Closed-form degree-$1$ poly-Daehee polynomial $\mathfrak{D}_1^{(k)}(\gamma) =
\mathfrak{D}_1^{(k)} + \gamma$. -/
theorem polyDaeheePoly_one_right (k : ℤ) (γ : ℂ) :
    polyDaeheePoly k γ 1 = polyDaeheeNumber k 1 + γ := by
  have h := eq_2_4 k 1 0 0 0 γ 1 1
  rw [zero_add, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at h
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    one_mul, special_case_4, polyDaeheePoly_zero, ← polyDaeheeNumber_def,
    descPochhammer_eval_eq_falling_prod, Finset.prod_range_zero, Finset.prod_range_one,
    Nat.cast_zero, sub_zero, mul_one] at h
  exact h

/-- Explicit value of the second-kind poly-Bernoulli value $\mathfrak{b}_1^{(2)}(0) = 1/4$. -/
theorem polyBernoulliSecondKind_two_zero_one : polyBernoulliSecondKind 2 0 1 = 1 / 4 := by
  have hinv := eq_2_8 2 1 0 0 0 1 1
  have hlhs : genApostolBernoulliPoly 1 0 0 1 1 = 0 := by
    rw [genApostolBernoulliPoly_def, genApostolBernoulliSeries_def,
      apostolKernelPow_zero (Or.inl le_rfl), mul_one, rescale_zero, RingHom.coe_comp,
      Function.comp_apply, constantCoeff_exp, map_one, coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, mul_zero]
  rw [hlhs, neg_zero, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at hinv
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    one_mul, special_case_4, polyDaeheePoly_zero, ← polyDaeheeNumber_def,
    polyDaeheeNumber_two_one, polyBernoulliSecondKind_zero, mul_one] at hinv
  linear_combination -hinv

private lemma isRegularOrder_two_half_one : IsRegularOrder 2 (1 / 2 : ℂ) 1 := by
  rw [isRegularOrder_iff]; exact Or.inl ⟨by decide, Or.inl rfl⟩

/-- Exact degree-$0$ value in the fractional-order regime ($k = 2, m = 2, a = 1/2, \gamma = 1,
\eta = 2, \lambda = 1$): ${_{\mathfrak{B}} \mathfrak{D}_{0, 1/2}^{[2, 1]}}(1, 2; 1) = 2^{1/2}$. -/
theorem gabpdp_two_two_half_zero : gabpdp 2 2 (1 / 2 : ℂ) 1 2 1 0 = (2 : ℂ) ^ (1 / 2 : ℂ) := by
  simpa [Nat.factorial] using gabpdp_lam_one_zero 2 2 (1 / 2 : ℂ) 1 2

/-- Non-vanishing of `gabpdp 2 2 (1 / 2 : ℂ) 1 2 1 0` in the fractional-order regime. -/
theorem gabpdp_two_two_half_zero_ne_zero : gabpdp 2 2 (1 / 2 : ℂ) 1 2 1 0 ≠ 0 := by
  rw [gabpdp_two_two_half_zero]; exact Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)

private lemma coeff_one_apostolKernelPow_two_half_one :
    coeff 1 (apostolKernelPow 2 (1 / 2 : ℂ) 1) = -((2 : ℂ) ^ (1 / 2 : ℂ)) / 6 := by
  set P := apostolKernelPow 2 (1 / 2 : ℂ) 1
  set c : ℂ := (2 : ℂ) ^ (1 / 2 : ℂ)
  have hc0 : coeff 0 P = c := by
    have h := gabpdp_two_two_half_zero
    rwa [gabpdp_zero, ← coeff_zero_eq_constantCoeff_apply] at h
  have hc_sq : c * c = 2 := by
    dsimp only [c]; rw [← Complex.cpow_add _ _ two_ne_zero]; norm_num
  have hP_sq : P * P * PowerSeries.hypergeomExpTail ℂ 2 = PowerSeries.C 2 := by
    have hadd : P * P = apostolKernelPow 2 1 1 := by
      dsimp only [P]
      rw [← apostolKernelPow_add isRegularOrder_two_half_one isRegularOrder_two_half_one]; norm_num
    have hs : HasSubst (PowerSeries.hypergeomBernoulli ℂ 2 - 1) :=
      HasSubst.of_constantCoeff_zero' (by simp)
    rw [hadd, apostolKernelPow_lam_one, PowerSeries.oneAddPow_one hs, add_sub_cancel,
      show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat, Complex.cpow_one, mul_assoc,
      mul_comm (PowerSeries.hypergeomBernoulli ℂ 2),
      PowerSeries.hypergeomExpTail_mul_hypergeomBernoulli, mul_one]
  have h1 := congrArg (coeff 1) hP_sq
  rw [coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton] at h1
  have hnt0 : coeff 0 (PowerSeries.hypergeomExpTail ℂ 2) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_hypergeomExpTail]
  have hnt1 : coeff 1 (PowerSeries.hypergeomExpTail ℂ 2) = 1 / 3 := by
    rw [PowerSeries.coeff_hypergeomExpTail]; norm_num [Nat.factorial]
  have hPP0 : coeff 0 (P * P) = 2 := by
    rw [coeff_zero_eq_constantCoeff, map_mul, ← coeff_zero_eq_constantCoeff_apply, hc0, hc_sq]
  have hPP1 : coeff 1 (P * P) = 2 * c * coeff 1 P := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hc0]; ring
  simp only [Nat.sub_zero, Nat.sub_self, hPP0, hPP1, hnt0, hnt1] at h1
  have hc_ne : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc_sq; norm_num at hc_sq
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hc_ne)
  calc
    2 * c * coeff 1 P = -(2 / 3 : ℂ) := by linear_combination h1
    _ = -(c * c) / 3 := by rw [hc_sq]; ring
    _ = 2 * c * (-c / 6) := by ring

/-- Exact degree-$1$ value in the fractional-order regime ($k = 2, m = 2, a = 1/2, \gamma = 1,
\eta = 2, \lambda = 1$):
${_{\mathfrak{B}} \mathfrak{D}_{1, 1/2}^{[2, 1]}}(1, 2; 1) = \frac{31}{12}\,2^{1/2}$. -/
theorem gabpdp_two_two_half_one :
    gabpdp 2 2 (1 / 2 : ℂ) 1 2 1 1 = (31 / 12 : ℂ) * (2 : ℂ) ^ (1 / 2 : ℂ) := by
  have hd1 : polyDaeheePoly 2 1 1 = 3 / 4 := by
    rw [polyDaeheePoly_one_right, polyDaeheeNumber_two_one]; norm_num
  have hg0 : genApostolBernoulliPoly 2 (1 / 2 : ℂ) 2 1 0 = (2 : ℂ) ^ (1 / 2 : ℂ) := by
    have h0 := gabpdp_two_two_half_zero
    rwa [eq_2_2, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      Nat.sub_zero, polyDaeheePoly_zero, one_mul, one_mul] at h0
  have hg1 : genApostolBernoulliPoly 2 (1 / 2 : ℂ) 2 1 1 =
      (11 / 6 : ℂ) * (2 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [genApostolBernoulliPoly_def, genApostolBernoulliSeries_def, factorial_mul_coeff_mul,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
      factorial_mul_coeff_rescale_exp, pow_zero, pow_one]
    rw [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, one_mul,
      coeff_one_apostolKernelPow_two_half_one, coeff_zero_eq_constantCoeff_apply,
      ← gabpdp_zero 2 2 (1 / 2 : ℂ) 1 2 1, gabpdp_two_two_half_zero]; ring
  rw [eq_2_2, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    one_mul, polyDaeheePoly_zero, hd1, hg0, hg1]; ring

/-- Non-vanishing of `gabpdp 2 2 (1 / 2 : ℂ) 1 2 1 1` in the fractional-order regime. -/
theorem gabpdp_two_two_half_one_ne_zero :
    gabpdp 2 2 (1 / 2 : ℂ) 1 2 1 1 ≠ 0 := by
  rw [gabpdp_two_two_half_one]
  exact mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))

private lemma isRegularOrder_one_one_two : IsRegularOrder 1 1 2 := by
  rw [isRegularOrder_iff]; exact Or.inl ⟨le_rfl, Or.inr ⟨1, Nat.cast_one.symm⟩⟩

/-- Closed-form degree-$1$ GABPDP at $m = 1, a = 1$ for any Apostol parameter $\lambda \ne 1$:
${_{\mathfrak{B}} \mathfrak{D}_{1, 1}^{[k, 0]}}(\gamma, \eta; \lambda) = \frac{1}{\lambda - 1}$. -/
theorem gabpdp_one_one_of_ne_one (k : ℤ) (γ η : ℂ) {lam : ℂ} (hlam : lam ≠ 1) :
    gabpdp k 1 1 γ η lam 1 = 1 / (lam - 1) := by
  have hb0 : genApostolBernoulliPoly 1 1 η lam 0 = 0 := by
    have h0 := gabpdp_of_ne_one_pos_zero k (m := 1) le_rfl (r := 1) le_rfl γ η hlam
    rwa [Nat.cast_one, eq_2_2, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.cast_one, Nat.sub_zero, polyDaeheePoly_zero, one_mul, one_mul] at h0
  have hk0 : coeff 0 (apostolKernelPow 1 1 lam) = 0 := by
    have h0 := hb0
    rwa [genApostolBernoulliPoly_def, genApostolBernoulliSeries_def, Nat.factorial_zero,
      Nat.cast_one, one_mul, coeff_zero_eq_constantCoeff, map_mul,
      ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_exp, one_mul,
      ← coeff_zero_eq_constantCoeff_apply] at h0
  have hk1 : coeff 1 (apostolKernelPow 1 1 lam) = 1 / (lam - 1) := by
    have hmul := apostolKernelPow_one_mul_denom_pow 1 lam
    rw [Nat.cast_one, pow_one, pow_one] at hmul
    have hc1 := congrArg (coeff 1) hmul
    rw [coeff_X, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton] at hc1
    have hd0 : coeff 0 (PowerSeries.C lam * PowerSeries.exp ℂ - 1) = lam - 1 := by
      rw [coeff_zero_eq_constantCoeff, map_sub, map_mul, constantCoeff_C, constantCoeff_exp,
        mul_one, map_one]
    simp only [Nat.sub_zero, Nat.sub_self, hk0, hd0, zero_mul, zero_add] at hc1
    exact eq_one_div_of_mul_eq_one_right ((mul_comm _ _).trans hc1)
  have hb1 : genApostolBernoulliPoly 1 1 η lam 1 = 1 / (lam - 1) := by
    rw [genApostolBernoulliPoly_def, genApostolBernoulliSeries_def, factorial_mul_coeff_mul,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
      factorial_mul_coeff_rescale_exp, pow_zero, pow_one]
    rw [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, one_mul, hk0, hk1]
    ring
  rw [eq_2_2, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    one_mul, polyDaeheePoly_zero, hb0, hb1, mul_zero, zero_add]

/-- Exact value in the Apostol regime ($k = 2, m = 1, a = 1, \gamma = 1, \eta = 2,
\lambda = 2 \ne 1$): ${_{\mathfrak{B}} \mathfrak{D}_{1, 1}^{[2, 0]}}(1, 2; 2) = 1$. -/
theorem gabpdp_two_one_one_two_one : gabpdp 2 1 1 1 2 2 1 = 1 := by
  rw [gabpdp_one_one_of_ne_one 2 1 2 (by norm_num)]; norm_num

/-- Non-vanishing of `gabpdp 2 1 1 1 2 2 1` in the $\lambda = 2 \ne 1$ Apostol regime. -/
theorem gabpdp_two_one_one_two_one_ne_zero : gabpdp 2 1 1 1 2 2 1 ≠ 0 := by
  rw [gabpdp_two_one_one_two_one]; exact one_ne_zero

private lemma isRegularOrder_zero_half_two : IsRegularOrder 0 (1 / 2 : ℂ) 2 :=
  (isRegularOrder_zero_iff (1 / 2 : ℂ) 2).mpr ⟨two_ne_zero, Or.inl (Complex.ofNat_mem_slitPlane 2)⟩

/-- Exact degree-$0$ value in the $m = 0$ slit-plane fractional-order regime
($k = 1, m = 0, a = 1/2, \gamma = 1, \eta = 2, \lambda = 2$):
${_{\mathfrak{B}} \mathfrak{D}_{0, 1/2}^{[1, -1]}}(1, 2; 2) = (2^{-1})^{1/2}$. -/
theorem gabpdp_one_zero_half_zero :
    gabpdp 1 0 (1 / 2 : ℂ) 1 2 2 0 = (2⁻¹ : ℂ) ^ (1 / 2 : ℂ) := by
  obtain ⟨hlam0, hreg⟩ := (isRegularOrder_zero_iff (1 / 2 : ℂ) 2).mp isRegularOrder_zero_half_two
  rw [gabpdp_zero, apostolKernelPow_zero_left hlam0 hreg, map_mul, constantCoeff_C,
    ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_exp, mul_one]

/-- Non-vanishing of `gabpdp 1 0 (1 / 2 : ℂ) 1 2 2 0` in the $m = 0$ regular regime. -/
theorem gabpdp_one_zero_half_zero_ne_zero :
    gabpdp 1 0 (1 / 2 : ℂ) 1 2 2 0 ≠ 0 := by
  rw [gabpdp_one_zero_half_zero]
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (inv_ne_zero two_ne_zero))

/-- Exact degree-$1$ value in the $m = 0$ slit-plane fractional-order regime
($k = 1, m = 0, a = 1/2, \gamma = 1, \eta = 2, \lambda = 2$):
${_{\mathfrak{B}} \mathfrak{D}_{1, 1/2}^{[1, -1]}}(1, 2; 2) = 2 (2^{-1})^{1/2}$. -/
theorem gabpdp_one_zero_half_one :
    gabpdp 1 0 (1 / 2 : ℂ) 1 2 2 1 = 2 * (2⁻¹ : ℂ) ^ (1 / 2 : ℂ) := by
  obtain ⟨hlam0, hreg⟩ := (isRegularOrder_zero_iff (1 / 2 : ℂ) 2).mp isRegularOrder_zero_half_two
  have hd0 : polyDaeheePoly 1 1 0 = 1 := polyDaeheePoly_zero 1 1
  have hd1 : polyDaeheePoly 1 1 1 = 1 / 2 := by
    rw [polyDaeheePoly_one_right, polyDaeheeNumber_one, daeheeNumber_one]; norm_num
  have hser : genApostolBernoulliSeries 0 (1 / 2 : ℂ) 2 2 =
      PowerSeries.C ((2⁻¹ : ℂ) ^ (1 / 2 : ℂ)) *
        PowerSeries.rescale (3 / 2 : ℂ) (PowerSeries.exp ℂ) := by
    rw [genApostolBernoulliSeries_def, apostolKernelPow_zero_left hlam0 hreg, mul_left_comm,
      PowerSeries.exp_mul_exp_eq_exp_add]
    norm_num
  have hg0 : genApostolBernoulliPoly 0 (1 / 2 : ℂ) 2 2 0 = (2⁻¹ : ℂ) ^ (1 / 2 : ℂ) := by
    have h0 := gabpdp_one_zero_half_zero
    rwa [eq_2_2, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      Nat.sub_zero, polyDaeheePoly_zero, one_mul, one_mul] at h0
  have hg1 : genApostolBernoulliPoly 0 (1 / 2 : ℂ) 2 2 1 =
      (3 / 2 : ℂ) * (2⁻¹ : ℂ) ^ (1 / 2 : ℂ) := by
    have h1 := factorial_mul_coeff_rescale_exp (3 / 2 : ℂ) 1
    rw [genApostolBernoulliPoly_def, hser, coeff_C_mul, mul_left_comm, h1, pow_one]
    ring
  rw [eq_2_2, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    one_mul, hd0, hd1, hg0, hg1]
  ring

/-- Non-vanishing of `gabpdp 1 0 (1 / 2 : ℂ) 1 2 2 1` in the $m = 0$ regular regime. -/
theorem gabpdp_one_zero_half_one_ne_zero :
    gabpdp 1 0 (1 / 2 : ℂ) 1 2 2 1 ≠ 0 := by
  rw [gabpdp_one_zero_half_one]
  exact mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (inv_ne_zero two_ne_zero)))

end Papers.arxiv_2104_02812
