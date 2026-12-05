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

public import Papers.arxiv_2112_09322.RamanujanIdentities

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Ramanujan-Type Corollaries, Hyperbolic Tangent Forms, and Logarithmic Identities

This module formalizes under standard Lean axioms the remaining Section 2 corollaries and $k = 0$
logarithmic identities of Chourasiya, Jamal, and Maji (`arXiv:2112.09322`), building on
`Papers.arxiv_2112_09322.RamanujanIdentities`:

* **Hyperbolic-tangent and $p = 2$ Lerch identities**: the $\tanh$ form of the Malurkar-Berndt
  identity (`malurkar_berndt_tanh_identity`), the closed evaluation of
  $\sum_{n=0}^\infty \tanh((2n+1)\pi/2)/(2n+1)^{4k+3}$ (`tsum_tanh_odd_pi_div_two`), and the
  Fermi-Dirac Lerch analogue for $\zeta(4k+3)(1 - 2^{-(4k+3)})$
  (`lerch_analogue_zeta_four_mul_add_three`);
* **Prime-character Lerch analogue and erratum witness**: the repaired closed formula for
  $L(4k + 3, \chi_1)$ (`lerch_char_analogue`) and the explicit counterexample at $(p, k) = (2, 0)$
  to the printed prefactor $\frac{2^{4k}}{2(p-1)}$ and summation limit $k$
  (`not_lerch_char_analogue_as_printed`);
* **Negative-index and classical Eisenstein identities**: the prime-character identity for negative
  indices $-(k + 1)$ (`ramanujan_char_analogue_neg`), Ramanujan's classical untwisted Eisenstein
  series identity for $k \ge 1$ (`ramanujan_eisenstein_identity`), the weight-$2$ quasimodular
  $k = 0$ identity with the $-1/4$ correction term (`ramanujan_eisenstein_identity_zero`), and the
  counterexample at $k = 0$ without the $-1/4$ term (`not_ramanujan_eisenstein_identity_at_zero`);
* **Weight-$1$ ($k = 0$) logarithmic identities**: the prime-character $k = 0$ logarithmic formula
  (`ramanujan_char_analogue_zero`), its $p = 2$ Fermi-Dirac specialization
  (`dedekind_fermi_dirac_analogue`), and Ramanujan's classical Dedekind $\eta$-logarithm
  transformation identity (`dedekind_eta_log_identity`).

## Main declarations

In `namespace Papers.arxiv_2112_09322`:
* `malurkar_berndt_tanh_identity`, `tsum_tanh_odd_pi_div_two`,
  `lerch_analogue_zeta_four_mul_add_three`.
* `lerch_char_analogue`, `not_lerch_char_analogue_as_printed`.
* `ramanujan_char_analogue_neg`, `ramanujan_eisenstein_identity`,
  `ramanujan_eisenstein_identity_zero`, `not_ramanujan_eisenstein_identity_at_zero`.
* `ramanujan_char_analogue_zero`, `dedekind_fermi_dirac_analogue`, `dedekind_eta_log_identity`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09322`):
* Section 2, Remark 2 (`\label{Ramana}`, Eq. (2.2)): `malurkar_berndt_tanh_identity`.
* Section 2, Corollary 2.2 (`\label{tan particular case}`, Eq. (2.3)
  `\label{Tan particular case}`) and Eq. (2.4):
  `tsum_tanh_odd_pi_div_two`, `lerch_analogue_zeta_four_mul_add_three`.
* Section 2, Corollary 2.4 (`\label{cor_gen_lerch_analogue}`, Eq. (2.7)
  `\label{eqn_gen_lerch_analogue}`): `lerch_char_analogue`, `not_lerch_char_analogue_as_printed`.
* Section 2, Corollary 2.5 and Eq. (2.8): `ramanujan_char_analogue_neg`,
  `ramanujan_eisenstein_identity`,
  `ramanujan_eisenstein_identity_zero`, `not_ramanujan_eisenstein_identity_at_zero`.
* Section 2, Theorem 2.6 (`\label{thm_k=0}`, Eq. (2.9) `\label{identity_k_0}`):
  `ramanujan_char_analogue_zero`.
* Section 2, Corollary 2.7 (`\label{analogous to Dedekind}`, Eq. (2.10)):
  `dedekind_fermi_dirac_analogue`.
* Section 2, Remark (`\label{Dedekind}`, Eq. (2.11)): `dedekind_eta_log_identity`.

## Formalization Notes

* In `arXiv:2112.09322`, Corollary 2.4 (`main.tex`, lines 307--314, Eq. (2.7)) is obtained by
  setting $\alpha = \beta = \pi / p$ and replacing $k$ with $2k + 1$ in Theorem 2.3. In the printed
  display, the finite sum retains upper limit $k$ rather than $2k + 1$ and writes the prefactor
  $\frac{2^{4k}}{2(p - 1)}$ rather than $\frac{2^{4k + 2}}{p - 1}$. The theorem
  `not_lerch_char_analogue_as_printed` verifies at $(p, k) = (2, 0)$ that the printed equality does
  not hold, while `lerch_char_analogue` proves the intended formula for all primes $p$ and integers
  $k \ge 0$ (agreeing at $p = 2$ with Eq. (2.4), `lerch_analogue_zeta_four_mul_add_three`).
* In `arXiv:2112.09322`, the remark following Corollary 2.5 (`main.tex`, lines 335--338,
  Eq. (2.8)) writes "Let $k \ge 0$ be a positive integer" before stating Ramanujan's classical
  untwisted Eisenstein series identity without a quasimodular correction term. That identity holds
  for all positive integers $k \ge 1$ (`ramanujan_eisenstein_identity`), whereas at $k = 0$ the
  weight-$2$ transformation of $E_2$ contributes an additional $-1/4$ term on the right-hand side
  (`ramanujan_eisenstein_identity_zero`, with `not_ramanujan_eisenstein_identity_at_zero`
  witnessing the $k = 0$ discrepancy at $\alpha = \beta = \pi$).
-/

@[expose] public section

namespace Papers.arxiv_2112_09322

open Finset

/-! ### Section 1: Hyperbolic-tangent form and $p = 2$ Fermi-Dirac Lerch evaluation -/

private lemma real_tanh_eq_one_sub_two_div (u : ℝ) :
    Real.tanh u = 1 - 2 / (Real.exp (2 * u) + 1) := by
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hcosh_pos : 0 < Real.exp u + Real.exp (-u) := add_pos hexp_pos (Real.exp_pos (-u))
  have hden_pos : 0 < Real.exp (2 * u) + 1 := add_pos (Real.exp_pos _) zero_lt_one
  have hc : (Real.tanh u : ℂ) = ((1 - 2 / (Real.exp (2 * u) + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tanh, Complex.tanh, Complex.sinh, Complex.cosh]
    have h1 : (Real.exp (2 * u) : ℂ) = (Real.exp u : ℂ) ^ 2 := by
      rw [show 2 * u = u + u by ring, Real.exp_add]; push_cast; ring
    have h2 : (Real.exp (-u) : ℂ) = ((Real.exp u : ℂ))⁻¹ := by
      rw [Real.exp_neg]; push_cast; rfl
    have he0 : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hexp_pos.ne'
    have hc0 : (Real.exp u : ℂ) + ((Real.exp u : ℂ))⁻¹ ≠ 0 := by
      rw [← h2]; exact_mod_cast hcosh_pos.ne'
    have hd0 : (Real.exp u : ℂ) ^ 2 + 1 ≠ 0 := by
      rw [← h1]; exact_mod_cast hden_pos.ne'
    have hcexp : Complex.exp (2 * (u : ℂ)) = (Real.exp u : ℂ) ^ 2 := by
      rw [show 2 * (u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, h1]
    have hneg_exp : Complex.exp (-(u : ℂ)) = ((Real.exp u : ℂ))⁻¹ := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, h2]
    have hpos_exp : Complex.exp (u : ℂ) = (Real.exp u : ℂ) := (Complex.ofReal_exp u).symm
    push_cast
    rw [hpos_exp, hneg_exp, hcexp]
    field_simp [he0, hc0, hd0]
    ring
  exact Complex.ofReal_injective hc

private lemma tsum_odd_inv_pow_eq_zeta {m : ℕ} (hm : 3 ≤ m) :
    (∑' n : ℕ, (1 : ℂ) / (2 * (n : ℂ) + 1) ^ m) =
      riemannZeta (m : ℂ) * (1 - 1 / (2 : ℂ) ^ m) := by
  have hm1 : 1 < m := by omega
  have hsum_real : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ m := by
    simpa only [one_div] using Real.summable_nat_pow_inv.mpr hm1
  have hsum_c : Summable fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ m :=
    Summable.of_norm <| hsum_real.congr fun n ↦ by simp [norm_pow]
  have heven_sum : Summable fun k : ℕ ↦ (1 : ℂ) / ((2 * k : ℕ) : ℂ) ^ m :=
    hsum_c.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd_sum : Summable fun k : ℕ ↦ (1 : ℂ) / ((2 * k + 1 : ℕ) : ℂ) ^ m :=
    hsum_c.comp_injective fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  have hsplit : (∑' k : ℕ, (1 : ℂ) / ((2 * k : ℕ) : ℂ) ^ m) +
      (∑' k : ℕ, (1 : ℂ) / ((2 * k + 1 : ℕ) : ℂ) ^ m) = riemannZeta (m : ℂ) := by
    have ht := tsum_even_add_odd (f := fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ m) heven_sum hodd_sum
    have hzeta := zeta_nat_eq_tsum_of_gt_one hm1
    exact ht.trans hzeta.symm
  have heven_eval : (∑' k : ℕ, (1 : ℂ) / ((2 * k : ℕ) : ℂ) ^ m) =
      (1 / (2 : ℂ) ^ m) * riemannZeta (m : ℂ) := by
    rw [zeta_nat_eq_tsum_of_gt_one hm1, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [Nat.cast_mul, Nat.cast_two, mul_pow, one_div_mul_one_div]
  have hodd_cast : (∑' k : ℕ, (1 : ℂ) / ((2 * k + 1 : ℕ) : ℂ) ^ m) =
      ∑' k : ℕ, (1 : ℂ) / (2 * (k : ℂ) + 1) ^ m :=
    tsum_congr fun k ↦ by push_cast; rfl
  rw [heven_eval, hodd_cast] at hsplit
  have hsub := eq_sub_of_add_eq' hsplit
  rw [hsub]
  ring

private lemma summable_inv_odd_sq_cor : Summable fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1) ^ 2 := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr one_lt_two)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun n ↦ ?_
  have h1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  simpa only [one_div] using inv_anti₀ (by positivity) hle

/-- **Hyperbolic-tangent form of the Malurkar-Berndt identity**: for any positive real numbers
$\alpha, \beta > 0$ satisfying $\alpha \beta = \pi^2 / 4$ and any integer $k \ge 1$,
$$(4\alpha)^{-k} \sum_{n=0}^\infty \frac{\tanh((2n + 1)\alpha)}{(2n + 1)^{2k+1}}
  - (-4\beta)^{-k} \sum_{n=0}^\infty \frac{\tanh((2n + 1)\beta)}{(2n + 1)^{2k+1}}
  = 2 \sum_{j=1}^k (-1)^{j-1}(2^{2j} - 1)(2^{2k+2-2j} - 1)\,
      \frac{B_{2j}}{(2j)!}\,\frac{B_{2k+2-2j}}{(2k+2-2j)!}\,\alpha^{k+1-j}\beta^j.$$ -/
theorem malurkar_berndt_tanh_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2 / 4) {k : ℕ} (hk : 1 ≤ k) :
    (4 * α) ^ (-(k : ℤ)) *
        (∑' n : ℕ, Real.tanh ((2 * (n : ℝ) + 1) * α) / (2 * (n : ℝ) + 1) ^ (2 * k + 1)) -
      (-4 * β) ^ (-(k : ℤ)) *
        (∑' n : ℕ, Real.tanh ((2 * (n : ℝ) + 1) * β) / (2 * (n : ℝ) + 1) ^ (2 * k + 1)) =
      2 * ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j - 1) * ((2 : ℝ) ^ (2 * j) - 1) * ((2 : ℝ) ^ (2 * k + 2 - 2 * j) - 1) *
          ((bernoulli (2 * j) : ℝ) / (2 * j).factorial) *
          ((bernoulli (2 * k + 2 - 2 * j) : ℝ) / (2 * k + 2 - 2 * j).factorial) *
          α ^ (k + 1 - j) * β ^ j := by
  have htanh_tsum : ∀ {x : ℝ}, 0 < x →
      (((∑' n : ℕ, Real.tanh ((2 * (n : ℝ) + 1) * x) /
          (2 * (n : ℝ) + 1) ^ (2 * k + 1)) : ℝ) : ℂ) =
        2 * ((1 / 2 : ℂ) * riemannZeta (2 * (k : ℂ) + 1) * (1 - (2 : ℂ) ^ (-(2 * (k : ℤ) + 1))) -
          ∑' n : ℕ, ((2 * (n : ℂ) + 1) ^ (-(2 * (k : ℤ) + 1))) /
            (Complex.exp (2 * (2 * (n : ℂ) + 1) * (x : ℂ)) + 1)) := by
    intro x hx
    have hs1_real : Summable fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1) ^ (2 * k + 1) := by
      refine summable_inv_odd_sq_cor.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      have hge1 : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hge1 (by omega))
    have hs2_real : Summable fun n : ℕ ↦
        2 / ((2 * (n : ℝ) + 1) ^ (2 * k + 1) * (Real.exp (2 * (2 * (n : ℝ) + 1) * x) + 1)) := by
      refine (hs1_real.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      have hexp : 1 ≤ Real.exp (2 * (2 * (n : ℝ) + 1) * x) + 1 := by
        linarith [Real.exp_pos (2 * (2 * (n : ℝ) + 1) * x)]
      calc 2 / ((2 * (n : ℝ) + 1) ^ (2 * k + 1) * (Real.exp (2 * (2 * (n : ℝ) + 1) * x) + 1))
          ≤ 2 / ((2 * (n : ℝ) + 1) ^ (2 * k + 1) * 1) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hexp (by positivity))
        _ = 2 * (1 / (2 * (n : ℝ) + 1) ^ (2 * k + 1)) := by ring
    have hterm : ∀ n : ℕ,
        Real.tanh ((2 * (n : ℝ) + 1) * x) / (2 * (n : ℝ) + 1) ^ (2 * k + 1) =
          1 / (2 * (n : ℝ) + 1) ^ (2 * k + 1) -
            2 / ((2 * (n : ℝ) + 1) ^ (2 * k + 1) *
              (Real.exp (2 * (2 * (n : ℝ) + 1) * x) + 1)) := fun n ↦ by
      rw [real_tanh_eq_one_sub_two_div,
        show 2 * ((2 * (n : ℝ) + 1) * x) = 2 * (2 * (n : ℝ) + 1) * x by ring,
        sub_div, div_div, mul_comm (Real.exp (2 * (2 * (n : ℝ) + 1) * x) + 1)]
    rw [funext hterm, Summable.tsum_sub hs1_real hs2_real, Complex.ofReal_sub,
      Complex.ofReal_tsum, Complex.ofReal_tsum]
    have hc1 : (∑' n : ℕ, ((1 / (2 * (n : ℝ) + 1) ^ (2 * k + 1) : ℝ) : ℂ)) =
        riemannZeta (2 * (k : ℂ) + 1) * (1 - (2 : ℂ) ^ (-(2 * (k : ℤ) + 1))) := by
      have hodd := tsum_odd_inv_pow_eq_zeta (m := 2 * k + 1) (by omega)
      rw [show ((2 * k + 1 : ℕ) : ℂ) = 2 * (k : ℂ) + 1 by push_cast; ring,
        show (1 / (2 : ℂ) ^ (2 * k + 1)) = (2 : ℂ) ^ (-(2 * (k : ℤ) + 1)) by
          rw [show (-(2 * (k : ℤ) + 1)) = -((2 * k + 1 : ℕ) : ℤ) by omega,
            zpow_neg, zpow_natCast, one_div]] at hodd
      rw [← hodd]
      exact tsum_congr fun n ↦ by push_cast; rfl
    have hc2 : (∑' n : ℕ,
          ((2 / ((2 * (n : ℝ) + 1) ^ (2 * k + 1) *
            (Real.exp (2 * (2 * (n : ℝ) + 1) * x) + 1)) : ℝ) : ℂ)) =
        2 * ∑' n : ℕ, ((2 * (n : ℂ) + 1) ^ (-(2 * (k : ℤ) + 1))) /
          (Complex.exp (2 * (2 * (n : ℂ) + 1) * (x : ℂ)) + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [show (-(2 * (k : ℤ) + 1)) = -((2 * k + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast,
        show 2 * (2 * (n : ℂ) + 1) * (x : ℂ) = ((2 * (2 * (n : ℝ) + 1) * x : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_exp]
      push_cast
      rw [div_eq_mul_inv, mul_inv, mul_comm ((2 * (n : ℂ) + 1) ^ (2 * k + 1))⁻¹]
      ring
    rw [hc1, hc2]; ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_zpow,
    Complex.ofReal_zpow, htanh_tsum hα, htanh_tsum hβ]
  push_cast
  have hmb := malurkar_berndt_ramanujan_identity_pos hα hβ hαβ hk
  linear_combination 2 * hmb

/-- **Closed evaluation of $\sum_{n=0}^\infty \frac{\tanh((2n+1)\pi/2)}{(2n+1)^{4k+3}}$**: for every
integer $k \ge 0$,
$$\sum_{n=0}^\infty \frac{\tanh\!\bigl((2n + 1)\frac{\pi}{2}\bigr)}{(2n + 1)^{4k+3}}
  = \frac{\pi^{4k+3}}{2} \sum_{j=1}^{2k+1} (-1)^{j-1}(2^{2j} - 1)(2^{4k+4-2j} - 1)\,
      \frac{B_{2j}}{(2j)!}\,\frac{B_{4k+4-2j}}{(4k+4-2j)!}.$$ -/
theorem tsum_tanh_odd_pi_div_two (k : ℕ) :
    (∑' n : ℕ,
      Real.tanh ((2 * (n : ℝ) + 1) * (Real.pi / 2)) / (2 * (n : ℝ) + 1) ^ (4 * k + 3)) =
    Real.pi ^ (4 * k + 3) / 2 *
      ∑ j ∈ Finset.Icc 1 (2 * k + 1),
        (-1 : ℝ) ^ (j - 1) * ((2 : ℝ) ^ (2 * j) - 1) *
          ((2 : ℝ) ^ (4 * k + 4 - 2 * j) - 1) *
          ((bernoulli (2 * j) : ℝ) / (2 * j).factorial) *
          ((bernoulli (4 * k + 4 - 2 * j) : ℝ) / (4 * k + 4 - 2 * j).factorial) := by
  have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hprod : (Real.pi / 2) * (Real.pi / 2) = Real.pi ^ 2 / 4 := by ring
  have hk1 : 1 ≤ 2 * k + 1 := by omega
  have h := malurkar_berndt_tanh_identity hpi2 hpi2 hprod hk1
  have h4 : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
  have hn4 : -4 * (Real.pi / 2) = -(2 * Real.pi) := by ring
  have hodd : (-(2 * Real.pi)) ^ (-((2 * k + 1 : ℕ) : ℤ)) =
      -((2 * Real.pi) ^ (-((2 * k + 1 : ℕ) : ℤ))) := by
    have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
      show -(2 * Real.pi) = (-1 : ℝ) * (2 * Real.pi) by ring,
      mul_pow, ho.neg_one_pow, neg_one_mul, inv_neg]
  rw [h4, hn4, hodd, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega,
    show 2 * (2 * k + 1) + 2 = 4 * k + 4 by omega] at h
  have htwo : ∀ A : ℝ, A - (-A) = 2 * A := fun A ↦ by ring
  rw [neg_mul, htwo] at h
  have h2pi_ne : 2 * Real.pi ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  have hmul := congrArg ((1 / 2 : ℝ) * (2 * Real.pi) ^ (2 * k + 1) * ·) h
  have hlhs : (1 / 2 : ℝ) * (2 * Real.pi) ^ (2 * k + 1) *
      (2 * ((2 * Real.pi) ^ (-((2 * k + 1 : ℕ) : ℤ)) *
        ∑' n : ℕ,
          Real.tanh ((2 * (n : ℝ) + 1) * (Real.pi / 2)) / (2 * (n : ℝ) + 1) ^ (4 * k + 3))) =
      ∑' n : ℕ,
        Real.tanh ((2 * (n : ℝ) + 1) * (Real.pi / 2)) / (2 * (n : ℝ) + 1) ^ (4 * k + 3) := by
    rw [zpow_neg, zpow_natCast, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc _ (1 / 2 : ℝ) 2,
      one_div_mul_cancel two_ne_zero, mul_one, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h2pi_ne), one_mul]
  have hrhs : (1 / 2 : ℝ) * (2 * Real.pi) ^ (2 * k + 1) *
      (2 * ∑ j ∈ Finset.Icc 1 (2 * k + 1),
        (-1 : ℝ) ^ (j - 1) * ((2 : ℝ) ^ (2 * j) - 1) *
          ((2 : ℝ) ^ (4 * k + 4 - 2 * j) - 1) *
          ((bernoulli (2 * j) : ℝ) / (2 * j).factorial) *
          ((bernoulli (4 * k + 4 - 2 * j) : ℝ) / (4 * k + 4 - 2 * j).factorial) *
          (Real.pi / 2) ^ (2 * k + 1 + 1 - j) * (Real.pi / 2) ^ j) =
      Real.pi ^ (4 * k + 3) / 2 *
        ∑ j ∈ Finset.Icc 1 (2 * k + 1),
          (-1 : ℝ) ^ (j - 1) * ((2 : ℝ) ^ (2 * j) - 1) *
            ((2 : ℝ) ^ (4 * k + 4 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℝ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℝ) / (4 * k + 4 - 2 * j).factorial) := by
    rw [← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc _ (1 / 2 : ℝ) 2,
      one_div_mul_cancel two_ne_zero, mul_one, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ 2 * k + 1 := (Finset.mem_Icc.mp hj).2
    have hpow_comb : (2 * Real.pi) ^ (2 * k + 1) *
        ((Real.pi / 2) ^ (2 * k + 1 + 1 - j) * (Real.pi / 2) ^ j) =
        Real.pi ^ (4 * k + 3) / 2 := by
      rw [← pow_add, show 2 * k + 1 + 1 - j + j = (2 * k + 1) + 1 by omega,
        pow_succ (Real.pi / 2), ← mul_assoc, ← mul_pow,
        show (2 * Real.pi) * (Real.pi / 2) = Real.pi ^ 2 by ring,
        ← pow_mul, show 2 * (2 * k + 1) = 4 * k + 2 by omega]
      ring
    calc (2 * Real.pi) ^ (2 * k + 1) *
          ((-1 : ℝ) ^ (j - 1) * ((2 : ℝ) ^ (2 * j) - 1) *
            ((2 : ℝ) ^ (4 * k + 4 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℝ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℝ) / (4 * k + 4 - 2 * j).factorial) *
            (Real.pi / 2) ^ (2 * k + 1 + 1 - j) * (Real.pi / 2) ^ j)
        = ((2 * Real.pi) ^ (2 * k + 1) *
            ((Real.pi / 2) ^ (2 * k + 1 + 1 - j) * (Real.pi / 2) ^ j)) *
          ((-1 : ℝ) ^ (j - 1) * ((2 : ℝ) ^ (2 * j) - 1) *
            ((2 : ℝ) ^ (4 * k + 4 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℝ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℝ) / (4 * k + 4 - 2 * j).factorial)) := by ring
      _ = _ := by rw [hpow_comb]
  rwa [hlhs, hrhs] at hmul

/-- **Fermi-Dirac Lerch-type formula for $\zeta(4k + 3)$**: for every integer $k \ge 0$,
$$\zeta(4k + 3)\!\left(1 - \frac{1}{2^{4k+3}}\right)
  = \frac{\pi^{4k+3}}{2} \sum_{j=1}^{2k+1} (-1)^{j+1}(2^{2j} - 1)(2^{4k+4-2j} - 1)\,
      \frac{B_{2j}}{(2j)!}\,\frac{B_{4k+4-2j}}{(4k+4-2j)!}
    + 2 \sum_{n=0}^\infty \frac{(2n + 1)^{-(4k+3)}}{e^{(2n+1)\pi} + 1}.$$ -/
theorem lerch_analogue_zeta_four_mul_add_three (k : ℕ) :
    riemannZeta (4 * (k : ℂ) + 3) * (1 - 1 / (2 : ℂ) ^ (4 * k + 3)) =
      ((Real.pi : ℂ) ^ (4 * k + 3) / 2) *
        (∑ j ∈ Finset.Icc 1 (2 * k + 1),
          (-1 : ℂ) ^ (j + 1) * ((2 : ℂ) ^ (2 * j) - 1) *
            ((2 : ℂ) ^ (4 * k + 4 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial)) +
      2 * ∑' n : ℕ,
        ((2 * (n : ℂ) + 1) ^ (-(4 * (k : ℤ) + 3))) /
          (Complex.exp ((2 * (n : ℂ) + 1) * Real.pi) + 1) := by
  have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hprod : (Real.pi / 2) * (Real.pi / 2) = Real.pi ^ 2 / 4 := by ring
  have hk1 : 1 ≤ 2 * k + 1 := by omega
  have h := malurkar_berndt_ramanujan_identity_pos hpi2 hpi2 hprod hk1
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi0 : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi0
  have h4 : (4 : ℂ) * (((Real.pi / 2 : ℝ) : ℂ)) = 2 * (Real.pi : ℂ) := by push_cast; ring
  have hn4 : (-4 : ℂ) * (((Real.pi / 2 : ℝ) : ℂ)) = -(2 * (Real.pi : ℂ)) := by push_cast; ring
  have hodd : (-(2 * (Real.pi : ℂ))) ^ (-((2 * k + 1 : ℕ) : ℤ)) =
      -((2 * (Real.pi : ℂ)) ^ (-((2 * k + 1 : ℕ) : ℤ))) := by
    have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
      show -(2 * (Real.pi : ℂ)) = (-1 : ℂ) * (2 * (Real.pi : ℂ)) by ring,
      mul_pow, ho.neg_one_pow, neg_one_mul, inv_neg]
  have hz_arg : (2 : ℂ) * ((2 * k + 1 : ℕ) : ℂ) + 1 = 4 * (k : ℂ) + 3 := by push_cast; ring
  have h2pow : (2 : ℂ) ^ (-(2 * ((2 * k + 1 : ℕ) : ℤ) + 1)) = 1 / (2 : ℂ) ^ (4 * k + 3) := by
    rw [show (-(2 * ((2 * k + 1 : ℕ) : ℤ) + 1)) = -((4 * k + 3 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, one_div]
  have hser : (∑' n : ℕ,
        ((2 * (n : ℂ) + 1) ^ (-(2 * ((2 * k + 1 : ℕ) : ℤ) + 1))) /
          (Complex.exp (2 * (2 * (n : ℂ) + 1) * (((Real.pi / 2 : ℝ) : ℂ))) + 1)) =
      ∑' n : ℕ,
        ((2 * (n : ℂ) + 1) ^ (-(4 * (k : ℤ) + 3))) /
          (Complex.exp ((2 * (n : ℂ) + 1) * Real.pi) + 1) :=
    tsum_congr fun n ↦ by
      rw [show (-(2 * ((2 * k + 1 : ℕ) : ℤ) + 1)) = -(4 * (k : ℤ) + 3) by omega]
      congr 2
      rw [Complex.ofReal_div, Complex.ofReal_ofNat]
      ring_nf
  rw [h4, hn4, hodd, hz_arg, h2pow, hser, show 2 * (2 * k + 1) + 2 = 4 * k + 4 by omega] at h
  have htwo : ∀ A : ℂ, A - (-A) = 2 * A := fun A ↦ by ring
  rw [neg_mul, htwo] at h
  have hmul := congrArg ((2 * (Real.pi : ℂ)) ^ (2 * k + 1) * ·) h
  have hlhs : (2 * (Real.pi : ℂ)) ^ (2 * k + 1) *
      (2 * ((2 * (Real.pi : ℂ)) ^ (-((2 * k + 1 : ℕ) : ℤ)) *
        ((1 / 2 : ℂ) * riemannZeta (4 * (k : ℂ) + 3) * (1 - 1 / (2 : ℂ) ^ (4 * k + 3)) -
          ∑' n : ℕ,
            ((2 * (n : ℂ) + 1) ^ (-(4 * (k : ℤ) + 3))) /
              (Complex.exp ((2 * (n : ℂ) + 1) * Real.pi) + 1)))) =
      riemannZeta (4 * (k : ℂ) + 3) * (1 - 1 / (2 : ℂ) ^ (4 * k + 3)) -
        2 * ∑' n : ℕ,
          ((2 * (n : ℂ) + 1) ^ (-(4 * (k : ℤ) + 3))) /
            (Complex.exp ((2 * (n : ℂ) + 1) * Real.pi) + 1) := by
    rw [zpow_neg, zpow_natCast]
    field_simp [pow_ne_zero _ h2pi0]
  have hrhs : (2 * (Real.pi : ℂ)) ^ (2 * k + 1) *
      (∑ j ∈ Finset.Icc 1 (2 * k + 1),
        (-1 : ℂ) ^ (j - 1) * ((2 : ℂ) ^ (2 * j) - 1) *
          ((2 : ℂ) ^ (4 * k + 4 - 2 * j) - 1) *
          ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
          ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial) *
          (((Real.pi / 2 : ℝ) : ℂ)) ^ (2 * k + 1 + 1 - j) * (((Real.pi / 2 : ℝ) : ℂ)) ^ j) =
      ((Real.pi : ℂ) ^ (4 * k + 3) / 2) *
        ∑ j ∈ Finset.Icc 1 (2 * k + 1),
          (-1 : ℂ) ^ (j + 1) * ((2 : ℂ) ^ (2 * j) - 1) *
            ((2 : ℂ) ^ (4 * k + 4 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hsign : (-1 : ℂ) ^ (j + 1) = (-1 : ℂ) ^ (j - 1) := by
      rw [show j + 1 = (j - 1) + 2 by omega, pow_add]; norm_num
    have hpow_comb : (2 * (Real.pi : ℂ)) ^ (2 * k + 1) *
        ((((Real.pi / 2 : ℝ) : ℂ)) ^ (2 * k + 1 + 1 - j) * (((Real.pi / 2 : ℝ) : ℂ)) ^ j) =
        (Real.pi : ℂ) ^ (4 * k + 3) / 2 := by
      rw [← pow_add, show 2 * k + 1 + 1 - j + j = (2 * k + 1) + 1 by omega]
      push_cast
      rw [pow_succ ((Real.pi : ℂ) / 2) (2 * k + 1)]
      calc (2 * (Real.pi : ℂ)) ^ (2 * k + 1) *
            (((Real.pi : ℂ) / 2) ^ (2 * k + 1) * ((Real.pi : ℂ) / 2))
          = ((2 * (Real.pi : ℂ)) * ((Real.pi : ℂ) / 2)) ^ (2 * k + 1) * ((Real.pi : ℂ) / 2) := by
            rw [← mul_assoc, ← mul_pow]
        _ = ((Real.pi : ℂ) ^ 2) ^ (2 * k + 1) * ((Real.pi : ℂ) / 2) := by
            rw [show (2 * (Real.pi : ℂ)) * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) ^ 2 by ring]
        _ = (Real.pi : ℂ) ^ (4 * k + 3) / 2 := by
            rw [← pow_mul, show 2 * (2 * k + 1) = 4 * k + 2 by omega]; ring
    rw [hsign]
    calc (2 * (Real.pi : ℂ)) ^ (2 * k + 1) *
          ((-1 : ℂ) ^ (j - 1) * ((2 : ℂ) ^ (2 * j) - 1) *
            ((2 : ℂ) ^ (4 * k + 4 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial) *
            (((Real.pi / 2 : ℝ) : ℂ)) ^ (2 * k + 1 + 1 - j) * (((Real.pi / 2 : ℝ) : ℂ)) ^ j)
        = ((2 * (Real.pi : ℂ)) ^ (2 * k + 1) *
            ((((Real.pi / 2 : ℝ) : ℂ)) ^ (2 * k + 1 + 1 - j) *
              (((Real.pi / 2 : ℝ) : ℂ)) ^ j)) *
          ((-1 : ℂ) ^ (j - 1) * ((2 : ℂ) ^ (2 * j) - 1) *
            ((2 : ℂ) ^ (4 * k + 4 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial)) := by ring
      _ = _ := by rw [hpow_comb]
  rw [hlhs, hrhs] at hmul
  linear_combination hmul

/-! ### Section 2: Prime-character Lerch analogue and $(p, k) = (2, 0)$ counterexample -/

/-- **Prime-character Lerch-type identity for $L(4k + 3, \chi_1)$**: for any prime $p$ and integer
$k \ge 0$,
$$L(4k + 3, \chi_1) = \frac{2}{p - 1} \sum_{n=1}^\infty
    a_n \left(\sum_{d \mid n} \frac{\chi_1(d)}{d^{4k+3}}\right) e^{-2n\pi / p}
  + \frac{2^{4k+2}}{p - 1}\!\left(\frac{\pi}{p}\right)^{4k+3}
    \sum_{j=1}^{2k+1} (-1)^{j-1}(p^{2j} - 1)(p^{4k+4-2j} - 1)\,
      \frac{B_{2j}}{(2j)!}\,\frac{B_{4k+4-2j}}{(4k+4-2j)!}.$$ -/
theorem lerch_char_analogue {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (1 : DirichletCharacter ℂ p).LFunction (4 * (k : ℂ) + 3) =
      (2 / ((p : ℂ) - 1)) *
        (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
          (∑ d ∈ (n : ℕ).divisors,
            (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (4 * k + 3)) *
          Complex.exp (-(2 * (n : ℂ) * Real.pi / (p : ℂ)))) +
      ((2 : ℂ) ^ (4 * k + 2) / ((p : ℂ) - 1)) * ((Real.pi : ℂ) / (p : ℂ)) ^ (4 * k + 3) *
        ∑ j ∈ Finset.Icc 1 (2 * k + 1),
          (-1 : ℂ) ^ (j - 1) * ((p : ℂ) ^ (2 * j) - 1) *
            ((p : ℂ) ^ (4 * k + 4 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpm1 : ((p : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpip_pos : 0 < Real.pi / (p : ℝ) := div_pos Real.pi_pos hp_pos
  have hprod : (Real.pi / (p : ℝ)) * (Real.pi / (p : ℝ)) = Real.pi ^ 2 / (p : ℝ) ^ 2 := by ring
  have hk1 : 1 ≤ 2 * k + 1 := by omega
  have h := ramanujan_char_analogue_pos (p := p) hpip_pos hpip_pos hprod hk1
  have h4 : (4 : ℂ) * (((Real.pi / (p : ℝ) : ℝ) : ℂ)) = 4 * (Real.pi : ℂ) / (p : ℂ) := by
    push_cast; ring
  have hn4 : (-4 : ℂ) * (((Real.pi / (p : ℝ) : ℝ) : ℂ)) = -(4 * (Real.pi : ℂ) / (p : ℂ)) := by
    push_cast; ring
  have hodd : (-(4 * (Real.pi : ℂ) / (p : ℂ))) ^ (-((2 * k + 1 : ℕ) : ℤ)) =
      -((4 * (Real.pi : ℂ) / (p : ℂ)) ^ (-((2 * k + 1 : ℕ) : ℤ))) := by
    have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
      show -(4 * (Real.pi : ℂ) / (p : ℂ)) = (-1 : ℂ) * (4 * (Real.pi : ℂ) / (p : ℂ)) by ring,
      mul_pow, ho.neg_one_pow, neg_one_mul, inv_neg]
  have hz_arg : (2 : ℂ) * ((2 * k + 1 : ℕ) : ℂ) + 1 = 4 * (k : ℂ) + 3 := by push_cast; ring
  have hser : (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors,
          (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * (2 * k + 1) + 1)) *
        Complex.exp (-2 * (n : ℂ) * (((Real.pi / (p : ℝ) : ℝ) : ℂ)))) =
      ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors,
          (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (4 * k + 3)) *
        Complex.exp (-(2 * (n : ℂ) * Real.pi / (p : ℂ))) :=
    tsum_congr fun n ↦ by
      rw [show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega]
      congr 2; push_cast; ring
  rw [h4, hn4, hodd, hz_arg, hser, show 2 * (2 * k + 1) + 2 = 4 * k + 4 by omega] at h
  have htwo : ∀ A : ℂ, A - (-A) = 2 * A := fun A ↦ by ring
  rw [neg_mul, htwo] at h
  have h4pip_ne : 4 * (Real.pi : ℂ) / (p : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) hpi0) hp0
  have hmul := congrArg (((4 * (Real.pi : ℂ) / (p : ℂ)) ^ (2 * k + 1) / ((p : ℂ) - 1)) * ·) h
  have hlhs : ((4 * (Real.pi : ℂ) / (p : ℂ)) ^ (2 * k + 1) / ((p : ℂ) - 1)) *
      (2 * ((4 * (Real.pi : ℂ) / (p : ℂ)) ^ (-((2 * k + 1 : ℕ) : ℤ)) *
        (((p : ℂ) - 1) / 2 * (1 : DirichletCharacter ℂ p).LFunction (4 * (k : ℂ) + 3) -
          ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
            (∑ d ∈ (n : ℕ).divisors,
              (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (4 * k + 3)) *
            Complex.exp (-(2 * (n : ℂ) * Real.pi / (p : ℂ)))))) =
      (1 : DirichletCharacter ℂ p).LFunction (4 * (k : ℂ) + 3) -
        (2 / ((p : ℂ) - 1)) *
          ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
            (∑ d ∈ (n : ℕ).divisors,
              (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (4 * k + 3)) *
            Complex.exp (-(2 * (n : ℂ) * Real.pi / (p : ℂ))) := by
    rw [zpow_neg, zpow_natCast]
    have hpow0 : (4 * (Real.pi : ℂ) / (p : ℂ)) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ h4pip_ne
    field_simp [hpow0, hpm1]
  have hrhs : ((4 * (Real.pi : ℂ) / (p : ℂ)) ^ (2 * k + 1) / ((p : ℂ) - 1)) *
      (∑ j ∈ Finset.Icc 1 (2 * k + 1),
        (-1 : ℂ) ^ (j - 1) * ((p : ℂ) ^ (2 * j) - 1) *
          ((p : ℂ) ^ (4 * k + 4 - 2 * j) - 1) *
          ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
          ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial) *
          (((Real.pi / (p : ℝ) : ℝ) : ℂ)) ^ (2 * k + 1 + 1 - j) *
          (((Real.pi / (p : ℝ) : ℝ) : ℂ)) ^ j) =
      ((2 : ℂ) ^ (4 * k + 2) / ((p : ℂ) - 1)) * ((Real.pi : ℂ) / (p : ℂ)) ^ (4 * k + 3) *
        ∑ j ∈ Finset.Icc 1 (2 * k + 1),
          (-1 : ℂ) ^ (j - 1) * ((p : ℂ) ^ (2 * j) - 1) *
            ((p : ℂ) ^ (4 * k + 4 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ 2 * k + 1 := (Finset.mem_Icc.mp hj).2
    have hpow_comb : ((4 * (Real.pi : ℂ) / (p : ℂ)) ^ (2 * k + 1) / ((p : ℂ) - 1)) *
        ((((Real.pi / (p : ℝ) : ℝ) : ℂ)) ^ (2 * k + 1 + 1 - j) *
          (((Real.pi / (p : ℝ) : ℝ) : ℂ)) ^ j) =
        ((2 : ℂ) ^ (4 * k + 2) / ((p : ℂ) - 1)) * ((Real.pi : ℂ) / (p : ℂ)) ^ (4 * k + 3) := by
      rw [← pow_add, show 2 * k + 1 + 1 - j + j = 2 * k + 2 by omega]
      push_cast
      rw [show (4 * (Real.pi : ℂ) / (p : ℂ)) = 4 * ((Real.pi : ℂ) / (p : ℂ)) by ring,
        mul_pow, show (4 : ℂ) ^ (2 * k + 1) = (2 : ℂ) ^ (4 * k + 2) by
          rw [show 4 * k + 2 = 2 * (2 * k + 1) by omega, pow_mul]; norm_num,
        div_mul_eq_mul_div, mul_assoc ((2 : ℂ) ^ (4 * k + 2)), ← pow_add,
        show 2 * k + 1 + (2 * k + 2) = 4 * k + 3 by omega, mul_div_right_comm]
    calc ((4 * (Real.pi : ℂ) / (p : ℂ)) ^ (2 * k + 1) / ((p : ℂ) - 1)) *
          ((-1 : ℂ) ^ (j - 1) * ((p : ℂ) ^ (2 * j) - 1) *
            ((p : ℂ) ^ (4 * k + 4 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial) *
            (((Real.pi / (p : ℝ) : ℝ) : ℂ)) ^ (2 * k + 1 + 1 - j) *
            (((Real.pi / (p : ℝ) : ℝ) : ℂ)) ^ j)
        = (((4 * (Real.pi : ℂ) / (p : ℂ)) ^ (2 * k + 1) / ((p : ℂ) - 1)) *
            ((((Real.pi / (p : ℝ) : ℝ) : ℂ)) ^ (2 * k + 1 + 1 - j) *
              (((Real.pi / (p : ℝ) : ℝ) : ℂ)) ^ j)) *
          ((-1 : ℂ) ^ (j - 1) * ((p : ℂ) ^ (2 * j) - 1) *
            ((p : ℂ) ^ (4 * k + 4 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial)) := by ring
      _ = _ := by rw [hpow_comb]
  rw [hlhs, hrhs] at hmul
  linear_combination hmul

/-- At $(p, k) = (2, 0)$, the literal expression with prefactor $\frac{2^{4k}}{2(p - 1)}$ and upper
summation bound $k$ does not equal $L(4k + 3, \chi_1)$: the left-hand side exceeds $7/8$, whereas
the right-hand side has empty Bernoulli sum and infinite series strictly below $16/27$. -/
theorem not_lerch_char_analogue_as_printed :
    let p : ℕ := 2
    let k : ℕ := 0
    ¬ ((1 : DirichletCharacter ℂ p).LFunction (4 * (k : ℂ) + 3) =
        (2 / ((p : ℂ) - 1)) *
          (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
            (∑ d ∈ (n : ℕ).divisors,
              (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (4 * k + 3)) *
            Complex.exp (-(2 * (n : ℂ) * Real.pi / (p : ℂ)))) +
        ((2 : ℂ) ^ (4 * k) / (2 * ((p : ℂ) - 1))) * ((Real.pi : ℂ) / (p : ℂ)) ^ (4 * k + 3) *
          ∑ j ∈ Finset.Icc 1 k,
            (-1 : ℂ) ^ (j - 1) * ((p : ℂ) ^ (2 * j) - 1) *
              ((p : ℂ) ^ (4 * k + 4 - 2 * j) - 1) *
              ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
              ((bernoulli (4 * k + 4 - 2 * j) : ℂ) / (4 * k + 4 - 2 * j).factorial)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  intro heq
  have hlhs_eq : (1 : DirichletCharacter ℂ 2).LFunction (4 * ((0 : ℕ) : ℂ) + 3) =
      (7 / 8 : ℂ) * ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 3 := by
    rw [show 4 * ((0 : ℕ) : ℂ) + 3 = (3 : ℂ) by norm_num,
      LFunction_trivChar_prime_eq (by norm_num : (3 : ℂ) ≠ 1),
      Nat.cast_two, show (-3 : ℂ) = -((3 : ℕ) : ℂ) by norm_num,
      Complex.cpow_neg, Complex.cpow_natCast,
      show (1 - ((2 : ℂ) ^ 3)⁻¹) = (7 / 8 : ℂ) by norm_num,
      ← zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 3)]
    norm_num
  have hsum_z3 : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 3 := by
    simp only [one_div]
    exact Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)
  have hlhs_re : (7 / 8 : ℝ) ≤
      ((1 : DirichletCharacter ℂ 2).LFunction (4 * ((0 : ℕ) : ℂ) + 3)).re := by
    rw [hlhs_eq]
    have hcast : (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 3) =
        (((∑' n : ℕ, 1 / (n : ℝ) ^ 3) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; exact tsum_congr fun n ↦ by push_cast; rfl
    rw [hcast, show (7 / 8 : ℂ) * (((∑' n : ℕ, 1 / (n : ℝ) ^ 3) : ℝ) : ℂ) =
      (((7 / 8 * ∑' n : ℕ, 1 / (n : ℝ) ^ 3) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    have hge1 : (1 : ℝ) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 3 := by
      have h1 := Summable.sum_le_tsum ({1} : Finset ℕ) (fun n _ ↦ by positivity) hsum_z3
      simpa using h1
    linarith
  have hrhs_eq :
      ((2 / (((2 : ℕ) : ℂ) - 1)) *
        (∑' n : ℕ+, (ramanujanCoeffA 2 n : ℂ) *
          (∑ d ∈ (n : ℕ).divisors,
            (1 : DirichletCharacter ℂ 2) d / (d : ℂ) ^ (4 * 0 + 3)) *
          Complex.exp (-(2 * (n : ℂ) * Real.pi / ((2 : ℕ) : ℂ)))) +
      ((2 : ℂ) ^ (4 * 0) / (2 * (((2 : ℕ) : ℂ) - 1))) *
        ((Real.pi : ℂ) / ((2 : ℕ) : ℂ)) ^ (4 * 0 + 3) *
        ∑ j ∈ Finset.Icc 1 0,
          (-1 : ℂ) ^ (j - 1) * (((2 : ℕ) : ℂ) ^ (2 * j) - 1) *
            (((2 : ℕ) : ℂ) ^ (4 * 0 + 4 - 2 * j) - 1) *
            ((bernoulli (2 * j) : ℂ) / (2 * j).factorial) *
            ((bernoulli (4 * 0 + 4 - 2 * j) : ℂ) / (4 * 0 + 4 - 2 * j).factorial)) =
      (((2 * ∑' m : ℕ,
        1 / ((2 * (m : ℝ) + 1) ^ 3 * (Real.exp ((2 * (m : ℝ) + 1) * Real.pi) + 1))) : ℝ) : ℂ) := by
    rw [show Finset.Icc 1 0 = (∅ : Finset ℕ) by decide, Finset.sum_empty, mul_zero,
      Nat.cast_two, show (2 / ((2 : ℂ) - 1)) = 2 by norm_num]
    have hser : (∑' n : ℕ+, (ramanujanCoeffA 2 n : ℂ) *
          (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ 2) d / (d : ℂ) ^ (4 * 0 + 3)) *
          Complex.exp (-(2 * (n : ℂ) * Real.pi / 2))) =
        grosswaldCharSeries 2 3 (Complex.I * (((Real.pi / 2 : ℝ) : ℂ)) / Real.pi) := by
      have hg := grosswaldCharSeries_imag_eq_tsum_exp 2 1 (Real.pi / 2)
      norm_num at hg ⊢
      rw [hg]
      refine tsum_congr fun n ↦ ?_
      have hexp : -(2 * (n : ℂ) * Real.pi / 2) = -(2 * (n : ℂ) * ((Real.pi : ℂ) / 2)) := by ring
      have hdsum : (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ 2) d / (d : ℂ) ^ (3 : ℕ)) =
          ∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ 2) d / (d : ℂ) ^ (3 : ℤ) :=
        Finset.sum_congr rfl fun d _ ↦ by rw [zpow_ofNat]
      rw [hexp, hdsum]
    have hzero : (2 : ℂ) ^ (4 * 0) / (2 * ((2 : ℂ) - 1)) *
        ((Real.pi : ℂ) / 2) ^ (4 * 0 + 3) * 0 = 0 := by ring
    rw [show (4 * 0 + 3 : ℕ) = 3 by omega] at hser
    have hzero' : ((2 : ℂ) ^ 0 / (2 * ((2 : ℂ) - 1)) *
        ((Real.pi : ℂ) / 2) ^ (0 + 3) * 0) = 0 := by ring
    rw [hzero', add_zero, show (0 + 3 : ℕ) = 3 by omega, hser,
      grosswaldCharSeries_two_imag_eq 3 Real.pi_div_two_pos,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun m ↦ ?_
    rw [show (-3 : ℂ) = -((3 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast,
      show 2 * (2 * (m : ℂ) + 1) * (((Real.pi / 2 : ℝ) : ℂ)) =
        (((2 * (m : ℝ) + 1) * Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast
    rw [one_div, div_eq_mul_inv, ← mul_inv]
  have hexp_pi_gt : 8 < Real.exp Real.pi := by
    have h3 : (8 : ℝ) < Real.exp 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide)
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    exact h3.trans (Real.exp_lt_exp.mpr Real.pi_gt_three)
  have hf_le : ∀ m : ℕ,
      1 / ((2 * (m : ℝ) + 1) ^ 3 * (Real.exp ((2 * (m : ℝ) + 1) * Real.pi) + 1)) ≤
        (1 / 9 : ℝ) * (1 / (2 * (m : ℝ) + 1) ^ 2) := fun m ↦ by
    have hm_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpow_ge : (2 * (m : ℝ) + 1) ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 3 :=
      pow_le_pow_right₀ hm_ge1 (by decide)
    have hexp_ge : 9 ≤ Real.exp ((2 * (m : ℝ) + 1) * Real.pi) + 1 := by
      have hmul_ge : Real.pi ≤ (2 * (m : ℝ) + 1) * Real.pi :=
        le_mul_of_one_le_left Real.pi_pos.le hm_ge1
      linarith [Real.exp_le_exp.mpr hmul_ge]
    calc 1 / ((2 * (m : ℝ) + 1) ^ 3 * (Real.exp ((2 * (m : ℝ) + 1) * Real.pi) + 1))
        ≤ 1 / ((2 * (m : ℝ) + 1) ^ 2 * 9) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul hpow_ge hexp_ge (by positivity) (by positivity))
      _ = (1 / 9 : ℝ) * (1 / (2 * (m : ℝ) + 1) ^ 2) := by
          rw [div_mul_div_comm, mul_one, mul_comm (9 : ℝ)]
  have hodd_sq_le : (∑' m : ℕ, 1 / (2 * (m : ℝ) + 1) ^ 2) ≤ Real.pi ^ 2 / 6 := by
    have hz2 := hasSum_zeta_two
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := by
      intro a b h
      dsimp at h
      omega
    have hcomp : (fun m : ℕ ↦ 1 / (2 * (m : ℝ) + 1) ^ 2) =
        (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) ∘ (fun m : ℕ ↦ 2 * m + 1) := by
      ext m; simp
    rw [hcomp, ← hz2.tsum_eq]
    exact tsum_comp_le_tsum_of_inj hz2.summable (fun _ ↦ by positivity) hinj
  have htsum_le : (∑' m : ℕ,
        1 / ((2 * (m : ℝ) + 1) ^ 3 * (Real.exp ((2 * (m : ℝ) + 1) * Real.pi) + 1))) ≤
      (1 / 9 : ℝ) * (Real.pi ^ 2 / 6) := by
    have h1 := Summable.tsum_le_tsum hf_le
      ((summable_inv_odd_sq_cor.mul_left (1 / 9 : ℝ)).of_nonneg_of_le
        (fun _ ↦ by positivity) hf_le)
      (summable_inv_odd_sq_cor.mul_left (1 / 9 : ℝ))
    rw [tsum_mul_left] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hodd_sq_le (by positivity))
  have hpi_sq : Real.pi ^ 2 < 16 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hrhs_re := congrArg Complex.re (heq.trans hrhs_eq)
  rw [Complex.ofReal_re] at hrhs_re
  linarith

/-! ### Section 3: Negative-index identities and weight-$1$ ($k = 0$) logarithmic identities -/

/-- **Negative-index prime-character Ramanujan-type identity**: for any prime $p$, positive real
numbers $\alpha, \beta > 0$ satisfying $\alpha \beta = \pi^2 / p^2$, and integer $k \ge 0$,
$$\alpha^{k+1} \sum_{n=1}^\infty a_n \left(\sum_{d \mid n} \chi_1(d)\,d^{2k+1}\right) e^{-2n\alpha}
  - (-\beta)^{k+1} \sum_{n=1}^\infty a_n \left(\sum_{d \mid n} \chi_1(d)\,d^{2k+1}\right)
      e^{-2n\beta}
  = (p - 1)(p^{2k+1} - 1)\bigl(\alpha^{k+1} - (-\beta)^{k+1}\bigr)\,\frac{B_{2k+2}}{4k + 4}.$$ -/
theorem ramanujan_char_analogue_neg {p : ℕ} [Fact p.Prime] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2 / (p : ℝ) ^ 2) (k : ℕ) :
    (α : ℂ) ^ (k + 1) *
        (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
          (∑ d ∈ (n : ℕ).divisors,
            (1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (2 * k + 1)) *
          Complex.exp (-2 * (n : ℂ) * (α : ℂ))) -
      (-(β : ℂ)) ^ (k + 1) *
        (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
          (∑ d ∈ (n : ℕ).divisors,
            (1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (2 * k + 1)) *
          Complex.exp (-2 * (n : ℂ) * (β : ℂ))) =
      ((p : ℂ) - 1) * ((p : ℂ) ^ (2 * k + 1) - 1) *
        ((α : ℂ) ^ (k + 1) - (-(β : ℂ)) ^ (k + 1)) *
        ((bernoulli (2 * k + 2) : ℂ) / (4 * (k : ℂ) + 4)) := by
  have hk_ne : (-((k : ℤ) + 1)) ≠ 0 := by omega
  have h := ramanujan_char_analogue (p := p) hα hβ hαβ hk_ne
  have hIcc : Finset.Icc (1 : ℤ) (-((k : ℤ) + 1)) = ∅ := Finset.Icc_eq_empty (by omega)
  have hser : ∀ x : ℝ,
      (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors,
          (1 : DirichletCharacter ℂ p) d / (d : ℂ) ^ (2 * -((k + 1 : ℕ) : ℤ) + 1)) *
        Complex.exp (-2 * (n : ℂ) * (x : ℂ))) =
      ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors,
          (1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (2 * k + 1)) *
        Complex.exp (-2 * (n : ℂ) * (x : ℂ)) := fun x ↦
    tsum_congr fun n ↦ by
      congr 2; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [show (2 * -((k + 1 : ℕ) : ℤ) + 1) = -((2 * k + 1 : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast, div_inv_eq_mul]
  rw [hIcc, Finset.sum_empty, neg_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega,
    zpow_natCast, zpow_natCast,
    show (2 * (((-((k + 1 : ℕ) : ℤ)) : ℤ) : ℂ) + 1) = -(2 * (k : ℂ) + 1) by push_cast; ring,
    LFunction_trivChar_prime_neg_odd k, hser α, hser β,
    mul_pow (4 : ℂ) (α : ℂ), show (-4 * (β : ℂ)) = 4 * (-(β : ℂ)) by ring,
    mul_pow (4 : ℂ) (-(β : ℂ))] at h
  have h4ne : (4 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmul := congrArg (-(((4 : ℂ) ^ (k + 1))⁻¹ * ·)) h
  simp only [Pi.neg_apply, mul_zero, neg_zero] at hmul
  have h4k : (4 * (k : ℂ) + 4) = 2 * (2 * (k : ℂ) + 2) := by ring
  have hlhs : -(((4 : ℂ) ^ (k + 1))⁻¹ *
      ((4 : ℂ) ^ (k + 1) * (α : ℂ) ^ (k + 1) *
        (((p : ℂ) - 1) / 2 *
          (((p : ℂ) ^ (2 * k + 1) - 1) * ((bernoulli (2 * k + 2) : ℂ) / (2 * (k : ℂ) + 2))) -
          ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
            (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (2 * k + 1)) *
            Complex.exp (-2 * (n : ℂ) * (α : ℂ))) -
      (4 : ℂ) ^ (k + 1) * (-(β : ℂ)) ^ (k + 1) *
        (((p : ℂ) - 1) / 2 *
          (((p : ℂ) ^ (2 * k + 1) - 1) * ((bernoulli (2 * k + 2) : ℂ) / (2 * (k : ℂ) + 2))) -
          ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
            (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (2 * k + 1)) *
            Complex.exp (-2 * (n : ℂ) * (β : ℂ))))) =
      ((α : ℂ) ^ (k + 1) *
        ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
          (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (2 * k + 1)) *
          Complex.exp (-2 * (n : ℂ) * (α : ℂ)) -
      (-(β : ℂ)) ^ (k + 1) *
        ∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
          (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ p) d * (d : ℂ) ^ (2 * k + 1)) *
          Complex.exp (-2 * (n : ℂ) * (β : ℂ))) -
      ((p : ℂ) - 1) * ((p : ℂ) ^ (2 * k + 1) - 1) *
        ((α : ℂ) ^ (k + 1) - (-(β : ℂ)) ^ (k + 1)) *
        ((bernoulli (2 * k + 2) : ℂ) / (4 * (k : ℂ) + 4)) := by
    rw [h4k]; field_simp [h4ne]; ring_nf
  rw [hlhs] at hmul
  exact sub_eq_zero.mp hmul

/-- **Ramanujan's classical Eisenstein series identity ($k \ge 1$)**: for any positive real numbers
$\alpha, \beta > 0$ satisfying $\alpha \beta = \pi^2$ and any positive integer $k \ge 1$,
$$\alpha^{k+1} \sum_{n=1}^\infty \frac{n^{2k+1}}{e^{2n\alpha} - 1}
  - (-\beta)^{k+1} \sum_{n=1}^\infty \frac{n^{2k+1}}{e^{2n\beta} - 1}
  = \bigl(\alpha^{k+1} - (-\beta)^{k+1}\bigr)\,\frac{B_{2k+2}}{4k + 4}.$$ -/
theorem ramanujan_eisenstein_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    α ^ (k + 1) * (∑' n : ℕ+, (n : ℝ) ^ (2 * k + 1) / (Real.exp (2 * (n : ℝ) * α) - 1)) -
      (-β) ^ (k + 1) * (∑' n : ℕ+, (n : ℝ) ^ (2 * k + 1) / (Real.exp (2 * (n : ℝ) * β) - 1)) =
      (α ^ (k + 1) - (-β) ^ (k + 1)) * ((bernoulli (2 * k + 2) : ℝ) / (4 * (k : ℝ) + 4)) := by
  have hk_ne : (-((k : ℤ) + 1)) ≠ 0 := by omega
  have hram := ramanujan_odd_zeta_identity hα hβ hαβ hk_ne
  have hIcc : Finset.Icc (0 : ℤ) (-((k : ℤ) + 1) + 1) = ∅ := Finset.Icc_eq_empty (by omega)
  have hzeta : riemannZeta (-((2 * k + 1 : ℕ) : ℂ)) =
      -(bernoulli (2 * k + 2) : ℂ) / (2 * (k : ℂ) + 2) := by
    have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [riemannZeta_neg_nat_eq_bernoulli (2 * k + 1), ho.neg_one_pow,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    push_cast; ring
  have hser : ∀ x : ℝ,
      (∑' n : ℕ+, ((n : ℂ) ^ (-(2 * -((k + 1 : ℕ) : ℤ) + 1))) /
        (Complex.exp (2 * (x : ℂ) * (n : ℂ)) - 1)) =
      (((∑' n : ℕ+, (n : ℝ) ^ (2 * k + 1) / (Real.exp (2 * (n : ℝ) * x) - 1)) : ℝ) : ℂ) := by
    intro x
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [show (-(2 * -((k + 1 : ℕ) : ℤ) + 1)) = ((2 * k + 1 : ℕ) : ℤ) by omega, zpow_natCast,
      show 2 * (x : ℂ) * (n : ℂ) = ((2 * (n : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast; rfl
  rw [hIcc, Finset.sum_empty, neg_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega,
    zpow_natCast, zpow_natCast,
    show (2 * (((-((k + 1 : ℕ) : ℤ)) : ℤ) : ℂ) + 1) = -((2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
    hzeta, hser α, hser β, mul_pow (4 : ℂ) (α : ℂ),
    show (-4 * (β : ℂ)) = 4 * (-(β : ℂ)) by ring, mul_pow (4 : ℂ) (-(β : ℂ))] at hram
  have h4ne : (4 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmul := congrArg (((4 : ℂ) ^ (k + 1))⁻¹ * ·) hram
  simp only [mul_zero] at hmul
  have h4k : (4 * (k : ℂ) + 4) = 2 * (2 * (k : ℂ) + 2) := by ring
  let Sα : ℂ := (((∑' n : ℕ+, (n : ℝ) ^ (2 * k + 1) / (Real.exp (2 * (n : ℝ) * α) - 1)) : ℝ) : ℂ)
  let Sβ : ℂ := (((∑' n : ℕ+, (n : ℝ) ^ (2 * k + 1) / (Real.exp (2 * (n : ℝ) * β) - 1)) : ℝ) : ℂ)
  change ((4 : ℂ) ^ (k + 1))⁻¹ *
      ((4 : ℂ) ^ (k + 1) * (α : ℂ) ^ (k + 1) *
        ((1 / 2 : ℂ) * (-(bernoulli (2 * k + 2) : ℂ) / (2 * (k : ℂ) + 2)) + Sα) -
      (4 : ℂ) ^ (k + 1) * (-(β : ℂ)) ^ (k + 1) *
        ((1 / 2 : ℂ) * (-(bernoulli (2 * k + 2) : ℂ) / (2 * (k : ℂ) + 2)) + Sβ)) = 0 at hmul
  have hclean : ((4 : ℂ) ^ (k + 1))⁻¹ *
      ((4 : ℂ) ^ (k + 1) * (α : ℂ) ^ (k + 1) *
        ((1 / 2 : ℂ) * (-(bernoulli (2 * k + 2) : ℂ) / (2 * (k : ℂ) + 2)) + Sα) -
      (4 : ℂ) ^ (k + 1) * (-(β : ℂ)) ^ (k + 1) *
        ((1 / 2 : ℂ) * (-(bernoulli (2 * k + 2) : ℂ) / (2 * (k : ℂ) + 2)) + Sβ)) =
      ((α : ℂ) ^ (k + 1) * Sα - (-(β : ℂ)) ^ (k + 1) * Sβ) -
      ((α : ℂ) ^ (k + 1) - (-(β : ℂ)) ^ (k + 1)) *
        ((bernoulli (2 * k + 2) : ℂ) / (4 * (k : ℂ) + 4)) := by
    rw [h4k]; field_simp [h4ne]; ring
  rw [hclean] at hmul
  have hres := sub_eq_zero.mp hmul
  have hreal_eq : (((α ^ (k + 1) *
        (∑' n : ℕ+, (n : ℝ) ^ (2 * k + 1) / (Real.exp (2 * (n : ℝ) * α) - 1)) -
      (-β) ^ (k + 1) *
        (∑' n : ℕ+, (n : ℝ) ^ (2 * k + 1) / (Real.exp (2 * (n : ℝ) * β) - 1)) : ℝ) : ℂ) =
      (((α ^ (k + 1) - (-β) ^ (k + 1)) *
        ((bernoulli (2 * k + 2) : ℝ) / (4 * (k : ℝ) + 4)) : ℝ) : ℂ)) := by
    simpa [Sα, Sβ] using hres
  exact Complex.ofReal_injective hreal_eq

/-- **Ramanujan's weight-$2$ quasimodular Eisenstein identity ($k = 0$)**: for any positive real
numbers $\alpha, \beta > 0$ satisfying $\alpha \beta = \pi^2$,
$$\alpha \sum_{n=1}^\infty \frac{n}{e^{2n\alpha} - 1}
  + \beta \sum_{n=1}^\infty \frac{n}{e^{2n\beta} - 1}
  = (\alpha + \beta)\,\frac{B_2}{4} - \frac{1}{4}.$$ -/
theorem ramanujan_eisenstein_identity_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) :
    α * (∑' n : ℕ+, (n : ℝ) / (Real.exp (2 * (n : ℝ) * α) - 1)) +
      β * (∑' n : ℕ+, (n : ℝ) / (Real.exp (2 * (n : ℝ) * β) - 1)) =
      (α + β) * ((bernoulli 2 : ℝ) / 4) - 1 / 4 := by
  have hram := ramanujan_odd_zeta_identity hα hβ hαβ (k := -1) (by decide)
  have hz_neg1 : riemannZeta (-1 : ℂ) = -(bernoulli 2 : ℂ) / 2 := by
    have h := riemannZeta_neg_nat_eq_bernoulli 1
    norm_num at h
    rw [h]
    norm_num [bernoulli]
  have hser : ∀ x : ℝ,
      (∑' n : ℕ+, ((n : ℂ) ^ (-(2 * (-1 : ℤ) + 1))) /
        (Complex.exp (2 * (x : ℂ) * (n : ℂ)) - 1)) =
      (((∑' n : ℕ+, (n : ℝ) / (Real.exp (2 * (n : ℝ) * x) - 1)) : ℝ) : ℂ) := by
    intro x
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    simp only [Int.reduceNeg, Int.reduceMul, Int.reduceAdd, neg_neg, zpow_one]
    rw [show 2 * (x : ℂ) * (n : ℂ) = ((2 * (n : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast; rfl
  have hneg1_eq : (-(-1 : ℤ)) = 1 := by decide
  have hrhs_eq : (∑ j ∈ Finset.Icc (0 : ℤ) (-1 + 1),
      (-1 : ℂ) ^ (j - 1) *
        ((bernoulli (2 * j.toNat) : ℂ) / (2 * j.toNat).factorial) *
        ((bernoulli (2 * (-1 + 1 - j).toNat) : ℂ) / (2 * (-1 + 1 - j).toNat).factorial) *
        (α : ℂ) ^ (-1 + 1 - j) * (β : ℂ) ^ j) = -1 := by
    rw [show (-1 : ℤ) + 1 = 0 by omega, Finset.Icc_self, Finset.sum_singleton]
    norm_num
  have h_z_arg : (2 : ℂ) * ((-1 : ℤ) : ℂ) + 1 = -1 := by norm_num
  rw [hrhs_eq, hneg1_eq, zpow_one, h_z_arg, hz_neg1, hser α, hser β] at hram
  have hpow1 : (-4 * (β : ℂ)) ^ (1 : ℤ) = -4 * (β : ℂ) := zpow_one _
  rw [hpow1] at hram
  have hclear : (α : ℂ) * (((∑' n : ℕ+, (n : ℝ) / (Real.exp (2 * (n : ℝ) * α) - 1)) : ℝ) : ℂ) +
      (β : ℂ) * (((∑' n : ℕ+, (n : ℝ) / (Real.exp (2 * (n : ℝ) * β) - 1)) : ℝ) : ℂ) =
      ((α : ℂ) + (β : ℂ)) * ((bernoulli 2 : ℂ) / 4) - 1 / 4 := by
    linear_combination (1 / 4 : ℂ) * hram
  exact Complex.ofReal_injective (by
    simpa [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul] using hclear)

/-- At $k = 0$ and $\alpha = \beta = \pi$, the untwisted Eisenstein series identity without the
$-1/4$ quasimodular term does not hold. -/
theorem not_ramanujan_eisenstein_identity_at_zero :
    let α : ℝ := Real.pi
    let β : ℝ := Real.pi
    let k : ℕ := 0
    ¬ (α ^ (k + 1) * (∑' n : ℕ+, (n : ℝ) ^ (2 * k + 1) / (Real.exp (2 * (n : ℝ) * α) - 1)) -
        (-β) ^ (k + 1) * (∑' n : ℕ+, (n : ℝ) ^ (2 * k + 1) / (Real.exp (2 * (n : ℝ) * β) - 1)) =
        (α ^ (k + 1) - (-β) ^ (k + 1)) * ((bernoulli (2 * k + 2) : ℝ) / (4 * (k : ℝ) + 4))) := by
  dsimp only
  intro heq
  have htrue := ramanujan_eisenstein_identity_zero Real.pi_pos Real.pi_pos (sq Real.pi).symm
  simp only [zero_add, pow_one, mul_zero, CharP.cast_eq_zero] at heq
  linarith

/-- **Weight-$1$ ($k = 0$) prime-character logarithmic identity**: for any prime $p$ and positive
real numbers $\alpha, \beta > 0$ satisfying $\alpha \beta = \pi^2 / p^2$,
$$\sum_{n=1}^\infty a_n \left(\sum_{d \mid n} \frac{\chi_1(d)}{d}\right) e^{-2n\alpha}
  - \sum_{n=1}^\infty a_n \left(\sum_{d \mid n} \frac{\chi_1(d)}{d}\right) e^{-2n\beta}
  = \frac{(p - 1)^2}{2 p}\,\log\!\left(\frac{\pi}{p \alpha}\right).$$ -/
theorem ramanujan_char_analogue_zero {p : ℕ} [Fact p.Prime] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2 / (p : ℝ) ^ 2) :
    (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ p) d / (d : ℂ)) *
        Complex.exp (-2 * (n : ℂ) * (α : ℂ))) -
      (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ p) d / (d : ℂ)) *
        Complex.exp (-2 * (n : ℂ) * (β : ℂ))) =
      ((p : ℂ) - 1) ^ 2 / (2 * (p : ℂ)) * (Real.log (Real.pi / ((p : ℝ) * α)) : ℂ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  let z : ℂ := Complex.I * (β : ℂ) / Real.pi
  have hz : 0 < z.im := im_I_mul_ofReal_div_pi hβ
  have hinv : -1 / ((p : ℂ) ^ 2 * z) = Complex.I * (α : ℂ) / Real.pi := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hrel : (p : ℂ) ^ 2 * (α : ℂ) * (β : ℂ) = (Real.pi : ℂ) ^ 2 := by
      have hR : (p : ℝ) ^ 2 * α * β = Real.pi ^ 2 := by
        calc (p : ℝ) ^ 2 * α * β = (p : ℝ) ^ 2 * (α * β) := by ring
          _ = (p : ℝ) ^ 2 * (Real.pi ^ 2 / (p : ℝ) ^ 2) := by rw [hαβ]
          _ = Real.pi ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 hp_pos.ne')
      exact_mod_cast hR
    dsimp [z]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hp0)
      (div_ne_zero (mul_ne_zero Complex.I_ne_zero hβ0) hpi))]
    field_simp [hpi]
    calc -(Real.pi : ℂ) ^ 2 = -((p : ℂ) ^ 2 * (α : ℂ) * (β : ℂ)) := by rw [hrel]
      _ = Complex.I ^ 2 * (α : ℂ) * (p : ℂ) ^ 2 * (β : ℂ) := by rw [Complex.I_sq]; ring
  have hser : ∀ x : ℝ,
      (∑' n : ℕ+, (ramanujanCoeffA p n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ p) d / (d : ℂ)) *
        Complex.exp (-2 * (n : ℂ) * (x : ℂ))) =
      grosswaldCharSeries p 1 (Complex.I * (x : ℂ) / Real.pi) := by
    intro x
    simpa using (grosswaldCharSeries_imag_eq_tsum_exp p 0 x).symm
  have harg : -Complex.I * (p : ℂ) * z = ((Real.pi / ((p : ℝ) * α) : ℝ) : ℂ) := by
    have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hα0 : α ≠ 0 := hα.ne'
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hreal : (p : ℝ) * β / Real.pi = Real.pi / ((p : ℝ) * α) := by
      rw [div_eq_div_iff hpi0 (mul_ne_zero hp0 hα0)]
      have hrel : (p : ℝ) ^ 2 * (α * β) = Real.pi ^ 2 := by
        rw [hαβ]; exact mul_div_cancel₀ _ (pow_ne_zero 2 hp0)
      linear_combination hrel
    dsimp [z]
    have hc : -Complex.I * (p : ℂ) * (Complex.I * (β : ℂ) / Real.pi) =
        (((p : ℝ) * β / Real.pi : ℝ) : ℂ) := by
      push_cast
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi0
      field_simp [hpiC]
      rw [Complex.I_sq]; ring
    rw [hc, hreal]
  rw [hser α, hser β, ← hinv]
  change grosswaldCharSeries p 1 (-1 / ((p : ℂ) ^ 2 * z)) - grosswaldCharSeries p 1 z = _
  rw [grosswaldCharSeries_one_neg_inv_sub hz, harg,
    Complex.ofReal_log (div_pos Real.pi_pos (mul_pos hp_pos hα)).le]

/-- **Fermi-Dirac analogue of the Dedekind $\eta$-logarithm identity**: for any positive real
numbers $\alpha, \beta > 0$ satisfying $\alpha \beta = \pi^2 / 4$,
$$\sum_{n=0}^\infty \frac{(2n + 1)^{-1}}{e^{2(2n+1)\alpha} + 1}
  - \sum_{n=0}^\infty \frac{(2n + 1)^{-1}}{e^{2(2n+1)\beta} + 1}
  = \frac{\log \pi - \log(2\alpha)}{4}.$$ -/
theorem dedekind_fermi_dirac_analogue {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2 / 4) :
    (∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) * (Real.exp (2 * (2 * (n : ℝ) + 1) * α) + 1))) -
      (∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) * (Real.exp (2 * (2 * (n : ℝ) + 1) * β) + 1))) =
      (Real.log Real.pi - Real.log (2 * α)) / 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hαβ2 : α * β = Real.pi ^ 2 / ((2 : ℕ) : ℝ) ^ 2 := by norm_num [hαβ]
  have h0 := ramanujan_char_analogue_zero (p := 2) hα hβ hαβ2
  have hser : ∀ {x : ℝ}, 0 < x →
      (∑' n : ℕ+, (ramanujanCoeffA 2 n : ℂ) *
        (∑ d ∈ (n : ℕ).divisors, (1 : DirichletCharacter ℂ 2) d / (d : ℂ)) *
        Complex.exp (-2 * (n : ℂ) * (x : ℂ))) =
      (((∑' n : ℕ,
        1 / ((2 * (n : ℝ) + 1) * (Real.exp (2 * (2 * (n : ℝ) + 1) * x) + 1))) : ℝ) : ℂ) := by
    intro x hx
    have hg := grosswaldCharSeries_imag_eq_tsum_exp 2 0 x
    simp only [mul_zero, Int.cast_zero, zero_add, zpow_one] at hg
    rw [← hg, grosswaldCharSeries_two_imag_eq 1 hx, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.cpow_neg_one,
      show 2 * (2 * (n : ℂ) + 1) * (x : ℂ) = ((2 * (2 * (n : ℝ) + 1) * x : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast
    rw [one_div, div_eq_mul_inv, ← mul_inv]
  rw [hser hα, hser hβ] at h0
  norm_num at h0
  have hlog_eq : Real.log (Real.pi / (2 * α)) = Real.log Real.pi - Real.log (2 * α) :=
    Real.log_div Real.pi_ne_zero (mul_pos two_pos hα).ne'
  rw [hlog_eq] at h0
  have h0' : (((∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) * (Real.exp (2 * (2 * (n : ℝ) + 1) * α) + 1))) -
      (∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) * (Real.exp (2 * (2 * (n : ℝ) + 1) * β) + 1))) : ℝ) :
        ℂ) =
      (((Real.log Real.pi - Real.log (2 * α)) / 4 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_ofNat]
    have h0'' :
        (((∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) * (Real.exp (2 * (2 * (n : ℝ) + 1) * α) + 1))) :
            ℝ) : ℂ) -
        (((∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) * (Real.exp (2 * (2 * (n : ℝ) + 1) * β) + 1))) :
            ℝ) : ℂ) =
        (4 : ℂ)⁻¹ * (((Real.log Real.pi : ℝ) : ℂ) - ((Real.log (2 * α) : ℝ) : ℂ)) := by
      simpa [Complex.ofReal_sub] using h0
    rw [h0'']; ring
  exact Complex.ofReal_injective h0'

/-- **Ramanujan's Dedekind $\eta$-logarithm transformation identity**: for any positive real numbers
$\alpha, \beta > 0$ satisfying $\alpha \beta = \pi^2$,
$$\sum_{n=1}^\infty \frac{1}{n\,(e^{2n\alpha} - 1)}
  - \sum_{n=1}^\infty \frac{1}{n\,(e^{2n\beta} - 1)}
  = \frac{\beta - \alpha}{12} + \frac{1}{4}\,\log\!\left(\frac{\alpha}{\beta}\right).$$ -/
theorem dedekind_eta_log_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) :
    (∑' n : ℕ+, 1 / ((n : ℝ) * (Real.exp (2 * (n : ℝ) * α) - 1))) -
      (∑' n : ℕ+, 1 / ((n : ℝ) * (Real.exp (2 * (n : ℝ) * β) - 1))) =
      (β - α) / 12 + (1 / 4 : ℝ) * Real.log (α / β) := by
  let z : ℂ := Complex.I * (β : ℂ) / Real.pi
  have hz : 0 < z.im := im_I_mul_ofReal_div_pi hβ
  have hinv : -1 / z = Complex.I * (α : ℂ) / Real.pi := by
    have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hrel : (α : ℂ) * (β : ℂ) = (Real.pi : ℂ) ^ 2 := by exact_mod_cast hαβ
    dsimp [z]
    rw [div_eq_iff (div_ne_zero (mul_ne_zero Complex.I_ne_zero hβ0) hpi)]
    field_simp [hpi]
    calc -(Real.pi : ℂ) ^ 2 = -((α : ℂ) * (β : ℂ)) := by rw [hrel]
      _ = Complex.I ^ 2 * (α : ℂ) * (β : ℂ) := by rw [Complex.I_sq]; ring
  have hser : ∀ {x : ℝ}, 0 < x →
      divisorLambertF 1 (Complex.I * (x : ℂ) / Real.pi) =
        (((∑' n : ℕ+, 1 / ((n : ℝ) * (Real.exp (2 * (n : ℝ) * x) - 1))) : ℝ) : ℂ) := by
    intro x hx
    rw [divisorLambertF_imag_eq_tsum_div_exp 1 hx, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.cpow_neg_one,
      show 2 * (n : ℂ) * (x : ℂ) = ((2 * (n : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast
    rw [one_div, div_eq_mul_inv, ← mul_inv]
  have htr := divisorLambertF_one_neg_inv_sub hz
  rw [hinv, hser hα, hser hβ] at htr
  have hlin : -(Real.pi * Complex.I / 12) * (z + 1 / z) = (((β - α) / 12 : ℝ) : ℂ) := by
    have h1z : 1 / z = -Complex.I * (α : ℂ) / Real.pi := by
      have := congrArg Neg.neg hinv
      simpa [neg_div] using this
    rw [h1z]
    dsimp [z]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    rw [Complex.I_sq]; ring
  have hlog : -(1 / 2 : ℂ) * Complex.log (-Complex.I * z) =
      (((1 / 4 : ℝ) * Real.log (α / β) : ℝ) : ℂ) := by
    have harg : -Complex.I * z = ((β / Real.pi : ℝ) : ℂ) := by
      dsimp [z]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]; rw [Complex.I_sq]; ring
    have hlog_eq : -(1 / 2 : ℝ) * Real.log (β / Real.pi) = (1 / 4 : ℝ) * Real.log (α / β) := by
      have hsq : (β / Real.pi) ^ 2 = β / α := by
        rw [div_pow, ← hαβ, div_eq_div_iff (mul_ne_zero hα.ne' hβ.ne') hα.ne']
        ring
      have h2log : Real.log ((β / Real.pi) ^ 2) = 2 * Real.log (β / Real.pi) := by
        rw [Real.log_pow]; norm_num
      have hinv_log : Real.log (β / α) = -Real.log (α / β) := by
        rw [← Real.log_inv, inv_div]
      rw [hsq, hinv_log] at h2log
      linarith
    rw [harg, ← Complex.ofReal_log (div_pos hβ Real.pi_pos).le]
    rw [show (-(1 / 2 : ℂ) * ((Real.log (β / Real.pi) : ℝ) : ℂ)) =
      ((-(1 / 2 : ℝ) * Real.log (β / Real.pi) : ℝ) : ℂ) by push_cast; ring, hlog_eq]
  rw [show -(Real.pi * Complex.I / 12) * (z + 1 / z) - 1 / 2 * Complex.log (-Complex.I * z) =
    -(Real.pi * Complex.I / 12) * (z + 1 / z) + (-(1 / 2 : ℂ) * Complex.log (-Complex.I * z))
    by ring, hlin, hlog] at htr
  exact Complex.ofReal_injective (by
    simpa [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul]
      using htr)

end Papers.arxiv_2112_09322
