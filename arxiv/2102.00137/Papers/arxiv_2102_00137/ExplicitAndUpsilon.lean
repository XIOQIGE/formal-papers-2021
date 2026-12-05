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
# Explicit Formulas and $\Upsilon$ Determinantal Identities (Section 5)

This module formalizes Section 5 of Belbachir, Djemmada, and Hadj-Brahim,
*Unified Bernoulli-Euler polynomials of Apostol type* (`arXiv:2102.00137v1`), inside
`namespace Papers.arxiv_2102_00137`, using standard Lean axioms:

* explicit decompositions of `unifiedApostol` and `unifiedApostolFun` in terms of consecutive
  Apostol–Euler polynomials (`\eqref{EGP18}`) and as linear combinations of Apostol–Euler and
  Apostol–Bernoulli polynomials (`\eqref{EGP19}`);
* the decomposition of the parameter-aligned $2 \times 2$ determinant `upsilon` in terms of
  `apostolDet`, the binomial-determinant identity `sum_choose_apostolDet`, and the repaired
  Section 5 binomial-determinant identity `sum_choose_upsilon_add_apostolDet`.

## Main declarations

- `Papers.arxiv_2102_00137.unifiedApostol_eval_eq_apostolEuler_sub`,
  `Papers.arxiv_2102_00137.unifiedApostolFun_eq_apostolEulerFun_sub`:
  explicit Apostol–Euler difference representation (`\eqref{EGP18}`)
- `Papers.arxiv_2102_00137.unifiedApostol_eval_eq_apostolEuler_apostolBernoulli`,
  `Papers.arxiv_2102_00137.unifiedApostolFun_eq_apostolEulerFun_apostolBernoulliFun`:
  dual Apostol–Euler / Apostol–Bernoulli decomposition (`\eqref{EGP19}`)
- `Papers.arxiv_2102_00137.upsilon_eq_apostolDet_sub`,
  `Papers.arxiv_2102_00137.sum_choose_apostolDet`,
  `Papers.arxiv_2102_00137.sum_choose_upsilon_add_apostolDet_field`,
  `Papers.arxiv_2102_00137.sum_choose_upsilon_add_apostolDet`:
  Section 5 $\Upsilon$-determinant decomposition and repaired binomial-determinant sum

## Source correspondence

All references are to `ijpa_12_Sep_2020.tex`:
- Section 5 (``, ``, lines 237–257):
  `unifiedApostol_eval_eq_apostolEuler_sub`, `unifiedApostolFun_eq_apostolEulerFun_sub`
- Section 5 (``, lines 259–275):
  `unifiedApostol_eval_eq_apostolEuler_apostolBernoulli`,
  `unifiedApostolFun_eq_apostolEulerFun_apostolBernoulliFun`
- Section 5 determinantal identity (lines 276–303):
  `upsilon_eq_apostolDet_sub`, `sum_choose_apostolDet`,
  `sum_choose_upsilon_add_apostolDet_field`, `sum_choose_upsilon_add_apostolDet`

## Formalization Notes

1. In Section 5 (`\eqref{EGP18}` and `\eqref{EGP19}`, lines 237–275), evaluating
   $\mathfrak{E}_n(x; \frac{\lambda}{1 - \mu})$ requires $\frac{\lambda}{1 - \mu} \ne -1$, i.e.
   $\lambda \ne \mu - 1$.
2. In the third theorem of Section 5 (lines 276–303), the displayed determinant
   $\Upsilon_{n,k}(x, \lambda, \mu)$ prints $\mathfrak{B}_n(\cdot, \lambda)$ in column 1 whereas
   the proof (lines 291–294) expands in terms of $\Delta_{n-k, k}(x, \frac{\lambda}{1 - \mu})$,
   which uses $\mathfrak{B}_n(\cdot, \frac{\lambda}{1 - \mu})$ in column 1; in addition,
   substituting $x \mapsto x / 2$ into $n(n - 1) \mu (2 y)^{n - 2}$ yields a factor of $\frac{1}{2}$
   after multiplying $2^{n - 1} (x / 2)^{n - 2} = 2 x^{n - 2}$ by $\frac{\mu}{4}$. Both the printed
   `upsilonPaper` and parameter-aligned `upsilon` are defined in `Papers.arxiv_2102_00137.Defs`,
   and `sum_choose_upsilon_add_apostolDet` proves the repaired identity.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_00137

open Finset Polynomial

/-! ### Explicit Formulas in Terms of Apostol–Euler and Apostol–Bernoulli Polynomials -/

section ExplicitFormulas

private lemma div_one_sub_ne_neg_one {K : Type*} [Field K] {lam mu : K} (hmu : mu ≠ 1)
    (hlam : lam ≠ mu - 1) :
    lam / (1 - mu) ≠ -1 := by
  have h1mu : 1 - mu ≠ 0 := sub_ne_zero.mpr hmu.symm
  intro h
  rw [div_eq_iff h1mu] at h
  exact hlam (by linear_combination h)

private lemma choose_eq_fac_div {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : K) = (n.factorial : K) / ((k.factorial : K) * ((n - k).factorial : K)) := by
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hk_ne, hnk_ne]
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk

section FieldExplicit

variable {K : Type*} [Field K] [CharZero K]

private lemma unifiedApostolPoly_eq_apostolEulerPoly_sub {lam mu : K} (hmu : mu ≠ 1)
    (hlam : lam ≠ mu - 1) (x : K) :
    unifiedApostolPoly lam mu x =
      PowerSeries.C (1 / (2 * (mu - 1))) *
        (PowerSeries.C (mu - 2) * PowerSeries.apostolEulerPoly (lam / (1 - mu)) x -
          PowerSeries.C (mu / 2) * PowerSeries.X *
            PowerSeries.apostolEulerPoly (lam / (1 - mu)) x) := by
  have h1mu : 1 - mu ≠ 0 := sub_ne_zero.mpr hmu.symm
  have hmu1 : mu - 1 ≠ 0 := sub_ne_zero.mpr hmu
  have ha : lam / (1 - mu) ≠ -1 := div_one_sub_ne_neg_one hmu hlam
  symm
  apply eq_unifiedApostolPoly_of_mul_eq (Or.inl hlam)
  have hfacE : PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu) =
      PowerSeries.C (1 - mu) * (PowerSeries.C (lam / (1 - mu)) * PowerSeries.exp K + 1) := by
    rw [mul_add, ← mul_assoc, ← map_mul, mul_one, mul_div_cancel₀ _ h1mu]
  have hc : (1 - mu) * (1 / (2 * (mu - 1))) * 2 = -1 := by field_simp [hmu1]; ring
  have hC : PowerSeries.C (1 - mu) * PowerSeries.C (1 / (2 * (mu - 1))) *
      PowerSeries.C (2 : K) = -1 := by rw [← map_mul, ← map_mul, hc, map_neg, map_one]
  have hsub : PowerSeries.C (2 - mu) = -PowerSeries.C (mu - 2) := by
    rw [← map_neg]
    congr 1
    ring
  calc
    _ = PowerSeries.C (1 - mu) * PowerSeries.C (1 / (2 * (mu - 1))) *
          (PowerSeries.C (mu - 2) - PowerSeries.C (mu / 2) * PowerSeries.X) *
          ((PowerSeries.C (lam / (1 - mu)) * PowerSeries.exp K + 1) *
            PowerSeries.apostolEulerPoly (lam / (1 - mu)) x) := by rw [hfacE]; ring
    _ = (PowerSeries.C (1 - mu) * PowerSeries.C (1 / (2 * (mu - 1))) * PowerSeries.C 2) *
          (PowerSeries.C (mu - 2) - PowerSeries.C (mu / 2) * PowerSeries.X) *
          PowerSeries.rescale x (PowerSeries.exp K) := by
          rw [PowerSeries.mul_apostolEulerPoly ha x, map_ofNat]
          ring
    _ = (PowerSeries.C (2 - mu) + PowerSeries.C (mu / 2) * PowerSeries.X) *
          PowerSeries.rescale x (PowerSeries.exp K) := by rw [hC, hsub]; ring

/-- Explicit expression (``, ``) of
`unifiedApostol` over any characteristic-zero field $K$ in terms of consecutive Apostol–Euler
polynomials at parameter $\frac{\lambda}{1 - \mu}$, valid for all $n \in \mathbb{N}$ when
$\mu \ne 1$ and $\lambda \ne \mu - 1$:
$\mathfrak{V}_n(x; \lambda; \mu) = \frac{1}{2(\mu - 1)}\bigl((\mu - 2)
\mathfrak{E}_n(x; \frac{\lambda}{1 - \mu}) -
\frac{\mu n}{2} \mathfrak{E}_{n-1}(x; \frac{\lambda}{1 - \mu})\bigr)$. -/
theorem unifiedApostol_eval_eq_apostolEuler_sub {lam mu : K} (hmu : mu ≠ 1) (hlam : lam ≠ mu - 1)
    (n : ℕ) (x : K) :
    (unifiedApostol lam mu n).eval x =
      (1 / (2 * (mu - 1))) *
        ((mu - 2) * (Polynomial.apostolEuler (lam / (1 - mu)) n).eval x -
          (mu * (n : K) / 2) * (Polynomial.apostolEuler (lam / (1 - mu)) (n - 1)).eval x) := by
  have hc := congr_arg (PowerSeries.coeff n) (unifiedApostolPoly_eq_apostolEulerPoly_sub hmu hlam x)
  rw [coeff_unifiedApostolPoly, PowerSeries.coeff_C_mul, map_sub (PowerSeries.coeff n),
    PowerSeries.coeff_C_mul, mul_assoc (PowerSeries.C (mu / 2)), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_apostolEulerPoly] at hc
  cases n with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, PowerSeries.coeff_zero_X_mul,
      mul_zero, sub_zero] at hc
    rw [hc, one_mul, Nat.cast_zero, mul_zero, zero_div, zero_mul, sub_zero]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_apostolEulerPoly] at hc
    rw [Nat.add_sub_cancel]
    have hfac1 : ((m + 1).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hfac0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hsucc : ((m + 1).factorial : K) = ((m + 1 : ℕ) : K) * (m.factorial : K) := by
      exact_mod_cast Nat.factorial_succ m
    have hlhs : ((m + 1).factorial : K) *
        (((m + 1).factorial : K)⁻¹ * (unifiedApostol lam mu (m + 1)).eval x) =
        (unifiedApostol lam mu (m + 1)).eval x := by
      field_simp [hfac1]
    rw [← hlhs, hc]
    have ht1 : ((m + 1).factorial : K) *
        ((mu - 2) * (((m + 1).factorial : K)⁻¹ *
          (Polynomial.apostolEuler (lam / (1 - mu)) (m + 1)).eval x)) =
        (mu - 2) * (Polynomial.apostolEuler (lam / (1 - mu)) (m + 1)).eval x := by
      field_simp [hfac1]
    have ht2 : ((m + 1).factorial : K) *
        (mu / 2 * ((m.factorial : K)⁻¹ *
          (Polynomial.apostolEuler (lam / (1 - mu)) m).eval x)) =
        (mu * ((m + 1 : ℕ) : K) / 2) *
          (Polynomial.apostolEuler (lam / (1 - mu)) m).eval x := by
      rw [hsucc]
      field_simp [hfac0]
    linear_combination (1 / (2 * (mu - 1))) * ht1 - (1 / (2 * (mu - 1))) * ht2

private lemma unifiedApostolPoly_eq_apostolEulerPoly_apostolBernoulliPoly {lam mu : K}
    (hmu : mu ≠ 1) (hlam : lam ≠ mu - 1) (x : K) :
    unifiedApostolPoly lam mu x =
      PowerSeries.C (1 / (1 - mu)) *
        (PowerSeries.C (1 - mu / 2) * PowerSeries.apostolEulerPoly (lam / (1 - mu)) x -
          PowerSeries.C (mu / 2) * PowerSeries.apostolBernoulliPoly (lam / (mu - 1)) x) := by
  have h1mu : 1 - mu ≠ 0 := sub_ne_zero.mpr hmu.symm
  have hmu1 : mu - 1 ≠ 0 := sub_ne_zero.mpr hmu
  have ha : lam / (1 - mu) ≠ -1 := div_one_sub_ne_neg_one hmu hlam
  symm
  apply eq_unifiedApostolPoly_of_mul_eq (Or.inl hlam)
  have hfacE : PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu) =
      PowerSeries.C (1 - mu) *
        (PowerSeries.C (lam / (1 - mu)) * PowerSeries.exp K + 1) := by
    rw [mul_add, ← mul_assoc, ← map_mul, mul_one, mul_div_cancel₀ _ h1mu]
  have hfacB : PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu) =
      PowerSeries.C (mu - 1) *
        (PowerSeries.C (lam / (mu - 1)) * PowerSeries.exp K - 1) := by
    have h1mu_eq : PowerSeries.C (1 - mu) = -PowerSeries.C (mu - 1) := by
      rw [← map_neg]
      congr 1
      ring
    rw [mul_sub, ← mul_assoc, ← map_mul, mul_one, mul_div_cancel₀ _ hmu1, h1mu_eq]
    ring
  rw [← mul_assoc, mul_sub]
  have hE : (PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu)) *
      PowerSeries.C (1 / (1 - mu)) *
      (PowerSeries.C (1 - mu / 2) * PowerSeries.apostolEulerPoly (lam / (1 - mu)) x) =
      PowerSeries.C (2 - mu) * PowerSeries.rescale x (PowerSeries.exp K) := by
    calc
      _ = PowerSeries.C (1 - mu) * PowerSeries.C (1 / (1 - mu)) * PowerSeries.C (1 - mu / 2) *
            ((PowerSeries.C (lam / (1 - mu)) * PowerSeries.exp K + 1) *
              PowerSeries.apostolEulerPoly (lam / (1 - mu)) x) := by rw [hfacE]; ring
      _ = (PowerSeries.C (1 - mu) * PowerSeries.C (1 / (1 - mu)) *
            PowerSeries.C (1 - mu / 2) * PowerSeries.C 2) *
            PowerSeries.rescale x (PowerSeries.exp K) := by
            rw [PowerSeries.mul_apostolEulerPoly ha x, map_ofNat]
            ring
      _ = PowerSeries.C (2 - mu) * PowerSeries.rescale x (PowerSeries.exp K) := by
            rw [← map_mul, ← map_mul, ← map_mul]
            congr 1
            field_simp [h1mu]
  have hB : (PowerSeries.C lam * PowerSeries.exp K + PowerSeries.C (1 - mu)) *
      PowerSeries.C (1 / (1 - mu)) *
      (PowerSeries.C (mu / 2) * PowerSeries.apostolBernoulliPoly (lam / (mu - 1)) x) =
      -(PowerSeries.C (mu / 2) * PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K)) := by
    have hc : (mu - 1) * (1 / (1 - mu)) * (mu / 2) = -(mu / 2) := by field_simp [h1mu]; ring
    calc
      _ = PowerSeries.C (mu - 1) * PowerSeries.C (1 / (1 - mu)) * PowerSeries.C (mu / 2) *
            ((PowerSeries.C (lam / (mu - 1)) * PowerSeries.exp K - 1) *
              PowerSeries.apostolBernoulliPoly (lam / (mu - 1)) x) := by rw [hfacB]; ring
      _ = (PowerSeries.C (mu - 1) * PowerSeries.C (1 / (1 - mu)) * PowerSeries.C (mu / 2)) *
            PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K) := by
            rw [PowerSeries.mul_apostolBernoulliPoly]
            ring
      _ = -(PowerSeries.C (mu / 2) * PowerSeries.X *
            PowerSeries.rescale x (PowerSeries.exp K)) := by
            rw [← map_mul, ← map_mul, hc, map_neg]
            ring
  rw [hE, hB]
  ring

/-- Dual decomposition (``) of `unifiedApostol` over any characteristic-zero field $K$
in terms of `Polynomial.apostolEuler` and `Polynomial.apostolBernoulli` when $\mu \ne 1$ and
$\lambda \ne \mu - 1$:
$\mathfrak{V}_n(x; \lambda; \mu) = \frac{1}{1 - \mu}\bigl((1 - \frac{\mu}{2})
\mathfrak{E}_n(x; \frac{\lambda}{1 - \mu}) -
\frac{\mu}{2} \mathfrak{B}_n(x; \frac{\lambda}{\mu - 1})\bigr)$. -/
theorem unifiedApostol_eval_eq_apostolEuler_apostolBernoulli {lam mu : K} (hmu : mu ≠ 1)
    (hlam : lam ≠ mu - 1) (n : ℕ) (x : K) :
    (unifiedApostol lam mu n).eval x =
      (1 / (1 - mu)) *
        ((1 - mu / 2) * (Polynomial.apostolEuler (lam / (1 - mu)) n).eval x -
          (mu / 2) * (Polynomial.apostolBernoulli (lam / (mu - 1)) n).eval x) := by
  have hc := congr_arg (PowerSeries.coeff n)
    (unifiedApostolPoly_eq_apostolEulerPoly_apostolBernoulliPoly hmu hlam x)
  rw [coeff_unifiedApostolPoly, PowerSeries.coeff_C_mul, map_sub (PowerSeries.coeff n),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_apostolEulerPoly,
    PowerSeries.coeff_apostolBernoulliPoly] at hc
  have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ (inv_ne_zero hfac)
  rw [hc]
  ring

end FieldExplicit

/-- Real explicit formula (``, ``) expressing
`unifiedApostolFun` in terms of consecutive `apostolEulerFun` values for all $n \in \mathbb{N}$
when $\mu \ne 1$ and $\lambda \ne \mu - 1$. -/
theorem unifiedApostolFun_eq_apostolEulerFun_sub {lam mu : ℝ} (hmu : mu ≠ 1) (hlam : lam ≠ mu - 1)
    (n : ℕ) (x : ℝ) :
    unifiedApostolFun n x lam mu =
      (1 / (2 * (mu - 1))) *
        ((mu - 2) * apostolEulerFun n x (lam / (1 - mu)) -
          (mu * (n : ℝ) / 2) * apostolEulerFun (n - 1) x (lam / (1 - mu))) := by
  rw [unifiedApostolFun_def, apostolEulerFun_def, apostolEulerFun_def]
  exact unifiedApostol_eval_eq_apostolEuler_sub hmu hlam n x

/-- Real dual decomposition (``) expressing `unifiedApostolFun` in terms of
`apostolEulerFun` and `apostolBernoulliFun` when $\mu \ne 1$ and $\lambda \ne \mu - 1$. -/
theorem unifiedApostolFun_eq_apostolEulerFun_apostolBernoulliFun {lam mu : ℝ} (hmu : mu ≠ 1)
    (hlam : lam ≠ mu - 1) (n : ℕ) (x : ℝ) :
    unifiedApostolFun n x lam mu =
      (1 / (1 - mu)) *
        ((1 - mu / 2) * apostolEulerFun n x (lam / (1 - mu)) -
          (mu / 2) * apostolBernoulliFun n x (lam / (mu - 1))) := by
  rw [unifiedApostolFun_def, apostolEulerFun_def, apostolBernoulliFun_def]
  exact unifiedApostol_eval_eq_apostolEuler_apostolBernoulli hmu hlam n x

end ExplicitFormulas

/-! ### Section 5: $\Upsilon$ Determinantal Identities -/

section UpsilonIdentities

section FieldUpsilon

variable {K : Type*} [Field K] [CharZero K]

/-- Decomposition of `upsilon` in terms of `apostolDet` at parameter $\frac{\lambda}{1 - \mu}$ for
$\mu \ne 1$ and $\lambda \ne \mu - 1$. -/
theorem upsilon_eq_apostolDet_sub {lam mu : K} (hmu : mu ≠ 1) (hlam : lam ≠ mu - 1)
    (j k : ℕ) (y : K) :
    upsilon j k y lam mu =
      (1 / (2 * (mu - 1))) *
        ((mu - 2) * apostolDet (lam / (1 - mu)) j k y -
          (mu * (k : K) / 2) * apostolDet (lam / (1 - mu)) j (k - 1) y) := by
  rw [upsilon_eq, unifiedApostol_eval_eq_apostolEuler_sub hmu hlam k (y + 1),
    unifiedApostol_eval_eq_apostolEuler_sub hmu hlam k y, apostolDet_eq, apostolDet_eq]
  ring

private lemma coeff_apostolEuler_mul_apostolBernoulli (a z : K) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.apostolEulerPoly a z * PowerSeries.apostolBernoulliPoly a z) =
      (m.factorial : K)⁻¹ *
        ∑ k ∈ range (m + 1),
          (m.choose k : K) * (Polynomial.apostolBernoulli a (m - k)).eval z *
            (Polynomial.apostolEuler a k).eval z := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  rw [PowerSeries.coeff_apostolEulerPoly, PowerSeries.coeff_apostolBernoulliPoly,
    choose_eq_fac_div (K := K) hk]
  have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmk_ne : ((m - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  field_simp [hm_ne, hk_ne, hmk_ne]

/-- Binomial-determinant summation identity over any characteristic-zero field $K$: for $a \ne -1$,
$m \in \mathbb{N}$, and $y \in K$,
$\sum_{k=0}^m \binom{m}{k} \Delta_{m-k, k}(y, a) = m 2^m y^{m-1}$. -/
theorem sum_choose_apostolDet {a : K} (ha : a ≠ -1) (m : ℕ) (y : K) :
    ∑ k ∈ range (m + 1), (m.choose k : K) * apostolDet a (m - k) k y =
      (m : K) * (2 : K) ^ m * y ^ (m - 1) := by
  have hexp1 : PowerSeries.rescale (y + 1) (PowerSeries.exp K) =
      PowerSeries.exp K * PowerSeries.rescale y (PowerSeries.exp K) := by
    rw [← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply, mul_comm]
  have hexp2 : PowerSeries.rescale y (PowerSeries.exp K) *
      PowerSeries.rescale y (PowerSeries.exp K) =
      PowerSeries.rescale (2 * y) (PowerSeries.exp K) := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, ← two_mul]
  have hser : PowerSeries.C (a ^ 2) *
        (PowerSeries.apostolEulerPoly a (y + 1) * PowerSeries.apostolBernoulliPoly a (y + 1)) -
      PowerSeries.apostolEulerPoly a y * PowerSeries.apostolBernoulliPoly a y =
      PowerSeries.X * ((2 : PowerSeries K) * PowerSeries.rescale (2 * y) (PowerSeries.exp K)) := by
    rw [PowerSeries.apostolEulerPoly_eq_numberSeries_mul_rescale_exp,
      PowerSeries.apostolBernoulliPoly_eq_numberSeries_mul_rescale_exp,
      PowerSeries.apostolEulerPoly_eq_numberSeries_mul_rescale_exp,
      PowerSeries.apostolBernoulliPoly_eq_numberSeries_mul_rescale_exp, hexp1]
    have hca : PowerSeries.C (a ^ 2) = PowerSeries.C a * PowerSeries.C a := by rw [sq, map_mul]
    calc
      _ = ((PowerSeries.C a * PowerSeries.exp K - 1) *
            PowerSeries.apostolBernoulliNumberSeries a) *
          ((PowerSeries.C a * PowerSeries.exp K + 1) *
            PowerSeries.apostolEulerNumberSeries a) *
          (PowerSeries.rescale y (PowerSeries.exp K) *
            PowerSeries.rescale y (PowerSeries.exp K)) := by rw [hca]; ring
      _ = PowerSeries.X * ((2 : PowerSeries K) *
            PowerSeries.rescale (2 * y) (PowerSeries.exp K)) := by
          rw [PowerSeries.mul_apostolBernoulliNumberSeries,
            PowerSeries.mul_apostolEulerNumberSeries ha, hexp2, mul_assoc]
  have hc := congr_arg (PowerSeries.coeff m) hser
  rw [map_sub, PowerSeries.coeff_C_mul, coeff_apostolEuler_mul_apostolBernoulli,
    coeff_apostolEuler_mul_apostolBernoulli] at hc
  have hlhs_eq : a ^ 2 * ((m.factorial : K)⁻¹ *
        ∑ k ∈ range (m + 1),
          (m.choose k : K) * (Polynomial.apostolBernoulli a (m - k)).eval (y + 1) *
            (Polynomial.apostolEuler a k).eval (y + 1)) -
      (m.factorial : K)⁻¹ *
        ∑ k ∈ range (m + 1),
          (m.choose k : K) * (Polynomial.apostolBernoulli a (m - k)).eval y *
            (Polynomial.apostolEuler a k).eval y =
      (m.factorial : K)⁻¹ *
        ∑ k ∈ range (m + 1), (m.choose k : K) * apostolDet a (m - k) k y := by
    rw [mul_left_comm (a ^ 2), Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [apostolDet_eq]
    ring
  rw [hlhs_eq] at hc
  cases m with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, PowerSeries.coeff_zero_X_mul] at hc
    rw [hc, Nat.cast_zero, zero_mul, zero_mul]
  | succ d =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast, one_div] at hc
    have hfac1 : ((d + 1).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))
    have hfac0 : (d.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hsucc : ((d + 1).factorial : K) = ((d + 1 : ℕ) : K) * (d.factorial : K) := by
      exact_mod_cast Nat.factorial_succ d
    have hmul := congr_arg (fun u : K ↦ ((d + 1).factorial : K) * u) hc
    rw [← mul_assoc, mul_inv_cancel₀ hfac1, one_mul] at hmul
    rw [hmul, Nat.add_sub_cancel, hsucc, mul_pow, pow_succ' (2 : K) d]
    field_simp [hfac0]

end FieldUpsilon

private lemma sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k = ∑ j ∈ range (m + 1), f (j + 1) := by
  have hIco : Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 1 + 1) := rfl
  rw [hIco, Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm 1 j]

/-- Repaired Section 5 determinantal identity over any characteristic-zero field $K$: for
$\mu \ne 1$, $\lambda \ne \mu - 1$, $n \ge 1$, and $x \in K$,
$(\mu - 1) \sum_{k=1}^n \binom{n}{k} \widetilde{\Upsilon}_{n-k, k}(x / 2, \lambda, \mu) +
(\frac{\mu}{2} - 1) \Delta_{n, 0}(x / 2, \frac{\lambda}{1 - \mu}) =
n(\mu - 2) x^{n-1} - \frac{1}{2} n(n - 1) \mu x^{n-2}$. -/
theorem sum_choose_upsilon_add_apostolDet_field {K : Type*} [Field K] [CharZero K]
    {lam mu : K} (hmu : mu ≠ 1) (hlam : lam ≠ mu - 1) {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (mu - 1) *
        (∑ k ∈ Finset.Icc 1 n,
          (n.choose k : K) * upsilon (n - k) k (x / 2) lam mu) +
      (mu / 2 - 1) * apostolDet (lam / (1 - mu)) n 0 (x / 2) =
      (n : K) * (mu - 2) * x ^ (n - 1) -
        (1 / 2 : K) * (n : K) * ((n - 1 : ℕ) : K) * mu * x ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hmu1 : mu - 1 ≠ 0 := sub_ne_zero.mpr hmu
  have ha : lam / (1 - mu) ≠ -1 := div_one_sub_ne_neg_one hmu hlam
  set a : K := lam / (1 - mu)
  set y : K := x / 2
  have hexp : ∑ k ∈ Finset.Icc 1 (m + 1),
      ((m + 1).choose k : K) * upsilon (m + 1 - k) k y lam mu =
      (1 / (2 * (mu - 1))) *
        ((mu - 2) * ∑ k ∈ Finset.Icc 1 (m + 1),
            ((m + 1).choose k : K) * apostolDet a (m + 1 - k) k y -
          (mu / 2) * ∑ k ∈ Finset.Icc 1 (m + 1),
            ((m + 1).choose k : K) * (k : K) *
              apostolDet a (m + 1 - k) (k - 1) y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [upsilon_eq_apostolDet_sub hmu hlam]
    ring
  have hsum1 : ∑ k ∈ Finset.Icc 1 (m + 1),
      ((m + 1).choose k : K) * apostolDet a (m + 1 - k) k y =
      ((m + 1 : ℕ) : K) * (2 : K) ^ (m + 1) * y ^ m -
        apostolDet a (m + 1) 0 y := by
    have hfull := sum_choose_apostolDet ha (m + 1) y
    rw [Finset.sum_range_succ' _ (m + 1), Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.add_sub_cancel] at hfull
    rw [sum_Icc_one_succ]
    linear_combination hfull
  have hsum2 : ∑ k ∈ Finset.Icc 1 (m + 1),
      ((m + 1).choose k : K) * (k : K) *
        apostolDet a (m + 1 - k) (k - 1) y =
      ((m + 1 : ℕ) : K) * ((m : K) * (2 : K) ^ m * y ^ (m - 1)) := by
    rw [sum_Icc_one_succ, ← sum_choose_apostolDet ha m y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hch_nat : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j :=
      (Nat.add_one_mul_choose_eq m j).symm
    have hch : ((m + 1).choose (j + 1) : K) * ((j + 1 : ℕ) : K) =
        ((m + 1 : ℕ) : K) * (m.choose j : K) := by
      exact_mod_cast hch_nat
    rw [Nat.succ_sub_succ_eq_sub, Nat.add_sub_cancel, hch]
    ring
  rw [hexp, hsum1, hsum2, Nat.add_sub_cancel]
  have hc1 : (mu - 1) * (1 / (2 * (mu - 1))) = (1 / 2 : K) := by field_simp [hmu1]
  rw [← mul_assoc (mu - 1), hc1]
  have h2y : (2 : K) * y = x := by dsimp [y]; ring
  have hpow1 : (2 : K) ^ (m + 1) * y ^ m = (2 : K) * x ^ m := by
    rw [pow_succ' (2 : K) m, mul_assoc, ← mul_pow, h2y]
  rw [mul_assoc ((m + 1 : ℕ) : K), hpow1]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, sub_zero, Nat.zero_add, Nat.cast_one, pow_zero,
      mul_one]
    ring
  | succ d =>
    have hpow2 : (2 : K) ^ (d + 1) * y ^ (d + 1 - 1) = (2 : K) * x ^ d := by
      rw [Nat.add_sub_cancel, pow_succ' (2 : K) d, mul_assoc, ← mul_pow, h2y]
    have hsub2 : d + 1 + 1 - 2 = d := by omega
    rw [mul_assoc ((d + 1 : ℕ) : K), hpow2, hsub2]
    ring

/-- Repaired Section 5 determinantal identity on $\mathbb{R}$: for $\mu \ne 1$,
$\lambda \ne \mu - 1$, $n \ge 1$, and $x \in \mathbb{R}$,
$(\mu - 1) \sum_{k=1}^n \binom{n}{k} \widetilde{\Upsilon}_{n-k, k}(x / 2, \lambda, \mu) +
(\frac{\mu}{2} - 1) \Delta_{n, 0}(x / 2, \frac{\lambda}{1 - \mu}) =
n(\mu - 2) x^{n-1} - \frac{1}{2} n(n - 1) \mu x^{n-2}$. -/
theorem sum_choose_upsilon_add_apostolDet {lam mu : ℝ} (hmu : mu ≠ 1) (hlam : lam ≠ mu - 1)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (mu - 1) *
        (∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℝ) * upsilon (n - k) k (x / 2) lam mu) +
      (mu / 2 - 1) * apostolDet (lam / (1 - mu)) n 0 (x / 2) =
      (n : ℝ) * (mu - 2) * x ^ (n - 1) -
        (1 / 2 : ℝ) * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * mu * x ^ (n - 2) :=
  sum_choose_upsilon_add_apostolDet_field hmu hlam hn x

end UpsilonIdentities

end Papers.arxiv_2102_00137
