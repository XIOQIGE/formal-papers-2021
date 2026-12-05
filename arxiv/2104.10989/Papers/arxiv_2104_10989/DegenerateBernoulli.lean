module

/- Source paper attribution (adapted work):
   Adapted from: N. Uday Kiran, "An Algebraic Approach to q-Partial Fractions and
   Sylvester Denumerants", arXiv:2104.10989, https://arxiv.org/abs/2104.10989
   (The Ramanujan Journal, DOI: 10.1007/s11139-022-00595-z). Copyright (c) 2021-2022
   N. Uday Kiran, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source work; no endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Auxiliary Cyclotomic Polynomials, Reciprocal Degenerate Bernoulli Numbers, and Gessel's Formula

Algebraic theory of $\Psi_m(x) = \sum_{j=0}^{m-1} x^j$, coprimality and remainder substitution
modulo $\Psi_m(x)$, Carlitz's degenerate Bernoulli series $\beta_k(\lambda)$, reciprocal
degenerate Bernoulli numbers $\tilde{\beta}_k(m)$ and $\tilde{\beta}_k^{(r)}(m)$, residue
polynomials $f_k^{(m)}(x)$, Gessel's formula, and $m^k$-polynomiality for $(xD)^n g_k(x)|_{x=1}$.

## Main declarations

- `psiPoly`, `one_sub_X_mul_psiPoly`, `isCoprime_one_sub_X_psiPoly`, `isCoprime_psiPoly`,
  `mod_psiPoly_X_pow`, `mod_psiPoly_three_example`.
- `degBernoulliSeries`, `degBernoulli`, `recipDegBernoulli`, `recipDegBernoulliOrder`,
  `psiPoly_comp_one_sub_X_mul_recipDegBernoulli`,
  `psiPoly_comp_one_sub_X_pow_mul_recipDegBernoulliOrder`, `recipDegBernoulliOrder_eq_sum`.
- `fPoly`, `recipDegBernoulliPoly`, `fPoly_eval_one`, `recipDegBernoulliPoly_eval_one`,
  `recipDegBernoulli_eq_gessel`, `fPoly_one_eval_one`, `fPoly_two_eval_one`.
- `gPoly`, `eulerDeriv`, `exists_X_pow_dvd_eval_eulerDeriv_gPoly`.

## Source correspondence (`main.tex`)

- Sec. 2: `mod_psiPoly_three_example` (lines 460--468).
- Sec. 3: `degBernoulliSeries`, `degBernoulli` (`(\ref{carlitz_eqn})`),
  `recipDegBernoulli`, `psiPoly_comp_one_sub_X_mul_recipDegBernoulli` (`(\ref{young_eqn})`),
  `recipDegBernoulliOrder`, `recipDegBernoulliOrder_eq_sum` (line 717),
  `psiPoly_comp_one_sub_X_pow_mul_recipDegBernoulliOrder` (`(\ref{r_RDB})`), `psiPoly`,
  `mod_psiPoly_X_pow` (`Lemma \ref{cor_phi}`).
- Sec. 4: `fPoly` (line 880), `recipDegBernoulliPoly` (`(\ref{fkm_rdb})`),
  `fPoly_eval_one`, `recipDegBernoulliPoly_eval_one`.
- Sec. 6.1: `recipDegBernoulli_eq_gessel` (`Theorem \ref{fjm_polynomial}`),
  `gPoly`, `eulerDeriv`, `exists_X_pow_dvd_eval_eulerDeriv_gPoly` (`Lemma \ref{mk_factor}`).
- Sec. 7: `fPoly_zero_eval_one`, `fPoly_one_eval_one`,
  `fPoly_two_eval_one` (line 1394).

## Formalization Notes

- At `m = 1`, `psiPoly ℚ 1 = 1` has degree `0`, so `1 % 1 = 0 ≠ 1`; thus `fPoly m 0 = 1`
  and `gPoly m 0 = 1` are defined separately at `k = 0`.
- In Sec. 6.1 (`Lemma \ref{mk_factor}`), `(xD)^n g_1(x)` omits `m - 1` at `n = 0` (`0^0 = 1` in
  `\sigma_0`), and `(\ref{gk_1})` has index slips `\sum_{i=k}^{m-1}` and `\sigma_{n+1}(t - 1)`. Our
  proof uses `fPoly m k - (1 - X) * fPoly m (k + 1) = C ((fPoly m k).eval 1 / m) * psiPoly ℚ m` and
  iterated differentiation at `1`. -/

@[expose] public section

namespace Papers.arxiv_2104_10989

open Finset
open scoped Polynomial PowerSeries

/-! ### The auxiliary geometric-sum polynomial `psiPoly` -/

section PsiPoly

open Polynomial

/-- The auxiliary geometric-sum polynomial $\Psi_m(X) = \sum_{j=0}^{m-1} X^j \in R[X]$. -/
noncomputable def psiPoly (R : Type*) [CommRing R] (m : ℕ) : R[X] := ∑ j ∈ Finset.range m, X ^ j

/-- Unfolding identity for `psiPoly`. -/
theorem psiPoly_def (R : Type*) [CommRing R] (m : ℕ) :
    psiPoly R m = ∑ j ∈ Finset.range m, X ^ j := rfl

@[simp, grind =] theorem psiPoly_zero {R : Type*} [CommRing R] : psiPoly R 0 = 0 := by
  simp [psiPoly_def]

@[simp, grind =] theorem psiPoly_one {R : Type*} [CommRing R] : psiPoly R 1 = 1 := by
  simp [psiPoly_def]

/-- Factorization identity $(1 - X) \Psi_m(X) = 1 - X^m$ in $R[X]$. -/
theorem one_sub_X_mul_psiPoly {R : Type*} [CommRing R] (m : ℕ) :
    (1 - X) * psiPoly R m = 1 - X ^ m := by rw [psiPoly_def, mul_comm, geom_sum_mul_neg]

@[simp, grind =] theorem eval_one_psiPoly {R : Type*} [CommRing R] (m : ℕ) :
    (psiPoly R m).eval 1 = m := by simp [psiPoly_def, eval_finsetSum]

private lemma degree_sum_X_pow_lt {R : Type*} [CommRing R] (k : ℕ) :
    (∑ j ∈ Finset.range k, (X : R[X]) ^ j).degree < (k : WithBot ℕ) := by
  induction k with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ]; exact (degree_add_le _ _).trans_lt (max_lt
      (ih.trans (WithBot.coe_lt_coe.mpr k.lt_succ_self))
      ((degree_X_pow_le k).trans_lt (WithBot.coe_lt_coe.mpr k.lt_succ_self)))

/-- For $1 \le m$, the polynomial $\Psi_m(X) \in R[X]$ is monic. -/
theorem monic_psiPoly {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) : (psiPoly R m).Monic := by
  nontriviality R; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rw [psiPoly_def,
    Finset.sum_range_succ, add_comm]; exact (monic_X_pow k).add_of_left
      ((degree_sum_X_pow_lt k).trans_eq (degree_X_pow k).symm)

@[simp] theorem natDegree_psiPoly {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    (psiPoly R m).natDegree = m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rw [psiPoly_def, Finset.sum_range_succ, add_comm,
    natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_X_pow_lt k),
    natDegree_X_pow, Nat.add_sub_cancel]

/-- For $1 \le m$ over a nontrivial commutative ring $R$, $\Psi_m(X) \neq 0$. -/
theorem psiPoly_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    psiPoly R m ≠ 0 := (monic_psiPoly hm).ne_zero

private lemma degree_psiPoly {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (hm : 1 ≤ m) :
    (psiPoly R m).degree = ((m - 1 : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (psiPoly_ne_zero hm), natDegree_psiPoly hm]

/-- Any $m$-th root of unity $\zeta \neq 1$ in an integral domain $R$ is a root of $\Psi_m(X)$. -/
theorem psiPoly_eval_eq_zero_of_pow_eq_one {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} {ζ : R}
    (hpow : ζ ^ m = 1) (hne : ζ ≠ 1) : (psiPoly R m).eval ζ = 0 := by
  have hmul : (1 - ζ) * (psiPoly R m).eval ζ = 0 := by
    simpa [eval_sub, eval_one, eval_X, eval_mul, eval_pow, hpow] using
      congrArg (eval ζ) (one_sub_X_mul_psiPoly (R := R) m)
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)

/-- Cyclotomic product factorization $\prod_{d \mid m,\, d \neq 1} \Phi_d(X) = \Psi_m(X)$
for $m \ge 1$. -/
theorem prod_cyclotomic_eq_psiPoly {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    ∏ i ∈ m.divisors.erase 1, cyclotomic i R = psiPoly R m := by
  rw [psiPoly_def]; exact prod_cyclotomic_eq_geom_sum hm R

/-- Over a characteristic-zero field $K$, $1 - X$ and $\Psi_m(X)$ are coprime for all $m \ge 1$. -/
theorem isCoprime_one_sub_X_psiPoly {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m) :
    IsCoprime (1 - X) (psiPoly K m) := by
  obtain ⟨q, hq⟩ : X - C (1 : K) ∣ psiPoly K m - C (m : K) := by
    simpa [eval_one_psiPoly] using X_sub_C_dvd_sub_C_eval (a := (1 : K)) (p := psiPoly K m)
  refine ⟨C (m : K)⁻¹ * q, C (m : K)⁻¹, ?_⟩
  rw [show C (m : K)⁻¹ * q * (1 - X) + C (m : K)⁻¹ * psiPoly K m = C (m : K)⁻¹ *
      (-((X - C (1 : K)) * q) + psiPoly K m) by simp only [C_1]; ring, ← hq,
    show -(psiPoly K m - C (m : K)) + psiPoly K m = C (m : K) by ring, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), C_1]

/-- If $\gcd(m, n) = 1$ with $1 \le m$ and $1 \le n$ over an integral domain $R$, then
$\Psi_m(X)$ and $\Psi_n(X)$ are coprime in $R[X]$. -/
theorem isCoprime_psiPoly {R : Type*} [CommRing R] [IsDomain R] {m n : ℕ}
    (hcop : Nat.Coprime m n) (hm : 1 ≤ m) (hn : 1 ≤ n) : IsCoprime (psiPoly R m) (psiPoly R n) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, a * m = b * n + 1 := by
    rcases eq_or_lt_of_le hn with rfl | hn1
    · exact ⟨1, m - 1, by omega⟩
    · obtain ⟨a, _, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hn1
      have hdiv := Nat.div_add_mod (m * a) n; rw [ha] at hdiv
      exact ⟨a, (m * a) / n, by linarith [mul_comm a m, mul_comm n (m * a / n)]⟩
  let A : R[X] := ∑ i ∈ Finset.range a, (X ^ m) ^ i
  let B : R[X] := ∑ i ∈ Finset.range b, (X ^ n) ^ i
  have h1X : (1 - X : R[X]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : R[X] ↦ p.coeff 0) h0; simp at hc
  refine ⟨A, -X * B, mul_left_cancel₀ h1X ?_⟩
  rw [show (1 - X) * (A * psiPoly R m + (-X * B) * psiPoly R n) = (1 - X) * psiPoly R m * A -
      X * ((1 - X) * psiPoly R n * B) by ring, show (1 - X) * psiPoly R m * A = 1 - X ^ (a * m)
      by rw [one_sub_X_mul_psiPoly, mul_comm (1 - X ^ m), geom_sum_mul_neg, ← pow_mul,
        mul_comm m a], show (1 - X) * psiPoly R n * B = 1 - X ^ (b * n) by
      rw [one_sub_X_mul_psiPoly, mul_comm (1 - X ^ n), geom_sum_mul_neg, ← pow_mul, mul_comm n b],
    hab, pow_add, pow_one]; ring

/-- Substitution Rule 1: the remainder of $X^j$ modulo $\Psi_m(X)$ over any field $K$
($1 \le m$). -/
theorem mod_psiPoly_X_pow {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (X ^ j : K[X]) % psiPoly K m =
      if j % m ≠ m - 1 then X ^ (j % m) else -∑ i ∈ Finset.range (m - 1), X ^ i := by
  have hdvd_pow : psiPoly K m ∣ (X ^ j : K[X]) - X ^ (j % m) := by
    have hsub : (X ^ m : K[X]) - 1 ∣ X ^ (m * (j / m)) - 1 := by
      simpa [pow_mul, one_pow] using sub_dvd_pow_sub_pow (X ^ m : K[X]) 1 (j / m)
    have hpsi : psiPoly K m ∣ (X ^ m : K[X]) - 1 := ⟨X - 1, by rw [mul_comm,
      show (X - 1 : K[X]) = -(1 - X) by ring, neg_mul, one_sub_X_mul_psiPoly, neg_sub]⟩
    conv_rhs => rw [← Nat.div_add_mod j m, add_comm, pow_add]
    simpa [mul_sub, mul_one] using dvd_mul_of_dvd_right (hpsi.trans hsub) (X ^ (j % m))
  rw [mod_eq_of_dvd_sub hdvd_pow]; split_ifs with hne
  · have hlt : j % m < m - 1 := by have := Nat.mod_lt j (by omega : 0 < m); omega
    rw [mod_eq_self_iff (psiPoly_ne_zero hm), degree_psiPoly hm, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hlt
  · rw [show j % m = m - 1 by omega]
    have hdvd_sum : psiPoly K m ∣ (X ^ (m - 1) : K[X]) - (-∑ i ∈ Finset.range (m - 1), X ^ i) :=
      ⟨1, by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
             rw [Nat.add_sub_cancel, psiPoly_def, Finset.sum_range_succ]; ring⟩
    rw [mod_eq_of_dvd_sub hdvd_sum, mod_eq_self_iff (psiPoly_ne_zero hm), degree_psiPoly hm,
      degree_neg]; exact degree_sum_X_pow_lt (m - 1)

private lemma C_mul_mod_psiPoly {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) (c : K) (p : K[X]) :
    (C c * p) % psiPoly K m = C c * (p % psiPoly K m) := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [mod_eq_of_dvd_sub (by rw [← mul_sub]; exact dvd_mul_of_dvd_right ⟨p / psiPoly K m,
        sub_eq_iff_eq_add.mpr (EuclideanDomain.div_add_mod p (psiPoly K m)).symm⟩ _),
      mod_eq_self_iff (psiPoly_ne_zero hm), degree_C_mul hc]
    exact degree_mod_lt p (psiPoly_ne_zero hm)

/-- Worked example of Remainder Substitution Rule 1 modulo $\Psi_3(X) = X^2 + X + 1$:
$(X^{101} + 5 X^{31}) \bmod \Psi_3(X) = 4 X - 1$. -/
theorem mod_psiPoly_three_example : (X ^ 101 + 5 * X ^ 31 : ℚ[X]) % psiPoly ℚ 3 = 4 * X - 1 := by
  rw [add_mod, show (X ^ 101 : ℚ[X]) % psiPoly ℚ 3 = -(1 + X) by
      rw [mod_psiPoly_X_pow (by decide : 1 ≤ 3) 101]; simp [Finset.sum_range_succ],
    ← C_ofNat (R := ℚ) 5, C_mul_mod_psiPoly (by decide : 1 ≤ 3), show (X ^ 31 : ℚ[X]) %
      psiPoly ℚ 3 = X by rw [mod_psiPoly_X_pow (by decide : 1 ≤ 3) 31]; simp, C_ofNat]; ring

end PsiPoly

/-! ### Degenerate Bernoulli series, numbers, and higher-order reciprocal numbers -/

section DegBernSeries

open PowerSeries

/-- Carlitz's formal degenerate Bernoulli exponential generating series
$\sum_{k=0}^\infty \beta_k(\lambda) \frac{X^k}{k!} = \frac{X}{(1 + \lambda X)^{1/\lambda} - 1}
\in \mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def degBernoulliSeries (lam : ℚ) : PowerSeries ℚ :=
  (PowerSeries.mk fun n ↦ degenerateDescFactorial lam 1 (n + 1) / ((n + 1).factorial : ℚ))⁻¹

/-- Unfolding identity for `degBernoulliSeries`. -/
theorem degBernoulliSeries_def (lam : ℚ) : degBernoulliSeries lam = (PowerSeries.mk fun n ↦
    degenerateDescFactorial lam 1 (n + 1) / ((n + 1).factorial : ℚ))⁻¹ := rfl

private lemma degExp_one_sub_one_eq (lam : ℚ) : degExp lam 1 - 1 = X * PowerSeries.mk fun n ↦
    degenerateDescFactorial lam 1 (n + 1) / ((n + 1).factorial : ℚ) := by
  ext n; cases n <;> simp [div_eq_inv_mul]

private lemma constantCoeff_degExp_shift (lam : ℚ) : constantCoeff (PowerSeries.mk fun n ↦
    degenerateDescFactorial lam 1 (n + 1) / ((n + 1).factorial : ℚ)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp

@[simp] theorem constantCoeff_degBernoulliSeries (lam : ℚ) :
    constantCoeff (degBernoulliSeries lam) = 1 := by
  rw [degBernoulliSeries_def, constantCoeff_inv, constantCoeff_degExp_shift, inv_one]

/-- Inverse relation $X \cdot (\mathrm{degBernoulliSeries}\;\lambda)^{-1} = e_\lambda^1(X) - 1$. -/
theorem X_mul_inv_degBernoulliSeries (lam : ℚ) :
    (X : PowerSeries ℚ) * (degBernoulliSeries lam)⁻¹ = degExp lam 1 - 1 := by
  rw [show (degBernoulliSeries lam)⁻¹ = PowerSeries.mk fun n ↦
        degenerateDescFactorial lam 1 (n + 1) / ((n + 1).factorial : ℚ) by
      rw [degBernoulliSeries_def, PowerSeries.inv_eq_iff_mul_eq_one]
      · exact PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_degExp_shift]; exact one_ne_zero)
      · rw [constantCoeff_inv, constantCoeff_degExp_shift, inv_one]; exact one_ne_zero,
    ← degExp_one_sub_one_eq]

/-- Generating identity $\mathrm{degBernoulliSeries}\;\lambda \cdot (e_\lambda^1(X) - 1) = X$. -/
theorem degBernoulliSeries_mul_degExp_sub_one (lam : ℚ) : degBernoulliSeries lam *
    (degExp lam 1 - 1) = X := by rw [degExp_one_sub_one_eq, mul_comm (X : PowerSeries ℚ),
  ← mul_assoc, degBernoulliSeries_def, PowerSeries.inv_mul_cancel _
    (by rw [constantCoeff_degExp_shift]; exact one_ne_zero), one_mul]

end DegBernSeries

/-- Carlitz's $k$-th degenerate Bernoulli number $\beta_k(\lambda) \in \mathbb{Q}$. -/
noncomputable def degBernoulli (lam : ℚ) (k : ℕ) : ℚ :=
  (k.factorial : ℚ) * PowerSeries.coeff k (degBernoulliSeries lam)

/-- Unfolding identity for `degBernoulli`. -/
theorem degBernoulli_def (lam : ℚ) (k : ℕ) : degBernoulli lam k =
    (k.factorial : ℚ) * PowerSeries.coeff k (degBernoulliSeries lam) := rfl

@[simp, grind =] theorem degBernoulli_zero (lam : ℚ) : degBernoulli lam 0 = 1 := by
  rw [degBernoulli_def, PowerSeries.coeff_zero_eq_constantCoeff]; simp

/-- Coefficient extraction
$\mathrm{coeff}_k(\mathrm{degBernoulliSeries}\;\lambda) = \beta_k(\lambda) / k!$. -/
theorem coeff_degBernoulliSeries (lam : ℚ) (k : ℕ) : PowerSeries.coeff k
    (degBernoulliSeries lam) = degBernoulli lam k / (k.factorial : ℚ) := by
  rw [degBernoulli_def]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

/-- The $k$-th reciprocal degenerate Bernoulli number $\tilde{\beta}_k(m) = m^k \beta_k(1/m)$. -/
noncomputable def recipDegBernoulli (m k : ℕ) : ℚ := (m : ℚ) ^ k * degBernoulli (m : ℚ)⁻¹ k

/-- Unfolding identity for `recipDegBernoulli`. -/
theorem recipDegBernoulli_def (m k : ℕ) :
    recipDegBernoulli m k = (m : ℚ) ^ k * degBernoulli (m : ℚ)⁻¹ k := rfl

@[simp, grind =] theorem recipDegBernoulli_zero (m : ℕ) : recipDegBernoulli m 0 = 1 := by
  simp [recipDegBernoulli_def]

/-- The $k$-th order-$r$ reciprocal degenerate Bernoulli number $\tilde{\beta}_k^{(r)}(m)$. -/
noncomputable def recipDegBernoulliOrder (r m k : ℕ) : ℚ := (-1 : ℚ) ^ k * (k.factorial : ℚ) *
  PowerSeries.coeff k ((PowerSeries.mk fun j ↦
    (-1 : ℚ) ^ j * recipDegBernoulli m j / (j.factorial : ℚ)) ^ r)

/-- Unfolding identity for `recipDegBernoulliOrder`. -/
theorem recipDegBernoulliOrder_def (r m k : ℕ) : recipDegBernoulliOrder r m k =
    (-1 : ℚ) ^ k * (k.factorial : ℚ) * PowerSeries.coeff k ((PowerSeries.mk fun j ↦
      (-1 : ℚ) ^ j * recipDegBernoulli m j / (j.factorial : ℚ)) ^ r) := rfl

@[simp, grind =] theorem recipDegBernoulliOrder_zero_left (m k : ℕ) :
    recipDegBernoulliOrder 0 m k = if k = 0 then 1 else 0 := by
  rw [recipDegBernoulliOrder_def, pow_zero, PowerSeries.coeff_one]; cases k <;> simp

@[simp, grind =] theorem recipDegBernoulliOrder_one_left (m k : ℕ) :
    recipDegBernoulliOrder 1 m k = recipDegBernoulli m k := by
  rw [recipDegBernoulliOrder_def, pow_one, PowerSeries.coeff_mk]
  have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; simp
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  linear_combination recipDegBernoulli m k * hsq

@[simp, grind =] theorem recipDegBernoulliOrder_zero_right (r m : ℕ) :
    recipDegBernoulliOrder r m 0 = 1 := by
  rw [recipDegBernoulliOrder_def, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp

private lemma one_sub_X_pow_eq (m : ℕ) : (1 - PowerSeries.X : PowerSeries ℚ) ^ m = 1 -
    PowerSeries.X * (((psiPoly ℚ m).comp (1 - Polynomial.X) : ℚ[X]) : PowerSeries ℚ) := by
  have hp := congrArg (fun p : ℚ[X] ↦ (p.comp (1 - Polynomial.X) : PowerSeries ℚ))
    (one_sub_X_mul_psiPoly (R := ℚ) m)
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp,
    Polynomial.pow_comp, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, Polynomial.coe_pow, sub_sub_cancel] at hp; linear_combination hp

private lemma rescale_neg_nat_degExp_one {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.rescale (-(m : ℚ)) (PowerSeries.degExp (m : ℚ)⁻¹ 1) =
      (1 - PowerSeries.X : PowerSeries ℚ) ^ m := by
  ext k; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, smul_eq_mul, mul_left_comm,
    pow_mul_degenerateDescFactorial, show (1 - PowerSeries.X : PowerSeries ℚ) ^ m =
      PowerSeries.rescale (-1 : ℚ) (((1 + Polynomial.X : ℚ[X]) ^ m : ℚ[X]) : PowerSeries ℚ) by
      simp [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
        PowerSeries.rescale_X, sub_eq_add_neg], PowerSeries.coeff_rescale, Polynomial.coeff_coe,
    Polynomial.coeff_one_add_X_pow, neg_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
    mul_one, show degenerateDescFactorial (-1 : ℚ) (-(m : ℚ)) k = (-1 : ℚ) ^ k *
      degenerateDescFactorial (1 : ℚ) (m : ℚ) k by rw [pow_mul_degenerateDescFactorial]; simp,
    degenerateDescFactorial_one_left, descPochhammer_eval_eq_descFactorial,
    show (m.descFactorial k : ℚ) = (m.choose k : ℚ) * (k.factorial : ℚ) by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m k).trans (mul_comm _ _)]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

/-- Generating identity for reciprocal degenerate Bernoulli numbers:
$\Psi_m(1 - X) \sum_{k=0}^\infty (-1)^k \frac{\tilde{\beta}_k(m)}{k!} X^k = m$ for $1 \le m$. -/
theorem psiPoly_comp_one_sub_X_mul_recipDegBernoulli {m : ℕ} (hm : 1 ≤ m) :
    (((psiPoly ℚ m).comp (1 - Polynomial.X) : ℚ[X]) : PowerSeries ℚ) *
      PowerSeries.mk (fun k ↦ (-1 : ℚ) ^ k * recipDegBernoulli m k / (k.factorial : ℚ)) =
      PowerSeries.C (m : ℚ) := by
  rw [show PowerSeries.mk (fun k ↦ (-1 : ℚ) ^ k * recipDegBernoulli m k / (k.factorial : ℚ)) =
      PowerSeries.rescale (-(m : ℚ)) (degBernoulliSeries (m : ℚ)⁻¹) by
    ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, coeff_degBernoulliSeries,
      recipDegBernoulli_def, neg_eq_neg_one_mul, mul_pow]; ring]
  have hres := congrArg (PowerSeries.rescale (-(m : ℚ)))
    (degBernoulliSeries_mul_degExp_sub_one (m : ℚ)⁻¹)
  rw [map_mul, map_sub, map_one, rescale_neg_nat_degExp_one hm, PowerSeries.rescale_X,
    one_sub_X_pow_eq, sub_sub_cancel_left] at hres
  exact mul_left_cancel₀ PowerSeries.X_ne_zero (by
    linear_combination -hres - PowerSeries.X * (map_neg (PowerSeries.C (R := ℚ)) (m : ℚ)))

/-- Higher-order generating identity:
$\Psi_m(1 - X)^r \sum_{k=0}^\infty (-1)^k \frac{\tilde{\beta}_k^{(r)}(m)}{k!} X^k = m^r$
for $1 \le m$. -/
theorem psiPoly_comp_one_sub_X_pow_mul_recipDegBernoulliOrder {r m : ℕ} (hm : 1 ≤ m) :
    (((psiPoly ℚ m).comp (1 - Polynomial.X) : ℚ[X]) : PowerSeries ℚ) ^ r *
      PowerSeries.mk (fun k ↦ (-1 : ℚ) ^ k * recipDegBernoulliOrder r m k / (k.factorial : ℚ)) =
      PowerSeries.C ((m : ℚ) ^ r) := by
  rw [show PowerSeries.mk (fun k ↦ (-1 : ℚ) ^ k * recipDegBernoulliOrder r m k /
      (k.factorial : ℚ)) = (PowerSeries.mk fun j ↦
        (-1 : ℚ) ^ j * recipDegBernoulli m j / (j.factorial : ℚ)) ^ r by
      ext k; rw [PowerSeries.coeff_mk, recipDegBernoulliOrder_def]
      have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; simp
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
      linear_combination PowerSeries.coeff k ((PowerSeries.mk fun j ↦
        (-1 : ℚ) ^ j * recipDegBernoulli m j / (j.factorial : ℚ)) ^ r) * hsq,
    ← mul_pow, psiPoly_comp_one_sub_X_mul_recipDegBernoulli hm, map_pow]

/-- Finiteness instance for $r$-tuples of natural numbers summing to $k$. -/
scoped instance instFintypeTupleSum (r k : ℕ) : Fintype {f : Fin r → ℕ // ∑ i, f i = k} :=
  Fintype.ofEquiv ↥(Finset.finAntidiagonal r k)
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_finAntidiagonal)

/-- Multinomial expansion of the order-$r$ reciprocal degenerate Bernoulli number
$\tilde{\beta}_k^{(r)}(m)$. -/
theorem recipDegBernoulliOrder_eq_sum (r m k : ℕ) : recipDegBernoulliOrder r m k =
    ∑ l : {f : Fin r → ℕ // ∑ i, f i = k}, ((k.factorial : ℚ) / ∏ i, ((l.1 i).factorial : ℚ)) *
      ∏ i, recipDegBernoulli m (l.1 i) := by
  let S := PowerSeries.mk fun j ↦ (-1 : ℚ) ^ j * recipDegBernoulli m j / (j.factorial : ℚ)
  rw [recipDegBernoulliOrder_def, show PowerSeries.coeff k (S ^ r) = ∑ l :
      {f : Fin r → ℕ // ∑ i, f i = k}, ((-1 : ℚ) ^ k * ∏ i, recipDegBernoulli m (l.1 i)) /
        ∏ i, ((l.1 i).factorial : ℚ) by
      rw [show S ^ r = ∏ _i : Fin r, S by rw [Finset.prod_const, Finset.card_univ,
        Fintype.card_fin], PowerSeries.coeff_prod]
      refine Finset.sum_bij (fun g hg ↦ ⟨fun i ↦ g i, by simpa using
        (Finset.mem_finsuppAntidiag.mp hg).1⟩) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by
        ext i; exact congrArg (fun x ↦ x.1 i) h) (fun l _ ↦ ⟨Finsupp.equivFunOnFinite.symm l.1,
        Finset.mem_finsuppAntidiag.mpr ⟨by simpa using l.2, Finset.subset_univ _⟩, by ext i; simp⟩)
        fun g hg ↦ ?_
      simp only [S, PowerSeries.coeff_mk, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, show ∑ i : Fin r, g i = k by
          simpa using (Finset.mem_finsuppAntidiag.mp hg).1], Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← mul_pow]; simp
  linear_combination ((k.factorial : ℚ) * ∏ i, recipDegBernoulli m (l.1 i)) /
    (∏ i, ((l.1 i).factorial : ℚ)) * hsq

/-! ### Residue polynomials `fPoly`, `recipDegBernoulliPoly`, and evaluation at `1` -/

section FPolyPart

open Polynomial

/-- The auxiliary remainder polynomial
$f_k^{(m)}(X) = \left(-\frac{1}{m} X \Psi'_m(X)\right)^k \bmod \Psi_m(X)$ ($f_0^{(m)} = 1$). -/
noncomputable def fPoly (m k : ℕ) : ℚ[X] :=
  if k = 0 then 1 else ((-C ((m : ℚ)⁻¹) * (X * (psiPoly ℚ m).derivative)) ^ k) % psiPoly ℚ m

/-- Unfolding identity for `fPoly`. -/
theorem fPoly_def (m k : ℕ) : fPoly m k = if k = 0 then 1
    else ((-C ((m : ℚ)⁻¹) * (X * (psiPoly ℚ m).derivative)) ^ k) % psiPoly ℚ m := rfl

@[simp, grind =] theorem fPoly_zero (m : ℕ) : fPoly m 0 = 1 := by simp [fPoly_def]

/-- The reciprocal degenerate Bernoulli polynomial
$\tilde{\beta}_k(m, X) = (-1)^k k!\, f_k^{(m)}(X) \in \mathbb{Q}[X]$. -/
noncomputable def recipDegBernoulliPoly (m k : ℕ) : ℚ[X] :=
  C ((-1 : ℚ) ^ k * (k.factorial : ℚ)) * fPoly m k

/-- Unfolding identity for `recipDegBernoulliPoly`. -/
theorem recipDegBernoulliPoly_def (m k : ℕ) :
    recipDegBernoulliPoly m k = C ((-1 : ℚ) ^ k * (k.factorial : ℚ)) * fPoly m k := rfl

@[simp, grind =] theorem recipDegBernoulliPoly_zero (m : ℕ) :
    recipDegBernoulliPoly m 0 = 1 := by simp [recipDegBernoulliPoly_def]

private lemma one_sub_X_mul_neg_inv_X_mul_derivative_psiPoly {m : ℕ} (hm : 1 ≤ m) :
    (1 - X) * (-C ((m : ℚ)⁻¹) * (X * (psiPoly ℚ m).derivative)) =
      1 - (C ((m : ℚ)⁻¹) * X + (1 - X)) * psiPoly ℚ m := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv := congrArg (fun p : ℚ[X] ↦ X * derivative p) (one_sub_X_mul_psiPoly (R := ℚ) m)
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X, zero_sub,
    derivative_X_pow] at hderiv; rw [show (X : ℚ[X]) * -(C (m : ℚ) * X ^ (m - 1)) = -C (m : ℚ) *
      X ^ m by rw [mul_neg, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm, neg_mul],
    show (X : ℚ[X]) ^ m = 1 - (1 - X) * psiPoly ℚ m by rw [one_sub_X_mul_psiPoly]; ring] at hderiv
  have hinv : C (m : ℚ)⁻¹ * C (m : ℚ) = 1 := by rw [← C_mul, inv_mul_cancel₀ hm0, C_1]
  have hid : -C (m : ℚ)⁻¹ * (X * (-1 * psiPoly ℚ m + (1 - X) * (psiPoly ℚ m).derivative) -
      (-C (m : ℚ) * (1 - (1 - X) * psiPoly ℚ m))) = 0 := by rw [hderiv]; simp
  linear_combination hid + (1 - (1 - X) * psiPoly ℚ m) * hinv

private lemma fPoly_succ (m k : ℕ) : fPoly m (k + 1) =
    (-C ((m : ℚ)⁻¹) * (X * (psiPoly ℚ m).derivative) * fPoly m k) % psiPoly ℚ m := by
  cases k with
  | zero => simp [fPoly_def, pow_one]
  | succ k =>
    refine mod_eq_of_dvd_sub ?_
    let q : ℚ[X] := -C ((m : ℚ)⁻¹) * (X * (psiPoly ℚ m).derivative)
    have hdvd : psiPoly ℚ m ∣ q ^ (k + 1) - fPoly m (k + 1) := by
      rw [fPoly_def, ite_eq_right (Nat.succ_ne_zero k)]; exact ⟨q ^ (k + 1) / psiPoly ℚ m,
        sub_eq_iff_eq_add.mpr (EuclideanDomain.div_add_mod _ (psiPoly ℚ m)).symm⟩
    change psiPoly ℚ m ∣ q ^ (k + 2) - q * fPoly m (k + 1)
    rw [pow_succ', ← mul_sub]; exact dvd_mul_of_dvd_right hdvd _

private lemma fPoly_sub_one_sub_X_mul_fPoly_succ {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    fPoly m k - (1 - X) * fPoly m (k + 1) = C ((fPoly m k).eval 1 / (m : ℚ)) * psiPoly ℚ m := by
  rcases eq_or_lt_of_le hm with rfl | hm1
  · cases k <;> simp [fPoly_def]
  · have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let q : ℚ[X] := -C ((m : ℚ)⁻¹) * (X * (psiPoly ℚ m).derivative)
    have hf_nd : ∀ j : ℕ, (fPoly m j).natDegree < m - 1 := fun j ↦ by cases j with
      | zero => rw [fPoly_zero, natDegree_one]; omega
      | succ j => rw [fPoly_def, ite_eq_right (Nat.succ_ne_zero j), ← natDegree_psiPoly
          (R := ℚ) hm]; exact natDegree_mod_lt _ (by rw [natDegree_psiPoly hm]; omega)
    have h1X : (1 - X : ℚ[X]).natDegree ≤ 1 := by simpa using natDegree_sub_le (1 : ℚ[X]) X
    obtain ⟨Q, hQ⟩ : psiPoly ℚ m ∣ fPoly m k - (1 - X) * fPoly m (k + 1) := by
      rw [show fPoly m k - (1 - X) * fPoly m (k + 1) = (C ((m : ℚ)⁻¹) * X + (1 - X)) * fPoly m k *
          psiPoly ℚ m + (1 - X) * (q * fPoly m k - fPoly m (k + 1)) by
        dsimp only [q]
        linear_combination -(fPoly m k * one_sub_X_mul_neg_inv_X_mul_derivative_psiPoly hm)]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (by rw [fPoly_succ]; exact ⟨q *
        fPoly m k / psiPoly ℚ m, sub_eq_iff_eq_add.mpr (EuclideanDomain.div_add_mod _ _).symm⟩) _)
    have hQC : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero (by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hnd := (natDegree_sub_le (fPoly m k) ((1 - X) * fPoly m (k + 1))).trans
          (max_le (hf_nd k).le (natDegree_mul_le.trans (by have := hf_nd (k + 1); omega)))
        rw [hQ, natDegree_mul (psiPoly_ne_zero hm) hQ0, natDegree_psiPoly hm] at hnd; omega)
    have hev := congrArg (eval 1) hQ; rw [hQC, eval_sub, eval_mul, eval_sub, eval_one, eval_X,
      sub_self, zero_mul, sub_zero, eval_mul, eval_one_psiPoly, eval_C] at hev
    rw [hQ, hQC, show Q.coeff 0 = (fPoly m k).eval 1 / (m : ℚ) by field_simp [hm0]; linarith,
      mul_comm]

/-- Evaluation of $f_k^{(m)}(X)$ at $X = 1$ equals $(-1)^k \tilde{\beta}_k(m) / k!$
for $1 \le m$. -/
theorem fPoly_eval_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (fPoly m k).eval 1 = (-1 : ℚ) ^ k * recipDegBernoulli m k / (k.factorial : ℚ) := by
  let S := PowerSeries.mk fun j ↦ (-1 : ℚ) ^ j * recipDegBernoulli m j / (j.factorial : ℚ)
  let N := k + 1
  have hcoe : ∀ (s : Finset ℕ) (f : ℕ → ℚ[X]), ((∑ j ∈ s, f j : ℚ[X]) : PowerSeries ℚ) =
      ∑ j ∈ s, (f j : PowerSeries ℚ) := fun s f ↦ by ext n; simp [Polynomial.coeff_coe]
  have hcomp := congrArg (fun p : ℚ[X] ↦ (p.comp (1 - X) : PowerSeries ℚ))
    (show 1 - (1 - X) ^ N * fPoly m N = psiPoly ℚ m * ∑ j ∈ Finset.range N,
        C ((fPoly m j).eval 1 / (m : ℚ)) * (1 - X) ^ j by
      have hsum := Finset.sum_range_sub' (fun j ↦ (1 - X) ^ j * fPoly m j) N
      simp only [pow_zero, fPoly_zero, mul_one] at hsum; rw [← hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [pow_succ, mul_assoc, ← mul_sub, fPoly_sub_one_sub_X_mul_fPoly_succ hm j]; ring)
  simp only [sub_comp, one_comp, mul_comp, pow_comp, show (1 - X : ℚ[X]).comp (1 - X) = X by
      simp [sub_comp, one_comp, X_comp], Polynomial.sum_comp, C_comp, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, hcoe,
    Polynomial.coe_C] at hcomp
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoeff := congrArg (PowerSeries.coeff k) (congrArg
    (fun f : PowerSeries ℚ ↦ PowerSeries.C (m : ℚ)⁻¹ * S * f) hcomp)
  rw [show (PowerSeries.C (m : ℚ)⁻¹ * S) * ((((psiPoly ℚ m).comp (1 - X) : ℚ[X]) :
        PowerSeries ℚ) * ∑ j ∈ Finset.range N, PowerSeries.C ((fPoly m j).eval 1 / (m : ℚ)) *
          (PowerSeries.X : PowerSeries ℚ) ^ j) = ∑ j ∈ Finset.range N, PowerSeries.C
        ((fPoly m j).eval 1 / (m : ℚ)) * (PowerSeries.X : PowerSeries ℚ) ^ j by rw [mul_assoc
          (PowerSeries.C (m : ℚ)⁻¹), ← mul_assoc S, mul_comm S,
          psiPoly_comp_one_sub_X_mul_recipDegBernoulli hm, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hm0, map_one, one_mul], mul_sub, mul_one, map_sub,
    PowerSeries.coeff_C_mul, show PowerSeries.coeff k (PowerSeries.C (m : ℚ)⁻¹ * S *
      ((PowerSeries.X : PowerSeries ℚ) ^ N * (((fPoly m N).comp (1 - X) : ℚ[X]) :
        PowerSeries ℚ))) = 0 by rw [mul_left_comm, PowerSeries.coeff_X_pow_mul',
          ite_eq_right (by simp [N])], sub_zero, show PowerSeries.coeff k (∑ j ∈ Finset.range N,
      PowerSeries.C ((fPoly m j).eval 1 / (m : ℚ)) * (PowerSeries.X : PowerSeries ℚ) ^ j) =
      (fPoly m k).eval 1 / (m : ℚ) by rw [map_sum]; simp_rw [PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self k))], PowerSeries.coeff_mk] at hcoeff
  field_simp [hm0] at hcoeff ⊢; linarith

/-- Evaluation of $\tilde{\beta}_k(m, X)$ at $X = 1$ recovers $\tilde{\beta}_k(m)$ for $1 \le m$. -/
theorem recipDegBernoulliPoly_eval_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (recipDegBernoulliPoly m k).eval 1 = recipDegBernoulli m k := by
  rw [recipDegBernoulliPoly_def, eval_mul, eval_C, fPoly_eval_one hm k]
  have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; simp
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  linear_combination recipDegBernoulli m k * hsq

end FPolyPart

/-! ### Gessel's formula -/

private noncomputable def negLogOneSubSeries : PowerSeries ℚ :=
  -PowerSeries.rescale (-1 : ℚ) (PowerSeries.log ℚ)

private lemma constantCoeff_negLogOneSubSeries :
    PowerSeries.constantCoeff negLogOneSubSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, negLogOneSubSeries, map_neg,
    PowerSeries.coeff_rescale, PowerSeries.coeff_log]; simp

private lemma subst_rescale (c : ℚ) (f g : PowerSeries ℚ) (hg : PowerSeries.HasSubst g) :
    (PowerSeries.rescale c f).subst g = f.subst (PowerSeries.C c * g) := by
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.smul_X' c) hg, PowerSeries.subst_smul hg, PowerSeries.subst_X hg,
    PowerSeries.smul_eq_C_mul]

private lemma exp_subst_C_mul_negLogOneSubSeries_mul_one_sub_pow (m : ℕ) :
    (PowerSeries.exp ℚ).subst (PowerSeries.C (m : ℚ) * negLogOneSubSeries) *
        (1 - PowerSeries.X : PowerSeries ℚ) ^ m = 1 := by
  have hsubNegT : PowerSeries.HasSubst (-negLogOneSubSeries) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [constantCoeff_negLogOneSubSeries])
  have hsubmT : PowerSeries.HasSubst (PowerSeries.C (m : ℚ) * negLogOneSubSeries) :=
    (PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_negLogOneSubSeries).mul_right
  have hsubNegX : PowerSeries.HasSubst (-PowerSeries.X : PowerSeries ℚ) := by simpa using
    (PowerSeries.HasSubst.smul_X' (-1 : ℚ) :
      PowerSeries.HasSubst ((-1 : ℚ) • (PowerSeries.X : PowerSeries ℚ)))
  rw [show (1 - PowerSeries.X : PowerSeries ℚ) ^ m = (PowerSeries.evalNegHom
      (PowerSeries.exp ℚ)).subst (PowerSeries.C (m : ℚ) * negLogOneSubSeries) by
      rw [← show (PowerSeries.exp ℚ).subst (-negLogOneSubSeries) = 1 - PowerSeries.X by
          rw [show -negLogOneSubSeries = (PowerSeries.log ℚ).subst (-PowerSeries.X) by
              rw [negLogOneSubSeries, neg_neg, PowerSeries.rescale_eq_subst, neg_one_smul],
            ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hsubNegX,
            PowerSeries.subst_exp_log, PowerSeries.subst_add hsubNegX, PowerSeries.subst_X hsubNegX,
            ← PowerSeries.coe_substAlgHom hsubNegX, map_one, ← sub_eq_add_neg],
        ← PowerSeries.subst_pow hsubNegT (PowerSeries.exp ℚ) m, PowerSeries.exp_pow_eq_rescale_exp,
        subst_rescale _ _ _ hsubNegT, show PowerSeries.C (m : ℚ) * (-negLogOneSubSeries) =
          -(PowerSeries.C (m : ℚ) * negLogOneSubSeries) by ring, PowerSeries.evalNegHom,
        subst_rescale _ _ _ hsubmT, show PowerSeries.C (-1 : ℚ) = -1 by rw [map_neg, map_one],
        neg_one_mul], ← PowerSeries.subst_mul hsubmT, PowerSeries.exp_mul_exp_neg_eq_one,
    ← PowerSeries.coe_substAlgHom hsubmT, map_one]

private lemma coeff_negLogOneSubSeries_pow (j n : ℕ) : PowerSeries.coeff n
    (negLogOneSubSeries ^ j) = (j.factorial : ℚ) * (Nat.stirlingFirst n j : ℚ) /
      (n.factorial : ℚ) := by
  have hres : ∀ (c : ℚ) (f : PowerSeries ℚ), PowerSeries.rescale (-1 : ℚ) (c • f) =
      c • PowerSeries.rescale (-1 : ℚ) f := fun c f ↦ by
    ext k; simp [PowerSeries.coeff_rescale]; ring
  rw [show negLogOneSubSeries ^ j = (-1 : ℚ) ^ j • PowerSeries.rescale (-1 : ℚ)
        ((PowerSeries.log ℚ) ^ j) by rw [negLogOneSubSeries, neg_pow, PowerSeries.smul_eq_C_mul,
        map_pow, map_neg, map_one, ← map_pow],
    PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow, hres, PowerSeries.coeff_smul,
    PowerSeries.coeff_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_stirlingFirstPow,
    eq_ratCast, Rat.cast_id, Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, smul_eq_mul, smul_eq_mul]
  rcases lt_or_ge n j with hlt | hle
  · simp [Nat.stirlingFirst_eq_zero_of_lt hlt]
  · have hsign : (-1 : ℚ) ^ j * ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - j)) = 1 := by
      rw [← pow_add, ← pow_add, show j + (n + (n - j)) = 2 * n by omega, pow_mul]; norm_num
    rw [show (-1 : ℚ) ^ j * ((j.factorial : ℚ) * ((-1 : ℚ) ^ n * (((-1 : ℚ) ^ (n - j) *
        (Nat.stirlingFirst n j : ℚ)) / (n.factorial : ℚ)))) = ((-1 : ℚ) ^ j * ((-1 : ℚ) ^ n *
        (-1 : ℚ) ^ (n - j))) * ((j.factorial : ℚ) * (Nat.stirlingFirst n j : ℚ) /
        (n.factorial : ℚ)) by ring, hsign, one_mul]

private lemma bernoulliPowerSeries_subst_C_mul_negLogOneSubSeries {m : ℕ} (hm : 1 ≤ m) :
    ((bernoulliPowerSeries ℚ).subst (PowerSeries.C (m : ℚ) * negLogOneSubSeries)) *
        PowerSeries.X = (PowerSeries.mk (fun j ↦ (-1 : ℚ) ^ j * recipDegBernoulli m j /
          (j.factorial : ℚ)) - PowerSeries.C (m : ℚ) * PowerSeries.X) * negLogOneSubSeries := by
  let S := PowerSeries.mk fun j ↦ (-1 : ℚ) ^ j * recipDegBernoulli m j / (j.factorial : ℚ)
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsubmT : PowerSeries.HasSubst (PowerSeries.C (m : ℚ) * negLogOneSubSeries) :=
    (PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_negLogOneSubSeries).mul_right
  have hmm := congrArg (fun x ↦ x * (1 - PowerSeries.X : PowerSeries ℚ) ^ m * S)
    (congrArg (PowerSeries.substAlgHom hsubmT) (bernoulliPowerSeries_mul_exp_sub_one ℚ))
  simp only [map_mul, map_sub, map_one, PowerSeries.substAlgHom_X,
    PowerSeries.coe_substAlgHom] at hmm
  rw [mul_assoc _ ((PowerSeries.exp ℚ).subst _ - 1), sub_mul, one_mul,
    exp_subst_C_mul_negLogOneSubSeries_mul_one_sub_pow, one_sub_X_pow_eq] at hmm
  have hCm : PowerSeries.C (m : ℚ) ≠ 0 :=
    fun hC ↦ hm0 (by simpa using congrArg (PowerSeries.constantCoeff (R := ℚ)) hC)
  refine mul_left_cancel₀ hCm ?_
  rw [sub_sub_cancel, mul_assoc ((bernoulliPowerSeries ℚ).subst _), mul_assoc PowerSeries.X _ S,
    mul_assoc (PowerSeries.C (m : ℚ) * negLogOneSubSeries), sub_mul, one_mul,
    mul_assoc PowerSeries.X _ S, show PowerSeries.X * ((((psiPoly ℚ m).comp
      (1 - Polynomial.X) : ℚ[X]) : PowerSeries ℚ) * S) = PowerSeries.C (m : ℚ) * PowerSeries.X by
      rw [← mul_assoc, mul_assoc PowerSeries.X, psiPoly_comp_one_sub_X_mul_recipDegBernoulli hm,
        mul_comm]] at hmm; linear_combination hmm

/-- Gessel's explicit formula for the reciprocal degenerate Bernoulli numbers in terms of
classical Bernoulli numbers and unsigned Stirling numbers of the first kind, valid for all
$1 \le m$ and $1 \le k$. -/
theorem recipDegBernoulli_eq_gessel {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (-1 : ℚ) ^ k * recipDegBernoulli m k / (k.factorial : ℚ) =
      if k = 1 then ((m : ℚ) - 1) / 2 else ((k - 1).factorial : ℚ)⁻¹ * ∑ j ∈ Finset.Icc 2 k,
        (_root_.bernoulli j / (j : ℚ)) * (Nat.stirlingFirst (k - 1) (j - 1) : ℚ) *
          ((m : ℚ) ^ j - 1) := by
  let S := PowerSeries.mk fun j ↦ (-1 : ℚ) ^ j * recipDegBernoulli m j / (j.factorial : ℚ)
  let T : PowerSeries ℚ := negLogOneSubSeries
  have hsubT : PowerSeries.HasSubst T :=
    PowerSeries.HasSubst.of_constantCoeff_zero' constantCoeff_negLogOneSubSeries
  have hB1 : ((bernoulliPowerSeries ℚ).subst T) * PowerSeries.X = (1 - PowerSeries.X) * T := by
    simpa [show PowerSeries.mk (fun j ↦ (-1 : ℚ) ^ j * recipDegBernoulli 1 j /
        (j.factorial : ℚ)) = 1 by simpa using psiPoly_comp_one_sub_X_mul_recipDegBernoulli le_rfl]
      using bernoulliPowerSeries_subst_C_mul_negLogOneSubSeries le_rfl
  let G := PowerSeries.mk fun j ↦ _root_.bernoulli j / (j.factorial : ℚ) * ((m : ℚ) ^ j - 1)
  let H : PowerSeries ℚ := PowerSeries.mk fun j ↦ PowerSeries.coeff (j + 1) G
  have hTne : T ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h0
    simp [T, negLogOneSubSeries, PowerSeries.coeff_log] at h1
  have hHX : H.subst T * PowerSeries.X = S - 1 - PowerSeries.C ((m : ℚ) - 1) * PowerSeries.X := by
    refine mul_left_cancel₀ hTne ?_
    have hGeq : G = PowerSeries.X * H := by
      simpa [H, show PowerSeries.constantCoeff G = 0 by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp] using
        PowerSeries.sub_const_eq_X_mul_shift G
    have hGmul := congrArg (· * PowerSeries.X) (show G.subst T = (bernoulliPowerSeries ℚ).subst
        (PowerSeries.C (m : ℚ) * T) - (bernoulliPowerSeries ℚ).subst T by
      rw [show G = PowerSeries.rescale (m : ℚ) (bernoulliPowerSeries ℚ) - bernoulliPowerSeries ℚ
        by ext j; simp only [G, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_rescale,
          bernoulliPowerSeries, eq_ratCast, Rat.cast_id]; ring,
        PowerSeries.subst_sub hsubT, subst_rescale _ _ _ hsubT])
    rw [hGeq, PowerSeries.subst_mul hsubT, PowerSeries.subst_X hsubT, sub_mul,
      bernoulliPowerSeries_subst_C_mul_negLogOneSubSeries hm, hB1] at hGmul
    have hC1 : PowerSeries.C ((m : ℚ) - 1) = PowerSeries.C (m : ℚ) - 1 := by simp
    linear_combination hGmul + T * hC1 * PowerSeries.X
  have hk_eq : PowerSeries.coeff (k - 1) (H.subst T) =
      PowerSeries.coeff k S - if k = 1 then (m : ℚ) - 1 else 0 := by
    have hck := congrArg (PowerSeries.coeff k) hHX
    rw [show PowerSeries.coeff k (H.subst T * PowerSeries.X) = PowerSeries.coeff (k - 1) (H.subst T)
        by obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp, map_sub, map_sub,
      PowerSeries.coeff_one, show PowerSeries.coeff k (PowerSeries.C ((m : ℚ) - 1) * PowerSeries.X)
        = if k = 1 then (m : ℚ) - 1 else 0 by cases k with | zero => simp | succ k =>
          rw [mul_comm, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C]; cases k <;> simp,
      ite_eq_right (show k ≠ 0 by omega), sub_zero] at hck; exact hck
  rw [← show PowerSeries.coeff k S = _ from PowerSeries.coeff_mk _ _]; split_ifs with hk1
  · subst hk1; simp only [Nat.sub_self, ite_eq_left] at hk_eq; rw [show PowerSeries.coeff 0
        (H.subst T) = -(((m : ℚ) - 1) / 2) by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_eq,
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simpa
          [PowerSeries.constantCoeff_eq] using constantCoeff_negLogOneSubSeries)]
      simp only [Algebra.algebraMap_self, RingHom.id_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [H, G, _root_.bernoulli_one]; ring]
      at hk_eq; linarith
  · simp only [ite_eq_right hk1, sub_zero] at hk_eq
    rw [← hk_eq, PowerSeries.coeff_subst' hsubT]; simp only [smul_eq_mul]
    rw [show (∑ᶠ d : ℕ, PowerSeries.coeff d H * PowerSeries.coeff (k - 1) (T ^ d)) =
        ∑ d ∈ Finset.Icc 1 (k - 1), PowerSeries.coeff d H * PowerSeries.coeff (k - 1) (T ^ d) by
        rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc 1 (k - 1))]
        intro d hd; rw [Function.mem_support] at hd; rw [Finset.mem_coe, Finset.mem_Icc]
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · exact False.elim (hd (by rw [pow_zero, PowerSeries.coeff_one,
            ite_eq_right (by omega), mul_zero]))
        · exact ⟨hdpos, by by_contra hgt; exact hd (by
            rw [coeff_negLogOneSubSeries_pow, Nat.stirlingFirst_eq_zero_of_lt (by omega)]; simp)⟩,
      Finset.mul_sum]; refine Finset.sum_bij (fun d _ ↦ d + 1) (fun d hd ↦ Finset.mem_Icc.mpr
        (by rw [Finset.mem_Icc] at hd; omega)) (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun j hj ↦
      ⟨j - 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega),
        by rw [Finset.mem_Icc] at hj; omega⟩) fun d hd ↦ ?_
    rw [Finset.mem_Icc] at hd; rw [Nat.add_sub_cancel, coeff_negLogOneSubSeries_pow]
    simp only [H, G, PowerSeries.coeff_mk]; rw [Nat.factorial_succ d]; push_cast
    field_simp [show ((d + 1 : ℕ) : ℚ) ≠ 0 by positivity, Nat.cast_ne_zero.mpr
      (Nat.factorial_ne_zero d), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))]

section GPolyPart

open Polynomial

/-- Degree-$0$ evaluation $f_0^{(m)}(1) = 1$. -/
theorem fPoly_zero_eval_one (m : ℕ) : (fPoly m 0).eval 1 = 1 := by simp

/-- Degree-$1$ evaluation $f_1^{(m)}(1) = (m - 1) / 2$ for $1 \le m$. -/
theorem fPoly_one_eval_one {m : ℕ} (hm : 1 ≤ m) : (fPoly m 1).eval 1 = ((m : ℚ) - 1) / 2 := by
  rw [fPoly_eval_one hm 1, recipDegBernoulli_eq_gessel hm (le_refl 1), ite_eq_left rfl]

/-- Degree-$2$ evaluation $f_2^{(m)}(1) = (m^2 - 1) / 12$ for $1 \le m$. -/
theorem fPoly_two_eval_one {m : ℕ} (hm : 1 ≤ m) : (fPoly m 2).eval 1 = ((m : ℚ) ^ 2 - 1) / 12 := by
  rw [fPoly_eval_one hm 2, recipDegBernoulli_eq_gessel hm (by decide : 1 ≤ 2), ite_eq_right
    (by decide : 2 ≠ 1)]; simp [Finset.Icc_self, Nat.stirlingFirst_self]; ring

/-! ### Algebraic polynomiality -/

/-- The unnormalized remainder polynomial
$g_k(X) = (-X \Psi'_m(X))^k \bmod \Psi_m(X) \in \mathbb{Q}[X]$ ($g_0 = 1$). -/
noncomputable def gPoly (m k : ℕ) : ℚ[X] :=
  if k = 0 then 1 else ((-X * (psiPoly ℚ m).derivative) ^ k) % psiPoly ℚ m

/-- Unfolding identity for `gPoly`. -/
theorem gPoly_def (m k : ℕ) : gPoly m k =
    if k = 0 then 1 else ((-X * (psiPoly ℚ m).derivative) ^ k) % psiPoly ℚ m := rfl

@[simp, grind =] theorem gPoly_zero (m : ℕ) : gPoly m 0 = 1 := by simp [gPoly_def]

/-- Scaling identity $g_k(X) = m^k f_k^{(m)}(X)$ for $1 \le m$. -/
theorem gPoly_eq_pow_mul_fPoly {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    gPoly m k = C ((m : ℚ) ^ k) * fPoly m k := by
  cases k with
  | zero => simp
  | succ k => rw [gPoly_def, fPoly_def, ite_eq_right (Nat.succ_ne_zero k), ite_eq_right
      (Nat.succ_ne_zero k), show -X * (psiPoly ℚ m).derivative = C (m : ℚ) * (-C ((m : ℚ)⁻¹) *
        (X * (psiPoly ℚ m).derivative)) by rw [← mul_assoc _ (-C _), mul_neg, ← C_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), C_1]; ring, mul_pow, ← C_pow,
      C_mul_mod_psiPoly hm]

/-- The Euler differential operator $p \mapsto X p'(X)$ on $\mathbb{Q}[X]$. -/
noncomputable def eulerDeriv : ℚ[X] →ₗ[ℚ] ℚ[X] where
  toFun p := X * p.derivative
  map_add' p q := by simp [derivative_add, mul_add]
  map_smul' c p := by simp

/-- Unfolding identity for `eulerDeriv`. -/
theorem eulerDeriv_def : (eulerDeriv : ℚ[X] → ℚ[X]) = fun p ↦ X * p.derivative := rfl

@[simp, grind =] theorem eulerDeriv_apply (p : ℚ[X]) : eulerDeriv p = X * p.derivative := rfl

private lemma iterate_eulerDeriv_eq (n : ℕ) (p : ℚ[X]) : (eulerDeriv ^ n) p =
    ∑ j ∈ Finset.range (n + 1), C (Nat.stirlingSecond n j : ℚ) * X ^ j * derivative^[j] p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']; change eulerDeriv ((eulerDeriv ^ n) p) = _
    rw [ih, map_sum, Finset.sum_congr rfl (fun j _ ↦ show eulerDeriv
          (C (Nat.stirlingSecond n j : ℚ) * X ^ j * derivative^[j] p) = C ((j : ℚ) *
          (Nat.stirlingSecond n j : ℚ)) * X ^ j * derivative^[j] p + C (Nat.stirlingSecond n j : ℚ)
          * X ^ (j + 1) * derivative^[j + 1] p by
        rw [eulerDeriv_apply, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add,
          derivative_X_pow, ← Function.iterate_succ_apply' derivative j p]
        cases j with | zero => simp; ring | succ j => simp only [Nat.cast_add, Nat.cast_one,
          Nat.add_sub_cancel, map_mul, map_add, map_one, map_natCast]; ring),
      Finset.sum_add_distrib, show ∑ j ∈ Finset.range (n + 1), C ((j : ℚ) *
          (Nat.stirlingSecond n j : ℚ)) * X ^ j * derivative^[j] p = ∑ j ∈ Finset.range (n + 2),
          C ((j : ℚ) * (Nat.stirlingSecond n j : ℚ)) * X ^ j * derivative^[j] p by
        rw [Finset.sum_range_succ (n := n + 1), Nat.stirlingSecond_eq_zero_of_lt n.lt_succ_self]
        simp, show ∑ j ∈ Finset.range (n + 1), C (Nat.stirlingSecond n j : ℚ) * X ^ (j + 1) *
          derivative^[j + 1] p = ∑ j ∈ Finset.range (n + 2), if j = 0 then 0 else
          C (Nat.stirlingSecond n (j - 1) : ℚ) * X ^ j * derivative^[j] p by
        rw [Finset.sum_range_succ' _ (n + 1)]; simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by cases j with
    | zero => simp [Nat.stirlingSecond_succ_zero]
    | succ j => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, map_add, map_mul,
        map_natCast]; ring

private lemma iterate_derivative_one_sub_X_mul (n : ℕ) (h : ℚ[X]) : derivative^[n + 1]
    ((1 - X) * h) = (1 - X) * derivative^[n + 1] h - C ((n + 1 : ℚ)) * derivative^[n] h := by
  induction n with
  | zero => simp only [Function.iterate_one, Function.iterate_zero, id_eq, derivative_mul,
      derivative_sub, derivative_one, derivative_X, zero_sub, neg_one_mul, zero_add, Nat.cast_zero,
      map_one]; ring
  | succ n ih => rw [Function.iterate_succ_apply', ih, derivative_sub, derivative_mul,
      derivative_sub, derivative_one, derivative_X, zero_sub, neg_one_mul, derivative_C_mul,
      ← Function.iterate_succ_apply' derivative (n + 1) h, ← Function.iterate_succ_apply'
        derivative n h]; simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring

private lemma sum_range_descFactorial (m r : ℕ) :
    ∑ j ∈ Finset.range m, (r + 1) * j.descFactorial r = m.descFactorial (r + 1) := by
  induction m with | zero => simp | succ m ih =>
    rw [Finset.sum_range_succ, ih]; rcases lt_or_ge m r with hlt | hle
    · simp [hlt]
    · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, ← add_mul,
        show (m - r) + (r + 1) = m + 1 by omega]

private lemma eval_one_iterate_derivative_psiPoly {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (derivative^[n + 1] (psiPoly ℚ m)).eval 1 / (m : ℚ) =
      ((descPochhammer ℚ (n + 1)).comp (X - 1) * C ((n + 2 : ℚ)⁻¹)).eval (m : ℚ) := by
  have hn2 : (n + 2 : ℚ) ≠ 0 := by positivity
  have hid : ((n + 2 : ℚ) * ∑ j ∈ Finset.range m, (j.descFactorial (n + 1) : ℚ)) =
      (m.descFactorial (n + 2) : ℚ) := by
    have h := congrArg (Nat.cast (R := ℚ)) (sum_range_descFactorial m (n + 1)); rw [Nat.cast_sum]
      at h; simp_rw [Nat.cast_mul] at h; rw [← Finset.mul_sum] at h; exact_mod_cast h
  have hdesc : (m.descFactorial (n + 2) : ℚ) = (m : ℚ) * ((m - 1).descFactorial (n + 1) : ℚ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, Nat.succ_descFactorial_succ, Nat.cast_mul,
      Nat.sub_add_cancel hm]
  rw [show (derivative^[n + 1] (psiPoly ℚ m)).eval 1 = ∑ j ∈ Finset.range m,
        (j.descFactorial (n + 1) : ℚ) by
      rw [psiPoly_def, iterate_derivative_sum, eval_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [iterate_derivative_X_pow_eq_natCast_mul,
        eval_mul, eval_natCast, eval_pow, eval_X, one_pow, mul_one],
    show ∑ j ∈ Finset.range m, (j.descFactorial (n + 1) : ℚ) = (m : ℚ) * ((m - 1).descFactorial
      (n + 1) : ℚ) / (n + 2 : ℚ) by rw [← hdesc, ← hid]; field_simp [hn2],
    eval_mul, eval_comp, eval_sub, eval_X, eval_one, eval_C, show (m : ℚ) - 1 =
      ((m - 1 : ℕ) : ℚ) by rw [Nat.cast_sub hm, Nat.cast_one], descPochhammer_eval_eq_descFactorial]
  field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0), hn2]

private lemma exists_poly_eval_iterate_derivative_fPoly (k n : ℕ) :
    ∃ Q : ℚ[X], ∀ m : ℕ, 1 ≤ m → (derivative^[n] (fPoly m k)).eval 1 = Q.eval (m : ℚ) := by
  induction k generalizing n with
  | zero => cases n with
    | zero => exact ⟨1, fun _ _ ↦ by simp⟩
    | succ n =>
      refine ⟨0, fun m _ ↦ ?_⟩
      have h0 : ∀ r : ℕ, derivative^[r] (0 : ℚ[X]) = 0 := Nat.rec rfl fun _ ih ↦ by
        rw [Function.iterate_succ_apply, derivative_zero, ih]
      rw [fPoly_zero, Function.iterate_succ_apply, derivative_one, h0, eval_zero, eval_zero]
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih 0; obtain ⟨B, hB⟩ := ih (n + 1)
    let R := (descPochhammer ℚ (n + 1)).comp (X - 1) * C ((n + 2 : ℚ)⁻¹)
    refine ⟨C ((n + 1 : ℚ)⁻¹) * (A * R - B), fun m hm ↦ ?_⟩
    have hrec := congrArg (fun p : ℚ[X] ↦ (derivative^[n + 1] p).eval 1)
      (fPoly_sub_one_sub_X_mul_fPoly_succ hm k)
    simp only [iterate_derivative_sub, eval_sub, iterate_derivative_one_sub_X_mul, eval_mul,
      eval_one, eval_X, sub_self, zero_mul, zero_sub, iterate_derivative_C_mul, eval_C] at hrec
    rw [show (fPoly m k).eval 1 / (m : ℚ) * (derivative^[n + 1] (psiPoly ℚ m)).eval 1 =
        (fPoly m k).eval 1 * ((derivative^[n + 1] (psiPoly ℚ m)).eval 1 / (m : ℚ)) by ring,
      show (fPoly m k).eval 1 = A.eval (m : ℚ) by simpa using hA m hm,
      eval_one_iterate_derivative_psiPoly hm n, hB m hm] at hrec
    rw [eval_mul, eval_C, eval_sub, eval_mul]; field_simp [show (n + 1 : ℚ) ≠ 0 by positivity]
    linarith

/-- Algebraic polynomiality: for every $k \ge 1$ and $n \in \mathbb{N}$, there exists a polynomial
$P \in \mathbb{Q}[X]$ divisible by $X^k$ such that
$((X \frac{\mathrm{d}}{\mathrm{d}X})^n g_k)|_{X=1} = P(m)$ for all $m \ge 1$. -/
theorem exists_X_pow_dvd_eval_eulerDeriv_gPoly {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∃ P : ℚ[X], X ^ k ∣ P ∧
      ∀ m : ℕ, 1 ≤ m → ((eulerDeriv ^ n) (gPoly m k)).eval 1 = P.eval (m : ℚ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  choose Q hQ using exists_poly_eval_iterate_derivative_fPoly (r + 1)
  refine ⟨X ^ (r + 1) * ∑ j ∈ Finset.range (n + 1), C (Nat.stirlingSecond n j : ℚ) * Q j,
    dvd_mul_right _ _, fun m hm ↦ ?_⟩
  rw [gPoly_eq_pow_mul_fPoly hm (r + 1), ← smul_eq_C_mul, map_smul, eval_smul, smul_eq_mul,
    iterate_eulerDeriv_eq, eval_finsetSum, eval_mul, eval_pow, eval_X]
  congr 1; simp only [eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, one_pow, mul_one]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hQ j m hm]

/-- **Subsection 6.1 headline corollary (`main.tex`, lines 1230--1239)**: for every `k : ℕ`, the
reciprocal degenerate Bernoulli number `\tilde{\beta}_k(m)` is a polynomial in `m` for all
`m ≥ 1`. -/
theorem exists_poly_recipDegBernoulli (k : ℕ) :
    ∃ P : ℚ[X], ∀ m : ℕ, 1 ≤ m → recipDegBernoulli m k = P.eval (m : ℚ) := by
  cases k with
  | zero =>
    refine ⟨1, fun m hm ↦ ?_⟩
    have h := fPoly_eval_one hm 0
    simp only [fPoly_zero_eval_one, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      div_one] at h
    rw [← h]; simp
  | succ k =>
    obtain ⟨P, ⟨Q, rfl⟩, hP⟩ := exists_X_pow_dvd_eval_eulerDeriv_gPoly (Nat.succ_pos k) 0
    refine ⟨C ((-1 : ℚ) ^ (k + 1) * ((k + 1).factorial : ℚ)) * Q, fun m hm ↦ ?_⟩
    have h0 := hP m hm
    rw [pow_zero, one_apply_eq_self, gPoly_eq_pow_mul_fPoly hm (k + 1), eval_mul, eval_C,
      fPoly_eval_one hm (k + 1), eval_mul, eval_pow, eval_X] at h0
    have hm0 : (m : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    have hQ : (-1 : ℚ) ^ (k + 1) * recipDegBernoulli m (k + 1) / ((k + 1).factorial : ℚ) =
        Q.eval (m : ℚ) := mul_left_cancel₀ hm0 h0
    rw [eval_mul, eval_C, ← hQ]
    have hfac : (((k + 1).factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsign : (-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1) = 1 := by
      rw [← mul_pow]; norm_num
    field_simp [hfac]; linear_combination -recipDegBernoulli m (k + 1) * hsign

end GPolyPart

end Papers.arxiv_2104_10989
