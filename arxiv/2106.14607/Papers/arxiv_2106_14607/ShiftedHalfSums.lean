module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Zielinski, "Faulhaber's Formula, Odd
   Bernoulli Numbers, and the Method of Partial Sums", arXiv:2106.14607 (v1),
   https://arxiv.org/abs/2106.14607. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14607.FaulhaberInduction

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power Sums in $(n + 1/2)$ and Bernoulli Polynomial Evaluations at $1/2$

This module formalizes Section 4.1 of Zielinski (`arXiv:2106.14607v1`), expressing even and odd
power sums $S_{2m}(n)$ and $S_{2m+1}(n)$ as odd and even polynomials in $(n + 1/2)$ with explicit
rational coefficients in terms of $B_{2i}(1/2) = (2^{1 - 2i} - 1) B_{2i}$.

## Main declarations

* `Papers.arxiv_2106_14607.add_half_sq`: the quadratic identity
  $(n + 1/2)^2 = 2 S_1(n) + 1/4$.
* `Papers.arxiv_2106_14607.powerSum_one_eq_add_half` and
  `Papers.arxiv_2106_14607.powerSum_two_eq_add_half`: expressions for $S_1(n)$ and $S_2(n)$ in
  $(n + 1/2)$.
* `Papers.arxiv_2106_14607.powerSum_even_eq_odd_poly_add_half` and
  `Papers.arxiv_2106_14607.powerSum_odd_eq_even_poly_add_half`: odd and even polynomial
  representations of $S_{2m}(n)$ and $S_{2m+1}(n)$ in $(n + 1/2)$ derived from Faulhaber's
  formulas.
* `Papers.arxiv_2106_14607.bernoulliPoly_eval_half`: the midpoint evaluation formula
  $B_r(1/2) = (2^{1-r} - 1) B_r$.
* `Papers.arxiv_2106_14607.evenHalfCoeff`, `Papers.arxiv_2106_14607.oddHalfCoeff`, and
  `Papers.arxiv_2106_14607.oddHalfConst`: the explicit rational coefficients $d_i$, $e_i$, and
  $e_{m+1}$.
* `Papers.arxiv_2106_14607.powerSum_even_eq_sum_add_half` and
  `Papers.arxiv_2106_14607.powerSum_odd_eq_sum_add_half`: the explicit expansions of $S_{2m}(n)$
  and $S_{2m+1}(n)$ in powers of $(n + 1/2)$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2106.14607v1`, Section 4.1):
* Shifted-variable base identities `(15)` and `(16)`: `main.tex:398-405`.
* Structural odd/even polynomial representations `(17)` and `(18)`: `main.tex:409-424`.
* Explicit coefficients `(19)`, midpoint identity `(20)`, and constant term `(21)`:
  `main.tex:432-445`.

## Formalization Notes

None.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2106_14607

/-- Identity `(15)`: $(n + 1/2)^2 = 2 \cdot \frac{n(n+1)}{2} + \frac{1}{4}$. -/
theorem add_half_sq (n : ℕ) :
    ((n : ℚ) + 1 / 2) ^ 2 = 2 * ((n : ℚ) * ((n : ℚ) + 1) / 2) + 1 / 4 := by
  ring

/-- First identity of `(16)`: $S_1(n) = \frac{1}{2}(n + 1/2)^2 - \frac{1}{8}$. -/
theorem powerSum_one_eq_add_half (n : ℕ) :
    powerSum 1 n = (1 / 2 : ℚ) * ((n : ℚ) + 1 / 2) ^ 2 - 1 / 8 := by
  rw [powerSum_one_left]
  ring

/-- Second identity of `(16)`:
$S_2(n) = (n + 1/2)\left(\frac{1}{3}(n + 1/2)^2 - \frac{1}{12}\right)$. -/
theorem powerSum_two_eq_add_half (n : ℕ) :
    powerSum 2 n = ((n : ℚ) + 1 / 2) * ((1 / 3 : ℚ) * ((n : ℚ) + 1 / 2) ^ 2 - 1 / 12) := by
  rw [powerSum_two_left]
  ring

/-- Structural parity consequence of Faulhaber's even formula `(4)` and `(16)`: for every $m \ge 1$,
there exists a polynomial $P \in \mathbb{Q}[X]$ of degree $m$ such that
$S_{2m}(n) = (n + 1/2) P((n + 1/2)^2)$ for all $n \in \mathbb{N}$. -/
theorem powerSum_even_eq_odd_poly_add_half {m : ℕ} (hm : 1 ≤ m) :
    ∃ P : ℚ[X], P.natDegree = m ∧
      ∀ n : ℕ, powerSum (2 * m) n = ((n : ℚ) + 1 / 2) * P.eval (((n : ℚ) + 1 / 2) ^ 2) := by
  obtain ⟨F, hF_deg, hF_eq⟩ := (faulhaber_formula hm).1
  let Q : ℚ[X] := F.comp (C (1 / 2 : ℚ) * X - C (1 / 8 : ℚ))
  let P : ℚ[X] := Q * (C (1 / 3 : ℚ) * X - C (1 / 12 : ℚ))
  have hlin1_deg : (C (1 / 2 : ℚ) * X - C (1 / 8 : ℚ)).natDegree = 1 := by compute_degree!
  have hlin2_deg : (C (1 / 3 : ℚ) * X - C (1 / 12 : ℚ)).natDegree = 1 := by compute_degree!
  have hlin2_ne : C (1 / 3 : ℚ) * X - C (1 / 12 : ℚ) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hlin2_deg
    omega
  have hQ_deg : Q.natDegree = m - 1 := by
    rw [Polynomial.natDegree_comp, hF_deg, hlin1_deg, mul_one]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have h1 := hF_eq 1
    have hQe : Q.eval (((1 : ℚ) + 1 / 2) ^ 2) = F.eval (powerSum 1 1) := by
      simp only [Q, eval_comp, eval_sub, eval_mul, eval_C, eval_X, powerSum_one_left]
      norm_num
    rw [h0, eval_zero] at hQe
    rw [← hQe] at h1
    simp [powerSum_def] at h1
  refine ⟨P, ?_, ?_⟩
  · dsimp only [P]
    rw [Polynomial.natDegree_mul hQ_ne hlin2_ne, hQ_deg, hlin2_deg]
    omega
  · intro n
    rw [hF_eq n, powerSum_one_eq_add_half n, powerSum_two_eq_add_half n]
    simp only [P, Q, eval_mul, eval_comp, eval_sub, eval_C, eval_X]
    ring

/-- Structural parity consequence of Faulhaber's odd formula `(5)` and `(16)`: for every $m \ge 1$,
there exists a polynomial $Q \in \mathbb{Q}[X]$ of degree $m + 1$ such that
$S_{2m+1}(n) = Q((n + 1/2)^2)$ for all $n \in \mathbb{N}$. -/
theorem powerSum_odd_eq_even_poly_add_half {m : ℕ} (hm : 1 ≤ m) :
    ∃ Q : ℚ[X], Q.natDegree = m + 1 ∧
      ∀ n : ℕ, powerSum (2 * m + 1) n = Q.eval (((n : ℚ) + 1 / 2) ^ 2) := by
  obtain ⟨F, hF_deg, hF_eq⟩ := (faulhaber_formula hm).2
  let R : ℚ[X] := F.comp (C (1 / 2 : ℚ) * X - C (1 / 8 : ℚ))
  let L : ℚ[X] := C (1 / 2 : ℚ) * X - C (1 / 8 : ℚ)
  let Q : ℚ[X] := L ^ 2 * R
  have hL_deg : L.natDegree = 1 := by dsimp only [L]; compute_degree!
  have hL_ne : L ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hL_deg
    omega
  have hL2_deg : (L ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, hL_deg]
  have hL2_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hL_ne
  have hR_deg : R.natDegree = m - 1 := by
    rw [Polynomial.natDegree_comp, hF_deg, hL_deg, mul_one]
  have hR_ne : R ≠ 0 := by
    intro h0
    have h1 := hF_eq 1
    have hRe : R.eval (((1 : ℚ) + 1 / 2) ^ 2) = F.eval (powerSum 1 1) := by
      simp only [R, eval_comp, eval_sub, eval_mul, eval_C, eval_X, powerSum_one_left]
      norm_num
    rw [h0, eval_zero] at hRe
    rw [← hRe] at h1
    simp [powerSum_def] at h1
  refine ⟨Q, ?_, ?_⟩
  · dsimp only [Q]
    rw [Polynomial.natDegree_mul hL2_ne hR_ne, hL2_deg, hR_deg]
    omega
  · intro n
    rw [hF_eq n, powerSum_one_eq_add_half n]
    simp only [Q, R, L, eval_mul, eval_pow, eval_comp, eval_sub, eval_C, eval_X]

private lemma coeff_rescale_exp (a : ℚ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale a (PowerSeries.exp ℚ)) =
      a ^ n / (Nat.factorial n : ℚ) := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

private lemma rescale_exp_mul_rescale_exp (a b : ℚ) :
    PowerSeries.rescale a (PowerSeries.exp ℚ) * PowerSeries.rescale b (PowerSeries.exp ℚ) =
      PowerSeries.rescale (a + b) (PowerSeries.exp ℚ) := by
  ext n
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_rescale_exp,
    add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [coeff_rescale_exp, coeff_rescale_exp, Nat.choose_eq_factorial_div_factorial hj_le,
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hj_le)
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero j)
        (Nat.factorial_ne_zero (n - j))))]
  push_cast
  have hfj : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfnj : (Nat.factorial (n - j) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma bernoulliPoly_eval_eq_coeff (r : ℕ) (x : ℚ) :
    (Polynomial.bernoulli r).eval x =
      (Nat.factorial r : ℚ) *
        PowerSeries.coeff r
          (bernoulliPowerSeries ℚ * PowerSeries.rescale x (PowerSeries.exp ℚ)) := by
  rw [Polynomial.bernoulli_def, eval_finsetSum, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
  have hsub1 : r + 1 - 1 - j = r - j := by omega
  have hsub2 : r - (r - j) = j := Nat.sub_sub_self hj_le
  rw [hsub1]
  simp only [bernoulliPowerSeries, PowerSeries.coeff_mk, coeff_rescale_exp, eval_monomial, hsub2,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Nat.choose_symm hj_le, Nat.choose_eq_factorial_div_factorial hj_le,
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hj_le)
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero j)
        (Nat.factorial_ne_zero (r - j))))]
  push_cast
  have hfj : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfrj : (Nat.factorial (r - j) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j))
  have hfr : (Nat.factorial r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  field_simp

/-- Identity `(20)`: evaluation of Bernoulli polynomials at $x = 1/2$,
$$B_r\left(\frac{1}{2}\right) = \left(2^{1 - r} - 1\right) B_r.$$ -/
theorem bernoulliPoly_eval_half (r : ℕ) :
    (Polynomial.bernoulli r).eval (1 / 2 : ℚ) =
      ((2 : ℚ) ^ (1 - (r : ℤ)) - 1) * _root_.bernoulli r := by
  let f := bernoulliPowerSeries ℚ
  let e12 := PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)
  let f12 := PowerSeries.rescale (1 / 2 : ℚ) f
  have hf : f * (PowerSeries.exp ℚ - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have he_sq : e12 * e12 = PowerSeries.exp ℚ := by
    have h := rescale_exp_mul_rescale_exp (1 / 2 : ℚ) (1 / 2 : ℚ)
    norm_num at h
    simpa [e12] using h
  have hf12 : f12 * (e12 - 1) = PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X := by
    have h := congr_arg (PowerSeries.rescale (1 / 2 : ℚ)) hf
    simpa [f12, e12, map_mul, map_sub, map_one, PowerSeries.rescale_X] using h
  have hdiff_sq : (e12 - 1) * (e12 + 1) = PowerSeries.exp ℚ - 1 := by
    calc
      (e12 - 1) * (e12 + 1) = e12 * e12 - 1 := by ring
      _ = PowerSeries.exp ℚ - 1 := by rw [he_sq]
  have hmul_eq :
      (f * e12) * (PowerSeries.exp ℚ - 1) =
      ((2 : ℚ) • f12 - f) * (PowerSeries.exp ℚ - 1) := by
    calc
      (f * e12) * (PowerSeries.exp ℚ - 1)
        = (f * (PowerSeries.exp ℚ - 1)) * e12 := by ring
      _ = PowerSeries.X * e12 := by rw [hf]
      _ = 2 * (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) * (e12 + 1) - PowerSeries.X := by
            have hc2 : (2 : PowerSeries ℚ) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
              rw [← map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2, ← map_mul]
              norm_num
            calc
              PowerSeries.X * e12
                = 1 * PowerSeries.X * (e12 + 1) - PowerSeries.X := by ring
              _ = (2 * PowerSeries.C (1 / 2 : ℚ)) * PowerSeries.X * (e12 + 1) -
                    PowerSeries.X := by rw [hc2]
              _ = 2 * (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) * (e12 + 1) -
                    PowerSeries.X := by ring
      _ = 2 * (f12 * (e12 - 1)) * (e12 + 1) - f * (PowerSeries.exp ℚ - 1) := by
            rw [hf12, hf]
      _ = (2 * f12) * ((e12 - 1) * (e12 + 1)) - f * (PowerSeries.exp ℚ - 1) := by ring
      _ = ((2 : ℚ) • f12 - f) * (PowerSeries.exp ℚ - 1) := by
            rw [hdiff_sq, Algebra.smul_def, map_ofNat]
            ring
  have hexp_ne : PowerSeries.exp ℚ - 1 ≠ 0 := by
    intro h0
    have h1 := congr_arg (PowerSeries.coeff 1) h0
    simp [PowerSeries.coeff_exp] at h1
  have hps_half : f * e12 = (2 : ℚ) • f12 - f := mul_right_cancel₀ hexp_ne hmul_eq
  rw [bernoulliPoly_eval_eq_coeff r (1 / 2 : ℚ)]
  change (Nat.factorial r : ℚ) * PowerSeries.coeff r (f * e12) = _
  rw [hps_half, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_rescale]
  simp only [f, bernoulliPowerSeries, PowerSeries.coeff_mk, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply]
  have hfr : (Nat.factorial r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hzpow : (2 : ℚ) ^ (1 - (r : ℤ)) = 2 * (1 / 2 : ℚ) ^ r := by
    rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, zpow_natCast, one_div, inv_pow,
      div_eq_mul_inv]
  rw [hzpow]
  field_simp

/-- Odd-index Bernoulli polynomials vanish at $x = 1/2$: $B_{2k+1}(1/2) = 0$
for all $k \in \mathbb{N}$. -/
theorem bernoulliPoly_eval_half_odd (k : ℕ) :
    (Polynomial.bernoulli (2 * k + 1)).eval (1 / 2 : ℚ) = 0 := by
  rw [bernoulliPoly_eval_half]
  by_cases hk0 : k = 0
  · subst hk0
    simp [_root_.bernoulli_one]
  · rw [_root_.bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega), mul_zero]

private lemma bernoulliPoly_eval_add_half (d : ℕ) (u : ℚ) :
    (Polynomial.bernoulli d).eval (u + 1 / 2) =
      ∑ j ∈ range (d + 1),
        (d.choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) * u ^ (d - j) := by
  rw [bernoulliPoly_eval_eq_coeff, add_comm u (1 / 2 : ℚ), ← rescale_exp_mul_rescale_exp,
    ← mul_assoc, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [bernoulliPoly_eval_eq_coeff j (1 / 2 : ℚ), coeff_rescale_exp,
    Nat.choose_eq_factorial_div_factorial hj_le,
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hj_le)
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero j)
        (Nat.factorial_ne_zero (d - j))))]
  push_cast
  have hfj : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfdj : (Nat.factorial (d - j) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - j))
  have hfd : (Nat.factorial d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  field_simp

private lemma sum_range_even_odd_split (m : ℕ) (g : ℕ → ℚ) :
    (∑ j ∈ range (2 * m + 2), g j) =
      (∑ i ∈ range (m + 1), g (2 * i)) + ∑ i ∈ range (m + 1), g (2 * i + 1) := by
  induction m with
  | zero =>
    rw [show 2 * 0 + 2 = 2 by rfl, sum_range_succ, sum_range_succ, sum_range_zero,
      zero_add, range_one, sum_singleton, sum_singleton]
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega,
      sum_range_succ, sum_range_succ, ih,
      sum_range_succ (n := m + 1), sum_range_succ (n := m + 1), h1]
    ring

private lemma add_one_mul_choose_sub (n k : ℕ) (hk : k ≤ n) :
    (n + 1) * n.choose k = (n + 1).choose k * (n + 1 - k) := by
  have h := Nat.add_one_mul_choose_eq n (n - k)
  have h1 : n - k + 1 = n + 1 - k := by omega
  rw [Nat.choose_symm hk, h1, ← Nat.choose_symm (by omega : n + 1 - k ≤ n + 1),
    Nat.sub_sub_self (by omega : k ≤ n + 1)] at h
  exact h

/-- Explicit coefficient $d_i$ in `(19)` for the expansion of $S_{2m}(n)$ in powers of
$(n + 1/2)$:
$$d_i = \frac{1}{2(m - i) + 1} \binom{2m}{2i} B_{2i}\left(\frac{1}{2}\right).$$ -/
@[expose] noncomputable def evenHalfCoeff (m i : ℕ) : ℚ :=
  (1 / (2 * ((m - i : ℕ) : ℚ) + 1)) * ((2 * m).choose (2 * i) : ℚ) *
    (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ)

/-- Explicit coefficient $e_i$ ($0 \le i \le m$) in `(19)` for the expansion of $S_{2m+1}(n)$ in
powers of $(n + 1/2)$:
$$e_i = \frac{1}{2(m - i) + 2} \binom{2m + 1}{2i} B_{2i}\left(\frac{1}{2}\right).$$ -/
@[expose] noncomputable def oddHalfCoeff (m i : ℕ) : ℚ :=
  (1 / (2 * ((m - i : ℕ) : ℚ) + 2)) * ((2 * m + 1).choose (2 * i) : ℚ) *
    (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ)

/-- Explicit constant term $e_{m+1}$ in `(21)` for the expansion of $S_{2m+1}(n)$ in powers of
$(n + 1/2)$:
$$e_{m+1} = -\sum_{i=0}^m \frac{e_i}{4^{m - i + 1}}.$$ -/
@[expose] noncomputable def oddHalfConst (m : ℕ) : ℚ :=
  -∑ i ∈ range (m + 1), oddHalfCoeff m i / (4 : ℚ) ^ (m - i + 1)

/-- Explicit expansion `(17)` of even power sums $S_{2m}(n)$ ($m \ge 1$) in odd powers of
$(n + 1/2)$:
$$S_{2m}(n) = \sum_{i=0}^m d_i \left(n + \frac{1}{2}\right)^{2(m - i) + 1}.$$ -/
theorem powerSum_even_eq_sum_add_half {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    powerSum (2 * m) n =
      ∑ i ∈ range (m + 1), evenHalfCoeff m i * ((n : ℚ) + 1 / 2) ^ (2 * (m - i) + 1) := by
  have hsub := powerSum_eq_bernoulliPoly_sub (m := 2 * m) (by omega) n
  have h1 : (n : ℚ) + 1 = ((n : ℚ) + 1 / 2) + 1 / 2 := by ring
  have h0 : (0 : ℚ) = (-1 / 2 : ℚ) + 1 / 2 := by ring
  have hb0 : _root_.bernoulli (2 * m + 1) = (Polynomial.bernoulli (2 * m + 1)).eval (0 : ℚ) := by
    simp
  rw [h1, hb0, h0, bernoulliPoly_eval_add_half, bernoulliPoly_eval_add_half] at hsub
  have heval_u : ∀ u : ℚ,
      (∑ j ∈ range (2 * m + 2),
        ((2 * m + 1).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
          u ^ (2 * m + 1 - j)) =
      ∑ i ∈ range (m + 1),
        ((2 * m + 1).choose (2 * i) : ℚ) * (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
          u ^ (2 * (m - i) + 1) := by
    intro u
    rw [sum_range_even_odd_split]
    have hodd_zero :
        (∑ i ∈ range (m + 1),
          ((2 * m + 1).choose (2 * i + 1) : ℚ) *
            (Polynomial.bernoulli (2 * i + 1)).eval (1 / 2 : ℚ) *
            u ^ (2 * m + 1 - (2 * i + 1))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [bernoulliPoly_eval_half_odd]
      ring
    rw [hodd_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
    have hidx : 2 * m + 1 - 2 * i = 2 * (m - i) + 1 := by omega
    rw [hidx]
  rw [heval_u, heval_u] at hsub
  have hzero_half :
      (∑ i ∈ range (m + 1),
        ((2 * m + 1).choose (2 * i) : ℚ) * (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
          (-1 / 2 : ℚ) ^ (2 * (m - i) + 1)) = 0 := by
    have hneg :
        (∑ i ∈ range (m + 1),
          ((2 * m + 1).choose (2 * i) : ℚ) * (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
            (-1 / 2 : ℚ) ^ (2 * (m - i) + 1)) =
        -(∑ i ∈ range (m + 1),
          ((2 * m + 1).choose (2 * i) : ℚ) * (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
            (1 / 2 : ℚ) ^ (2 * (m - i) + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hodd_pow : Odd (2 * (m - i) + 1) := ⟨m - i, rfl⟩
      have hmin : (-1 / 2 : ℚ) = -(1 / 2 : ℚ) := by ring
      rw [hmin, hodd_pow.neg_pow]
      ring
    have hpos_val :
        (∑ i ∈ range (m + 1),
          ((2 * m + 1).choose (2 * i) : ℚ) * (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
            (1 / 2 : ℚ) ^ (2 * (m - i) + 1)) = 0 := by
      have h := bernoulliPoly_eval_add_half (2 * m + 1) (1 / 2 : ℚ)
      rw [heval_u] at h
      have h1_eq : (1 / 2 : ℚ) + 1 / 2 = 1 := by norm_num
      rw [h1_eq, Polynomial.bernoulli_eval_one, bernoulli'_eq_bernoulli,
        _root_.bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega), mul_zero] at h
      exact h.symm
    rw [hneg, hpos_val, neg_zero]
  rw [hzero_half, sub_zero, Finset.mul_sum] at hsub
  rw [hsub]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [evenHalfCoeff]
  have hc : ((2 * (m : ℚ) + 1) * ((2 * m).choose (2 * i) : ℚ)) =
      ((2 * m + 1).choose (2 * i) : ℚ) * (2 * ((m - i : ℕ) : ℚ) + 1) := by
    have hnat := add_one_mul_choose_sub (2 * m) (2 * i) (by omega)
    have hsub_nat : 2 * m + 1 - 2 * i = 2 * (m - i) + 1 := by omega
    rw [hsub_nat] at hnat
    exact_mod_cast hnat
  have hd1 : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
  have hd2 : (2 * ((m - i : ℕ) : ℚ) + 1) ≠ 0 := by positivity
  have hcoeff_eq :
      (1 / (2 * (m : ℚ) + 1)) * ((2 * m + 1).choose (2 * i) : ℚ) =
      (1 / (2 * ((m - i : ℕ) : ℚ) + 1)) * ((2 * m).choose (2 * i) : ℚ) := by
    field_simp
    linear_combination -hc
  push_cast
  calc
    1 / (2 * (m : ℚ) + 1) *
        (((2 * m + 1).choose (2 * i) : ℚ) * (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
          ((n : ℚ) + 1 / 2) ^ (2 * (m - i) + 1))
      = ((1 / (2 * (m : ℚ) + 1)) * ((2 * m + 1).choose (2 * i) : ℚ)) *
          ((Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
            ((n : ℚ) + 1 / 2) ^ (2 * (m - i) + 1)) := by ring
    _ = ((1 / (2 * ((m - i : ℕ) : ℚ) + 1)) * ((2 * m).choose (2 * i) : ℚ)) *
          ((Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
            ((n : ℚ) + 1 / 2) ^ (2 * (m - i) + 1)) := by rw [hcoeff_eq]
    _ = 1 / (2 * ((m - i : ℕ) : ℚ) + 1) * ((2 * m).choose (2 * i) : ℚ) *
          (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
          ((n : ℚ) + 1 / 2) ^ (2 * (m - i) + 1) := by ring

/-- Explicit expansion `(18)` of odd power sums $S_{2m+1}(n)$ ($m \ge 0$) in even powers of
$(n + 1/2)$:
$$S_{2m+1}(n) = \left(\sum_{i=0}^m e_i \left(n + \frac{1}{2}\right)^{2(m - i) + 2}\right) +
  e_{m+1}.$$ -/
theorem powerSum_odd_eq_sum_add_half (m n : ℕ) :
    powerSum (2 * m + 1) n =
      (∑ i ∈ range (m + 1), oddHalfCoeff m i * ((n : ℚ) + 1 / 2) ^ (2 * (m - i) + 2)) +
        oddHalfConst m := by
  have hsub := powerSum_eq_bernoulliPoly_sub (m := 2 * m + 1) (by omega) n
  have h1 : (n : ℚ) + 1 = ((n : ℚ) + 1 / 2) + 1 / 2 := by ring
  have h0 : (0 : ℚ) = (-1 / 2 : ℚ) + 1 / 2 := by ring
  have hb0 : _root_.bernoulli (2 * m + 2) = (Polynomial.bernoulli (2 * m + 2)).eval (0 : ℚ) := by
    simp
  rw [h1, hb0, h0, bernoulliPoly_eval_add_half, bernoulliPoly_eval_add_half] at hsub
  have heval_u : ∀ u : ℚ,
      (∑ j ∈ range (2 * m + 3),
        ((2 * m + 2).choose j : ℚ) * (Polynomial.bernoulli j).eval (1 / 2 : ℚ) *
          u ^ (2 * m + 2 - j)) =
      (∑ i ∈ range (m + 1),
        ((2 * m + 2).choose (2 * i) : ℚ) * (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
          u ^ (2 * (m - i) + 2)) +
        (Polynomial.bernoulli (2 * m + 2)).eval (1 / 2 : ℚ) := by
    intro u
    rw [sum_range_succ, sum_range_even_odd_split]
    have hodd_zero :
        (∑ i ∈ range (m + 1),
          ((2 * m + 2).choose (2 * i + 1) : ℚ) *
            (Polynomial.bernoulli (2 * i + 1)).eval (1 / 2 : ℚ) *
            u ^ (2 * m + 2 - (2 * i + 1))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [bernoulliPoly_eval_half_odd]
      ring
    rw [hodd_zero, add_zero]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
    have hidx : 2 * m + 2 - 2 * i = 2 * (m - i) + 2 := by omega
    rw [hidx]
  rw [heval_u, heval_u, add_sub_add_right_eq_sub, mul_sub] at hsub
  rw [hsub]
  simp only [oddHalfConst, sub_eq_add_neg, Finset.mul_sum]
  have hcoeff_eq : ∀ i ∈ range (m + 1),
      (1 / (2 * (m : ℚ) + 2)) * ((2 * m + 2).choose (2 * i) : ℚ) =
      (1 / (2 * ((m - i : ℕ) : ℚ) + 2)) * ((2 * m + 1).choose (2 * i) : ℚ) := by
    intro i hi
    have hi_le : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
    have hc : ((2 * (m : ℚ) + 2) * ((2 * m + 1).choose (2 * i) : ℚ)) =
        ((2 * m + 2).choose (2 * i) : ℚ) * (2 * ((m - i : ℕ) : ℚ) + 2) := by
      have hnat := add_one_mul_choose_sub (2 * m + 1) (2 * i) (by omega)
      have hsub_nat : 2 * m + 1 + 1 - 2 * i = 2 * (m - i) + 2 := by omega
      rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, hsub_nat] at hnat
      exact_mod_cast hnat
    have hd1 : (2 * (m : ℚ) + 2) ≠ 0 := by positivity
    have hd2 : (2 * ((m - i : ℕ) : ℚ) + 2) ≠ 0 := by positivity
    field_simp
    linear_combination -(1 / 2 : ℚ) * hc
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [oddHalfCoeff]
    push_cast
    calc
      1 / (2 * (m : ℚ) + 1 + 1) *
          (((2 * m + 2).choose (2 * i) : ℚ) * (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
            ((n : ℚ) + 1 / 2) ^ (2 * (m - i) + 2))
        = ((1 / (2 * (m : ℚ) + 2)) * ((2 * m + 2).choose (2 * i) : ℚ)) *
            ((Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
              ((n : ℚ) + 1 / 2) ^ (2 * (m - i) + 2)) := by ring
      _ = ((1 / (2 * ((m - i : ℕ) : ℚ) + 2)) * ((2 * m + 1).choose (2 * i) : ℚ)) *
            ((Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
              ((n : ℚ) + 1 / 2) ^ (2 * (m - i) + 2)) := by rw [hcoeff_eq i hi]
      _ = 1 / (2 * ((m - i : ℕ) : ℚ) + 2) * ((2 * m + 1).choose (2 * i) : ℚ) *
            (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
            ((n : ℚ) + 1 / 2) ^ (2 * (m - i) + 2) := by ring
  · congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [oddHalfCoeff]
    have hpow4 : (-1 / 2 : ℚ) ^ (2 * (m - i) + 2) = 1 / (4 : ℚ) ^ (m - i + 1) := by
      have hexp : 2 * (m - i) + 2 = 2 * (m - i + 1) := by omega
      rw [hexp, pow_mul]
      norm_num
      rw [one_div_pow, one_div]
    rw [hpow4]
    push_cast
    calc
      1 / (2 * (m : ℚ) + 1 + 1) *
          (((2 * m + 2).choose (2 * i) : ℚ) * (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) *
            (1 / (4 : ℚ) ^ (m - i + 1)))
        = ((1 / (2 * (m : ℚ) + 2)) * ((2 * m + 2).choose (2 * i) : ℚ)) *
            ((Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) / (4 : ℚ) ^ (m - i + 1)) := by ring
      _ = ((1 / (2 * ((m - i : ℕ) : ℚ) + 2)) * ((2 * m + 1).choose (2 * i) : ℚ)) *
            ((Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) / (4 : ℚ) ^ (m - i + 1)) := by
              rw [hcoeff_eq i hi]
      _ = 1 / (2 * ((m - i : ℕ) : ℚ) + 2) * ((2 * m + 1).choose (2 * i) : ℚ) *
            (Polynomial.bernoulli (2 * i)).eval (1 / 2 : ℚ) / (4 : ℚ) ^ (m - i + 1) := by ring

end Papers.arxiv_2106_14607
