module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ji-Cai Liu, "On the divisibility of
   $q$-trinomial coefficients", arXiv:2106.13613, https://arxiv.org/abs/2106.13613, DOI:
   https://doi.org/10.1007/s11139-022-00558-4. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.QCongruence.Wolstenholme
public import Papers.arxiv_2106_13613.CentralTrinomialCongruence

import PaperLib.RingTheory.HabiroRing.Cyclotomic

/-!
# Congruences for Shifted $q$-Trinomial Coefficients $\binom{2n}{n}_q$

Formalization of Section 4 (and the `\eqref{a-3}` discrepancy note from Section 1) of Ji-Cai Liu,
*On the divisibility of $q$-trinomial coefficients* (`main.tex`),
inside `namespace Papers.arxiv_2106_13613`:

1. **Cyclic reflection reduction `\eqref{c-2}`**: for $1 \le k \le \lfloor n / 2 \rfloor$,
   $\binom{2n - k}{n + k}_X \equiv \frac{(-1)^k X^{-k(3k - 1)/2}}{2} \binom{2n}{n}_X
   \binom{2k - 1}{k}_X \pmod{\Phi_n(X)}$.
2. **Central-sum reduction `\eqref{c-3}`**: modulo $\Phi_n(X)^2$,
   $\binom{2n}{n}_X^{\mathrm{tri}} \equiv \binom{2n}{n}_X - \frac{1 - X^n}{1 - X} \binom{2n}{n}_X
   \sum_{k = 1}^{\lfloor n / 2 \rfloor} \frac{X^{-k(k - 1)}}{[2k]_X} \binom{2k}{k}_X$.
3. **Pentagonal residue cyclotomic unit law**: $\mathcal{R}_n(X) \equiv 1 \pmod{\Phi_n(X)}$ for
   all $n \ge 1$.
4. **Main divisibility theorem (Theorem ``)**: congruence
   $\binom{2n}{n}_X^{\mathrm{tri}} \equiv 2 \mathcal{R}_n(X) - n (1 - X^n) \pmod{\Phi_n(X)^2}$
   for all $n \ge 1$ in both rational-function congruence and integer-polynomial divisibility
   forms, along with the three explicit residue branches modulo $3$, concrete intended-domain
   factorizations at $n = 2, 3, 4$, cubic sharpness at $n = 2$, and a counterexample witness for
   the sign typo in `\eqref{a-3}`.

## Main declarations

- `Papers.arxiv_2106_13613.qModEq_polyQBinom_two_mul_sub_add_cyclotomic`: reflection
  congruence `\eqref{c-2}` modulo $\Phi_n(X)$.
- `Papers.arxiv_2106_13613.qModEq_polyQTrinom_two_mul_self_reduction`: intermediate reduction
  `\eqref{c-3}` modulo $\Phi_n(X)^2$.
- `Papers.arxiv_2106_13613.qModEq_polyPentagonalResidue_one`: $\mathcal{R}_n(X) \equiv 1
  \pmod{\Phi_n(X)}$ for all $n \ge 1$.
- `Papers.arxiv_2106_13613.qModEq_polyQTrinom_two_mul_self_cyclotomic_sq`,
  `Papers.arxiv_2106_13613.cyclotomic_sq_dvd_polyQTrinom_two_mul_self_sub`: main congruence
  for $\binom{2n}{n}_X^{\mathrm{tri}}$ modulo $\Phi_n(X)^2$.
- `Papers.arxiv_2106_13613.qModEq_polyQTrinom_two_mul_self_three_mul`,
  `Papers.arxiv_2106_13613.qModEq_polyQTrinom_two_mul_self_three_mul_add_one`,
  `Papers.arxiv_2106_13613.qModEq_polyQTrinom_two_mul_self_three_mul_sub_one` (and
  `cyclotomic_sq_dvd_*` counterparts): explicit modulo-$3$ branches of Theorem ``.
- `Papers.arxiv_2106_13613.not_qModEq_central_polyQBinom_printed_a3_at_two`: counterexample
  showing the printed sign $1 - q^{2n^2}$ in `\eqref{a-3}` fails at $n = 2$.

## Source correspondence

Corresponds to `main.tex`:

- Section 1, `\eqref{a-3}` (lines 130--132): `QAnalogue.qModEq_central_polyQBinom_cyclotomic_cube`
  (corrected sign) and `not_qModEq_central_polyQBinom_printed_a3_at_two`.
- Section 1 & Section 4, Theorem `` (lines 155--164, 282--286):
  `qModEq_polyQTrinom_two_mul_self_cyclotomic_sq`, `cyclotomic_sq_dvd_polyQTrinom_two_mul_self_sub`,
  and the three explicit branch theorems.
- Section 4, `\eqref{c-1}` (lines 250--255): `QAnalogue.qModEq_polyQBinom_two_mul_cyclotomic_sq`.
- Section 4, `\eqref{c-2}` (lines 257--261): `qModEq_polyQBinom_two_mul_sub_add_cyclotomic`.
- Section 4, `\eqref{c-3}` (lines 264--273): `qModEq_polyQTrinom_two_mul_self_reduction`.
- Section 4, `\eqref{c-5}` (lines 275--280): `QAnalogue.qModEq_central_polyQBinom_cyclotomic_sq`.

## Formalization Notes

- In `main.tex`, `\eqref{a-3}` (lines 130--132) prints
  `1 - q^{2n^2} - \frac{n^2 - 1}{12}(q^n - 1)^2` instead of
  `1 + q^{n^2} - \frac{n^2 - 1}{12}(q^n - 1)^2` (Section 4 line 277 uses the correct `1 + q^{n^2}`).
  At $n = 2$, `not_qModEq_central_polyQBinom_printed_a3_at_two` proves the printed expression is
  not even congruent to $\binom{4}{2}_X$ modulo $\Phi_2(X)$.
-/

@[expose] public section

namespace Papers.arxiv_2106_13613

open QAnalogue
open PaperLib
open PaperLib.QAnalogue

section ShiftedQTrinomialCongruence

open scoped Polynomial RatFunc

private lemma one_sub_X_pow_poly_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 - (Polynomial.X : ℤ[X]) ^ m) ≠ 0 := by
  intro h0
  have h1 := congrArg (Polynomial.eval (0 : ℤ)) h0
  simp [zero_pow (by omega : m ≠ 0)] at h1

private lemma one_sub_X_pow_ratFunc_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    (1 - (RatFunc.X : ℤ⟮X⟯) ^ m) ≠ 0 := by
  have h0 := RatFunc.algebraMap_ne_zero (one_sub_X_pow_poly_ne_zero hm)
  simpa [map_sub, map_one, map_pow, RatFunc.algebraMap_X] using h0

private lemma polyQPochhammer_add_eq_prod_Icc (d k : ℕ) :
    polyQPochhammer ℤ (d + k) =
      polyQPochhammer ℤ d * ∏ i ∈ Finset.Icc 1 k, (1 - (Polynomial.X : ℤ[X]) ^ (d + i)) := by
  rw [polyQPochhammer_def, qPochhammer_add, ← polyQPochhammer_def, qPochhammer_def]
  congr 1
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Order.succ_eq_add_one,
    Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_succ', ← pow_add, show d + 1 + i = d + (1 + i) by omega]

private lemma polyQPochhammer_eq_mul_one_sub_mul_prod_Icc {K j : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) :
    polyQPochhammer ℤ K =
      polyQPochhammer ℤ (K - j) * (1 - (Polynomial.X : ℤ[X]) ^ K) *
        ∏ i ∈ Finset.Icc 1 (j - 1), (1 - (Polynomial.X : ℤ[X]) ^ (K - i)) := by
  have hadd : polyQPochhammer ℤ K =
      polyQPochhammer ℤ (K - j) *
        ∏ i ∈ Finset.Icc 1 j, (1 - (Polynomial.X : ℤ[X]) ^ (K - j + i)) := by
    conv_lhs => rw [show K = (K - j) + j by omega]
    exact polyQPochhammer_add_eq_prod_Icc (K - j) j
  rw [hadd, mul_assoc]
  congr 1
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Order.succ_eq_add_one,
    Nat.add_sub_cancel, ← Finset.prod_range_reflect]
  have hcon : ∏ i ∈ Finset.range j, (1 - (Polynomial.X : ℤ[X]) ^ (K - j + (1 + (j - 1 - i)))) =
      ∏ i ∈ Finset.range j, (1 - (Polynomial.X : ℤ[X]) ^ (K - i)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij : i < j := Finset.mem_range.mp hi
    rw [show K - j + (1 + (j - 1 - i)) = K - i by omega]
  rw [hcon]
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Finset.prod_range_succ', Nat.sub_zero, Nat.succ_sub_one, mul_comm]
  congr 1
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Order.succ_eq_add_one,
    Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [add_comm 1 i]

private lemma polyQBinom_mul_polyQPochhammer_mul {m r : ℕ} (hrm : r ≤ m) :
    polyQBinom ℤ m r * polyQPochhammer ℤ r * polyQPochhammer ℤ (m - r) = polyQPochhammer ℤ m := by
  simp only [polyQPochhammer_def, qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
    ← polyQFactorial_def]
  calc polyQBinom ℤ m r * ((1 - Polynomial.X) ^ r * polyQFactorial ℤ r) *
        ((1 - Polynomial.X) ^ (m - r) * polyQFactorial ℤ (m - r))
      = ((1 - Polynomial.X) ^ r * (1 - Polynomial.X) ^ (m - r)) *
          (polyQBinom ℤ m r * (polyQFactorial ℤ r * polyQFactorial ℤ (m - r))) := by ring
    _ = (1 - (Polynomial.X : ℤ[X])) ^ m * polyQFactorial ℤ m := by
        rw [← pow_add, Nat.add_sub_of_le hrm, polyQBinom_def, polyQFactorial_def,
          polyQFactorial_def, polyQFactorial_def, qBinom_mul_qFactorial _ hrm]

private lemma polyQBinom_two_mul_sub_add_cleared_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    polyQBinom ℤ (2 * n - k) (n + k) *
        ((1 + (Polynomial.X : ℤ[X]) ^ n) *
          (∏ i ∈ Finset.Icc 1 k, (1 - (Polynomial.X : ℤ[X]) ^ (n + i))) *
          (∏ j ∈ Finset.Icc 1 (k - 1), (1 - (Polynomial.X : ℤ[X]) ^ (2 * n - j)))) =
      polyQBinom ℤ (2 * n) n *
        ∏ j ∈ Finset.Icc 1 (2 * k - 1), (1 - (Polynomial.X : ℤ[X]) ^ (n - j)) := by
  have hle1 : n + k ≤ 2 * n - k := by omega
  have hle2 : k ≤ 2 * n := by omega
  have hle3 : 2 * k ≤ n := hkn
  have h2n_eq : polyQPochhammer ℤ (2 * n) =
      polyQPochhammer ℤ (2 * n - k) * (1 - (Polynomial.X : ℤ[X]) ^ (2 * n)) *
        ∏ j ∈ Finset.Icc 1 (k - 1), (1 - (Polynomial.X : ℤ[X]) ^ (2 * n - j)) :=
    polyQPochhammer_eq_mul_one_sub_mul_prod_Icc hk hle2
  have hnk_eq : polyQPochhammer ℤ (n + k) =
      polyQPochhammer ℤ n * ∏ i ∈ Finset.Icc 1 k, (1 - (Polynomial.X : ℤ[X]) ^ (n + i)) :=
    polyQPochhammer_add_eq_prod_Icc n k
  have hn_eq : polyQPochhammer ℤ n =
      polyQPochhammer ℤ (n - 2 * k) * (1 - (Polynomial.X : ℤ[X]) ^ n) *
        ∏ j ∈ Finset.Icc 1 (2 * k - 1), (1 - (Polynomial.X : ℤ[X]) ^ (n - j)) := by
    have h := polyQPochhammer_eq_mul_one_sub_mul_prod_Icc (K := n) (j := 2 * k) (by omega) hle3
    simpa [Nat.sub_sub_self hle3] using h
  have h1sub2n : (1 - (Polynomial.X : ℤ[X]) ^ (2 * n)) =
      (1 + (Polynomial.X : ℤ[X]) ^ n) * (1 - (Polynomial.X : ℤ[X]) ^ n) := by
    rw [mul_comm 2 n, pow_mul]; ring
  have hreg1 := isRegular_polyQPochhammer ℤ (n + k)
  have hreg2 := isRegular_polyQPochhammer ℤ (n - 2 * k)
  have hreg3 := isRegular_polyQPochhammer ℤ n
  have h1n_ne : (1 - (Polynomial.X : ℤ[X]) ^ n) ≠ 0 := one_sub_X_pow_poly_ne_zero (by omega : 1 ≤ n)
  refine hreg1.right (hreg2.right (hreg3.right (hreg3.right (mul_right_cancel₀ h1n_ne ?_))))
  have hLHS :
      (polyQBinom ℤ (2 * n - k) (n + k) *
          ((1 + (Polynomial.X : ℤ[X]) ^ n) *
            (∏ i ∈ Finset.Icc 1 k, (1 - (Polynomial.X : ℤ[X]) ^ (n + i))) *
            (∏ j ∈ Finset.Icc 1 (k - 1), (1 - (Polynomial.X : ℤ[X]) ^ (2 * n - j))))) *
          polyQPochhammer ℤ (n + k) * polyQPochhammer ℤ (n - 2 * k) *
          polyQPochhammer ℤ n * polyQPochhammer ℤ n * (1 - (Polynomial.X : ℤ[X]) ^ n) =
        polyQPochhammer ℤ (2 * n) * polyQPochhammer ℤ (n + k) * polyQPochhammer ℤ n := by
    have hqb := polyQBinom_mul_polyQPochhammer_mul hle1
    rw [show 2 * n - k - (n + k) = n - 2 * k by omega] at hqb
    calc
      _ = (polyQBinom ℤ (2 * n - k) (n + k) * polyQPochhammer ℤ (n + k) *
            polyQPochhammer ℤ (n - 2 * k)) *
            ((1 + (Polynomial.X : ℤ[X]) ^ n) * (1 - (Polynomial.X : ℤ[X]) ^ n)) *
            (∏ j ∈ Finset.Icc 1 (k - 1), (1 - (Polynomial.X : ℤ[X]) ^ (2 * n - j))) *
            (polyQPochhammer ℤ n *
              ∏ i ∈ Finset.Icc 1 k, (1 - (Polynomial.X : ℤ[X]) ^ (n + i))) *
            polyQPochhammer ℤ n := by ring
      _ = (polyQPochhammer ℤ (2 * n - k) * (1 - (Polynomial.X : ℤ[X]) ^ (2 * n)) *
            ∏ j ∈ Finset.Icc 1 (k - 1), (1 - (Polynomial.X : ℤ[X]) ^ (2 * n - j))) *
            polyQPochhammer ℤ (n + k) * polyQPochhammer ℤ n := by
          rw [hqb, ← h1sub2n, ← hnk_eq]
      _ = _ := by rw [← h2n_eq]
  have hRHS :
      (polyQBinom ℤ (2 * n) n *
          ∏ j ∈ Finset.Icc 1 (2 * k - 1), (1 - (Polynomial.X : ℤ[X]) ^ (n - j))) *
          polyQPochhammer ℤ (n + k) * polyQPochhammer ℤ (n - 2 * k) *
          polyQPochhammer ℤ n * polyQPochhammer ℤ n * (1 - (Polynomial.X : ℤ[X]) ^ n) =
        polyQPochhammer ℤ (2 * n) * polyQPochhammer ℤ (n + k) * polyQPochhammer ℤ n := by
    have hqb := polyQBinom_mul_polyQPochhammer_mul (by omega : n ≤ 2 * n)
    rw [show 2 * n - n = n by omega] at hqb
    calc
      _ = (polyQBinom ℤ (2 * n) n * polyQPochhammer ℤ n * polyQPochhammer ℤ n) *
            polyQPochhammer ℤ (n + k) *
            (polyQPochhammer ℤ (n - 2 * k) * (1 - (Polynomial.X : ℤ[X]) ^ n) *
              ∏ j ∈ Finset.Icc 1 (2 * k - 1), (1 - (Polynomial.X : ℤ[X]) ^ (n - j))) := by ring
      _ = _ := by rw [hqb, ← hn_eq]
  exact hLHS.trans hRHS.symm

private lemma prod_zpow_eq_zpow_sum_local {ι G : Type*} [CommGroupWithZero G]
    {x : G} (hx : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ (f i) = x ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

private lemma sum_Icc_one_succ_int (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (i : ℤ) = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
  have h2 : 2 * ∑ i ∈ Finset.Icc 1 m, (i : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), mul_add, ih]
      push_cast
      ring
  have hd : m * (m + 1) / 2 * 2 = m * (m + 1) := by
    have h := Nat.even_mul_pred_self (m + 1)
    rw [Nat.add_sub_cancel, mul_comm] at h
    exact Nat.div_mul_cancel h.two_dvd
  have hcast : ((m * (m + 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by push_cast; ring
  omega

private lemma qModEq_one_sub_X_pow_sub_local {n i c : ℕ} (hn : 0 < n) (hic : i ≤ c * n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n - i))
      (-(RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i)) := by
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hexp : ((c * n - i : ℕ) : ℤ) = -(i : ℤ) + (c : ℤ) * (n : ℤ) := by omega
  have hred : RatFunc.QModEq (Polynomial.cyclotomic n ℤ) ((RatFunc.X : ℤ⟮X⟯) ^ (c * n - i))
      ((RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ))) := by
    rw [← zpow_natCast, hexp]
    exact RatFunc.qModEq_X_zpow_add_mul_cyclotomic hn (-(i : ℤ)) c
  have hrhs : (1 - (RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ))) =
      -(RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ i) := by
    have hi : (RatFunc.X : ℤ⟮X⟯) ^ (-(i : ℤ)) * (RatFunc.X : ℤ⟮X⟯) ^ i = 1 := by
      rw [← zpow_natCast (RatFunc.X : ℤ⟮X⟯) i, ← zpow_add₀ hX0, neg_add_cancel, zpow_zero]
    linear_combination -hi
  exact ((RatFunc.qModEq_refl (Polynomial.cyclotomic n ℤ) 1).sub hred).congr rfl hrhs

private lemma qModEq_prod_Icc_sub_general {n m c : ℕ} (hn : 0 < n) (hmc : m ≤ c * n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (∏ j ∈ Finset.Icc 1 m, (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n - j)))
      ((-1 : ℤ⟮X⟯) ^ m * (RatFunc.X : ℤ⟮X⟯) ^ (-((m * (m + 1) / 2 : ℕ) : ℤ)) *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQPochhammer ℤ m)) := by
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hloc : ∀ j ∈ Finset.Icc 1 m,
      RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n - j)) := by
    intro j _
    rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
    exact RatFunc.isQLocalAt_algebraMap _ _
  have hterm : ∀ j ∈ Finset.Icc 1 m,
      RatFunc.QModEq (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ (c * n - j))
        (-(RatFunc.X : ℤ⟮X⟯) ^ (-(j : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ j)) := by
    intro j hj
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    exact qModEq_one_sub_X_pow_sub_local hn (hjm.trans hmc)
  have hrearr :
      ∏ j ∈ Finset.Icc 1 m,
          (-(RatFunc.X : ℤ⟮X⟯) ^ (-(j : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ j)) =
        (-1 : ℤ⟮X⟯) ^ m * (RatFunc.X : ℤ⟮X⟯) ^ (-((m * (m + 1) / 2 : ℕ) : ℤ)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQPochhammer ℤ m) := by
    have hneg : ∀ j : ℕ, -(RatFunc.X : ℤ⟮X⟯) ^ (-(j : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ j) =
        (-1 : ℤ⟮X⟯) * ((RatFunc.X : ℤ⟮X⟯) ^ (-(j : ℤ)) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ j)) :=
      fun j ↦ by ring
    have hpoch : algebraMap ℤ[X] ℤ⟮X⟯ (polyQPochhammer ℤ m) =
        ∏ j ∈ Finset.Icc 1 m, (1 - (RatFunc.X : ℤ⟮X⟯) ^ j) := by
      rw [polyQPochhammer_def, qPochhammer_self_eq_prod_Icc]
      simp [map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
      ← mul_assoc]
    rw [hpoch]
    congr 2
    rw [prod_zpow_eq_zpow_sum_local hX0, Finset.sum_neg_distrib, sum_Icc_one_succ_int]
  exact (RatFunc.QModEq.prod (Finset.Icc 1 m) hloc hterm).congr rfl hrearr

private lemma qModEq_inv_of_qModEq {P : ℤ[X]} {a b : ℤ⟮X⟯} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (haInv : RatFunc.IsQLocalAt P (1 / a)) (hbInv : RatFunc.IsQLocalAt P (1 / b))
    (hab : RatFunc.QModEq P a b) :
    RatFunc.QModEq P (1 / a) (1 / b) := by
  have hDiff : 1 / a - 1 / b = (b - a) * (1 / a * (1 / b)) := by field_simp [ha0, hb0]
  rw [RatFunc.qModEq_def, hDiff]
  exact RatFunc.IsQCongruentZero.mul_right hab.symm (haInv.mul hbInv)

/-- Reflection congruence `\eqref{c-2}` modulo $\Phi_n(X)$ in $\mathbb{Z}(X)$: for $n \ge 1$ and
$1 \le k \le \lfloor n / 2 \rfloor$,
$\binom{2n - k}{n + k}_X \equiv \frac{(-1)^k X^{-k(3k - 1)/2}}{2} \binom{2n}{n}_X
\binom{2k - 1}{k}_X \pmod{\Phi_n(X)}$. -/
theorem qModEq_polyQBinom_two_mul_sub_add_cyclotomic {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n - k) (n + k)))
      ((-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (3 * k - 1) / 2 : ℕ) : ℤ)) / 2 *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k)) := by
  have hn : 0 < n := by omega
  have hkn_lt : k < n := by omega
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have h2ne : (2 : ℤ⟮X⟯) ≠ 0 := by
    have h : algebraMap ℤ[X] ℤ⟮X⟯ (Polynomial.C (2 : ℤ)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (by decide))
    rwa [map_ofNat Polynomial.C 2, map_ofNat] at h
  let Dpoly : ℤ[X] :=
    (1 + (Polynomial.X : ℤ[X]) ^ n) *
      (∏ i ∈ Finset.Icc 1 k, (1 - (Polynomial.X : ℤ[X]) ^ (n + i))) *
      (∏ j ∈ Finset.Icc 1 (k - 1), (1 - (Polynomial.X : ℤ[X]) ^ (2 * n - j)))
  have hDne : Dpoly ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · intro h0
      have h1 := congrArg (Polynomial.eval (0 : ℤ)) h0
      simp [zero_pow hn.ne'] at h1
    · refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ one_sub_X_pow_poly_ne_zero (by omega)
    · refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hj_le : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
      exact one_sub_X_pow_poly_ne_zero (by omega)
  have hDrel : IsRelPrime Dpoly (Polynomial.cyclotomic n ℤ) := by
    refine ((Polynomial.isRelPrime_one_add_X_pow_self_cyclotomic hn).mul_left ?_).mul_left ?_
    · refine IsRelPrime.prod_left fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
      refine Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn (by omega) fun hdvd ↦ ?_
      have hmod : (n + i) % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : i < n)] at hmod
      omega
    · refine IsRelPrime.prod_left fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjk : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
      refine Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn (by omega) fun hdvd ↦ ?_
      have hmod : (2 * n - j) % n = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hsub : 2 * n - j = n + (n - j) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : n - j < n)] at hmod
      omega
  have hDRatNe : algebraMap ℤ[X] ℤ⟮X⟯ Dpoly ≠ 0 := RatFunc.algebraMap_ne_zero hDne
  have hLHS_eq : algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n - k) (n + k)) =
      algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) *
        (∏ j ∈ Finset.Icc 1 (2 * k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - j))) *
        (1 / algebraMap ℤ[X] ℤ⟮X⟯ Dpoly) := by
    have hmap := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) (polyQBinom_two_mul_sub_add_cleared_eq hk hkn)
    simp only [map_mul, map_add, map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X] at hmap
    have hDmap : algebraMap ℤ[X] ℤ⟮X⟯ Dpoly =
        (1 + (RatFunc.X : ℤ⟮X⟯) ^ n) *
          (∏ i ∈ Finset.Icc 1 k, (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n + i))) *
          (∏ j ∈ Finset.Icc 1 (k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ (2 * n - j))) := by
      simp [Dpoly, map_mul, map_add, map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    rw [← hDmap] at hmap
    calc
      _ = (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n - k) (n + k)) *
            algebraMap ℤ[X] ℤ⟮X⟯ Dpoly) * (1 / algebraMap ℤ[X] ℤ⟮X⟯ Dpoly) := by
          field_simp [hDRatNe]
      _ = _ := by rw [hmap]
  let Bpoly : ℤ[X] := polyQPochhammer ℤ k * polyQPochhammer ℤ (k - 1)
  have hBne : Bpoly ≠ 0 :=
    mul_ne_zero (isRegular_polyQPochhammer ℤ k).ne_zero
      (isRegular_polyQPochhammer ℤ (k - 1)).ne_zero
  have hBrel : IsRelPrime Bpoly (Polynomial.cyclotomic n ℤ) :=
    (isRelPrime_polyQPochhammer_cyclotomic hn hkn_lt).mul_left
      (isRelPrime_polyQPochhammer_cyclotomic hn (by omega : k - 1 < n))
  let D₀ : ℤ⟮X⟯ :=
    2 * (-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
      algebraMap ℤ[X] ℤ⟮X⟯ Bpoly
  have hD₀Ne : D₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h2ne (pow_ne_zero _ (by norm_num))) (zpow_ne_zero _ hX0))
      (RatFunc.algebraMap_ne_zero hBne)
  have hDcong : RatFunc.QModEq (Polynomial.cyclotomic n ℤ) (algebraMap ℤ[X] ℤ⟮X⟯ Dpoly) D₀ := by
    have h1add : RatFunc.QModEq (Polynomial.cyclotomic n ℤ) (1 + (RatFunc.X : ℤ⟮X⟯) ^ n) 2 := by
      have h := (RatFunc.qModEq_refl (Polynomial.cyclotomic n ℤ) 1).add
        (RatFunc.qModEq_X_pow_self_cyclotomic hn)
      norm_num at h
      exact h
    have hprodAdd : RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
        (∏ i ∈ Finset.Icc 1 k, (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n + i)))
        (algebraMap ℤ[X] ℤ⟮X⟯ (polyQPochhammer ℤ k)) := by
      have hpoch : algebraMap ℤ[X] ℤ⟮X⟯ (polyQPochhammer ℤ k) =
          ∏ i ∈ Finset.Icc 1 k, (1 - (RatFunc.X : ℤ⟮X⟯) ^ i) := by
        rw [polyQPochhammer_def, qPochhammer_self_eq_prod_Icc]
        simp [map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
      rw [hpoch]
      refine RatFunc.QModEq.prod (Finset.Icc 1 k) (fun i _ ↦ ?_) (fun i _ ↦ ?_)
      · rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
        exact RatFunc.isQLocalAt_algebraMap _ _
      · refine (RatFunc.qModEq_refl _ 1).sub ?_
        have hX := RatFunc.qModEq_X_zpow_add_mul_cyclotomic hn (i : ℤ) 1
        rw [one_mul, add_comm (i : ℤ) (n : ℤ), ← Nat.cast_add, zpow_natCast, zpow_natCast] at hX
        exact hX
    have hprodSub : RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
        (∏ j ∈ Finset.Icc 1 (k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ (2 * n - j)))
        ((-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQPochhammer ℤ (k - 1))) := by
      have h := qModEq_prod_Icc_sub_general (n := n) (m := k - 1) (c := 2) hn (by omega)
      simpa [Nat.sub_add_cancel hk, mul_comm (k - 1) k] using h
    have hloc1 : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ) (1 + (RatFunc.X : ℤ⟮X⟯) ^ n) := by
      rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_add]
      exact RatFunc.isQLocalAt_algebraMap _ _
    have hlocAdd : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
        (∏ i ∈ Finset.Icc 1 k, (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n + i))) := by
      refine RatFunc.IsQLocalAt.prod _ fun i _ ↦ ?_
      rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
      exact RatFunc.isQLocalAt_algebraMap _ _
    have hlocSub : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
        ((-1 : ℤ⟮X⟯) ^ (k - 1) * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQPochhammer ℤ (k - 1))) := by
      have hX := RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn (-((k * (k - 1) / 2 : ℕ) : ℤ)) 1
      rw [pow_one] at hX
      exact (((RatFunc.isQLocalAt_one _).neg.pow _).mul hX).mul (RatFunc.isQLocalAt_algebraMap _ _)
    have hDmap : algebraMap ℤ[X] ℤ⟮X⟯ Dpoly =
        (1 + (RatFunc.X : ℤ⟮X⟯) ^ n) *
          (∏ i ∈ Finset.Icc 1 k, (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n + i))) *
          (∏ j ∈ Finset.Icc 1 (k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ (2 * n - j))) := by
      simp [Dpoly, map_mul, map_add, map_prod, map_sub, map_one, map_pow, RatFunc.algebraMap_X]
    have h12Loc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
        ((1 + (RatFunc.X : ℤ⟮X⟯) ^ n) *
          ∏ i ∈ Finset.Icc 1 k, (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n + i))) := hloc1.mul hlocAdd
    have h12 := h1add.mul hloc1 (RatFunc.isQLocalAt_algebraMap _ _) hprodAdd
    refine (h12.mul h12Loc hlocSub hprodSub).congr hDmap.symm ?_
    dsimp only [D₀, Bpoly]
    rw [map_mul]
    ring
  have hDInvLoc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ) (1 / algebraMap ℤ[X] ℤ⟮X⟯ Dpoly) :=
    ⟨1, Dpoly, hDne, by simp, hDrel⟩
  have hD₀InvLoc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ) (1 / D₀) := by
    have h2 : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ) (1 / (2 : ℤ⟮X⟯)) :=
      ⟨1, Polynomial.C 2, Polynomial.C_ne_zero.mpr (by decide), by simp [map_ofNat],
        Polynomial.isRelPrime_C_cyclotomic hn (by decide)⟩
    have hB : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ) (1 / algebraMap ℤ[X] ℤ⟮X⟯ Bpoly) :=
      ⟨1, Bpoly, hBne, by simp, hBrel⟩
    have hXp : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
        ((RatFunc.X : ℤ⟮X⟯) ^ ((k * (k - 1) / 2 : ℕ) : ℤ)) := by
      have h := RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn ((k * (k - 1) / 2 : ℕ) : ℤ) 1
      rwa [pow_one] at h
    have hEq : 1 / D₀ =
        (1 / (2 : ℤ⟮X⟯)) * (-1 : ℤ⟮X⟯) ^ (k - 1) *
          (RatFunc.X : ℤ⟮X⟯) ^ ((k * (k - 1) / 2 : ℕ) : ℤ) *
          (1 / algebraMap ℤ[X] ℤ⟮X⟯ Bpoly) := by
      have hsign : (-1 : ℤ⟮X⟯) ^ (k - 1) * (-1 : ℤ⟮X⟯) ^ (k - 1) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      have hxp : (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
          (RatFunc.X : ℤ⟮X⟯) ^ ((k * (k - 1) / 2 : ℕ) : ℤ) = 1 := by
        rw [← zpow_add₀ hX0, neg_add_cancel, zpow_zero]
      have hBrat : algebraMap ℤ[X] ℤ⟮X⟯ Bpoly ≠ 0 := RatFunc.algebraMap_ne_zero hBne
      dsimp only [D₀]
      rw [div_eq_iff hD₀Ne]
      symm
      calc ((1 / (2 : ℤ⟮X⟯)) * (-1 : ℤ⟮X⟯) ^ (k - 1) *
              (RatFunc.X : ℤ⟮X⟯) ^ ((k * (k - 1) / 2 : ℕ) : ℤ) *
              (1 / algebraMap ℤ[X] ℤ⟮X⟯ Bpoly)) *
            (2 * (-1 : ℤ⟮X⟯) ^ (k - 1) *
              (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
              algebraMap ℤ[X] ℤ⟮X⟯ Bpoly)
          = ((2 : ℤ⟮X⟯) * (1 / (2 : ℤ⟮X⟯))) *
              ((-1 : ℤ⟮X⟯) ^ (k - 1) * (-1 : ℤ⟮X⟯) ^ (k - 1)) *
              ((RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
                (RatFunc.X : ℤ⟮X⟯) ^ ((k * (k - 1) / 2 : ℕ) : ℤ)) *
              (algebraMap ℤ[X] ℤ⟮X⟯ Bpoly * (1 / algebraMap ℤ[X] ℤ⟮X⟯ Bpoly)) := by ring
        _ = 1 := by
            rw [mul_one_div_cancel h2ne, hsign, hxp, mul_one_div_cancel hBrat]; ring
    rw [hEq]
    exact ((h2.mul ((RatFunc.isQLocalAt_one _).neg.pow _)).mul hXp).mul hB
  have hInvCong : RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (1 / algebraMap ℤ[X] ℤ⟮X⟯ Dpoly) (1 / D₀) :=
    qModEq_inv_of_qModEq hDRatNe hD₀Ne hDInvLoc hD₀InvLoc hDcong
  have hNumCong : RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (∏ j ∈ Finset.Icc 1 (2 * k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - j)))
      ((-1 : ℤ⟮X⟯) ^ (2 * k - 1) *
        (RatFunc.X : ℤ⟮X⟯) ^ (-(((2 * k - 1) * (2 * k) / 2 : ℕ) : ℤ)) *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQPochhammer ℤ (2 * k - 1))) := by
    have h := qModEq_prod_Icc_sub_general (n := n) (m := 2 * k - 1) (c := 1) hn (by omega)
    simpa [one_mul, Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)] using h
  have hNumLoc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
      (∏ j ∈ Finset.Icc 1 (2 * k - 1), (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - j))) := by
    refine RatFunc.IsQLocalAt.prod _ fun j _ ↦ ?_
    rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub]
    exact RatFunc.isQLocalAt_algebraMap _ _
  have hProd := (hNumCong.mul hNumLoc hD₀InvLoc hInvCong).mul_left
    (RatFunc.isQLocalAt_algebraMap _ (polyQBinom ℤ (2 * n) n))
  refine hProd.congr (by rw [hLHS_eq]; ring) ?_
  have hPochEq : algebraMap ℤ[X] ℤ⟮X⟯ (polyQPochhammer ℤ (2 * k - 1)) =
      algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k) * algebraMap ℤ[X] ℤ⟮X⟯ Bpoly := by
    have h := polyQBinom_mul_polyQPochhammer_mul (m := 2 * k - 1) (r := k) (by omega)
    rw [show 2 * k - 1 - k = k - 1 by omega, mul_assoc] at h
    have hm := congrArg (algebraMap ℤ[X] ℤ⟮X⟯) h
    simpa [Bpoly, map_mul] using hm.symm
  have h2k_sign : (-1 : ℤ⟮X⟯) ^ (2 * k - 1) = -1 := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hsignDiv : (-1 : ℤ⟮X⟯) ^ (2 * k - 1) / (-1 : ℤ⟮X⟯) ^ (k - 1) = (-1 : ℤ⟮X⟯) ^ k := by
    have hpow : (-1 : ℤ⟮X⟯) ^ (k - 1) * (-1 : ℤ⟮X⟯) ^ k = -1 := by
      rw [← pow_add, show k - 1 + k = 2 * k - 1 by omega, h2k_sign]
    rw [h2k_sign, div_eq_iff (pow_ne_zero _ (by norm_num)), mul_comm]
    exact hpow.symm
  have hexp :
      -(((2 * k - 1) * (2 * k) / 2 : ℕ) : ℤ) - -((k * (k - 1) / 2 : ℕ) : ℤ) =
        -((k * (3 * k - 1) / 2 : ℕ) : ℤ) := by
    have hd1 : (2 * k - 1) * (2 * k) / 2 = k * (2 * k - 1) := by
      rw [mul_comm, mul_assoc, Nat.mul_div_right _ two_pos]
    have hd2 : k * (k - 1) / 2 * 2 = k * (k - 1) :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
    have hd3 : k * (3 * k - 1) / 2 * 2 = k * (3 * k - 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact Nat.div_mul_cancel ⟨t * (3 * (t + t) - 1), by ring⟩
      · refine Nat.div_mul_cancel ⟨(2 * t + 1) * (3 * t + 1), ?_⟩
        rw [show 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) by omega]; ring
    have hmul : 2 * (k * (2 * k - 1)) = k * (k - 1) + k * (3 * k - 1) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.succ_sub_one, show 2 * (r + 1) - 1 = 2 * r + 1 by omega,
        show 3 * (r + 1) - 1 = 3 * r + 2 by omega]
      ring
    omega
  have hBrat : algebraMap ℤ[X] ℤ⟮X⟯ Bpoly ≠ 0 := RatFunc.algebraMap_ne_zero hBne
  have hSignNe : (-1 : ℤ⟮X⟯) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  dsimp only [D₀]
  rw [hPochEq]
  calc
    _ = (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k)) *
          (((-1 : ℤ⟮X⟯) ^ (2 * k - 1) / (-1 : ℤ⟮X⟯) ^ (k - 1)) *
            ((RatFunc.X : ℤ⟮X⟯) ^ (-(((2 * k - 1) * (2 * k) / 2 : ℕ) : ℤ)) *
              ((RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)))⁻¹) / 2) *
          (algebraMap ℤ[X] ℤ⟮X⟯ Bpoly / algebraMap ℤ[X] ℤ⟮X⟯ Bpoly) := by
        field_simp [hBrat, hSignNe]
    _ = _ := by
        rw [div_self hBrat, mul_one, hsignDiv, ← zpow_neg, ← zpow_add₀ hX0, ← sub_eq_add_neg,
          hexp]
        ring

private lemma central_qBinom_div_qInt_eq' {k : ℕ} (hk : 1 ≤ k) :
    (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k) =
      (1 - (RatFunc.X : ℤ⟮X⟯)) *
        ((RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k)) := by
  have h2k : algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (isRegular_polyQInt ℤ (by omega : 0 < 2 * k)).ne_zero
  have hk0 : algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ k) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (isRegular_polyQInt ℤ (by omega : 0 < k)).ne_zero
  have h1k : (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) ≠ 0 := one_sub_X_pow_ratFunc_ne_zero hk
  have h1 : (1 - (RatFunc.X : ℤ⟮X⟯)) * algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ k) =
      1 - (RatFunc.X : ℤ⟮X⟯) ^ k := by
    rw [polyQInt_def, map_qInt, RatFunc.algebraMap_X, one_sub_mul_qInt]
  have habs : qBinom (RatFunc.X : ℤ⟮X⟯) (2 * k) k * qInt (RatFunc.X : ℤ⟮X⟯) k =
      qInt (RatFunc.X : ℤ⟮X⟯) (2 * k) * qBinom (RatFunc.X : ℤ⟮X⟯) (2 * k - 1) k := by
    have hq := qBinom_succ_mul_qInt (RatFunc.X : ℤ⟮X⟯) (2 * k - 1) (k - 1)
    rw [show 2 * k - 1 + 1 = 2 * k by omega, show k - 1 + 1 = k by omega] at hq
    rw [hq, ← qBinom_sub_self (RatFunc.X : ℤ⟮X⟯) (by omega : k - 1 ≤ 2 * k - 1),
      show 2 * k - 1 - (k - 1) = k by omega]
  have hrat : algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k) /
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) =
      algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k) /
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ k) := by
    rw [div_eq_div_iff h2k hk0, polyQBinom_def, polyQBinom_def, map_qBinom, map_qBinom,
      polyQInt_def, polyQInt_def, map_qInt, map_qInt, RatFunc.algebraMap_X, habs, mul_comm]
  have hstep : (1 - (RatFunc.X : ℤ⟮X⟯)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) =
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ k))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [div_mul_eq_mul_div, h1, div_self h1k]
  calc
    _ = (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) *
          (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k) /
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k))) := by ring
    _ = (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) *
          ((algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ k))⁻¹ *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k)) := by rw [hrat, div_eq_inv_mul]
    _ = (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) *
          (((1 - (RatFunc.X : ℤ⟮X⟯)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k)) := by rw [hstep]
    _ = _ := by ring

/-- Central-sum reduction `\eqref{c-3}` modulo $\Phi_n(X)^2$ in $\mathbb{Z}(X)$ for all
$n \ge 1$. -/
theorem qModEq_polyQTrinom_two_mul_self_reduction {n : ℕ} (hn : 0 < n) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQTrinom ℤ (2 * n) (n : ℤ)))
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) -
        ((1 - (RatFunc.X : ℤ⟮X⟯) ^ n) / (1 - (RatFunc.X : ℤ⟮X⟯))) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) *
          ∑ k ∈ Finset.Icc 1 (n / 2),
            (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
              algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) *
              algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k)) := by
  have hX0 : (RatFunc.X : ℤ⟮X⟯) ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have htri : algebraMap ℤ[X] ℤ⟮X⟯ (polyQTrinom ℤ (2 * n) (n : ℤ)) =
      algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) +
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (RatFunc.X : ℤ⟮X⟯) ^ (k * (k + n)) *
            (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) k) *
              algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n - k) (n + k))) := by
    have h := congrArg (algebraMap ℤ[X] ℤ⟮X⟯)
      (polyQTrinom_two_mul_self_eq_polyQBinom_add_sum_Icc ℤ n)
    simpa [RatFunc.algebraMap_X, mul_assoc] using h
  have hsum : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (∑ k ∈ Finset.Icc 1 (n / 2),
        (RatFunc.X : ℤ⟮X⟯) ^ (k * (k + n)) *
          (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) k) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n - k) (n + k))))
      (-(1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) *
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k)) := by
    rw [Finset.mul_sum]
    refine RatFunc.QModEq.sum (Finset.Icc 1 (n / 2)) fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hkn : 2 * k ≤ n := by omega
    have hk_lt : k < n := by omega
    let g₁ : ℤ⟮X⟯ :=
      2 * (-1 : ℤ⟮X⟯) ^ (k - 1) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) *
        (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)
    let g₂ : ℤ⟮X⟯ :=
      (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (3 * k - 1) / 2 : ℕ) : ℤ)) / 2 *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) *
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k)
    have hg₁Zero : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ) g₁ := by
      have h1n : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ)
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) := by
        rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub,
          RatFunc.isQCongruentZero_algebraMap_iff]
        exact (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl
      have h1kInv : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
          (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k)) :=
        ⟨1, 1 - Polynomial.X ^ k, one_sub_X_pow_poly_ne_zero hk.1, by simp [RatFunc.algebraMap_X],
          Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hk.1
            (Nat.not_dvd_of_pos_of_lt hk.1 hk_lt)⟩
      have hXp : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
          ((RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ))) := by
        have h := RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn (-((k * (k - 1) / 2 : ℕ) : ℤ)) 1
        rwa [pow_one] at h
      have hEq : g₁ =
          ((2 : ℤ⟮X⟯) * (-1 : ℤ⟮X⟯) ^ (k - 1) *
            (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
            (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k))) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) := by
        dsimp only [g₁]; ring
      rw [hEq]
      exact h1n.mul_left
        ((((RatFunc.isQLocalAt_natCast _ 2).mul ((RatFunc.isQLocalAt_one _).neg.pow _)).mul
          hXp).mul h1kInv)
    have hprod := RatFunc.QModEq.mul_sq_of_isQCongruentZero
      (qModEq_polyQBinom_two_mul_cyclotomic_sq hk.1 hk_lt) (RatFunc.isQLocalAt_algebraMap _ _)
      hg₁Zero (qModEq_polyQBinom_two_mul_sub_add_cyclotomic hk.1 hkn)
    have hg₁g₂Zero : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ) (g₁ * g₂) := by
      have hg₂Loc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ) g₂ :=
        (qModEq_polyQBinom_two_mul_sub_add_cyclotomic hk.1 hkn).isQLocalAt_right
          (RatFunc.isQLocalAt_algebraMap _ _)
      exact hg₁Zero.mul_right hg₂Loc
    have hpowMod : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 1)
        ((RatFunc.X : ℤ⟮X⟯) ^ (k * (k + n))) ((RatFunc.X : ℤ⟮X⟯) ^ ((k ^ 2 : ℕ) : ℤ)) := by
      have hexp : ((k * (k + n) : ℕ) : ℤ) = (k ^ 2 : ℕ) + (k : ℤ) * (n : ℤ) := by
        push_cast; ring
      rw [pow_one, ← zpow_natCast, hexp]
      exact RatFunc.qModEq_X_zpow_add_mul_cyclotomic hn _ _
    have hlocPow : RatFunc.IsQLocalAt ((Polynomial.cyclotomic n ℤ) ^ 2)
        ((RatFunc.X : ℤ⟮X⟯) ^ (k * (k + n))) := by
      have h := RatFunc.isQLocalAt_X_zpow_cyclotomic_pow hn ((k * (k + n) : ℕ) : ℤ) 2
      rwa [zpow_natCast] at h
    have hstep1 := hprod.mul_left hlocPow
    have hstep2 : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
        ((RatFunc.X : ℤ⟮X⟯) ^ (k * (k + n)) * (g₁ * g₂))
        ((RatFunc.X : ℤ⟮X⟯) ^ ((k ^ 2 : ℕ) : ℤ) * (g₁ * g₂)) := by
      have h := hpowMod.mul_pow_of_isQCongruentZero (by decide : 1 ≤ 1) (by decide : 1 ≤ 1)
        (by simpa using hg₁g₂Zero)
      exact h.congr (mul_comm _ _) (mul_comm _ _)
    refine (hstep1.trans hstep2).congr rfl ?_
    have hsign : (-1 : ℤ⟮X⟯) ^ (k - 1) * (-1 : ℤ⟮X⟯) ^ k = -1 := by
      rw [← pow_add, show k - 1 + k = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    have hexp : ((k ^ 2 : ℕ) : ℤ) + (-((k * (k - 1) / 2 : ℕ) : ℤ) +
        -((k * (3 * k - 1) / 2 : ℕ) : ℤ)) = -((k * (k - 1) : ℕ) : ℤ) := by
      have hd1 : k * (k - 1) / 2 * 2 = k * (k - 1) :=
        Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
      have hd2 : k * (3 * k - 1) / 2 * 2 = k * (3 * k - 1) := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact Nat.div_mul_cancel ⟨t * (3 * (t + t) - 1), by ring⟩
        · refine Nat.div_mul_cancel ⟨(2 * t + 1) * (3 * t + 1), ?_⟩
          rw [show 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) by omega]; ring
      have hmul : k * (k - 1) + k * (3 * k - 1) = 2 * k ^ 2 + 2 * (k * (k - 1)) := by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [Nat.succ_sub_one, Nat.succ_eq_add_one, show 3 * (r + 1) - 1 = 3 * r + 2 by omega]
        ring
      omega
    have hxp : (RatFunc.X : ℤ⟮X⟯) ^ ((k ^ 2 : ℕ) : ℤ) *
        ((RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
          (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (3 * k - 1) / 2 : ℕ) : ℤ))) =
        (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hX0, ← zpow_add₀ hX0, hexp]
    have h2ne : (2 : ℤ⟮X⟯) ≠ 0 := by
      have h : algebraMap ℤ[X] ℤ⟮X⟯ (Polynomial.C (2 : ℤ)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (by decide))
      rwa [map_ofNat Polynomial.C 2, map_ofNat] at h
    have h1kne : (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) ≠ 0 := one_sub_X_pow_ratFunc_ne_zero hk.1
    dsimp only [g₁, g₂]
    calc
      _ = (2 / 2 : ℤ⟮X⟯) * ((-1 : ℤ⟮X⟯) ^ (k - 1) * (-1 : ℤ⟮X⟯) ^ k) *
            ((RatFunc.X : ℤ⟮X⟯) ^ ((k ^ 2 : ℕ) : ℤ) *
              ((RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) / 2 : ℕ) : ℤ)) *
                (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (3 * k - 1) / 2 : ℕ) : ℤ)))) *
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) * algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k) /
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) := by
          field_simp [h2ne, h1kne]
      _ = _ := by rw [div_self h2ne, one_mul, hsign, hxp]; ring
  refine ((RatFunc.qModEq_refl ((Polynomial.cyclotomic n ℤ) ^ 2)
    (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n))).add hsum).congr htri.symm ?_
  have hsumEq :
      ∑ k ∈ Finset.Icc 1 (n / 2),
          (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k) =
        (1 - (RatFunc.X : ℤ⟮X⟯)) * ∑ k ∈ Finset.Icc 1 (n / 2),
          (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) / (1 - (RatFunc.X : ℤ⟮X⟯) ^ k) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k - 1) k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ central_qBinom_div_qInt_eq' (Finset.mem_Icc.mp hk).1
  have h1X : (1 - (RatFunc.X : ℤ⟮X⟯)) ≠ 0 := by
    simpa using one_sub_X_pow_ratFunc_ne_zero (m := 1) le_rfl
  rw [hsumEq]
  field_simp [h1X]
  ring

/-- The pentagonal residue polynomial $\mathcal{R}_n(X)$ is congruent to $1$ modulo $\Phi_n(X)$
for every $n \ge 1$. -/
theorem qModEq_polyPentagonalResidue_one {n : ℕ} (hn : 0 < n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℤ)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n)) 1 := by
  have hEq := one_add_one_sub_pow_sum_eq_ite n
  rw [ite_eq_right hn.ne'] at hEq
  have hloc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
      (∑ k ∈ Finset.Icc 1 (n / 2),
        (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k)) := by
    refine RatFunc.IsQLocalAt.sum _ fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hnk : 1 ≤ n - k := by omega
    have hinv : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
        (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k))) :=
      ⟨1, 1 - Polynomial.X ^ (n - k), one_sub_X_pow_poly_ne_zero hnk,
        by simp [RatFunc.algebraMap_X],
        Polynomial.isRelPrime_one_sub_X_pow_cyclotomic hn hnk
          (Nat.not_dvd_of_pos_of_lt hnk (by omega))⟩
    have hX : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℤ)
        ((-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2)) := by
      rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_neg,
        ← map_pow, ← map_mul]
      exact RatFunc.isQLocalAt_algebraMap _ _
    have hprod :
        (-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2) /
            (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k)) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) =
          ((-1 : ℤ⟮X⟯) ^ k * (RatFunc.X : ℤ⟮X⟯) ^ (k * (k - 1) / 2)) *
            (1 / (1 - (RatFunc.X : ℤ⟮X⟯) ^ (n - k))) *
            algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (n - k) k) := by ring
    rw [hprod]
    exact (hX.mul hinv).mul (RatFunc.isQLocalAt_algebraMap _ _)
  have h1n : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ) (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) := by
    rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub,
      RatFunc.isQCongruentZero_algebraMap_iff]
    exact (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl
  rw [RatFunc.qModEq_def, ← hEq, add_sub_cancel_left]
  exact h1n.mul_right hloc

/-- Main theorem for shifted $q$-trinomial coefficients (Theorem ``): for all $n \ge 1$,
$\binom{2n}{n}_X^{\mathrm{tri}} \equiv 2 \mathcal{R}_n(X) - n (1 - X^n) \pmod{\Phi_n(X)^2}$ in
$\mathbb{Z}(X)$. -/
theorem qModEq_polyQTrinom_two_mul_self_cyclotomic_sq {n : ℕ} (hn : 0 < n) :
    RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQTrinom ℤ (2 * n) (n : ℤ)))
      (2 * algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n) -
        (n : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) := by
  have hn1 : 1 ≤ n := hn
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · have htri : polyQTrinom ℤ (2 * 1) ((1 : ℕ) : ℤ) = 1 + Polynomial.X := by
      simpa using polyQTrinom_two_one ℤ
    have hres : polyPentagonalResidue ℤ 1 = 1 := by
      simpa using polyPentagonalResidue_three_mul_add_one ℤ 0
    rw [htri, hres]
    have hEq : algebraMap ℤ[X] ℤ⟮X⟯ (1 + Polynomial.X) =
        2 * algebraMap ℤ[X] ℤ⟮X⟯ (1 : ℤ[X]) -
          ((1 : ℕ) : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ 1) := by
      simp [RatFunc.algebraMap_X]; ring
    rw [hEq]
  · have hred := qModEq_polyQTrinom_two_mul_self_reduction hn
    have h1X : (1 - (RatFunc.X : ℤ⟮X⟯)) ≠ 0 := by
      simpa using one_sub_X_pow_ratFunc_ne_zero (m := 1) le_rfl
    have hqInt_eq : (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) / (1 - (RatFunc.X : ℤ⟮X⟯)) =
        algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ n) := by
      rw [div_eq_iff h1X, mul_comm, polyQInt_def, map_qInt, RatFunc.algebraMap_X, one_sub_mul_qInt]
    have hqInt_zero : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ)
        (algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ n) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n)) := by
      have h0 : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ)
          (algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ n)) := by
        rw [RatFunc.isQCongruentZero_algebraMap_iff]
        exact cyclotomic_dvd_polyQInt ℤ dvd_rfl (by omega)
      exact h0.mul_right (RatFunc.isQLocalAt_algebraMap _ _)
    have hS := hqInt_zero.mul_self_sq (qModEq_sum_central_polyQBinom_div_polyQInt hn)
    have h1n : (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) ≠ 0 := one_sub_X_pow_ratFunc_ne_zero hn
    have hRHS_eq :
        (algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ n) * algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n)) *
            ((1 - (RatFunc.X : ℤ⟮X⟯)) *
              (1 - algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n)) /
              (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) =
          algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) *
            (1 - algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n)) := by
      rw [← hqInt_eq]
      field_simp [h1X, h1n]
    have hStep1 : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
        (algebraMap ℤ[X] ℤ⟮X⟯ (polyQTrinom ℤ (2 * n) (n : ℤ)))
        (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n)) := by
      rw [hqInt_eq] at hred
      have hSumCong : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
          ((algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ n) * algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n)) *
            ∑ k ∈ Finset.Icc 1 (n / 2),
              (RatFunc.X : ℤ⟮X⟯) ^ (-((k * (k - 1) : ℕ) : ℤ)) /
                algebraMap ℤ[X] ℤ⟮X⟯ (polyQInt ℤ (2 * k)) *
                algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * k) k))
          (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) *
            (1 - algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n))) := by
        rw [RatFunc.qModEq_def]
        exact hS.congr (by rw [mul_sub, hRHS_eq])
      have hSub := (RatFunc.qModEq_refl ((Polynomial.cyclotomic n ℤ) ^ 2)
        (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n))).sub hSumCong
      refine hred.trans (hSub.congr rfl ?_)
      ring
    have hStep2 : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
        (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ (2 * n) n) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n))
        ((2 - (n : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n)) :=
      (qModEq_central_polyQBinom_cyclotomic_sq hn).mul_right (RatFunc.isQLocalAt_algebraMap _ _)
    have hn1nZero : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ)
        ((n : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) := by
      have h1nZero : RatFunc.IsQCongruentZero (Polynomial.cyclotomic n ℤ)
          (1 - (RatFunc.X : ℤ⟮X⟯) ^ n) := by
        rw [← RatFunc.algebraMap_X, ← map_pow, ← map_one (algebraMap ℤ[X] ℤ⟮X⟯), ← map_sub,
          RatFunc.isQCongruentZero_algebraMap_iff]
        exact (Polynomial.cyclotomic_dvd_one_sub_X_pow_iff hn hn).mpr dvd_rfl
      exact h1nZero.mul_left (RatFunc.isQLocalAt_natCast _ n)
    have hStep3 : RatFunc.QModEq ((Polynomial.cyclotomic n ℤ) ^ 2)
        ((2 - (n : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) *
          algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n))
        (2 * algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n) -
          (n : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ n)) := by
      have hMul := (RatFunc.qModEq_refl ((Polynomial.cyclotomic n ℤ) ^ 2)
        (2 * algebraMap ℤ[X] ℤ⟮X⟯ (polyPentagonalResidue ℤ n))).sub
        (RatFunc.QModEq.mul_of_isQCongruentZero hn1nZero (qModEq_polyPentagonalResidue_one hn))
      refine hMul.congr ?_ ?_ <;> ring
    exact hStep1.trans (hStep2.trans hStep3)

/-- Polynomial divisibility form of Theorem `` in $\mathbb{Z}[X]$: for all $n \ge 1$,
$\Phi_n(X)^2 \mid \binom{2n}{n}_X^{\mathrm{tri}} - (2 \mathcal{R}_n(X) - n(1 - X^n))$. -/
theorem cyclotomic_sq_dvd_polyQTrinom_two_mul_self_sub {n : ℕ} (hn : 0 < n) :
    (Polynomial.cyclotomic n ℤ) ^ 2 ∣
      polyQTrinom ℤ (2 * n) (n : ℤ) -
        (2 * polyPentagonalResidue ℤ n - (n : ℤ[X]) * (1 - Polynomial.X ^ n)) := by
  have h := qModEq_polyQTrinom_two_mul_self_cyclotomic_sq hn
  rw [← RatFunc.qModEq_algebraMap_iff]
  simpa [map_sub, map_mul, map_ofNat, map_natCast, map_one, map_pow, RatFunc.algebraMap_X] using h

/-- Explicit $n = 3m$ branch ($m \ge 1$) of Theorem `` in $\mathbb{Z}(X)$. -/
theorem qModEq_polyQTrinom_two_mul_self_three_mul {m : ℕ} (hm : 1 ≤ m) :
    RatFunc.QModEq ((Polynomial.cyclotomic (3 * m) ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQTrinom ℤ (2 * (3 * m)) ((3 * m : ℕ) : ℤ)))
      (2 * (-1 : ℤ⟮X⟯) ^ m * (1 + (RatFunc.X : ℤ⟮X⟯) ^ m) *
          (RatFunc.X : ℤ⟮X⟯) ^ (m * (3 * m - 1) / 2) -
        ((3 * m : ℕ) : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ (3 * m))) := by
  simpa [polyPentagonalResidue_three_mul, RatFunc.algebraMap_X, mul_assoc] using
    qModEq_polyQTrinom_two_mul_self_cyclotomic_sq (by omega : 0 < 3 * m)

/-- Explicit $n = 3m + 1$ branch of Theorem `` in $\mathbb{Z}(X)$. -/
theorem qModEq_polyQTrinom_two_mul_self_three_mul_add_one (m : ℕ) :
    RatFunc.QModEq ((Polynomial.cyclotomic (3 * m + 1) ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQTrinom ℤ (2 * (3 * m + 1)) ((3 * m + 1 : ℕ) : ℤ)))
      (2 * (-1 : ℤ⟮X⟯) ^ m * (RatFunc.X : ℤ⟮X⟯) ^ (m * (3 * m + 1) / 2) -
        ((3 * m + 1 : ℕ) : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ (3 * m + 1))) := by
  simpa [polyPentagonalResidue_three_mul_add_one, RatFunc.algebraMap_X, mul_assoc] using
    qModEq_polyQTrinom_two_mul_self_cyclotomic_sq (by omega : 0 < 3 * m + 1)

/-- Explicit $n = 3m - 1$ branch ($m \ge 1$) of Theorem `` in $\mathbb{Z}(X)$. -/
theorem qModEq_polyQTrinom_two_mul_self_three_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    RatFunc.QModEq ((Polynomial.cyclotomic (3 * m - 1) ℤ) ^ 2)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQTrinom ℤ (2 * (3 * m - 1)) ((3 * m - 1 : ℕ) : ℤ)))
      (2 * (-1 : ℤ⟮X⟯) ^ m * (RatFunc.X : ℤ⟮X⟯) ^ (m * (3 * m - 1) / 2) -
        ((3 * m - 1 : ℕ) : ℤ⟮X⟯) * (1 - (RatFunc.X : ℤ⟮X⟯) ^ (3 * m - 1))) := by
  simpa [polyPentagonalResidue_three_mul_sub_one ℤ hm, RatFunc.algebraMap_X, mul_assoc] using
    qModEq_polyQTrinom_two_mul_self_cyclotomic_sq (by omega : 0 < 3 * m - 1)

/-- Explicit $n = 3m$ branch ($m \ge 1$) of Theorem `` in $\mathbb{Z}[X]$. -/
theorem cyclotomic_sq_dvd_polyQTrinom_two_mul_self_sub_three_mul {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.cyclotomic (3 * m) ℤ) ^ 2 ∣
      polyQTrinom ℤ (2 * (3 * m)) ((3 * m : ℕ) : ℤ) -
        (2 * (-1 : ℤ[X]) ^ m * (1 + Polynomial.X ^ m) * Polynomial.X ^ (m * (3 * m - 1) / 2) -
          ((3 * m : ℕ) : ℤ[X]) * (1 - Polynomial.X ^ (3 * m))) := by
  simpa [polyPentagonalResidue_three_mul, mul_assoc] using
    cyclotomic_sq_dvd_polyQTrinom_two_mul_self_sub (by omega : 0 < 3 * m)

/-- Explicit $n = 3m + 1$ branch of Theorem `` in $\mathbb{Z}[X]$. -/
theorem cyclotomic_sq_dvd_polyQTrinom_two_mul_self_sub_three_mul_add_one (m : ℕ) :
    (Polynomial.cyclotomic (3 * m + 1) ℤ) ^ 2 ∣
      polyQTrinom ℤ (2 * (3 * m + 1)) ((3 * m + 1 : ℕ) : ℤ) -
        (2 * (-1 : ℤ[X]) ^ m * Polynomial.X ^ (m * (3 * m + 1) / 2) -
          ((3 * m + 1 : ℕ) : ℤ[X]) * (1 - Polynomial.X ^ (3 * m + 1))) := by
  simpa [polyPentagonalResidue_three_mul_add_one, mul_assoc] using
    cyclotomic_sq_dvd_polyQTrinom_two_mul_self_sub (by omega : 0 < 3 * m + 1)

/-- Explicit $n = 3m - 1$ branch ($m \ge 1$) of Theorem `` in $\mathbb{Z}[X]$. -/
theorem cyclotomic_sq_dvd_polyQTrinom_two_mul_self_sub_three_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.cyclotomic (3 * m - 1) ℤ) ^ 2 ∣
      polyQTrinom ℤ (2 * (3 * m - 1)) ((3 * m - 1 : ℕ) : ℤ) -
        (2 * (-1 : ℤ[X]) ^ m * Polynomial.X ^ (m * (3 * m - 1) / 2) -
          ((3 * m - 1 : ℕ) : ℤ[X]) * (1 - Polynomial.X ^ (3 * m - 1))) := by
  simpa [polyPentagonalResidue_three_mul_sub_one ℤ hm, mul_assoc] using
    cyclotomic_sq_dvd_polyQTrinom_two_mul_self_sub (by omega : 0 < 3 * m - 1)

end ShiftedQTrinomialCongruence

section BenchmarksAndErrata

open scoped Polynomial RatFunc

/-- Concrete intended-domain factorization in the $n = 3m - 1$ branch at $n = 2$:
$\binom{4}{2}_X^{\mathrm{tri}} - (2 \mathcal{R}_2(X) - 2(1 - X^2)) =
\Phi_2(X)^2 (3 - 3 X + 3 X^2 - X^3 + X^4)$. -/
theorem polyQTrinom_four_two_sub_shifted_residue :
    polyQTrinom ℤ 4 2 - (2 * polyPentagonalResidue ℤ 2 - 2 * (1 - Polynomial.X ^ 2)) =
      (Polynomial.cyclotomic 2 ℤ) ^ 2 *
        (3 - 3 * Polynomial.X + 3 * Polynomial.X ^ 2 - Polynomial.X ^ 3 + Polynomial.X ^ 4) := by
  have hres2 : polyPentagonalResidue ℤ 2 = -Polynomial.X := by
    rw [show (2 : ℕ) = 3 * 1 - 1 from rfl, polyPentagonalResidue_three_mul_sub_one ℤ le_rfl]
    norm_num
  rw [polyQTrinom_four_two, hres2, Polynomial.cyclotomic_two]
  ring

/-- Sharpness witness at $n = 2$: $\Phi_2(X)^3$ does not divide
$\binom{4}{2}_X^{\mathrm{tri}} - (2 \mathcal{R}_2(X) - 2(1 - X^2))$. -/
theorem not_cyclotomic_two_cube_dvd_polyQTrinom_four_two_sub :
    ¬ ((Polynomial.cyclotomic 2 ℤ) ^ 3 ∣
      polyQTrinom ℤ 4 2 - (2 * polyPentagonalResidue ℤ 2 - 2 * (1 - Polynomial.X ^ 2))) := by
  intro hdvd
  rw [polyQTrinom_four_two_sub_shifted_residue] at hdvd
  have hcyc : Polynomial.cyclotomic 2 ℤ ≠ 0 := Polynomial.cyclotomic_ne_zero 2 ℤ
  have hpow : (Polynomial.cyclotomic 2 ℤ) ^ 2 * Polynomial.cyclotomic 2 ℤ ∣
      (Polynomial.cyclotomic 2 ℤ) ^ 2 *
        (3 - 3 * Polynomial.X + 3 * Polynomial.X ^ 2 -
          Polynomial.X ^ 3 + Polynomial.X ^ 4) := by
    simpa [pow_succ] using hdvd
  have hcanc := (mul_dvd_mul_iff_left (pow_ne_zero 2 hcyc)).mp hpow
  have hev := Polynomial.eval_dvd hcanc (x := (-1 : ℤ))
  rw [Polynomial.cyclotomic_two] at hev
  norm_num at hev

/-- Erratum witness for `\eqref{a-3}` (`main.tex` line 131): the
printed expression $1 - X^{2n^2} - \frac{n^2 - 1}{12}(X^n - 1)^2$ fails already modulo $\Phi_2(X)$
at $n = 2$ (evaluating to $0$ at $X = -1$ whereas $\binom{4}{2}_{-1} = 2$). -/
theorem not_qModEq_central_polyQBinom_printed_a3_at_two :
    ¬ RatFunc.QModEq (Polynomial.cyclotomic 2 ℤ)
      (algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ 4 2))
      (1 - (RatFunc.X : ℤ⟮X⟯) ^ (2 * 2 ^ 2) -
        (((2 : ℤ⟮X⟯) ^ 2 - 1) / 12) * ((RatFunc.X : ℤ⟮X⟯) ^ 2 - 1) ^ 2) := by
  intro hmod
  have hmul := hmod.mul_left (RatFunc.isQLocalAt_algebraMap (Polynomial.cyclotomic 2 ℤ) 4)
  have h4 : (4 : ℤ⟮X⟯) * (((2 : ℤ⟮X⟯) ^ 2 - 1) / 12) = 1 := by
    have h12 : (12 : ℤ⟮X⟯) ≠ 0 := by
      have h : algebraMap ℤ[X] ℤ⟮X⟯ (Polynomial.C (12 : ℤ)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (Polynomial.C_ne_zero.mpr (by decide))
      rwa [map_ofNat Polynomial.C 12, map_ofNat] at h
    field_simp [h12]; norm_num
  have hRHS : algebraMap ℤ[X] ℤ⟮X⟯ (4 : ℤ[X]) *
      (1 - (RatFunc.X : ℤ⟮X⟯) ^ (2 * 2 ^ 2) -
        (((2 : ℤ⟮X⟯) ^ 2 - 1) / 12) * ((RatFunc.X : ℤ⟮X⟯) ^ 2 - 1) ^ 2) =
      algebraMap ℤ[X] ℤ⟮X⟯ (4 * (1 - Polynomial.X ^ 8) - (Polynomial.X ^ 2 - 1) ^ 2) := by
    rw [map_ofNat, mul_sub, mul_sub, ← mul_assoc, h4, one_mul]
    simp [map_sub, map_mul, map_ofNat, map_pow, map_one, RatFunc.algebraMap_X]
    ring
  have hLHS : algebraMap ℤ[X] ℤ⟮X⟯ (4 : ℤ[X]) * algebraMap ℤ[X] ℤ⟮X⟯ (polyQBinom ℤ 4 2) =
      algebraMap ℤ[X] ℤ⟮X⟯ (4 * polyQBinom ℤ 4 2) := by simp [map_mul, map_ofNat]
  rw [hLHS, hRHS, RatFunc.qModEq_algebraMap_iff] at hmul
  have hev := Polynomial.eval_dvd hmul (x := (-1 : ℤ))
  have hqb : (polyQBinom ℤ 4 2).eval (-1) = 2 := by
    rw [eval_polyQBinom]
    simp only [qBinom_succ_succ, qBinom_zero_right, qBinom_zero_left_succ]
    norm_num
  rw [Polynomial.cyclotomic_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    hqb] at hev
  norm_num at hev

end BenchmarksAndErrata

end Papers.arxiv_2106_13613
