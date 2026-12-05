module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He-Xia Ni, "Some $q$-congruences involving
   central $q$-binomial coefficients", arXiv:2110.10361, https://arxiv.org/abs/2110.10361.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10361.CongruenceAPI

/-!
# Theorem 1.2: Second Pair of $q$-Binomial Summation Identities

This module formalizes Theorem 1.2 (``, eqs. `` and ``)
from He-Xia Ni's paper *Some $q$-congruences involving central $q$-binomial coefficients*
(`arXiv:2110.10361`, lines 209–217), following the recurrence and induction proofs in Section 3
(`main.tex`, lines 407–458) over the rational function field `RatFunc K` ($q = X$) for any field
`K`.

## Main declarations

- `Papers.arxiv_2110_10361.exponent_qb20_eq`: identity equating the factored nonnegative
  exponent `(3 * k - 2) * (d + k - 1)` in `ℕ` with `3 * k ^ 2 + (3 * d - 5) * k - 2 * d + 2` in
  `ℤ` for `1 ≤ k` and `1 ≤ d`.
- `Papers.arxiv_2110_10361.theorem_1_2_first`: first identity of Theorem 1.2 (eq. ``).
- `Papers.arxiv_2110_10361.theorem_1_2_second`: second identity of Theorem 1.2
  (eq. ``).

## Source correspondence

- `main.tex` (`arXiv:2110.10361`):
  - Theorem 1.2 (``, eqs. ``, ``, lines 209–217;
    proof lines 407–458): `exponent_qb20_eq`, `theorem_1_2_first`, `theorem_1_2_second`.

## Formalization Notes

None for Theorem 1.2.
-/

public section

namespace Papers.arxiv_2110_10361

section Helpers

/-- Nonvanishing $1 - X \ne 0$ in `RatFunc K` over any field `K`. -/
private lemma one_sub_X_ne_zero {K : Type*} [Field K] :
    (1 - (RatFunc.X : RatFunc K)) ≠ 0 := by
  simpa using one_sub_X_pow_ne_zero (K := K) (m := 1) (by decide)

/-- Step recurrence $(X; X)_a = (X; X)_b (1 - X^a)$ in `RatFunc K` when $a = b + 1$. -/
private lemma qPochhammer_X_succ_eq {K : Type*} [Field K] {a b : ℕ} (h : a = b + 1) :
    QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X a =
      QAnalogue.qPochhammer RatFunc.X RatFunc.X b * (1 - RatFunc.X ^ a) := by
  subst h
  rw [QAnalogue.qPochhammer_succ_right, ← pow_succ']

/-- Decomposes a power `q ^ m` along a linear combination `m = a + d * b + r * c`. -/
private lemma pow_decomp {R : Type*} [Monoid R] (q : R) (d r a b c m : ℕ)
    (h : m = a + d * b + r * c) :
    q ^ m = q ^ a * (q ^ d) ^ b * (q ^ r) ^ c := by
  rw [h, pow_add, pow_add, pow_mul, pow_mul]

/-- Splits off the `k = 1` term from a sum over `Finset.Icc 1 (m + 1)` and shifts the tail. -/
private lemma sum_Icc_one_succ {A : Type*} [AddCommMonoid A] (f : ℕ → A) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k = f 1 + ∑ j ∈ Finset.Icc 1 m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega), add_assoc]

/-- Peels off the lower endpoint `k = a` from a sum over `Finset.Icc a b` when `a ≤ b`. -/
private lemma sum_Icc_bot_peel {A : Type*} [AddCommMonoid A] (f : ℕ → A) {a b : ℕ}
    (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), ih (by omega), add_assoc,
      ← Finset.sum_Icc_succ_top (by omega)]

/-- Binomial difference `(m + 1).choose 2 - m.choose 2 = m`. -/
private lemma choose_two_succ_sub (m : ℕ) : (m + 1).choose 2 - m.choose 2 = m := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]; exact Nat.add_sub_cancel_right _ _

/-- Binomial telescoping `d + ((k + 1).choose 2 - (d + 1).choose 2) = (k + 1).choose 2 - d.choose 2`
for `d ≤ k`. -/
private lemma add_choose_two_sub {d k : ℕ} (hdk : d ≤ k) :
    d + ((k + 1).choose 2 - (d + 1).choose 2) = (k + 1).choose 2 - d.choose 2 := by
  have h1 : (d + 1).choose 2 = d + d.choose 2 := by rw [Nat.choose_succ_succ, Nat.choose_one_right]
  have h2 : (d + 1).choose 2 ≤ (k + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  omega

end Helpers

section FirstIdentity

/-- Equivalence between the factored nonnegative exponent `(3 * k - 2) * (d + k - 1)` in `ℕ` and
the expanded quadratic exponent `3 * k ^ 2 + (3 * d - 5) * k - 2 * d + 2` in `ℤ` for `1 ≤ k` and
`1 ≤ d`. -/
theorem exponent_qb20_eq {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (((3 * k - 2) * (d + k - 1) : ℕ) : ℤ) =
      3 * (k : ℤ) ^ 2 + (3 * d - 5) * k - 2 * d + 2 := by
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- Left-hand side $S_3(n, d)$ of the first reciprocal-$[k]_q$ central $q$-binomial sum. -/
private noncomputable def S₃ (K : Type*) [Field K] (n d : ℕ) : RatFunc K :=
  ∑ k ∈ Finset.Icc 1 (n - 1),
    (RatFunc.X : RatFunc K) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + d) *
      (QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (n - k) /
        QAnalogue.qInt RatFunc.X k)

/-- Single summand of the right-hand side $T_3(n, d)$ in `theorem_1_2_first`. -/
private noncomputable def term₃ (K : Type*) [Field K] (n d k : ℕ) : RatFunc K :=
  (-1 : RatFunc K) ^ k * (RatFunc.X : RatFunc K) ^ ((3 * k - 2) * (d + k - 1)) *
    (QAnalogue.qInt RatFunc.X (2 * d + 4 * k - 2) /
      (QAnalogue.qInt RatFunc.X d * QAnalogue.qInt RatFunc.X n)) *
    QAnalogue.qBinom RatFunc.X (2 * n) (n + 1 - d - 2 * k)

/-- Right-hand side $T_3(n, d)$ of the first reciprocal-$[k]_q$ central $q$-binomial identity. -/
private noncomputable def T₃ (K : Type*) [Field K] (n d : ℕ) : RatFunc K :=
  -(∑ k ∈ Finset.Icc 1 ((n + 1 - d) / 2), term₃ K n d k)

/-- Coefficient $\frac{q^{2 + 3 d} (1 - q^{d + 2})}{1 - q^d}$ in the two-step recurrence for
$S_3(n, d)$ and $T_3(n, d)$. -/
private noncomputable def recCoeff₃ (K : Type*) [Field K] (d : ℕ) : RatFunc K :=
  (RatFunc.X : RatFunc K) ^ (2 + 3 * d) * (1 - RatFunc.X ^ (d + 2)) / (1 - RatFunc.X ^ d)

/-- Right-hand side of the two-step $d$-recurrence (`main.tex`, line 412), written using
$(1 - q) / (q; q)_{n - d - 1} = 1 / (q^2; q)_{n - d - 2}$ so that it also holds at $d = n - 1$. -/
private noncomputable def recRhs₃ (K : Type*) [Field K] (n d : ℕ) : RatFunc K :=
  (RatFunc.X : RatFunc K) ^ d * (1 + RatFunc.X ^ n) * (1 - RatFunc.X ^ (2 * d + 2)) *
    (1 - RatFunc.X) * QAnalogue.qPochhammer RatFunc.X RatFunc.X (2 * n - 1) /
    ((1 - RatFunc.X ^ d) * QAnalogue.qPochhammer RatFunc.X RatFunc.X (n + d + 1) *
      QAnalogue.qPochhammer RatFunc.X RatFunc.X (n - d - 1))

/-- Vanishing $S₃(n, d) = 0$ for $d \ge n$. -/
private lemma S₃_eq_zero_of_le {K : Type*} [Field K] {n d : ℕ} (hnd : n ≤ d) :
    S₃ K n d = 0 := by
  unfold S₃
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [QAnalogue.qBinom_eq_zero_of_lt _ (by omega)]
  ring

/-- Vanishing $T₃(n, d) = 0$ for $d \ge n$. -/
private lemma T₃_eq_zero_of_le {K : Type*} [Field K] {n d : ℕ} (hnd : n ≤ d) :
    T₃ K n d = 0 := by
  unfold T₃
  simp [show (n + 1 - d) / 2 = 0 by omega]

/-- Recurrence equation for $T₃(n, d)$ (`main.tex`, line 412) for $1 \le d < n$. -/
private lemma T₃_recurrence {K : Type*} [Field K] {n d : ℕ}
    (hn : 1 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n) :
    recCoeff₃ K d * T₃ K n (d + 2) + T₃ K n d = recRhs₃ K n d := by
  set m : ℕ := (n + 1 - (d + 2)) / 2
  unfold T₃
  rw [show (n + 1 - d) / 2 = m + 1 by omega, sum_Icc_one_succ, mul_neg, Finset.mul_sum]
  have hshift : ∑ j ∈ Finset.Icc 1 m, recCoeff₃ K d * term₃ K n (d + 2) j =
      -(∑ j ∈ Finset.Icc 1 m, term₃ K n d (j + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj.1
    unfold term₃ recCoeff₃
    have hexp : (3 * (1 + j' + 1) - 2) * (d + (1 + j' + 1) - 1) =
        (2 + 3 * d) + (3 * (1 + j') - 2) * (d + 2 + (1 + j') - 1) := by
      rw [show 3 * (1 + j') - 2 = 3 * j' + 1 by omega,
        show d + 2 + (1 + j') - 1 = d + j' + 2 by omega,
        show 3 * (1 + j' + 1) - 2 = 3 * j' + 4 by omega,
        show d + (1 + j' + 1) - 1 = d + j' + 1 by omega]
      ring
    rw [hexp, pow_add, show 2 * (d + 2) + 4 * (1 + j') - 2 = 2 * d + 4 * (1 + j' + 1) - 2 by omega,
      show n + 1 - (d + 2) - 2 * (1 + j') = n + 1 - d - 2 * (1 + j' + 1) by omega,
      qInt_X_eq_div (d + 2), qInt_X_eq_div d, pow_succ (-1 : RatFunc K)]
    field_simp [one_sub_X_ne_zero (K := K), one_sub_X_pow_ne_zero (K := K) (m := d) (by omega),
      one_sub_X_pow_ne_zero (K := K) (m := d + 2) (by omega),
      qInt_X_ne_zero (K := K) (m := n) (by omega)]
    ring
  rw [hshift, neg_neg, show ∀ a b : RatFunc K, b + -(a + b) = -a from fun _ _ ↦ by ring]
  unfold term₃ recRhs₃
  rw [show (3 * 1 - 2) * (d + 1 - 1) = d by omega,
    show 2 * d + 4 * 1 - 2 = 2 * d + 2 by omega,
    show n + 1 - d - 2 * 1 = n - d - 1 by omega]
  have hbin_div := qBinom_X_eq_qPochhammer_div (K := K) (n := 2 * n) (k := n - d - 1) (by omega)
  rw [show 2 * n - (n - d - 1) = n + d + 1 by omega] at hbin_div
  have hpoch_2n : QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X (2 * n) =
      QAnalogue.qPochhammer RatFunc.X RatFunc.X (2 * n - 1) *
        (1 - RatFunc.X ^ n) * (1 + RatFunc.X ^ n) := by
    rw [qPochhammer_X_succ_eq (b := 2 * n - 1) (by omega), show 2 * n = n * 2 by omega, pow_mul]
    ring
  rw [hbin_div, hpoch_2n, qInt_X_eq_div (2 * d + 2), qInt_X_eq_div d, qInt_X_eq_div n]
  field_simp [one_sub_X_ne_zero (K := K), one_sub_X_pow_ne_zero (K := K) (m := d) (by omega),
    one_sub_X_pow_ne_zero (K := K) (m := n) (by omega), qPochhammer_X_ne_zero (K := K)]

/-- Step relation expressing $S₃(n + 1, d)$ in terms of $S₃(n, d)$ (`main.tex`, lines 424–425). -/
private lemma S₃_succ {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    S₃ K (n + 1) d =
      (1 + (RatFunc.X : RatFunc K) ^ (n + 1)) *
        (S₃ K n d + (RatFunc.X : RatFunc K) ^ n *
          QAnalogue.qBinom RatFunc.X (2 * n) (n + d) / QAnalogue.qInt RatFunc.X n) := by
  unfold S₃
  rw [show n + 1 - 1 = (n - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega), mul_add (1 + _),
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show n + 1 - k = (n - k) + 1 by omega, qPochhammer_neg_pow_succ,
      show (k + 1) + (n - k) = n + 1 by omega]
    ring
  · rw [show (n - 1) + 1 = n by omega, Nat.add_sub_cancel_left, QAnalogue.qPochhammer_one,
      sub_neg_eq_add]
    ring

/-- Algebraic step (`main.tex`, lines 429–430) for the inductive proof of `S₃_recurrence`. -/
private lemma S₃_step_algebra {K : Type*} [Field K] {n d : ℕ}
    (hn : 1 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n) :
    recRhs₃ K n d +
        recCoeff₃ K d * ((RatFunc.X : RatFunc K) ^ n *
          QAnalogue.qBinom RatFunc.X (2 * n) (n + d + 2) / QAnalogue.qInt RatFunc.X n) +
        (RatFunc.X : RatFunc K) ^ n *
          QAnalogue.qBinom RatFunc.X (2 * n) (n + d) / QAnalogue.qInt RatFunc.X n =
      (RatFunc.X : RatFunc K) ^ d * (1 - RatFunc.X ^ (2 * d + 2)) * (1 - RatFunc.X) *
        QAnalogue.qPochhammer RatFunc.X RatFunc.X (2 * n + 1) /
        ((1 - RatFunc.X ^ d) * QAnalogue.qPochhammer RatFunc.X RatFunc.X (n + d + 2) *
          QAnalogue.qPochhammer RatFunc.X RatFunc.X (n - d)) := by
  let P : RatFunc K := QAnalogue.qPochhammer RatFunc.X RatFunc.X (2 * n - 1)
  let A : RatFunc K := QAnalogue.qPochhammer RatFunc.X RatFunc.X (n + d + 1)
  let B : RatFunc K := QAnalogue.qPochhammer RatFunc.X RatFunc.X (n - d - 1)
  have hP2n : QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X (2 * n) =
      P * (1 - RatFunc.X ^ (2 * n)) := qPochhammer_X_succ_eq (by omega)
  have hP2n1 : QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X (2 * n + 1) =
      P * (1 - RatFunc.X ^ (2 * n)) * (1 - RatFunc.X ^ (2 * n + 1)) := by
    rw [qPochhammer_X_succ_eq (b := 2 * n) rfl, hP2n]
  have hA2 : QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X (n + d + 2) =
      A * (1 - RatFunc.X ^ (n + d + 2)) := qPochhammer_X_succ_eq (by omega)
  have hB1 : QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X (n - d) =
      B * (1 - RatFunc.X ^ (n - d)) := qPochhammer_X_succ_eq (by omega)
  have hBin1 : QAnalogue.qBinom (RatFunc.X : RatFunc K) (2 * n) (n + d) =
      P * (1 - RatFunc.X ^ (2 * n)) * (1 - RatFunc.X ^ (n + d + 1)) /
        (A * B * (1 - RatFunc.X ^ (n - d))) := by
    rw [qBinom_X_eq_qPochhammer_div (by omega), show 2 * n - (n + d) = n - d by omega, hP2n, hB1]
    dsimp only [A]
    rw [qPochhammer_X_succ_eq (a := n + d + 1) (b := n + d) (by omega)]
    field_simp [qPochhammer_X_ne_zero (K := K),
      one_sub_X_pow_ne_zero (K := K) (m := n + d + 1) (by omega),
      one_sub_X_pow_ne_zero (K := K) (m := n - d) (by omega)]
  have hBin2 : QAnalogue.qBinom (RatFunc.X : RatFunc K) (2 * n) (n + d + 2) =
      P * (1 - RatFunc.X ^ (2 * n)) * (1 - RatFunc.X ^ (n - d - 1)) /
        (A * (1 - RatFunc.X ^ (n + d + 2)) * B) := by
    by_cases hlast : d + 1 = n
    · rw [QAnalogue.qBinom_eq_zero_of_lt _ (by omega), show n - d - 1 = 0 by omega,
        pow_zero, sub_self, mul_zero, zero_div]
    · rw [qBinom_X_eq_qPochhammer_div (by omega),
        show 2 * n - (n + d + 2) = n - d - 2 by omega, hP2n, ← hA2]
      dsimp only [B]
      rw [qPochhammer_X_succ_eq (a := n - d - 1) (b := n - d - 2) (by omega)]
      field_simp [qPochhammer_X_ne_zero (K := K),
        one_sub_X_pow_ne_zero (K := K) (m := n - d - 1) (by omega)]
  unfold recRhs₃ recCoeff₃
  rw [hBin1, hBin2, hP2n1, hA2, hB1, qInt_X_eq_div n]
  dsimp only [P, A, B]
  field_simp [one_sub_X_ne_zero (K := K), one_sub_X_pow_ne_zero (K := K) (m := d) (by omega),
    one_sub_X_pow_ne_zero (K := K) (m := n) (by omega),
    one_sub_X_pow_ne_zero (K := K) (m := n + d + 2) (by omega),
    one_sub_X_pow_ne_zero (K := K) (m := n - d) (by omega), qPochhammer_X_ne_zero (K := K)]
  set r : ℕ := n - d - 1
  rw [pow_decomp (RatFunc.X : RatFunc K) d r 3 2 2 (2 * n + 1) (by omega),
    pow_decomp (RatFunc.X : RatFunc K) d r 2 2 2 (2 * n) (by omega),
    pow_decomp (RatFunc.X : RatFunc K) d r 3 2 1 (n + d + 2) (by omega),
    pow_decomp (RatFunc.X : RatFunc K) d r 2 2 1 (n + d + 1) (by omega),
    pow_decomp (RatFunc.X : RatFunc K) d r 1 0 1 (n - d) (by omega),
    pow_decomp (RatFunc.X : RatFunc K) d r 2 3 0 (2 + 3 * d) (by omega),
    pow_decomp (RatFunc.X : RatFunc K) d r 2 2 0 (2 * d + 2) (by omega),
    pow_decomp (RatFunc.X : RatFunc K) d r 2 1 0 (d + 2) (by omega),
    pow_decomp (RatFunc.X : RatFunc K) d r 1 1 1 n (by omega)]
  ring

/-- Two-step $d$-recurrence for $S_3(n, d)$ proved by induction on $n \ge 1$. -/
private lemma S₃_recurrence {K : Type*} [Field K] {n d : ℕ}
    (hn : 1 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n) :
    recCoeff₃ K d * S₃ K n (d + 2) + S₃ K n d = recRhs₃ K n d := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hn1 : 1 ≤ n := by omega
    rw [S₃_succ hn1 (d + 2), S₃_succ hn1 d]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hdn) with rfl | hdn'
    · rw [S₃_eq_zero_of_le (by omega), S₃_eq_zero_of_le (le_refl d),
        QAnalogue.qBinom_eq_zero_of_lt _ (by omega), ← two_mul, QAnalogue.qBinom_self]
      unfold recRhs₃
      rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega, show d + 1 + d + 1 = 2 * d + 2 by omega,
        show d + 1 - d - 1 = 0 by omega, QAnalogue.qPochhammer_zero,
        qPochhammer_X_succ_eq (a := 2 * d + 2) (b := 2 * d + 1) (by omega), qInt_X_eq_div d]
      field_simp [one_sub_X_ne_zero (K := K), one_sub_X_pow_ne_zero (K := K) (m := d) (by omega),
        one_sub_X_pow_ne_zero (K := K) (m := 2 * d + 2) (by omega),
        qPochhammer_X_ne_zero (K := K) (2 * d + 1)]
      ring
    · have hih := ih hn1 hdn'
      have halg := S₃_step_algebra (K := K) hn1 hd1 hdn'
      rw [show n + (d + 2) = n + d + 2 by omega]
      unfold recRhs₃
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show n + 1 + d + 1 = n + d + 2 by omega,
        show n + 1 - d - 1 = n - d by omega]
      linear_combination (1 + (RatFunc.X : RatFunc K) ^ (n + 1)) * hih +
        (1 + (RatFunc.X : RatFunc K) ^ (n + 1)) * halg

/-- Downward induction on `n - d` establishing $S₃(n, d) = T₃(n, d)$ for $1 \le d \le n$. -/
private lemma S₃_eq_T₃_aux {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∀ {d : ℕ}, 1 ≤ d → d ≤ n → n - d ≤ m → S₃ K n d = T₃ K n d := by
  induction m with
  | zero =>
    intro d _ hdn hle
    rw [S₃_eq_zero_of_le (by omega), T₃_eq_zero_of_le (by omega)]
  | succ m ih =>
    intro d hd1 hdn hle
    rcases eq_or_lt_of_le hdn with rfl | hdn_lt
    · rw [S₃_eq_zero_of_le (le_refl d), T₃_eq_zero_of_le (le_refl d)]
    · have hd2 : S₃ K n (d + 2) = T₃ K n (d + 2) := by
        rcases le_or_gt n (d + 2) with hge | hlt
        · rw [S₃_eq_zero_of_le hge, T₃_eq_zero_of_le hge]
        · exact ih (by omega) (by omega) (by omega)
      have hS := S₃_recurrence (K := K) hn hd1 hdn_lt
      have hT := T₃_recurrence (K := K) hn hd1 hdn_lt
      rw [hd2, ← hT] at hS
      exact add_left_cancel hS

/-- First exact reciprocal-$[k]_q$ central $q$-binomial identity: for $n \ge 1$ and $1 \le d < n$,
\[
  \sum_{k = 1}^{n - 1} q^k \binom{2 k}{k + d}_q \frac{(-q^{k + 1}; q)_{n - k}}{[k]_q}
  = -\sum_{k = 1}^{\lfloor (n + 1 - d) / 2 \rfloor} (-1)^k q^{(3 k - 2)(d + k - 1)}
    \frac{[2 d + 4 k - 2]_q}{[d]_q [n]_q} \binom{2 n}{n + 1 - d - 2 k}_q
\]
in `RatFunc K` ($q = X$) over any field `K`. -/
theorem theorem_1_2_first {K : Type*} [Field K] {n d : ℕ}
    (hn : 1 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n) :
    ∑ k ∈ Finset.Icc 1 (n - 1),
        (RatFunc.X : RatFunc K) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + d) *
          (QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (n - k) /
            QAnalogue.qInt RatFunc.X k) =
      -(∑ k ∈ Finset.Icc 1 ((n + 1 - d) / 2),
        (-1 : RatFunc K) ^ k * (RatFunc.X : RatFunc K) ^ ((3 * k - 2) * (d + k - 1)) *
          (QAnalogue.qInt RatFunc.X (2 * d + 4 * k - 2) /
            (QAnalogue.qInt RatFunc.X d * QAnalogue.qInt RatFunc.X n)) *
          QAnalogue.qBinom RatFunc.X (2 * n) (n + 1 - d - 2 * k)) :=
  S₃_eq_T₃_aux hn (n - d) hd1 (Nat.le_of_lt hdn) (le_refl _)

end FirstIdentity

section SecondIdentity

/-- Left-hand side $S_4(n, d)$ of the second reciprocal-$[k]_q$ central $q$-binomial sum. -/
private noncomputable def S₄ (K : Type*) [Field K] (n d : ℕ) : RatFunc K :=
  ∑ k ∈ Finset.Icc 1 n,
    (RatFunc.X : RatFunc K) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + d) *
      (QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (n - k) ^ 2 /
        QAnalogue.qInt RatFunc.X k)

/-- Right-hand side $T_4(n, d)$ of the second reciprocal-$[k]_q$ central $q$-binomial sum. -/
private noncomputable def T₄ (K : Type*) [Field K] (n d : ℕ) : RatFunc K :=
  ∑ k ∈ Finset.Icc d (n - 1),
      (RatFunc.X : RatFunc K) ^ ((k + 1).choose 2 - d.choose 2) *
        (QAnalogue.qBinom RatFunc.X (2 * n + 1) (n - k) / QAnalogue.qInt RatFunc.X d) +
    (RatFunc.X : RatFunc K) ^ ((n + 1).choose 2 - d.choose 2) / QAnalogue.qInt RatFunc.X d

/-- Vanishing $S₄(n, d) = 0$ for $d > n$. -/
private lemma S₄_eq_zero_of_lt {K : Type*} [Field K] {n d : ℕ} (hnd : n < d) :
    S₄ K n d = 0 := by
  unfold S₄
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [QAnalogue.qBinom_eq_zero_of_lt _ (by omega)]
  ring

/-- Diagonal evaluation $S₄(n, n) = q^n / [n]_q$ for $n \ge 1$ (`main.tex`, line 434). -/
private lemma S₄_self {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    S₄ K n n = (RatFunc.X : RatFunc K) ^ n / QAnalogue.qInt RatFunc.X n := by
  unfold S₄
  have htop : n = (n - 1) + 1 := by omega
  conv_lhs => rw [htop]
  rw [Finset.sum_Icc_succ_top (by omega), ← htop, Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      rw [QAnalogue.qBinom_eq_zero_of_lt _ (by omega)]
      ring,
    zero_add, ← two_mul, QAnalogue.qBinom_self, Nat.sub_self, QAnalogue.qPochhammer_zero]
  ring

/-- Diagonal evaluation $T₄(n, n) = q^n / [n]_q$ for $n \ge 1$ (`main.tex`, line 434). -/
private lemma T₄_self {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    T₄ K n n = (RatFunc.X : RatFunc K) ^ n / QAnalogue.qInt RatFunc.X n := by
  unfold T₄
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_add, choose_two_succ_sub]

/-- Clearing the $[d]_q$ denominator from $T₄(n, d)$ for $d \ge 1$. -/
private lemma qInt_mul_T₄ {K : Type*} [Field K] {n d : ℕ} (hd : 1 ≤ d) :
    QAnalogue.qInt (RatFunc.X : RatFunc K) d * T₄ K n d =
      ∑ k ∈ Finset.Icc d (n - 1),
          (RatFunc.X : RatFunc K) ^ ((k + 1).choose 2 - d.choose 2) *
            QAnalogue.qBinom RatFunc.X (2 * n + 1) (n - k) +
        (RatFunc.X : RatFunc K) ^ ((n + 1).choose 2 - d.choose 2) := by
  have hqd : QAnalogue.qInt (RatFunc.X : RatFunc K) d ≠ 0 := qInt_X_ne_zero (by omega)
  unfold T₄
  rw [mul_add, mul_div_cancel₀ _ hqd, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, mul_comm (QAnalogue.qInt _ d), mul_assoc, mul_div_cancel₀ _ hqd]

/-- First-order $d$-recurrence for $T₄(n, d)$ (`main.tex`, lines 437–438), cleared of
denominators via $-\frac{1 - q^{-d}}{1 - q^{d + 1}} = \frac{[d]_q}{q^d [d + 1]_q}$. -/
private lemma T₄_recurrence {K : Type*} [Field K] {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    (RatFunc.X : RatFunc K) ^ d * QAnalogue.qInt RatFunc.X (d + 1) * T₄ K n (d + 1) -
        QAnalogue.qInt RatFunc.X d * T₄ K n d =
      -((RatFunc.X : RatFunc K) ^ d * QAnalogue.qBinom RatFunc.X (2 * n + 1) (n - d)) := by
  rw [mul_assoc, qInt_mul_T₄ (by omega), qInt_mul_T₄ hd1, mul_add, Finset.mul_sum,
    ← pow_add, add_choose_two_sub (d := d) (k := n) (by omega)]
  have hsum : ∑ k ∈ Finset.Icc (d + 1) (n - 1),
      (RatFunc.X : RatFunc K) ^ d *
        (RatFunc.X ^ ((k + 1).choose 2 - (d + 1).choose 2) *
          QAnalogue.qBinom RatFunc.X (2 * n + 1) (n - k)) =
      ∑ k ∈ Finset.Icc (d + 1) (n - 1),
        (RatFunc.X : RatFunc K) ^ ((k + 1).choose 2 - d.choose 2) *
          QAnalogue.qBinom RatFunc.X (2 * n + 1) (n - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [← mul_assoc, ← pow_add, add_choose_two_sub (by omega)]
  rw [hsum, sum_Icc_bot_peel (a := d) _ (by omega), choose_two_succ_sub]
  ring

/-- Step relation expressing $S₄(n + 1, d)$ in terms of $S₄(n, d)$ (`main.tex`, lines 450–451). -/
private lemma S₄_succ {K : Type*} [Field K] (n d : ℕ) :
    S₄ K (n + 1) d =
      (1 + (RatFunc.X : RatFunc K) ^ (n + 1)) ^ 2 * S₄ K n d +
        (RatFunc.X : RatFunc K) ^ (n + 1) *
          QAnalogue.qBinom RatFunc.X (2 * n + 2) (n + 1 + d) /
          QAnalogue.qInt RatFunc.X (n + 1) := by
  unfold S₄
  rw [Finset.sum_Icc_succ_top (by omega), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show n + 1 - k = (n - k) + 1 by omega, qPochhammer_neg_pow_succ,
      show (k + 1) + (n - k) = n + 1 by omega]
    ring
  · rw [Nat.sub_self, QAnalogue.qPochhammer_zero, show 2 * (n + 1) = 2 * n + 2 by omega]
    ring

/-- Algebraic step (`main.tex`, line 455) for the inductive proof of `S₄_recurrence`. -/
private lemma S₄_step_algebra {K : Type*} [Field K] {n d : ℕ}
    (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    -((1 + (RatFunc.X : RatFunc K) ^ (n + 1)) ^ 2 *
        ((RatFunc.X : RatFunc K) ^ d * QAnalogue.qBinom RatFunc.X (2 * n + 1) (n - d))) +
      ((RatFunc.X : RatFunc K) ^ (n + 1) / QAnalogue.qInt RatFunc.X (n + 1)) *
        ((RatFunc.X : RatFunc K) ^ d * QAnalogue.qInt RatFunc.X (d + 1) *
          QAnalogue.qBinom RatFunc.X (2 * n + 2) (n + 1 + (d + 1)) -
        QAnalogue.qInt RatFunc.X d * QAnalogue.qBinom RatFunc.X (2 * n + 2) (n + 1 + d)) =
      -((RatFunc.X : RatFunc K) ^ d * QAnalogue.qBinom RatFunc.X (2 * n + 3) (n + 1 - d)) := by
  set r : ℕ := n - d
  set U : RatFunc K := QAnalogue.qBinom RatFunc.X (2 * n + 1) r
  have hsym1 : QAnalogue.qBinom (RatFunc.X : RatFunc K) (2 * n + 2) (n + 1 + (d + 1)) =
      QAnalogue.qBinom RatFunc.X (2 * n + 2) r := by
    have h := (QAnalogue.qBinom_sub_self (RatFunc.X : RatFunc K)
      (n := 2 * n + 2) (k := n + 1 + (d + 1)) (by omega)).symm
    rwa [show 2 * n + 2 - (n + 1 + (d + 1)) = r by omega] at h
  have hsym2 : QAnalogue.qBinom (RatFunc.X : RatFunc K) (2 * n + 2) (n + 1 + d) =
      QAnalogue.qBinom RatFunc.X (2 * n + 2) (r + 1) := by
    have h := (QAnalogue.qBinom_sub_self (RatFunc.X : RatFunc K)
      (n := 2 * n + 2) (k := n + 1 + d) (by omega)).symm
    rwa [show 2 * n + 2 - (n + 1 + d) = r + 1 by omega] at h
  have habs1 : QAnalogue.qBinom (RatFunc.X : RatFunc K) (2 * n + 2) r =
      QAnalogue.qInt RatFunc.X (2 * n + 2) * U / QAnalogue.qInt RatFunc.X (n + 2 + d) := by
    rw [eq_div_iff (qInt_X_ne_zero (by omega))]
    have h := QAnalogue.qBinom_mul_qInt_sub (RatFunc.X : RatFunc K) (2 * n + 1) r
    rwa [show (2 * n + 1) + 1 - r = n + 2 + d by omega] at h
  have habs2 : QAnalogue.qBinom (RatFunc.X : RatFunc K) (2 * n + 2) (r + 1) =
      QAnalogue.qInt RatFunc.X (2 * n + 2) * U / QAnalogue.qInt RatFunc.X (r + 1) := by
    rw [eq_div_iff (qInt_X_ne_zero (by omega))]
    exact QAnalogue.qBinom_succ_mul_qInt (RatFunc.X : RatFunc K) (2 * n + 1) r
  have hpas : QAnalogue.qBinom (RatFunc.X : RatFunc K) (2 * n + 3) (n + 1 - d) =
      RatFunc.X ^ (r + 1) * QAnalogue.qBinom RatFunc.X (2 * n + 2) (r + 1) +
        QAnalogue.qBinom RatFunc.X (2 * n + 2) r := by
    rw [show n + 1 - d = r + 1 by omega]
    exact QAnalogue.qBinom_succ_succ (RatFunc.X : RatFunc K) (2 * n + 2) r
  change -((1 + (RatFunc.X : RatFunc K) ^ (n + 1)) ^ 2 * (RatFunc.X ^ d * U)) + _ = _
  rw [hsym1, hsym2, hpas, habs1, habs2, qInt_X_eq_div (n + 1), qInt_X_eq_div (d + 1),
    qInt_X_eq_div d, qInt_X_eq_div (2 * n + 2), qInt_X_eq_div (n + 2 + d),
    qInt_X_eq_div (r + 1)]
  field_simp [one_sub_X_ne_zero (K := K), one_sub_X_pow_ne_zero (K := K) (m := n + 1) (by omega),
    one_sub_X_pow_ne_zero (K := K) (m := n + 2 + d) (by omega),
    one_sub_X_pow_ne_zero (K := K) (m := r + 1) (by omega)]
  rw [pow_decomp (RatFunc.X : RatFunc K) d r 2 2 2 (2 * n + 2) (by omega),
    pow_decomp (RatFunc.X : RatFunc K) d r 2 2 1 (n + 2 + d) (by omega),
    pow_decomp (RatFunc.X : RatFunc K) d r 1 1 1 (n + 1) (by omega),
    pow_decomp (RatFunc.X : RatFunc K) d r 1 1 0 (d + 1) (by omega),
    pow_decomp (RatFunc.X : RatFunc K) d r 1 0 1 (r + 1) (by omega)]
  ring

/-- First-order $d$-recurrence for $S_4(n, d)$ proved by induction on $n \ge 1$. -/
private lemma S₄_recurrence {K : Type*} [Field K] {n d : ℕ}
    (hn : 1 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (RatFunc.X : RatFunc K) ^ d * QAnalogue.qInt RatFunc.X (d + 1) * S₄ K n (d + 1) -
        QAnalogue.qInt RatFunc.X d * S₄ K n d =
      -((RatFunc.X : RatFunc K) ^ d * QAnalogue.qBinom RatFunc.X (2 * n + 1) (n - d)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hdn with rfl | hdn'
    · rw [S₄_eq_zero_of_lt (by omega), S₄_self (by omega), Nat.sub_self,
        QAnalogue.qBinom_zero_right, mul_zero, zero_sub,
        mul_div_cancel₀ _ (qInt_X_ne_zero (by omega)), mul_one]
    · have hdn_le : d ≤ n := Nat.lt_succ_iff.mp hdn'
      have hn1 : 1 ≤ n := by omega
      have hih := ih hn1 hdn_le
      have halg := S₄_step_algebra (K := K) hd1 hdn_le
      rw [S₄_succ n (d + 1), S₄_succ n d, show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
      linear_combination (1 + (RatFunc.X : RatFunc K) ^ (n + 1)) ^ 2 * hih + halg

/-- Downward induction on `n - d` establishing $S₄(n, d) = T₄(n, d)$ for $1 \le d \le n$. -/
private lemma S₄_eq_T₄_aux {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∀ {d : ℕ}, 1 ≤ d → d ≤ n → n - d = m → S₄ K n d = T₄ K n d := by
  induction m with
  | zero =>
    intro d _ hdn hsub
    obtain rfl : d = n := by omega
    rw [S₄_self hn, T₄_self hn]
  | succ m ih =>
    intro d hd1 hdn hsub
    have hd_succ : S₄ K n (d + 1) = T₄ K n (d + 1) := ih (by omega) (by omega) (by omega)
    have hS := S₄_recurrence (K := K) hn hd1 hdn
    have hT := T₄_recurrence (K := K) (n := n) hd1 (by omega)
    rw [hd_succ, ← hT] at hS
    have hmul : QAnalogue.qInt (RatFunc.X : RatFunc K) d * S₄ K n d =
        QAnalogue.qInt (RatFunc.X : RatFunc K) d * T₄ K n d := by
      linear_combination -hS
    exact mul_left_cancel₀ (qInt_X_ne_zero (by omega)) hmul

/-- Second exact reciprocal-$[k]_q$ central $q$-binomial identity: for $n \ge 1$ and $1 \le d < n$,
\[
  \sum_{k = 1}^{n} q^k \binom{2 k}{k + d}_q \frac{(-q^{k + 1}; q)_{n - k}^2}{[k]_q}
  = \sum_{k = d}^{n - 1} q^{\binom{k + 1}{2} - \binom{d}{2}} \frac{\binom{2 n + 1}{n - k}_q}{[d]_q}
    + \frac{q^{\binom{n + 1}{2} - \binom{d}{2}}}{[d]_q}
\]
in `RatFunc K` ($q = X$) over any field `K`. -/
theorem theorem_1_2_second {K : Type*} [Field K] {n d : ℕ}
    (hn : 1 ≤ n) (hd1 : 1 ≤ d) (hdn : d < n) :
    ∑ k ∈ Finset.Icc 1 n,
        (RatFunc.X : RatFunc K) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + d) *
          (QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (n - k) ^ 2 /
            QAnalogue.qInt RatFunc.X k) =
      ∑ k ∈ Finset.Icc d (n - 1),
        (RatFunc.X : RatFunc K) ^ ((k + 1).choose 2 - d.choose 2) *
          (QAnalogue.qBinom RatFunc.X (2 * n + 1) (n - k) / QAnalogue.qInt RatFunc.X d) +
        (RatFunc.X : RatFunc K) ^ ((n + 1).choose 2 - d.choose 2) / QAnalogue.qInt RatFunc.X d :=
  S₄_eq_T₄_aux hn (n - d) hd1 (Nat.le_of_lt hdn) rfl

end SecondIdentity

end Papers.arxiv_2110_10361
