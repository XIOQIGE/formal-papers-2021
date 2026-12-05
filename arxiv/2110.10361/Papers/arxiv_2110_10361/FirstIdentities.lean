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
# Theorem 1.1: Exact $q$-Binomial Identities

This module formalizes Theorem 1.1 (equations `` and ``) from He-Xia Ni's
paper *Some $q$-congruences involving central $q$-binomial coefficients* (`arXiv:2110.10361`),
following the recurrence proofs in Section 2 (`main.tex`, lines 300–373) over `RatFunc K` for an
arbitrary field `K`.

## Main declarations

- `Papers.arxiv_2110_10361.exponent_qb17_eq`: integrality and signed-integer equivalence of the
  $q$-exponent in ``.
- `Papers.arxiv_2110_10361.theorem_1_1_first`: first identity of Theorem 1.1 (``).
- `Papers.arxiv_2110_10361.exponent_qb19_eq`: nonnegativity and signed-integer equivalence of the
  $q$-exponent in ``.
- `Papers.arxiv_2110_10361.theorem_1_1_second`: second identity of Theorem 1.1 (``).

## Source correspondence

- `main.tex` (`arXiv:2110.10361`):
  - Theorem 1.1 (``, eqs. `` and ``, lines 164–172;
    proof lines 300–373): `theorem_1_1_first`, `theorem_1_1_second`.

## Formalization Notes

- In Theorem 1.1, eq. `` (`main.tex`, line 170), the numerator is typeset without
  parentheses as `q^{(j^2-3j+k^2-k)/2-d^2+1}1+q^{j-1}`; as confirmed by lines 365–369 of the
  author's proof, the intended factor is `q^{(j^2-3j+k^2-k)/2-d^2+1}(1+q^{j-1})`.
-/

public section

namespace Papers.arxiv_2110_10361

section SharedStepHelpers

variable {K : Type*} [Field K]

private lemma qPochhammer_self_succ {A : Type*} [CommRing A] (q : A) (m : ℕ) :
    QAnalogue.qPochhammer q q (m + 1) = QAnalogue.qPochhammer q q m * (1 - q ^ (m + 1)) := by
  rw [QAnalogue.qPochhammer_succ_right, pow_succ']

private lemma qBinom_X_one_right (N : ℕ) :
    QAnalogue.qBinom (RatFunc.X : RatFunc K) N 1 =
      (1 - (RatFunc.X : RatFunc K) ^ N) / (1 - RatFunc.X) := by
  rw [QAnalogue.qBinom_one_right, qInt_X_eq_div]

private lemma qBinom_X_step_right {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    QAnalogue.qBinom (RatFunc.X : RatFunc K) N (m + 1) =
      (1 - RatFunc.X ^ (N - m)) / (1 - RatFunc.X ^ (m + 1)) *
        QAnalogue.qBinom RatFunc.X N m := by
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Nat.add_comm 1 N']
  have hden : 1 - (RatFunc.X : RatFunc K) ^ (m + 1) ≠ 0 := one_sub_X_pow_ne_zero (Nat.succ_pos m)
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  have hA := QAnalogue.qBinom_succ_mul_qInt (RatFunc.X : RatFunc K) N' m
  have hB := QAnalogue.qBinom_mul_qInt_sub (RatFunc.X : RatFunc K) N' m
  calc
    QAnalogue.qBinom (RatFunc.X : RatFunc K) (N' + 1) (m + 1) * (1 - RatFunc.X ^ (m + 1))
        = (1 - RatFunc.X) *
            (QAnalogue.qBinom RatFunc.X (N' + 1) (m + 1) * QAnalogue.qInt RatFunc.X (m + 1)) := by
          rw [← QAnalogue.one_sub_mul_qInt]; ring
    _ = (1 - RatFunc.X) *
          (QAnalogue.qBinom RatFunc.X (N' + 1) m * QAnalogue.qInt RatFunc.X (N' + 1 - m)) := by
          rw [hA, hB]
    _ = (1 - RatFunc.X ^ (N' + 1 - m)) * QAnalogue.qBinom RatFunc.X (N' + 1) m := by
          rw [← QAnalogue.one_sub_mul_qInt]; ring

private lemma qBinom_X_succ_top {N m : ℕ} (hm : m ≤ N) :
    QAnalogue.qBinom (RatFunc.X : RatFunc K) (N + 1) m =
      (1 - RatFunc.X ^ (N + 1)) / (1 - RatFunc.X ^ (N + 1 - m)) *
        QAnalogue.qBinom RatFunc.X N m := by
  have hden : 1 - (RatFunc.X : RatFunc K) ^ (N + 1 - m) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  have hB := QAnalogue.qBinom_mul_qInt_sub (RatFunc.X : RatFunc K) N m
  calc
    QAnalogue.qBinom (RatFunc.X : RatFunc K) (N + 1) m * (1 - RatFunc.X ^ (N + 1 - m))
        = (1 - RatFunc.X) *
            (QAnalogue.qBinom RatFunc.X (N + 1) m * QAnalogue.qInt RatFunc.X (N + 1 - m)) := by
          rw [← QAnalogue.one_sub_mul_qInt]; ring
    _ = (1 - RatFunc.X) * (QAnalogue.qInt RatFunc.X (N + 1) * QAnalogue.qBinom RatFunc.X N m) := by
          rw [hB]
    _ = (1 - RatFunc.X ^ (N + 1)) * QAnalogue.qBinom RatFunc.X N m := by
          rw [← mul_assoc, QAnalogue.one_sub_mul_qInt]

private lemma qBinom_X_succ_succ (N m : ℕ) :
    QAnalogue.qBinom (RatFunc.X : RatFunc K) (N + 1) (m + 1) =
      (1 - RatFunc.X ^ (N + 1)) / (1 - RatFunc.X ^ (m + 1)) *
        QAnalogue.qBinom RatFunc.X N m := by
  have hden : 1 - (RatFunc.X : RatFunc K) ^ (m + 1) ≠ 0 := one_sub_X_pow_ne_zero (Nat.succ_pos m)
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  have hA := QAnalogue.qBinom_succ_mul_qInt (RatFunc.X : RatFunc K) N m
  calc
    QAnalogue.qBinom (RatFunc.X : RatFunc K) (N + 1) (m + 1) * (1 - RatFunc.X ^ (m + 1))
        = (1 - RatFunc.X) *
            (QAnalogue.qBinom RatFunc.X (N + 1) (m + 1) * QAnalogue.qInt RatFunc.X (m + 1)) := by
          rw [← QAnalogue.one_sub_mul_qInt]; ring
    _ = (1 - RatFunc.X) * (QAnalogue.qInt RatFunc.X (N + 1) * QAnalogue.qBinom RatFunc.X N m) := by
          rw [hA]
    _ = (1 - RatFunc.X ^ (N + 1)) * QAnalogue.qBinom RatFunc.X N m := by
          rw [← mul_assoc, QAnalogue.one_sub_mul_qInt]

private lemma sum_Icc_bot {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Icc (a + 1) b, f k := by
  have hset : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : a ∉ Finset.Icc (a + 1) b := by simp only [Finset.mem_Icc]; omega
  rw [hset, Finset.sum_insert hnotmem]

end SharedStepHelpers

section FirstIdentity

/-- Integrality and signed-integer form of the $q$-exponent in `theorem_1_1_first`:
for $d \le n$, $k \le n - d$, and $k \equiv n - d \pmod 2$, the numerator $3 ((n - k)^2 - d^2)$
is divisible by $4$ and the natural-number exponent equals
$\frac{3 (n^2 + k^2 - d^2 - 2 n k)}{4} + n - k$ in $\mathbb{Z}$. -/
theorem exponent_qb17_eq {n d k : ℕ} (hd : d ≤ n) (hk : k ≤ n - d)
    (hpar : k % 2 = (n - d) % 2) :
    4 ∣ 3 * ((n - k) ^ 2 - d ^ 2) ∧
      ((3 * ((n - k) ^ 2 - d ^ 2) / 4 + (n - k) : ℕ) : ℤ) =
        (3 * ((n : ℤ) ^ 2 + k ^ 2 - d ^ 2 - 2 * n * k)) / 4 + n - k := by
  set m := (n - d - k) / 2
  have hn_sub : n - k = d + 2 * m := by omega
  have hsq : (n - k) ^ 2 - d ^ 2 = 4 * (d * m + m ^ 2) := by
    rw [hn_sub]
    have hexp : (d + 2 * m) ^ 2 = d ^ 2 + 4 * (d * m + m ^ 2) := by ring
    rw [hexp, Nat.add_sub_cancel_left]
  refine ⟨⟨3 * (d * m + m ^ 2), by rw [hsq]; ring⟩, ?_⟩
  have hdiv_nat : 3 * ((n - k) ^ 2 - d ^ 2) / 4 = 3 * (d * m + m ^ 2) := by
    rw [hsq, show 3 * (4 * (d * m + m ^ 2)) = (3 * (d * m + m ^ 2)) * 4 by ring,
      Nat.mul_div_cancel _ (by decide)]
  have hn_int : (n : ℤ) = (k : ℤ) + (d : ℤ) + 2 * (m : ℤ) := by omega
  rw [hdiv_nat, Nat.cast_add, Nat.cast_sub (by omega : k ≤ n)]
  push_cast
  have hnum_int : 3 * ((n : ℤ) ^ 2 + (k : ℤ) ^ 2 - (d : ℤ) ^ 2 - 2 * (n : ℤ) * (k : ℤ)) =
      (3 * ((d : ℤ) * (m : ℤ) + (m : ℤ) ^ 2)) * 4 := by rw [hn_int]; ring
  rw [hnum_int, Int.mul_ediv_cancel _ (by decide)]
  omega

private noncomputable def lhsFirst (K : Type*) [Field K] (n d : ℕ) : RatFunc K :=
  ∑ k ∈ Finset.range n,
    (RatFunc.X : RatFunc K) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + d) *
      QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (n - 1 - k)

private noncomputable def rhsFirst (K : Type*) [Field K] (n d : ℕ) : RatFunc K :=
  ∑ k ∈ (Finset.range (n - d + 1)).filter (fun k ↦ k % 2 = (n - d) % 2),
    (-1 : RatFunc K) ^ ((n - d - k) / 2) *
      (RatFunc.X : RatFunc K) ^ (3 * ((n - k) ^ 2 - d ^ 2) / 4 + (n - k)) *
      (((1 - RatFunc.X ^ k) * (1 + RatFunc.X ^ (n + 1 - k))) /
        ((1 - RatFunc.X ^ (2 * n + 1 - k)) * (1 + RatFunc.X ^ n))) *
      QAnalogue.qBinom RatFunc.X (2 * n) k

private noncomputable def rhsRecFirst (K : Type*) [Field K] (n d : ℕ) : RatFunc K :=
  (((RatFunc.X : RatFunc K) ^ d - RatFunc.X ^ n) * (1 + RatFunc.X ^ (d + 1))) /
    ((1 - RatFunc.X ^ (n + d + 1)) * (1 + RatFunc.X ^ n)) *
    QAnalogue.qBinom RatFunc.X (2 * n) (n + d)

private lemma lhsFirst_eq_zero_of_le {K : Type*} [Field K] {n d : ℕ} (hnd : n ≤ d) :
    lhsFirst K n d = 0 := by
  unfold lhsFirst
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [QAnalogue.qBinom_eq_zero_of_lt _ (by omega), mul_zero, zero_mul]

private lemma lhsFirst_pred {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    lhsFirst K n (n - 1) = (RatFunc.X : RatFunc K) ^ (n - 1) := by
  unfold lhsFirst
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m, Nat.add_sub_cancel, Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range m,
      (RatFunc.X : RatFunc K) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + m) *
        QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (m - k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [QAnalogue.qBinom_eq_zero_of_lt _ (by omega), mul_zero, zero_mul]
  rw [hzero, zero_add, Nat.sub_self, QAnalogue.qPochhammer_zero, mul_one, ← two_mul,
    QAnalogue.qBinom_self, mul_one]

private lemma lhsFirst_succ_top {K : Type*} [Field K] (n d : ℕ) :
    lhsFirst K (n + 1) d =
      (1 + (RatFunc.X : RatFunc K) ^ n) * lhsFirst K n d +
        RatFunc.X ^ n * QAnalogue.qBinom RatFunc.X (2 * n) (n + d) := by
  unfold lhsFirst
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, QAnalogue.qPochhammer_zero,
    mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [show n - k = (n - 1 - k) + 1 by omega, qPochhammer_neg_pow_succ,
    show k + 1 + (n - 1 - k) = n by omega]
  ring

private lemma rhsRecFirst_pred {K : Type*} [Field K] (m : ℕ) :
    rhsRecFirst K (m + 1) m = (RatFunc.X : RatFunc K) ^ m := by
  unfold rhsRecFirst
  rw [← QAnalogue.qBinom_sub_self _ (by omega : m + 1 + m ≤ 2 * (m + 1)),
    show 2 * (m + 1) - (m + 1 + m) = 1 by omega, qBinom_X_one_right,
    show m + 1 + m + 1 = 2 * (m + 1) by omega]
  have hne1 : 1 - (RatFunc.X : RatFunc K) ≠ 0 := by
    simpa using one_sub_X_pow_ne_zero (K := K) (m := 1) (by decide)
  have hne_den : 1 - (RatFunc.X : RatFunc K) ^ (2 * (m + 1)) ≠ 0 :=
    one_sub_X_pow_ne_zero (by omega)
  have hne_add : 1 + (RatFunc.X : RatFunc K) ^ (m + 1) ≠ 0 := one_add_X_pow_ne_zero (by omega)
  field_simp [hne1, hne_den, hne_add]
  rw [pow_succ (RatFunc.X : RatFunc K) m]
  ring

private lemma lhsFirst_rec_step_algebra {K : Type*} [Field K] {n d : ℕ} (hn : 1 ≤ n)
    (hd : d < n) :
    (1 + (RatFunc.X : RatFunc K) ^ n) * rhsRecFirst K n d +
        RatFunc.X ^ n * QAnalogue.qBinom RatFunc.X (2 * n) (n + d) +
        RatFunc.X ^ (3 * d + 3 + n) * QAnalogue.qBinom RatFunc.X (2 * n) (n + d + 2) =
      rhsRecFirst K (n + 1) d := by
  unfold rhsRecFirst
  have hstep1 := qBinom_X_step_right (K := K) (N := 2 * n) (by omega) (n + d)
  have hstep2 := qBinom_X_step_right (K := K) (N := 2 * n) (by omega) (n + d + 1)
  have htop1 := qBinom_X_succ_succ (K := K) (2 * n + 1) (n + d)
  have htop2 := qBinom_X_succ_top (K := K) (N := 2 * n) (m := n + d) (by omega)
  rw [show 2 * n - (n + d) = n - d by omega] at hstep1
  rw [show 2 * n - (n + d + 1) = n - 1 - d by omega] at hstep2
  rw [show 2 * n + 1 - (n + d) = n - d + 1 by omega] at htop2
  rw [hstep2, hstep1, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
    show n + 1 + d = n + d + 1 by omega, htop1, htop2]
  have hne_nd1 : 1 - (RatFunc.X : RatFunc K) ^ (n + d + 1) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have hne_nd2 : 1 - (RatFunc.X : RatFunc K) ^ (n + d + 1 + 1) ≠ 0 :=
    one_sub_X_pow_ne_zero (by omega)
  have hne_nmd1 : 1 - (RatFunc.X : RatFunc K) ^ (n - d + 1) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have hne_n : 1 + (RatFunc.X : RatFunc K) ^ n ≠ 0 := one_add_X_pow_ne_zero (by omega)
  have hne_n1 : 1 + (RatFunc.X : RatFunc K) ^ (n + 1) ≠ 0 := one_add_X_pow_ne_zero (by omega)
  set m := n - 1 - d
  field_simp [hne_nd1, hne_nd2, hne_nmd1, hne_n, hne_n1]
  set B := QAnalogue.qBinom (RatFunc.X : RatFunc K) (2 * n) (n + d)
  rw [show n - d = m + 1 by omega, show n = m + d + 1 by omega]
  simp only [mul_add, add_mul, pow_add, pow_mul]
  ring

private lemma lhsFirst_rec {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    ∀ {d : ℕ}, d < n →
      lhsFirst K n d + (RatFunc.X : RatFunc K) ^ (3 * d + 3) * lhsFirst K n (d + 2) =
        rhsRecFirst K n d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_comm 1 k]
  induction k with
  | zero =>
    intro d hd
    obtain rfl : d = 0 := by omega
    have hl0 : lhsFirst K 1 0 = 1 := by simpa using lhsFirst_pred (K := K) (n := 1) le_rfl
    rw [hl0, lhsFirst_eq_zero_of_le (by omega : 1 ≤ 2), rhsRecFirst_pred 0]
    simp
  | succ m ih =>
    intro d hd
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hd) with rfl | hlt
    · have hl1 : lhsFirst K (m + 2) (m + 1) = (RatFunc.X : RatFunc K) ^ (m + 1) := by
        simpa using lhsFirst_pred (K := K) (n := m + 2) (by omega)
      rw [hl1, lhsFirst_eq_zero_of_le (by omega : m + 2 ≤ m + 1 + 2), rhsRecFirst_pred (m + 1)]
      ring
    · rw [lhsFirst_succ_top (m + 1) d, lhsFirst_succ_top (m + 1) (d + 2),
        show m + 1 + (d + 2) = m + 1 + d + 2 by omega]
      have hih := ih hlt
      have halg := lhsFirst_rec_step_algebra (K := K) (n := m + 1) (by omega) hlt
      rw [pow_add (RatFunc.X : RatFunc K) (3 * d + 3) (m + 1)] at halg
      linear_combination (1 + (RatFunc.X : RatFunc K) ^ (m + 1)) * hih + halg

private lemma rhsFirst_self {K : Type*} [Field K] (n : ℕ) : rhsFirst K n n = 0 := by
  unfold rhsFirst
  rw [Nat.sub_self]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  obtain rfl : k = 0 := by omega
  simp

private lemma rhsFirst_pred {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    rhsFirst K n (n - 1) = (RatFunc.X : RatFunc K) ^ (n - 1) := by
  unfold rhsFirst
  rw [show n - (n - 1) = 1 by omega,
    show (Finset.range 2).filter (fun k ↦ k % 2 = 1 % 2) = {1} by decide, Finset.sum_singleton,
    Nat.sub_self, Nat.zero_div, pow_zero, one_mul, Nat.sub_self, Nat.mul_zero, Nat.zero_div,
    zero_add, pow_one, show n + 1 - 1 = n by omega, show 2 * n + 1 - 1 = 2 * n by omega,
    qBinom_X_one_right]
  have hne1 : 1 - (RatFunc.X : RatFunc K) ≠ 0 := by
    simpa using one_sub_X_pow_ne_zero (K := K) (m := 1) (by decide)
  have hne2n : 1 - (RatFunc.X : RatFunc K) ^ (2 * n) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have hnen : 1 + (RatFunc.X : RatFunc K) ^ n ≠ 0 := one_add_X_pow_ne_zero (by omega)
  field_simp [hne1, hne2n, hnen]

private lemma rhsFirst_rec {K : Type*} [Field K] {n d : ℕ} (hd2 : d + 2 ≤ n) :
    rhsFirst K n d + (RatFunc.X : RatFunc K) ^ (3 * d + 3) * rhsFirst K n (d + 2) =
      rhsRecFirst K n d := by
  set term : ℕ → ℕ → RatFunc K := fun m k ↦
    (-1 : RatFunc K) ^ ((n - m - k) / 2) *
      (RatFunc.X : RatFunc K) ^ (3 * ((n - k) ^ 2 - m ^ 2) / 4 + (n - k)) *
      (((1 - RatFunc.X ^ k) * (1 + RatFunc.X ^ (n + 1 - k))) /
        ((1 - RatFunc.X ^ (2 * n + 1 - k)) * (1 + RatFunc.X ^ n))) *
      QAnalogue.qBinom RatFunc.X (2 * n) k
  change ∑ k ∈ (Finset.range (n - d + 1)).filter (fun k ↦ k % 2 = (n - d) % 2), term d k +
      (RatFunc.X : RatFunc K) ^ (3 * d + 3) *
        ∑ k ∈ (Finset.range (n - (d + 2) + 1)).filter (fun k ↦ k % 2 = (n - (d + 2)) % 2),
          term (d + 2) k = rhsRecFirst K n d
  set M := n - (d + 2)
  have hfilt_eq : (Finset.range (n - d + 1)).filter (fun k ↦ k % 2 = (n - d) % 2) =
      insert (n - d) ((Finset.range (M + 1)).filter (fun k ↦ k % 2 = M % 2)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
  have hnotmem : n - d ∉ (Finset.range (M + 1)).filter (fun k ↦ k % 2 = M % 2) := by
    simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt_eq, Finset.sum_insert hnotmem, Finset.mul_sum, add_assoc]
  have hcancel :
      ∑ k ∈ (Finset.range (M + 1)).filter (fun k ↦ k % 2 = M % 2), term d k +
        ∑ k ∈ (Finset.range (M + 1)).filter (fun k ↦ k % 2 = M % 2),
          (RatFunc.X : RatFunc K) ^ (3 * d + 3) * term (d + 2) k = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    simp only [term]
    set r := (M - k) / 2
    have hnk : n - k = d + 2 + 2 * r := by omega
    have hsq1 : (n - k) ^ 2 - d ^ 2 = 4 * (d + 1 + (d + 2) * r + r ^ 2) := by
      rw [hnk, show (d + 2 + 2 * r) ^ 2 = d ^ 2 + 4 * (d + 1 + (d + 2) * r + r ^ 2) by ring,
        Nat.add_sub_cancel_left]
    have hsq2 : (n - k) ^ 2 - (d + 2) ^ 2 = 4 * ((d + 2) * r + r ^ 2) := by
      rw [hnk, show (d + 2 + 2 * r) ^ 2 = (d + 2) ^ 2 + 4 * ((d + 2) * r + r ^ 2) by ring,
        Nat.add_sub_cancel_left]
    have hexp_eq : 3 * ((n - k) ^ 2 - d ^ 2) / 4 + (n - k) =
        (3 * d + 3) + (3 * ((n - k) ^ 2 - (d + 2) ^ 2) / 4 + (n - k)) := by
      rw [hsq1, hsq2,
        show 3 * (4 * (d + 1 + (d + 2) * r + r ^ 2)) =
          (3 * (d + 1 + (d + 2) * r + r ^ 2)) * 4 by ring,
        show 3 * (4 * ((d + 2) * r + r ^ 2)) = (3 * ((d + 2) * r + r ^ 2)) * 4 by ring,
        Nat.mul_div_cancel _ (by decide), Nat.mul_div_cancel _ (by decide)]
      omega
    rw [show (n - d - k) / 2 = r + 1 by omega, pow_succ (-1 : RatFunc K) r, hexp_eq,
      pow_add (RatFunc.X : RatFunc K) (3 * d + 3)]
    ring
  rw [hcancel, add_zero]
  simp only [term, rhsRecFirst]
  have hbin : QAnalogue.qBinom (RatFunc.X : RatFunc K) (2 * n) (n - d) =
      QAnalogue.qBinom RatFunc.X (2 * n) (n + d) := by
    rw [show n - d = 2 * n - (n + d) by omega, QAnalogue.qBinom_sub_self _ (by omega)]
  rw [Nat.sub_self, Nat.zero_div, pow_zero, one_mul, show n - (n - d) = d by omega,
    Nat.sub_self, Nat.mul_zero, Nat.zero_div, zero_add, show n + 1 - (n - d) = d + 1 by omega,
    show 2 * n + 1 - (n - d) = n + d + 1 by omega, hbin]
  have hmul : (RatFunc.X : RatFunc K) ^ d * (1 - RatFunc.X ^ (n - d)) =
      RatFunc.X ^ d - RatFunc.X ^ n := by
    rw [mul_sub, mul_one, ← pow_add, show d + (n - d) = n by omega]
  rw [← mul_div_assoc, ← mul_assoc ((RatFunc.X : RatFunc K) ^ d), hmul]

private lemma lhsFirst_eq_rhsFirst_of_le {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    ∀ {d : ℕ}, d ≤ n → lhsFirst K n d = rhsFirst K n d := by
  suffices ∀ m : ℕ, ∀ d : ℕ, d ≤ n → n - d = m → lhsFirst K n d = rhsFirst K n d by
    intro d hd; exact this (n - d) d hd rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d hd hm
    rcases m with _ | _ | m'
    · obtain rfl : d = n := by omega
      rw [lhsFirst_eq_zero_of_le le_rfl, rhsFirst_self]
    · obtain rfl : d = n - 1 := by omega
      rw [lhsFirst_pred hn, rhsFirst_pred hn]
    · have hih := ih m' (by omega) (d + 2) (by omega) (by omega)
      have hl := lhsFirst_rec (K := K) hn (d := d) (by omega)
      have hr := rhsFirst_rec (K := K) (n := n) (d := d) (by omega)
      rw [hih] at hl
      linear_combination hl - hr

/-- First exact central $q$-binomial identity: for $n \ge 1$ and $0 \le d < n$,
$$\sum_{k=0}^{n-1} q^k \binom{2k}{k+d}_q (-q^{k+1}; q)_{n-1-k}
  = \sum_{\substack{0 \le k \le n-d \\ k \equiv n-d \pmod 2}}
      (-1)^{(n-d-k)/2} q^{3((n-k)^2 - d^2)/4 + n - k}
      \frac{(1 - q^k)(1 + q^{n+1-k})}{(1 - q^{2n+1-k})(1 + q^n)} \binom{2n}{k}_q$$
in `RatFunc K` with $q = X$ over any field `K`. -/
theorem theorem_1_1_first {K : Type*} [Field K] {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    ∑ k ∈ Finset.range n,
        (RatFunc.X : RatFunc K) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + d) *
          QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (n - 1 - k) =
      ∑ k ∈ (Finset.range (n - d + 1)).filter (fun k ↦ k % 2 = (n - d) % 2),
        (-1 : RatFunc K) ^ ((n - d - k) / 2) *
          (RatFunc.X : RatFunc K) ^ (3 * ((n - k) ^ 2 - d ^ 2) / 4 + (n - k)) *
          (((1 - RatFunc.X ^ k) * (1 + RatFunc.X ^ (n + 1 - k))) /
            ((1 - RatFunc.X ^ (2 * n + 1 - k)) * (1 + RatFunc.X ^ n))) *
          QAnalogue.qBinom RatFunc.X (2 * n) k :=
  lhsFirst_eq_rhsFirst_of_le hn hd.le

end FirstIdentity

section SecondIdentity

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  obtain ⟨r, hr⟩ := Nat.even_mul_pred_self m
  rw [Nat.choose_two_right, hr, ← two_mul, Nat.mul_div_right _ (by decide)]

/-- Nonnegativity and signed-integer form of the $q$-exponent in `theorem_1_1_second`:
for $d + 1 \le k$ and $k + 1 \le j$, we have $d^2 \le \binom{j - 1}{2} + \binom{k}{2}$ and
$\binom{j - 1}{2} + \binom{k}{2} - d^2 = \frac{j^2 - 3 j + k^2 - k}{2} - d^2 + 1$ in
$\mathbb{Z}$. -/
theorem exponent_qb19_eq {d k j : ℕ} (hk : d + 1 ≤ k) (hj : k + 1 ≤ j) :
    d ^ 2 ≤ (j - 1).choose 2 + k.choose 2 ∧
      (((j - 1).choose 2 + k.choose 2 - d ^ 2 : ℕ) : ℤ) =
        ((j : ℤ) ^ 2 - 3 * j + k ^ 2 - k) / 2 - d ^ 2 + 1 := by
  have hmono1 : (d + 1).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hk
  have hmono2 : (d + 1).choose 2 ≤ (j - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  have hd_choose : 2 * (d + 1).choose 2 = d ^ 2 + d := by
    rw [two_mul_choose_two (d + 1), Nat.add_sub_cancel]; ring
  have hle : d ^ 2 ≤ (j - 1).choose 2 + k.choose 2 := by omega
  refine ⟨hle, ?_⟩
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_pow]
  have hj_int : 2 * (((j - 1).choose 2 : ℕ) : ℤ) = ((j : ℤ) - 1) * ((j : ℤ) - 2) := by
    have hcast := congrArg (Nat.cast (R := ℤ)) (two_mul_choose_two (j - 1))
    push_cast at hcast
    rw [show ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 by omega,
      show ((j - 1 - 1 : ℕ) : ℤ) = (j : ℤ) - 2 by omega] at hcast
    exact hcast
  have hk_int : 2 * ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    have hcast := congrArg (Nat.cast (R := ℤ)) (two_mul_choose_two k)
    push_cast at hcast
    rw [show ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 by omega] at hcast
    exact hcast
  have hnum : (j : ℤ) ^ 2 - 3 * (j : ℤ) + (k : ℤ) ^ 2 - (k : ℤ) =
      (((j - 1).choose 2 : ℕ) + (k.choose 2 : ℕ) - 1 : ℤ) * 2 := by
    linear_combination -hj_int - hk_int
  rw [hnum, Int.mul_ediv_cancel _ (by decide)]
  ring

private noncomputable def lhsSecond (K : Type*) [Field K] (n d : ℕ) : RatFunc K :=
  ∑ k ∈ Finset.range n,
    (RatFunc.X : RatFunc K) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + d) *
      QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (n - 1 - k) ^ 2

private noncomputable def rhsSecond (K : Type*) [Field K] (n d : ℕ) : RatFunc K :=
  ∑ k ∈ Finset.Icc (d + 1) n,
    ∑ j ∈ Finset.Icc (k + 1) (n + 1),
      (RatFunc.X : RatFunc K) ^ ((j - 1).choose 2 + k.choose 2 - d ^ 2) *
        ((1 + RatFunc.X ^ (j - 1)) / (1 + RatFunc.X ^ n)) *
        QAnalogue.qBinom RatFunc.X (2 * n) (n + 1 - j)

private noncomputable def rhsRecSecond (K : Type*) [Field K] (n d : ℕ) : RatFunc K :=
  (RatFunc.X : RatFunc K) ^ d * (1 - RatFunc.X ^ n) * (1 + RatFunc.X ^ (d + 1)) *
    QAnalogue.qPochhammer RatFunc.X RatFunc.X (2 * n - 1) /
    (QAnalogue.qPochhammer RatFunc.X RatFunc.X (n - d - 1) *
      QAnalogue.qPochhammer RatFunc.X RatFunc.X (n + d + 1))

private lemma lhsSecond_eq_zero_of_le {K : Type*} [Field K] {n d : ℕ} (hnd : n ≤ d) :
    lhsSecond K n d = 0 := by
  unfold lhsSecond
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [QAnalogue.qBinom_eq_zero_of_lt _ (by omega), mul_zero, zero_mul]

private lemma lhsSecond_pred {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    lhsSecond K n (n - 1) = (RatFunc.X : RatFunc K) ^ (n - 1) := by
  unfold lhsSecond
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m, Nat.add_sub_cancel, Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range m,
      (RatFunc.X : RatFunc K) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + m) *
        QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (m - k) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [QAnalogue.qBinom_eq_zero_of_lt _ (by omega), mul_zero, zero_mul]
  rw [hzero, zero_add, Nat.sub_self, QAnalogue.qPochhammer_zero, one_pow, mul_one, ← two_mul,
    QAnalogue.qBinom_self, mul_one]

private lemma lhsSecond_succ_top {K : Type*} [Field K] (n d : ℕ) :
    lhsSecond K (n + 1) d =
      (1 + (RatFunc.X : RatFunc K) ^ n) ^ 2 * lhsSecond K n d +
        RatFunc.X ^ n * QAnalogue.qBinom RatFunc.X (2 * n) (n + d) := by
  unfold lhsSecond
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, QAnalogue.qPochhammer_zero,
    one_pow, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [show n - k = (n - 1 - k) + 1 by omega, qPochhammer_neg_pow_succ,
    show k + 1 + (n - 1 - k) = n by omega]
  ring

private lemma rhsRecSecond_eq_mul_qBinom {K : Type*} [Field K] {N d : ℕ} (hN : 1 ≤ N)
    (hd : d < N) :
    rhsRecSecond K N d =
      (RatFunc.X : RatFunc K) ^ d * (1 - RatFunc.X ^ N) * (1 + RatFunc.X ^ (d + 1)) *
        ((1 - RatFunc.X ^ (N - d)) /
          ((1 - RatFunc.X ^ (2 * N)) * (1 - RatFunc.X ^ (N + d + 1)))) *
        QAnalogue.qBinom RatFunc.X (2 * N) (N + d) := by
  unfold rhsRecSecond
  rw [qBinom_X_eq_qPochhammer_div (by omega : N + d ≤ 2 * N)]
  have hs2 : 2 * N = (2 * N - 1) + 1 := by omega
  rw [show 2 * N - (N + d) = (N - d - 1) + 1 by omega, qPochhammer_self_succ _ (N - d - 1),
    show (N - d - 1) + 1 = N - d by omega, qPochhammer_self_succ _ (N + d)]
  conv_rhs => rw [hs2, qPochhammer_self_succ, ← hs2]
  have hp1 : QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X (N - d - 1) ≠ 0 :=
    qPochhammer_X_ne_zero _
  have hp2 : QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X (N + d) ≠ 0 :=
    qPochhammer_X_ne_zero _
  have hb1 : 1 - (RatFunc.X : RatFunc K) ^ (N - d) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have hb2 : 1 - (RatFunc.X : RatFunc K) ^ (N + d + 1) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have hb3 : 1 - (RatFunc.X : RatFunc K) ^ (2 * N) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  field_simp [hp1, hp2, hb1, hb2, hb3]

private lemma lhsSecond_rec_step_algebra {K : Type*} [Field K] {n d : ℕ} (hn : 1 ≤ n)
    (hd : d < n) :
    (1 + (RatFunc.X : RatFunc K) ^ n) ^ 2 * rhsRecSecond K n d +
        RatFunc.X ^ n * QAnalogue.qBinom RatFunc.X (2 * n) (n + d) -
        RatFunc.X ^ (d + n) * (1 + RatFunc.X ^ (d + 1)) *
          QAnalogue.qBinom RatFunc.X (2 * n) (n + d + 1) +
        RatFunc.X ^ (3 * d + 3 + n) * QAnalogue.qBinom RatFunc.X (2 * n) (n + d + 2) =
      rhsRecSecond K (n + 1) d := by
  rw [rhsRecSecond_eq_mul_qBinom hn hd,
    rhsRecSecond_eq_mul_qBinom (by omega : 1 ≤ n + 1) (by omega : d < n + 1)]
  have hstep1 := qBinom_X_step_right (K := K) (N := 2 * n) (by omega) (n + d)
  have hstep2 := qBinom_X_step_right (K := K) (N := 2 * n) (by omega) (n + d + 1)
  have htop1 := qBinom_X_succ_succ (K := K) (2 * n + 1) (n + d)
  have htop2 := qBinom_X_succ_top (K := K) (N := 2 * n) (m := n + d) (by omega)
  rw [show 2 * n - (n + d) = n - d by omega] at hstep1
  rw [show 2 * n - (n + d + 1) = n - 1 - d by omega] at hstep2
  rw [show 2 * n + 1 - (n + d) = n - d + 1 by omega] at htop2
  rw [hstep2, hstep1, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
    show n + 1 + d = n + d + 1 by omega, show n + 1 - d = n - d + 1 by omega, htop1, htop2]
  have hne_2n : 1 - (RatFunc.X : RatFunc K) ^ (2 * n) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have hne_2n2 : 1 - (RatFunc.X : RatFunc K) ^ (2 * n + 1 + 1) ≠ 0 :=
    one_sub_X_pow_ne_zero (by omega)
  have hne_nd1 : 1 - (RatFunc.X : RatFunc K) ^ (n + d + 1) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  have hne_nd2 : 1 - (RatFunc.X : RatFunc K) ^ (n + d + 1 + 1) ≠ 0 :=
    one_sub_X_pow_ne_zero (by omega)
  have hne_nmd1 : 1 - (RatFunc.X : RatFunc K) ^ (n - d + 1) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  set m := n - 1 - d
  field_simp [hne_2n, hne_2n2, hne_nd1, hne_nd2, hne_nmd1]
  set B := QAnalogue.qBinom (RatFunc.X : RatFunc K) (2 * n) (n + d)
  rw [show n - d = m + 1 by omega, show n = m + d + 1 by omega]
  simp only [mul_add, add_mul, pow_add, pow_mul]
  ring

private lemma rhsRecSecond_pred {K : Type*} [Field K] (m : ℕ) :
    rhsRecSecond K (m + 1) m = (RatFunc.X : RatFunc K) ^ m := by
  unfold rhsRecSecond
  rw [show m + 1 - m - 1 = 0 by omega, QAnalogue.qPochhammer_zero, one_mul,
    show m + 1 + m + 1 = (2 * (m + 1) - 1) + 1 by omega, qPochhammer_self_succ,
    show (2 * (m + 1) - 1) + 1 = 2 * (m + 1) by omega]
  have hp : QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X (2 * (m + 1) - 1) ≠ 0 :=
    qPochhammer_X_ne_zero _
  have hb : 1 - (RatFunc.X : RatFunc K) ^ (2 * (m + 1)) ≠ 0 := one_sub_X_pow_ne_zero (by omega)
  field_simp [hp, hb]
  rw [two_mul, pow_add]
  ring

private lemma lhsSecond_rec {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    ∀ {d : ℕ}, d < n →
      lhsSecond K n d -
          (RatFunc.X : RatFunc K) ^ d * (1 + RatFunc.X ^ (d + 1)) * lhsSecond K n (d + 1) +
          RatFunc.X ^ (3 * d + 3) * lhsSecond K n (d + 2) =
        rhsRecSecond K n d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  rw [Nat.add_comm 1 k]
  induction k with
  | zero =>
    intro d hd
    obtain rfl : d = 0 := by omega
    have hl0 : lhsSecond K 1 0 = 1 := by simpa using lhsSecond_pred (K := K) (n := 1) le_rfl
    rw [hl0, lhsSecond_eq_zero_of_le (by omega : 1 ≤ 1),
      lhsSecond_eq_zero_of_le (by omega : 1 ≤ 2), rhsRecSecond_pred 0]
    simp
  | succ m ih =>
    intro d hd
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hd) with rfl | hlt
    · have hl0 : lhsSecond K (m + 2) (m + 1) = (RatFunc.X : RatFunc K) ^ (m + 1) := by
        simpa using lhsSecond_pred (K := K) (n := m + 2) (by omega)
      rw [hl0, lhsSecond_eq_zero_of_le (by omega : m + 2 ≤ m + 1 + 1),
        lhsSecond_eq_zero_of_le (by omega : m + 2 ≤ m + 1 + 2), rhsRecSecond_pred (m + 1)]
      ring
    · rw [lhsSecond_succ_top (m + 1) d, lhsSecond_succ_top (m + 1) (d + 1),
        lhsSecond_succ_top (m + 1) (d + 2),
        show m + 1 + (d + 1) = m + 1 + d + 1 by omega,
        show m + 1 + (d + 2) = m + 1 + d + 2 by omega]
      have hih := ih hlt
      have halg := lhsSecond_rec_step_algebra (K := K) (n := m + 1) (by omega) hlt
      rw [pow_add (RatFunc.X : RatFunc K) d (m + 1),
        pow_add (RatFunc.X : RatFunc K) (3 * d + 3) (m + 1)] at halg
      linear_combination (1 + (RatFunc.X : RatFunc K) ^ (m + 1)) ^ 2 * hih + halg

private lemma rhsSecond_eq_zero_of_le {K : Type*} [Field K] {n d : ℕ} (hnd : n ≤ d) :
    rhsSecond K n d = 0 := by
  unfold rhsSecond
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private lemma rhsSecond_pred {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    rhsSecond K n (n - 1) = (RatFunc.X : RatFunc K) ^ (n - 1) := by
  unfold rhsSecond
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m, Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel, Nat.sub_self,
    QAnalogue.qBinom_zero_right, mul_one]
  have hexp : (m + 1).choose 2 + (m + 1).choose 2 - m ^ 2 = m := by
    have h := two_mul_choose_two (m + 1)
    rw [Nat.add_sub_cancel] at h
    have h2 : (m + 1) * m = m ^ 2 + m := by ring
    omega
  have hne : 1 + (RatFunc.X : RatFunc K) ^ (m + 1) ≠ 0 := one_add_X_pow_ne_zero (by omega)
  rw [hexp, div_self hne, mul_one]

private lemma rhsSecond_rec {K : Type*} [Field K] {n d : ℕ} (hd2 : d + 2 ≤ n) :
    rhsSecond K n d -
        (RatFunc.X : RatFunc K) ^ d * (1 + RatFunc.X ^ (d + 1)) * rhsSecond K n (d + 1) +
        RatFunc.X ^ (3 * d + 3) * rhsSecond K n (d + 2) =
      rhsRecSecond K n d := by
  set w : ℕ → RatFunc K := fun j ↦
    ((1 + (RatFunc.X : RatFunc K) ^ (j - 1)) / (1 + RatFunc.X ^ n)) *
      QAnalogue.qBinom RatFunc.X (2 * n) (n + 1 - j)
  set term : ℕ → ℕ → ℕ → RatFunc K := fun m k j ↦
    (RatFunc.X : RatFunc K) ^ ((j - 1).choose 2 + k.choose 2 - m ^ 2) * w j
  have hw_eq : ∀ m : ℕ, rhsSecond K n m =
      ∑ k ∈ Finset.Icc (m + 1) n, ∑ j ∈ Finset.Icc (k + 1) (n + 1), term m k j := by
    intro m; unfold rhsSecond
    exact Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun j _ ↦ by simp only [term, w, mul_assoc]
  have hsplit_factor :
      (RatFunc.X : RatFunc K) ^ d * (1 + RatFunc.X ^ (d + 1)) * rhsSecond K n (d + 1) =
        RatFunc.X ^ (2 * d + 1) * rhsSecond K n (d + 1) +
          RatFunc.X ^ d * rhsSecond K n (d + 1) := by
    rw [show (RatFunc.X : RatFunc K) ^ (2 * d + 1) = RatFunc.X ^ d * RatFunc.X ^ (d + 1) by
      rw [← pow_add, show d + (d + 1) = 2 * d + 1 by omega]]
    ring
  have hpart1 : rhsSecond K n d - (RatFunc.X : RatFunc K) ^ (2 * d + 1) * rhsSecond K n (d + 1) =
      ∑ j ∈ Finset.Icc (d + 2) (n + 1), term d (d + 1) j := by
    rw [hw_eq d, hw_eq (d + 1), sum_Icc_bot (by omega : d + 1 ≤ n), Finset.mul_sum]
    have hmatch : ∑ k ∈ Finset.Icc (d + 2) n, ∑ j ∈ Finset.Icc (k + 1) (n + 1), term d k j =
        ∑ k ∈ Finset.Icc (d + 2) n,
          (RatFunc.X : RatFunc K) ^ (2 * d + 1) *
            ∑ j ∈ Finset.Icc (k + 1) (n + 1), term (d + 1) k j := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj; simp only [term]
      have hle := (exponent_qb19_eq (d := d + 1) hk.1 hj.1).1
      have hsq : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
      rw [show (j - 1).choose 2 + k.choose 2 - d ^ 2 =
        (2 * d + 1) + ((j - 1).choose 2 + k.choose 2 - (d + 1) ^ 2) by omega, pow_add, mul_assoc]
    rw [← hmatch]; ring
  have hpart2 : (RatFunc.X : RatFunc K) ^ d * rhsSecond K n (d + 1) -
        RatFunc.X ^ (3 * d + 3) * rhsSecond K n (d + 2) =
      ∑ j ∈ Finset.Icc (d + 3) (n + 1), (RatFunc.X : RatFunc K) ^ d * term (d + 1) (d + 2) j := by
    rw [hw_eq (d + 1), hw_eq (d + 2), sum_Icc_bot hd2, mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    have hmatch :
        ∑ k ∈ Finset.Icc (d + 3) n,
            (RatFunc.X : RatFunc K) ^ d * ∑ j ∈ Finset.Icc (k + 1) (n + 1), term (d + 1) k j =
          ∑ k ∈ Finset.Icc (d + 3) n,
            (RatFunc.X : RatFunc K) ^ (3 * d + 3) *
              ∑ j ∈ Finset.Icc (k + 1) (n + 1), term (d + 2) k j := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj; simp only [term, ← mul_assoc, ← pow_add]
      have hle := (exponent_qb19_eq (d := d + 2) hk.1 hj.1).1
      have hsq1 : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
      have hsq2 : (d + 2) ^ 2 = d ^ 2 + 4 * d + 4 := by ring
      rw [show d + ((j - 1).choose 2 + k.choose 2 - (d + 1) ^ 2) =
        (3 * d + 3) + ((j - 1).choose 2 + k.choose 2 - (d + 2) ^ 2) by omega]
    rw [hmatch]; ring
  have hrearr :
      rhsSecond K n d -
          (RatFunc.X : RatFunc K) ^ d * (1 + RatFunc.X ^ (d + 1)) * rhsSecond K n (d + 1) +
          RatFunc.X ^ (3 * d + 3) * rhsSecond K n (d + 2) =
        (rhsSecond K n d - RatFunc.X ^ (2 * d + 1) * rhsSecond K n (d + 1)) -
          (RatFunc.X ^ d * rhsSecond K n (d + 1) -
            RatFunc.X ^ (3 * d + 3) * rhsSecond K n (d + 2)) := by
    rw [hsplit_factor]; ring
  rw [hrearr, hpart1, hpart2, sum_Icc_bot (by omega : d + 2 ≤ n + 1)]
  have htail_eq : ∑ j ∈ Finset.Icc (d + 3) (n + 1), term d (d + 1) j =
      ∑ j ∈ Finset.Icc (d + 3) (n + 1),
        (RatFunc.X : RatFunc K) ^ d * term (d + 1) (d + 2) j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj; simp only [term, ← mul_assoc, ← pow_add]
    have hch : (d + 2).choose 2 = (d + 1).choose 2 + (d + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hle := (exponent_qb19_eq (d := d + 1) (k := d + 2) (j := j) le_rfl hj.1).1
    have hsq1 : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
    rw [show (j - 1).choose 2 + (d + 1).choose 2 - d ^ 2 =
      d + ((j - 1).choose 2 + (d + 2).choose 2 - (d + 1) ^ 2) by omega]
  rw [htail_eq, add_sub_cancel_right]
  simp only [term, w]
  have hexp_d : (d + 2 - 1).choose 2 + (d + 1).choose 2 - d ^ 2 = d := by
    rw [show d + 2 - 1 = d + 1 by omega]
    have h := two_mul_choose_two (d + 1)
    rw [Nat.add_sub_cancel] at h
    have h2 : (d + 1) * d = d ^ 2 + d := by ring
    omega
  have hs4 : 2 * n = (2 * n - 1) + 1 := by omega
  rw [hexp_d, show d + 2 - 1 = d + 1 by omega, show n + 1 - (d + 2) = n - d - 1 by omega,
    qBinom_X_eq_qPochhammer_div (by omega : n - d - 1 ≤ 2 * n),
    show 2 * n - (n - d - 1) = n + d + 1 by omega]
  unfold rhsRecSecond
  conv_lhs => rw [hs4, qPochhammer_self_succ, ← hs4]
  have hp1 : QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X (n - d - 1) ≠ 0 :=
    qPochhammer_X_ne_zero _
  have hp2 : QAnalogue.qPochhammer (RatFunc.X : RatFunc K) RatFunc.X (n + d + 1) ≠ 0 :=
    qPochhammer_X_ne_zero _
  have hnen : 1 + (RatFunc.X : RatFunc K) ^ n ≠ 0 := one_add_X_pow_ne_zero (by omega)
  field_simp [hp1, hp2, hnen]
  rw [two_mul, pow_add]
  ring

private lemma lhsSecond_eq_rhsSecond_of_le {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    ∀ {d : ℕ}, d ≤ n → lhsSecond K n d = rhsSecond K n d := by
  suffices ∀ m : ℕ, ∀ d : ℕ, d ≤ n → n - d = m → lhsSecond K n d = rhsSecond K n d by
    intro d hd; exact this (n - d) d hd rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d hd hm
    rcases m with _ | _ | m'
    · obtain rfl : d = n := by omega
      rw [lhsSecond_eq_zero_of_le le_rfl, rhsSecond_eq_zero_of_le le_rfl]
    · obtain rfl : d = n - 1 := by omega
      rw [lhsSecond_pred hn, rhsSecond_pred hn]
    · have hih1 := ih (m' + 1) (by omega) (d + 1) (by omega) (by omega)
      have hih2 := ih m' (by omega) (d + 2) (by omega) (by omega)
      have hl := lhsSecond_rec (K := K) hn (d := d) (by omega)
      have hr := rhsSecond_rec (K := K) (n := n) (d := d) (by omega)
      rw [hih1, hih2] at hl
      linear_combination hl - hr

/-- Second exact central $q$-binomial identity: for $n \ge 1$ and $0 \le d < n$,
$$\sum_{k=0}^{n-1} q^k \binom{2k}{k+d}_q (-q^{k+1}; q)_{n-1-k}^2
  = \sum_{k=d+1}^{n} \sum_{j=k+1}^{n+1}
      q^{\binom{j-1}{2} + \binom{k}{2} - d^2}
      \frac{1 + q^{j-1}}{1 + q^n} \binom{2n}{n + 1 - j}_q$$
in `RatFunc K` with $q = X$ over any field `K`. -/
theorem theorem_1_1_second {K : Type*} [Field K] {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    ∑ k ∈ Finset.range n,
        (RatFunc.X : RatFunc K) ^ k * QAnalogue.qBinom RatFunc.X (2 * k) (k + d) *
          QAnalogue.qPochhammer (-(RatFunc.X ^ (k + 1))) RatFunc.X (n - 1 - k) ^ 2 =
      ∑ k ∈ Finset.Icc (d + 1) n,
        ∑ j ∈ Finset.Icc (k + 1) (n + 1),
          (RatFunc.X : RatFunc K) ^ ((j - 1).choose 2 + k.choose 2 - d ^ 2) *
            ((1 + RatFunc.X ^ (j - 1)) / (1 + RatFunc.X ^ n)) *
            QAnalogue.qBinom RatFunc.X (2 * n) (n + 1 - j) :=
  lhsSecond_eq_rhsSecond_of_le hn hd.le

end SecondIdentity

end Papers.arxiv_2110_10361
