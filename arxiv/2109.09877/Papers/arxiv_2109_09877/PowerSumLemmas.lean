module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guo-Shuai Mao, Zhi-Wei Sun, "Proof of a
   conjectural supercongruence modulo $p^5$", arXiv:2109.09877,
   https://arxiv.org/abs/2109.09877. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09877.AlternatingHarmonic
public import Papers.arxiv_2109_09877.BernoulliPowerSum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lehmer, Homogeneous, and Depth-Two Multiple Harmonic Congruences

This module establishes the prime-power congruences for reciprocal odd sums, homogeneous
alternating multiple harmonic sums, and depth-two alternating multiple harmonic sums over full and
half prime intervals required in Mao and Sun's proof of their modulo-$p^5$ supercongruence
(`arXiv:2109.09877`) under standard Lean axioms:

1. **Lehmer's harmonic and odd-reciprocal congruences modulo $p^2$**: relating
   $\sum_{k=1}^{(p-1)/2} \frac{1}{k}$, $-2 \sum_{k=1}^{(p-1)/2} \frac{1}{2k-1}$, and the rational
   Fermat quotient $q_p(2) = \frac{2^{p-1} - 1}{p}$ modulo $p^2$ for primes $p > 3$.
2. **Homogeneous multiple harmonic congruences $H(\{a\}^r; p - 1)$**: combining Newton's
   symmetric-sum recurrence with full-interval reciprocal power-sum congruences to evaluate
   $H(\{a\}^r; p - 1)$ modulo $p^3$ when $ar$ is odd and modulo $p^2$ when $ar$ is even, for
   $a, r \ge 1$ and primes $p > ar + 2$.
3. **Full-interval depth-two congruence $H(a, b; p - 1)$**: evaluating $H(a, b; p - 1)$ modulo $p$
   in terms of $\binom{a+b}{a} B_{p-a-b}$ for $a, b \ge 1$ and primes $p > a + b + 1$.
4. **Half-interval odd-weight depth-two congruence $H(a, b; (p - 1)/2)$**: combining prime-interval
   reflection $k \mapsto p - k$, even-weight half-interval vanishing modulo $p$, and the depth-two
   stuffle identity to evaluate $H(a, b; (p - 1)/2)$ modulo $p$ when $a + b$ is odd and
   $p > a + b$.

## Main declarations

* `Papers.arxiv_2109_09877.lehmer_harmonic_eq_neg_two_odd_sum`,
  `Papers.arxiv_2109_09877.lehmer_odd_sum_eq_fermatQuotient`,
  `Papers.arxiv_2109_09877.lehmer_congruence`
* `Papers.arxiv_2109_09877.altHarmonicSum_replicate_pred_prime_odd`,
  `Papers.arxiv_2109_09877.altHarmonicSum_replicate_pred_prime_even`,
  `Papers.arxiv_2109_09877.altHarmonicSum_replicate_pred_prime`
* `Papers.arxiv_2109_09877.altHarmonicSum_pair_pred_prime`,
  `Papers.arxiv_2109_09877.altHarmonicSum_pair_half_prime_odd`

## Source correspondence

* `main.tex`, Section 2:
  `lehmer_harmonic_eq_neg_two_odd_sum`, `lehmer_odd_sum_eq_fermatQuotient`, `lehmer_congruence`.
* `main.tex`, Section 2:
  `altHarmonicSum_replicate_pred_prime_odd`, `altHarmonicSum_replicate_pred_prime_even`,
  `altHarmonicSum_replicate_pred_prime`.
* `main.tex`, Section 2:
  `altHarmonicSum_pair_pred_prime`, `altHarmonicSum_pair_half_prime_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_09877

/-! ### Arithmetic, Modular Cancellation, and Interval-Reflection Helpers -/

private lemma five_le_of_prime_three_lt {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : 5 ≤ p := by
  have hp4 : p ≠ 4 := by
    rintro rfl
    exact absurd hp (by decide : ¬ Nat.Prime 4)
  omega

private lemma coprime_of_pos_lt_prime {p n : ℕ} (hp : p.Prime) (hn0 : 0 < n) (hnp : n < p) :
    n.Coprime p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn0 hnp)).symm

private lemma qModEq_of_mul_natCast_left {M d : ℕ} {x y : ℚ} (hd0 : d ≠ 0) (hdC : d.Coprime M)
    (h : Rat.QModEq M ((d : ℚ) * x) ((d : ℚ) * y)) :
    Rat.QModEq M x y := by
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hdInv : Rat.IsModIntegral M ((1 : ℚ) / (d : ℚ)) :=
    (Rat.isModIntegral_one M).div_natCast hd0 hdC
  exact (h.mul_left hdInv).congr (by field_simp [hdQ]) (by field_simp [hdQ])

private lemma qModEq_pow_add_mul_zero {p m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {x y : ℚ}
    (hx : Rat.QModEq (p ^ m) x 0) (hy : Rat.QModEq (p ^ n) y 0) :
    Rat.QModEq (p ^ (m + n)) (x * y) 0 := by
  have hxDen : x.den.Coprime (p ^ m) := by simpa only [sub_zero] using hx.1
  have hyDen : y.den.Coprime (p ^ n) := by simpa only [sub_zero] using hy.1
  have hxNum : ((p ^ m : ℕ) : ℤ) ∣ x.num := by simpa only [sub_zero] using hx.2
  have hyNum : ((p ^ n : ℕ) : ℤ) ∣ y.num := by simpa only [sub_zero] using hy.2
  have hxCopP : x.den.Coprime p := hxDen.coprime_dvd_right (dvd_pow_self p (by omega))
  have hyCopP : y.den.Coprime p := hyDen.coprime_dvd_right (dvd_pow_self p (by omega))
  have hDenCop : (x.den * y.den).Coprime (p ^ (m + n)) :=
    (hxCopP.mul_left hyCopP).pow_right (m + n)
  have hEq : x * y - 0 = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [sub_zero, ← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    ring
  have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div
    (mul_ne_zero x.den_ne_zero y.den_ne_zero) hDenCop hEq
  refine ⟨hPair.1, hPair.2 ?_⟩
  rw [pow_add, Nat.cast_mul]
  exact mul_dvd_mul hxNum hyNum

private lemma qModEq_prime_inv_natCast_sub_pow {p j : ℕ} (hp : p.Prime) (hj0 : 0 < j)
    (hjp : j < p) (m : ℕ) :
    Rat.QModEq p ((((p - j : ℕ) : ℚ) ^ m)⁻¹) ((-1 : ℚ) ^ m * (((j : ℚ) ^ m)⁻¹)) := by
  have hBase : Rat.QModEq p (((p - j : ℕ) : ℚ)⁻¹) (-((j : ℚ)⁻¹)) := by
    set D : ℕ := (p - j) * j
    have hD0 : D ≠ 0 := mul_ne_zero (by omega) (by omega)
    have hDC : D.Coprime p :=
      (coprime_of_pos_lt_prime hp (by omega) (by omega)).mul_left
        (coprime_of_pos_lt_prime hp hj0 hjp)
    have hDiff : (((p - j : ℕ) : ℚ)⁻¹) - (-((j : ℚ)⁻¹)) = ((p : ℤ) : ℚ) / (D : ℚ) := by
      have hpjQ : ((p - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hjQ : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum : ((p - j : ℕ) : ℚ) + (j : ℚ) = (p : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : j ≤ p)
      dsimp only [D]
      push_cast
      field_simp [hpjQ, hjQ]
      linear_combination hsum
    have hPair := Rat.isModIntegral_and_dvd_num_of_eq_div hD0 hDC hDiff
    exact ⟨hPair.1, hPair.2 (dvd_refl _)⟩
  have hIntL : Rat.IsModIntegral p (((p - j : ℕ) : ℚ)⁻¹) :=
    ((Rat.isModIntegral_one p).div_natCast (by omega)
      (coprime_of_pos_lt_prime hp (by omega) (by omega))).congr (one_div _)
  exact (hBase.pow hIntL m).congr (inv_pow _ m) (by rw [neg_eq_neg_one_mul, mul_pow, inv_pow])

private lemma altHarmonicSum_natCast_singleton {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    altHarmonicSum [(m : ℤ)] n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ) ^ m)⁻¹ := by
  rw [altHarmonicSum_singleton, Int.sign_eq_one_of_pos (Nat.cast_pos.mpr hm), Int.natAbs_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [one_div]

private lemma altHarmonicSum_natCast_pair {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    altHarmonicSum [(a : ℤ), (b : ℤ)] n =
      ∑ k₂ ∈ Finset.Icc 1 n,
        (∑ k₁ ∈ Finset.Icc 1 (k₂ - 1), ((k₁ : ℚ) ^ a)⁻¹) * ((k₂ : ℚ) ^ b)⁻¹ := by
  rw [altHarmonicSum_pair, Int.sign_eq_one_of_pos (Nat.cast_pos.mpr hb), Int.natAbs_natCast]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  rw [altHarmonicSum_natCast_singleton ha (k₂ - 1)]
  simp [one_div]

private lemma sum_Icc_one_div_eq_harmonic (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ)) = harmonic n := by
  have h := altHarmonicSum_singleton 1 n
  rw [altHarmonicSum_one_eq_harmonic] at h
  simpa using h.symm

private lemma Icc_eq_insert_right {a b : ℕ} (hab : a ≤ b) :
    Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma Icc_succ_right {a n : ℕ} (han : a ≤ n + 1) :
    Finset.Icc a (n + 1) = insert (n + 1) (Finset.Icc a n) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma sum_Icc_split {α : Type*} [AddCommMonoid α] {a m b : ℕ} (ham : a ≤ m + 1)
    (hmb : m ≤ b) (f : ℕ → α) :
    (∑ k ∈ Finset.Icc a b, f k) =
      (∑ k ∈ Finset.Icc a m, f k) + ∑ k ∈ Finset.Icc (m + 1) b, f k := by
  have hUnion : Finset.Icc a b = Finset.Icc a m ∪ Finset.Icc (m + 1) b := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hDisj : Disjoint (Finset.Icc a m) (Finset.Icc (m + 1) b) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_Icc] at hx₁ hx₂
    omega
  rw [hUnion, Finset.sum_union hDisj]

private lemma sum_Icc_reflect_sub {α : Type*} [AddCommMonoid α] {M a b : ℕ} (hbM : b < M)
    (f : ℕ → α) :
    (∑ k ∈ Finset.Icc a b, f k) = ∑ j ∈ Finset.Icc (M - b) (M - a), f (M - j) := by
  refine Finset.sum_bij (fun k _ ↦ M - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_)
    (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · have hkI := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have hk₁I := Finset.mem_Icc.mp hk₁
    have hk₂I := Finset.mem_Icc.mp hk₂
    omega
  · have hjI := Finset.mem_Icc.mp hj
    exact ⟨M - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · have hkI := Finset.mem_Icc.mp hk
    rw [show M - (M - k) = k by omega]

private lemma sum_Icc_triangle_swap {α : Type*} [CommRing α] (n : ℕ) (f g : ℕ → α) :
    (∑ j₂ ∈ Finset.Icc 1 n, (∑ j₁ ∈ Finset.Icc (j₂ + 1) n, f j₁) * g j₂) =
      ∑ j₁ ∈ Finset.Icc 1 n, (∑ j₂ ∈ Finset.Icc 1 (j₁ - 1), g j₂) * f j₁ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Icc_succ_right (by omega : 1 ≤ n + 1), Finset.sum_insert (by simp),
      Finset.Icc_eq_empty (by omega : ¬ n + 1 + 1 ≤ n + 1), Finset.sum_empty, zero_mul, zero_add]
    have hInner : ∀ j₂ ∈ Finset.Icc 1 n,
        (∑ j₁ ∈ Finset.Icc (j₂ + 1) (n + 1), f j₁) * g j₂ =
          g j₂ * f (n + 1) + (∑ j₁ ∈ Finset.Icc (j₂ + 1) n, f j₁) * g j₂ := by
      intro j₂ hj₂
      have hj₂I := Finset.mem_Icc.mp hj₂
      rw [Icc_succ_right (by omega : j₂ + 1 ≤ n + 1), Finset.sum_insert (by simp)]
      ring
    rw [Finset.sum_congr rfl hInner, Finset.sum_add_distrib, ← Finset.sum_mul, ih]
    conv_rhs =>
      rw [Finset.sum_insert (by simp), Nat.add_sub_cancel]

/-! ### Lehmer's Harmonic and Odd-Reciprocal Congruences Modulo $p^2$ -/

/-- For any prime $p > 3$, the half-interval harmonic sum $\sum_{k=1}^{(p-1)/2} \frac{1}{k}$ is
congruent modulo $p^2$ to $-2 \sum_{k=1}^{(p-1)/2} \frac{1}{2k - 1}$. -/
theorem lehmer_harmonic_eq_neg_two_odd_sum {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
      (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (k : ℚ))
      (-2 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := five_le_of_prime_three_lt hp hp3
  obtain ⟨n, hn⟩ := hp.odd_of_ne_two (by omega)
  have hHalf : (p - 1) / 2 = n := by omega
  have hTwoN : 2 * n = p - 1 := by omega
  rw [sum_Icc_one_div_eq_harmonic, sum_inv_two_mul_sub_one, hHalf, hTwoN]
  have hWol := NumberTheory.wolstenholme_harmonic_pred_prime_modEq_zero (p := p) hp5
  have hScaled := hWol.mul_left (Rat.isModIntegral_intCast (p ^ 2) (-2))
  exact ((Rat.QModEq.refl (p ^ 2) (harmonic n)).add hScaled.symm).congr (by ring) (by ring)

/-- For any prime $p > 3$, the scaled odd-denominator reciprocal sum
$-2 \sum_{k=1}^{(p-1)/2} \frac{1}{2k - 1}$ is congruent modulo $p^2$ to
$-2 q_p(2) + p\,q_p(2)^2$, where $q_p(2) = \frac{2^{p-1} - 1}{p}$. -/
theorem lehmer_odd_sum_eq_fermatQuotient {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
      (-2 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1))
      (-2 * NumberTheory.fermatQuotientRat p 2 +
        (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2) := by
  let : Fact p.Prime := ⟨hp⟩
  refine (lehmer_harmonic_eq_neg_two_odd_sum hp hp3).symm.trans ?_
  rw [sum_Icc_one_div_eq_harmonic]
  exact NumberTheory.harmonic_half_pred_prime_modEq_fermatQuotient (p := p) (by omega)

/-- Combined modulo-$p^2$ congruence of E. Lehmer for primes $p > 3$:
$$\sum_{k=1}^{(p-1)/2} \frac{1}{k}
  \equiv -2 \sum_{k=1}^{(p-1)/2} \frac{1}{2k - 1}
  \equiv -2 q_p(2) + p\,q_p(2)^2 \pmod{p^2}.$$ -/
theorem lehmer_congruence {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Rat.QModEq (p ^ 2)
        (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (k : ℚ))
        (-2 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1)) ∧
      Rat.QModEq (p ^ 2)
        (-2 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (1 : ℚ) / (2 * (k : ℚ) - 1))
        (-2 * NumberTheory.fermatQuotientRat p 2 +
          (p : ℚ) * NumberTheory.fermatQuotientRat p 2 ^ 2) :=
  ⟨lehmer_harmonic_eq_neg_two_odd_sum hp hp3, lehmer_odd_sum_eq_fermatQuotient hp hp3⟩

/-! ### Homogeneous Alternating Multiple Harmonic Congruences Modulo $p^2$ and $p^3$ -/

private lemma odd_of_odd_mul {a r : ℕ} (hOdd : Odd (a * r)) : Odd a ∧ Odd r := by
  refine ⟨?_, ?_⟩
  · rcases a.even_or_odd with haE | haO
    · exact False.elim ((Nat.not_even_iff_odd.mpr hOdd) (haE.mul_right r))
    · exact haO
  · rcases r.even_or_odd with hrE | hrO
    · exact False.elim ((Nat.not_even_iff_odd.mpr hOdd) (hrE.mul_left a))
    · exact hrO

private lemma qModEq_pow_two_altHarmonicSum_singleton_odd {m p : ℕ} (hm : 1 ≤ m) (hOdd : Odd m)
    (hp : p.Prime) (hp_gt : m + 2 < p) :
    Rat.QModEq (p ^ 2) (altHarmonicSum [(m : ℤ)] (p - 1)) 0 := by
  rw [altHarmonicSum_natCast_singleton hm]
  have hMod3 := (sum_inv_pow_pred_prime_odd hm hOdd hp hp_gt).of_dvd (d := p ^ 2) ⟨p, by ring⟩
  refine hMod3.trans ?_
  have hp2 : 2 < p := by omega
  have hDenCop : (2 * (m + 2)).Coprime p :=
    (coprime_of_pos_lt_prime hp (by decide : 0 < 2) hp2).mul_left
      (coprime_of_pos_lt_prime hp (by omega) (by omega))
  have hCofInt : Rat.IsModIntegral p
      (-(((m * (m + 1) : ℕ) : ℚ) / ((2 * (m + 2) : ℕ) : ℚ)) * bernoulli (p - m - 2)) :=
    (((Rat.isModIntegral_natCast p (m * (m + 1))).div_natCast (by omega) hDenCop).neg).mul
      (isModIntegral_bernoulli_of_lt hp (by omega))
  exact (Rat.qModEq_mul_prime_pow_zero hCofInt (le_refl 2)).congr (by ring) rfl

private lemma qModEq_prime_altHarmonicSum_singleton {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hp_gt : m + 2 < p) :
    Rat.QModEq p (altHarmonicSum [(m : ℤ)] (p - 1)) 0 := by
  rcases m.even_or_odd with hEven | hOdd
  · rw [altHarmonicSum_natCast_singleton hm]
    have hMod2 := (sum_inv_pow_pred_prime_even hm hEven hp hp_gt).of_dvd
      (dvd_pow_self p two_ne_zero)
    refine hMod2.trans ?_
    have hCofInt : Rat.IsModIntegral p
        (((m : ℚ) / ((m + 1 : ℕ) : ℚ)) * bernoulli (p - m - 1)) :=
      ((Rat.isModIntegral_natCast p m).div_natCast (by omega)
        (coprime_of_pos_lt_prime hp (by omega) (by omega))).mul
        (isModIntegral_bernoulli_of_lt hp (by omega))
    have hZero1 := Rat.qModEq_mul_prime_pow_zero (p := p) hCofInt (k := 1) (m := 1) (le_refl 1)
    rw [pow_one, pow_one] at hZero1
    exact hZero1.congr (by ring) rfl
  · exact (qModEq_pow_two_altHarmonicSum_singleton_odd hm hOdd hp hp_gt).of_dvd
      (dvd_pow_self p two_ne_zero)

private lemma qModEq_prime_altHarmonicSum_replicate {a d p : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hp : p.Prime) (hp_gt : a * d + 2 < p) :
    Rat.QModEq p (altHarmonicSum (List.replicate d (a : ℤ)) (p - 1)) 0 := by
  have hdp : d < p := by
    have had : d ≤ a * d := Nat.le_mul_of_pos_left d ha
    omega
  refine qModEq_of_mul_natCast_left (by omega : d ≠ 0)
    (coprime_of_pos_lt_prime hp (by omega) hdp) ?_
  rw [mul_zero, mul_altHarmonicSum_replicate_eq_sum ha hd (p - 1)]
  simpa only [Finset.sum_const_zero] using
    Rat.QModEq.sum (Finset.Icc 1 d) (g := fun _ ↦ (0 : ℚ)) fun j hj ↦ by
      have hjI := Finset.mem_Icc.mp hj
      have haj_le : a * j ≤ a * d := Nat.mul_le_mul_left a hjI.2
      have hLeftInt : Rat.IsModIntegral p
          ((-1 : ℚ) ^ (j - 1) * altHarmonicSum (List.replicate (d - j) (a : ℤ)) (p - 1)) :=
        ((Rat.isModIntegral_one p).neg.pow (j - 1)).mul
          (isModIntegral_altHarmonicSum_of_lt hp (by have := hp.pos; omega) _)
      have hRightZero := qModEq_prime_altHarmonicSum_singleton (m := a * j)
        (Nat.mul_pos ha hjI.1) hp (by omega)
      simpa only [mul_zero] using hRightZero.mul_left hLeftInt

private lemma qModEq_pow_two_altHarmonicSum_replicate_odd {a d p : ℕ} (ha : 1 ≤ a) (haOdd : Odd a)
    (hd : 1 ≤ d) (hdOdd : Odd d) (hp : p.Prime) (hp_gt : a * d + 2 < p) :
    Rat.QModEq (p ^ 2) (altHarmonicSum (List.replicate d (a : ℤ)) (p - 1)) 0 := by
  have hdp : d < p := by
    have had : d ≤ a * d := Nat.le_mul_of_pos_left d ha
    omega
  refine qModEq_of_mul_natCast_left (by omega : d ≠ 0)
    ((coprime_of_pos_lt_prime hp (by omega) hdp).pow_right 2) ?_
  rw [mul_zero, mul_altHarmonicSum_replicate_eq_sum ha hd (p - 1)]
  simpa only [Finset.sum_const_zero] using
    Rat.QModEq.sum (Finset.Icc 1 d) (g := fun _ ↦ (0 : ℚ)) fun j hj ↦ by
      have hjI := Finset.mem_Icc.mp hj
      have haj_le : a * j ≤ a * d := Nat.mul_le_mul_left a hjI.2
      have hSignInt : Rat.IsModIntegral (p ^ 2) ((-1 : ℚ) ^ (j - 1)) :=
        (Rat.isModIntegral_one (p ^ 2)).neg.pow (j - 1)
      rcases j.even_or_odd with hjEven | hjOdd
      · have hjNe : j ≠ d := by
          rintro rfl
          exact (Nat.not_even_iff_odd.mpr hdOdd) hjEven
        have hdj1 : 1 ≤ d - j := by omega
        have hadj_le : a * (d - j) ≤ a * d := Nat.mul_le_mul_left a (by omega)
        have hE1 : Rat.QModEq (p ^ 1)
            (altHarmonicSum (List.replicate (d - j) (a : ℤ)) (p - 1)) 0 := by
          rw [pow_one]
          exact qModEq_prime_altHarmonicSum_replicate ha hdj1 hp (by omega)
        have hP1 : Rat.QModEq (p ^ 1) (altHarmonicSum [((a * j : ℕ) : ℤ)] (p - 1)) 0 := by
          rw [pow_one]
          exact qModEq_prime_altHarmonicSum_singleton (Nat.mul_pos ha hjI.1) hp (by omega)
        have hProd := qModEq_pow_add_mul_zero (le_refl 1) (le_refl 1) hE1 hP1
        simpa only [mul_assoc, mul_zero] using hProd.mul_left hSignInt
      · have hRepInt : Rat.IsModIntegral (p ^ 2)
            (altHarmonicSum (List.replicate (d - j) (a : ℤ)) (p - 1)) :=
          isModIntegral_pow_altHarmonicSum_of_lt hp (by have := hp.pos; omega) 2 _
        have hOddAJ : Odd (a * j) := haOdd.mul hjOdd
        have hSing2 := qModEq_pow_two_altHarmonicSum_singleton_odd (Nat.mul_pos ha hjI.1)
          hOddAJ hp (by omega)
        simpa only [mul_zero] using hSing2.mul_left (hSignInt.mul hRepInt)

/-- Odd-weight homogeneous multiple harmonic congruence modulo $p^3$: for positive integers
$a, r \ge 1$ with $ar$ odd and any prime $p > ar + 2$,
$$H(\{a\}^r; p - 1) \equiv
  (-1)^r \frac{a(ar + 1)}{2(ar + 2)} p^2 B_{p - ar - 2} \pmod{p^3}.$$ -/
theorem altHarmonicSum_replicate_pred_prime_odd {a r p : ℕ} (ha : 1 ≤ a) (hr : 1 ≤ r)
    (hOdd : Odd (a * r)) (hp : p.Prime) (hp_gt : a * r + 2 < p) :
    Rat.QModEq (p ^ 3) (altHarmonicSum (List.replicate r (a : ℤ)) (p - 1))
      ((-1 : ℚ) ^ r * (((a * (a * r + 1) : ℕ) : ℚ) / ((2 * (a * r + 2) : ℕ) : ℚ)) *
        (p : ℚ) ^ 2 * bernoulli (p - a * r - 2)) := by
  obtain ⟨haOdd, hrOdd⟩ := odd_of_odd_mul hOdd
  have hrp : r < p := by
    have har : r ≤ a * r := Nat.le_mul_of_pos_left r ha
    omega
  refine qModEq_of_mul_natCast_left (by omega : r ≠ 0)
    ((coprime_of_pos_lt_prime hp (by omega) hrp).pow_right 3) ?_
  rw [mul_altHarmonicSum_replicate_eq_sum ha hr (p - 1), Icc_eq_insert_right hr,
    Finset.sum_insert (by simp; omega), Nat.sub_self, List.replicate_zero, altHarmonicSum_nil,
    mul_one]
  have hTailZero : Rat.QModEq (p ^ 3)
      (∑ j ∈ Finset.Icc 1 (r - 1),
        (-1 : ℚ) ^ (j - 1) * altHarmonicSum (List.replicate (r - j) (a : ℤ)) (p - 1) *
          altHarmonicSum [((a * j : ℕ) : ℤ)] (p - 1))
      0 := by
    simpa only [Finset.sum_const_zero] using
      Rat.QModEq.sum (Finset.Icc 1 (r - 1)) (g := fun _ ↦ (0 : ℚ)) fun j hj ↦ by
        have hjI := Finset.mem_Icc.mp hj
        have hrj1 : 1 ≤ r - j := by omega
        have haj_le : a * j ≤ a * r := Nat.mul_le_mul_left a (by omega)
        have harj_le : a * (r - j) ≤ a * r := Nat.mul_le_mul_left a (by omega)
        have hSignInt : Rat.IsModIntegral (p ^ 3) ((-1 : ℚ) ^ (j - 1)) :=
          (Rat.isModIntegral_one (p ^ 3)).neg.pow (j - 1)
        rcases j.even_or_odd with hjEven | hjOdd
        · have hrjOdd : Odd (r - j) := by
            obtain ⟨u, hu⟩ := hrOdd
            obtain ⟨v, hv⟩ := hjEven
            exact ⟨u - v, by omega⟩
          have hE2 := qModEq_pow_two_altHarmonicSum_replicate_odd ha haOdd hrj1 hrjOdd hp
            (by omega)
          have hP1 : Rat.QModEq (p ^ 1) (altHarmonicSum [((a * j : ℕ) : ℤ)] (p - 1)) 0 := by
            rw [pow_one]
            exact qModEq_prime_altHarmonicSum_singleton (Nat.mul_pos ha hjI.1) hp (by omega)
          have hProd := qModEq_pow_add_mul_zero (by decide : 1 ≤ 2) (le_refl 1) hE2 hP1
          simpa only [mul_assoc, mul_zero] using hProd.mul_left hSignInt
        · have hE1 : Rat.QModEq (p ^ 1)
              (altHarmonicSum (List.replicate (r - j) (a : ℤ)) (p - 1)) 0 := by
            rw [pow_one]
            exact qModEq_prime_altHarmonicSum_replicate ha hrj1 hp (by omega)
          have hP2 := qModEq_pow_two_altHarmonicSum_singleton_odd (Nat.mul_pos ha hjI.1)
            (haOdd.mul hjOdd) hp (by omega)
          have hProd := qModEq_pow_add_mul_zero (le_refl 1) (by decide : 1 ≤ 2) hE1 hP2
          simpa only [mul_assoc, mul_zero] using hProd.mul_left hSignInt
  have hTop : Rat.QModEq (p ^ 3)
      ((-1 : ℚ) ^ (r - 1) * altHarmonicSum [((a * r : ℕ) : ℤ)] (p - 1))
      ((r : ℚ) * ((-1 : ℚ) ^ r *
        (((a * (a * r + 1) : ℕ) : ℚ) / ((2 * (a * r + 2) : ℕ) : ℚ)) *
          (p : ℚ) ^ 2 * bernoulli (p - a * r - 2))) := by
    rw [altHarmonicSum_natCast_singleton (Nat.mul_pos ha hr)]
    have hSing := (sum_inv_pow_pred_prime_odd (Nat.mul_pos ha hr) hOdd hp hp_gt).mul_left
      ((Rat.isModIntegral_one (p ^ 3)).neg.pow (r - 1))
    refine hSing.congr rfl ?_
    have hPowR : (-1 : ℚ) ^ r = (-1 : ℚ) ^ (r - 1) * (-1 : ℚ) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    rw [hPowR]
    push_cast
    ring
  exact (hTop.add hTailZero).congr rfl (add_zero _)

/-- Even-weight homogeneous multiple harmonic congruence modulo $p^2$: for positive integers
$a, r \ge 1$ with $ar$ even and any prime $p > ar + 2$,
$$H(\{a\}^r; p - 1) \equiv
  (-1)^{r - 1} \frac{a}{ar + 1} p B_{p - ar - 1} \pmod{p^2}.$$ -/
theorem altHarmonicSum_replicate_pred_prime_even {a r p : ℕ} (ha : 1 ≤ a) (hr : 1 ≤ r)
    (hEven : Even (a * r)) (hp : p.Prime) (hp_gt : a * r + 2 < p) :
    Rat.QModEq (p ^ 2) (altHarmonicSum (List.replicate r (a : ℤ)) (p - 1))
      ((-1 : ℚ) ^ (r - 1) * ((a : ℚ) / ((a * r + 1 : ℕ) : ℚ)) *
        (p : ℚ) * bernoulli (p - a * r - 1)) := by
  have hrp : r < p := by
    have har : r ≤ a * r := Nat.le_mul_of_pos_left r ha
    omega
  refine qModEq_of_mul_natCast_left (by omega : r ≠ 0)
    ((coprime_of_pos_lt_prime hp (by omega) hrp).pow_right 2) ?_
  rw [mul_altHarmonicSum_replicate_eq_sum ha hr (p - 1), Icc_eq_insert_right hr,
    Finset.sum_insert (by simp; omega), Nat.sub_self, List.replicate_zero, altHarmonicSum_nil,
    mul_one]
  have hTailZero : Rat.QModEq (p ^ 2)
      (∑ j ∈ Finset.Icc 1 (r - 1),
        (-1 : ℚ) ^ (j - 1) * altHarmonicSum (List.replicate (r - j) (a : ℤ)) (p - 1) *
          altHarmonicSum [((a * j : ℕ) : ℤ)] (p - 1))
      0 := by
    simpa only [Finset.sum_const_zero] using
      Rat.QModEq.sum (Finset.Icc 1 (r - 1)) (g := fun _ ↦ (0 : ℚ)) fun j hj ↦ by
        have hjI := Finset.mem_Icc.mp hj
        have hrj1 : 1 ≤ r - j := by omega
        have haj_le : a * j ≤ a * r := Nat.mul_le_mul_left a (by omega)
        have harj_le : a * (r - j) ≤ a * r := Nat.mul_le_mul_left a (by omega)
        have hSignInt : Rat.IsModIntegral (p ^ 2) ((-1 : ℚ) ^ (j - 1)) :=
          (Rat.isModIntegral_one (p ^ 2)).neg.pow (j - 1)
        have hE1 : Rat.QModEq (p ^ 1)
            (altHarmonicSum (List.replicate (r - j) (a : ℤ)) (p - 1)) 0 := by
          rw [pow_one]
          exact qModEq_prime_altHarmonicSum_replicate ha hrj1 hp (by omega)
        have hP1 : Rat.QModEq (p ^ 1) (altHarmonicSum [((a * j : ℕ) : ℤ)] (p - 1)) 0 := by
          rw [pow_one]
          exact qModEq_prime_altHarmonicSum_singleton (Nat.mul_pos ha hjI.1) hp (by omega)
        have hProd := qModEq_pow_add_mul_zero (le_refl 1) (le_refl 1) hE1 hP1
        simpa only [mul_assoc, mul_zero] using hProd.mul_left hSignInt
  have hTop : Rat.QModEq (p ^ 2)
      ((-1 : ℚ) ^ (r - 1) * altHarmonicSum [((a * r : ℕ) : ℤ)] (p - 1))
      ((r : ℚ) * ((-1 : ℚ) ^ (r - 1) * ((a : ℚ) / ((a * r + 1 : ℕ) : ℚ)) *
        (p : ℚ) * bernoulli (p - a * r - 1))) := by
    rw [altHarmonicSum_natCast_singleton (Nat.mul_pos ha hr)]
    have hSing := (sum_inv_pow_pred_prime_even (Nat.mul_pos ha hr) hEven hp hp_gt).mul_left
      ((Rat.isModIntegral_one (p ^ 2)).neg.pow (r - 1))
    refine hSing.congr rfl ?_
    push_cast
    ring
  exact (hTop.add hTailZero).congr rfl (add_zero _)

/-- Combined odd- and even-weight congruences for the homogeneous alternating multiple harmonic sum
$H(\{a\}^r; p - 1)$ when $a, r \ge 1$ and $p > ar + 2$ is prime. -/
theorem altHarmonicSum_replicate_pred_prime {a r p : ℕ} (ha : 1 ≤ a) (hr : 1 ≤ r) (hp : p.Prime)
    (hp_gt : a * r + 2 < p) :
    (Odd (a * r) →
        Rat.QModEq (p ^ 3) (altHarmonicSum (List.replicate r (a : ℤ)) (p - 1))
          ((-1 : ℚ) ^ r * (((a * (a * r + 1) : ℕ) : ℚ) / ((2 * (a * r + 2) : ℕ) : ℚ)) *
            (p : ℚ) ^ 2 * bernoulli (p - a * r - 2))) ∧
      (Even (a * r) →
        Rat.QModEq (p ^ 2) (altHarmonicSum (List.replicate r (a : ℤ)) (p - 1))
          ((-1 : ℚ) ^ (r - 1) * ((a : ℚ) / ((a * r + 1 : ℕ) : ℚ)) *
            (p : ℚ) * bernoulli (p - a * r - 1))) :=
  ⟨fun hOdd ↦ altHarmonicSum_replicate_pred_prime_odd ha hr hOdd hp hp_gt,
   fun hEven ↦ altHarmonicSum_replicate_pred_prime_even ha hr hEven hp hp_gt⟩

/-! ### Full-Interval and Half-Interval Depth-Two Congruences Modulo $p$ -/

/-- Full-interval depth-two multiple harmonic congruence modulo $p$: for positive integers
$a, b \ge 1$ and any prime $p > a + b + 1$,
$$H(a, b; p - 1) \equiv \frac{(-1)^b}{a + b} \binom{a + b}{a} B_{p - a - b} \pmod{p}.$$ -/
theorem altHarmonicSum_pair_pred_prime {a b p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : p.Prime)
    (hp_gt : a + b + 1 < p) :
    Rat.QModEq p (altHarmonicSum [(a : ℤ), (b : ℤ)] (p - 1))
      (((-1 : ℚ) ^ b / ((a + b : ℕ) : ℚ)) * (((a + b).choose a : ℕ) : ℚ) *
        bernoulli (p - a - b)) := by
  rw [altHarmonicSum_natCast_pair ha hb (p - 1)]
  exact sum_inv_pow_pair_pred_prime ha hb hp hp_gt

private lemma altHarmonicSum_natCast_pair_two_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    altHarmonicSum [(a : ℤ), (b : ℤ)] (2 * n) =
      altHarmonicSum [(a : ℤ), (b : ℤ)] n +
        altHarmonicSum [(a : ℤ)] n *
          (∑ j₂ ∈ Finset.Icc 1 n, (((2 * n + 1 - j₂ : ℕ) : ℚ) ^ b)⁻¹) +
        ∑ j₁ ∈ Finset.Icc 1 n,
          (∑ j₂ ∈ Finset.Icc 1 (j₁ - 1), (((2 * n + 1 - j₂ : ℕ) : ℚ) ^ b)⁻¹) *
            (((2 * n + 1 - j₁ : ℕ) : ℚ) ^ a)⁻¹ := by
  rw [altHarmonicSum_natCast_pair ha hb (2 * n), altHarmonicSum_natCast_pair ha hb n,
    altHarmonicSum_natCast_singleton ha n,
    sum_Icc_split (by omega : 1 ≤ n + 1) (by omega : n ≤ 2 * n)]
  rw [add_assoc]
  congr 1
  rw [sum_Icc_reflect_sub (M := 2 * n + 1) (by omega : 2 * n < 2 * n + 1)]
  have hBounds : 2 * n + 1 - 2 * n = 1 ∧ 2 * n + 1 - (n + 1) = n := ⟨by omega, by omega⟩
  rw [hBounds.1, hBounds.2]
  have hInnerSplit : ∀ j₂ ∈ Finset.Icc 1 n,
      (∑ k₁ ∈ Finset.Icc 1 (2 * n + 1 - j₂ - 1), ((k₁ : ℚ) ^ a)⁻¹) *
          (((2 * n + 1 - j₂ : ℕ) : ℚ) ^ b)⁻¹ =
        (∑ k₁ ∈ Finset.Icc 1 n, ((k₁ : ℚ) ^ a)⁻¹) * (((2 * n + 1 - j₂ : ℕ) : ℚ) ^ b)⁻¹ +
          (∑ j₁ ∈ Finset.Icc (j₂ + 1) n, (((2 * n + 1 - j₁ : ℕ) : ℚ) ^ a)⁻¹) *
            (((2 * n + 1 - j₂ : ℕ) : ℚ) ^ b)⁻¹ := by
    intro j₂ hj₂
    have hj₂I := Finset.mem_Icc.mp hj₂
    rw [show 2 * n + 1 - j₂ - 1 = 2 * n - j₂ by omega,
      sum_Icc_split (by omega : 1 ≤ n + 1) (by omega : n ≤ 2 * n - j₂),
      sum_Icc_reflect_sub (M := 2 * n + 1) (by omega : 2 * n - j₂ < 2 * n + 1),
      show 2 * n + 1 - (2 * n - j₂) = j₂ + 1 by omega,
      show 2 * n + 1 - (n + 1) = n by omega, add_mul]
  rw [Finset.sum_congr rfl hInnerSplit, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_Icc_triangle_swap]

private lemma qModEq_prime_altHarmonicSum_pair_pred_prime_decomp {a b p : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hp : p.Prime) (hp2 : 2 < p) :
    Rat.QModEq p (altHarmonicSum [(a : ℤ), (b : ℤ)] (p - 1))
      (altHarmonicSum [(a : ℤ), (b : ℤ)] ((p - 1) / 2) +
        (-1 : ℚ) ^ b * altHarmonicSum [(a : ℤ)] ((p - 1) / 2) *
          altHarmonicSum [(b : ℤ)] ((p - 1) / 2) +
        (-1 : ℚ) ^ (a + b) * altHarmonicSum [(b : ℤ), (a : ℤ)] ((p - 1) / 2)) := by
  obtain ⟨n, hn⟩ := hp.odd_of_ne_two (by omega)
  have hHalf : (p - 1) / 2 = n := by omega
  have hPred : p - 1 = 2 * n := by omega
  have hP : 2 * n + 1 = p := by omega
  rw [hHalf, hPred, altHarmonicSum_natCast_pair_two_mul ha hb n, hP]
  have hMid : Rat.QModEq p
      (altHarmonicSum [(a : ℤ)] n * ∑ j₂ ∈ Finset.Icc 1 n, (((p - j₂ : ℕ) : ℚ) ^ b)⁻¹)
      ((-1 : ℚ) ^ b * altHarmonicSum [(a : ℤ)] n * altHarmonicSum [(b : ℤ)] n) := by
    have hSumB : Rat.QModEq p
        (∑ j₂ ∈ Finset.Icc 1 n, (((p - j₂ : ℕ) : ℚ) ^ b)⁻¹)
        ((-1 : ℚ) ^ b * altHarmonicSum [(b : ℤ)] n) := by
      rw [altHarmonicSum_natCast_singleton hb n, Finset.mul_sum]
      exact Rat.QModEq.sum (Finset.Icc 1 n) fun j₂ hj₂ ↦
        qModEq_prime_inv_natCast_sub_pow hp (Finset.mem_Icc.mp hj₂).1
          (by have := (Finset.mem_Icc.mp hj₂).2; omega) b
    exact (hSumB.mul_left (isModIntegral_altHarmonicSum_of_lt hp (by omega) [(a : ℤ)])).congr
      rfl (by ring)
  have hLast : Rat.QModEq p
      (∑ j₁ ∈ Finset.Icc 1 n,
        (∑ j₂ ∈ Finset.Icc 1 (j₁ - 1), (((p - j₂ : ℕ) : ℚ) ^ b)⁻¹) *
          (((p - j₁ : ℕ) : ℚ) ^ a)⁻¹)
      ((-1 : ℚ) ^ (a + b) * altHarmonicSum [(b : ℤ), (a : ℤ)] n) := by
    rw [altHarmonicSum_natCast_pair hb ha n, Finset.mul_sum]
    refine Rat.QModEq.sum (Finset.Icc 1 n) fun j₁ hj₁ ↦ ?_
    have hj₁I := Finset.mem_Icc.mp hj₁
    have hInner : Rat.QModEq p
        (∑ j₂ ∈ Finset.Icc 1 (j₁ - 1), (((p - j₂ : ℕ) : ℚ) ^ b)⁻¹)
        ((-1 : ℚ) ^ b * ∑ j₂ ∈ Finset.Icc 1 (j₁ - 1), ((j₂ : ℚ) ^ b)⁻¹) := by
      rw [Finset.mul_sum]
      exact Rat.QModEq.sum (Finset.Icc 1 (j₁ - 1)) fun j₂ hj₂ ↦
        qModEq_prime_inv_natCast_sub_pow hp (Finset.mem_Icc.mp hj₂).1
          (by have := (Finset.mem_Icc.mp hj₂).2; omega) b
    have hOuter := qModEq_prime_inv_natCast_sub_pow hp hj₁I.1 (by omega) a
    have hIntInnerR : Rat.IsModIntegral p
        ((-1 : ℚ) ^ b * ∑ j₂ ∈ Finset.Icc 1 (j₁ - 1), ((j₂ : ℚ) ^ b)⁻¹) := by
      refine ((Rat.isModIntegral_one p).neg.pow b).mul
        (Rat.isModIntegral_sum _ _ fun j₂ hj₂ ↦ ?_)
      have hj₂I := Finset.mem_Icc.mp hj₂
      exact ((Rat.isModIntegral_one p).div_natCast (pow_ne_zero b (by omega))
        ((coprime_of_pos_lt_prime hp hj₂I.1 (by omega)).pow_left b)).congr
          (by push_cast; exact one_div _)
    have hIntOuterR : Rat.IsModIntegral p ((-1 : ℚ) ^ a * (((j₁ : ℚ) ^ a)⁻¹)) :=
      ((Rat.isModIntegral_one p).neg.pow a).mul
        (((Rat.isModIntegral_one p).div_natCast (pow_ne_zero a (by omega))
          ((coprime_of_pos_lt_prime hp hj₁I.1 (by omega)).pow_left a)).congr
            (by push_cast; exact one_div _))
    exact (Rat.QModEq.mul (hInner.isModIntegral_left hIntInnerR) hIntOuterR hInner hOuter).congr
      rfl (by rw [pow_add]; ring)
  exact ((Rat.QModEq.refl p (altHarmonicSum [(a : ℤ), (b : ℤ)] n)).add hMid).add hLast

private lemma qModEq_prime_altHarmonicSum_half_prime_even {c p : ℕ} (hc : 1 ≤ c) (hEven : Even c)
    (hp : p.Prime) (hp_gt : c + 2 < p) :
    Rat.QModEq p (altHarmonicSum [(c : ℤ)] ((p - 1) / 2)) 0 := by
  rw [altHarmonicSum_natCast_singleton hc]
  have hMod2 := (sum_inv_pow_half_prime_even hc hEven hp hp_gt).of_dvd
    (dvd_pow_self p two_ne_zero)
  refine hMod2.trans ?_
  have hp2 : 2 < p := by omega
  have hDenCop : (2 * (c + 1)).Coprime p :=
    (coprime_of_pos_lt_prime hp (by decide : 0 < 2) hp2).mul_left
      (coprime_of_pos_lt_prime hp (by omega) (by omega))
  have hNumInt : Rat.IsModIntegral p ((c : ℚ) * ((2 : ℚ) ^ (c + 1) - 1)) :=
    (Rat.isModIntegral_natCast p c).mul
      (((Rat.isModIntegral_natCast p 2).pow (c + 1)).sub (Rat.isModIntegral_one p))
  have hCofInt : Rat.IsModIntegral p
      ((((c : ℚ) * ((2 : ℚ) ^ (c + 1) - 1)) / (2 * ((c + 1 : ℕ) : ℚ))) *
        bernoulli (p - c - 1)) :=
    (hNumInt.div_natCast (by omega) hDenCop).congr
      (by push_cast; rfl) |>.mul (isModIntegral_bernoulli_of_lt hp (by omega))
  have hZero1 := Rat.qModEq_mul_prime_pow_zero (p := p) hCofInt (k := 1) (m := 1) (le_refl 1)
  rw [pow_one, pow_one] at hZero1
  exact hZero1.congr (by ring) rfl

private lemma altHarmonicSum_natCast_stuffle {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    altHarmonicSum [(a : ℤ), (b : ℤ)] n + altHarmonicSum [(b : ℤ), (a : ℤ)] n =
      altHarmonicSum [(a : ℤ)] n * altHarmonicSum [(b : ℤ)] n -
        altHarmonicSum [((a + b : ℕ) : ℤ)] n := by
  have ha0 : (a : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hStuf := altHarmonicSum_singleton_mul_singleton ha0 hb0 n
  rw [Int.sign_eq_one_of_pos (Nat.cast_pos.mpr ha),
    Int.sign_eq_one_of_pos (Nat.cast_pos.mpr hb),
    Int.natAbs_natCast, Int.natAbs_natCast, one_mul, one_mul] at hStuf
  linarith

/-- Half-interval odd-weight depth-two multiple harmonic congruence modulo $p$: for positive
integers $a, b \ge 1$ with $a + b$ odd and any prime $p > a + b$,
$$H\!\left(a, b; \frac{p - 1}{2}\right) \equiv
  \frac{B_{p - a - b}}{2(a + b)}
    \left((-1)^b \binom{a + b}{a} + 2^{a + b} - 2\right) \pmod{p}.$$ -/
theorem altHarmonicSum_pair_half_prime_odd {a b p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hOdd : Odd (a + b)) (hp : p.Prime) (hp_gt : a + b < p) :
    Rat.QModEq p (altHarmonicSum [(a : ℤ), (b : ℤ)] ((p - 1) / 2))
      ((bernoulli (p - a - b) / (2 * ((a + b : ℕ) : ℚ))) *
        ((-1 : ℚ) ^ b * (((a + b).choose a : ℕ) : ℚ) + (2 : ℚ) ^ (a + b) - 2)) := by
  obtain ⟨t, ht⟩ := hOdd
  have hab3 : 3 ≤ a + b := by omega
  have hp3 : 3 < p := by omega
  obtain ⟨s, hs⟩ := hp.odd_of_ne_two (by omega)
  have hp_gt1 : a + b + 1 < p := by omega
  set n := (p - 1) / 2
  have hnLt : n < p := by omega
  have hProdZero : Rat.QModEq p
      (altHarmonicSum [(a : ℤ)] n * altHarmonicSum [(b : ℤ)] n) 0 := by
    rcases a.even_or_odd with haEven | haOdd
    · have haZero := qModEq_prime_altHarmonicSum_half_prime_even ha haEven hp (by omega)
      simpa only [zero_mul] using
        haZero.mul_right (isModIntegral_altHarmonicSum_of_lt hp hnLt [(b : ℤ)])
    · have hbEven : Even b := by
        obtain ⟨u, hu⟩ := haOdd
        exact ⟨t - u, by omega⟩
      have hbZero := qModEq_prime_altHarmonicSum_half_prime_even hb hbEven hp (by omega)
      simpa only [mul_zero] using
        hbZero.mul_left (isModIntegral_altHarmonicSum_of_lt hp hnLt [(a : ℤ)])
  have hPowNeg : (-1 : ℚ) ^ (a + b) = -1 := by
    rw [ht, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  have hDecomp := qModEq_prime_altHarmonicSum_pair_pred_prime_decomp ha hb hp (by omega)
  rw [show (p - 1) / 2 = n from rfl, hPowNeg] at hDecomp
  have hMidZero : Rat.QModEq p
      ((-1 : ℚ) ^ b * altHarmonicSum [(a : ℤ)] n * altHarmonicSum [(b : ℤ)] n) 0 := by
    simpa only [mul_assoc, mul_zero] using
      hProdZero.mul_left ((Rat.isModIntegral_one p).neg.pow b)
  have hDiff : Rat.QModEq p
      (altHarmonicSum [(a : ℤ), (b : ℤ)] n - altHarmonicSum [(b : ℤ), (a : ℤ)] n)
      (altHarmonicSum [(a : ℤ), (b : ℤ)] (p - 1)) := by
    have hRhsSimp : Rat.QModEq p
        (altHarmonicSum [(a : ℤ), (b : ℤ)] n +
          (-1 : ℚ) ^ b * altHarmonicSum [(a : ℤ)] n * altHarmonicSum [(b : ℤ)] n +
          (-1 : ℚ) * altHarmonicSum [(b : ℤ), (a : ℤ)] n)
        (altHarmonicSum [(a : ℤ), (b : ℤ)] n - altHarmonicSum [(b : ℤ), (a : ℤ)] n) :=
      (((Rat.QModEq.refl p (altHarmonicSum [(a : ℤ), (b : ℤ)] n)).add hMidZero).add
        (Rat.QModEq.refl p ((-1 : ℚ) * altHarmonicSum [(b : ℤ), (a : ℤ)] n))).congr
        rfl (by ring)
    exact (hDecomp.trans hRhsSimp).symm
  have hSum : Rat.QModEq p
      (altHarmonicSum [(a : ℤ), (b : ℤ)] n + altHarmonicSum [(b : ℤ), (a : ℤ)] n)
      (-altHarmonicSum [((a + b : ℕ) : ℤ)] n) := by
    rw [altHarmonicSum_natCast_stuffle ha hb n]
    exact (hProdZero.sub (Rat.QModEq.refl p (altHarmonicSum [((a + b : ℕ) : ℤ)] n))).congr
      rfl (zero_sub _)
  have hTwoMul : Rat.QModEq p
      ((2 : ℚ) * altHarmonicSum [(a : ℤ), (b : ℤ)] n)
      (altHarmonicSum [(a : ℤ), (b : ℤ)] (p - 1) - altHarmonicSum [((a + b : ℕ) : ℤ)] n) :=
    (hDiff.add hSum).congr (by ring) (by ring)
  have hFull := altHarmonicSum_pair_pred_prime ha hb hp hp_gt1
  have hHalfOdd : Rat.QModEq p
      (altHarmonicSum [((a + b : ℕ) : ℤ)] n)
      (-(((2 : ℚ) ^ (a + b) - 2) / ((a + b : ℕ) : ℚ)) * bernoulli (p - a - b)) := by
    rw [show n = (p - 1) / 2 from rfl, altHarmonicSum_natCast_singleton (by omega : 1 ≤ a + b),
      show p - a - b = p - (a + b) by omega]
    exact sum_inv_pow_half_prime_odd (a := a + b) (by omega) ⟨t, ht⟩ hp hp_gt1
  refine qModEq_of_mul_natCast_left two_ne_zero
    (coprime_of_pos_lt_prime hp (by decide : 0 < 2) (by omega)) ?_
  refine (hTwoMul.congr (by push_cast; rfl) rfl).trans ?_
  refine (hFull.sub hHalfOdd).congr rfl ?_
  have habQ : ((a + b : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [habQ]
  ring

end Papers.arxiv_2109_09877
