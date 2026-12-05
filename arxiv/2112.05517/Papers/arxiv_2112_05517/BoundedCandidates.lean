module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nart Shalqini, "N-sociable Heronian
   Triangles", arXiv:2112.05517 (v1), https://arxiv.org/abs/2112.05517. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05517.Defs

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Classification of $N$-Sociable Heronian Triangles with Perimeter Exceeding Area

This module proves **Theorem 2 (`\label{thm2}`, `thepaper.tex:110-138`)** of Nart Shalqini,
*$N$-sociable Heronian Triangles* (`arXiv:2112.05517v1`, Pi Mu Epsilon Journal, Vol. 15, No. 5,
pp. 303–309, 2021):

* **Exponential Diophantine lemmas (`\cite{gersonides}`)**: elementary modular-arithmetic proofs
  that $2^u + 1 = c^2$ ($u \ge 1$) has the unique solution $(u, c) = (3, 3)$, $2^u - 3^v = 1$ has
  no solutions for $u \ge 1, v \ge 2$, and $3^v - 2^u = 1$ ($u \ge 1, v \ge 2$) has the unique
  solution $(u, v) = (3, 2)$.
* **Theorem 2**: `candidate_triangles_of_area_lt_perimeter` proves that any
  Heronian triangle $H$ belonging to an $n$-sociable Heronian cycle and satisfying $A(H) < p(H)$
  must be congruent to one of the four triangles $(3, 4, 5)$, $(5, 5, 8)$, $(3, 25, 26)$, or
  $(3, 865, 866)$.

## Main declarations

* `Papers.arxiv_2112_05517.two_pow_add_one_eq_sq_iff`: classification of $2^a + 1 = c^2$
  for $a \ge 1$.
* `Papers.arxiv_2112_05517.two_pow_sub_three_pow_ne_one`,
  `Papers.arxiv_2112_05517.three_pow_sub_two_pow_eq_one_iff`: Gersonides' classification of
  $|2^u - 3^v| = 1$ for $u \ge 1, v \ge 2$.
* `Papers.arxiv_2112_05517.candidate_triangles_of_area_lt_perimeter`: Theorem 2.

## Source correspondence

* `thepaper.tex:110-138` (`\label{thm2}`, Theorem 2):
  `candidate_triangles_of_area_lt_perimeter`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_05517

open EuclideanGeometry

/-! ### Elementary Diophantine helpers -/

private theorem not_isSquare_of_lt {n k : ℕ} (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2)
    (A : ℕ) : n ≠ A ^ 2 := by
  rintro rfl
  have hkA : k < A := by
    by_contra h
    have : A ≤ k := by omega
    nlinarith
  have hAk : A < k + 1 := by
    by_contra h
    have : k + 1 ≤ A := by omega
    nlinarith
  omega

private theorem eq_two_pow_of_dvd_two_pow {z M : ℕ} (hdvd : z ∣ 2 ^ M) :
    ∃ a : ℕ, z = 2 ^ a := by
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  exact ⟨a, ha⟩

private theorem eq_two_pow_mul_prime_pow_of_dvd {z M K p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : z ∣ 2 ^ M * p ^ K) : ∃ a b : ℕ, z = 2 ^ a * p ^ b := by
  have hcop : Nat.Coprime (2 ^ M) (p ^ K) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).pow M K
  have hcop_gcd : Nat.Coprime (Nat.gcd z (2 ^ M)) (Nat.gcd z (p ^ K)) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right z _)).coprime_dvd_right (Nat.gcd_dvd_right z _)
  have hz_eq : z = Nat.gcd z (2 ^ M) * Nat.gcd z (p ^ K) := by
    have h2 : Nat.gcd z (2 ^ M) * Nat.gcd z (p ^ K) ∣ z :=
      hcop_gcd.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left z _) (Nat.gcd_dvd_left z _)
    have h3 : z ∣ Nat.gcd z (2 ^ M) * Nat.gcd z (p ^ K) := by
      have h4 := Nat.gcd_mul_right_dvd_mul_gcd z (2 ^ M) (p ^ K)
      rwa [Nat.gcd_eq_left hdvd] at h4
    exact Nat.dvd_antisymm h3 h2
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right z (2 ^ M))
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right z (p ^ K))
  exact ⟨a, b, by rw [hz_eq, ha, hb]⟩

private theorem even_and_isSquare_of_two_pow_mul_eq_sq {u m A : ℕ} (hm : m % 2 = 1)
    (heq : 2 ^ u * m = A ^ 2) : Even u ∧ ∃ c : ℕ, m = c ^ 2 := by
  have hm_ne : m ≠ 0 := by omega
  have hA_ne : A ≠ 0 := by
    rintro rfl
    have : 0 < 2 ^ u * m := Nat.mul_pos (Nat.two_pow_pos u) (by omega)
    omega
  have hfac := congrArg (fun n ↦ n.factorization 2) heq
  rw [Nat.factorization_mul (Nat.two_pow_pos u).ne' hm_ne, Nat.prime_two.factorization_pow,
    Nat.factorization_pow] at hfac
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at hfac
  have hm2 : m.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h ↦ by omega)
  rw [hm2, add_zero] at hfac
  refine ⟨⟨A.factorization 2, by linarith [hfac]⟩, ?_⟩
  have hdvdA : 2 ^ A.factorization 2 ∣ A := by
    rw [← Nat.factorization_le_iff_dvd (Nat.two_pow_pos _).ne' hA_ne]
    intro p
    rw [Nat.prime_two.factorization_pow]
    by_cases hp : p = 2
    · subst p; simp
    · simp [hp]
  obtain ⟨c, hcA⟩ := hdvdA
  refine ⟨c, ?_⟩
  have h1 : 2 ^ u * m = 2 ^ u * c ^ 2 := by
    calc
      2 ^ u * m = (2 ^ A.factorization 2 * c) ^ 2 := by rw [← hcA]; exact heq
      _ = (2 ^ A.factorization 2) ^ 2 * c ^ 2 := by ring
      _ = 2 ^ (2 * A.factorization 2) * c ^ 2 := by rw [mul_comm 2 _, pow_mul]
      _ = 2 ^ u * c ^ 2 := by rw [← hfac]
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos u) h1

private theorem even_and_isSquare_of_two_three_pow_mul_eq_sq {u v m A : ℕ}
    (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (heq : 2 ^ u * 3 ^ v * m = A ^ 2) :
    Even u ∧ Even v ∧ ∃ c : ℕ, m = c ^ 2 := by
  have hm_ne : m ≠ 0 := by omega
  have h3_ne : 3 ^ v ≠ 0 := pow_ne_zero v (by decide)
  have hA_ne : A ≠ 0 := by
    rintro rfl
    have : 0 < 2 ^ u * 3 ^ v * m :=
      Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos u) (Nat.pos_of_ne_zero h3_ne)) (by omega)
    omega
  have hfac2 := congrArg (fun n ↦ n.factorization 2) heq
  rw [Nat.factorization_mul (mul_ne_zero (Nat.two_pow_pos u).ne' h3_ne) hm_ne,
    Nat.factorization_mul (Nat.two_pow_pos u).ne' h3_ne,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    Nat.factorization_pow] at hfac2
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (2 : ℕ) ≠ 3), add_zero] at hfac2
  have hm_f2 : m.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h ↦ by omega)
  rw [hm_f2, add_zero] at hfac2
  have hfac3 := congrArg (fun n ↦ n.factorization 3) heq
  rw [Nat.factorization_mul (mul_ne_zero (Nat.two_pow_pos u).ne' h3_ne) hm_ne,
    Nat.factorization_mul (Nat.two_pow_pos u).ne' h3_ne,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow,
    Nat.factorization_pow] at hfac3
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 2), zero_add] at hfac3
  have hm_f3 : m.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h ↦ by omega)
  rw [hm_f3, add_zero] at hfac3
  refine ⟨⟨A.factorization 2, by linarith [hfac2]⟩, ⟨A.factorization 3, by linarith [hfac3]⟩, ?_⟩
  have hdvdA : 2 ^ A.factorization 2 * 3 ^ A.factorization 3 ∣ A := by
    rw [← Nat.factorization_le_iff_dvd
      (mul_ne_zero (Nat.two_pow_pos _).ne' (pow_ne_zero _ (by decide))) hA_ne]
    intro p
    rw [Nat.factorization_mul (Nat.two_pow_pos _).ne' (pow_ne_zero _ (by decide)),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    simp only [Finsupp.add_apply]
    by_cases hp2 : p = 2
    · subst p; simp
    · by_cases hp3 : p = 3
      · subst p; simp
      · simp [hp2, hp3]
  obtain ⟨c, hcA⟩ := hdvdA
  refine ⟨c, ?_⟩
  have h1 : 2 ^ u * 3 ^ v * m = 2 ^ u * 3 ^ v * c ^ 2 := by
    calc
      2 ^ u * 3 ^ v * m = (2 ^ A.factorization 2 * 3 ^ A.factorization 3 * c) ^ 2 := by
          rw [← hcA]; exact heq
      _ = (2 ^ A.factorization 2) ^ 2 * (3 ^ A.factorization 3) ^ 2 * c ^ 2 := by ring
      _ = 2 ^ (2 * A.factorization 2) * 3 ^ (2 * A.factorization 3) * c ^ 2 := by
          rw [mul_comm 2 _, mul_comm 2 _, pow_mul, pow_mul]
      _ = 2 ^ u * 3 ^ v * c ^ 2 := by rw [← hfac2, ← hfac3]
  exact Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.two_pow_pos u) (Nat.pos_of_ne_zero h3_ne)) h1

private theorem two_pow_sub_two_pow_eq_two_iff {i j : ℕ} (h : 2 ^ j - 2 ^ i = 2) :
    i = 1 ∧ j = 2 := by
  have hij : i < j := by
    by_contra hle
    have : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hi_ne0 : i ≠ 0 := by
    rintro rfl
    have hpow : 2 ^ j = 3 := by omega
    have h2 : 2 ^ j % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    omega
  have hi_le1 : i ≤ 1 := by
    by_contra hi2
    have h4i : 4 ∣ 2 ^ i := by
      have : 2 ^ 2 ∣ 2 ^ i := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    have h4j : 4 ∣ 2 ^ j := by
      have : 2 ^ 2 ∣ 2 ^ j := Nat.pow_dvd_pow 2 (by omega)
      simpa using this
    have hsub : (2 ^ j - 2 ^ i) % 4 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h4j h4i)
    rw [h] at hsub
    simp at hsub
  have hi1 : i = 1 := by omega
  subst hi1
  have hj2 : 2 ^ j = 2 ^ 2 := by omega
  exact ⟨rfl, Nat.pow_right_injective (by decide : 1 < 2) hj2⟩

private theorem three_pow_sub_three_pow_ne_two {i j : ℕ} (hi : 1 ≤ i) : 3 ^ j - 3 ^ i ≠ 2 := by
  intro h
  have hij : i < j := by
    by_contra hle
    have : 3 ^ j ≤ 3 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h3i : 3 ∣ 3 ^ i := dvd_pow_self 3 (by omega)
  have h3j : 3 ∣ 3 ^ j := dvd_pow_self 3 (by omega)
  have hsub : (3 ^ j - 3 ^ i) % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h3j h3i)
  omega

/-- For $a \ge 1$, the equation $2^a + 1 = c^2$ has the unique integer solution $(a, c) = (3, 3)$.
-/
theorem two_pow_add_one_eq_sq_iff {a c : ℕ} (ha : 1 ≤ a) :
    2 ^ a + 1 = c ^ 2 ↔ a = 3 ∧ c = 3 := by
  constructor
  · intro h
    have hc2 : 2 ≤ c := by
      by_contra hc1
      have : c ≤ 1 := by omega
      have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
      nlinarith
    have hprod : (c - 1) * (c + 1) = 2 ^ a := by
      zify [show 1 ≤ c by omega] at h ⊢
      linarith
    have hdvd1 : c - 1 ∣ 2 ^ a := ⟨c + 1, hprod.symm⟩
    have hdvd2 : c + 1 ∣ 2 ^ a := ⟨c - 1, by linarith [hprod]⟩
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd1
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
    have hdiff : 2 ^ j - 2 ^ i = 2 := by omega
    obtain ⟨rfl, rfl⟩ := two_pow_sub_two_pow_eq_two_iff hdiff
    have hc3 : c = 3 := by omega
    subst hc3
    have ha3 : 2 ^ a = 2 ^ 3 := by omega
    exact ⟨Nat.pow_right_injective (by decide : 1 < 2) ha3, rfl⟩
  · rintro ⟨rfl, rfl⟩; decide

/-- **Gersonides' theorem (first sign)**: For $u \ge 1$ and $v \ge 2$, $2^u \ne 3^v + 1$. -/
theorem two_pow_sub_three_pow_ne_one {u v : ℕ} (hu : 1 ≤ u) (hv : 2 ≤ v) :
    2 ^ u ≠ 3 ^ v + 1 := by
  intro h
  have h3v : 3 ^ v % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
  have hu_even : u % 2 = 0 := by
    have hmod : ∀ m : ℕ, 2 ^ m % 3 = if m % 2 = 0 then 1 else 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.mul_mod, ih]
        split_ifs <;> omega
    have h1 := hmod u
    split_ifs at h1 <;> omega
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hu_even
  have hk1 : 1 ≤ k := by omega
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hprod : (2 ^ k - 1) * (2 ^ k + 1) = 3 ^ v := by
    have hpow : 2 ^ (2 * k) = (2 ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
    zify [h2k] at h hpow ⊢
    linarith
  have hdvd1 : 2 ^ k - 1 ∣ 3 ^ v := ⟨2 ^ k + 1, hprod.symm⟩
  have hdvd2 : 2 ^ k + 1 ∣ 3 ^ v := ⟨2 ^ k - 1, by linarith [hprod]⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd1
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd2
  have hi1 : 1 ≤ i := by
    by_contra hi0
    have : i = 0 := by omega
    subst this
    rw [pow_zero] at hi
    have h2k_eq : 2 ^ k = 2 := by omega
    have h3v_eq : 3 ^ v = 3 := by nlinarith [hprod]
    have h9 : 9 ≤ 3 ^ v := by
      have : 3 ^ 2 ≤ 3 ^ v := Nat.pow_le_pow_right (by decide) hv
      simpa using this
    omega
  have h2k_ge : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    simpa using this
  exact three_pow_sub_three_pow_ne_two (j := j) hi1 (by omega)

/-- **Gersonides' theorem (second sign)**: For $u \ge 1$ and $v \ge 2$, $3^v = 2^u + 1$ holds if
and only if $(u, v) = (3, 2)$. -/
theorem three_pow_sub_two_pow_eq_one_iff {u v : ℕ} (hu : 1 ≤ u) (hv : 2 ≤ v) :
    3 ^ v = 2 ^ u + 1 ↔ u = 3 ∧ v = 2 := by
  constructor
  · intro h
    have hu3 : 3 ≤ u := by
      by_contra hlt
      interval_cases u
      · have : 3 ^ v = 3 ^ 1 := by omega
        have := Nat.pow_right_injective (by decide : 1 < 3) this
        omega
      · have h3v : 3 ^ v % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
        omega
    have h8u : 2 ^ u % 8 = 0 := by
      have : 2 ^ 3 ∣ 2 ^ u := Nat.pow_dvd_pow 2 hu3
      exact Nat.mod_eq_zero_of_dvd (by simpa using this)
    have hv_even : v % 2 = 0 := by
      have hmod : ∀ m : ℕ, 3 ^ m % 8 = if m % 2 = 0 then 1 else 3 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Nat.mul_mod, ih]
          split_ifs <;> omega
      have h1 := hmod v
      split_ifs at h1 <;> omega
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hv_even
    have hm1 : 1 ≤ m := by omega
    have h3m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have hprod : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ u := by
      have hpow : 3 ^ (2 * m) = (3 ^ m) ^ 2 := by rw [mul_comm 2 m, pow_mul]
      zify [h3m] at h hpow ⊢
      linarith
    have hdvd1 : 3 ^ m - 1 ∣ 2 ^ u := ⟨3 ^ m + 1, hprod.symm⟩
    have hdvd2 : 3 ^ m + 1 ∣ 2 ^ u := ⟨3 ^ m - 1, by linarith [hprod]⟩
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd1
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
    have h3m_ge : 3 ≤ 3 ^ m := by
      have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm1
      simpa using this
    obtain ⟨rfl, rfl⟩ := two_pow_sub_two_pow_eq_two_iff (by omega : 2 ^ j - 2 ^ i = 2)
    have hm_eq : 3 ^ m = 3 ^ 1 := by omega
    have hm_one : m = 1 := Nat.pow_right_injective (by decide : 1 < 3) hm_eq
    subst hm_one
    have hu_eq : 2 ^ u = 2 ^ 3 := by omega
    exact ⟨Nat.pow_right_injective (by decide : 1 < 2) hu_eq, rfl⟩
  · rintro ⟨rfl, rfl⟩; decide

private theorem two_pow_mod_four {k : ℕ} (hk : 2 ≤ k) : 2 ^ k % 4 = 0 := by
  have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 hk
  exact Nat.mod_eq_zero_of_dvd (by simpa using this)

private theorem sq_mod_four_ne_three (c : ℕ) : c ^ 2 % 4 ≠ 3 := by
  have h := Nat.mod_lt c (by decide : 0 < 4)
  have hmod : c ^ 2 % 4 = (c % 4) ^ 2 % 4 := by rw [pow_two, Nat.mul_mod, ← pow_two]
  rw [hmod]
  interval_cases (c % 4) <;> decide

/-! ### Case-by-case Diophantine analysis for Theorem 2 -/

private theorem case_x1_y2 {z A n : ℕ} (hz2 : 2 ≤ z)
    (hsq : (1 + 2 + z) * 1 * 2 * z = A ^ 2)
    (hdvd : z ∣ 2 ^ (2 ^ n) * (1 + 2) ^ (2 ^ n - 1)) :
    z = 3 ∨ z = 24 ∨ z = 864 := by
  obtain ⟨a, b, rfl⟩ := eq_two_pow_mul_prime_pow_of_dvd Nat.prime_three (by decide) hdvd
  by_cases hb0 : b = 0
  · subst hb0
    simp only [pow_zero, mul_one] at hsq hz2
    have ha1 : 1 ≤ a := by
      by_contra ha0
      have : a = 0 := by omega
      subst this; simp at hz2
    by_cases ha1_eq : a = 1
    · subst ha1_eq
      exfalso
      exact not_isSquare_of_lt (n := (1 + 2 + 2 ^ 1) * 2 * 2 ^ 1) (k := 4)
        (by decide) (by decide) A hsq
    · exfalso
      have ha2 : 2 ≤ a := by omega
      have heq : 2 ^ (a + 1) * (2 ^ a + 3) = A ^ 2 := by
        calc
          2 ^ (a + 1) * (2 ^ a + 3) = (1 + 2 + 2 ^ a) * 2 * 2 ^ a := by ring
          _ = A ^ 2 := hsq
      have hodd : (2 ^ a + 3) % 2 = 1 := by
        have : 2 ^ a % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
        omega
      obtain ⟨_, c, hc⟩ := even_and_isSquare_of_two_pow_mul_eq_sq hodd heq
      have hmod4 : (2 ^ a + 3) % 4 = 3 := by
        have := two_pow_mod_four ha2
        omega
      exact sq_mod_four_ne_three c (hc ▸ hmod4)
  · by_cases hb1 : b = 1
    · subst hb1
      simp only [pow_one] at hsq
      by_cases ha0 : a = 0
      · subst ha0; left; decide
      · by_cases ha1 : a = 1
        · subst ha1
          exfalso
          exact not_isSquare_of_lt (n := (1 + 2 + 2 ^ 1 * 3) * 1 * 2 * (2 ^ 1 * 3)) (k := 10)
            (by decide) (by decide) A hsq
        · have ha2 : 2 ≤ a := by omega
          have heq : 2 ^ (a + 1) * (3 ^ 2 * (2 ^ a + 1)) = A ^ 2 := by
            calc
              2 ^ (a + 1) * (3 ^ 2 * (2 ^ a + 1))
                  = (1 + 2 + 2 ^ a * 3) * 1 * 2 * (2 ^ a * 3) := by ring
              _ = A ^ 2 := hsq
          have hodd : (3 ^ 2 * (2 ^ a + 1)) % 2 = 1 := by
            have : 2 ^ a % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
            omega
          obtain ⟨_, c, hc⟩ := even_and_isSquare_of_two_pow_mul_eq_sq hodd heq
          have h3dvd : 3 ∣ c := by
            have : 3 ∣ c * c := ⟨3 * (2 ^ a + 1), by linarith [hc]⟩
            exact (Nat.prime_three.dvd_mul.mp this).elim id id
          obtain ⟨d, rfl⟩ := h3dvd
          have hd_eq : 2 ^ a + 1 = d ^ 2 := by
            have : 9 * (2 ^ a + 1) = 9 * d ^ 2 := by linarith [hc]
            omega
          obtain ⟨rfl, _⟩ := (two_pow_add_one_eq_sq_iff (by omega : 1 ≤ a)).mp hd_eq
          right; left; decide
    · have hb2 : 2 ≤ b := by omega
      have heq : 2 ^ (a + 1) * 3 ^ (b + 1) * (2 ^ a * 3 ^ (b - 1) + 1) = A ^ 2 := by
        have h3split : 3 ^ b = 3 * 3 ^ (b - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ b), pow_succ']
        have h3b1 : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
        calc
          2 ^ (a + 1) * 3 ^ (b + 1) * (2 ^ a * 3 ^ (b - 1) + 1)
              = 2 * 2 ^ a * (3 * 3 ^ b) * (2 ^ a * 3 ^ (b - 1) + 1) := by
                  rw [pow_succ', h3b1]
          _ = 2 * 2 ^ a * 3 ^ b * (2 ^ a * (3 * 3 ^ (b - 1)) + 3) := by ring
          _ = (1 + 2 + 2 ^ a * 3 ^ b) * 1 * 2 * (2 ^ a * 3 ^ b) := by
                  rw [← h3split]; ring
          _ = A ^ 2 := hsq
      have h3_div : 3 ∣ 2 ^ a * 3 ^ (b - 1) :=
        dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
      have hm3 : (2 ^ a * 3 ^ (b - 1) + 1) % 3 ≠ 0 := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h3_div]
        decide
      have ha1 : 1 ≤ a := by
        by_contra ha0
        have ha_eq0 : a = 0 := by omega
        subst ha_eq0
        have hpos_m : 0 < 3 ^ (b - 1) + 1 := by positivity
        obtain ⟨r, m, hm_odd, hrm⟩ := Nat.exists_eq_two_pow_mul_odd hpos_m.ne'
        have hm_mod2 : m % 2 = 1 := Nat.odd_iff.mp hm_odd
        have hm3' : m % 3 ≠ 0 := by
          intro h3m
          have h3dvd_lhs : 3 ∣ 3 ^ (b - 1) + 1 := by
            rw [hrm]
            exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3m) _
          have h3dvd_pow : 3 ∣ 3 ^ (b - 1) := dvd_pow_self 3 (by omega)
          have : 3 ∣ 1 := (Nat.dvd_add_right h3dvd_pow).mp h3dvd_lhs
          omega
        have heq0 : 2 ^ (r + 1) * 3 ^ (b + 1) * m = A ^ 2 := by
          calc
            2 ^ (r + 1) * 3 ^ (b + 1) * m
                = 2 * 3 ^ (b + 1) * (2 ^ r * m) := by rw [pow_succ']; ring
            _ = 2 ^ (0 + 1) * 3 ^ (b + 1) * (2 ^ 0 * 3 ^ (b - 1) + 1) := by
                rw [← hrm]; ring
            _ = A ^ 2 := heq
        obtain ⟨hr1_even, _, c, hc⟩ :=
          even_and_isSquare_of_two_three_pow_mul_eq_sq hm_mod2 hm3' heq0
        have hr_odd : r % 2 = 1 := by
          obtain ⟨t, ht⟩ := hr1_even
          omega
        have h2r_mod3 : 2 ^ r % 3 = 2 := by
          have hmod3 : ∀ u : ℕ, 2 ^ u % 3 = if u % 2 = 0 then 1 else 2 := by
            intro u
            induction u with
            | zero => simp
            | succ u ih =>
              rw [pow_succ, Nat.mul_mod, ih]
              split_ifs <;> omega
          have h1 := hmod3 r
          split_ifs at h1 <;> omega
        have h3pow_mod3 : (3 ^ (b - 1) + 1) % 3 = 1 := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))]
        rw [hrm, hc, Nat.mul_mod, h2r_mod3] at h3pow_mod3
        have hlt3 := Nat.mod_lt c (by decide : 0 < 3)
        have hcsq3 : c ^ 2 % 3 = (c % 3) ^ 2 % 3 := by rw [pow_two, Nat.mul_mod, ← pow_two]
        rw [hcsq3] at h3pow_mod3
        interval_cases (c % 3) <;> simp at h3pow_mod3
      have ha2 : 2 ≤ a := by
        by_contra ha1_lt
        have ha_eq1 : a = 1 := by omega
        subst ha_eq1
        have hm2_1 : (2 ^ 1 * 3 ^ (b - 1) + 1) % 2 = 1 := by
          have h3odd : 3 ^ (b - 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
          rw [Nat.add_mod, Nat.mul_mod, h3odd]
          decide
        obtain ⟨_, _, c, hc⟩ := even_and_isSquare_of_two_three_pow_mul_eq_sq hm2_1 hm3 heq
        have h3odd : 3 ^ (b - 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
        have hmod4 : (2 ^ 1 * 3 ^ (b - 1) + 1) % 4 = 3 := by omega
        exact sq_mod_four_ne_three c (hc ▸ hmod4)
      have h2_div : 2 ∣ 2 ^ a * 3 ^ (b - 1) :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have hm2 : (2 ^ a * 3 ^ (b - 1) + 1) % 2 = 1 := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h2_div]
      obtain ⟨ha1_even, hb1_even, c, hc⟩ := even_and_isSquare_of_two_three_pow_mul_eq_sq hm2 hm3 heq
      clear heq hdvd h3_div hm3
      have ha3 : 3 ≤ a := by
        obtain ⟨k, hk⟩ := ha1_even
        clear h2_div hm2 hc
        omega
      have hb3 : 3 ≤ b := by
        obtain ⟨k, hk⟩ := hb1_even
        clear h2_div hm2 hc
        omega
      have hpos_pow : 0 < 2 ^ a * 3 ^ (b - 1) :=
        Nat.mul_pos (Nat.two_pow_pos a) (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
      have hc2 : 2 ≤ c := by
        by_contra hc1
        have : c ≤ 1 := by omega
        nlinarith
      have hprod : (c - 1) * (c + 1) = 2 ^ a * 3 ^ (b - 1) := by
        zify [show 1 ≤ c by omega] at hc ⊢
        linarith
      have hodd_c : c % 2 = 1 := by
        have hcsq : c ^ 2 % 2 = 1 := by
          rw [← hc, Nat.add_mod, Nat.mod_eq_zero_of_dvd h2_div]
        rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
        · exfalso
          rw [pow_two, Nat.mul_mod, h0] at hcsq
          simp at hcsq
        · exact h1
      clear h2_div hm2
      have hcop_c : Nat.Coprime ((c - 1) / 2) ((c + 1) / 2) := by
        have hdvd_diff : Nat.gcd ((c - 1) / 2) ((c + 1) / 2) ∣
            (c + 1) / 2 - (c - 1) / 2 :=
          Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hsub1 : (c + 1) / 2 - (c - 1) / 2 = 1 := by omega
        rw [hsub1, Nat.dvd_one] at hdvd_diff
        exact hdvd_diff
      have hprod_half : ((c - 1) / 2) * ((c + 1) / 2) = 2 ^ (a - 2) * 3 ^ (b - 1) := by
        have h4 : 4 * (((c - 1) / 2) * ((c + 1) / 2)) = 4 * (2 ^ (a - 2) * 3 ^ (b - 1)) := by
          have ha_split : 2 ^ a = 4 * 2 ^ (a - 2) := by
            have : 2 ^ a = 2 ^ (2 + (a - 2)) := by congr 1; omega
            rw [this, pow_add]; norm_num
          calc
            4 * (((c - 1) / 2) * ((c + 1) / 2))
                = (2 * ((c - 1) / 2)) * (2 * ((c + 1) / 2)) := by ring
            _ = (c - 1) * (c + 1) := by congr 1 <;> omega
            _ = 2 ^ a * 3 ^ (b - 1) := hprod
            _ = 4 * (2 ^ (a - 2) * 3 ^ (b - 1)) := by rw [ha_split]; ring
        omega
      have hu_ge1 : 1 ≤ a - 2 := by omega
      have hv_ge2 : 2 ≤ b - 1 := by omega
      have h2_not_dvd_both : ¬ (2 ∣ (c - 1) / 2 ∧ 2 ∣ (c + 1) / 2) := by
        rintro ⟨h1, h2⟩
        have : 2 ∣ Nat.gcd ((c - 1) / 2) ((c + 1) / 2) := Nat.dvd_gcd h1 h2
        rw [hcop_c, Nat.dvd_one] at this
        omega
      have h3_not_dvd_both : ¬ (3 ∣ (c - 1) / 2 ∧ 3 ∣ (c + 1) / 2) := by
        rintro ⟨h1, h2⟩
        have : 3 ∣ Nat.gcd ((c - 1) / 2) ((c + 1) / 2) := Nat.dvd_gcd h1 h2
        rw [hcop_c, Nat.dvd_one] at this
        omega
      have h2_all_or_none : 2 ^ (a - 2) ∣ (c - 1) / 2 ∨ 2 ^ (a - 2) ∣ (c + 1) / 2 := by
        have h2dvd : 2 ^ (a - 2) ∣ ((c - 1) / 2) * ((c + 1) / 2) :=
          ⟨3 ^ (b - 1), hprod_half⟩
        by_cases h2l : 2 ∣ (c - 1) / 2
        · left
          have h2r : ¬ 2 ∣ (c + 1) / 2 := fun h2r ↦ h2_not_dvd_both ⟨h2l, h2r⟩
          exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h2r).pow_left _).dvd_of_dvd_mul_right h2dvd
        · right
          exact ((Nat.prime_two.coprime_iff_not_dvd.mpr h2l).pow_left _).dvd_of_dvd_mul_left h2dvd
      have h3_all_or_none : 3 ^ (b - 1) ∣ (c - 1) / 2 ∨ 3 ^ (b - 1) ∣ (c + 1) / 2 := by
        have h3dvd : 3 ^ (b - 1) ∣ ((c - 1) / 2) * ((c + 1) / 2) :=
          ⟨2 ^ (a - 2), by linarith [hprod_half]⟩
        by_cases h3l : 3 ∣ (c - 1) / 2
        · left
          have h3r : ¬ 3 ∣ (c + 1) / 2 := fun h3r ↦ h3_not_dvd_both ⟨h3l, h3r⟩
          exact ((Nat.prime_three.coprime_iff_not_dvd.mpr h3r).pow_left _).dvd_of_dvd_mul_right
            h3dvd
        · right
          exact ((Nat.prime_three.coprime_iff_not_dvd.mpr h3l).pow_left _).dvd_of_dvd_mul_left h3dvd
      have hpos_half : 0 < 2 ^ (a - 2) * 3 ^ (b - 1) :=
        Nat.mul_pos (Nat.two_pow_pos (a - 2)) (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
      rcases h2_all_or_none with h2l | h2r <;> rcases h3_all_or_none with h3l | h3r
      · exfalso
        have hcop_ab : Nat.Coprime (2 ^ (a - 2)) (3 ^ (b - 1)) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)).pow (a - 2) (b - 1)
        have hprod_dvd : 2 ^ (a - 2) * 3 ^ (b - 1) ∣ (c - 1) / 2 :=
          hcop_ab.mul_dvd_of_dvd_of_dvd h2l h3l
        have hle := Nat.le_of_dvd (by omega) hprod_dvd
        rw [← hprod_half] at hle
        have hge2 : 2 ≤ (c + 1) / 2 := by omega
        have h2le : (c - 1) / 2 * 2 ≤ (c - 1) / 2 * ((c + 1) / 2) := Nat.mul_le_mul_left _ hge2
        omega
      · obtain ⟨k₁, hk₁⟩ := h2l
        obtain ⟨k₂, hk₂⟩ := h3r
        have hk_prod : k₁ * k₂ = 1 := by
          have hmul : (2 ^ (a - 2) * 3 ^ (b - 1)) * (k₁ * k₂) =
              (2 ^ (a - 2) * 3 ^ (b - 1)) * 1 := by
            calc
              (2 ^ (a - 2) * 3 ^ (b - 1)) * (k₁ * k₂)
                  = (2 ^ (a - 2) * k₁) * (3 ^ (b - 1) * k₂) := by ring
              _ = ((c - 1) / 2) * ((c + 1) / 2) := by rw [← hk₁, ← hk₂]
              _ = 2 ^ (a - 2) * 3 ^ (b - 1) := hprod_half
              _ = (2 ^ (a - 2) * 3 ^ (b - 1)) * 1 := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos_half hmul
        rw [Nat.eq_one_of_mul_eq_one_right hk_prod, mul_one] at hk₁
        rw [Nat.eq_one_of_mul_eq_one_left hk_prod, mul_one] at hk₂
        have heq_ger : 3 ^ (b - 1) = 2 ^ (a - 2) + 1 := by omega
        obtain ⟨ha_sub, hb_sub⟩ :=
          (three_pow_sub_two_pow_eq_one_iff hu_ge1 hv_ge2).mp heq_ger
        have ha5 : a = 5 := by omega
        have hb3 : b = 3 := by omega
        subst ha5 hb3
        right; right; decide
      · obtain ⟨k₁, hk₁⟩ := h3l
        obtain ⟨k₂, hk₂⟩ := h2r
        have hk_prod : k₁ * k₂ = 1 := by
          have hmul : (2 ^ (a - 2) * 3 ^ (b - 1)) * (k₁ * k₂) =
              (2 ^ (a - 2) * 3 ^ (b - 1)) * 1 := by
            calc
              (2 ^ (a - 2) * 3 ^ (b - 1)) * (k₁ * k₂)
                  = (3 ^ (b - 1) * k₁) * (2 ^ (a - 2) * k₂) := by ring
              _ = ((c - 1) / 2) * ((c + 1) / 2) := by rw [← hk₁, ← hk₂]
              _ = 2 ^ (a - 2) * 3 ^ (b - 1) := hprod_half
              _ = (2 ^ (a - 2) * 3 ^ (b - 1)) * 1 := by ring
          exact Nat.eq_of_mul_eq_mul_left hpos_half hmul
        rw [Nat.eq_one_of_mul_eq_one_right hk_prod, mul_one] at hk₁
        rw [Nat.eq_one_of_mul_eq_one_left hk_prod, mul_one] at hk₂
        exfalso
        exact two_pow_sub_three_pow_ne_one hu_ge1 hv_ge2 (by omega)
      · exfalso
        have hcop_ab : Nat.Coprime (2 ^ (a - 2)) (3 ^ (b - 1)) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide)).pow (a - 2) (b - 1)
        have hprod_dvd : 2 ^ (a - 2) * 3 ^ (b - 1) ∣ (c + 1) / 2 :=
          hcop_ab.mul_dvd_of_dvd_of_dvd h2r h3r
        have hle := Nat.le_of_dvd (by omega) hprod_dvd
        rw [← hprod_half] at hle
        have hge6 : 6 ≤ 2 ^ (a - 2) * 3 ^ (b - 1) := by
          have h2a : 2 ^ 1 ≤ 2 ^ (a - 2) := Nat.pow_le_pow_right (by decide) hu_ge1
          have h3b : 3 ^ 2 ≤ 3 ^ (b - 1) := Nat.pow_le_pow_right (by decide) hv_ge2
          nlinarith
        have hge2 : 2 ≤ (c - 1) / 2 := by omega
        have h2le : 2 * ((c + 1) / 2) ≤ (c - 1) / 2 * ((c + 1) / 2) :=
          Nat.mul_le_mul_right _ hge2
        omega

private theorem case_x1 {y z A n : ℕ} (hy1 : 1 ≤ y) (hyz : y ≤ z) (hy9 : y ≤ 9)
    (hlt : 1 * y * z < 4 * (1 + y + z))
    (hsq : (1 + y + z) * 1 * y * z = A ^ 2)
    (hdvd : z ∣ 2 ^ (2 ^ n) * (1 + y) ^ (2 ^ n - 1)) :
    (1 = 1 ∧ y = 2 ∧ z = 3) ∨
    (1 = 1 ∧ y = 4 ∧ z = 4) ∨
    (1 = 1 ∧ y = 2 ∧ z = 24) ∨
    (1 = 1 ∧ y = 2 ∧ z = 864) := by
  interval_cases y
  · exfalso
    have h1 : z ^ 2 < (1 + 1 + z) * 1 * 1 * z := by nlinarith
    have h2 : (1 + 1 + z) * 1 * 1 * z < (z + 1) ^ 2 := by nlinarith
    exact not_isSquare_of_lt h1 h2 A hsq
  · rcases case_x1_y2 hyz hsq hdvd with rfl | rfl | rfl
    · left; exact ⟨rfl, rfl, rfl⟩
    · right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; exact ⟨rfl, rfl, rfl⟩
  · exfalso
    have hdvd2 : z ∣ 2 ^ (2 ^ n + 2 * (2 ^ n - 1)) := by
      have h4 : (1 + 3) ^ (2 ^ n - 1) = 2 ^ (2 * (2 ^ n - 1)) := by
        rw [show 1 + 3 = 2 ^ 2 by decide, ← pow_mul]
      rw [h4, ← pow_add] at hdvd
      exact hdvd
    obtain ⟨a, rfl⟩ := eq_two_pow_of_dvd_two_pow hdvd2
    have ha2 : 2 ≤ a := by
      by_contra hlt2
      interval_cases a <;> norm_num at hyz
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
    by_cases hm0 : m = 0
    · subst hm0
      exact not_isSquare_of_lt (n := (1 + 3 + 2 ^ (0 + 2)) * 1 * 3 * 2 ^ (0 + 2)) (k := 9)
        (by decide) (by decide) A hsq
    · by_cases hm1 : m = 1
      · subst hm1
        exact not_isSquare_of_lt (n := (1 + 3 + 2 ^ (1 + 2)) * 1 * 3 * 2 ^ (1 + 2)) (k := 16)
          (by decide) (by decide) A hsq
      · have hm2 : 2 ≤ m := by omega
        have heq : 2 ^ (m + 4) * (3 * (2 ^ m + 1)) = A ^ 2 := by
          have hp1 : 2 ^ (m + 4) = 16 * 2 ^ m := by rw [pow_add]; ring
          have hp2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
          calc
            2 ^ (m + 4) * (3 * (2 ^ m + 1)) = 16 * 2 ^ m * (3 * (2 ^ m + 1)) := by rw [hp1]
            _ = (1 + 3 + 4 * 2 ^ m) * 1 * 3 * (4 * 2 ^ m) := by ring
            _ = (1 + 3 + 2 ^ (m + 2)) * 1 * 3 * 2 ^ (m + 2) := by rw [← hp2]
            _ = A ^ 2 := hsq
        have hodd : (3 * (2 ^ m + 1)) % 2 = 1 := by
          have : 2 ^ m % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
          omega
        obtain ⟨_, c, hc⟩ := even_and_isSquare_of_two_pow_mul_eq_sq hodd heq
        have h3dvd : 3 ∣ c := by
          have : 3 ∣ c * c := ⟨2 ^ m + 1, by linarith [hc]⟩
          exact (Nat.prime_three.dvd_mul.mp this).elim id id
        obtain ⟨d, rfl⟩ := h3dvd
        have hd_eq : 2 ^ m + 1 = 3 * d ^ 2 := by
          have : 3 * (2 ^ m + 1) = 3 * (3 * d ^ 2) := by linarith [hc]
          omega
        have hmod4_lhs : (2 ^ m + 1) % 4 = 1 := by
          have := two_pow_mod_four hm2
          omega
        have hmod4_rhs : (3 * d ^ 2) % 4 ≠ 1 := by
          have hlt4 := Nat.mod_lt d (by decide : 0 < 4)
          have hsq4 : d ^ 2 % 4 = (d % 4) ^ 2 % 4 := by rw [pow_two, Nat.mul_mod, ← pow_two]
          rw [Nat.mul_mod, hsq4]
          interval_cases (d % 4) <;> decide
        omega
  · have hdiff : (2 * z + 5 - A) * (2 * z + 5 + A) = 25 := by
      have hsq' : 4 * z * (z + 5) = A ^ 2 := by linarith [hsq]
      have hle : A ≤ 2 * z + 5 := by nlinarith
      zify [hle] at hsq' ⊢
      linarith
    have hfactor_dvd : 2 * z + 5 + A ∣ 25 := ⟨2 * z + 5 - A, by linarith [hdiff]⟩
    have hge13 : 13 ≤ 2 * z + 5 + A := by omega
    have hle25 : 2 * z + 5 + A ≤ 25 := Nat.le_of_dvd (by decide) hfactor_dvd
    have hval : 2 * z + 5 + A = 25 := by
      interval_cases hsum : (2 * z + 5 + A) <;> omega
    have hval2 : 2 * z + 5 - A = 1 := by nlinarith
    right; left; exact ⟨rfl, rfl, by omega⟩
  · exfalso
    have hz_le23 : z ≤ 23 := by omega
    have hndvd : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 2 → ¬ p ∣ 6 → ¬ p ∣ z := by
      intro p hp hp2 hp6 hpz
      have hmul : p ∣ 2 ^ (2 ^ n) * (1 + 5) ^ (2 ^ n - 1) := dvd_trans hpz hdvd
      rw [hp.dvd_mul] at hmul
      rcases hmul with h1 | h2
      · exact hp2 (hp.dvd_of_dvd_pow h1)
      · exact hp6 (hp.dvd_of_dvd_pow h2)
    interval_cases z
    · exact hndvd Nat.prime_five (by decide) (by decide) (by decide)
    · exact not_isSquare_of_lt (n := (1 + 5 + 6) * 1 * 5 * 6) (k := 18)
        (by decide) (by decide) A hsq
    · exact hndvd Nat.prime_seven (by decide) (by decide) (by decide)
    · exact not_isSquare_of_lt (n := (1 + 5 + 8) * 1 * 5 * 8) (k := 23)
        (by decide) (by decide) A hsq
    · exact not_isSquare_of_lt (n := (1 + 5 + 9) * 1 * 5 * 9) (k := 25)
        (by decide) (by decide) A hsq
    · exact hndvd Nat.prime_five (by decide) (by decide) (by decide)
    · exact hndvd (by decide : Nat.Prime 11) (by decide) (by decide) (by decide)
    · exact not_isSquare_of_lt (n := (1 + 5 + 12) * 1 * 5 * 12) (k := 32)
        (by decide) (by decide) A hsq
    · exact hndvd (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
    · exact hndvd Nat.prime_seven (by decide) (by decide) (by decide)
    · exact hndvd Nat.prime_five (by decide) (by decide) (by decide)
    · exact not_isSquare_of_lt (n := (1 + 5 + 16) * 1 * 5 * 16) (k := 41)
        (by decide) (by decide) A hsq
    · exact hndvd (by decide : Nat.Prime 17) (by decide) (by decide) (by decide)
    · exact not_isSquare_of_lt (n := (1 + 5 + 18) * 1 * 5 * 18) (k := 46)
        (by decide) (by decide) A hsq
    · exact hndvd (by decide : Nat.Prime 19) (by decide) (by decide) (by decide)
    · exact hndvd Nat.prime_five (by decide) (by decide) (by decide)
    · exact hndvd Nat.prime_seven (by decide) (by decide) (by decide)
    · exact hndvd (by decide : Nat.Prime 11) (by decide) (by decide) (by decide)
    · exact hndvd (by decide : Nat.Prime 23) (by decide) (by decide) (by decide)
  · exfalso
    have hz_le13 : z ≤ 13 := by omega
    have hndvd : ∀ {p : ℕ}, p.Prime → ¬ p ∣ 2 → ¬ p ∣ 7 → ¬ p ∣ z := by
      intro p hp hp2 hp7 hpz
      have hmul : p ∣ 2 ^ (2 ^ n) * (1 + 6) ^ (2 ^ n - 1) := dvd_trans hpz hdvd
      rw [hp.dvd_mul] at hmul
      rcases hmul with h1 | h2
      · exact hp2 (hp.dvd_of_dvd_pow h1)
      · exact hp7 (hp.dvd_of_dvd_pow h2)
    interval_cases z
    · exact hndvd Nat.prime_three (by decide) (by decide) (by decide)
    · exact not_isSquare_of_lt (n := (1 + 6 + 7) * 1 * 6 * 7) (k := 24)
        (by decide) (by decide) A hsq
    · exact not_isSquare_of_lt (n := (1 + 6 + 8) * 1 * 6 * 8) (k := 26)
        (by decide) (by decide) A hsq
    · exact hndvd Nat.prime_three (by decide) (by decide) (by decide)
    · exact hndvd Nat.prime_five (by decide) (by decide) (by decide)
    · exact hndvd (by decide : Nat.Prime 11) (by decide) (by decide) (by decide)
    · exact hndvd Nat.prime_three (by decide) (by decide) (by decide)
    · exact hndvd (by decide : Nat.Prime 13) (by decide) (by decide) (by decide)
  · exfalso
    have hz_le10 : z ≤ 10 := by omega
    interval_cases z
    · exact not_isSquare_of_lt (n := (1 + 7 + 7) * 1 * 7 * 7) (k := 27)
        (by decide) (by decide) A hsq
    · exact not_isSquare_of_lt (n := (1 + 7 + 8) * 1 * 7 * 8) (k := 29)
        (by decide) (by decide) A hsq
    · exact not_isSquare_of_lt (n := (1 + 7 + 9) * 1 * 7 * 9) (k := 32)
        (by decide) (by decide) A hsq
    · exact not_isSquare_of_lt (n := (1 + 7 + 10) * 1 * 7 * 10) (k := 35)
        (by decide) (by decide) A hsq
  · exfalso
    have hz_eq8 : z = 8 := by omega
    subst hz_eq8
    exact not_isSquare_of_lt (n := (1 + 8 + 8) * 1 * 8 * 8) (k := 32)
      (by decide) (by decide) A hsq
  · exfalso; omega

private theorem case_x2 {y z A n : ℕ} (hy2 : 2 ≤ y) (hyz : y ≤ z) (hy9 : y ≤ 9)
    (hlt : 2 * y * z < 4 * (2 + y + z))
    (hsq : (2 + y + z) * 2 * y * z = A ^ 2)
    (hdvd : z ∣ 2 ^ (2 ^ n) * (2 + y) ^ (2 ^ n - 1)) : False := by
  interval_cases y
  · have hdiff : (2 * z + 4 - A) * (2 * z + 4 + A) = 16 := by
      have hsq' : 4 * z * (z + 4) = A ^ 2 := by linarith [hsq]
      have hle : A ≤ 2 * z + 4 := by nlinarith
      zify [hle] at hsq' ⊢
      linarith
    have hfactor_dvd : 2 * z + 4 + A ∣ 16 := ⟨2 * z + 4 - A, by linarith [hdiff]⟩
    have hge8 : 8 ≤ 2 * z + 4 + A := by omega
    have hle16 : 2 * z + 4 + A ≤ 16 := Nat.le_of_dvd (by decide) hfactor_dvd
    have hval : 2 * z + 4 + A = 16 := by
      interval_cases hsum : (2 * z + 4 + A) <;> omega
    have hval2 : 2 * z + 4 - A = 1 := by nlinarith
    omega
  · have hz_le9 : z ≤ 9 := by omega
    have h3ndvd : ¬ 3 ∣ 2 ^ (2 ^ n) * (2 + 3) ^ (2 ^ n - 1) := by
      rw [Nat.prime_three.dvd_mul, not_or]
      exact ⟨fun h ↦ by have := Nat.prime_three.dvd_of_dvd_pow h; omega,
        fun h ↦ by have := Nat.prime_three.dvd_of_dvd_pow h; omega⟩
    interval_cases z
    · exact h3ndvd (dvd_trans (by decide : 3 ∣ 3) hdvd)
    · exact not_isSquare_of_lt (n := (2 + 3 + 4) * 2 * 3 * 4) (k := 14)
        (by decide) (by decide) A hsq
    · exact not_isSquare_of_lt (n := (2 + 3 + 5) * 2 * 3 * 5) (k := 17)
        (by decide) (by decide) A hsq
    · exact h3ndvd (dvd_trans (by decide : 3 ∣ 6) hdvd)
    · exact not_isSquare_of_lt (n := (2 + 3 + 7) * 2 * 3 * 7) (k := 22)
        (by decide) (by decide) A hsq
    · exact not_isSquare_of_lt (n := (2 + 3 + 8) * 2 * 3 * 8) (k := 24)
        (by decide) (by decide) A hsq
    · exact h3ndvd (dvd_trans (by decide : 3 ∣ 9) hdvd)
  · have hz_le5 : z ≤ 5 := by omega
    interval_cases z
    · exact not_isSquare_of_lt (n := (2 + 4 + 4) * 2 * 4 * 4) (k := 17)
        (by decide) (by decide) A hsq
    · exact not_isSquare_of_lt (n := (2 + 4 + 5) * 2 * 4 * 5) (k := 20)
        (by decide) (by decide) A hsq
  · omega
  · have : 12 ≤ 2 * 6 := by decide
    have : 12 * z ≤ 2 * 6 * z := by nlinarith
    omega
  · have : 14 ≤ 2 * 7 := by decide
    have : 14 * z ≤ 2 * 7 * z := by nlinarith
    omega
  · have : 16 ≤ 2 * 8 := by decide
    have : 16 * z ≤ 2 * 8 * z := by nlinarith
    omega
  · have : 18 ≤ 2 * 9 := by decide
    have : 18 * z ≤ 2 * 9 * z := by nlinarith
    omega

private theorem case_x3 {y z A : ℕ} (hy3 : 3 ≤ y) (hyz : y ≤ z) (hy9 : y ≤ 9)
    (hlt : 3 * y * z < 4 * (3 + y + z))
    (hsq : (3 + y + z) * 3 * y * z = A ^ 2) : False := by
  interval_cases y
  · have hz_le4 : z ≤ 4 := by omega
    interval_cases z
    · exact not_isSquare_of_lt (n := (3 + 3 + 3) * 3 * 3 * 3) (k := 15)
        (by decide) (by decide) A hsq
    · exact not_isSquare_of_lt (n := (3 + 3 + 4) * 3 * 3 * 4) (k := 18)
        (by decide) (by decide) A hsq
  · have : 12 ≤ 3 * 4 := by decide
    have : 12 * z ≤ 3 * 4 * z := by nlinarith
    omega
  · have : 15 ≤ 3 * 5 := by decide
    have : 15 * z ≤ 3 * 5 * z := by nlinarith
    omega
  · have : 18 ≤ 3 * 6 := by decide
    have : 18 * z ≤ 3 * 6 * z := by nlinarith
    omega
  · have : 21 ≤ 3 * 7 := by decide
    have : 21 * z ≤ 3 * 7 * z := by nlinarith
    omega
  · have : 24 ≤ 3 * 8 := by decide
    have : 24 * z ≤ 3 * 8 * z := by nlinarith
    omega
  · have : 27 ≤ 3 * 9 := by decide
    have : 27 * z ≤ 3 * 9 * z := by nlinarith
    omega

/-! ### Theorem 2 -/

/-- **Theorem 2**: Let $H$ be a Heronian triangle in an $n$-sociable Heronian
cycle such that its perimeter is strictly greater than its area ($A < p$). Then $H$ is congruent
to one of the four triangles $(3, 4, 5)$, $(5, 5, 8)$, $(3, 25, 26)$, or $(3, 865, 866)$. -/
theorem candidate_triangles_of_area_lt_perimeter {L : List HeronianTriangle}
    (hL : IsSociableCycle L) {H : HeronianTriangle} (hH : H ∈ L)
    (h : H.area < H.perimeter) :
    H.AreCongruent triThreeFourFive ∨
    H.AreCongruent triFiveFiveEight ∨
    H.AreCongruent triThreeTwentyFiveTwentySix ∨
    H.AreCongruent triThreeEightSixFiveEightSixSix := by
  obtain ⟨hx3, hy9⟩ := sortedSubA_le_three_and_sortedSubB_le_nine h
  have hdvd := sortedSubC_dvd_two_pow_mul_add_pow hL hH
  have hsq : (H.sortedSubA + H.sortedSubB + H.sortedSubC) *
      H.sortedSubA * H.sortedSubB * H.sortedSubC = H.area ^ 2 := by
    rw [H.sortedSubA_add_sortedSubB_add_sortedSubC]
    exact H.semiperimeter_mul_sortedSubs_eq_area_sq
  have hp : H.perimeter = 2 * H.semiperimeter := H.two_mul_semiperimeter.symm
  have hA : H.semiperimeter * (H.sortedSubA * H.sortedSubB * H.sortedSubC) = H.area ^ 2 := by
    rw [← H.semiperimeter_mul_sortedSubs_eq_area_sq]; ring
  have h4s : H.area ^ 2 < H.semiperimeter * (4 * H.semiperimeter) := by
    have : H.area ^ 2 < H.perimeter ^ 2 := Nat.pow_lt_pow_left h (by decide)
    rw [hp] at this
    linarith [show (2 * H.semiperimeter) ^ 2 = H.semiperimeter * (4 * H.semiperimeter) by ring]
  rw [← hA] at h4s
  have hlt : H.sortedSubA * H.sortedSubB * H.sortedSubC <
      4 * (H.sortedSubA + H.sortedSubB + H.sortedSubC) := by
    rw [H.sortedSubA_add_sortedSubB_add_sortedSubC]
    exact Nat.lt_of_mul_lt_mul_left h4s
  have hx1 := H.sortedSubA_pos
  have hxy := H.sortedSubA_le_sortedSubB
  have hyz := H.sortedSubB_le_sortedSubC
  have hcases : (H.sortedSubA = 1 ∧ H.sortedSubB = 2 ∧ H.sortedSubC = 3) ∨
      (H.sortedSubA = 1 ∧ H.sortedSubB = 4 ∧ H.sortedSubC = 4) ∨
      (H.sortedSubA = 1 ∧ H.sortedSubB = 2 ∧ H.sortedSubC = 24) ∨
      (H.sortedSubA = 1 ∧ H.sortedSubB = 2 ∧ H.sortedSubC = 864) := by
    generalize hx_eq : H.sortedSubA = x at hx1 hxy hx3 hlt hsq hdvd ⊢
    interval_cases x
    · exact case_x1 hxy hyz hy9 hlt hsq hdvd
    · exact (case_x2 hxy hyz hy9 hlt hsq hdvd).elim
    · exact (case_x3 hxy hyz hy9 hlt hsq).elim
  rcases hcases with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
  · left
    rw [H.areCongruent_iff_sortedSubs_eq]
    exact ⟨hx, hy, hz⟩
  · right; left
    rw [H.areCongruent_iff_sortedSubs_eq]
    exact ⟨hx, hy, hz⟩
  · right; right; left
    rw [H.areCongruent_iff_sortedSubs_eq]
    exact ⟨hx, hy, hz⟩
  · right; right; right
    rw [H.areCongruent_iff_sortedSubs_eq]
    exact ⟨hx, hy, hz⟩

end Papers.arxiv_2112_05517
