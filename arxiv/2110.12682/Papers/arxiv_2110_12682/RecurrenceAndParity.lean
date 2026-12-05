module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Chen, Rong Chen, "Congruence modulo
   4 for Andrews' integer partition with even parts below odd parts", arXiv:2110.12682,
   https://arxiv.org/abs/2110.12682. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12682.EisensteinVenkov
public import Papers.arxiv_2110_12682.ThetaQuadraticSeries
public import Papers.arxiv_2110_12682.GenusAndSquarefree

/-!
# Recurrence Relations and Parity Criteria for $A(n)$

This module formalizes Section 3 (`\label{sec-TQF}`, lines 319–436) of Dandan Chen and Rong Chen,
*Congruence modulo 4 for Andrews' integer partition with even parts below odd parts*
(`arXiv:2110.12682v1`):

* **Squarefree congruences modulo 4 (Theorem 3.1)**: For squarefree
  $n \equiv 2 \pmod{12}$, $A(2) = 1$, $A(2p) \equiv 2 \pmod 4$ for primes $p \equiv 5, 7 \pmod 8$,
  and $A(n) \equiv 0 \pmod 4$ for $n = 2p$ with $p \equiv 1, 3 \pmod 8$ or $n = 2 \prod_{i=1}^m p_i$
  with $m \ge 2$ distinct primes.
* **Cooper–Lam recurrence for $A(n)$ (`main.tex` line 352)**: For every prime $p \ge 5$ and
  $n \equiv 2 \pmod{12}$,
  $$A(p^2 n) + \left(\frac{-3n}{p}\right) A(n) + p A(n / p^2) = (p + 1) A(n).$$
* **Prime-power congruences modulo 2 and 4 (Lemmas 3.2–3.5, `\label{lem-A-p2-mod2}`–
  `\label{lem-A-p4-mod4}`)**: Behaviour of $A(p^2 n)$, $A(p^3 n)$, and $A(p^4 n)$ modulo $2$ and
  modulo $4$ for primes $p \ge 5$.
  * **Complete modulo-2 and modulo-4 characterization of $A(n)$ (Theorem 3.6)**: For $n \equiv 2
    \pmod{12}$, $A(n)$ is odd iff $n = 2m^2$ with
  $(m, 6) = 1$, and $A(n) \equiv 2 \pmod 4$ iff $n = 2 p^{4\alpha + 1} m^2$ with $p \equiv 5, 7
  \pmod 8$ prime, $\alpha \ge 0$, and $(m, 6p) = 1$.

## Main declarations

* `Papers.arxiv_2110_12682.r113Card_eq_r113`: equality of the two finite-set definitions
  `r113Card` and `r113` of $r_{1,1,3}(n)$.
* `Papers.arxiv_2110_12682.eoACoeff_two_mul_prime_mod_four_eq_two`,
  `Papers.arxiv_2110_12682.eoACoeff_two_mul_prime_mod_four_eq_zero`,
  `Papers.arxiv_2110_12682.eoACoeff_two_mul_prod_mod_four_eq_zero`: Theorem 3.1 on squarefree
  $n \equiv 2 \pmod{12}$.
* `Papers.arxiv_2110_12682.eoACoeff_prime_sq_recurrence`: Cooper–Lam prime-square recurrence
  for $A(n)$.
* `Papers.arxiv_2110_12682.eoACoeff_prime_sq_mul_modEq_two`,
  `Papers.arxiv_2110_12682.even_eoACoeff_prime_cubed_mul`,
  `Papers.arxiv_2110_12682.eoACoeff_prime_pow_four_mul_modEq_two`,
  `Papers.arxiv_2110_12682.eoACoeff_prime_sq_mul_modEq_four`,
  `Papers.arxiv_2110_12682.eoACoeff_prime_cubed_mul_mod_four`,
  `Papers.arxiv_2110_12682.eoACoeff_prime_pow_four_mul_modEq_four`: Lemmas 3.2–3.5 on $A(p^k n)$
  modulo $2$ and $4$.
* `Papers.arxiv_2110_12682.odd_eoACoeff_iff`,
  `Papers.arxiv_2110_12682.eoACoeff_mod_four_eq_two_iff`: Theorem 3.6 characterizing when
  $A(n)$ is odd or congruent to $2 \pmod 4$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.12682v1`), Section 3
(`\label{sec-TQF}`, lines 319–436): `\label{thm-A-squarefree}`, line 352, and
`\label{thm-A-parity}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_12682

open Finset

/-! ### Bridge between `r113Card` and `r113` -/

/-- Equality of the two finite-set definitions `r113Card n` and `r113 n` of the representation
count $r_{1,1,3}(n) = \#\{(x, y, z) \in \mathbb{Z}^3 : x^2 + y^2 + 3z^2 = n\}$. -/
theorem r113Card_eq_r113 (n : ℕ) : r113Card n = r113 n := by
  rw [r113Card_def, r113_def]
  congr 1

/-! ### Arithmetic helpers for primes coprime to 6 -/

private lemma prime_ge_five_of_coprime_six {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p 6) :
    5 ≤ p := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp1 : p ≠ 1 := hp.ne_one
  have hp2 : p ≠ 2 := fun h ↦ by subst h; revert hcop; decide
  have hp3 : p ≠ 3 := fun h ↦ by subst h; revert hcop; decide
  have hp4 : p ≠ 4 := fun h ↦ by subst h; revert hp; decide
  omega

private lemma coprime_six_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.Coprime p 6 := by
  have h2 : ¬ 2 ∣ p := fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have h3 : ¬ 3 ∣ p := fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
  rw [show (6 : ℕ) = 2 * 3 from rfl]
  exact Nat.Coprime.mul_right (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm

private lemma prime_odd_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : p % 2 = 1 :=
  Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))

private lemma prime_sq_emod_twelve {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : p ^ 2 % 12 = 1 := by
  have h2 : p % 2 = 1 := prime_odd_of_ge_five hp hp5
  have h3 : p % 3 ≠ 0 := fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h); omega
  have hlt : p % 12 < 12 := Nat.mod_lt p (by decide)
  have h12 : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases h12 with h | h | h | h <;> simp [sq, Nat.mul_mod, h]

private lemma prime_pow_four_emod_twelve {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ^ 4 % 12 = 1 := by
  rw [show p ^ 4 = p ^ 2 * p ^ 2 by ring, Nat.mul_mod, prime_sq_emod_twelve hp hp5]

private lemma prime_pow_four_mul_emod_twelve {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p ^ 4 * n) % 12 = n % 12 := by
  rw [Nat.mul_mod, prime_pow_four_emod_twelve hp hp5, one_mul, Nat.mod_mod]

private lemma prime_sq_mul_emod_twelve {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p ^ 2 * n) % 12 = n % 12 := by
  rw [Nat.mul_mod, prime_sq_emod_twelve hp hp5, one_mul, Nat.mod_mod]

private lemma prime_pow_three_emod_twelve {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ^ 3 % 12 = p % 12 := by
  rw [show p ^ 3 = p ^ 2 * p by ring, Nat.mul_mod, prime_sq_emod_twelve hp hp5, one_mul,
    Nat.mod_mod]

/-! ### Theorem 3.1: Squarefree congruences modulo 4 -/

section SquarefreeCongruences

private lemma four_mul_eoACoeff_two_mul_prime {p : ℕ} (hp : p.Prime)
    (hmod12 : (2 * p) % 12 = 2) :
    5 ≤ p ∧ Nat.Coprime 6 p ∧ p % 3 = 1 ∧
      4 * eoACoeff (2 * p) = 2 * #(TauCeti.primitiveReducedForms (24 * p)) := by
  have hp3 : p % 3 = 1 := by omega
  have hp2 : p % 2 = 1 := by omega
  have hp5 : 5 ≤ p := by
    have := hp.two_le; omega
  have hcop6p : Nat.Coprime 6 p := (coprime_six_of_prime_ge_five hp hp5).symm
  have hsf : Squarefree (2 * p) :=
    Nat.squarefree_mul_iff.mpr ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega),
      Nat.prime_two.squarefree, hp.squarefree⟩
  refine ⟨hp5, hcop6p, hp3, ?_⟩
  rw [four_mul_eoACoeff hmod12, ← r113Card_eq_r113,
    r113Card_eq_two_mul_card_primitiveReducedForms hsf hmod12,
    show 12 * (2 * p) = 24 * p by ring]

/-- **Theorem 3.1(ii)** (`\label{thm-A-squarefree}`, `main.tex` lines 322–325): for a prime $p$
with $2p \equiv 2 \pmod{12}$ and $p \equiv 5, 7 \pmod 8$, $A(2p) \equiv 2 \pmod 4$. -/
theorem eoACoeff_two_mul_prime_mod_four_eq_two {p : ℕ} (hp : p.Prime)
    (hmod12 : (2 * p) % 12 = 2) (hp8 : p % 8 = 5 ∨ p % 8 = 7) :
    eoACoeff (2 * p) % 4 = 2 := by
  obtain ⟨_, hcop6p, hp3, h4⟩ := four_mul_eoACoeff_two_mul_prime hp hmod12
  have h8 := card_primitiveReducedForms_six_mul_prime_mod_eight_of_mod_three_eq_one hp hcop6p hp3
  simp only [hp8, ↓reduceIte] at h8
  omega

/-- **Theorem 3.1(iii), prime case** (`\label{thm-A-squarefree}`, `main.tex` lines 326–329): for a
prime $p$ with $2p \equiv 2 \pmod{12}$ and $p \equiv 1, 3 \pmod 8$, $A(2p) \equiv 0 \pmod 4$. -/
theorem eoACoeff_two_mul_prime_mod_four_eq_zero {p : ℕ} (hp : p.Prime)
    (hmod12 : (2 * p) % 12 = 2) (hp8 : p % 8 = 1 ∨ p % 8 = 3) :
    eoACoeff (2 * p) % 4 = 0 := by
  obtain ⟨_, hcop6p, hp3, h4⟩ := four_mul_eoACoeff_two_mul_prime hp hmod12
  have h8 := card_primitiveReducedForms_six_mul_prime_mod_eight_of_mod_three_eq_one hp hcop6p hp3
  have hnot : ¬ (p % 8 = 5 ∨ p % 8 = 7) := by omega
  simp only [hnot, ↓reduceIte] at h8
  omega

/-- **Theorem 3.1(iii), composite squarefree case** (`\label{thm-A-squarefree}`, `main.tex`
lines 326–329): for $n = 2 \prod_{p \in P} p \equiv 2 \pmod{12}$ with $P$ a set of at least $2$
distinct primes, $A(n) \equiv 0 \pmod 4$. -/
theorem eoACoeff_two_mul_prod_mod_four_eq_zero {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hcard : 2 ≤ P.card) (hmod12 : (2 * ∏ p ∈ P, p) % 12 = 2) :
    eoACoeff (2 * ∏ p ∈ P, p) % 4 = 0 := by
  set Q := ∏ p ∈ P, p
  have hQ_not2 : ¬ 2 ∣ Q := by rintro ⟨k, hk⟩; rw [hk] at hmod12; omega
  have hQ_not3 : ¬ 3 ∣ Q := by rintro ⟨k, hk⟩; rw [hk] at hmod12; omega
  have hP5 : ∀ p ∈ P, p.Prime ∧ 5 ≤ p := by
    intro p hp
    have hp_prime := hP p hp
    have hpdvd : p ∣ Q := Finset.dvd_prod_of_mem _ hp
    have hp2 : p ≠ 2 := fun h ↦ hQ_not2 (h ▸ hpdvd)
    have hp3 : p ≠ 3 := fun h ↦ hQ_not3 (h ▸ hpdvd)
    have hp4 : p ≠ 4 := fun h ↦ by subst h; revert hp_prime; decide
    have hp2le : 2 ≤ p := hp_prime.two_le
    exact ⟨hp_prime, by omega⟩
  have hQ_sf : Squarefree Q :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq ↦
        (Irreducible.isRelPrime_iff_not_dvd (Prime.irreducible (hP p hp).prime)).mpr
          fun hdvd ↦ hpq ((Nat.prime_dvd_prime_iff_eq (hP p hp) (hP q hq)).mp hdvd))
      fun p hp ↦ (hP p hp).squarefree
  have h2Q_sf : Squarefree (2 * Q) :=
    Nat.squarefree_mul_iff.mpr
      ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hQ_not2, Nat.prime_two.squarefree, hQ_sf⟩
  have h4 := four_mul_eoACoeff hmod12
  rw [← r113Card_eq_r113, r113Card_eq_two_mul_card_primitiveReducedForms h2Q_sf hmod12,
    show 12 * (2 * Q) = 4 * (3 * (2 * ∏ p ∈ P, p)) by dsimp [Q]; ring] at h4
  obtain ⟨k, hk⟩ := (eight_dvd_card_primitiveReducedForms_twelve_mul_prod hP5 hcard).2
  omega

end SquarefreeCongruences

/-! ### Cooper–Lam recurrence and Lemmas 3.2–3.5 -/

section CooperLamAndPrimePowers

/-- **Cooper–Lam prime-square recurrence for $A(n)$** (`main.tex` line 352): for every prime
$p \ge 5$ and $n \equiv 2 \pmod{12}$,
$$A(p^2 n) + \left(\frac{-3n}{p}\right) A(n) + p A(n / p^2) = (p + 1) A(n).$$ -/
theorem eoACoeff_prime_sq_recurrence {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn : n % 12 = 2) :
    (eoACoeff (p ^ 2 * n) : ℤ) + @legendreSym p ⟨hp⟩ (-3 * (n : ℤ)) * (eoACoeff n : ℤ) +
      (p : ℤ) * (if p ^ 2 ∣ n then (eoACoeff (n / p ^ 2) : ℤ) else 0) =
    ((p : ℤ) + 1) * (eoACoeff n : ℤ) := by
  have hp2n12 : (p ^ 2 * n) % 12 = 2 := by rw [prime_sq_mul_emod_twelve hp hp5, hn]
  have h4n : (r113Card n : ℤ) = 4 * (eoACoeff n : ℤ) := by
    rw [r113Card_eq_r113, ← four_mul_eoACoeff hn]; push_cast; ring
  have h4p2n : (r113Card (p ^ 2 * n) : ℤ) = 4 * (eoACoeff (p ^ 2 * n) : ℤ) := by
    rw [r113Card_eq_r113, ← four_mul_eoACoeff hp2n12]; push_cast; ring
  have h4div : (if p ^ 2 ∣ n then (r113Card (n / p ^ 2) : ℤ) else 0) =
      4 * (if p ^ 2 ∣ n then (eoACoeff (n / p ^ 2) : ℤ) else 0) := by
    split_ifs with hdvd
    · obtain ⟨m, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
      have hm12 : m % 12 = 2 := by rwa [prime_sq_mul_emod_twelve hp hp5] at hn
      rw [r113Card_eq_r113, ← four_mul_eoACoeff hm12]; push_cast; ring
    · simp
  have hrec := r113Card_prime_sq_recurrence hp hp5 hn
  rw [h4n, h4p2n, h4div] at hrec
  linarith

private lemma eoACoeff_prime_sq_mul_of_coprime {p n : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (6 * n)) (hn : n % 12 = 2) :
    5 ≤ p ∧ ((eoACoeff (p ^ 2 * n) : ℤ) = (p : ℤ) * (eoACoeff n : ℤ) ∨
      (eoACoeff (p ^ 2 * n) : ℤ) = ((p : ℤ) + 2) * (eoACoeff n : ℤ)) := by
  have hcop6 : Nat.Coprime p 6 := Nat.Coprime.coprime_mul_right_right hcop
  have hcopn : Nat.Coprime p n := Nat.Coprime.coprime_mul_left_right hcop
  have hndvd_n : ¬ p ∣ n := hp.coprime_iff_not_dvd.mp hcopn
  have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six hp hcop6
  have hndvd_p2 : ¬ p ^ 2 ∣ n := fun h ↦
    hndvd_n ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h)
  let _ : Fact p.Prime := ⟨hp⟩
  have hne0 : ((-3 * (n : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast]
    refine mul_ne_zero (neg_ne_zero.mpr ?_) ?_
    · intro h3
      have hd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd3; omega
    · intro hn0
      exact hndvd_n ((ZMod.natCast_eq_zero_iff n p).mp hn0)
  have hrec := eoACoeff_prime_sq_recurrence hp hp5 hn
  simp only [hndvd_p2, ↓reduceIte, mul_zero, add_zero] at hrec
  refine ⟨hp5, ?_⟩
  rcases legendreSym.eq_one_or_neg_one p hne0 with h1 | hm1
  · rw [h1, one_mul] at hrec; left; linarith
  · rw [hm1] at hrec; right; linarith

/-- **Lemma 3.2(i)** (`\label{lem-A-p2-mod2}`, `main.tex` line 358): for $n \equiv 2 \pmod{12}$
and $p$ prime with $(p, 6n) = 1$, $A(p^2 n) \equiv A(n) \pmod 2$. -/
theorem eoACoeff_prime_sq_mul_modEq_two {p n : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (6 * n)) (hn : n % 12 = 2) :
    eoACoeff (p ^ 2 * n) ≡ eoACoeff n [MOD 2] := by
  obtain ⟨hp5, hrel⟩ := eoACoeff_prime_sq_mul_of_coprime hp hcop hn
  have hp_odd : (p : ℤ) % 2 = 1 := by exact_mod_cast prime_odd_of_ge_five hp hp5
  rw [Nat.modEq_iff_dvd]
  rcases hrel with h1 | h2
  · have hsub : (eoACoeff n : ℤ) - (eoACoeff (p ^ 2 * n) : ℤ) =
        (1 - (p : ℤ)) * (eoACoeff n : ℤ) := by linear_combination -h1
    rw [hsub]
    exact dvd_mul_of_dvd_left (by omega) _
  · have hsub : (eoACoeff n : ℤ) - (eoACoeff (p ^ 2 * n) : ℤ) =
        (-1 - (p : ℤ)) * (eoACoeff n : ℤ) := by linear_combination -h2
    rw [hsub]
    exact dvd_mul_of_dvd_left (by omega) _

private lemma eoACoeff_prime_cubed_eq_mul_of_coprime {p m : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (6 * m)) :
    5 ≤ p ∧ (eoACoeff (p ^ 3 * m) : ℤ) = ((p : ℤ) + 1) * (eoACoeff (p * m) : ℤ) := by
  have hcop6 : Nat.Coprime p 6 := Nat.Coprime.coprime_mul_right_right hcop
  have hcopm : Nat.Coprime p m := Nat.Coprime.coprime_mul_left_right hcop
  have hndvd_m : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp hcopm
  have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six hp hcop6
  refine ⟨hp5, ?_⟩
  by_cases hpm12 : (p * m) % 12 = 2
  · have hrec := eoACoeff_prime_sq_recurrence hp hp5 hpm12
    have hndvd : ¬ p ^ 2 ∣ p * m := fun h ↦
      hndvd_m ((mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa [sq] using h))
    let _ : Fact p.Prime := ⟨hp⟩
    have hleg0 : @legendreSym p ⟨hp⟩ (-3 * ((p * m : ℕ) : ℤ)) = 0 := by
      rw [legendreSym.eq_zero_iff]
      push_cast
      have : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
      rw [this, zero_mul, mul_zero]
    rw [show p ^ 3 * m = p ^ 2 * (p * m) by ring]
    simp only [hleg0, zero_mul, add_zero, hndvd, ↓reduceIte, mul_zero] at hrec
    linarith
  · have hp3m12 : (p ^ 3 * m) % 12 ≠ 2 := by
      rw [show p ^ 3 * m = p ^ 2 * (p * m) by ring, prime_sq_mul_emod_twelve hp hp5]
      exact hpm12
    rw [eoACoeff_eq_zero_of_emod_twelve_ne_two hp3m12,
      eoACoeff_eq_zero_of_emod_twelve_ne_two hpm12]
    simp

private lemma even_eoACoeff_prime_cubed_mul_of_coprime {p m : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (6 * m)) :
    Even (eoACoeff (p ^ 3 * m)) := by
  obtain ⟨hp5, hrel⟩ := eoACoeff_prime_cubed_eq_mul_of_coprime hp hcop
  have hp_odd : (p : ℤ) % 2 = 1 := by exact_mod_cast prime_odd_of_ge_five hp hp5
  have hdvd : (2 : ℤ) ∣ (eoACoeff (p ^ 3 * m) : ℤ) := by
    rw [hrel]
    exact dvd_mul_of_dvd_left (by omega) _
  exact even_iff_two_dvd.mpr (by exact_mod_cast hdvd)

/-- **Lemma 3.2(ii)** (`\label{lem-A-p2-mod2}`, `main.tex` line 359): for $n \equiv 2 \pmod{12}$
and $p$ prime with $(p, 6n) = 1$, $A(p^3 n)$ is always even. -/
theorem even_eoACoeff_prime_cubed_mul {p n : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (6 * n)) (_hn : n % 12 = 2) :
    Even (eoACoeff (p ^ 3 * n)) :=
  even_eoACoeff_prime_cubed_mul_of_coprime hp hcop

private lemma eoACoeff_prime_sq_recurrence_of_sq {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk12 : (p ^ 2 * k) % 12 = 2) :
    (eoACoeff (p ^ 4 * k) : ℤ) + (p : ℤ) * (eoACoeff k : ℤ) =
      ((p : ℤ) + 1) * (eoACoeff (p ^ 2 * k) : ℤ) := by
  have hrec := eoACoeff_prime_sq_recurrence hp hp5 hk12
  have hdvd : p ^ 2 ∣ p ^ 2 * k := dvd_mul_right _ _
  let _ : Fact p.Prime := ⟨hp⟩
  have hleg0 : @legendreSym p ⟨hp⟩ (-3 * ((p ^ 2 * k : ℕ) : ℤ)) = 0 := by
    rw [legendreSym.eq_zero_iff]
    push_cast
    have : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    rw [this]; ring
  rw [show p ^ 2 * (p ^ 2 * k) = p ^ 4 * k by ring,
    Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)] at hrec
  simp only [hleg0, zero_mul, add_zero, hdvd, ↓reduceIte] at hrec
  linarith

private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 → ∃ e m : ℕ, ¬ p ∣ m ∧ n = p ^ e * m
  | 0, h => absurd rfl h
  | n + 1, _ => by
    by_cases hdvd : p ∣ n + 1
    · obtain ⟨k, hk⟩ := hdvd
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk
      have hklt : k < n + 1 := by have := hp.one_lt; nlinarith
      obtain ⟨e, m, hpm, rfl⟩ := exists_pow_mul_not_dvd hp k hk0
      exact ⟨e + 1, m, hpm, by rw [hk, pow_succ', mul_assoc]⟩
    · exact ⟨0, n + 1, hdvd, by ring⟩

/-- **Lemma 3.3** (`\label{lem-A-p4-mod2}`, `main.tex` lines 362–364): for $n \equiv 2 \pmod{12}$
and $p$ prime with $(p, 6) = 1$, $A(p^4 n) \equiv A(n) \pmod 2$. -/
theorem eoACoeff_prime_pow_four_mul_modEq_two {p n : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p 6) (hn : n % 12 = 2) :
    eoACoeff (p ^ 4 * n) ≡ eoACoeff n [MOD 2] := by
  have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six hp hcop
  have hp_odd : (p : ℤ) % 2 = 1 := by exact_mod_cast prime_odd_of_ge_five hp hp5
  have hn0 : n ≠ 0 := by omega
  obtain ⟨e, m, _, rfl⟩ := exists_pow_mul_not_dvd hp n hn0
  rcases e with _ | _ | _ | e
  · simp only [pow_zero, one_mul] at hn ⊢
    have hrec := eoACoeff_prime_sq_recurrence_of_sq hp hp5
      ((prime_sq_mul_emod_twelve hp hp5).trans hn)
    rw [Nat.modEq_iff_dvd]
    have hsub : (eoACoeff m : ℤ) - (eoACoeff (p ^ 4 * m) : ℤ) =
        ((p : ℤ) + 1) * ((eoACoeff m : ℤ) - (eoACoeff (p ^ 2 * m) : ℤ)) := by linarith
    rw [hsub]
    exact dvd_mul_of_dvd_left (by omega) _
  · rw [pow_one] at hn ⊢
    have hrec := eoACoeff_prime_sq_recurrence_of_sq hp hp5
      ((prime_sq_mul_emod_twelve hp hp5).trans hn)
    rw [show p ^ 2 * (p * m) = p ^ 3 * m by ring] at hrec
    rw [Nat.modEq_iff_dvd]
    have hsub : (eoACoeff (p * m) : ℤ) - (eoACoeff (p ^ 4 * (p * m)) : ℤ) =
        ((p : ℤ) + 1) * ((eoACoeff (p * m) : ℤ) - (eoACoeff (p ^ 3 * m) : ℤ)) := by linarith
    rw [hsub]
    exact dvd_mul_of_dvd_left (by omega) _
  · have hrec := eoACoeff_prime_sq_recurrence_of_sq hp hp5
      ((prime_sq_mul_emod_twelve hp hp5).trans hn)
    rw [Nat.modEq_iff_dvd]
    have hsub : (eoACoeff (p ^ 2 * m) : ℤ) - (eoACoeff (p ^ 4 * (p ^ 2 * m)) : ℤ) =
        ((p : ℤ) + 1) * ((eoACoeff (p ^ 2 * m) : ℤ) - (eoACoeff (p ^ 2 * (p ^ 2 * m)) : ℤ)) := by
      linarith
    rw [hsub]
    exact dvd_mul_of_dvd_left (by omega) _
  · have hrec := eoACoeff_prime_sq_recurrence_of_sq hp hp5
      ((prime_sq_mul_emod_twelve hp hp5).trans hn)
    rw [Nat.modEq_iff_dvd]
    have hsub : (eoACoeff (p ^ (e + 3) * m) : ℤ) -
        (eoACoeff (p ^ 4 * (p ^ (e + 3) * m)) : ℤ) =
        ((p : ℤ) + 1) *
          ((eoACoeff (p ^ (e + 3) * m) : ℤ) - (eoACoeff (p ^ 2 * (p ^ (e + 3) * m)) : ℤ)) := by
      linarith
    rw [hsub]
    exact dvd_mul_of_dvd_left (by omega) _

end CooperLamAndPrimePowers

/-! ### Theorem 3.6(i): Parity characterization of $A(n)$ -/

section ParityCharacterization

private lemma two_mul_sq_emod_twelve_of_coprime_six {m : ℕ} (hcop : Nat.Coprime m 6) :
    (2 * m ^ 2) % 12 = 2 := by
  have hcop6 : Nat.Coprime m (2 * 3) := hcop
  have h2_not : ¬ 2 ∣ m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp
      (Nat.Coprime.coprime_mul_right_right hcop6).symm
  have h3_not : ¬ 3 ∣ m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
      (Nat.Coprime.coprime_mul_left_right hcop6).symm
  obtain ⟨k, hk⟩ : ∃ k, m = 6 * k + 1 ∨ m = 6 * k + 5 := ⟨m / 6, by omega⟩
  rcases hk with rfl | rfl <;> ring_nf <;> omega

private lemma odd_eoACoeff_two_mul_sq :
    ∀ m : ℕ, Nat.Coprime m 6 → Odd (eoACoeff (2 * m ^ 2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hcop
    have hm0 : m ≠ 0 := fun h ↦ by subst h; simp at hcop
    by_cases hm1 : m = 1
    · subst hm1; simp
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      obtain ⟨k, hk_eq⟩ := hpm
      rw [hk_eq] at hcop
      have hk0 : k ≠ 0 := fun h ↦ by subst h; simp [hk_eq] at hm0
      have hk_lt : k < m := by
        have := hp.one_lt
        have := Nat.pos_of_ne_zero hk0
        nlinarith
      have hcop_p6 : Nat.Coprime p 6 := Nat.Coprime.coprime_mul_right hcop
      have hcop_k6 : Nat.Coprime k 6 := Nat.Coprime.coprime_mul_left hcop
      by_cases hpk : p ∣ k
      · obtain ⟨r, rfl⟩ := hpk
        have hr0 : r ≠ 0 := fun h ↦ by subst h; simp at hk0
        have hr_lt : r < m := by
          have := hp.one_lt
          have := Nat.pos_of_ne_zero hr0
          nlinarith
        have hcop_r6 : Nat.Coprime r 6 := Nat.Coprime.coprime_mul_left hcop_k6
        have h2r12 : (2 * r ^ 2) % 12 = 2 := two_mul_sq_emod_twelve_of_coprime_six hcop_r6
        have hmod2 := eoACoeff_prime_pow_four_mul_modEq_two hp hcop_p6 h2r12
        rw [hk_eq, show 2 * (p * (p * r)) ^ 2 = p ^ 4 * (2 * r ^ 2) by ring]
        have hodd_r := ih r hr_lt hcop_r6
        rw [Nat.odd_iff] at hodd_r ⊢
        rw [Nat.ModEq] at hmod2
        omega
      · have h2k12 : (2 * k ^ 2) % 12 = 2 := two_mul_sq_emod_twelve_of_coprime_six hcop_k6
        have hcop_2k : Nat.Coprime p (6 * (2 * k ^ 2)) := by
          have hcop_p23 : Nat.Coprime p (2 * 3) := hcop_p6
          have hcop_p2 : Nat.Coprime p 2 := Nat.Coprime.coprime_mul_right_right hcop_p23
          exact Nat.Coprime.mul_right hcop_p6
            (Nat.Coprime.mul_right hcop_p2 ((hp.coprime_iff_not_dvd.mpr hpk).pow_right 2))
        have hmod2 := eoACoeff_prime_sq_mul_modEq_two hp hcop_2k h2k12
        rw [hk_eq, show 2 * (p * k) ^ 2 = p ^ 2 * (2 * k ^ 2) by ring]
        have hodd_k := ih k hk_lt hcop_k6
        rw [Nat.odd_iff] at hodd_k ⊢
        rw [Nat.ModEq] at hmod2
        omega

/-- **Theorem 3.6(i)** (`\label{thm-A-parity}`, `main.tex` line 378): for $n \equiv 2 \pmod{12}$,
$A(n)$ is odd if and only if $n = 2m^2$ with $(m, 6) = 1$. -/
theorem odd_eoACoeff_iff {n : ℕ} (hn : n % 12 = 2) :
    Odd (eoACoeff n) ↔ ∃ m : ℕ, Nat.Coprime m 6 ∧ n = 2 * m ^ 2 := by
  refine ⟨?_, ?_⟩
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hodd
      have hn0 : n ≠ 0 := by omega
      by_cases hsf : Squarefree n
      · obtain ⟨n₀, rfl⟩ : ∃ n₀, n = 2 * n₀ := ⟨n / 2, by omega⟩
        have hsf0 : Squarefree n₀ := hsf.of_mul_right
        have hprod0 : ∏ p ∈ n₀.primeFactors, p = n₀ :=
          Nat.prod_primeFactors_of_squarefree hsf0
        rcases le_or_gt 2 n₀.primeFactors.card with hge2 | hlt2
        · have hev := eoACoeff_two_mul_prod_mod_four_eq_zero
            (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hge2 (by rwa [hprod0])
          rw [hprod0] at hev
          rw [Nat.odd_iff] at hodd
          omega
        · interval_cases hcard : n₀.primeFactors.card
          · rw [Finset.card_eq_zero] at hcard
            rw [hcard, Finset.prod_empty] at hprod0
            exact ⟨1, by decide, by rw [← hprod0]; ring⟩
          · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard
            have hp : p.Prime := Nat.prime_of_mem_primeFactors (hp_eq ▸ Finset.mem_singleton_self p)
            rw [hp_eq, Finset.prod_singleton] at hprod0
            subst hprod0
            have hp_odd : p % 2 = 1 := by omega
            have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
            have hmod4 : eoACoeff (2 * p) % 4 = 0 ∨ eoACoeff (2 * p) % 4 = 2 := by
              rcases hp8 with h8 | h8 | h8 | h8
              · exact Or.inl (eoACoeff_two_mul_prime_mod_four_eq_zero hp hn (Or.inl h8))
              · exact Or.inl (eoACoeff_two_mul_prime_mod_four_eq_zero hp hn (Or.inr h8))
              · exact Or.inr (eoACoeff_two_mul_prime_mod_four_eq_two hp hn (Or.inl h8))
              · exact Or.inr (eoACoeff_two_mul_prime_mod_four_eq_two hp hn (Or.inr h8))
            rw [Nat.odd_iff] at hodd
            omega
      · rw [Nat.squarefree_iff_prime_squarefree, not_forall] at hsf
        obtain ⟨p, hp⟩ := hsf
        rw [not_imp, not_not, ← sq] at hp
        obtain ⟨hp_prime, hp2⟩ := hp
        have hp_ne2 : p ≠ 2 := fun h ↦ by subst h; obtain ⟨k, rfl⟩ := hp2; omega
        have hp_ne3 : p ≠ 3 := fun h ↦ by subst h; obtain ⟨k, rfl⟩ := hp2; omega
        have hp_ne4 : p ≠ 4 := fun h ↦ by subst h; revert hp_prime; decide
        have hp5 : 5 ≤ p := by have := hp_prime.two_le; omega
        have hcop_p6 : Nat.Coprime p 6 := coprime_six_of_prime_ge_five hp_prime hp5
        by_cases hp4 : p ^ 4 ∣ n
        · obtain ⟨n', rfl⟩ := hp4
          have hn'12 : n' % 12 = 2 := by rwa [prime_pow_four_mul_emod_twelve hp_prime hp5] at hn
          have hn'0 : n' ≠ 0 := by rintro rfl; simp at hn
          have hn'_lt : n' < p ^ 4 * n' := by
            have : 0 < n' := Nat.pos_of_ne_zero hn'0
            have : 1 < p ^ 4 := one_lt_pow₀ hp_prime.one_lt (by decide)
            nlinarith
          have hmod2 := eoACoeff_prime_pow_four_mul_modEq_two hp_prime hcop_p6 hn'12
          have hodd' : Odd (eoACoeff n') := by
            rw [Nat.odd_iff] at hodd ⊢
            rw [Nat.ModEq] at hmod2
            omega
          obtain ⟨m', hm'_cop, rfl⟩ := ih n' hn'_lt hn'12 hodd'
          refine ⟨p ^ 2 * m', Nat.Coprime.mul_left (hcop_p6.pow_left 2) hm'_cop, ?_⟩
          ring
        · by_cases hp3 : p ^ 3 ∣ n
          · obtain ⟨n', rfl⟩ := hp3
            have hpn' : ¬ p ∣ n' := fun hdvd ↦ hp4 (by
              obtain ⟨k, rfl⟩ := hdvd
              exact ⟨k, by ring⟩)
            have hcop_n' : Nat.Coprime p (6 * n') :=
              Nat.Coprime.mul_right hcop_p6 (hp_prime.coprime_iff_not_dvd.mpr hpn')
            have hev := even_eoACoeff_prime_cubed_mul_of_coprime hp_prime hcop_n'
            exact absurd hodd (Nat.not_odd_iff_even.mpr hev)
          · obtain ⟨n', rfl⟩ := hp2
            have hpn' : ¬ p ∣ n' := fun hdvd ↦ hp3 (by
              obtain ⟨k, rfl⟩ := hdvd
              exact ⟨k, by ring⟩)
            have hcop_n' : Nat.Coprime p (6 * n') :=
              Nat.Coprime.mul_right hcop_p6 (hp_prime.coprime_iff_not_dvd.mpr hpn')
            have hn'12 : n' % 12 = 2 := by rwa [prime_sq_mul_emod_twelve hp_prime hp5] at hn
            have hn'0 : n' ≠ 0 := by rintro rfl; simp at hn
            have hn'_lt : n' < p ^ 2 * n' := by
              have : 0 < n' := Nat.pos_of_ne_zero hn'0
              have : 1 < p ^ 2 := one_lt_pow₀ hp_prime.one_lt (by decide)
              nlinarith
            have hmod2 := eoACoeff_prime_sq_mul_modEq_two hp_prime hcop_n' hn'12
            have hodd' : Odd (eoACoeff n') := by
              rw [Nat.odd_iff] at hodd ⊢
              rw [Nat.ModEq] at hmod2
              omega
            obtain ⟨m', hm'_cop, rfl⟩ := ih n' hn'_lt hn'12 hodd'
            refine ⟨p * m', Nat.Coprime.mul_left hcop_p6 hm'_cop, ?_⟩
            ring
  · rintro ⟨m, hcop, rfl⟩
    exact odd_eoACoeff_two_mul_sq m hcop

end ParityCharacterization

/-! ### Lemmas 3.4–3.5 and Theorem 3.6(ii): Modulo-4 characterization -/

section ModuloFourCharacterization

private lemma even_eoACoeff_iff {n : ℕ} (hn : n % 12 = 2) :
    Even (eoACoeff n) ↔ ¬ ∃ m : ℕ, Nat.Coprime m 6 ∧ n = 2 * m ^ 2 := by
  rw [← Nat.not_odd_iff_even, odd_eoACoeff_iff hn]

private lemma not_exists_two_mul_sq_of_prime_mul_not_dvd {p m : ℕ} (hp : p.Prime)
    (hp_ne2 : p ≠ 2) (hpm : ¬ p ∣ m) : ¬ ∃ r : ℕ, Nat.Coprime r 6 ∧ p * m = 2 * r ^ 2 := by
  rintro ⟨r, _, heq⟩
  have hpr : p ∣ r := by
    have hd1 : p ∣ 2 * r ^ 2 := ⟨m, heq.symm⟩
    have hcop_p2 : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    have hd2 : p ∣ r ^ 2 := hcop_p2.dvd_of_dvd_mul_left hd1
    exact hp.dvd_of_dvd_pow hd2
  obtain ⟨s, rfl⟩ := hpr
  have hp2 : p ^ 2 ∣ p * m := ⟨2 * s ^ 2, by rw [heq]; ring⟩
  exact hpm ((mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa [sq] using hp2))

/-- **Lemma 3.4(i)** (`\label{lem-A-p2-mod4}`, `main.tex` line 368): for $n \equiv 2 \pmod{12}$,
$p$ prime with $(p, 6n) = 1$, and $A(n)$ even, $A(p^2 n) \equiv A(n) \pmod 4$. -/
theorem eoACoeff_prime_sq_mul_modEq_four {p n : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (6 * n)) (hn : n % 12 = 2) (heven : Even (eoACoeff n)) :
    eoACoeff (p ^ 2 * n) ≡ eoACoeff n [MOD 4] := by
  obtain ⟨hp5, hrel⟩ := eoACoeff_prime_sq_mul_of_coprime hp hcop hn
  have hp_odd : p % 2 = 1 := prime_odd_of_ge_five hp hp5
  obtain ⟨k, hk⟩ := heven
  have hAn : (eoACoeff n : ℤ) = 2 * (k : ℤ) := by omega
  obtain ⟨r, hr⟩ : ∃ r : ℤ, (p : ℤ) = 2 * r + 1 := ⟨(p / 2 : ℕ), by omega⟩
  rw [Nat.modEq_iff_dvd]
  rcases hrel with h1 | h2
  · refine ⟨-r * (k : ℤ), ?_⟩
    linear_combination -h1 - 2 * (k : ℤ) * hr + (1 - (p : ℤ)) * hAn
  · refine ⟨-(r + 1) * (k : ℤ), ?_⟩
    linear_combination -h2 - 2 * (k : ℤ) * hr + (-1 - (p : ℤ)) * hAn

/-- **Lemma 3.4(ii)** (`\label{lem-A-p2-mod4}`, `main.tex` line 369): for $n \equiv 2 \pmod{12}$,
$p$ prime with $(p, 6n) = 1$, and $A(n)$ even, $A(p^3 n) \equiv 0 \pmod 4$. -/
theorem eoACoeff_prime_cubed_mul_mod_four {p n : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p (6 * n)) (_hn : n % 12 = 2) (_heven : Even (eoACoeff n)) :
    eoACoeff (p ^ 3 * n) % 4 = 0 := by
  obtain ⟨hp5, hrel⟩ := eoACoeff_prime_cubed_eq_mul_of_coprime hp hcop
  have hp_odd : (p : ℤ) % 2 = 1 := by exact_mod_cast prime_odd_of_ge_five hp hp5
  by_cases hpn12 : (p * n) % 12 = 2
  · have hcopn : Nat.Coprime p n := Nat.Coprime.coprime_mul_left_right hcop
    have hpn : ¬ p ∣ n := hp.coprime_iff_not_dvd.mp hcopn
    have hev_pn : Even (eoACoeff (p * n)) :=
      (even_eoACoeff_iff hpn12).mpr
        (not_exists_two_mul_sq_of_prime_mul_not_dvd hp (by omega : p ≠ 2) hpn)
    obtain ⟨k, hk⟩ := hev_pn
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (p : ℤ) + 1 = 2 * t := ⟨((p : ℤ) + 1) / 2, by omega⟩
    have hdvd4 : (4 : ℤ) ∣ (eoACoeff (p ^ 3 * n) : ℤ) := by
      refine ⟨t * (k : ℤ), ?_⟩
      rw [hrel, ht]
      have hk' : (eoACoeff (p * n) : ℤ) = 2 * (k : ℤ) := by omega
      rw [hk']; ring
    have : 4 ∣ eoACoeff (p ^ 3 * n) := by exact_mod_cast hdvd4
    omega
  · have hp3n12 : (p ^ 3 * n) % 12 ≠ 2 := by
      rw [show p ^ 3 * n = p ^ 2 * (p * n) by ring, prime_sq_mul_emod_twelve hp hp5]
      exact hpn12
    rw [eoACoeff_eq_zero_of_emod_twelve_ne_two hp3n12]

/-- **Lemma 3.5** (`\label{lem-A-p4-mod4}`, `main.tex` lines 372–374): for $n \equiv 2 \pmod{12}$,
$p$ prime with $(p, 6) = 1$, and $A(n)$ even, $A(p^4 n) \equiv A(n) \pmod 4$. -/
theorem eoACoeff_prime_pow_four_mul_modEq_four {p n : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p 6) (hn : n % 12 = 2) (heven : Even (eoACoeff n)) :
    eoACoeff (p ^ 4 * n) ≡ eoACoeff n [MOD 4] := by
  have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six hp hcop
  have hp_odd : p % 2 = 1 := prime_odd_of_ge_five hp hp5
  have hn0 : n ≠ 0 := by omega
  obtain ⟨e, m, hpm, rfl⟩ := exists_pow_mul_not_dvd hp n hn0
  have hcop_m : Nat.Coprime p (6 * m) :=
    Nat.Coprime.mul_right hcop (hp.coprime_iff_not_dvd.mpr hpm)
  have hfour_step : ∀ {k : ℕ}, (p ^ 2 * k) % 12 = 2 →
      Even (eoACoeff k) → Even (eoACoeff (p ^ 2 * k)) →
      eoACoeff (p ^ 4 * k) ≡ eoACoeff k [MOD 4] := by
    intro k hk12 hev_k hev_p2k
    have hrec := eoACoeff_prime_sq_recurrence_of_sq hp hp5 hk12
    obtain ⟨a, ha⟩ := hev_k
    obtain ⟨b, hb⟩ := hev_p2k
    have ha' : (eoACoeff k : ℤ) = 2 * (a : ℤ) := by omega
    have hb' : (eoACoeff (p ^ 2 * k) : ℤ) = 2 * (b : ℤ) := by omega
    obtain ⟨r, hr⟩ : ∃ r : ℤ, (p : ℤ) = 2 * r + 1 := ⟨(p / 2 : ℕ), by omega⟩
    rw [Nat.modEq_iff_dvd]
    refine ⟨(r + 1) * ((a : ℤ) - (b : ℤ)), ?_⟩
    linear_combination -hrec + ((p : ℤ) + 1) * (ha' - hb') + (2 * (a : ℤ) - 2 * (b : ℤ)) * hr
  rcases e with _ | _ | _ | e
  · simp only [pow_zero, one_mul] at hn heven ⊢
    have hmod2 := eoACoeff_prime_sq_mul_modEq_two hp hcop_m hn
    have hev_p2m : Even (eoACoeff (p ^ 2 * m)) := by
      rw [Nat.even_iff] at heven ⊢; rw [Nat.ModEq] at hmod2; omega
    exact hfour_step ((prime_sq_mul_emod_twelve hp hp5).trans hn) heven hev_p2m
  · rw [pow_one] at hn heven ⊢
    have hev_p3m : Even (eoACoeff (p ^ 3 * m)) :=
      even_eoACoeff_prime_cubed_mul_of_coprime hp hcop_m
    rw [show p ^ 3 * m = p ^ 2 * (p * m) by ring] at hev_p3m
    exact hfour_step ((prime_sq_mul_emod_twelve hp hp5).trans hn) heven hev_p3m
  · simp only [Nat.zero_add, Nat.reduceAdd] at hn heven ⊢
    have hm12 : m % 12 = 2 := by rwa [prime_sq_mul_emod_twelve hp hp5] at hn
    have hmod2 := eoACoeff_prime_sq_mul_modEq_two hp hcop_m hm12
    have hev_m : Even (eoACoeff m) := by
      rw [Nat.even_iff] at heven ⊢; rw [Nat.ModEq] at hmod2; omega
    have hmod2_p4m := eoACoeff_prime_pow_four_mul_modEq_two hp hcop hm12
    have hev_p4m : Even (eoACoeff (p ^ 4 * m)) := by
      rw [Nat.even_iff] at hev_m ⊢; rw [Nat.ModEq] at hmod2_p4m; omega
    rw [show p ^ 4 * m = p ^ 2 * (p ^ 2 * m) by ring] at hev_p4m
    exact hfour_step ((prime_sq_mul_emod_twelve hp hp5).trans hn) heven hev_p4m
  · have hk12 : (p ^ (e + 1) * m) % 12 = 2 := by
      have hsq : p ^ (e + 3) * m = p ^ 2 * (p ^ (e + 1) * m) := by ring
      rwa [hsq, prime_sq_mul_emod_twelve hp hp5] at hn
    have hev_sub : Even (eoACoeff (p ^ (e + 1) * m)) := by
      rw [even_eoACoeff_iff hk12]
      rintro ⟨r, hr6, hr_eq⟩
      apply (even_eoACoeff_iff hn).mp heven
      refine ⟨p * r, Nat.Coprime.mul_left hcop hr6, ?_⟩
      calc p ^ (e + 3) * m = p ^ 2 * (p ^ (e + 1) * m) := by ring
        _ = p ^ 2 * (2 * r ^ 2) := by rw [hr_eq]
        _ = 2 * (p * r) ^ 2 := by ring
    have hrec_sub := eoACoeff_prime_sq_recurrence_of_sq hp hp5
      ((prime_sq_mul_emod_twelve hp hp5).trans hk12)
    rw [show p ^ 4 * (p ^ (e + 1) * m) = p ^ 2 * (p ^ (e + 3) * m) by ring,
      show p ^ 2 * (p ^ (e + 1) * m) = p ^ (e + 3) * m by ring] at hrec_sub
    have hrec_sub' : (eoACoeff (p ^ 2 * (p ^ (e + 3) * m)) : ℤ) +
        (p : ℤ) * (eoACoeff (p ^ (e + 1) * m) : ℤ) =
        ((p : ℤ) + 1) * (eoACoeff (p ^ (e + 3) * m) : ℤ) := hrec_sub
    rcases heven with ⟨a, ha⟩
    rcases hev_sub with ⟨b, hb⟩
    have ha' : (eoACoeff (p ^ (e + 3) * m) : ℤ) = 2 * (a : ℤ) := by
      exact_mod_cast (show eoACoeff (p ^ (e + 3) * m) = 2 * a by
        rw [show e + 3 = e + 1 + 1 + 1 from rfl]; omega)
    have hb' : (eoACoeff (p ^ (e + 1) * m) : ℤ) = 2 * (b : ℤ) := by omega
    have heq_p2 : (eoACoeff (p ^ 2 * (p ^ (e + 3) * m)) : ℤ) =
        2 * (((p : ℤ) + 1) * (a : ℤ) - (p : ℤ) * (b : ℤ)) := by
      linear_combination hrec_sub' + ((p : ℤ) + 1) * ha' - (p : ℤ) * hb'
    have hev_p2n : Even (eoACoeff (p ^ 2 * (p ^ (e + 3) * m))) := by
      rw [Nat.even_iff]; omega
    exact hfour_step ((prime_sq_mul_emod_twelve hp hp5).trans hn) ⟨a, ha⟩ hev_p2n

private lemma eoACoeff_mod_four_eq_two_of_form {p m α : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) (hcop : Nat.Coprime m (6 * p))
    (hn : (2 * p ^ (4 * α + 1) * m ^ 2) % 12 = 2) :
    eoACoeff (2 * p ^ (4 * α + 1) * m ^ 2) % 4 = 2 := by
  have hcop_m6 : Nat.Coprime m 6 := Nat.Coprime.coprime_mul_right_right hcop
  have hcop_mp : Nat.Coprime m p := Nat.Coprime.coprime_mul_left_right hcop
  have hp_ne2 : p ≠ 2 := fun h ↦ by subst h; omega
  have hp_ne3 : p ≠ 3 := fun h ↦ by subst h; omega
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hcop_p6 : Nat.Coprime p 6 := coprime_six_of_prime_ge_five hp hp5
  have h2p12 : (2 * p) % 12 = 2 := by
    have hm2_12 : (2 * m ^ 2) % 12 = 2 := two_mul_sq_emod_twelve_of_coprime_six hcop_m6
    have hp_sq12 : p ^ 2 % 12 = 1 := prime_sq_emod_twelve hp hp5
    have hp4a12 : p ^ (4 * α) % 12 = 1 := by
      rw [show 4 * α = 2 * (2 * α) by ring, pow_mul, Nat.pow_mod, hp_sq12, one_pow]; decide
    have hid : 2 * p ^ (4 * α + 1) * m ^ 2 = p ^ (4 * α) * ((2 * m ^ 2) * p) := by
      rw [pow_succ]; ring
    rw [hid, Nat.mul_mod, hp4a12, one_mul, Nat.mod_mod, Nat.mul_mod, hm2_12] at hn
    rw [Nat.mul_mod]; omega
  have hbase : eoACoeff (2 * p) % 4 = 2 := eoACoeff_two_mul_prime_mod_four_eq_two hp h2p12 hp8
  have hstep_m : ∀ k : ℕ, Nat.Coprime k (6 * p) →
      eoACoeff (2 * p * k ^ 2) % 4 = 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hcop_k
      have hk0 : k ≠ 0 := fun h ↦ by subst h; simp at hcop_k
      by_cases hk1 : k = 1
      · subst hk1; simpa using hbase
      · let q := k.minFac
        have hq : q.Prime := Nat.minFac_prime hk1
        obtain ⟨r, hr_eq⟩ := Nat.minFac_dvd k
        rw [hr_eq] at hcop_k
        have hr0 : r ≠ 0 := fun h ↦ by rw [h, mul_zero] at hr_eq; exact hk0 hr_eq
        have hr_lt : r < k := by
          have := hq.one_lt
          have := Nat.pos_of_ne_zero hr0
          nlinarith
        have hcop_q6p : Nat.Coprime q (6 * p) := Nat.Coprime.coprime_mul_right hcop_k
        have hcop_r6p : Nat.Coprime r (6 * p) := Nat.Coprime.coprime_mul_left hcop_k
        have hcop_q6 : Nat.Coprime q 6 := Nat.Coprime.coprime_mul_right_right hcop_q6p
        have hcop_qp : Nat.Coprime q p := Nat.Coprime.coprime_mul_left_right hcop_q6p
        have hcop_r6 : Nat.Coprime r 6 := Nat.Coprime.coprime_mul_right_right hcop_r6p
        have h2pr12 : (2 * p * r ^ 2) % 12 = 2 := by
          have h2r12 : (2 * r ^ 2) % 12 = 2 := two_mul_sq_emod_twelve_of_coprime_six hcop_r6
          rw [show 2 * p * r ^ 2 = (2 * r ^ 2) * p by ring, Nat.mul_mod, h2r12]
          rw [Nat.mul_mod] at h2p12 ⊢; omega
        have hih := ih r hr_lt hcop_r6p
        have hev_r : Even (eoACoeff (2 * p * r ^ 2)) := by rw [Nat.even_iff]; omega
        by_cases hqr : q ∣ r
        · obtain ⟨s, rfl⟩ := hqr
          have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hr0
          have hs_lt : s < k := by
            have := hq.one_lt
            have := Nat.pos_of_ne_zero hs0
            nlinarith
          have hcop_s6p : Nat.Coprime s (6 * p) := Nat.Coprime.coprime_mul_left hcop_r6p
          have hcop_s6 : Nat.Coprime s 6 := Nat.Coprime.coprime_mul_right_right hcop_s6p
          have h2ps12 : (2 * p * s ^ 2) % 12 = 2 := by
            have h2s12 : (2 * s ^ 2) % 12 = 2 := two_mul_sq_emod_twelve_of_coprime_six hcop_s6
            rw [show 2 * p * s ^ 2 = (2 * s ^ 2) * p by ring, Nat.mul_mod, h2s12]
            rw [Nat.mul_mod] at h2p12 ⊢; omega
          have hih_s := ih s hs_lt hcop_s6p
          have hev_s : Even (eoACoeff (2 * p * s ^ 2)) := by rw [Nat.even_iff]; omega
          have hmod4 := eoACoeff_prime_pow_four_mul_modEq_four hq hcop_q6 h2ps12 hev_s
          rw [hr_eq, show 2 * p * (q * (q * s)) ^ 2 = q ^ 4 * (2 * p * s ^ 2) by ring]
          rw [Nat.ModEq] at hmod4
          omega
        · have hcop_q_all : Nat.Coprime q (6 * (2 * p * r ^ 2)) := by
            have hcop_q23 : Nat.Coprime q (2 * 3) := hcop_q6
            have hcop_q2 : Nat.Coprime q 2 := Nat.Coprime.coprime_mul_right_right hcop_q23
            exact Nat.Coprime.mul_right hcop_q6
              (Nat.Coprime.mul_right (Nat.Coprime.mul_right hcop_q2 hcop_qp)
                ((hq.coprime_iff_not_dvd.mpr hqr).pow_right 2))
          have hmod4 := eoACoeff_prime_sq_mul_modEq_four hq hcop_q_all h2pr12 hev_r
          rw [hr_eq, show 2 * p * (q * r) ^ 2 = q ^ 2 * (2 * p * r ^ 2) by ring]
          rw [Nat.ModEq] at hmod4
          omega
  have hm_res := hstep_m m hcop
  have h2pm12 : (2 * p * m ^ 2) % 12 = 2 := by
    have h2m12 : (2 * m ^ 2) % 12 = 2 := two_mul_sq_emod_twelve_of_coprime_six hcop_m6
    rw [show 2 * p * m ^ 2 = (2 * m ^ 2) * p by ring, Nat.mul_mod, h2m12]
    rw [Nat.mul_mod] at h2p12 ⊢; omega
  have hstep_alpha : ∀ β : ℕ, eoACoeff (2 * p ^ (4 * β + 1) * m ^ 2) % 4 = 2 := by
    intro β
    induction β with
    | zero => simpa using hm_res
    | succ β ih =>
      have hev_b : Even (eoACoeff (2 * p ^ (4 * β + 1) * m ^ 2)) := by rw [Nat.even_iff]; omega
      have hb12 : (2 * p ^ (4 * β + 1) * m ^ 2) % 12 = 2 := by
        have hp_sq12 : p ^ 2 % 12 = 1 := prime_sq_emod_twelve hp hp5
        have hp4b12 : p ^ (4 * β) % 12 = 1 := by
          rw [show 4 * β = 2 * (2 * β) by ring, pow_mul, Nat.pow_mod, hp_sq12, one_pow]; decide
        rw [show 2 * p ^ (4 * β + 1) * m ^ 2 = p ^ (4 * β) * (2 * p * m ^ 2) by
          rw [pow_succ]; ring, Nat.mul_mod, hp4b12, h2pm12]
      have hmod4 := eoACoeff_prime_pow_four_mul_modEq_four hp hcop_p6 hb12 hev_b
      rw [show 2 * p ^ (4 * (β + 1) + 1) * m ^ 2 =
        p ^ 4 * (2 * p ^ (4 * β + 1) * m ^ 2) by
          rw [show 4 * (β + 1) + 1 = 4 + (4 * β + 1) by ring, pow_add]; ring]
      rw [Nat.ModEq] at hmod4
      omega
  exact hstep_alpha α

/-- **Theorem 3.6(ii)** (`\label{thm-A-parity}`, `main.tex` lines 379–384): for $n \equiv 2
\pmod{12}$, $A(n) \equiv 2 \pmod 4$ if and only if $n = 2 p^{4\alpha + 1} m^2$ for some prime
$p \equiv 5, 7 \pmod 8$, integer $\alpha \ge 0$, and $m \ge 1$ with $(m, 6p) = 1$. -/
theorem eoACoeff_mod_four_eq_two_iff {n : ℕ} (hn : n % 12 = 2) :
    eoACoeff n % 4 = 2 ↔
      ∃ (p m α : ℕ), p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧
        Nat.Coprime m (6 * p) ∧ n = 2 * p ^ (4 * α + 1) * m ^ 2 := by
  refine ⟨?_, ?_⟩
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hmod4
      have heven : Even (eoACoeff n) := by rw [Nat.even_iff]; omega
      by_cases hsf : Squarefree n
      · obtain ⟨n₀, rfl⟩ : ∃ n₀, n = 2 * n₀ := ⟨n / 2, by omega⟩
        have hsf0 : Squarefree n₀ := hsf.of_mul_right
        have hprod0 : ∏ p ∈ n₀.primeFactors, p = n₀ :=
          Nat.prod_primeFactors_of_squarefree hsf0
        rcases le_or_gt 2 n₀.primeFactors.card with hge2 | hlt2
        · have hev := eoACoeff_two_mul_prod_mod_four_eq_zero
            (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hge2 (by rwa [hprod0])
          rw [hprod0] at hev
          omega
        · interval_cases hcard : n₀.primeFactors.card
          · rw [Finset.card_eq_zero] at hcard
            rw [hcard, Finset.prod_empty] at hprod0
            rw [← hprod0] at hmod4
            simp at hmod4
          · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard
            have hp : p.Prime := Nat.prime_of_mem_primeFactors (hp_eq ▸ Finset.mem_singleton_self p)
            rw [hp_eq, Finset.prod_singleton] at hprod0
            subst hprod0
            have hp_odd : p % 2 = 1 := by omega
            have hp8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
            have hp8_57 : p % 8 = 5 ∨ p % 8 = 7 := by
              rcases hp8 with h8 | h8 | h8 | h8
              · have := eoACoeff_two_mul_prime_mod_four_eq_zero hp hn (Or.inl h8); omega
              · have := eoACoeff_two_mul_prime_mod_four_eq_zero hp hn (Or.inr h8); omega
              · exact Or.inl h8
              · exact Or.inr h8
            exact ⟨p, 1, 0, hp, hp8_57, Nat.coprime_one_left _, by ring⟩
      · rw [Nat.squarefree_iff_prime_squarefree, not_forall] at hsf
        obtain ⟨q, hq⟩ := hsf
        rw [not_imp, not_not, ← sq] at hq
        obtain ⟨hq_prime, hq2⟩ := hq
        have hq_ne2 : q ≠ 2 := fun h ↦ by subst h; obtain ⟨k, rfl⟩ := hq2; omega
        have hq_ne3 : q ≠ 3 := fun h ↦ by subst h; obtain ⟨k, rfl⟩ := hq2; omega
        have hq_ne4 : q ≠ 4 := fun h ↦ by subst h; revert hq_prime; decide
        have hq5 : 5 ≤ q := by have := hq_prime.two_le; omega
        have hcop_q6 : Nat.Coprime q 6 := coprime_six_of_prime_ge_five hq_prime hq5
        by_cases hq4 : q ^ 4 ∣ n
        · obtain ⟨n', rfl⟩ := hq4
          have hn'12 : n' % 12 = 2 := by rwa [prime_pow_four_mul_emod_twelve hq_prime hq5] at hn
          have hn'0 : n' ≠ 0 := by rintro rfl; simp at hn
          have hn'_lt : n' < q ^ 4 * n' := by
            have : 0 < n' := Nat.pos_of_ne_zero hn'0
            have : 1 < q ^ 4 := one_lt_pow₀ hq_prime.one_lt (by decide)
            nlinarith
          have hmod2 := eoACoeff_prime_pow_four_mul_modEq_two hq_prime hcop_q6 hn'12
          have hev' : Even (eoACoeff n') := by
            rw [Nat.even_iff] at heven ⊢; rw [Nat.ModEq] at hmod2; omega
          have hmod4_step := eoACoeff_prime_pow_four_mul_modEq_four hq_prime hcop_q6 hn'12 hev'
          have hmod4' : eoACoeff n' % 4 = 2 := by rw [Nat.ModEq] at hmod4_step; omega
          obtain ⟨p, m, α, hp, hp8, hcop_m, rfl⟩ := ih n' hn'_lt hn'12 hmod4'
          by_cases hqp : q = p
          · subst hqp
            refine ⟨q, m, α + 1, hq_prime, hp8, hcop_m, ?_⟩
            rw [show 4 * (α + 1) + 1 = 4 + (4 * α + 1) by ring, pow_add]; ring
          · have hcop_q_6p : Nat.Coprime q (6 * p) :=
              Nat.Coprime.mul_right hcop_q6 (hq_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
                hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hdvd))
            exact ⟨p, q ^ 2 * m, α, hp, hp8,
              Nat.Coprime.mul_left (hcop_q_6p.pow_left 2) hcop_m, by ring⟩
        · by_cases hq3 : q ^ 3 ∣ n
          · obtain ⟨n', rfl⟩ := hq3
            have hqn' : ¬ q ∣ n' := fun hdvd ↦ hq4 (by
              obtain ⟨k, rfl⟩ := hdvd; exact ⟨k, by ring⟩)
            have hcop_n' : Nat.Coprime q (6 * n') :=
              Nat.Coprime.mul_right hcop_q6 (hq_prime.coprime_iff_not_dvd.mpr hqn')
            have hqn'12 : (q * n') % 12 = 2 := by
              rwa [show q ^ 3 * n' = q ^ 2 * (q * n') by ring,
                prime_sq_mul_emod_twelve hq_prime hq5] at hn
            obtain ⟨_, hrel⟩ := eoACoeff_prime_cubed_eq_mul_of_coprime hq_prime hcop_n'
            have hev_qn' : Even (eoACoeff (q * n')) :=
              (even_eoACoeff_iff hqn'12).mpr
                (not_exists_two_mul_sq_of_prime_mul_not_dvd hq_prime hq_ne2 hqn')
            have hq_odd : (q : ℤ) % 2 = 1 := by exact_mod_cast prime_odd_of_ge_five hq_prime hq5
            obtain ⟨k, hk⟩ := hev_qn'
            obtain ⟨t, ht⟩ : ∃ t : ℤ, (q : ℤ) + 1 = 2 * t := ⟨((q : ℤ) + 1) / 2, by omega⟩
            have hdvd4 : (4 : ℤ) ∣ (eoACoeff (q ^ 3 * n') : ℤ) := by
              refine ⟨t * (k : ℤ), ?_⟩
              rw [hrel, ht]
              have hk' : (eoACoeff (q * n') : ℤ) = 2 * (k : ℤ) := by omega
              rw [hk']; ring
            have : 4 ∣ eoACoeff (q ^ 3 * n') := by exact_mod_cast hdvd4
            omega
          · obtain ⟨n', rfl⟩ := hq2
            have hqn' : ¬ q ∣ n' := fun hdvd ↦ hq3 (by
              obtain ⟨k, rfl⟩ := hdvd; exact ⟨k, by ring⟩)
            have hcop_n' : Nat.Coprime q (6 * n') :=
              Nat.Coprime.mul_right hcop_q6 (hq_prime.coprime_iff_not_dvd.mpr hqn')
            have hn'12 : n' % 12 = 2 := by rwa [prime_sq_mul_emod_twelve hq_prime hq5] at hn
            have hn'0 : n' ≠ 0 := by rintro rfl; simp at hn
            have hn'_lt : n' < q ^ 2 * n' := by
              have : 0 < n' := Nat.pos_of_ne_zero hn'0
              have : 1 < q ^ 2 := one_lt_pow₀ hq_prime.one_lt (by decide)
              nlinarith
            have hmod2 := eoACoeff_prime_sq_mul_modEq_two hq_prime hcop_n' hn'12
            have hev' : Even (eoACoeff n') := by
              rw [Nat.even_iff] at heven ⊢; rw [Nat.ModEq] at hmod2; omega
            have hmod4_step := eoACoeff_prime_sq_mul_modEq_four hq_prime hcop_n' hn'12 hev'
            have hmod4' : eoACoeff n' % 4 = 2 := by rw [Nat.ModEq] at hmod4_step; omega
            obtain ⟨p, m, α, hp, hp8, hcop_m, rfl⟩ := ih n' hn'_lt hn'12 hmod4'
            have hqp : q ≠ p := by
              rintro rfl
              apply hqn'
              exact dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) 2) (m ^ 2)
            have hcop_q_6p : Nat.Coprime q (6 * p) :=
              Nat.Coprime.mul_right hcop_q6 (hq_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
                hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hdvd))
            exact ⟨p, q * m, α, hp, hp8, Nat.Coprime.mul_left hcop_q_6p hcop_m, by ring⟩
  · rintro ⟨p, m, α, hp, hp8, hcop, rfl⟩
    exact eoACoeff_mod_four_eq_two_of_form hp hp8 hcop hn

end ModuloFourCharacterization

end Papers.arxiv_2110_12682
