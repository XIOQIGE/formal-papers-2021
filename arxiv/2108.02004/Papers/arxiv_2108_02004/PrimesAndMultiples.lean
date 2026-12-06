module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero-Bas, Daniel Nieves-Roldán,
   "The maximum of the complementary of a semigroup with restricted conditions",
   arXiv:2108.02004 (v1), https://arxiv.org/abs/2108.02004. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2108_02004.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primes, Prime Powers, and Multiples of $11$ in $\mathcal{A}$

Formalizes the prime-number and multiplicative-closure propositions of Section 2 of
Antonio Linero-Bas and Daniel Nieves-Roldán, *The maximum of the complementary of a semigroup
with restricted conditions* (`arXiv:2108.02004v1`):

1. **Primes up to $401$ and all primes $p \ge 281$** (`primes_le_401_mem_A_iff`,
   `primes_le_401_mem_A_union_eleven_iff`, `prime_ge_281_mem_A`, Proposition 1, lines 98–100).
2. **Products $pq$ and $p^k q$ for primes $p \in \mathcal{A}$ with $p \ge 43$**
   (`prime_mul_mem_A`, `prime_mul_mem_A_of_ge_33`, `prime_pow_mul_mem_A`,
   Proposition 2, lines 107–113).
3. **Powers and multiples of $11$** (`eleven_pow_mul_mem_A`, `eleven_sq_mul_mem_A`,
   `eleven_mul_mem_A_iff`, `eleven_mul_mem_A_union_eleven_iff`, Proposition 3, lines 139–147, and
   `isGreatest_posMultiplesOfEleven_NA`, Corollary 1, lines 192–193).

## Main declarations

- `primes_le_401_mem_A_iff`, `primes_le_401_mem_A_union_eleven_iff`: exact classification of primes
  $p \le 401$ lying in $\mathcal{A}$ (40 primes) and in $\mathcal{A} \cup \{11\}$ (41 primes).
- `prime_ge_281_mem_A`: every prime $p \ge 281$ belongs to $\mathcal{A}$.
- `prime_mul_mem_A`, `prime_mul_mem_A_of_ge_33`: for a prime $p = 10a + 11b \in \mathcal{A}$ with
  $p \ge 43$ and $q \ge 1$, $pq \in \mathcal{A}$ whenever $aq \ge 12$ and $(b - 2a)q \ge 33$
  (in particular whenever $q \ge 33$; strictly stronger than Proposition 2(a), which also assumes
  $\gcd(p, q) = 1$).
- `prime_pow_mul_mem_A`: for a prime $p \in \mathcal{A}$ with $p \ge 43$, $k \ge 2$, and $q \ge 1$,
  $p^k q \in \mathcal{A}$ (without requiring $\gcd(p, q) = 1$).
- `eleven_pow_mul_mem_A`, `eleven_sq_mul_mem_A`, `eleven_mul_mem_A_iff`: classification of
  numbers $11^k q$ in $\mathcal{A}$.
- `isGreatest_posMultiplesOfEleven_NA`, `eleven_mul_mem_A_of_gt_1320`: $1320$ is the greatest
  positive multiple of $11$ outside $\mathcal{A}$.

## Source correspondence

- Source file `Linero_Bas_Nieves_Roldan_Maximum_of_a_semigroup_complementary.tex`:
  - §2 prime table up to $401$ (lines 88–97): `primes_le_401_mem_A_iff`,
    `primes_le_401_mem_A_union_eleven_iff`, `two_hundred_seventySeven_not_mem_A`,
    `three_hundred_ninetySeven_mem_A`.
  - §2 Proposition 1 (lines 98–100): `prime_ge_281_mem_A`.
  - §2 Proposition 2 (lines 107–113): `prime_mul_mem_A`,
    `prime_mul_mem_A_of_ge_33`, `prime_pow_mul_mem_A`.
  - §2 Proposition 3 (lines 139–147): `eleven_pow_mul_mem_A`,
    `eleven_sq_mul_mem_A`, `eleven_sq_not_mem_A`, `eleven_sq_mul_two_not_mem_A`,
    `eleven_mul_mem_A_iff`, `eleven_mul_mem_A_union_eleven_iff`.
  - §2 Corollary 1 (lines 192–193): `isGreatest_posMultiplesOfEleven_NA`,
    `eleven_mul_mem_A_of_gt_1320`.

## Formalization Notes

- In Proposition 3(c) (lines 144–145) and the Section 2 prime list (line 90), the paper includes
  $q = 1$ (giving $11 \cdot 1 = 11$), which corresponds to $a = 0, b = 1$ and violates $a \ge 1$ in
  the definition of $\mathcal{A}$ (`eleven_not_mem_A`). `primes_le_401_mem_A_iff` and
  `eleven_mul_mem_A_iff` state the exact conditions for $\mathcal{A}$, while
  `primes_le_401_mem_A_union_eleven_iff` and `eleven_mul_mem_A_union_eleven_iff` record the
  paper's statements for $\mathcal{A} \cup \{11\}$; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_02004

private lemma forall_Ico_of_list_all (lo len : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (h : (List.range len).all (fun i => decide (P (lo + i))) = true) :
    ∀ n, lo ≤ n → n < lo + len → P n := by
  intro n hlo hhi
  rw [List.all_eq_true] at h
  have hi : n - lo < len := by omega
  have hp := of_decide_eq_true (h (n - lo) (List.mem_range.mpr hi))
  have hsum : lo + (n - lo) = n := by omega
  rwa [hsum] at hp

/-- Fast Boolean primality test for natural numbers $p \le 1000$ by trial division up to $31$. -/
@[expose] def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ ∀ d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ),
    d * d ≤ p → p % d ≠ 0)

/-- Equivalence between `Nat.Prime p` and `isPrimeB p = true` for $p \le 1000$. -/
theorem prime_iff_isPrimeB {p : ℕ} (hp1000 : p ≤ 1000) :
    Nat.Prime p ↔ isPrimeB p = true := by
  unfold isPrimeB
  rw [decide_eq_true_eq]
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d hdmem hdsq hmod => ?_⟩
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · simp at hdmem
    · nlinarith [hp.two_le]
  · rintro ⟨hp2, hall⟩
    rw [Nat.prime_def_lt']
    refine ⟨hp2, fun m hm2 hmlt hdvd => ?_⟩
    have hcomposite : ∃ q : ℕ, Nat.Prime q ∧ q * q ≤ p ∧ q ∣ p := by
      rcases hdvd with ⟨k, rfl⟩
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k <;> omega
      by_cases hmk : m ≤ k
      · refine ⟨m.minFac, Nat.minFac_prime (by omega), ?_,
          dvd_trans (Nat.minFac_dvd m) ⟨k, rfl⟩⟩
        have h1 : m.minFac ≤ m := Nat.minFac_le (by omega)
        nlinarith
      · refine ⟨k.minFac, Nat.minFac_prime (by omega), ?_,
          dvd_trans (Nat.minFac_dvd k) ⟨m, by ring⟩⟩
        have h1 : k.minFac ≤ k := Nat.minFac_le (by omega)
        nlinarith
    rcases hcomposite with ⟨q, hqprime, hqsq, hqdvd⟩
    have hq33 : q < 33 := by nlinarith
    have hqmem : q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
      have hqlist : ∀ n < 33, isPrimeB n = true →
          n ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
        intro n hn hnb
        have := forall_Ico_of_list_all 0 33
          (fun x => isPrimeB x = true →
            x ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ))
          (by decide) n (by omega) (by omega)
        exact this hnb
      apply hqlist q hq33
      unfold isPrimeB
      rw [decide_eq_true_eq]
      refine ⟨hqprime.two_le, fun d hdmem' hdsq' hmod' => ?_⟩
      rcases hqprime.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod') with rfl | rfl
      · simp at hdmem'
      · nlinarith [hqprime.two_le]
    exact hall q hqmem hqsq (Nat.mod_eq_zero_of_dvd hqdvd)

/-! ### Primes up to $401$ and Proposition 1 (lines 98–100) -/

/-- Exact list of primes $p \le 401$ belonging to $\mathcal{A}$ (40 primes in total; note that
$11 \notin \mathcal{A}$ since $a \ge 1$). -/
theorem primes_le_401_mem_A_iff {p : ℕ} (hp : Nat.Prime p) (hle : p ≤ 401) :
    p ∈ A ↔ p ∈ ({43, 97, 107, 109, 131, 139, 151, 163, 173, 193, 197, 227, 229, 239, 241, 251,
      257, 263, 269, 271, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
      373, 379, 383, 389, 397, 401} : Finset ℕ) := by
  have hpB := (prime_iff_isPrimeB (by omega)).mp hp
  by_cases h200 : p < 201
  · exact forall_Ico_of_list_all 0 201
      (fun n => isPrimeB n = true → (n ∈ A ↔ n ∈ ({43, 97, 107, 109, 131, 139, 151, 163, 173,
        193, 197, 227, 229, 239, 241, 251, 257, 263, 269, 271, 281, 283, 293, 307, 311, 313, 317,
        331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401} : Finset ℕ)))
      (by decide) p (by omega) h200 hpB
  · exact forall_Ico_of_list_all 201 201
      (fun n => isPrimeB n = true → (n ∈ A ↔ n ∈ ({43, 97, 107, 109, 131, 139, 151, 163, 173,
        193, 197, 227, 229, 239, 241, 251, 257, 263, 269, 271, 281, 283, 293, 307, 311, 313, 317,
        331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401} : Finset ℕ)))
      (by decide) p (by omega) (by omega) hpB

/-- Companion version of the Section 2 prime list ($p \le 401$, line 90) for
$\mathcal{A} \cup \{11\}$, matching the source list's encircling of $11$. -/
theorem primes_le_401_mem_A_union_eleven_iff {p : ℕ} (hp : Nat.Prime p) (hle : p ≤ 401) :
    p ∈ A ∪ ({11} : Set ℕ) ↔ p ∈ ({11, 43, 97, 107, 109, 131, 139, 151, 163, 173, 193, 197,
      227, 229, 239, 241, 251, 257, 263, 269, 271, 281, 283, 293, 307, 311, 313, 317, 331, 337,
      347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401} : Finset ℕ) := by
  rw [Set.mem_union, Set.mem_singleton_iff, primes_le_401_mem_A_iff hp hle, or_comm,
    ← Finset.mem_insert]

/-- Explicit non-membership example $277 \notin \mathcal{A}$ from §2. -/
theorem two_hundred_seventySeven_not_mem_A : 277 ∉ A := by
  decide

/-- Explicit membership example $397 = 10 \cdot 10 + 11 \cdot 27 \in \mathcal{A}$ from §2. -/
theorem three_hundred_ninetySeven_mem_A : 397 ∈ A :=
  mem_A_of_witness (a := 10) (b := 27) (by decide) (by omega) (by omega) rfl

/-- **Proposition 1 (lines 98–100)**: Every prime number $p \ge 281$ belongs to
$\mathcal{A}$. -/
theorem prime_ge_281_mem_A {p : ℕ} (hp : Nat.Prime p) (hge : 281 ≤ p) : p ∈ A := by
  by_cases hle : p ≤ 401
  · have hpB := (prime_iff_isPrimeB (by omega)).mp hp
    exact forall_Ico_of_list_all 281 121
      (fun n => isPrimeB n = true → n ∈ A)
      (by decide) p hge (by omega) hpB
  · push Not at hle
    have hnot11 : ¬ 11 ∣ p := by
      intro hdvd
      rcases hp.eq_one_or_self_of_dvd 11 hdvd with h1 | h11 <;> omega
    rcases exists_unique_mod_eleven_residue hnot11 with ⟨m, ⟨hm, _⟩, _⟩
    rw [Finset.mem_Icc] at hm
    set b := (p - 10 * m) / 11
    have hp_eq : p = 10 * m + 11 * b := by omega
    have hcop : Nat.Coprime m b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set d := Nat.gcd m b
      have hd_dvd_p : d ∣ p := by
        rw [hp_eq]
        exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left m b) 10)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right m b) 11)
      rcases hp.eq_one_or_self_of_dvd d hd_dvd_p with h1 | hp_d
      · exact h1
      · have hd_le_m : d ≤ m := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m b)
        omega
    have hb_ge : 2 * m + 1 ≤ b := by omega
    exact mem_A_of_witness hcop hm.1 hb_ge hp_eq

/-! ### Proposition 2 (lines 107–113): products $pq$ and $p^k q$ -/

private lemma coprime_of_dvd_shift_sub_add {d q x y : ℕ} (hx : 11 ≤ x)
    (hqx : q ∣ x) (hqy : q ∣ y) (hd1 : d ∣ x - 11) (hd2 : d ∣ y + 10) :
    Nat.Coprime d q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd d q
  have hg_d : g ∣ d := Nat.gcd_dvd_left d q
  have hg_q : g ∣ q := Nat.gcd_dvd_right d q
  have hg_11 : g ∣ 11 := by
    have hsum : x - 11 + 11 = x := Nat.sub_add_cancel hx
    have hg_sub : g ∣ x - 11 := dvd_trans hg_d hd1
    have hg_x : g ∣ x := dvd_trans hg_q hqx
    rw [← hsum] at hg_x
    exact (Nat.dvd_add_right hg_sub).mp hg_x
  have hg_10 : g ∣ 10 := by
    have hg_add : g ∣ y + 10 := dvd_trans hg_d hd2
    have hg_y : g ∣ y := dvd_trans hg_q hqy
    exact (Nat.dvd_add_right hg_y).mp hg_add
  have hg_gcd : g ∣ Nat.gcd 10 11 := Nat.dvd_gcd hg_10 hg_11
  exact Nat.eq_one_of_dvd_one hg_gcd

private lemma coprime_of_dvd_shift_add_sub {d q x y : ℕ} (hy : 10 ≤ y)
    (hqx : q ∣ x) (hqy : q ∣ y) (hd1 : d ∣ x + 11) (hd2 : d ∣ y - 10) :
    Nat.Coprime d q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd d q
  have hg_d : g ∣ d := Nat.gcd_dvd_left d q
  have hg_q : g ∣ q := Nat.gcd_dvd_right d q
  have hg_11 : g ∣ 11 := by
    have hg_add : g ∣ x + 11 := dvd_trans hg_d hd1
    have hg_x : g ∣ x := dvd_trans hg_q hqx
    exact (Nat.dvd_add_right hg_x).mp hg_add
  have hg_10 : g ∣ 10 := by
    have hsum : y - 10 + 10 = y := Nat.sub_add_cancel hy
    have hg_sub : g ∣ y - 10 := dvd_trans hg_d hd2
    have hg_y : g ∣ y := dvd_trans hg_q hqy
    rw [← hsum] at hg_y
    exact (Nat.dvd_add_right hg_sub).mp hg_y
  have hg_gcd : g ∣ Nat.gcd 10 11 := Nat.dvd_gcd hg_10 hg_11
  exact Nat.eq_one_of_dvd_one hg_gcd

/-- **Proposition 2(a) (lines 107–110)**: If $p = 10a + 11b \in \mathcal{A}$ is prime
with $p \ge 43$, $q \ge 1$, $aq \ge 12$, and $(b - 2a)q \ge 33$, then $pq \in \mathcal{A}$
(strictly stronger than the paper, which also assumes $\gcd(p, q) = 1$). -/
theorem prime_mul_mem_A {p a b q : ℕ} (hp : Nat.Prime p) (hp43 : 43 ≤ p)
    (ha : 1 ≤ a) (hb : 2 * a + 1 ≤ b) (hp_eq : p = 10 * a + 11 * b)
    (hq : 1 ≤ q) (haq : 12 ≤ a * q) (hbq : 2 * (a * q) + 33 ≤ b * q) :
    p * q ∈ A := by
  have haq_pos : 1 ≤ a * q := Nat.mul_pos ha hq
  have h1 : 1 ≤ a * q - 11 := by omega
  have h2 : 2 * (a * q - 11) + 1 ≤ b * q + 10 := by
    have hmul : (2 * a + 1) * q ≤ b * q := Nat.mul_le_mul_right q hb
    rw [Nat.add_mul, Nat.mul_assoc, one_mul] at hmul
    omega
  have heq1 : p * q = 10 * (a * q - 11) + 11 * (b * q + 10) := by
    have h11 : 11 ≤ a * q := by omega
    rw [hp_eq, Nat.add_mul, mul_assoc 10, mul_assoc 11]
    omega
  by_cases hcop1 : Nat.Coprime (a * q - 11) (b * q + 10)
  · exact mem_A_of_witness hcop1 h1 h2 heq1
  · set d₁ := Nat.gcd (a * q - 11) (b * q + 10)
    have hd1_dvd_pq : d₁ ∣ p * q := by
      rw [heq1]
      exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 10)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 11)
    have hd1_cop_q : Nat.Coprime d₁ q :=
      coprime_of_dvd_shift_sub_add (by omega) ⟨a, by ring⟩ ⟨b, by ring⟩
        (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hd1_dvd_p : d₁ ∣ p := hd1_cop_q.dvd_of_dvd_mul_right hd1_dvd_pq
    have hd1_eq_p : d₁ = p := by
      rcases hp.eq_one_or_self_of_dvd d₁ hd1_dvd_p with h1' | hp'
      · exact absurd (Nat.coprime_iff_gcd_eq_one.mpr h1') hcop1
      · exact hp'
    have hp_dvd_sub : p ∣ a * q - 11 := hd1_eq_p ▸ Nat.gcd_dvd_left _ _
    have h1' : 1 ≤ a * q + 11 := by omega
    have h2' : 2 * (a * q + 11) + 1 ≤ b * q - 10 := by omega
    have heq2 : p * q = 10 * (a * q + 11) + 11 * (b * q - 10) := by
      have h10 : 10 ≤ b * q := by omega
      rw [hp_eq, Nat.add_mul, mul_assoc 10, mul_assoc 11]
      omega
    have hcop2 : Nat.Coprime (a * q + 11) (b * q - 10) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set d₂ := Nat.gcd (a * q + 11) (b * q - 10)
      have hd2_dvd_pq : d₂ ∣ p * q := by
        rw [heq2]
        exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 10)
          (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 11)
      have hd2_cop_q : Nat.Coprime d₂ q :=
        coprime_of_dvd_shift_add_sub (by omega) ⟨a, by ring⟩ ⟨b, by ring⟩
          (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hd2_dvd_p : d₂ ∣ p := hd2_cop_q.dvd_of_dvd_mul_right hd2_dvd_pq
      rcases hp.eq_one_or_self_of_dvd d₂ hd2_dvd_p with h1'' | hp_eq_d2
      · exact h1''
      · exfalso
        have hp_dvd_add : p ∣ a * q + 11 := hp_eq_d2 ▸ Nat.gcd_dvd_left _ _
        have hsum22 : a * q - 11 + 22 = a * q + 11 := by omega
        rw [← hsum22] at hp_dvd_add
        have hp_dvd_22 : p ∣ 22 := (Nat.dvd_add_right hp_dvd_sub).mp hp_dvd_add
        have hp_le_22 : p ≤ 22 := Nat.le_of_dvd (by omega) hp_dvd_22
        omega
    exact mem_A_of_witness hcop2 h1' h2' heq2

/-- **Proposition 2(a), specialization $q \ge 33$ (line 110)**: If $p \in \mathcal{A}$
is prime with $p \ge 43$ and $q \ge 33$, then $pq \in \mathcal{A}$ (without requiring
$\gcd(p, q) = 1$). -/
theorem prime_mul_mem_A_of_ge_33 {p q : ℕ} (hp : Nat.Prime p) (hp43 : 43 ≤ p)
    (hpA : p ∈ A) (hq33 : 33 ≤ q) : p * q ∈ A := by
  rcases hpA with ⟨a, b, _, ha, hb, hp_eq⟩
  have haq : 12 ≤ a * q := by
    have := Nat.mul_le_mul_left a hq33
    omega
  have hbq : 2 * (a * q) + 33 ≤ b * q := by
    have h1 := Nat.mul_le_mul_right q hb
    rw [Nat.add_mul, Nat.mul_assoc, one_mul] at h1
    omega
  exact prime_mul_mem_A hp hp43 ha hb hp_eq (by omega) haq hbq

/-- **Proposition 2(b) (line 111)**: If $p \in \mathcal{A}$ is prime with $p \ge 43$,
$k \ge 2$, and $q \ge 1$, then $p^k q \in \mathcal{A}$ (strictly stronger than the paper, which
also assumes $\gcd(p, q) = 1$). -/
theorem prime_pow_mul_mem_A {p k q : ℕ} (hp : Nat.Prime p) (hp43 : 43 ≤ p)
    (hpA : p ∈ A) (hk : 2 ≤ k) (hq : 1 ≤ q) : p ^ k * q ∈ A := by
  rcases hpA with ⟨a, b, _, ha, hb, hp_eq⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hp_pos : 1 ≤ p := hp.pos
  set M := p ^ (m + 1) * q
  have hM_ge : 43 ≤ M := by
    have hp1 : 43 ≤ p ^ (m + 1) := by
      calc 43 ≤ p := hp43
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (m + 1) := Nat.pow_le_pow_right hp_pos (by omega)
    calc 43 = 43 * 1 := by ring
      _ ≤ p ^ (m + 1) * q := Nat.mul_le_mul hp1 hq
  have haM : 11 ≤ a * M := by
    calc 11 ≤ 1 * 43 := by omega
      _ ≤ a * M := Nat.mul_le_mul ha hM_ge
  set a' := a * M - 11
  set b' := b * M + 10
  have ha' : 1 ≤ a' := Nat.le_sub_of_add_le (by
    calc 1 + 11 ≤ 1 * 43 := by omega
      _ ≤ a * M := Nat.mul_le_mul ha hM_ge)
  have hb' : 2 * a' + 1 ≤ b' := by
    have hmul : (2 * a + 1) * M ≤ b * M := Nat.mul_le_mul_right M hb
    rw [Nat.add_mul, Nat.mul_assoc, one_mul] at hmul
    dsimp [a', b']
    omega
  have heq : p ^ (m + 2) * q = 10 * a' + 11 * b' := by
    have hpow : p ^ (m + 2) * q = p * M := by
      dsimp [M]
      rw [pow_succ']
      ring
    rw [hpow, hp_eq, Nat.add_mul, mul_assoc 10, mul_assoc 11]
    dsimp [a', b']
    omega
  have hcop : Nat.Coprime a' b' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd a' b'
    have hd_dvd_pow_q : d ∣ p ^ (m + 2) * q := by
      rw [heq]
      exact Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 10)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 11)
    have hd_cop_q : Nat.Coprime d q :=
      coprime_of_dvd_shift_sub_add haM ⟨a * p ^ (m + 1), by dsimp [M]; ring⟩
        ⟨b * p ^ (m + 1), by dsimp [M]; ring⟩ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hd_dvd_pow : d ∣ p ^ (m + 2) := hd_cop_q.dvd_of_dvd_mul_right hd_dvd_pow_q
    rw [Nat.dvd_prime_pow hp] at hd_dvd_pow
    rcases hd_dvd_pow with ⟨i, hi_le, hi_eq⟩
    rcases i with _ | i
    · simpa using hi_eq
    · exfalso
      have hp_dvd_d : p ∣ d := by
        rw [hi_eq, pow_succ']
        exact dvd_mul_right p (p ^ i)
      have hp_dvd_a' : p ∣ a' := dvd_trans hp_dvd_d (Nat.gcd_dvd_left _ _)
      have hp_dvd_prod : p ∣ a * M := by
        dsimp [M]
        rw [pow_succ']
        exact ⟨a * (p ^ m * q), by ring⟩
      have hsum11 : a' + 11 = a * M := by
        dsimp [a']
        omega
      rw [← hsum11] at hp_dvd_prod
      have hp_dvd_11 : p ∣ 11 := (Nat.dvd_add_right hp_dvd_a').mp hp_dvd_prod
      have hp_le_11 : p ≤ 11 := Nat.le_of_dvd (by omega) hp_dvd_11
      omega
  exact mem_A_of_witness hcop ha' hb' heq

/-! ### Proposition 3 (lines 139–147) and Corollary 1 (lines 192–193):
multiples of $11$ -/

/-- **Proposition 3(a) (line 142)**: $11^k q \in \mathcal{A}$ for all $k \ge 3$ and
all $q \ge 1$ (strictly stronger than the paper, which also assumes $\gcd(11, q) = 1$). -/
theorem eleven_pow_mul_mem_A {k q : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q) : 11 ^ k * q ∈ A := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hpow_ge : 121 ≤ 11 ^ (m + 2) * q := by
    calc 121 = 11 ^ 2 * 1 := by norm_num
      _ ≤ 11 ^ (m + 2) * q := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) hq
  have hcop' : Nat.Coprime 11 (11 ^ (m + 2) * q - 10) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hprime11 : Nat.Prime 11 := by decide
    rcases hprime11.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left 11 _) with h1 | h11
    · exact h1
    · exfalso
      have h11_sub : 11 ∣ 11 ^ (m + 2) * q - 10 := by
        have hg := Nat.gcd_dvd_right 11 (11 ^ (m + 2) * q - 10)
        rw [h11] at hg
        exact hg
      have h11_prod : 11 ∣ 11 ^ (m + 2) * q := by
        rw [pow_succ']
        exact ⟨11 ^ (m + 1) * q, by ring⟩
      have hsum : 11 ^ (m + 2) * q - 10 + 10 = 11 ^ (m + 2) * q := by omega
      rw [← hsum] at h11_prod
      have h11_10 : 11 ∣ 10 := (Nat.dvd_add_right h11_sub).mp h11_prod
      omega
  refine mem_A_of_witness hcop' (by omega) (by omega) ?_
  have hpow : 11 ^ (m + 3) * q = 11 * (11 ^ (m + 2) * q) := by
    rw [pow_succ']
    ring
  omega

/-- **Proposition 3(b) (line 143)**: $11^2 q \in \mathcal{A}$ for all $q \ge 3$ (strictly
stronger than the paper, which also assumes $\gcd(11, q) = 1$), whereas $11^2 \notin \mathcal{A}$
and $11^2 \cdot 2 \notin \mathcal{A}$. -/
theorem eleven_sq_mul_mem_A {q : ℕ} (hq : 3 ≤ q) : 11 ^ 2 * q ∈ A := by
  have hcop' : Nat.Coprime 11 (11 * q - 10) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hprime11 : Nat.Prime 11 := by decide
    rcases hprime11.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left 11 _) with h1 | h11
    · exact h1
    · exfalso
      have h11_sub : 11 ∣ 11 * q - 10 := by
        have hg := Nat.gcd_dvd_right 11 (11 * q - 10)
        rw [h11] at hg
        exact hg
      have h11_prod : 11 ∣ 11 * q := dvd_mul_right 11 q
      have hsum : 11 * q - 10 + 10 = 11 * q := by omega
      rw [← hsum] at h11_prod
      have h11_10 : 11 ∣ 10 := (Nat.dvd_add_right h11_sub).mp h11_prod
      omega
  refine mem_A_of_witness hcop' (by omega) (by omega) ?_
  omega

/-- $11^2 = 121$ does not belong to $\mathcal{A}$. -/
theorem eleven_sq_not_mem_A : 11 ^ 2 ∉ A := by
  decide

/-- $11^2 \cdot 2 = 242$ does not belong to $\mathcal{A}$. -/
theorem eleven_sq_mul_two_not_mem_A : 11 ^ 2 * 2 ∉ A := by
  decide

private lemma eleven_mul_mem_A_iff_exists_j {q : ℕ} (hq : q < 353) :
    11 * q ∈ A ↔
      ∃ j ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ),
        32 * j + 1 ≤ q ∧ Nat.Coprime (11 * j) (q - 10 * j) := by
  constructor
  · rintro ⟨a, b, hcop, ha, hb, heq⟩
    have h11_a : 11 ∣ a := by
      have h11_10a : 11 ∣ 10 * a := ⟨q - b, by omega⟩
      have hcop11 : Nat.Coprime 11 10 := by decide
      exact hcop11.dvd_of_dvd_mul_left h11_10a
    rcases h11_a with ⟨j, rfl⟩
    have hj1 : 1 ≤ j := by omega
    have hj10 : j ≤ 10 := by omega
    refine ⟨j, ?_, by omega, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · have hb_eq : b = q - 10 * j := by omega
      rwa [← hb_eq]
  · rintro ⟨j, hjmem, hjbound, hcop⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hjmem
    exact mem_A_of_witness hcop (by omega) (by omega) (by omega)

/-- **Proposition 3(c) (lines 144–145)**: For $q$ with $\gcd(11, q) = 1$ (hence $q \ge 1$),
$11q \in \mathcal{A}$ if and only if $q \ge 33$ and $q \notin \{43, 54, 76, 120\}$. -/
theorem eleven_mul_mem_A_iff {q : ℕ} (hcop : Nat.Coprime 11 q) :
    11 * q ∈ A ↔ 33 ≤ q ∧ q ∉ ({43, 54, 76, 120} : Finset ℕ) := by
  by_cases hq353 : 353 ≤ q
  · constructor
    · intro _
      refine ⟨by omega, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · intro _
      have hcop121 : Nat.Coprime 121 (q - 110) := by
        have hprime11 : Nat.Prime 11 := by decide
        have h11_sub : Nat.Coprime 11 (q - 110) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          rcases hprime11.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left 11 _) with h1 | h11
          · exact h1
          · exfalso
            have h11_dvd : 11 ∣ q - 110 := by
              have hg := Nat.gcd_dvd_right 11 (q - 110)
              rw [h11] at hg
              exact hg
            have hsum : q - 110 + 110 = q := by omega
            have h11_q' : 11 ∣ q := by
              rw [← hsum]
              exact Nat.dvd_add h11_dvd ⟨10, rfl⟩
            have := Nat.dvd_gcd (dvd_refl 11) h11_q'
            rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at this
            omega
        have : 121 = 11 ^ 2 := by norm_num
        rw [this]
        exact h11_sub.pow_left 2
      exact mem_A_of_witness hcop121 (by omega) (by omega) (by omega)
  · push Not at hq353
    rw [eleven_mul_mem_A_iff_exists_j hq353]
    by_cases hq180 : q < 180
    · exact forall_Ico_of_list_all 0 180
        (fun m => Nat.Coprime 11 m →
          ((∃ j ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ),
              32 * j + 1 ≤ m ∧ Nat.Coprime (11 * j) (m - 10 * j)) ↔
            33 ≤ m ∧ m ∉ ({43, 54, 76, 120} : Finset ℕ)))
        (by decide) q (by omega) hq180 hcop
    · exact forall_Ico_of_list_all 180 173
        (fun m => Nat.Coprime 11 m →
          ((∃ j ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List ℕ),
              32 * j + 1 ≤ m ∧ Nat.Coprime (11 * j) (m - 10 * j)) ↔
            33 ≤ m ∧ m ∉ ({43, 54, 76, 120} : Finset ℕ)))
        (by decide) q (by omega) (by omega) hcop

/-- Companion version of Proposition 3(c) for $\mathcal{A} \cup \{11\}$, matching the source
statement's inclusion of $q = 1$. -/
theorem eleven_mul_mem_A_union_eleven_iff {q : ℕ} (hcop : Nat.Coprime 11 q) :
    11 * q ∈ A ∪ ({11} : Set ℕ) ↔
      q = 1 ∨ (33 ≤ q ∧ q ∉ ({43, 54, 76, 120} : Finset ℕ)) := by
  simp only [Set.mem_union, Set.mem_singleton_iff, eleven_mul_mem_A_iff hcop]
  constructor
  · rintro (hA | h11)
    · right
      exact hA
    · left
      omega
  · rintro (rfl | hcond)
    · right
      rfl
    · left
      exact hcond

private lemma exists_eleven_pow_mul_coprime :
    ∀ n : ℕ, 1 ≤ n → ∃ k r : ℕ, Nat.Coprime 11 r ∧ 1 ≤ r ∧ n = 11 ^ k * r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h11 : 11 ∣ n
    · rcases h11 with ⟨m, rfl⟩
      rcases ih m (by omega) (by omega) with ⟨k, r, hcop, hr, rfl⟩
      exact ⟨k + 1, r, hcop, hr, by rw [pow_succ']; ring⟩
    · refine ⟨0, n, ?_, hn, by simp⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      have hp11 : Nat.Prime 11 := by decide
      rcases hp11.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left 11 n) with h1 | h11'
      · exact h1
      · have hg := Nat.gcd_dvd_right 11 n
        rw [h11'] at hg
        exact absurd hg h11

/-- Every positive multiple of $11$ strictly greater than $1320$ belongs to $\mathcal{A}$. -/
theorem eleven_mul_mem_A_of_gt_1320 {n : ℕ} (hgt : 1320 < 11 * n) : 11 * n ∈ A := by
  have hn : 121 ≤ n := by omega
  rcases exists_eleven_pow_mul_coprime n (by omega) with ⟨k, r, hcop_r, hr_pos, rfl⟩
  rcases k with _ | _ | k
  · simp only [pow_zero, one_mul] at hn ⊢
    rw [eleven_mul_mem_A_iff hcop_r]
    refine ⟨by omega, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · have hr_ge : 11 ≤ r := by
      have : 11 ^ 1 = 11 := pow_one 11
      omega
    have heq : 11 * (11 ^ 1 * r) = 11 ^ 2 * r := by ring
    rw [heq]
    exact eleven_sq_mul_mem_A (by omega)
  · have heq : 11 * (11 ^ (k + 2) * r) = 11 ^ (k + 3) * r := by
      rw [pow_succ']
      ring
    rw [heq]
    exact eleven_pow_mul_mem_A (by omega) hr_pos

/-- **Corollary 1 (lines 192–193)**: $1320 = 11 \cdot 120$ is the greatest positive multiple
of $11$ not belonging to $\mathcal{A}$. -/
theorem isGreatest_posMultiplesOfEleven_NA :
    IsGreatest (posMultiplesOfEleven ∩ NA) 1320 := by
  refine ⟨⟨⟨120, by omega, rfl⟩, ?_⟩, ?_⟩
  · rw [mem_NA_iff]
    decide
  · rintro x ⟨⟨n, _, rfl⟩, hxNA⟩
    rw [mem_NA_iff] at hxNA
    by_contra hgt
    push Not at hgt
    exact hxNA (eleven_mul_mem_A_of_gt_1320 hgt)

end Papers.arxiv_2108_02004
