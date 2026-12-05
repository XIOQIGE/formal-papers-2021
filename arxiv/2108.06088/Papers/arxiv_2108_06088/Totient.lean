module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramesh Prasad Panda, Kamal Lochan Patra,
   Binod Kumar Sahoo, "On the minimum degree of power graphs of finite nilpotent groups",
   arXiv:2108.06088v1, https://arxiv.org/abs/2108.06088, DOI:
   https://doi.org/10.1080/00927872.2022.2098968. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Data.Nat.Totient

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith

/-!
# Euler Totient Inequalities and Prime-Power Arithmetic

Euler totient identities, multiplicative formulas on finite sets of primes, and prime-power
difference factorizations needed for the study of minimum degrees of power graphs of finite
nilpotent groups in `main.tex`.

## Main declarations

- **Prime-power product identities**:
  - `Papers.arxiv_2108_06088.totient_prod_primes`
  - `Papers.arxiv_2108_06088.totient_prod_prime_pow_eq_prod_totient`
  - `Papers.arxiv_2108_06088.totient_prod_prime_pow_eq_prod_sub`
  - `Papers.arxiv_2108_06088.totient_prod_prime_pow`
  - `Papers.arxiv_2108_06088.prod_prime_pow_eq_mul_radical`
  - `Papers.arxiv_2108_06088.two_mul_totient_prod_prime_pow_ge`
  - `Papers.arxiv_2108_06088.two_mul_totient_prod_prime_pow_gt`
- **Euler totient inequalities on finite sets of primes**:
  - `Papers.arxiv_2108_06088.card_add_one_mul_totient_prod_primes_ge`
  - `Papers.arxiv_2108_06088.card_add_one_mul_totient_prod_primes_eq_iff`
  - `Papers.arxiv_2108_06088.two_mul_totient_prod_primes_ge_of_min_ge`
  - `Papers.arxiv_2108_06088.two_mul_totient_prod_primes_eq_of_min_ge_iff`
  - `Papers.arxiv_2108_06088.two_mul_totient_prod_primes_strict_of_ssubset`
  - `Papers.arxiv_2108_06088.two_mul_totient_prod_primes_of_subset`
  - `Papers.arxiv_2108_06088.two_not_mem_of_two_mul_totient_prod_primes_ge`
  - `Papers.arxiv_2108_06088.three_le_of_forall_erase_two_mul_totient_ge`
  - `Papers.arxiv_2108_06088.two_mul_totient_prime_ge`
  - `Papers.arxiv_2108_06088.three_mul_totient_prod_two_primes_ge`
  - `Papers.arxiv_2108_06088.two_mul_totient_prod_two_odd_primes_gt`
- **Prime-power difference and geometric-sum helpers**:
  - `Papers.arxiv_2108_06088.prime_pow_sub_eq_totient_mul_geomSum`
  - `Papers.arxiv_2108_06088.prime_add_one_le_geomSum_of_lt`
  - `Papers.arxiv_2108_06088.one_le_geomSum`

## Source correspondence

Covers Section 1.2 (`lines 76–86`) and the arithmetic inequalities cited in Sections 1.4–5
(`line 122`, `line 216`, `line 221`, `line 259`, `line 317`, `line 478`) of
`main.tex` (`arXiv:2108.06088v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06088

/-! ### Prime-power product identities -/

private lemma coprime_pow_prod_prime_pow {p : ℕ} {S : Finset ℕ} {e : ℕ → ℕ}
    (hp : p.Prime) (hpS : p ∉ S) (hS : ∀ q ∈ S, q.Prime) :
    Nat.Coprime (p ^ e p) (∏ q ∈ S, q ^ e q) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert q S hqS ih =>
    have hq : q.Prime := hS q (Finset.mem_insert_self q S)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
    have hpS' : p ∉ S := fun h ↦ hpS (Finset.mem_insert_of_mem h)
    have hne : p ≠ q := fun h ↦ hpS (h ▸ Finset.mem_insert_self q S)
    rw [Finset.prod_insert hqS]
    exact (((Nat.coprime_primes hp hq).mpr hne).pow (e p) (e q)).mul_right (ih hpS' hS')

/-- Euler's totient of a product of powers of distinct primes equals the product of the totients
of the individual prime powers. -/
theorem totient_prod_prime_pow_eq_prod_totient {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p ^ e p).totient = ∏ p ∈ S, (p ^ e p).totient := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
      Nat.totient_mul (coprime_pow_prod_prime_pow hp hpS hS'), ih hS']

/-- Euler's totient of a product of distinct primes equals `∏ p ∈ S, (p - 1)`. -/
theorem totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  have h := totient_prod_prime_pow_eq_prod_totient (S := S) (e := fun _ ↦ 1) hS
  simp only [pow_one] at h
  rw [h]
  exact Finset.prod_congr rfl fun p hp ↦ Nat.totient_prime (hS p hp)

/-- Euler's totient of a product of positive prime powers equals
`∏ p ∈ S, (p ^ e p - p ^ (e p - 1))`. -/
theorem totient_prod_prime_pow_eq_prod_sub {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p) :
    (∏ p ∈ S, p ^ e p).totient = ∏ p ∈ S, (p ^ e p - p ^ (e p - 1)) := by
  rw [totient_prod_prime_pow_eq_prod_totient hS]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpos : 0 < e p := he p hp
  rw [Nat.totient_prime_pow (hS p hp) hpos, mul_tsub, mul_one, ← pow_succ,
    Nat.sub_add_cancel hpos]

/-- Euler's totient of a product of positive prime powers factors as the product of the lowered
prime powers times the totient of the radical. -/
theorem totient_prod_prime_pow {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p) :
    (∏ p ∈ S, p ^ e p).totient = (∏ p ∈ S, p ^ (e p - 1)) * (∏ p ∈ S, p).totient := by
  rw [totient_prod_prime_pow_eq_prod_totient hS, totient_prod_primes hS, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp ↦ Nat.totient_prime_pow (hS p hp) (he p hp)

/-- A product of positive prime powers factors as the lowered prime-power product times the
radical. -/
theorem prod_prime_pow_eq_mul_radical {S : Finset ℕ} {e : ℕ → ℕ} (he : ∀ p ∈ S, 1 ≤ e p) :
    ∏ p ∈ S, p ^ e p = (∏ p ∈ S, p ^ (e p - 1)) * ∏ p ∈ S, p := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [← pow_succ, Nat.sub_add_cancel (he p hp)]

/-- The inequality `∏ p ∈ S, p ≤ 2 * φ(∏ p ∈ S, p)` lifts to arbitrary positive prime-power
exponents. -/
theorem two_mul_totient_prod_prime_pow_ge {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p)
    (h : ∏ p ∈ S, p ≤ 2 * (∏ p ∈ S, p).totient) :
    ∏ p ∈ S, p ^ e p ≤ 2 * (∏ p ∈ S, p ^ e p).totient := by
  rw [totient_prod_prime_pow hS he, prod_prime_pow_eq_mul_radical he, mul_left_comm]
  exact Nat.mul_le_mul_left _ h

/-- The strict inequality `∏ p ∈ S, p < 2 * φ(∏ p ∈ S, p)` lifts to arbitrary positive
prime-power exponents. -/
theorem two_mul_totient_prod_prime_pow_gt {S : Finset ℕ} {e : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime) (he : ∀ p ∈ S, 1 ≤ e p)
    (h : ∏ p ∈ S, p < 2 * (∏ p ∈ S, p).totient) :
    ∏ p ∈ S, p ^ e p < 2 * (∏ p ∈ S, p ^ e p).totient := by
  rw [totient_prod_prime_pow hS he, prod_prime_pow_eq_mul_radical he, mul_left_comm]
  have hpos : 0 < ∏ p ∈ S, p ^ (e p - 1) :=
    Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _
  exact Nat.mul_lt_mul_of_pos_left h hpos

/-! ### Euler totient inequalities on finite sets of primes -/

private lemma prod_primes_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < ∏ p ∈ S, p :=
  Finset.prod_pos fun p hp ↦ (hS p hp).pos

private lemma prod_primes_sub_one_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, (p - 1) :=
  Finset.prod_pos fun p hp ↦ Nat.sub_pos_of_lt (hS p hp).one_lt

private lemma card_add_one_le_max_of_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hne : S.Nonempty) :
    S.card + 1 ≤ S.max' hne := by
  have hsub : S ⊆ Finset.Icc 2 (S.max' hne) := fun p hp ↦
    Finset.mem_Icc.mpr ⟨(hS p hp).two_le, Finset.le_max' S p hp⟩
  have hcard : S.card ≤ (Finset.Icc 2 (S.max' hne)).card := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have h2 : 2 ≤ S.max' hne := (hS _ (Finset.max'_mem S hne)).two_le
  omega

private lemma card_add_one_lt_max_of_primes_of_three_le_card {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hcard : 3 ≤ S.card) :
    S.card + 1 < S.max' (Finset.card_pos.mp (by omega)) := by
  set hne : S.Nonempty := Finset.card_pos.mp (by omega)
  set m := S.max' hne
  have hm_ge : S.card + 1 ≤ m := card_add_one_le_max_of_primes hS hne
  have h4_mem_Icc : 4 ∈ Finset.Icc 2 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h4_not_mem : 4 ∉ S := fun h4 ↦ by
    have hp4 := hS 4 h4
    exact absurd hp4 (by decide)
  have hsub : S ⊆ (Finset.Icc 2 m).erase 4 := fun p hp ↦
    Finset.mem_erase.mpr ⟨fun h ↦ h4_not_mem (h ▸ hp),
      Finset.mem_Icc.mpr ⟨(hS p hp).two_le, Finset.le_max' S p hp⟩⟩
  have hc : S.card ≤ ((Finset.Icc 2 m).erase 4).card := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem h4_mem_Icc, Nat.card_Icc] at hc
  omega

private lemma prod_sub_one_step {a b p k : ℕ} (hk : k + 1 ≤ p) (h : a ≤ k * b) :
    a * p ≤ (k + 1) * (b * (p - 1)) := by
  have h1 : k * p ≤ (k + 1) * (p - 1) := by
    have hp1 : 1 ≤ p := by omega
    zify [hp1]
    nlinarith
  calc
    a * p ≤ (k * b) * p := Nat.mul_le_mul_right p h
    _ = b * (k * p) := by ring
    _ ≤ b * ((k + 1) * (p - 1)) := Nat.mul_le_mul_left b h1
    _ = (k + 1) * (b * (p - 1)) := by ring

private lemma prod_sub_one_step_lt {a b p k : ℕ} (hb : 0 < b) (hk : k + 1 < p) (h : a ≤ k * b) :
    a * p < (k + 1) * (b * (p - 1)) := by
  have h1 : k * p < (k + 1) * (p - 1) := by
    have hp1 : 1 ≤ p := by omega
    zify [hp1]
    nlinarith
  calc
    a * p ≤ (k * b) * p := Nat.mul_le_mul_right p h
    _ = b * (k * p) := by ring
    _ < b * ((k + 1) * (p - 1)) := Nat.mul_lt_mul_of_pos_left h1 hb
    _ = (k + 1) * (b * (p - 1)) := by ring

/-- For any finite set `S` of primes, `∏ p ∈ S, p ≤ (S.card + 1) * φ(∏ p ∈ S, p)`. -/
theorem card_add_one_mul_totient_prod_primes_ge {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, p ≤ (S.card + 1) * (∏ p ∈ S, p).totient := by
  rw [totient_prod_primes hS]
  induction hcard : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    set T := S.erase m
    have hT_card : T.card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      omega
    have hT_primes : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_of_mem_erase hp)
    have hT := ih hT_primes hT_card
    have hm_ge : k + 2 ≤ m := by
      have := card_add_one_le_max_of_primes hS hne
      omega
    rw [← Finset.mul_prod_erase S (fun p ↦ p) hm_mem,
      ← Finset.mul_prod_erase S (fun p ↦ p - 1) hm_mem]
    rw [mul_comm m _, mul_comm (m - 1) _]
    exact prod_sub_one_step (k := k + 1) hm_ge hT

private lemma card_add_one_mul_totient_prod_primes_lt_of_three_le_card {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hcard : 3 ≤ S.card) :
    ∏ p ∈ S, p < (S.card + 1) * (∏ p ∈ S, p).totient := by
  rw [totient_prod_primes hS]
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  set m := S.max' hne
  have hm_mem : m ∈ S := Finset.max'_mem S hne
  set T := S.erase m
  have hT_primes : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_of_mem_erase hp)
  have hT_card : T.card + 1 = S.card := by
    rw [Finset.card_erase_of_mem hm_mem]
    omega
  have hT : ∏ p ∈ T, p ≤ (T.card + 1) * ∏ p ∈ T, (p - 1) := by
    rw [← totient_prod_primes hT_primes]
    exact card_add_one_mul_totient_prod_primes_ge hT_primes
  have hm_gt : S.card + 1 < m := card_add_one_lt_max_of_primes_of_three_le_card hS hcard
  have hT_pos : 0 < ∏ p ∈ T, (p - 1) := prod_primes_sub_one_pos hT_primes
  rw [← Finset.mul_prod_erase S (fun p ↦ p) hm_mem,
    ← Finset.mul_prod_erase S (fun p ↦ p - 1) hm_mem]
  rw [mul_comm m _, mul_comm (m - 1) _, ← hT_card]
  have hm_gt' : T.card + 1 + 1 < m := by omega
  exact prod_sub_one_step_lt hT_pos hm_gt' hT

/-- For a nonempty finite set `S` of primes, equality
`∏ p ∈ S, p = (S.card + 1) * φ(∏ p ∈ S, p)` holds if and only if `S = {2}` or `S = {2, 3}`. -/
theorem card_add_one_mul_totient_prod_primes_eq_iff {S : Finset ℕ}
    (hne : S.Nonempty) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, p = (S.card + 1) * (∏ p ∈ S, p).totient ↔ S = {2} ∨ S = {2, 3} := by
  constructor
  · intro heq
    have hcard_lt : S.card < 3 := by
      by_contra hge
      push Not at hge
      exact (card_add_one_mul_totient_prod_primes_lt_of_three_le_card hS hge).ne heq
    have hcard_pos : 0 < S.card := Finset.card_pos.mpr hne
    have hcases : S.card = 1 ∨ S.card = 2 := by omega
    rcases hcases with hc1 | hc2
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc1
      have hp : p.Prime := hS p (Finset.mem_singleton_self p)
      have hp2_le : 2 ≤ p := hp.two_le
      rw [totient_prod_primes hS] at heq
      simp only [Finset.prod_singleton, Finset.card_singleton] at heq
      have hp2 : p = 2 := by omega
      left
      simp [hp2]
    · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp hc2
      have hp : p.Prime := hS p (by simp)
      have hq : q.Prime := hS q (by simp)
      rw [totient_prod_primes hS] at heq
      rw [Finset.prod_pair hpq, Finset.prod_pair hpq, Finset.card_pair hpq] at heq
      have hp2 : 2 ≤ p := hp.two_le
      have hq2 : 2 ≤ q := hq.two_le
      have hmul : 2 * p * q + 3 = 3 * p + 3 * q := by
        zify [hp.one_lt.le, hq.one_lt.le] at heq
        linarith
      have hpq_case : (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) := by
        by_cases hp_eq : p = 2
        · subst hp_eq
          left
          exact ⟨rfl, by omega⟩
        · by_cases hq_eq : q = 2
          · subst hq_eq
            right
            exact ⟨by omega, rfl⟩
          · have hp3 : 3 ≤ p := by omega
            have hq3 : 3 ≤ q := by omega
            nlinarith
      right
      rcases hpq_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ext x
        simp [or_comm]
  · rintro (rfl | rfl)
    · rw [totient_prod_primes hS]
      simp
    · rw [totient_prod_primes hS]
      norm_num

private lemma mul_prod_le_add_card_mul_prod_sub_one {S : Finset ℕ} {a : ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hmin : ∀ p ∈ S, a + 1 ≤ p) :
    a * ∏ p ∈ S, p ≤ (a + S.card) * ∏ p ∈ S, (p - 1) := by
  induction hcard : S.card generalizing S with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    set T := S.erase m
    have hT_card : T.card = k := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      omega
    have hT_primes : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_of_mem_erase hp)
    have hT_min : ∀ p ∈ T, a + 1 ≤ p := fun p hp ↦ hmin p (Finset.mem_of_mem_erase hp)
    have hT := ih hT_primes hT_min hT_card
    have hm_ge : a + k + 1 ≤ m := by
      have hsub : S ⊆ Finset.Icc (a + 1) m := fun p hp ↦
        Finset.mem_Icc.mpr ⟨hmin p hp, Finset.le_max' S p hp⟩
      have hc : S.card ≤ (Finset.Icc (a + 1) m).card := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hc
      have hmin_m : a + 1 ≤ m := hmin m hm_mem
      omega
    rw [← Finset.mul_prod_erase S (fun p ↦ p) hm_mem,
      ← Finset.mul_prod_erase S (fun p ↦ p - 1) hm_mem]
    rw [mul_comm m _, mul_comm (m - 1) _, ← mul_assoc]
    have hstep := prod_sub_one_step (a := a * ∏ p ∈ T, p) (b := ∏ p ∈ T, (p - 1))
      (p := m) (k := a + k) hm_ge hT
    simpa [Nat.add_assoc] using hstep

/-- If `S` is a nonempty finite set of primes with `S.card + 1 ≤ p` for every `p ∈ S`, then
`∏ p ∈ S, p ≤ 2 * φ(∏ p ∈ S, p)`. -/
theorem two_mul_totient_prod_primes_ge_of_min_ge {S : Finset ℕ}
    (hne : S.Nonempty) (hS : ∀ p ∈ S, p.Prime) (hmin : ∀ p ∈ S, S.card + 1 ≤ p) :
    ∏ p ∈ S, p ≤ 2 * (∏ p ∈ S, p).totient := by
  rw [totient_prod_primes hS]
  have h := mul_prod_le_add_card_mul_prod_sub_one hS hmin
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  have h2 : S.card * ∏ p ∈ S, p ≤ S.card * (2 * ∏ p ∈ S, (p - 1)) := by
    calc
      S.card * ∏ p ∈ S, p ≤ (S.card + S.card) * ∏ p ∈ S, (p - 1) := h
      _ = S.card * (2 * ∏ p ∈ S, (p - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left h2 hpos

/-- Under the hypotheses of `two_mul_totient_prod_primes_ge_of_min_ge`, equality
`∏ p ∈ S, p = 2 * φ(∏ p ∈ S, p)` holds if and only if `S = {2}`. -/
theorem two_mul_totient_prod_primes_eq_of_min_ge_iff {S : Finset ℕ}
    (hne : S.Nonempty) (hS : ∀ p ∈ S, p.Prime) (hmin : ∀ p ∈ S, S.card + 1 ≤ p) :
    ∏ p ∈ S, p = 2 * (∏ p ∈ S, p).totient ↔ S = {2} := by
  constructor
  · intro heq
    by_cases hc1 : S.card = 1
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc1
      have hp : p.Prime := hS p (Finset.mem_singleton_self p)
      have hp2_le : 2 ≤ p := hp.two_le
      rw [totient_prod_primes hS] at heq
      simp only [Finset.prod_singleton] at heq
      have hp2 : p = 2 := by omega
      simp [hp2]
    · exfalso
      have hcard_ge : 2 ≤ S.card := by
        have := Finset.card_pos.mpr hne
        omega
      set m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      set T := S.erase m
      have hT_primes : ∀ p ∈ T, p.Prime := fun p hp ↦ hS p (Finset.mem_of_mem_erase hp)
      have hT_min : ∀ p ∈ T, S.card + 1 ≤ p := fun p hp ↦ hmin p (Finset.mem_of_mem_erase hp)
      have hT_card : T.card + 1 = S.card := by
        rw [Finset.card_erase_of_mem hm_mem]
        omega
      have hT := mul_prod_le_add_card_mul_prod_sub_one hT_primes hT_min
      -- Show `2 * S.card < m`: `S ⊆ Icc (S.card + 1) m`, and since `S.card ≥ 2`,
      -- every element of `S` is an odd prime (`≥ 3`), while `Icc (S.card + 1) (2 * S.card)`
      -- contains at least one even number `≥ 4`, hence not prime, so `S.card ≤ m - S.card - 1`.
      have hm_gt : S.card + T.card + 1 < m := by
        have hmin_ge3 : ∀ p ∈ S, 3 ≤ p := fun p hp ↦ by
          have := hmin p hp
          omega
        have hsub_Icc : S ⊆ Finset.Icc (S.card + 1) m := fun p hp ↦
          Finset.mem_Icc.mpr ⟨hmin p hp, Finset.le_max' S p hp⟩
        have hm_ge : 2 * S.card ≤ m := by
          have hc : S.card ≤ (Finset.Icc (S.card + 1) m).card := Finset.card_le_card hsub_Icc
          rw [Nat.card_Icc] at hc
          have hmin_m : S.card + 1 ≤ m := hmin m hm_mem
          omega
        -- `2 * S.card` is even and at least `4`, hence lies in `[S.card + 1, m]` and is not prime.
        have he_not_mem : 2 * S.card ∉ S := fun hmem ↦ by
          have hpr := hS (2 * S.card) hmem
          have h2dvd : 2 ∣ 2 * S.card := dvd_mul_right 2 S.card
          rcases hpr.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
          · omega
          · omega
        have he_mem_Icc : 2 * S.card ∈ Finset.Icc (S.card + 1) m :=
          Finset.mem_Icc.mpr ⟨by omega, hm_ge⟩
        have hsub_erase : S ⊆ (Finset.Icc (S.card + 1) m).erase (2 * S.card) := fun p hp ↦
          Finset.mem_erase.mpr ⟨fun h ↦ he_not_mem (h ▸ hp), hsub_Icc hp⟩
        have hc : S.card ≤ ((Finset.Icc (S.card + 1) m).erase (2 * S.card)).card :=
          Finset.card_le_card hsub_erase
        rw [Finset.card_erase_of_mem he_mem_Icc, Nat.card_Icc] at hc
        omega
      have hT_pos : 0 < ∏ p ∈ T, (p - 1) := prod_primes_sub_one_pos hT_primes
      have hlt := prod_sub_one_step_lt (a := S.card * ∏ p ∈ T, p) (b := ∏ p ∈ T, (p - 1))
        (p := m) (k := S.card + T.card) hT_pos hm_gt hT
      have hlt' : S.card * ∏ p ∈ S, p < S.card * (2 * ∏ p ∈ S, (p - 1)) := by
        rw [← Finset.mul_prod_erase S (fun p ↦ p) hm_mem,
          ← Finset.mul_prod_erase S (fun p ↦ p - 1) hm_mem]
        rw [mul_comm m _, mul_comm (m - 1) _]
        have hcoeff : S.card + T.card + 1 = 2 * S.card := by omega
        calc
          S.card * ((∏ p ∈ T, p) * m) = S.card * (∏ p ∈ T, p) * m := by ring
          _ < (S.card + T.card + 1) * ((∏ p ∈ T, (p - 1)) * (m - 1)) := hlt
          _ = S.card * (2 * ((∏ p ∈ T, (p - 1)) * (m - 1))) := by
            rw [hcoeff]
            ring
      rw [totient_prod_primes hS] at heq
      rw [heq] at hlt'
      exact lt_irrefl _ hlt'
  · rintro rfl
    rw [totient_prod_primes hS]
    simp

/-- If `∏ p ∈ S, p ≤ 2 * φ(∏ p ∈ S, p)` for a finite set `S` of primes, then the strict
inequality `∏ p ∈ I, p < 2 * φ(∏ p ∈ I, p)` holds for every proper subset `I ⊂ S`. -/
theorem two_mul_totient_prod_primes_strict_of_ssubset {I S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hI : I ⊂ S) (h : ∏ p ∈ S, p ≤ 2 * (∏ p ∈ S, p).totient) :
    ∏ p ∈ I, p < 2 * (∏ p ∈ I, p).totient := by
  have hI_sub : I ⊆ S := hI.subset
  have hI_primes : ∀ p ∈ I, p.Prime := fun p hp ↦ hS p (hI_sub hp)
  have hD_primes : ∀ p ∈ S \ I, p.Prime := fun p hp ↦ hS p (Finset.sdiff_subset hp)
  have hD_ne : (S \ I).Nonempty := Finset.sdiff_nonempty.mpr hI.not_subset
  rw [totient_prod_primes hS] at h
  rw [totient_prod_primes hI_primes]
  have hprodS : ∏ p ∈ S, p = (∏ p ∈ I, p) * (∏ p ∈ S \ I, p) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hI_sub]
  have hprodS_sub : ∏ p ∈ S, (p - 1) = (∏ p ∈ I, (p - 1)) * (∏ p ∈ S \ I, (p - 1)) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hI_sub]
  have hD_lt : ∏ p ∈ S \ I, (p - 1) < ∏ p ∈ S \ I, p := by
    obtain ⟨q, hq⟩ := hD_ne
    rw [← Finset.mul_prod_erase (S \ I) (fun p ↦ p - 1) hq,
      ← Finset.mul_prod_erase (S \ I) (fun p ↦ p) hq]
    have hq_lt : q - 1 < q := Nat.sub_lt (hD_primes q hq).pos Nat.one_pos
    have hrest_le : ∏ p ∈ (S \ I).erase q, (p - 1) ≤ ∏ p ∈ (S \ I).erase q, p :=
      Finset.prod_le_prod fun p _ ↦ Nat.sub_le p 1
    have hrest_pos : 0 < ∏ p ∈ (S \ I).erase q, p :=
      prod_primes_pos fun p hp ↦ hD_primes p (Finset.mem_of_mem_erase hp)
    calc
      (q - 1) * ∏ p ∈ (S \ I).erase q, (p - 1)
        ≤ (q - 1) * ∏ p ∈ (S \ I).erase q, p := Nat.mul_le_mul_left _ hrest_le
      _ < q * ∏ p ∈ (S \ I).erase q, p := Nat.mul_lt_mul_of_pos_right hq_lt hrest_pos
  have hD_pos : 0 < ∏ p ∈ S \ I, p := prod_primes_pos hD_primes
  have hI_sub_pos : 0 < ∏ p ∈ I, (p - 1) := prod_primes_sub_one_pos hI_primes
  have hlt : (∏ p ∈ I, p) * (∏ p ∈ S \ I, p) < (2 * ∏ p ∈ I, (p - 1)) * (∏ p ∈ S \ I, p) := by
    calc
      (∏ p ∈ I, p) * (∏ p ∈ S \ I, p) = ∏ p ∈ S, p := hprodS.symm
      _ ≤ 2 * ∏ p ∈ S, (p - 1) := h
      _ = (2 * ∏ p ∈ I, (p - 1)) * (∏ p ∈ S \ I, (p - 1)) := by rw [hprodS_sub]; ring
      _ < (2 * ∏ p ∈ I, (p - 1)) * (∏ p ∈ S \ I, p) :=
        Nat.mul_lt_mul_of_pos_left hD_lt (by positivity)
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- If `∏ p ∈ S, p ≤ 2 * φ(∏ p ∈ S, p)` for a finite set `S` of primes, then the same inequality
holds for every subset `I ⊆ S`. -/
theorem two_mul_totient_prod_primes_of_subset {I S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hI : I ⊆ S) (h : ∏ p ∈ S, p ≤ 2 * (∏ p ∈ S, p).totient) :
    ∏ p ∈ I, p ≤ 2 * (∏ p ∈ I, p).totient := by
  by_cases heq : I = S
  · subst heq
    exact h
  · exact (two_mul_totient_prod_primes_strict_of_ssubset hS (hI.ssubset_of_ne heq) h).le

/-- If `S` is a finite set of at least two primes with `∏ p ∈ S, p ≤ 2 * φ(∏ p ∈ S, p)`, then
`2 ∉ S`. -/
theorem two_not_mem_of_two_mul_totient_prod_primes_ge {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hcard : 2 ≤ S.card)
    (h : ∏ p ∈ S, p ≤ 2 * (∏ p ∈ S, p).totient) :
    2 ∉ S := by
  intro h2
  have hsub : ({2} : Finset ℕ) ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr h2, fun heq ↦ ?_⟩
    rw [← heq] at hcard
    simp at hcard
  have hlt := two_mul_totient_prod_primes_strict_of_ssubset hS hsub h
  norm_num at hlt

/-- If `S` is a finite set of at least three primes such that every single-element deletion
`S.erase l` satisfies `∏ p ∈ S.erase l, p ≤ 2 * φ(∏ p ∈ S.erase l, p)`, then every prime in `S`
is at least `3`. -/
theorem three_le_of_forall_erase_two_mul_totient_ge {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hcard : 3 ≤ S.card)
    (h : ∀ l ∈ S, ∏ p ∈ S.erase l, p ≤ 2 * (∏ p ∈ S.erase l, p).totient) :
    ∀ p ∈ S, 3 ≤ p := by
  intro p hp
  have hp2 : 2 ≤ p := (hS p hp).two_le
  by_contra hlt
  have hp_eq : p = 2 := by omega
  subst hp_eq
  have hne : (S.erase 2).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp]
    omega
  obtain ⟨l, hl⟩ := hne
  have hl_ne : l ≠ 2 := (Finset.mem_erase.mp hl).1
  have hl_mem : l ∈ S := (Finset.mem_erase.mp hl).2
  have hE_primes : ∀ q ∈ S.erase l, q.Prime := fun q hq ↦ hS q (Finset.mem_of_mem_erase hq)
  have hE_card : 2 ≤ (S.erase l).card := by
    rw [Finset.card_erase_of_mem hl_mem]
    omega
  have h2_not : 2 ∉ S.erase l :=
    two_not_mem_of_two_mul_totient_prod_primes_ge hE_primes hE_card (h l hl_mem)
  exact h2_not (Finset.mem_erase.mpr ⟨hl_ne.symm, hp⟩)

/-- Every prime `p` satisfies `p ≤ 2 * φ(p)`. -/
theorem two_mul_totient_prime_ge {p : ℕ} (hp : p.Prime) : p ≤ 2 * p.totient := by
  rw [Nat.totient_prime hp]
  have := hp.two_le
  omega

/-- Any two distinct primes `p` and `q` satisfy `p * q ≤ 3 * φ(p * q)`. -/
theorem three_mul_totient_prod_two_primes_ge {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    p * q ≤ 3 * (p * q).totient := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hq1 : 1 ≤ q := hq.one_lt.le
  by_cases hpe : p = 2
  · subst hpe
    have hq3 : 3 ≤ q := by omega
    zify [hq1]
    linarith
  · by_cases hqe : q = 2
    · subst hqe
      have hp3 : 3 ≤ p := by omega
      zify [hp1]
      linarith
    · have hp3 : 3 ≤ p := by omega
      have hq3 : 3 ≤ q := by omega
      zify [hp1, hq1]
      nlinarith

/-- Any two distinct odd primes `p` and `q` satisfy `p * q < 2 * φ(p * q)`. -/
theorem two_mul_totient_prod_two_odd_primes_gt {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p ≠ q) :
    p * q < 2 * (p * q).totient := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  by_cases hpe : p = 3
  · subst hpe
    have hq5 : 5 ≤ q := by
      have : q ≠ 4 := fun h ↦ absurd (h ▸ hq) (by decide)
      omega
    zify [hq1]
    linarith
  · by_cases hqe : q = 3
    · subst hqe
      have hp5 : 5 ≤ p := by
        have : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
        omega
      zify [hp1]
      linarith
    · have hp4 : 4 ≤ p := by omega
      have hq4 : 4 ≤ q := by omega
      zify [hp1, hq1]
      nlinarith

/-! ### Prime-power difference and geometric-sum helpers -/

/-- For a prime `p` and integers `1 ≤ β ≤ γ`,
`p ^ γ - p ^ (β - 1) = φ(p ^ β) * ∑ i ∈ Finset.range (γ - β + 1), p ^ i`. -/
theorem prime_pow_sub_eq_totient_mul_geomSum {p β γ : ℕ}
    (hp : p.Prime) (hβ : 1 ≤ β) (hβγ : β ≤ γ) :
    p ^ γ - p ^ (β - 1) = (p ^ β).totient * (∑ i ∈ Finset.range (γ - β + 1), p ^ i) := by
  rw [Nat.totient_prime_pow hp hβ, mul_assoc]
  have hgeom : (p - 1) * (∑ i ∈ Finset.range (γ - β + 1), p ^ i) = p ^ (γ - β + 1) - 1 := by
    have h := geom_sum_mul_add (p - 1) (γ - β + 1)
    rw [Nat.sub_add_cancel hp.one_lt.le] at h
    rw [mul_comm]
    omega
  have hexp : β - 1 + (γ - β + 1) = γ := by omega
  rw [hgeom, mul_tsub, mul_one, ← pow_add, hexp]

/-- If `β < γ`, then `p + 1 ≤ ∑ i ∈ Finset.range (γ - β + 1), p ^ i`. -/
theorem prime_add_one_le_geomSum_of_lt {p β γ : ℕ} (hβγ : β < γ) :
    p + 1 ≤ ∑ i ∈ Finset.range (γ - β + 1), p ^ i := by
  have h2 : 2 ≤ γ - β + 1 := by omega
  have hsub : Finset.range 2 ⊆ Finset.range (γ - β + 1) := Finset.range_mono h2
  have hle : ∑ i ∈ Finset.range 2, p ^ i ≤ ∑ i ∈ Finset.range (γ - β + 1), p ^ i :=
    Finset.sum_le_sum_of_subset hsub
  have hrange2 : ∑ i ∈ Finset.range 2, p ^ i = 1 + p := by
    simp [Finset.sum_range_succ]
  omega

/-- Every nonempty geometric sum `∑ i ∈ Finset.range (k + 1), p ^ i` is at least `1`. -/
theorem one_le_geomSum (p k : ℕ) : 1 ≤ ∑ i ∈ Finset.range (k + 1), p ^ i := by
  have h0 : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  calc
    1 = p ^ 0 := (pow_zero p).symm
    _ ≤ ∑ i ∈ Finset.range (k + 1), p ^ i :=
      Finset.single_le_sum (f := fun i ↦ p ^ i) (fun _ _ ↦ Nat.zero_le _) h0

end Papers.arxiv_2108_06088
