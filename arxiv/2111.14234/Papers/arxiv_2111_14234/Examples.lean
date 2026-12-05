module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Luis Varona, "On the Solution of the
   Equation $n = ak + bp_k$ by Means of an Iterative Method", arXiv:2111.14234,
   https://arxiv.org/abs/2111.14234. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14234.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Tactic

/-!
# Numerical Examples and Amicable Pairs for $n = a k + b p_k$

This module formalizes under standard Lean axioms all explicit numerical examples,
small-parameter Fibonacci table entries, general-parameter $a > 0$ and $a < 0$ trajectories, and
amicable-pair computations from Juan Luis Varona, "On the Solution of the Equation $n = ak + bp_k$
by Means of an Iterative Method" (`arXiv:2111.14234`, *Journal of Integer Sequences*, Vol. 24
(2021), Art. 21.10.5).

To keep kernel verification fast and avoid large finite-domain `decide` checks, prime-counting
evaluations up to $17\,389 < 137^2$ are certified via a verified primorial-gcd primality test
against $\prod_{p < 137} p$ together with a bounded-depth binary-tree interval counter.

## Main declarations

- Section 1 (`a = b = 1`) examples: `eqSol_39`, `iterSeq_51`, `no_eqSol_51`, `iterSeq_76`,
  `iterSeq_41`.
- Table 1 small Fibonacci rows: `iterSeq_fib_12`, `iterSeq_fib_13`, `iterSeq_fib_14`,
  `iterSeq_fib_15`.
- Section 3.1 ($a > 0$) examples: `iterSeq_7_2_10040`, `iterSeq_7_2_10041`, `iterSeq_7_2_10073`,
  `iterSeq_7_2_10300`, `iterSeq_7_2_10325`, `iterSeq_7_2_10532`, `iterSeq_3_2_12660`,
  `iterSeq_2_1_203`, `iterSeq_6_1_1141`.
- Section 3.2 ($a < 0$) examples: `eqSol_neg2_105`, `eqSol_neg3_100`, `eqSol_neg4_99`,
  `iterSeq_neg7_3389`.
- Section 4 Acknowledgments (amicable pairs): `IsAmicablePair`, `isAmicablePair_def`,
  `isAmicablePair_iff`, `amicable_220_284`, `amicable_1392368_1464592`.

## Source correspondence

- `main.tex`:
  - Section 1 (`n = 39`, `n = 51`, `n = 76`, `n = 41`): `eqSol_39`, `iterSeq_51`, `no_eqSol_51`,
    `iterSeq_76`, `iterSeq_41`.
  - Table 1 (rows $F_{12}, F_{13}, F_{14}, F_{15}$): `iterSeq_fib_12`,
    `iterSeq_fib_13`, `iterSeq_fib_14`, `iterSeq_fib_15`.
  - Section 3.1 ($n = 7k + 2p_k$, $12660 = 3k + 2p_k$, $203 = 2k + p_k$,
    $1141 = 6k + p_k$): `iterSeq_7_2_10040`, `iterSeq_7_2_10041`, `iterSeq_7_2_10073`,
    `iterSeq_7_2_10300`, `iterSeq_7_2_10325`, `iterSeq_7_2_10532`, `iterSeq_3_2_12660`,
    `iterSeq_2_1_203`, `iterSeq_6_1_1141`.
  - Section 3.2 ($n = -2k + p_k$, $-3k + p_k$, $-4k + p_k$,
    $3389 = -7k + p_k$): `eqSol_neg2_105`, `eqSol_neg3_100`, `eqSol_neg4_99`,
    `iterSeq_neg7_3389`.
  - Section 4 (Acknowledgments, $(220, 284)$ and $(1\,392\,368, 1\,464\,592)$):
    `IsAmicablePair`, `amicable_220_284`, `amicable_1392368_1464592`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_14234

/-! ### Verified prime-counting and trajectory certification up to `18768` -/

private def smallPrimes11 : List ℕ := [2, 3, 5, 7, 11]

private def smallPrimes131 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131]

private def prim11 : ℕ := 2310

private def prim131 : ℕ :=
  525896479052627740771371797072411912900610967452630

private lemma prim11_eq : prim11 = smallPrimes11.prod := rfl

private lemma prim131_eq : prim131 = smallPrimes131.prod := rfl

private def allTree (P : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => P a
  | d + 1 => allTree P a d && allTree P (a + 2 ^ d) d

private lemma allTree_sound {P : ℕ → Bool} {d a : ℕ} (h : allTree P a d = true) :
    ∀ m, a ≤ m → m < a + 2 ^ d → P m = true := by
  induction d generalizing a with
  | zero =>
    intro m h1 h2
    have hma : m = a := by omega
    subst hma
    exact h
  | succ d ih =>
    intro m h1 h2
    rw [allTree, Bool.and_eq_true] at h
    by_cases hmid : m < a + 2 ^ d
    · exact ih h.1 m h1 hmid
    · exact ih h.2 m (by omega) (by rw [Nat.pow_succ, Nat.mul_two] at h2; omega)

private lemma smallPrimes11_spec : ∀ q ∈ smallPrimes11, q.Prime ∧ q < 13 := by decide

private lemma mem_smallPrimes11_iff_prime :
    ∀ m ∈ Finset.range 13, decide (m ∈ smallPrimes11) = decide m.Prime := by decide

private lemma one_lt_gcd_prim11_of_lt :
    ∀ m ∈ Finset.Ico 2 13, 1 < Nat.gcd m prim11 := by decide

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) {L : List ℕ} (h : p ∣ L.prod) :
    ∃ q ∈ L, p ∣ q := by
  induction L with
  | nil =>
    simp only [List.prod_nil] at h
    exact absurd h hp.not_dvd_one
  | cons a l ih =>
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hl
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨q, hq, hd⟩ := ih hl
      exact ⟨q, List.mem_cons_of_mem _ hq, hd⟩

private lemma prime_iff_gcd_prim11 {n : ℕ} (hn1 : 13 ≤ n) (hn2 : n < 169) :
    n.Prime ↔ Nat.gcd n prim11 = 1 := by
  constructor
  · intro hp
    by_contra hne
    let p := (Nat.gcd n prim11).minFac
    have hp_prime : p.Prime := Nat.minFac_prime hne
    have hp_dvd_gcd : p ∣ Nat.gcd n prim11 := Nat.minFac_dvd _
    have hp_dvd_n : p ∣ n := hp_dvd_gcd.trans (Nat.gcd_dvd_left _ _)
    have hp_dvd_prim : p ∣ prim11 := hp_dvd_gcd.trans (Nat.gcd_dvd_right _ _)
    have hpeq : p = n := (hp.eq_one_or_self_of_dvd p hp_dvd_n).resolve_left hp_prime.ne_one
    rw [prim11_eq] at hp_dvd_prim
    obtain ⟨q, hq_mem, hp_dvd_q⟩ := prime_dvd_list_prod hp_prime hp_dvd_prim
    obtain ⟨hq_prime, hq_lt⟩ := smallPrimes11_spec q hq_mem
    have hpq : p = q := (hq_prime.eq_one_or_self_of_dvd p hp_dvd_q).resolve_left hp_prime.ne_one
    omega
  · intro hgcd
    by_contra hnp
    have hm1 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm2 : n.minFac < 13 := by nlinarith
    have hgt := one_lt_gcd_prim11_of_lt n.minFac (Finset.mem_Ico.mpr ⟨hm1, hm2⟩)
    have hdvd : Nat.gcd n.minFac prim11 ∣ Nat.gcd n prim11 :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.minFac_dvd n)) (Nat.gcd_dvd_right _ _)
    rw [hgcd] at hdvd
    have hle := Nat.le_of_dvd Nat.one_pos hdvd
    omega

private lemma smallPrimes131_lt_spec :
    smallPrimes131.all (fun q ↦ Nat.blt 1 q && Nat.blt q 137) = true := rfl

private lemma smallPrimes131_spec : ∀ q ∈ smallPrimes131, q.Prime ∧ q < 137 := by
  intro q hq
  have hbounds := List.all_eq_true.mp smallPrimes131_lt_spec q hq
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hbounds
  rcases hbounds with ⟨hq1, hq137⟩
  refine ⟨?_, hq137⟩
  by_cases h13 : q < 13
  · have hmem := mem_smallPrimes11_iff_prime q (Finset.mem_range.mpr h13)
    have hmem' : smallPrimes131.elem q = true := by simpa using hq
    have hc : smallPrimes131.elem q =
        (if q < 13 then smallPrimes11.elem q else Nat.beq (Nat.gcd q prim11) 1) := by
      have hall : allTree (fun m ↦ if Nat.blt m 137 then
          smallPrimes131.elem m == (if Nat.blt m 13 then smallPrimes11.elem m
            else Nat.beq (Nat.gcd m prim11) 1)
          else true) 0 8 = true := rfl
      have htree := allTree_sound hall q (Nat.zero_le q) (by omega)
      simp only [Nat.blt_eq, hq137, ↓reduceIte, beq_iff_eq] at htree
      exact htree
    simp only [h13, ↓reduceIte] at hc
    rw [hc] at hmem'
    have h11 : q ∈ smallPrimes11 := by simpa using hmem'
    have hd : decide (q ∈ smallPrimes11) = true := by simp [h11]
    rw [hmem] at hd
    exact of_decide_eq_true hd
  · have hall : allTree (fun m ↦ if Nat.blt m 137 then
        smallPrimes131.elem m == (if Nat.blt m 13 then smallPrimes11.elem m
          else Nat.beq (Nat.gcd m prim11) 1)
        else true) 0 8 = true := rfl
    have htree := allTree_sound hall q (Nat.zero_le q) (by omega)
    simp only [Nat.blt_eq, hq137, h13, ↓reduceIte, beq_iff_eq] at htree
    have hmem' : smallPrimes131.elem q = true := by simpa using hq
    rw [hmem', eq_comm, Nat.beq_eq] at htree
    exact (prime_iff_gcd_prim11 (by omega) (by omega)).mpr htree

private lemma mem_smallPrimes131_iff_prime {m : ℕ} (hm : m < 137) :
    smallPrimes131.elem m = decide m.Prime := by
  have hall : allTree (fun k ↦ if Nat.blt k 137 then
      smallPrimes131.elem k == (if Nat.blt k 13 then smallPrimes11.elem k
        else Nat.beq (Nat.gcd k prim11) 1)
      else true) 0 8 = true := rfl
  have htree := allTree_sound hall m (Nat.zero_le m) (by omega)
  simp only [Nat.blt_eq, hm, ↓reduceIte, beq_iff_eq] at htree
  rw [htree]
  by_cases h13 : m < 13
  · simp only [h13, ↓reduceIte]
    simpa using mem_smallPrimes11_iff_prime m (Finset.mem_range.mpr h13)
  · simp only [h13, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.beq_eq, decide_eq_true_eq]
    exact (prime_iff_gcd_prim11 (by omega) (by omega)).symm

private lemma one_lt_gcd_prim131_of_lt {m : ℕ} (hm1 : 2 ≤ m) (hm2 : m < 137) :
    1 < Nat.gcd m prim131 := by
  have hall : allTree (fun k ↦ if Nat.ble 2 k && Nat.blt k 137 then
      Nat.ble 2 (Nat.gcd k prim131) else true) 0 8 = true := rfl
  have htree := allTree_sound hall m (Nat.zero_le m) (by omega)
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, hm1, hm2, and_self, ↓reduceIte] at htree
  exact htree

private lemma prime_iff_gcd_prim131 {n : ℕ} (hn1 : 137 ≤ n) (hn2 : n < 18769) :
    n.Prime ↔ Nat.gcd n prim131 = 1 := by
  constructor
  · intro hp
    by_contra hne
    let p := (Nat.gcd n prim131).minFac
    have hp_prime : p.Prime := Nat.minFac_prime hne
    have hp_dvd_gcd : p ∣ Nat.gcd n prim131 := Nat.minFac_dvd _
    have hp_dvd_n : p ∣ n := hp_dvd_gcd.trans (Nat.gcd_dvd_left _ _)
    have hp_dvd_prim : p ∣ prim131 := hp_dvd_gcd.trans (Nat.gcd_dvd_right _ _)
    have hpeq : p = n := (hp.eq_one_or_self_of_dvd p hp_dvd_n).resolve_left hp_prime.ne_one
    rw [prim131_eq] at hp_dvd_prim
    obtain ⟨q, hq_mem, hp_dvd_q⟩ := prime_dvd_list_prod hp_prime hp_dvd_prim
    obtain ⟨hq_prime, hq_lt⟩ := smallPrimes131_spec q hq_mem
    have hpq : p = q := (hq_prime.eq_one_or_self_of_dvd p hp_dvd_q).resolve_left hp_prime.ne_one
    omega
  · intro hgcd
    by_contra hnp
    have hm1 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm2 : n.minFac < 137 := by nlinarith
    have hgt := one_lt_gcd_prim131_of_lt hm1 hm2
    have hdvd : Nat.gcd n.minFac prim131 ∣ Nat.gcd n prim131 :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.minFac_dvd n)) (Nat.gcd_dvd_right _ _)
    rw [hgcd] at hdvd
    have hle := Nat.le_of_dvd Nat.one_pos hdvd
    omega

private def fastPrime (n : ℕ) : Bool :=
  if Nat.blt n 137 then smallPrimes131.elem n
  else if Nat.beq (n % 2) 0 then false
  else Nat.beq (Nat.gcd n prim131) 1

private lemma two_dvd_prim131 : 2 ∣ prim131 := by
  rw [prim131_eq]
  exact List.dvd_prod (by decide : 2 ∈ smallPrimes131)

private lemma fastPrime_eq_decide_prime {n : ℕ} (hn : n < 18769) :
    fastPrime n = decide n.Prime := by
  rw [fastPrime]
  by_cases h137 : n < 137
  · simp only [Nat.blt_eq, h137, ↓reduceIte]
    exact mem_smallPrimes131_iff_prime h137
  · have hblt : Nat.blt n 137 = false := by
      cases hb : Nat.blt n 137 with
      | false => rfl
      | true => have := Nat.blt_eq.mp hb; omega
    rw [hblt, ite_eq_right Bool.false_ne_true]
    by_cases heven : n % 2 = 0
    · have hbeq : Nat.beq (n % 2) 0 = true := Nat.beq_eq.mpr heven
      rw [hbeq, ite_eq_left rfl]
      have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
      have h2gcd : 2 ∣ Nat.gcd n prim131 := Nat.dvd_gcd h2n two_dvd_prim131
      have hne1 : Nat.gcd n prim131 ≠ 1 := by
        intro h1
        rw [h1] at h2gcd
        omega
      have hnp : ¬ n.Prime := fun hp ↦ hne1 ((prime_iff_gcd_prim131 (by omega) hn).mp hp)
      simp [hnp]
    · have hbeq : Nat.beq (n % 2) 0 = false := by
        cases hb : Nat.beq (n % 2) 0 with
        | false => rfl
        | true => have := Nat.beq_eq.mp hb; omega
      rw [hbeq, ite_eq_right Bool.false_ne_true]
      apply Bool.eq_iff_iff.mpr
      simp only [Nat.beq_eq, decide_eq_true_eq]
      exact (prime_iff_gcd_prim131 (by omega) hn).symm

private def cntPrimesTree (a len : ℕ) : ℕ → ℕ
  | 0 => if Nat.beq len 0 then 0 else if fastPrime a then 1 else 0
  | d + 1 =>
    if Nat.beq len 0 then 0
    else if Nat.ble len (2 ^ d) then cntPrimesTree a len d
    else cntPrimesTree a (2 ^ d) d + cntPrimesTree (a + 2 ^ d) (len - 2 ^ d) d

private lemma primeCounting'_add_eq_cntPrimesTree (d a len : ℕ)
    (hlen : len ≤ 2 ^ d) (hbound : a + len ≤ 18769) :
    Nat.primeCounting' (a + len) = Nat.primeCounting' a + cntPrimesTree a len d := by
  induction d generalizing a len with
  | zero =>
    rw [pow_zero] at hlen
    rcases Nat.eq_zero_or_pos len with rfl | hpos
    · simp [cntPrimesTree]
    · have hlen1 : len = 1 := by omega
      subst hlen1
      rw [Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting', cntPrimesTree]
      have hbeq : Nat.beq 1 0 = false := rfl
      rw [hbeq, ite_eq_right Bool.false_ne_true]
      have hfp := fastPrime_eq_decide_prime (by omega : a < 18769)
      by_cases hp : a.Prime
      · simp [hp] at hfp ⊢
        simp [hfp]
      · simp [hp] at hfp ⊢
        simp [hfp]
  | succ d ih =>
    rw [cntPrimesTree]
    by_cases h0 : len = 0
    · subst h0; simp
    · have hbeq : Nat.beq len 0 = false := by
        cases hb : Nat.beq len 0 with
        | false => rfl
        | true => have := Nat.beq_eq.mp hb; omega
      rw [hbeq, ite_eq_right Bool.false_ne_true]
      by_cases hle : len ≤ 2 ^ d
      · have hble : Nat.ble len (2 ^ d) = true := Nat.ble_eq.mpr hle
        rw [hble, ite_eq_left rfl]
        exact ih a len hle hbound
      · have hble : Nat.ble len (2 ^ d) = false := by
          cases hb : Nat.ble len (2 ^ d) with
          | false => rfl
          | true => have := Nat.ble_eq.mp hb; omega
        rw [hble, ite_eq_right Bool.false_ne_true]
        have h1 : 2 ^ d ≤ 2 ^ d := le_rfl
        have h2 : len - 2 ^ d ≤ 2 ^ d := by
          rw [Nat.pow_succ, Nat.mul_two] at hlen
          omega
        have ih1 := ih a (2 ^ d) h1 (by omega)
        have ih2 := ih (a + 2 ^ d) (len - 2 ^ d) h2 (by omega)
        have heq : a + len = (a + 2 ^ d) + (len - 2 ^ d) := by omega
        rw [heq, ih2, ih1, Nat.add_assoc]

private def checkPrimeSteps (lo c : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (hi, d) :: rest =>
    Nat.ble lo hi && Nat.ble hi 18769 && Nat.beq d (c + cntPrimesTree lo (hi - lo) 15) &&
      checkPrimeSteps hi d rest

private lemma checkPrimeSteps_sound {lo c : ℕ} {xs : List (ℕ × ℕ)}
    (hcheck : checkPrimeSteps lo c xs = true) (hlo : Nat.primeCounting' lo = c) :
    ∀ p ∈ xs, Nat.primeCounting' p.1 = p.2 := by
  induction xs generalizing lo c with
  | nil => intro p hp; simp at hp
  | cons hd tl ih =>
    rcases hd with ⟨hi, d⟩
    simp only [checkPrimeSteps, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcheck
    rcases hcheck with ⟨⟨⟨hle, hhi⟩, hd_eq⟩, htl⟩
    have hcnt : Nat.primeCounting' hi = d := by
      have hlen : hi - lo ≤ 2 ^ 15 := by omega
      have hadd := primeCounting'_add_eq_cntPrimesTree 15 lo (hi - lo) hlen (by omega)
      rw [show lo + (hi - lo) = hi by omega, hlo] at hadd
      omega
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hcnt
    · exact ih htl hcnt p hmem

private def primeCheckpoints1 : List (ℕ × ℕ) :=
  [(8, 4), (20, 8), (29, 9), (31, 10), (32, 11), (33, 11), (37, 11), (40, 12), (41, 12),
   (42, 13), (44, 14), (52, 15), (56, 16), (59, 16), (60, 17), (61, 17), (77, 21), (80, 22),
   (111, 29), (112, 29), (113, 29), (115, 30), (116, 30), (128, 31), (136, 32), (137, 32),
   (140, 34), (145, 34), (146, 34), (170, 39), (179, 40), (183, 42), (191, 42), (192, 43),
   (193, 43), (204, 46), (212, 47), (233, 50), (234, 51), (248, 53)]

private def primeCheckpoints2 : List (ℕ × ℕ) :=
  [(277, 58), (283, 60), (284, 61), (304, 62), (313, 64), (314, 65), (316, 65), (320, 66),
   (350, 70), (374, 74), (378, 74), (392, 77), (404, 79), (416, 80), (431, 82), (439, 84),
   (443, 85), (500, 95), (509, 96), (514, 97), (516, 97), (541, 99), (611, 111), (662, 121),
   (668, 121), (680, 123), (698, 125), (722, 128), (746, 132), (776, 137), (824, 143),
   (860, 149), (908, 155), (956, 162), (1010, 169), (1058, 177), (1094, 183), (1118, 187),
   (1142, 189), (2669, 386)]

private def primeCheckpoints3 : List (ℕ × ℕ) :=
  [(2678, 388), (2750, 401), (2759, 402), (2824, 410), (3232, 457), (3233, 457), (3238, 457),
   (3324, 468), (3336, 470), (3341, 470), (3354, 472), (3355, 472), (3361, 473), (3362, 474),
   (3369, 474), (3371, 474), (3376, 476), (3378, 476), (3385, 476), (3390, 477), (3408, 479),
   (3421, 480), (3422, 480), (3436, 481), (3438, 481), (3445, 481), (3453, 482), (3459, 483),
   (3464, 485), (3467, 485), (3473, 487), (3480, 487), (3510, 489), (3513, 490), (3518, 491),
   (3527, 491), (3548, 497), (3555, 497), (3590, 502), (3670, 511)]

private def primeCheckpoints4 : List (ℕ × ℕ) :=
  [(3679, 514), (3747, 522), (3756, 522), (3832, 531), (5021, 672), (5037, 674), (5095, 680),
   (5151, 686), (5163, 687), (5267, 698), (5275, 699), (5279, 699), (5282, 701), (5311, 704),
   (6331, 824), (6729, 867), (9459, 1170), (11580, 1393), (13141, 1562), (14324, 1680),
   (15150, 1770), (15780, 1840), (16270, 1890), (16620, 1922), (16844, 1944), (16998, 1960),
   (17110, 1972), (17194, 1980), (17250, 1985), (17285, 1986), (17292, 1987), (17299, 1988),
   (17306, 1989), (17313, 1989), (17389, 1999)]

private def primeCheckpoints : List (ℕ × ℕ) :=
  primeCheckpoints1 ++ primeCheckpoints2 ++ primeCheckpoints3 ++ primeCheckpoints4

private lemma primeCheckpoints1_ok : checkPrimeSteps 0 0 primeCheckpoints1 = true := rfl

private lemma primeCheckpoints2_ok : checkPrimeSteps 248 53 primeCheckpoints2 = true := rfl

private lemma primeCheckpoints3_ok : checkPrimeSteps 2669 386 primeCheckpoints3 = true := rfl

private lemma primeCheckpoints4_ok : checkPrimeSteps 3670 511 primeCheckpoints4 = true := rfl

private lemma primeCounting'_of_mem {x c : ℕ} (hx : (x, c) ∈ primeCheckpoints) :
    Nat.primeCounting' x = c := by
  simp only [primeCheckpoints, List.mem_append] at hx
  have h1 := checkPrimeSteps_sound primeCheckpoints1_ok rfl
  have h248 : Nat.primeCounting' 248 = 53 := h1 (248, 53) (by decide)
  have h2 := checkPrimeSteps_sound primeCheckpoints2_ok h248
  have h2669 : Nat.primeCounting' 2669 = 386 := h2 (2669, 386) (by decide)
  have h3 := checkPrimeSteps_sound primeCheckpoints3_ok h2669
  have h3670 : Nat.primeCounting' 3670 = 511 := h3 (3670, 511) (by decide)
  have h4 := checkPrimeSteps_sound primeCheckpoints4_ok h3670
  rcases hx with ((hx1 | hx2) | hx3) | hx4
  · exact h1 (x, c) hx1
  · exact h2 (x, c) hx2
  · exact h3 (x, c) hx3
  · exact h4 (x, c) hx4

private def lookupPrimeCounting (m : ℕ) : Option ℕ :=
  (primeCheckpoints.find? (fun p ↦ p.1 == m + 1)).map Prod.snd

private lemma primeCounting_of_lookup {m c : ℕ} (h : lookupPrimeCounting m = some c) :
    Nat.primeCounting m = c := by
  rw [lookupPrimeCounting] at h
  cases hfind : primeCheckpoints.find? (fun p ↦ p.1 == m + 1) with
  | none => simp [hfind] at h
  | some q =>
    simp only [hfind, Option.map_some, Option.some.injEq] at h
    have hmem := List.mem_of_find?_eq_some hfind
    have hp1 : q.1 = m + 1 := by simpa using List.find?_some hfind
    rw [Nat.primeCounting_eq_primeCounting'_succ, ← hp1, ← h]
    exact primeCounting'_of_mem hmem

private lemma prime_cert {p : ℕ} (hp_lt : p < 18769) (hp_fast : fastPrime p = true) :
    p.Prime :=
  of_decide_eq_true ((fastPrime_eq_decide_prime hp_lt).symm.trans hp_fast)

private lemma nthPrime1_cert (k p : ℕ) (hk : 1 ≤ k) (hp_lt : p < 18769)
    (hp_fast : fastPrime p = true)
    (hcnt : primeCheckpoints.find? (fun q ↦ q.1 == p) = some (p, k - 1)) :
    nthPrime1 k = p := by
  have hp : p.Prime := prime_cert hp_lt hp_fast
  have hc : Nat.primeCounting' p = k - 1 :=
    primeCounting'_of_mem (List.mem_of_find?_eq_some hcnt)
  rw [nthPrime1_of_pos hk, ← hc, Nat.primeCounting', Nat.nth_count hp]

private def checkIterFrom (n a b : ℤ) (prev : ℕ) : List ℕ → Bool
  | [] => true
  | c :: rest =>
    lookupPrimeCounting ((n - a * (prev : ℤ)) / b).toNat == some c &&
      checkIterFrom n a b c rest

private lemma checkIterFrom_sound {n a b : ℤ} {j prev : ℕ} {cs : List ℕ}
    (hprev : iterSeq n a b j = prev) (hchk : checkIterFrom n a b prev cs = true) :
    ∀ i (hi : i < cs.length), iterSeq n a b (j + 1 + i) = cs[i] := by
  induction cs generalizing j prev with
  | nil => intro i hi; simp at hi
  | cons c rest ih =>
    simp only [checkIterFrom, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨hc, hrest⟩
    have hstep : iterSeq n a b (j + 1) = c := by
      rw [iterSeq_succ, iterStep_def, hprev]
      exact primeCounting_of_lookup hc
    intro i hi
    cases i with
    | zero => simpa using hstep
    | succ i' =>
      rw [show j + 1 + (i' + 1) = (j + 1) + 1 + i' by omega]
      exact ih hstep hrest i' (by simpa using hi)

private lemma checkIterTrace {n a b : ℤ} {k0 : ℕ} {rest : List ℕ}
    (hk0 : lookupPrimeCounting (n / b).toNat = some k0)
    (hchk : checkIterFrom n a b k0 rest = true) :
    iterSeq n a b 0 = k0 ∧
      ∀ i (hi : i < rest.length), iterSeq n a b (1 + i) = rest[i] := by
  have h0 : iterSeq n a b 0 = k0 := by
    rw [iterSeq_zero]
    exact primeCounting_of_lookup hk0
  exact ⟨h0, checkIterFrom_sound h0 hchk⟩

private lemma iterSeq_const_of_eq {n a b : ℤ} {J k : ℕ}
    (hJ : iterSeq n a b J = k) (hJ1 : iterSeq n a b (J + 1) = k) :
    ∀ j, J ≤ j → iterSeq n a b j = k := by
  intro j hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction m with
  | zero => simpa using hJ
  | succ m ih =>
    have hm := ih (Nat.le_add_right J m)
    rw [← add_assoc, iterSeq_succ, hm]
    calc
      iterStep n a b k = iterStep n a b (iterSeq n a b J) := by rw [hJ]
      _ = iterSeq n a b (J + 1) := (iterSeq_succ n a b J).symm
      _ = k := hJ1

/-! ### Section 1 & Table 1 (`a = b = 1`) examples -/

/-- Verification that $k = 10$ solves $39 = k + p_k$. -/
theorem eqSol_39 : EqSol 39 1 1 10 := by
  have hp : nthPrime1 10 = 29 := nthPrime1_cert 10 29 (by omega) (by omega) rfl rfl
  rw [eqSol_iff, hp]
  norm_num

/-- Iterative sequence for $n = 51$, $a = b = 1$, reaching the non-solution fixed point
$k^* = 12$. -/
theorem iterSeq_51 :
    iterSeq 51 1 1 0 = 15 ∧ iterSeq 51 1 1 1 = 11 ∧ iterSeq 51 1 1 2 = 12 ∧
      iterSeq 51 1 1 3 = 12 ∧ ¬ EqSol 51 1 1 12 := by
  obtain ⟨h0, hs⟩ := checkIterTrace (n := 51) (a := 1) (b := 1) (k0 := 15)
    (rest := [11, 12, 12]) rfl rfl
  have h1 : iterSeq 51 1 1 1 = 11 := hs 0 (by decide)
  have h2 : iterSeq 51 1 1 2 = 12 := hs 1 (by decide)
  have h3 : iterSeq 51 1 1 3 = 12 := hs 2 (by decide)
  have hp : nthPrime1 12 = 37 := nthPrime1_cert 12 37 (by omega) (by omega) rfl rfl
  refine ⟨h0, h1, h2, h3, ?_⟩
  rw [eqSol_iff, hp]
  norm_num

/-- Since the fixed point $k^* = 12$ fails $k^* + p_{k^*} = 51$, the equation $51 = k + p_k$ has
no solution. -/
theorem no_eqSol_51 : ¬ ∃ k : ℕ, EqSol 51 1 1 k := by
  have h := iterSeq_51
  have hconst : ∃ J : ℕ, ∀ j, J ≤ j → iterSeq ((51 : ℕ) : ℤ) 1 1 j = 12 :=
    ⟨2, iterSeq_const_of_eq h.2.2.1 h.2.2.2.1⟩
  have hp : nthPrime1 12 = 37 := nthPrime1_cert 12 37 (by omega) (by omega) rfl rfl
  have hiff := (theo_sol_fixedPoint (n := 51) (by omega) hconst).2.2.1
  change ¬ ∃ k : ℕ, EqSol ((51 : ℕ) : ℤ) 1 1 k
  rw [hiff, hp]
  omega

/-- Iterative sequence for $n = 76$, $a = b = 1$, reaching the solution $k^* = 17$. -/
theorem iterSeq_76 :
    iterSeq 76 1 1 0 = 21 ∧ iterSeq 76 1 1 1 = 16 ∧ iterSeq 76 1 1 2 = 17 ∧
      iterSeq 76 1 1 3 = 17 ∧ EqSol 76 1 1 17 := by
  obtain ⟨h0, hs⟩ := checkIterTrace (n := 76) (a := 1) (b := 1) (k0 := 21)
    (rest := [16, 17, 17]) rfl rfl
  have hp : nthPrime1 17 = 59 := nthPrime1_cert 17 59 (by omega) (by omega) rfl rfl
  refine ⟨h0, hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), ?_⟩
  rw [eqSol_iff, hp]
  norm_num

/-- Iterative sequence for $n = 41$, $a = b = 1$, entering the $2$-cycle $\{10, 11\}$ and
certifying that $41 = k + p_k$ has no solution. -/
theorem iterSeq_41 :
    iterSeq 41 1 1 0 = 13 ∧ iterSeq 41 1 1 1 = 9 ∧ iterSeq 41 1 1 2 = 11 ∧
      iterSeq 41 1 1 3 = 10 ∧ iterSeq 41 1 1 4 = 11 ∧ ¬ ∃ k, EqSol 41 1 1 k := by
  obtain ⟨h0, hs⟩ := checkIterTrace (n := 41) (a := 1) (b := 1) (k0 := 13)
    (rest := [9, 11, 10, 11]) rfl rfl
  have h1 : iterSeq 41 1 1 1 = 9 := hs 0 (by decide)
  have h2 : iterSeq 41 1 1 2 = 11 := hs 1 (by decide)
  have h3 : iterSeq 41 1 1 3 = 10 := hs 2 (by decide)
  have h4 : iterSeq 41 1 1 4 = 11 := hs 3 (by decide)
  have hcy1 : iterStep ((41 : ℕ) : ℤ) 1 1 11 = 10 := by
    have h2' : iterSeq ((41 : ℕ) : ℤ) 1 1 2 = 11 := h2
    have h3' : iterSeq ((41 : ℕ) : ℤ) 1 1 3 = 10 := h3
    rw [← h2', ← iterSeq_succ]
    exact h3'
  have hcy2 : iterStep ((41 : ℕ) : ℤ) 1 1 10 = 11 := by
    have h3' : iterSeq ((41 : ℕ) : ℤ) 1 1 3 = 10 := h3
    have h4' : iterSeq ((41 : ℕ) : ℤ) 1 1 4 = 11 := h4
    rw [← h3', ← iterSeq_succ]
    exact h4'
  exact ⟨h0, h1, h2, h3, h4, theo_sol_cycle (n := 41) (by omega) rfl hcy1 hcy2⟩

/-- Iterative method applied to $F_{12} = 144$, reaching the non-solution fixed point $30$. -/
theorem iterSeq_fib_12 :
    Nat.fib 12 = 144 ∧ Nat.log2 (Nat.fib 12) = 7 ∧
      iterSeq (Nat.fib 12) 1 1 2 = 30 ∧ iterSeq (Nat.fib 12) 1 1 3 = 30 ∧
      ¬ EqSol (Nat.fib 12) 1 1 30 := by
  have hfib : Nat.fib 12 = 144 := rfl
  have hlog : Nat.log2 (Nat.fib 12) = 7 := by rw [hfib]; rfl
  obtain ⟨_, hs⟩ := checkIterTrace (n := 144) (a := 1) (b := 1) (k0 := 34)
    (rest := [29, 30, 30]) rfl rfl
  have hp : nthPrime1 30 = 113 := nthPrime1_cert 30 113 (by omega) (by omega) rfl rfl
  refine ⟨hfib, hlog, ?_, ?_, ?_⟩
  · rw [hfib]; exact hs 1 (by decide)
  · rw [hfib]; exact hs 2 (by decide)
  · rw [hfib, eqSol_iff, hp]; norm_num

/-- Iterative method applied to $F_{13} = 233$, entering the $2$-cycle $\{42, 43\}$. -/
theorem iterSeq_fib_13 :
    Nat.fib 13 = 233 ∧ Nat.log2 (Nat.fib 13) = 7 ∧
      iterSeq (Nat.fib 13) 1 1 1 = 42 ∧ iterSeq (Nat.fib 13) 1 1 2 = 43 ∧
      iterSeq (Nat.fib 13) 1 1 3 = 42 := by
  have hfib : Nat.fib 13 = 233 := rfl
  have hlog : Nat.log2 (Nat.fib 13) = 7 := by rw [hfib]; rfl
  obtain ⟨_, hs⟩ := checkIterTrace (n := 233) (a := 1) (b := 1) (k0 := 51)
    (rest := [42, 43, 42]) rfl rfl
  refine ⟨hfib, hlog, ?_, ?_, ?_⟩
  · rw [hfib]; exact hs 0 (by decide)
  · rw [hfib]; exact hs 1 (by decide)
  · rw [hfib]; exact hs 2 (by decide)

/-- Iterative method applied to $F_{14} = 377$, entering the $2$-cycle $\{64, 65\}$. -/
theorem iterSeq_fib_14 :
    Nat.fib 14 = 377 ∧ Nat.log2 (Nat.fib 14) = 8 ∧
      iterSeq (Nat.fib 14) 1 1 3 = 64 ∧ iterSeq (Nat.fib 14) 1 1 4 = 65 ∧
      iterSeq (Nat.fib 14) 1 1 5 = 64 := by
  have hfib : Nat.fib 14 = 377 := rfl
  have hlog : Nat.log2 (Nat.fib 14) = 8 := by rw [hfib]; rfl
  obtain ⟨_, hs⟩ := checkIterTrace (n := 377) (a := 1) (b := 1) (k0 := 74)
    (rest := [62, 65, 64, 65, 64]) rfl rfl
  refine ⟨hfib, hlog, ?_, ?_, ?_⟩
  · rw [hfib]; exact hs 2 (by decide)
  · rw [hfib]; exact hs 3 (by decide)
  · rw [hfib]; exact hs 4 (by decide)

/-- Iterative method applied to $F_{15} = 610$, reaching the non-solution fixed point $97$. -/
theorem iterSeq_fib_15 :
    Nat.fib 15 = 610 ∧ Nat.log2 (Nat.fib 15) = 9 ∧
      iterSeq (Nat.fib 15) 1 1 2 = 97 ∧ iterSeq (Nat.fib 15) 1 1 3 = 97 ∧
      ¬ EqSol (Nat.fib 15) 1 1 97 := by
  have hfib : Nat.fib 15 = 610 := rfl
  have hlog : Nat.log2 (Nat.fib 15) = 9 := by rw [hfib]; rfl
  obtain ⟨_, hs⟩ := checkIterTrace (n := 610) (a := 1) (b := 1) (k0 := 111)
    (rest := [95, 97, 97]) rfl rfl
  have hp : nthPrime1 97 = 509 := nthPrime1_cert 97 509 (by omega) (by omega) rfl rfl
  refine ⟨hfib, hlog, ?_, ?_, ?_⟩
  · rw [hfib]; exact hs 1 (by decide)
  · rw [hfib]; exact hs 2 (by decide)
  · rw [hfib, eqSol_iff, hp]; norm_num

/-! ### General parameter $a > 0$ examples -/

/-- Iterative sequence for $10040 = 7k + 2p_k$ ($k_0 = 672$), reaching the solution fixed point
$k^* = 474$ at $j = 8, 9$. -/
theorem iterSeq_7_2_10040 :
    iterSeq 10040 7 2 0 = 672 ∧ iterSeq 10040 7 2 8 = 474 ∧
      iterSeq 10040 7 2 9 = 474 ∧ EqSol 10040 7 2 474 := by
  obtain ⟨h0, hs⟩ := checkIterTrace (n := 10040) (a := 7) (b := 2) (k0 := 672)
    (rest := [386, 511, 457, 480, 470, 476, 472, 474, 474]) rfl rfl
  have hp : nthPrime1 474 = 3361 := nthPrime1_cert 474 3361 (by omega) (by omega) rfl rfl
  refine ⟨h0, hs 7 (by decide), hs 8 (by decide), ?_⟩
  rw [eqSol_iff, hp]
  norm_num

/-- Iterative sequence for $10041 = 7k + 2p_k$ ($k_0 = 672$), reaching the non-solution fixed
point $k^* = 474$ at $j = 8, 9$. -/
theorem iterSeq_7_2_10041 :
    iterSeq 10041 7 2 0 = 672 ∧ iterSeq 10041 7 2 8 = 474 ∧
      iterSeq 10041 7 2 9 = 474 ∧ ¬ EqSol 10041 7 2 474 := by
  obtain ⟨h0, hs⟩ := checkIterTrace (n := 10041) (a := 7) (b := 2) (k0 := 672)
    (rest := [386, 511, 457, 480, 470, 476, 472, 474, 474]) rfl rfl
  have hp : nthPrime1 474 = 3361 := nthPrime1_cert 474 3361 (by omega) (by omega) rfl rfl
  refine ⟨h0, hs 7 (by decide), hs 8 (by decide), ?_⟩
  rw [eqSol_iff, hp]
  norm_num

/-- Iterative sequence for $10073 = 7k + 2p_k$ ($k_0 = 674$), reaching the $2$-cycle
$\{474, 476\}$ at $j = 7, 8, 9$. -/
theorem iterSeq_7_2_10073 :
    iterSeq 10073 7 2 0 = 674 ∧ iterSeq 10073 7 2 7 = 474 ∧
      iterSeq 10073 7 2 8 = 476 ∧ iterSeq 10073 7 2 9 = 474 := by
  obtain ⟨h0, hs⟩ := checkIterTrace (n := 10073) (a := 7) (b := 2) (k0 := 674)
    (rest := [388, 514, 457, 481, 472, 476, 474, 476, 474]) rfl rfl
  exact ⟨h0, hs 6 (by decide), hs 7 (by decide), hs 8 (by decide)⟩

/-- Iterative sequence for $10300 = 7k + 2p_k$ ($k_0 = 686$), reaching the $2$-cycle
$\{482, 485\}$ at $j = 7, 8, 9$. -/
theorem iterSeq_7_2_10300 :
    iterSeq 10300 7 2 0 = 686 ∧ iterSeq 10300 7 2 7 = 482 ∧
      iterSeq 10300 7 2 8 = 485 ∧ iterSeq 10300 7 2 9 = 482 := by
  obtain ⟨h0, hs⟩ := checkIterTrace (n := 10300) (a := 7) (b := 2) (k0 := 686)
    (rest := [401, 522, 468, 490, 481, 485, 482, 485, 482]) rfl rfl
  exact ⟨h0, hs 6 (by decide), hs 7 (by decide), hs 8 (by decide)⟩

/-- Iterative sequence for $10325 = 7k + 2p_k$ ($k_0 = 687$), reaching the $2$-cycle
$\{483, 487\}$ at $j = 7, 8, 9$. -/
theorem iterSeq_7_2_10325 :
    iterSeq 10325 7 2 0 = 687 ∧ iterSeq 10325 7 2 7 = 483 ∧
      iterSeq 10325 7 2 8 = 487 ∧ iterSeq 10325 7 2 9 = 483 := by
  obtain ⟨h0, hs⟩ := checkIterTrace (n := 10325) (a := 7) (b := 2) (k0 := 687)
    (rest := [402, 522, 470, 491, 481, 487, 483, 487, 483]) rfl rfl
  exact ⟨h0, hs 6 (by decide), hs 7 (by decide), hs 8 (by decide)⟩

/-- Iterative sequence for $10532 = 7k + 2p_k$ ($k_0 = 698$), reaching the $2$-cycle
$\{491, 497\}$ at $j = 7, 8, 9$. -/
theorem iterSeq_7_2_10532 :
    iterSeq 10532 7 2 0 = 698 ∧ iterSeq 10532 7 2 7 = 491 ∧
      iterSeq 10532 7 2 8 = 497 ∧ iterSeq 10532 7 2 9 = 491 := by
  obtain ⟨h0, hs⟩ := checkIterTrace (n := 10532) (a := 7) (b := 2) (k0 := 698)
    (rest := [410, 531, 479, 502, 489, 497, 491, 497, 491]) rfl rfl
  exact ⟨h0, hs 6 (by decide), hs 7 (by decide), hs 8 (by decide)⟩

/-- Iterative sequence for $12660 = 3k + 2p_k$ ($k_0 = 824$), reaching the $2$-cycle
$\{699, 701\}$ with $k'' - k' = 2$ at $j = 3, 4, 5$. -/
theorem iterSeq_3_2_12660 :
    iterSeq 12660 3 2 0 = 824 ∧ iterSeq 12660 3 2 3 = 699 ∧
      iterSeq 12660 3 2 4 = 701 ∧ iterSeq 12660 3 2 5 = 699 := by
  obtain ⟨h0, hs⟩ := checkIterTrace (n := 12660) (a := 3) (b := 2) (k0 := 824)
    (rest := [680, 704, 699, 701, 699]) rfl rfl
  exact ⟨h0, hs 2 (by decide), hs 3 (by decide), hs 4 (by decide)⟩

/-- For $203 = 2k + p_k$, $k = 33$ is a solution, whereas the iterative sequence starting at
$k_0 = \pi(203)$ enters the $2$-cycle $\{32, 34\}$ at $j = 3, 4, 5$. -/
theorem iterSeq_2_1_203 :
    EqSol 203 2 1 33 ∧ iterSeq 203 2 1 3 = 32 ∧
      iterSeq 203 2 1 4 = 34 ∧ iterSeq 203 2 1 5 = 32 := by
  obtain ⟨_, hs⟩ := checkIterTrace (n := 203) (a := 2) (b := 1) (k0 := 46)
    (rest := [29, 34, 32, 34, 32]) rfl rfl
  have hp : nthPrime1 33 = 137 := nthPrime1_cert 33 137 (by omega) (by omega) rfl rfl
  refine ⟨?_, hs 2 (by decide), hs 3 (by decide), hs 4 (by decide)⟩
  rw [eqSol_iff, hp]
  norm_num

/-- For $1141 = 6k + p_k$, $k = 100$ is a solution, whereas the iterative sequence starting at
$k_0 = \pi(1141)$ enters the $2$-cycle $\{80, 121\}$ at $j = 28, 29, 30$. -/
theorem iterSeq_6_1_1141 :
    EqSol 1141 6 1 100 ∧ iterSeq 1141 6 1 28 = 121 ∧
      iterSeq 1141 6 1 29 = 80 ∧ iterSeq 1141 6 1 30 = 121 := by
  obtain ⟨_, hs⟩ := checkIterTrace (n := 1141) (a := 6) (b := 1) (k0 := 189)
    (rest := [4, 187, 8, 183, 14, 177, 22, 169, 31, 162, 39, 155, 47, 149, 53, 143, 61, 137,
      66, 132, 70, 128, 74, 125, 77, 123, 79, 121, 80, 121]) rfl rfl
  have hp : nthPrime1 100 = 541 := nthPrime1_cert 100 541 (by omega) (by omega) rfl rfl
  refine ⟨?_, hs 27 (by decide), hs 28 (by decide), hs 29 (by decide)⟩
  rw [eqSol_iff, hp]
  norm_num

/-! ### General parameter $a < 0$ examples -/

/-- The equation $105 = -2k + p_k$ has the two solutions $k = 43$ and $k = 44$. -/
theorem eqSol_neg2_105 : EqSol 105 (-2) 1 43 ∧ EqSol 105 (-2) 1 44 := by
  have hp43 : nthPrime1 43 = 191 := nthPrime1_cert 43 191 (by omega) (by omega) rfl rfl
  have hp44 : nthPrime1 44 = 193 := nthPrime1_cert 44 193 (by omega) (by omega) rfl rfl
  rw [eqSol_iff, eqSol_iff, hp43, hp44]
  constructor <;> norm_num

/-- The equation $100 = -3k + p_k$ has the two non-consecutive solutions $k = 59$ and $k = 61$. -/
theorem eqSol_neg3_100 : EqSol 100 (-3) 1 59 ∧ EqSol 100 (-3) 1 61 := by
  have hp59 : nthPrime1 59 = 277 := nthPrime1_cert 59 277 (by omega) (by omega) rfl rfl
  have hp61 : nthPrime1 61 = 283 := nthPrime1_cert 61 283 (by omega) (by omega) rfl rfl
  rw [eqSol_iff, eqSol_iff, hp59, hp61]
  constructor <;> norm_num

/-- The equation $99 = -4k + p_k$ has the three solutions $k = 83$, $k = 85$, and $k = 86$. -/
theorem eqSol_neg4_99 :
    EqSol 99 (-4) 1 83 ∧ EqSol 99 (-4) 1 85 ∧ EqSol 99 (-4) 1 86 := by
  have hp83 : nthPrime1 83 = 431 := nthPrime1_cert 83 431 (by omega) (by omega) rfl rfl
  have hp85 : nthPrime1 85 = 439 := nthPrime1_cert 85 439 (by omega) (by omega) rfl rfl
  have hp86 : nthPrime1 86 = 443 := nthPrime1_cert 86 443 (by omega) (by omega) rfl rfl
  rw [eqSol_iff, eqSol_iff, eqSol_iff, hp83, hp85, hp86]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- For $3389 = -7k + p_k$, $k = 2000$ is a solution, whereas the iterative sequence starting at
$k_0 = 477$ converges to the non-solution fixed point $k^* = 1989$, with $2000 - 1989 = 11$. -/
theorem iterSeq_neg7_3389 :
    EqSol 3389 (-7) 1 2000 ∧ iterSeq 3389 (-7) 1 0 = 477 ∧
      (∀ j, 18 ≤ j → iterSeq 3389 (-7) 1 j = 1989) ∧
      ¬ EqSol 3389 (-7) 1 1989 ∧ (2000 : ℕ) - 1989 = 11 := by
  obtain ⟨h0, hs⟩ := checkIterTrace (n := 3389) (a := -7) (b := 1) (k0 := 477)
    (rest := [867, 1170, 1393, 1562, 1680, 1770, 1840, 1890, 1922, 1944, 1960, 1972, 1980,
      1985, 1986, 1987, 1988, 1989, 1989]) rfl rfl
  have h18 : iterSeq 3389 (-7) 1 18 = 1989 := hs 17 (by decide)
  have h19 : iterSeq 3389 (-7) 1 19 = 1989 := hs 18 (by decide)
  have hp2000 : nthPrime1 2000 = 17389 := nthPrime1_cert 2000 17389 (by omega) (by omega) rfl rfl
  have hp1989 : nthPrime1 1989 = 17299 := nthPrime1_cert 1989 17299 (by omega) (by omega) rfl rfl
  refine ⟨?_, h0, iterSeq_const_of_eq h18 h19, ?_, rfl⟩
  · rw [eqSol_iff, hp2000]; norm_num
  · rw [eqSol_iff, hp1989]; norm_num

/-! ### Amicable pairs and `n = k + p_k` -/

/-- Two natural numbers `a` and `b` form an amicable pair if `a ≠ b` and each equals the sum of
the proper divisors of the other. -/
def IsAmicablePair (a b : ℕ) : Prop :=
  a ≠ b ∧ ArithmeticFunction.sigma 1 a - a = b ∧ ArithmeticFunction.sigma 1 b - b = a

/-- Defining equation for `IsAmicablePair`. -/
theorem isAmicablePair_def (a b : ℕ) :
    IsAmicablePair a b ↔
      a ≠ b ∧ ArithmeticFunction.sigma 1 a - a = b ∧ ArithmeticFunction.sigma 1 b - b = a :=
  Iff.rfl

/-- Simplification characterization of `IsAmicablePair`. -/
@[simp, grind =]
theorem isAmicablePair_iff (a b : ℕ) :
    IsAmicablePair a b ↔
      a ≠ b ∧ ArithmeticFunction.sigma 1 a - a = b ∧ ArithmeticFunction.sigma 1 b - b = a :=
  Iff.rfl

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero] at h
  omega

private lemma sigma_one_twoPow_mul_prime {e p : ℕ} (hp : p.Prime) (h2p : Nat.Coprime (2 ^ e) p) :
    ArithmeticFunction.sigma 1 (2 ^ e * p) = (∑ k ∈ Finset.range (e + 1), 2 ^ k) * (p + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h2p,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, sigma_one_prime hp]

private lemma sigma_one_twoPow_mul_prime_mul_prime {e p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h2pq : Nat.Coprime (2 ^ e) (p * q))
    (hpq : Nat.Coprime p q) :
    ArithmeticFunction.sigma 1 (2 ^ e * (p * q)) =
      (∑ k ∈ Finset.range (e + 1), 2 ^ k) * ((p + 1) * (q + 1)) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h2pq,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hpq,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
    sigma_one_prime hp, sigma_one_prime hq]

/-- The classical amicable pair $(220, 284)$ satisfies $220 = 41 + p_{41}$ and
$284 = 51 + p_{51}$. -/
theorem amicable_220_284 : IsAmicablePair 220 284 ∧ EqSol 220 1 1 41 ∧ EqSol 284 1 1 51 := by
  have hs220 : ArithmeticFunction.sigma 1 220 = 504 := by
    rw [show (220 : ℕ) = 2 ^ 2 * (5 * 11) by norm_num]
    rw [sigma_one_twoPow_mul_prime_mul_prime (by decide) (by decide) (by decide) (by decide)]
    norm_num [Finset.sum_range_succ]
  have hs284 : ArithmeticFunction.sigma 1 284 = 504 := by
    rw [show (284 : ℕ) = 2 ^ 2 * 71 by norm_num]
    rw [sigma_one_twoPow_mul_prime (by decide) (by decide)]
    norm_num [Finset.sum_range_succ]
  have hp41 : nthPrime1 41 = 179 := nthPrime1_cert 41 179 (by omega) (by omega) rfl rfl
  have hp51 : nthPrime1 51 = 233 := nthPrime1_cert 51 233 (by omega) (by omega) rfl rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [isAmicablePair_iff, hs220, hs284]; norm_num
  · rw [eqSol_iff, hp41]; norm_num
  · rw [eqSol_iff, hp51]; norm_num

/-- Euler's amicable pair $(1\,392\,368, 1\,464\,592)$. -/
theorem amicable_1392368_1464592 : IsAmicablePair 1392368 1464592 := by
  have hp17 : Nat.Prime 17 := prime_cert (by omega) rfl
  have hp5119 : Nat.Prime 5119 := prime_cert (by omega) rfl
  have hp239 : Nat.Prime 239 := prime_cert (by omega) rfl
  have hp383 : Nat.Prime 383 := prime_cert (by omega) rfl
  have hs1 : ArithmeticFunction.sigma 1 1392368 = 2856960 := by
    rw [show (1392368 : ℕ) = 2 ^ 4 * (17 * 5119) by norm_num]
    rw [sigma_one_twoPow_mul_prime_mul_prime hp17 hp5119 (by decide) (by decide)]
    norm_num [Finset.sum_range_succ]
  have hs2 : ArithmeticFunction.sigma 1 1464592 = 2856960 := by
    rw [show (1464592 : ℕ) = 2 ^ 4 * (239 * 383) by norm_num]
    rw [sigma_one_twoPow_mul_prime_mul_prime hp239 hp383 (by decide) (by decide)]
    norm_num [Finset.sum_range_succ]
  rw [isAmicablePair_iff, hs1, hs2]
  norm_num

end Papers.arxiv_2111_14234
