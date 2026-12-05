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

public import Papers.arxiv_2111_14234.GeneralCase

import PaperLib.NumberTheory.BoundedPrimeGaps.MaynardTao
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

/-!
# Formalization Notes and Repaired Bounds for $n = a k + b p_k$ ($a < 0$)

This module documents and formalizes two related discrepancies in Section 3.2 of Juan Luis Varona,
"On the Solution of the Equation $n = ak + bp_k$ by Means of an Iterative Method"
(`arXiv:2111.14234`, *Journal of Integer Sequences*, Vol. 24 (2021), Art. 21.10.5), together with
their valid replacements from `Papers.arxiv_2111_14234.GeneralCase`.

**Axiom disclosure**: The disproof of eventual monotonicity
(`not_eventually_monotone_linearPrime_neg`, `not_eventually_monotone_linearPrime_neg_of_pos`, and
`not_forall_eventually_monotoneOn_linearPrime_neg`) relies on the allowlisted bounded prime gaps
pillar (`Nat.exists_bounded_prime_gap`, derived from `Nat.maynard_tao_admissible_prime_clusters`).
All counterexample computations and all repaired positive results
(`strictMonoOn_linearPrime_of_neg_lt`, `tendsto_linearPrime_atTop`, `linearPrimeSearchBound_spec`,
`finite_eqSol`, `eqSol_lt_linearPrimeSearchBound`, `eqSol_iff_mem_search_Ico`,
`eqSol_mem_Ico_succ_fixedPoint_searchBound`, and `repaired_neg_search_summary`) are proved under
standard Lean axioms only.

## Main declarations

- `not_eventually_monotone_linearPrime_neg_of_pos`, `not_eventually_monotone_linearPrime_neg`,
  `not_forall_eventually_monotoneOn_linearPrime_neg`: disproof of the claim that
  $k \mapsto a k + b p_k$ is eventually increasing for $a < 0$ and $b > 0$.
- `stopping_exceed_counterexample`: explicit counterexample (under standard Lean axioms) ($n = 7$,
  $a = -3$,
  $b = 1$) showing that the iteration converges to $k^* = 15$, exceeds $n$ at $k = 17$ while locally
  increasing ($-3 \cdot 16 + p_{16} = 5 < 8 = -3 \cdot 17 + p_{17}$), and still solves the equation
  at $k = 18$ ($-3 \cdot 18 + p_{18} = 7$).
- `eqSol_lt_linearPrimeSearchBound`, `eqSol_iff_mem_search_Ico`,
  `eqSol_mem_Ico_succ_fixedPoint_searchBound`, `repaired_neg_search_summary`: under standard Lean
  axioms
  repairs replacing eventual monotonicity and the naive stopping heuristic with divergence to
  $+\infty$ and the explicit Chebyshev upper cutoff `linearPrimeSearchBound n a b`.

## Source correspondence

- `main.tex`:
  - , lines 504–507: `not_eventually_monotone_linearPrime_neg`,
    `not_eventually_monotone_linearPrime_neg_of_pos`,
    `not_forall_eventually_monotoneOn_linearPrime_neg`, `tendsto_linearPrime_atTop`, `finite_eqSol`.
  - , lines 554–557: `stopping_exceed_counterexample`,
    `eqSol_lt_linearPrimeSearchBound`, `eqSol_iff_mem_search_Ico`,
    `eqSol_mem_Ico_succ_fixedPoint_searchBound`, `repaired_neg_search_summary`.

## Formalization Notes

1. **Eventual monotonicity of $a k + b p_k$ for $a < 0$** (lines 504–507):
   From $a k + b p_k \sim (a + b \log k) k$ as $k \to \infty$, the paper concludes that
   $k \mapsto a k + b p_k$ is increasing for $k$ large enough. Asymptotic equivalence to
   $(a + b \log k) k$ implies $a k + b p_k \to +\infty$ (`tendsto_linearPrime_atTop`) and hence
   finiteness of solutions (`finite_eqSol`), but does not imply eventual monotonicity: by bounded
   prime gaps (`Nat.exists_bounded_prime_gap`), for every $b > 0$ there exist $a < 0$ (for example
   $b = 1$ and $a = -B - 1$) such that $a(k + 1) + b p_{k+1} < a k + b p_k$ for arbitrarily large
   $k$. Eventual monotonicity does hold unconditionally when $-b < a$
   (`strictMonoOn_linearPrime_of_neg_lt`).
2. **Naive search stopping criterion above $k^*$** (lines 554–557):
   Because $k \mapsto a k + b p_k$ need not be increasing above $k^*$ (or even eventually increasing
   for large $k$), stopping the search above $k^*$ at the first $k \ge k^*$ satisfying
   $a k + b p_k > n$ can miss later solutions, and waiting until the sequence locally increases is
   likewise insufficient. On $n = 7$, $a = -3$, $b = 1$, the iteration stabilizes at $k^* = 15$,
   first exceeds $n$ at $k = 17$ ($-3 \cdot 17 + p_{17} = 8 > 7$, after $-3 \cdot 16 + p_{16} = 5$),
   yet $k = 18$ satisfies $-3 \cdot 18 + p_{18} = 7$. Searching up to the explicit Chebyshev cutoff
   `linearPrimeSearchBound n a b` (`eqSol_mem_Ico_succ_fixedPoint_searchBound`) finds all solutions.
-/

@[expose] public section

namespace Papers.arxiv_2111_14234

/-! ### Disproof of eventual monotonicity when `a < 0` -/

/-- For every $b > 0$, there exists $a < 0$ such that the sequence $k \mapsto a k + b p_k$ fails to
be eventually increasing: infinitely many $k \ge 1$ satisfy $a(k+1) + b p_{k+1} < a k + b p_k$. -/
theorem not_eventually_monotone_linearPrime_neg_of_pos {b : ℤ} (hb : 0 < b) :
    ∃ a : ℤ, a < 0 ∧
      ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 1 ≤ k ∧
        a * ((k + 1 : ℕ) : ℤ) + b * (nthPrime1 (k + 1) : ℤ) <
          a * (k : ℤ) + b * (nthPrime1 k : ℤ) := by
  obtain ⟨B, hB2, hgap⟩ := Nat.exists_bounded_prime_gap
  have ha_neg : -(b * (B : ℤ) + 1) < 0 := by nlinarith
  refine ⟨-(b * (B : ℤ) + 1), ha_neg, fun K ↦ ?_⟩
  let m : ℕ := max K 1
  have hm1 : 1 ≤ m := le_max_right K 1
  let N : ℕ := max (nthPrime1 m) 2
  obtain ⟨p, q, hNp, hpq, hqB, hp, hq⟩ := hgap N
  let k : ℕ := Nat.primeCounting p
  have hm_le_k : m ≤ k := by
    refine (le_primeCounting_iff_nthPrime1_le hm1).mpr ?_
    exact (le_max_left (nthPrime1 m) 2).trans hNp
  have hkK : K ≤ k := (le_max_left K 1).trans hm_le_k
  have hk1 : 1 ≤ k := hm1.trans hm_le_k
  have hpk : nthPrime1 k = p := (nthPrime1_primeCounting_eq_iff hp.two_le).mpr hp
  have hq_pc : Nat.primeCounting (q - 1) + 1 = Nat.primeCounting q := by
    rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
      show q - 1 + 1 = q by omega, Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
      Nat.count_succ, ite_eq_left hq]
  have hk_succ_le : k + 1 ≤ Nat.primeCounting q := by
    have hmono : Nat.primeCounting p ≤ Nat.primeCounting (q - 1) :=
      Nat.monotone_primeCounting (by omega)
    omega
  have hp_succ_le_q : nthPrime1 (k + 1) ≤ q :=
    (le_primeCounting_iff_nthPrime1_le (by omega)).mp hk_succ_le
  have hp_diff : (nthPrime1 (k + 1) : ℤ) ≤ (nthPrime1 k : ℤ) + (B : ℤ) := by
    exact_mod_cast hp_succ_le_q.trans (hqB.trans (by omega))
  refine ⟨k, hkK, hk1, ?_⟩
  push_cast
  nlinarith

/-- Statement discrepancy in Section 3.2: although $a k + b p_k \sim (a + b \log k) k$ as
$k \to \infty$, when $a < 0$ the sequence $k \mapsto a k + b p_k$ need not be eventually
increasing. In fact, there exist $a < 0$ and $b > 0$ (via bounded prime gaps) for which
infinitely many $k \ge 1$ satisfy $a(k+1) + b p_{k+1} < a k + b p_k$. -/
theorem not_eventually_monotone_linearPrime_neg :
    ∃ a b : ℤ, a < 0 ∧ 0 < b ∧
      ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 1 ≤ k ∧
        a * ((k + 1 : ℕ) : ℤ) + b * (nthPrime1 (k + 1) : ℤ) <
          a * (k : ℤ) + b * (nthPrime1 k : ℤ) := by
  obtain ⟨a, ha, hdec⟩ := not_eventually_monotone_linearPrime_neg_of_pos Int.zero_lt_one
  exact ⟨a, 1, ha, Int.zero_lt_one, hdec⟩

/-- The claim that $k \mapsto a k + b p_k$ is eventually monotone increasing for every $a < 0$ and
$b > 0$ is false. -/
theorem not_forall_eventually_monotoneOn_linearPrime_neg :
    ¬ ∀ a b : ℤ, a < 0 → 0 < b →
      ∃ K : ℕ, MonotoneOn (fun k : ℕ ↦ a * (k : ℤ) + b * (nthPrime1 k : ℤ)) (Set.Ici K) := by
  intro hall
  obtain ⟨a, b, ha, hb, hdec⟩ := not_eventually_monotone_linearPrime_neg
  obtain ⟨K, hmono⟩ := hall a b ha hb
  obtain ⟨k, hkK, _, hlt⟩ := hdec K
  have hle := hmono (Set.mem_Ici.mpr hkK) (Set.mem_Ici.mpr (by omega)) (Nat.le_succ k)
  exact not_lt_of_ge hle hlt

/-! ### Explicit counterexample to the naive search stopping heuristic -/

private def prim7 : ℕ := 210

private lemma one_lt_gcd_prim7_of_lt :
    ∀ m ∈ Finset.Ico 2 11, 1 < Nat.gcd m prim7 := by decide

private lemma prime_iff_gcd_prim7 {n : ℕ} (hn1 : 11 ≤ n) (hn2 : n < 121) :
    n.Prime ↔ Nat.gcd n prim7 = 1 := by
  constructor
  · intro hp
    by_contra hgcd_ne
    let p := (Nat.gcd n prim7).minFac
    have hp_prime : p.Prime := Nat.minFac_prime hgcd_ne
    have hp_dvd_gcd : p ∣ Nat.gcd n prim7 := Nat.minFac_dvd _
    have hp_dvd_n : p ∣ n := hp_dvd_gcd.trans (Nat.gcd_dvd_left _ _)
    have hp_dvd_prim : p ∣ prim7 := hp_dvd_gcd.trans (Nat.gcd_dvd_right _ _)
    have hpeq : p = n := (hp.eq_one_or_self_of_dvd p hp_dvd_n).resolve_left hp_prime.ne_one
    have hdvd : p ∣ 2 * (3 * (5 * 7)) := hp_dvd_prim
    rcases hp_prime.dvd_mul.mp hdvd with h2 | hdvd
    · have := (Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp_prime.ne_one
      omega
    · rcases hp_prime.dvd_mul.mp hdvd with h3 | hdvd
      · have := (Nat.prime_three.eq_one_or_self_of_dvd p h3).resolve_left hp_prime.ne_one
        omega
      · rcases hp_prime.dvd_mul.mp hdvd with h5 | h7
        · have := ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd p h5).resolve_left
            hp_prime.ne_one
          omega
        · have := ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd p h7).resolve_left
            hp_prime.ne_one
          omega
  · intro hgcd
    by_contra hnp
    have hm1 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
    have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm2 : n.minFac < 11 := by nlinarith
    have hgt := one_lt_gcd_prim7_of_lt n.minFac (Finset.mem_Ico.mpr ⟨hm1, hm2⟩)
    have hdvd : Nat.gcd n.minFac prim7 ∣ Nat.gcd n prim7 :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.minFac_dvd n)) (Nat.gcd_dvd_right _ _)
    rw [hgcd] at hdvd
    have hle := Nat.le_of_dvd Nat.one_pos hdvd
    omega

private def isPrimeLt121 (n : ℕ) : Bool :=
  if Nat.blt n 11 then Nat.beq n 2 || Nat.beq n 3 || Nat.beq n 5 || Nat.beq n 7
  else Nat.beq (Nat.gcd n prim7) 1

private lemma isPrimeLt121_lt11 :
    ∀ m ∈ Finset.range 11, isPrimeLt121 m = decide m.Prime := by decide

private lemma isPrimeLt121_eq_decide_prime {n : ℕ} (hn : n < 121) :
    isPrimeLt121 n = decide n.Prime := by
  by_cases h11 : n < 11
  · exact isPrimeLt121_lt11 n (Finset.mem_range.mpr h11)
  · have hblt : Nat.blt n 11 = false := by
      cases hb : Nat.blt n 11 with
      | false => rfl
      | true => have := Nat.blt_eq.mp hb; omega
    rw [isPrimeLt121, hblt, ite_eq_right Bool.false_ne_true]
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.beq_eq, decide_eq_true_eq]
    exact (prime_iff_gcd_prim7 (by omega) hn).symm

private def countPrimesUpTo : ℕ → ℕ
  | 0 => 0
  | n + 1 => countPrimesUpTo n + if isPrimeLt121 n then 1 else 0

private lemma primeCounting'_eq_countPrimesUpTo {n : ℕ} (hn : n ≤ 121) :
    Nat.primeCounting' n = countPrimesUpTo n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting', ih (by omega), countPrimesUpTo]
    have h := isPrimeLt121_eq_decide_prime (by omega : n < 121)
    by_cases hp : n.Prime <;> simp [hp] at h ⊢ <;> simp [h]

private lemma primeCounting_eq_countPrimesUpTo {n : ℕ} (hn : n ≤ 120) :
    Nat.primeCounting n = countPrimesUpTo (n + 1) := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  exact primeCounting'_eq_countPrimesUpTo (by omega)

private lemma nthPrime1_of_prime_counting {k p : ℕ} (hp2 : 2 ≤ p) (hp : p < 121)
    (hfp : isPrimeLt121 p = true) (hpc : countPrimesUpTo (p + 1) = k) :
    nthPrime1 k = p := by
  have hprime : p.Prime := of_decide_eq_true ((isPrimeLt121_eq_decide_prime hp).symm.trans hfp)
  have hpc' : Nat.primeCounting p = k :=
    (primeCounting_eq_countPrimesUpTo (by omega)).trans hpc
  rw [← hpc']
  exact (nthPrime1_primeCounting_eq_iff hp2).mpr hprime

/-- Counterexample under standard Lean axioms to stopping the post-$k^*$ search as soon as
$a k + b p_k > n$ (even when requiring a local increase at that step). For $n = 7$, $a = -3$,
$b = 1$: the iterative sequence stabilizes at $k^* = 15$, both $k = 15, 16$ satisfy
$-3 k + p_k < 7$, and $k = 17 > k^*$ satisfies $-3 \cdot 16 + p_{16} < -3 \cdot 17 + p_{17}$ and
$7 < -3 \cdot 17 + p_{17} = 8$, yet $k = 18$ is a solution (`EqSol 7 (-3) 1 18`). -/
theorem stopping_exceed_counterexample :
    iterStep 7 (-3) 1 15 = 15 ∧
      (∀ j, 5 ≤ j → iterSeq 7 (-3) 1 j = 15) ∧
      (-3 : ℤ) * 15 + (nthPrime1 15 : ℤ) < 7 ∧
      (-3 : ℤ) * 16 + (nthPrime1 16 : ℤ) < 7 ∧
      (-3 : ℤ) * 16 + (nthPrime1 16 : ℤ) < (-3 : ℤ) * 17 + (nthPrime1 17 : ℤ) ∧
      7 < (-3 : ℤ) * 17 + (nthPrime1 17 : ℤ) ∧
      EqSol 7 (-3) 1 18 := by
  have h0 : iterSeq 7 (-3) 1 0 = 4 := by
    rw [iterSeq_zero]
    exact (primeCounting_eq_countPrimesUpTo (by decide)).trans rfl
  have h1 : iterSeq 7 (-3) 1 1 = 8 := by
    rw [iterSeq_succ, iterStep_def, h0]
    exact (primeCounting_eq_countPrimesUpTo (by decide)).trans rfl
  have h2 : iterSeq 7 (-3) 1 2 = 11 := by
    rw [iterSeq_succ, iterStep_def, h1]
    exact (primeCounting_eq_countPrimesUpTo (by decide)).trans rfl
  have h3 : iterSeq 7 (-3) 1 3 = 12 := by
    rw [iterSeq_succ, iterStep_def, h2]
    exact (primeCounting_eq_countPrimesUpTo (by decide)).trans rfl
  have h4 : iterSeq 7 (-3) 1 4 = 14 := by
    rw [iterSeq_succ, iterStep_def, h3]
    exact (primeCounting_eq_countPrimesUpTo (by decide)).trans rfl
  have h5 : iterSeq 7 (-3) 1 5 = 15 := by
    rw [iterSeq_succ, iterStep_def, h4]
    exact (primeCounting_eq_countPrimesUpTo (by decide)).trans rfl
  have hfix : iterStep 7 (-3) 1 15 = 15 := by
    rw [iterStep_def]
    exact (primeCounting_eq_countPrimesUpTo (by decide)).trans rfl
  have hstab : ∀ j, 5 ≤ j → iterSeq 7 (-3) 1 j = 15 := by
    intro j hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    induction m with
    | zero => exact h5
    | succ m ih =>
      rw [Nat.add_assoc, iterSeq_succ, ih (by omega), hfix]
  have hp15 : nthPrime1 15 = 47 := nthPrime1_of_prime_counting (by decide) (by decide) rfl rfl
  have hp16 : nthPrime1 16 = 53 := nthPrime1_of_prime_counting (by decide) (by decide) rfl rfl
  have hp17 : nthPrime1 17 = 59 := nthPrime1_of_prime_counting (by decide) (by decide) rfl rfl
  have hp18 : nthPrime1 18 = 61 := nthPrime1_of_prime_counting (by decide) (by decide) rfl rfl
  refine ⟨hfix, hstab, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp15]; norm_num
  · rw [hp16]; norm_num
  · rw [hp16, hp17]; norm_num
  · rw [hp17]; norm_num
  · rw [eqSol_iff, hp18]
    exact ⟨by decide, by norm_num⟩

/-! ### Repaired finite search bounds and asymptotic growth (standard axioms) -/

/-- For $b > 0$, every solution $k$ of $n = a k + b p_k$ lies strictly below
`linearPrimeSearchBound n a b`. -/
theorem eqSol_lt_linearPrimeSearchBound {n a b : ℤ} (hb : 0 < b) {k : ℕ}
    (hk : EqSol n a b k) : k < linearPrimeSearchBound n a b := by
  rw [eqSol_iff] at hk
  by_contra! hge
  have hlt := linearPrimeSearchBound_spec hb hge
  linarith [hk.2]

/-- Sound finite search characterization for $n = a k + b p_k$ ($b > 0$): $k$ is a solution if
and only if $k \in [1, \mathrm{linearPrimeSearchBound}(n, a, b))$ and $n = a k + b p_k$. -/
theorem eqSol_iff_mem_search_Ico {n a b : ℤ} (hb : 0 < b) (k : ℕ) :
    EqSol n a b k ↔
      k ∈ Finset.Ico 1 (linearPrimeSearchBound n a b) ∧
        n = a * (k : ℤ) + b * (nthPrime1 k : ℤ) := by
  constructor
  · intro hk
    have hlt := eqSol_lt_linearPrimeSearchBound hb hk
    rw [eqSol_iff] at hk
    exact ⟨Finset.mem_Ico.mpr ⟨hk.1, hlt⟩, hk.2⟩
  · rintro ⟨hmem, heq⟩
    exact (eqSol_iff n a b k).mpr ⟨(Finset.mem_Ico.mp hmem).1, heq⟩

/-- When $a < 0$ and $b > 0$, if the iterative sequence stabilizes at $k^*$, every solution $s$ of
$n = a k + b p_k$ lies in the finite interval $[k^* + 1, \mathrm{linearPrimeSearchBound}(n, a, b))$.
-/
theorem eqSol_mem_Ico_succ_fixedPoint_searchBound {n a b : ℤ} (ha : a < 0) (hb : 0 < b)
    {kStar : ℕ} (hconv : ∃ J : ℕ, ∀ j, J ≤ j → iterSeq n a b j = kStar) {s : ℕ}
    (hs : EqSol n a b s) : s ∈ Finset.Ico (kStar + 1) (linearPrimeSearchBound n a b) := by
  obtain ⟨J, hJ⟩ := hconv
  have hlt_kStar : kStar < s := by
    have h := iterSeq_neg_lt_eqSol ha hb hs J
    rwa [hJ J le_rfl] at h
  have hlt_bound : s < linearPrimeSearchBound n a b := eqSol_lt_linearPrimeSearchBound hb hs
  exact Finset.mem_Ico.mpr ⟨hlt_kStar, hlt_bound⟩

/-- Repaired general theory for $a < 0$, $b > 0$ proved under standard Lean axioms:
1. if $-b < a$, then $k \mapsto a k + b p_k$ is strictly increasing on $k \ge 1$;
2. in all cases, $a k + b p_k \to +\infty$ as $k \to \infty$;
3. for every $k \ge \mathrm{linearPrimeSearchBound}(n, a, b)$, $n < a k + b p_k$;
4. the solution set $\{k \in \mathbb{N} : \mathrm{EqSol}\ n\ a\ b\ k\}$ is finite; and
5. the iterative sequence $(k_j)$ converges to a fixed point $k^*$ such that every solution $s$
   lies strictly between $k^*$ and $\mathrm{linearPrimeSearchBound}(n, a, b)$. -/
theorem repaired_neg_search_summary (n : ℤ) {a b : ℤ} (ha : a < 0) (hb : 0 < b) :
    (-b < a → StrictMonoOn (fun k : ℕ ↦ a * (k : ℤ) + b * (nthPrime1 k : ℤ)) (Set.Ici 1)) ∧
      Filter.Tendsto (fun k : ℕ ↦ a * (k : ℤ) + b * (nthPrime1 k : ℤ))
        Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, linearPrimeSearchBound n a b ≤ k →
        n < a * (k : ℤ) + b * (nthPrime1 k : ℤ)) ∧
      {k : ℕ | EqSol n a b k}.Finite ∧
      ∃ kStar J : ℕ, iterStep n a b kStar = kStar ∧
        (∀ j, J ≤ j → iterSeq n a b j = kStar) ∧
        ∀ s : ℕ, EqSol n a b s → s ∈ Finset.Ico (kStar + 1) (linearPrimeSearchBound n a b) := by
  obtain ⟨_, kStar, J, hfix, hJ⟩ := iterSeq_neg_converges ha hb n
  refine ⟨fun hba ↦ strictMonoOn_linearPrime_of_neg_lt hb hba, tendsto_linearPrime_atTop a hb,
    fun k hk ↦ linearPrimeSearchBound_spec hb hk, finite_eqSol n a hb,
    kStar, J, hfix, hJ, fun s hs ↦ ?_⟩
  exact eqSol_mem_Ico_succ_fixedPoint_searchBound ha hb ⟨J, hJ⟩ hs

end Papers.arxiv_2111_14234
