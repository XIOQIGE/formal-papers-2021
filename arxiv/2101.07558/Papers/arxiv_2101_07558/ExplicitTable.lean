module

public import Papers.arxiv_2101_07558.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sums of Consecutive Prime Squares: Explicit Table, Small-Regime Bound, and Counterexamples

Explicit finite evaluations, the complete table of natural numbers below `5000` representable as
sums of consecutive prime squares, the small-regime upper bound for `1 < x < 5000`, and concrete
counterexamples documenting intermediate statement discrepancies in `arXiv:2101.07558v1`.

Because `Nat.nth Nat.Prime` is noncomputable, we first construct a verified trial-division
primality test below `1100` (`37 ^ 2 = 1369 > 1100`) and prove that the resulting prime list agrees
index-for-index with `Nat.nth Nat.Prime`. This reduces finite evaluations of
`consecPrimeSqSum`, `IsConsecPrimeSqSum`, `consecPrimeSqCount`, and
`consecPrimeSqLenCount` to fast decidable arithmetic.

## Main declarations

- `consecPrimeSqSum_six_four_eq_2020`, `isConsecPrimeSqSum_2020`: representation
  $2020 = 17^2 + 19^2 + 23^2 + 29^2$.
- `consecPrimeSqSum_five_five_eq_2189`, `isConsecPrimeSqSum_2189`,
  `isLeast_gt_2020_isConsecPrimeSqSum`: representation
  $2189 = 13^2 + 17^2 + 19^2 + 23^2 + 29^2$ as the least consecutive prime square sum exceeding
  $2020$.
- `nth_prime_thirteen_mul_fourteen_eq_2021`: consecutive prime factorization
  $43 \cdot 47 = 2021$.
- `consecPrimeSqSumsBelow5000`: the strictly increasing `91`-element list of all consecutive
  prime square sums below `5000`, with membership equivalences
  `mem_consecPrimeSqSumsBelow5000_iff` and `mem_consecPrimeSqSumsBelow5000_iff_le`, and
  exact values `consecPrimeSqCount_200`, `consecPrimeSqCount_1000`,
  `consecPrimeSqCount_3500`, and `consecPrimeSqCount_5000`.
- `consecPrimeSqCount_lt_upperBound_of_lt_5000`: verification of
  $\mathrm{scp}(x) < 10.9558 \, x^{2/3} (\log x)^{-4/3}$ across the finite regime $1 < x < 5000$.
- `errata_sec2_len_typo_counterexample`, `errata_up1_rightmost_reversed`,
  `errata_up1_end_to_end_counterexample_650`, `errata_cutoff_cubic_log_lt_5000`,
  `errata_collision_14720439`: formal witnesses for the four intermediate statement
  discrepancies in the upper-bound proof.

## Source correspondence

- `main.tex` (`arXiv:2101.07558v1`), opening motivation:
  representations of $2020$ and $2189$, least representable integer above $2020$, and
  $2021 = 43 \cdot 47$ (`consecPrimeSqSum_six_four_eq_2020`,
  `isConsecPrimeSqSum_2020`, `consecPrimeSqSum_five_five_eq_2189`,
  `isConsecPrimeSqSum_2189`, `isLeast_gt_2020_isConsecPrimeSqSum`,
  `nth_prime_thirteen_mul_fourteen_eq_2021`).
- `main.tex` (`arXiv:2101.07558v1`), explicit table below $5000$:
  complete list of $91$ values (`consecPrimeSqSumsBelow5000`,
  `mem_consecPrimeSqSumsBelow5000_iff`, `consecPrimeSqCount_5000`) and finite-regime main
  bound (`consecPrimeSqCount_lt_upperBound_of_lt_5000`).

## Formalization Notes

- Four intermediate proof steps in `main.tex` (`arXiv:2101.07558v1`,
  Section 2) exhibit statement discrepancies documented formally here:
  1. Writing $n = \mathrm{scp}(x)$ in place of $n = \mathrm{scp}_m(x)$ before `up1` fails at
     $x = 20, m = 2$ (`errata_sec2_len_typo_counterexample`).
  2. The rightmost inequality of display `up1` is reversed for every $m \ge 2$ and $x > m$
     (`errata_up1_rightmost_reversed`), and the resulting end-to-end bound on
     $\mathrm{scp}_2(x)$ fails at $x = 650$ (`errata_up1_end_to_end_counterexample_650`).
  3. Substituting `Mx` into $\frac{1}{12} M^3 (\log M)^2$ yields a value strictly below $x$ at
     $x = 5000$ (`errata_cutoff_cubic_log_lt_5000`).
  4. Multi-length collisions such as $14{,}720{,}439$ (at lengths $15$ and $87$) make
     $\mathrm{scp}(x) < \sum_{1 \le m \le M} \mathrm{scp}_m(x)$ strict
     (`errata_collision_14720439`).
-/

public section

namespace Papers.arxiv_2101_07558

section ComputablePrimes

private def smallPrimeTrialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrimeLt1100 (p : ℕ) : Bool :=
  decide (2 ≤ p) && smallPrimeTrialDivisors.all fun d ↦ (p == d) || (p % d != 0)

private def primeListBelow (B : ℕ) : List ℕ :=
  (List.range B).filter isPrimeLt1100

private def consecPrimeSqSumFrom (L : List ℕ) (n m : ℕ) : ℕ :=
  (((L.drop n).take m).map (· ^ 2)).sum

private lemma mem_smallPrimeTrialDivisors_of_lt_37 :
    ∀ q ∈ List.range 37,
      2 ≤ q → (q = 2 ∨ q % 2 ≠ 0) → (q = 3 ∨ q % 3 ≠ 0) → (q = 5 ∨ q % 5 ≠ 0) →
        q ∈ smallPrimeTrialDivisors := by
  decide

private lemma two_le_of_mem_smallPrimeTrialDivisors :
    ∀ d ∈ smallPrimeTrialDivisors, 2 ≤ d := by
  decide

private lemma isPrimeLt1100_eq_true_iff {p : ℕ} (hp1100 : p < 1100) :
    isPrimeLt1100 p = true ↔ p.Prime := by
  unfold isPrimeLt1100
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hp2, hdiv⟩
    by_contra hnp
    have hne1 : p ≠ 1 := by omega
    let q := p.minFac
    have hqp : q.Prime := Nat.minFac_prime hne1
    have hqdvd : q ∣ p := Nat.minFac_dvd p
    have hqsq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hq37 : q < 37 := by nlinarith
    have hq_mem : q ∈ smallPrimeTrialDivisors := by
      refine mem_smallPrimeTrialDivisors_of_lt_37 q (List.mem_range.mpr hq37) hqp.two_le ?_ ?_ ?_
      · by_cases h2 : q % 2 = 0
        · left
          rcases hqp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
        · exact Or.inr h2
      · by_cases h3 : q % 3 = 0
        · left
          rcases hqp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
        · exact Or.inr h3
      · by_cases h5 : q % 5 = 0
        · left
          rcases hqp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h5) with h | h <;> omega
        · exact Or.inr h5
    rcases hdiv q hq_mem with hqeq | hmod
    · rw [hqeq] at hnp
      exact hnp hqp
    · exact hmod (Nat.mod_eq_zero_of_dvd hqdvd)
  · intro hp
    refine ⟨hp.two_le, fun d hd ↦ ?_⟩
    have hd2 : 2 ≤ d := two_le_of_mem_smallPrimeTrialDivisors d hd
    by_cases hmod : p % d = 0
    · left
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl
      · omega
      · rfl
    · exact Or.inr hmod

private lemma pairwise_lt_primeListBelow (B : ℕ) : (primeListBelow B).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private lemma nth_prime_eq_primeListBelow {B i : ℕ} (hB : B ≤ 1100)
    (hi : i < (primeListBelow B).length) :
    Nat.nth Nat.Prime i = (primeListBelow B)[i] := by
  classical
  set L := primeListBelow B
  set p := L[i]
  have hp_mem : p ∈ L := List.getElem_mem hi
  have hp_filt : p ∈ (List.range B).filter isPrimeLt1100 := hp_mem
  rw [List.mem_filter, List.mem_range] at hp_filt
  have hpB : p < B := hp_filt.1
  have hp_prime : p.Prime := (isPrimeLt1100_eq_true_iff (hpB.trans_le hB)).mp hp_filt.2
  have hpair : L.Pairwise (· < ·) := pairwise_lt_primeListBelow B
  have hnodup_take : (L.take i).Nodup := hpair.imp (fun h ↦ ne_of_lt h) |>.take
  have hset : (Finset.range p).filter Nat.Prime = (L.take i).toFinset := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨hqp, hqprime⟩
      have hqB : q < B := hqp.trans hpB
      have hqL : q ∈ L := by
        change q ∈ (List.range B).filter isPrimeLt1100
        rw [List.mem_filter, List.mem_range]
        exact ⟨hqB, (isPrimeLt1100_eq_true_iff (hqB.trans_le hB)).mpr hqprime⟩
      rcases List.mem_iff_getElem.mp hqL with ⟨j, hj, rfl⟩
      have hji : j < i := by
        by_contra hnot
        rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | hij
        · exact Nat.lt_irrefl _ hqp
        · have hlt : L[i] < L[j] := List.pairwise_iff_getElem.mp hpair i j hi hj hij
          exact Nat.lt_asymm hqp hlt
      have hj_take : j < (L.take i).length := by
        rw [List.length_take]
        omega
      have hget : (L.take i)[j]'hj_take = L[j] := List.getElem_take
      rw [← hget]
      exact List.getElem_mem hj_take
    · intro hq_take
      rcases List.mem_iff_getElem.mp hq_take with ⟨j, hj, rfl⟩
      have hji : j < i := by
        rw [List.length_take] at hj
        omega
      have hjL : j < L.length := hji.trans hi
      rw [List.getElem_take]
      have hlt : L[j] < L[i] := List.pairwise_iff_getElem.mp hpair j i hjL hi hji
      have hj_mem : L[j] ∈ (List.range B).filter isPrimeLt1100 := List.getElem_mem hjL
      rw [List.mem_filter, List.mem_range] at hj_mem
      exact ⟨hlt, (isPrimeLt1100_eq_true_iff (hj_mem.1.trans_le hB)).mp hj_mem.2⟩
  have hcount : Nat.count Nat.Prime p = i := by
    rw [Nat.count_eq_card_filter_range, hset, List.toFinset_card_of_nodup hnodup_take,
      List.length_take, Nat.min_eq_left hi.le]
  rw [← hcount, Nat.nth_count hp_prime]

private lemma consecPrimeSqSum_eq_from {B n m : ℕ} (hB : B ≤ 1100)
    (hnm : n + m ≤ (primeListBelow B).length) :
    consecPrimeSqSum n m = consecPrimeSqSumFrom (primeListBelow B) n m := by
  induction m with
  | zero =>
    rw [consecPrimeSqSum_zero]
    rfl
  | succ m ih =>
    have hlt : n + m < (primeListBelow B).length := by omega
    have hdrop : m < ((primeListBelow B).drop n).length := by
      rw [List.length_drop]
      omega
    rw [consecPrimeSqSum_succ, ih (by omega), nth_prime_eq_primeListBelow hB hlt]
    unfold consecPrimeSqSumFrom
    rw [List.take_succ_eq_append_getElem hdrop, List.getElem_drop, List.map_append,
      List.map_singleton, List.sum_append, List.sum_singleton]

private lemma consecPrimeSqLenCount_eq_of_bounds {m c : ℕ} (hm : 1 ≤ m) (hc : 1 ≤ c) {x : ℝ}
    (hle : (consecPrimeSqSum (c - 1) m : ℝ) ≤ x) (hlt : x < (consecPrimeSqSum c m : ℝ)) :
    consecPrimeSqLenCount m x = c := by
  have h1 : c - 1 < consecPrimeSqLenCount m x :=
    (consecPrimeSqSum_le_iff_lt_consecPrimeSqLenCount hm).mp hle
  have h2 : ¬ c < consecPrimeSqLenCount m x := fun h ↦
    not_le_of_gt hlt ((consecPrimeSqSum_le_iff_lt_consecPrimeSqLenCount hm).mpr h)
  omega

end ComputablePrimes

section MotivatingRepresentations

/-- The sum of the four consecutive prime squares $17^2 + 19^2 + 23^2 + 29^2$ starting at prime
index `6` equals `2020`. -/
theorem consecPrimeSqSum_six_four_eq_2020 : consecPrimeSqSum 6 4 = 2020 := by
  rw [consecPrimeSqSum_eq_from (B := 75) (by decide) (by decide)]
  decide

/-- The natural number `2020` is representable as a sum of consecutive prime squares. -/
theorem isConsecPrimeSqSum_2020 : IsConsecPrimeSqSum 2020 := by
  rw [← consecPrimeSqSum_six_four_eq_2020]
  exact isConsecPrimeSqSum_consecPrimeSqSum (by decide)

/-- The sum of the five consecutive prime squares $13^2 + 17^2 + 19^2 + 23^2 + 29^2$ starting at
prime index `5` equals `2189`. -/
theorem consecPrimeSqSum_five_five_eq_2189 : consecPrimeSqSum 5 5 = 2189 := by
  rw [consecPrimeSqSum_eq_from (B := 75) (by decide) (by decide)]
  decide

/-- The natural number `2189` is representable as a sum of consecutive prime squares. -/
theorem isConsecPrimeSqSum_2189 : IsConsecPrimeSqSum 2189 := by
  rw [← consecPrimeSqSum_five_five_eq_2189]
  exact isConsecPrimeSqSum_consecPrimeSqSum (by decide)

/-- The product of the consecutive primes `43` (index `13`) and `47` (index `14`) equals `2021`. -/
theorem nth_prime_thirteen_mul_fourteen_eq_2021 :
    Nat.nth Nat.Prime 13 * Nat.nth Nat.Prime 14 = 2021 := by
  rw [nth_prime_eq_primeListBelow (B := 75) (by decide) (by decide),
    nth_prime_eq_primeListBelow (B := 75) (by decide) (by decide)]
  decide

end MotivatingRepresentations

section ExplicitTableBelow5000

/-- Strictly increasing list of all `91` natural numbers below `5000` that can be represented as a
sum of consecutive prime squares. -/
def consecPrimeSqSumsBelow5000 : List ℕ :=
  [4, 9, 13, 25, 34, 38, 49, 74, 83, 87, 121, 169, 170, 195, 204, 208, 289, 290, 339, 361, 364,
    373, 377, 458, 529, 579, 628, 650, 653, 662, 666, 819, 841, 890, 940, 961, 989, 1014, 1023,
    1027, 1179, 1348, 1369, 1370, 1469, 1518, 1543, 1552, 1556, 1681, 1731, 1802, 1849, 2020,
    2189, 2209, 2310, 2330, 2331, 2359, 2384, 2393, 2397, 2692, 2809, 2981, 3050, 3150, 3171,
    3271, 3320, 3345, 3354, 3358, 3481, 3530, 3700, 3721, 4011, 4058, 4061, 4350, 4489, 4519,
    4640, 4689, 4714, 4723, 4727, 4852, 4899]

/-- Unfolding equation for `consecPrimeSqSumsBelow5000`. -/
theorem consecPrimeSqSumsBelow5000_def :
    consecPrimeSqSumsBelow5000 =
      [4, 9, 13, 25, 34, 38, 49, 74, 83, 87, 121, 169, 170, 195, 204, 208, 289, 290, 339, 361,
        364, 373, 377, 458, 529, 579, 628, 650, 653, 662, 666, 819, 841, 890, 940, 961, 989,
        1014, 1023, 1027, 1179, 1348, 1369, 1370, 1469, 1518, 1543, 1552, 1556, 1681, 1731,
        1802, 1849, 2020, 2189, 2209, 2310, 2330, 2331, 2359, 2384, 2393, 2397, 2692, 2809,
        2981, 3050, 3150, 3171, 3271, 3320, 3345, 3354, 3358, 3481, 3530, 3700, 3721, 4011,
        4058, 4061, 4350, 4489, 4519, 4640, 4689, 4714, 4723, 4727, 4852, 4899] := by
  rfl

/-- There are `91` entries in `consecPrimeSqSumsBelow5000`. -/
@[simp]
theorem length_consecPrimeSqSumsBelow5000 : consecPrimeSqSumsBelow5000.length = 91 := by
  decide

/-- All entries of `consecPrimeSqSumsBelow5000` are pairwise distinct. -/
theorem nodup_consecPrimeSqSumsBelow5000 : consecPrimeSqSumsBelow5000.Nodup := by
  have hpair : consecPrimeSqSumsBelow5000.Pairwise (· < ·) := by decide
  exact hpair.imp fun h ↦ ne_of_lt h

private def rawSumsLe5000 : List ℕ :=
  ((List.range 20).flatMap fun n ↦
    ((List.range 21).filter fun m ↦ decide (1 ≤ m ∧ n + m ≤ 20)).map fun m ↦
      consecPrimeSqSumFrom (primeListBelow 75) n m).filter fun k ↦ decide (k ≤ 5000)

private lemma mem_consecPrimeSqSumsBelow5000_of_mem_raw :
    ∀ k ∈ rawSumsLe5000, k ∈ consecPrimeSqSumsBelow5000 := by
  decide

private lemma mem_raw_of_mem_consecPrimeSqSumsBelow5000 :
    ∀ k ∈ consecPrimeSqSumsBelow5000, k ∈ rawSumsLe5000 := by
  decide

private lemma lt_5000_of_mem_consecPrimeSqSumsBelow5000 :
    ∀ k ∈ consecPrimeSqSumsBelow5000, k < 5000 := by
  decide

private lemma nth_prime_twenty_eq_73 : Nat.nth Nat.Prime 20 = 73 := by
  rw [nth_prime_eq_primeListBelow (B := 75) (by decide) (by decide)]
  decide

/-- A natural number belongs to `consecPrimeSqSumsBelow5000` if and only if it is at most
`5000` and representable as a sum of consecutive prime squares. -/
theorem mem_consecPrimeSqSumsBelow5000_iff_le {k : ℕ} :
    k ∈ consecPrimeSqSumsBelow5000 ↔ k ≤ 5000 ∧ IsConsecPrimeSqSum k := by
  constructor
  · intro hk
    have hklt : k < 5000 := lt_5000_of_mem_consecPrimeSqSumsBelow5000 k hk
    have hraw : k ∈ rawSumsLe5000 := mem_raw_of_mem_consecPrimeSqSumsBelow5000 k hk
    unfold rawSumsLe5000 at hraw
    simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map, decide_eq_true_eq]
      at hraw
    rcases hraw with ⟨⟨n, hn, m, ⟨-, hm1, hnm20⟩, hsum⟩, -⟩
    have hlen : (primeListBelow 75).length = 21 := by decide
    have hnm : n + m ≤ (primeListBelow 75).length := by omega
    rw [← consecPrimeSqSum_eq_from (B := 75) (by decide) hnm] at hsum
    exact ⟨hklt.le, isConsecPrimeSqSum_def k |>.mpr ⟨n, m, hm1, hsum⟩⟩
  · rintro ⟨hk5000, hk⟩
    rw [isConsecPrimeSqSum_def] at hk
    rcases hk with ⟨n, m, hm1, rfl⟩
    have hnm20 : n + m ≤ 20 := by
      by_contra hgt
      have hidx : 20 ≤ n + (m - 1) := by omega
      have hsplit : consecPrimeSqSum n m =
          consecPrimeSqSum n (m - 1) + (Nat.nth Nat.Prime (n + (m - 1))) ^ 2 := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        exact consecPrimeSqSum_succ n (m - 1)
      have hp73 : 73 ≤ Nat.nth Nat.Prime (n + (m - 1)) := by
        rw [← nth_prime_twenty_eq_73]
        exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hidx
      have hsq : 73 ^ 2 ≤ (Nat.nth Nat.Prime (n + (m - 1))) ^ 2 := Nat.pow_le_pow_left hp73 2
      omega
    have hlen : (primeListBelow 75).length = 21 := by decide
    have hfrom : consecPrimeSqSum n m = consecPrimeSqSumFrom (primeListBelow 75) n m :=
      consecPrimeSqSum_eq_from (B := 75) (by decide) (by omega)
    refine mem_consecPrimeSqSumsBelow5000_of_mem_raw _ ?_
    unfold rawSumsLe5000
    simp only [List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨n, by omega, m, ⟨by omega, hm1, hnm20⟩, hfrom.symm⟩, hk5000⟩

/-- A natural number belongs to `consecPrimeSqSumsBelow5000` if and only if it is strictly
less than `5000` and representable as a sum of consecutive prime squares. -/
@[simp]
theorem mem_consecPrimeSqSumsBelow5000_iff {k : ℕ} :
    k ∈ consecPrimeSqSumsBelow5000 ↔ k < 5000 ∧ IsConsecPrimeSqSum k := by
  refine ⟨fun hk ↦ ⟨lt_5000_of_mem_consecPrimeSqSumsBelow5000 k hk,
    (mem_consecPrimeSqSumsBelow5000_iff_le.mp hk).2⟩, ?_⟩
  rintro ⟨hk, hsum⟩
  exact mem_consecPrimeSqSumsBelow5000_iff_le.mpr ⟨hk.le, hsum⟩

private lemma le_2189_of_mem_below5000_gt_2020 :
    ∀ k ∈ consecPrimeSqSumsBelow5000, 2020 < k → 2189 ≤ k := by
  decide

/-- Among all natural numbers strictly greater than `2020` that are representable as sums of
consecutive prime squares, `2189` is the least. -/
theorem isLeast_gt_2020_isConsecPrimeSqSum :
    IsLeast {k : ℕ | 2020 < k ∧ IsConsecPrimeSqSum k} 2189 := by
  refine ⟨⟨by decide, isConsecPrimeSqSum_2189⟩, ?_⟩
  rintro k ⟨hk2020, hk⟩
  by_cases hk5000 : k < 5000
  · exact le_2189_of_mem_below5000_gt_2020 k
      (mem_consecPrimeSqSumsBelow5000_iff.mpr ⟨hk5000, hk⟩) hk2020
  · omega

private lemma consecPrimeSqCount_nat_eq_countP {N : ℕ} (hN : N ≤ 5000) :
    consecPrimeSqCount (N : ℝ) =
      consecPrimeSqSumsBelow5000.countP fun k ↦ decide (k ≤ N) := by
  rw [consecPrimeSqCount_def]
  have hset : {k : ℕ | (k : ℝ) ≤ (N : ℝ) ∧ IsConsecPrimeSqSum k} =
      ((consecPrimeSqSumsBelow5000.filter fun k ↦ decide (k ≤ N)).toFinset : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Nat.cast_le, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq, mem_consecPrimeSqSumsBelow5000_iff_le]
    constructor
    · rintro ⟨hkN, hk⟩
      exact ⟨⟨hkN.trans hN, hk⟩, hkN⟩
    · rintro ⟨⟨-, hk⟩, hkN⟩
      exact ⟨hkN, hk⟩
  have hnodup : (consecPrimeSqSumsBelow5000.filter fun k ↦ decide (k ≤ N)).Nodup :=
    nodup_consecPrimeSqSumsBelow5000.filter _
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, List.countP_eq_length_filter]

/-- Exactly `14` natural numbers at most `200` are sums of consecutive prime squares. -/
@[simp]
theorem consecPrimeSqCount_200 : consecPrimeSqCount 200 = 14 := by
  rw [show (200 : ℝ) = ((200 : ℕ) : ℝ) by norm_num, consecPrimeSqCount_nat_eq_countP (by decide)]
  decide

/-- Exactly `37` natural numbers at most `1000` are sums of consecutive prime squares. -/
@[simp]
theorem consecPrimeSqCount_1000 : consecPrimeSqCount 1000 = 37 := by
  rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, consecPrimeSqCount_nat_eq_countP (by decide)]
  decide

/-- Exactly `75` natural numbers at most `3500` are sums of consecutive prime squares. -/
@[simp]
theorem consecPrimeSqCount_3500 : consecPrimeSqCount 3500 = 75 := by
  rw [show (3500 : ℝ) = ((3500 : ℕ) : ℝ) by norm_num, consecPrimeSqCount_nat_eq_countP (by decide)]
  decide

/-- Exactly `91` natural numbers at most `5000` are sums of consecutive prime squares. -/
@[simp]
theorem consecPrimeSqCount_5000 : consecPrimeSqCount 5000 = 91 := by
  rw [consecPrimeSqCount_def]
  have hset : {k : ℕ | (k : ℝ) ≤ 5000 ∧ IsConsecPrimeSqSum k} =
      (consecPrimeSqSumsBelow5000.toFinset : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset,
      mem_consecPrimeSqSumsBelow5000_iff_le]
    exact ⟨fun ⟨h, hk⟩ ↦ ⟨by exact_mod_cast h, hk⟩, fun ⟨h, hk⟩ ↦ ⟨by exact_mod_cast h, hk⟩⟩
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup nodup_consecPrimeSqSumsBelow5000,
    length_consecPrimeSqSumsBelow5000]

end ExplicitTableBelow5000

section LogAndSmallRegimeBounds

private lemma log_lt_div_of_pow_lt {x : ℝ} {p q : ℕ} (hx : 0 < x) (hq : 0 < q)
    (h : x ^ q < (2718 / 1000 : ℝ) ^ p) : Real.log x < (p : ℝ) / q := by
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hexp : x ^ q < Real.exp p := by
    calc
      x ^ q < (2718 / 1000 : ℝ) ^ p := h
      _ ≤ (Real.exp 1) ^ p := pow_le_pow_left₀ (by positivity) he.le p
      _ = Real.exp p := by rw [← Real.exp_nat_mul, mul_one]
  have hlog := Real.log_lt_log (pow_pos hx q) hexp
  rw [Real.log_pow, Real.log_exp] at hlog
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  exact (lt_div_iff₀' hqpos).mpr hlog

private lemma div_lt_log_of_pow_lt {x : ℝ} {p q : ℕ} (hq : 0 < q)
    (h : (2719 / 1000 : ℝ) ^ p < x ^ q) : (p : ℝ) / q < Real.log x := by
  have he : Real.exp 1 < (2719 / 1000 : ℝ) := by
    linarith [Real.exp_one_lt_d9]
  have hexp : Real.exp p < x ^ q := by
    calc
      Real.exp p = (Real.exp 1) ^ p := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (2719 / 1000 : ℝ) ^ p := pow_le_pow_left₀ (Real.exp_pos 1).le he.le p
      _ < x ^ q := h
  have hlog := Real.log_lt_log (Real.exp_pos p) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  exact (div_lt_iff₀' hqpos).mpr hlog

private lemma rpow_two_thirds_div_log_eq {x : ℝ} (hx1 : 1 < x) :
    x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ) =
      (Real.sqrt x / Real.log x) ^ (4 / 3 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  rw [Real.div_rpow (Real.sqrt_nonneg x) hlog.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
  norm_num

private lemma three_halves_lt_upperBound_factor {x : ℝ} (hx1 : 1 < x) :
    (3 / 2 : ℝ) < x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hu : 0 < Real.sqrt x / Real.exp 1 := _root_.div_pos (Real.sqrt_pos.mpr hx0) (Real.exp_pos 1)
  have hlog_le := Real.log_le_sub_one_of_pos hu
  rw [Real.log_div (Real.sqrt_pos.mpr hx0).ne' (Real.exp_pos 1).ne', Real.log_sqrt hx0.le,
    Real.log_exp] at hlog_le
  have hratio : Real.exp 1 / 2 ≤ Real.sqrt x / Real.log x := by
    rw [div_le_div_iff₀ (by norm_num) hlog]
    have hmul : Real.log x * Real.exp 1 ≤ 2 * Real.sqrt x := by
      have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
      have h1 : (Real.log x / 2) * Real.exp 1 ≤ (Real.sqrt x / Real.exp 1) * Real.exp 1 := by
        nlinarith
      rw [div_mul_cancel₀ _ hexp1.ne'] at h1
      linarith
    linarith
  have he : (2718 / 2000 : ℝ) < Real.exp 1 / 2 := by linarith [Real.exp_one_gt_d9]
  have hpow4 : (3 / 2 : ℝ) ^ 3 < (Real.sqrt x / Real.log x) ^ 4 := by
    calc
      (3 / 2 : ℝ) ^ 3 < (2718 / 2000 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.sqrt x / Real.log x) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (he.le.trans hratio) 4
  have hrpow := Real.rpow_lt_rpow (by positivity) hpow4 (show (0 : ℝ) < 1 / 3 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show ((4 : ℕ) : ℝ) * (1 / 3 : ℝ) = 4 / 3 by norm_num,
    ← rpow_two_thirds_div_log_eq hx1] at hrpow
  exact hrpow

private lemma sqrt_div_log_mono {a x : ℝ} (ha8 : 8 ≤ a) (hax : a ≤ x) :
    Real.sqrt a / Real.log a ≤ Real.sqrt x / Real.log x := by
  have ha1 : 1 < a := by linarith
  have hx1 : 1 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  have hloga : 0 < Real.log a := Real.log_pos ha1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hloga2 : 2 ≤ Real.log a := by
    have hlt : (2 : ℕ) / (1 : ℕ) < Real.log a :=
      div_lt_log_of_pow_lt (by decide) (by nlinarith)
    norm_num at hlt
    exact hlt.le
  set t := Real.sqrt x / Real.sqrt a
  have ht0 : 0 < t := _root_.div_pos (Real.sqrt_pos.mpr hx0) (Real.sqrt_pos.mpr ha0)
  have ht1 : 1 ≤ t := (one_le_div (Real.sqrt_pos.mpr ha0)).mpr (Real.sqrt_le_sqrt hax)
  have hlogt := Real.log_le_sub_one_of_pos ht0
  have hlogt_eq : Real.log t = (Real.log x - Real.log a) / 2 := by
    simp only [t]
    rw [Real.log_div (Real.sqrt_pos.mpr hx0).ne' (Real.sqrt_pos.mpr ha0).ne',
      Real.log_sqrt hx0.le, Real.log_sqrt ha0.le]
    ring
  rw [hlogt_eq] at hlogt
  have hbound : Real.log x ≤ Real.log a * t := by nlinarith
  rw [div_le_div_iff₀ hloga hlogx]
  have hmul : Real.log x * Real.sqrt a ≤ Real.log a * Real.sqrt x := by
    have h := mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg a)
    have hta : Real.log a * t * Real.sqrt a = Real.log a * Real.sqrt x := by
      simp only [t]
      rw [mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr ha0).ne']
    linarith
  linarith

private lemma step_upperBound {a b x : ℝ} {c p q : ℕ}
    (ha8 : 8 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hcount : consecPrimeSqCount b = c) (hq : 0 < q)
    (hexp : a ^ q < (2718 / 1000 : ℝ) ^ p)
    (hcube : ((c : ℝ) * 10000 / 109558) ^ 3 < a ^ 2 / ((p : ℝ) / q) ^ 4) :
    (consecPrimeSqCount x : ℝ) <
      (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) := by
  have ha1 : 1 < a := by linarith
  have hx1 : 1 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  have hloga0 : 0 < Real.log a := Real.log_pos ha1
  have hlogx0 : 0 < Real.log x := Real.log_pos hx1
  have hloga_lt : Real.log a < (p : ℝ) / q := log_lt_div_of_pow_lt ha0 hq hexp
  have hpq0 : 0 < (p : ℝ) / q := hloga0.trans hloga_lt
  have hdiv_lt : Real.sqrt a / ((p : ℝ) / q) < Real.sqrt a / Real.log a :=
    div_lt_div_of_pos_left (Real.sqrt_pos.mpr ha0) hloga0 hloga_lt
  have hpow4 : a ^ 2 / ((p : ℝ) / q) ^ 4 < (Real.sqrt a / Real.log a) ^ 4 := by
    have heq : (Real.sqrt a / ((p : ℝ) / q)) ^ 4 = a ^ 2 / ((p : ℝ) / q) ^ 4 := by
      rw [div_pow, show (Real.sqrt a) ^ 4 = (Real.sqrt a ^ 2) ^ 2 by ring, Real.sq_sqrt ha0.le]
    rw [← heq]
    exact pow_lt_pow_left₀ hdiv_lt (by positivity) (by decide)
  have hlt4 : ((c : ℝ) * 10000 / 109558) ^ 3 < (Real.sqrt x / Real.log x) ^ 4 :=
    (hcube.trans hpow4).trans_le
      (pow_le_pow_left₀ (by positivity) (sqrt_div_log_mono ha8 hax) 4)
  have hrpow := Real.rpow_lt_rpow (by positivity) hlt4 (show (0 : ℝ) < 1 / 3 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show ((4 : ℕ) : ℝ) * (1 / 3 : ℝ) = 4 / 3 by norm_num,
    ← rpow_two_thirds_div_log_eq hx1] at hrpow
  have hcx : (consecPrimeSqCount x : ℝ) ≤ c := by
    exact_mod_cast (monotone_consecPrimeSqCount hxb).trans_eq hcount
  linarith

/-- For every real threshold `1 < x < 5000`, the consecutive prime square counting function
satisfies $\mathrm{scp}(x) < 10.9558 \, x^{2/3} (\log x)^{-4/3}$. -/
theorem consecPrimeSqCount_lt_upperBound_of_lt_5000 {x : ℝ} (hx1 : 1 < x) (hx5000 : x < 5000) :
    (consecPrimeSqCount x : ℝ) <
      (109558 / 10000 : ℝ) * (x ^ (2 / 3 : ℝ) / (Real.log x) ^ (4 / 3 : ℝ)) := by
  by_cases hx4 : x < 4
  · rw [consecPrimeSqCount_of_lt_four hx4, Nat.cast_zero]
    have hx0 : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos hx1
    positivity
  · by_cases hx200 : x ≤ 200
    · have hcx : (consecPrimeSqCount x : ℝ) ≤ 14 := by
        exact_mod_cast (monotone_consecPrimeSqCount hx200).trans_eq consecPrimeSqCount_200
      have hmin := three_halves_lt_upperBound_factor hx1
      linarith
    · push Not at hx200
      by_cases hx1000 : x ≤ 1000
      · exact step_upperBound (a := 200) (b := 1000) (c := 37) (p := 11) (q := 2)
          (by norm_num) hx200.le hx1000 consecPrimeSqCount_1000 (by decide)
          (by norm_num) (by norm_num)
      · push Not at hx1000
        by_cases hx3500 : x ≤ 3500
        · exact step_upperBound (a := 1000) (b := 3500) (c := 75) (p := 7) (q := 1)
            (by norm_num) hx1000.le hx3500 consecPrimeSqCount_3500 (by decide)
            (by norm_num) (by norm_num)
        · push Not at hx3500
          exact step_upperBound (a := 3500) (b := 5000) (c := 91) (p := 9) (q := 1)
            (by norm_num) hx3500.le hx5000.le consecPrimeSqCount_5000 (by decide)
            (by norm_num) (by norm_num)

end LogAndSmallRegimeBounds

section ErrataCounterexamples

/-- At `x = 20` and block length `m = 2`, the total count `consecPrimeSqCount 20 = 3` differs from
the fixed-length count `consecPrimeSqLenCount 2 20 = 1`, and substituting the total count into the
length-`2` lower bounds produces quantities strictly exceeding `20`. -/
theorem errata_sec2_len_typo_counterexample :
    consecPrimeSqCount 20 = 3 ∧
      consecPrimeSqLenCount 2 20 = 1 ∧
      (20 : ℝ) < (2 * (Nat.nth Nat.Prime (consecPrimeSqCount 20 - 1)) ^ 2 : ℝ) ∧
      (20 : ℝ) < (consecPrimeSqSum (consecPrimeSqCount 20 - 1) 2 : ℝ) := by
  have hc20 : consecPrimeSqCount 20 = 3 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, consecPrimeSqCount_nat_eq_countP (by decide)]
    decide
  have hs02 : consecPrimeSqSum 0 2 = 13 := by
    rw [consecPrimeSqSum_eq_from (B := 75) (by decide) (by decide)]
    decide
  have hs12 : consecPrimeSqSum 1 2 = 34 := by
    rw [consecPrimeSqSum_eq_from (B := 75) (by decide) (by decide)]
    decide
  have hl20 : consecPrimeSqLenCount 2 20 = 1 :=
    consecPrimeSqLenCount_eq_of_bounds (by decide) (by decide)
      (by norm_num [hs02]) (by norm_num [hs12])
  have hp2 : Nat.nth Nat.Prime 2 = 5 := by
    rw [nth_prime_eq_primeListBelow (B := 75) (by decide) (by decide)]
    decide
  have hs22 : consecPrimeSqSum 2 2 = 74 := by
    rw [consecPrimeSqSum_eq_from (B := 75) (by decide) (by decide)]
    decide
  refine ⟨hc20, hl20, ?_, ?_⟩
  · rw [hc20]
    norm_num [hp2]
  · rw [hc20]
    norm_num [hs22]

/-- For every block length `2 ≤ m` and real threshold `x > m`, replacing `(1 / 2) * log (x / m)` in
the denominator with `log x` strictly decreases the ratio rather than bounding it from above. -/
theorem errata_up1_rightmost_reversed {m : ℕ} (hm : 2 ≤ m) {x : ℝ} (hxm : (m : ℝ) < x) :
    (25102 / 10000 : ℝ) * ((x / m) ^ (1 / 2 : ℝ) / Real.log x) <
      (12551 / 10000 : ℝ) * (Real.sqrt (x / m) / ((1 / 2 : ℝ) * Real.log (x / m))) := by
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm_pos : (0 : ℝ) < m := by linarith
  have hx_pos : 0 < x := by linarith
  have hx_gt1 : 1 < x := by linarith
  have hxm_pos : 0 < x / m := _root_.div_pos hx_pos hm_pos
  have hxm_gt1 : 1 < x / m := (one_lt_div hm_pos).mpr hxm
  have hlog_xm_pos : 0 < Real.log (x / m) := Real.log_pos hxm_gt1
  have hlog_lt : Real.log (x / m) < Real.log x :=
    Real.log_lt_log hxm_pos (_root_.div_lt_self hx_pos hm_gt1)
  rw [← Real.sqrt_eq_rpow]
  have hsqrt_pos : 0 < Real.sqrt (x / m) := Real.sqrt_pos.mpr hxm_pos
  have hdiv : Real.sqrt (x / m) / Real.log x < Real.sqrt (x / m) / Real.log (x / m) :=
    div_lt_div_of_pos_left hsqrt_pos hlog_xm_pos hlog_lt
  have hrhs : (12551 / 10000 : ℝ) * (Real.sqrt (x / m) / ((1 / 2 : ℝ) * Real.log (x / m))) =
      (25102 / 10000 : ℝ) * (Real.sqrt (x / m) / Real.log (x / m)) := by
    ring
  rw [hrhs]
  linarith

/-- At `x = 650` and block length `m = 2`, the exact count `consecPrimeSqLenCount 2 650 = 7`
strictly exceeds `2.5102 * (650 / 2) ^ (1 / 2) / log 650`. -/
theorem errata_up1_end_to_end_counterexample_650 :
    consecPrimeSqLenCount 2 650 = 7 ∧
      (25102 / 10000 : ℝ) * (((650 : ℝ) / 2) ^ (1 / 2 : ℝ) / Real.log 650) <
        (consecPrimeSqLenCount 2 650 : ℝ) := by
  have hs62 : consecPrimeSqSum 6 2 = 650 := by
    rw [consecPrimeSqSum_eq_from (B := 75) (by decide) (by decide)]
    decide
  have hs72 : consecPrimeSqSum 7 2 = 890 := by
    rw [consecPrimeSqSum_eq_from (B := 75) (by decide) (by decide)]
    decide
  have hl650 : consecPrimeSqLenCount 2 650 = 7 :=
    consecPrimeSqLenCount_eq_of_bounds (by decide) (by decide)
      (by norm_num [hs62]) (by norm_num [hs72])
  refine ⟨hl650, ?_⟩
  rw [hl650, ← Real.sqrt_eq_rpow, show (650 : ℝ) / 2 = 325 by norm_num]
  have hsqrt : Real.sqrt 325 < 1803 / 100 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlog : (97 : ℝ) / 15 < Real.log 650 := by
    simpa using div_lt_log_of_pow_lt (x := 650) (p := 97) (q := 15)
      (by decide) (by norm_num)
  have hlog_pos : 0 < Real.log 650 := by linarith
  have h1 : Real.sqrt 325 / Real.log 650 < (1803 / 100 : ℝ) / ((97 : ℝ) / 15) := by
    calc
      Real.sqrt 325 / Real.log 650 < (1803 / 100 : ℝ) / Real.log 650 :=
        div_lt_div_of_pos_right hsqrt hlog_pos
      _ < (1803 / 100 : ℝ) / ((97 : ℝ) / 15) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hlog
  linarith

private lemma cutoff_arg_cubed {x : ℝ} (hx1 : 1 < x) :
    ((108 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ)) ^ 3 =
      108 * x / (Real.log x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos hx1
  rw [mul_pow, mul_pow,
    ← Real.rpow_natCast ((108 : ℝ) ^ (1 / 3 : ℝ)), ← Real.rpow_mul (by norm_num),
    show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)), ← Real.rpow_mul hx0.le,
    show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast ((Real.log x) ^ (-2 / 3 : ℝ)), ← Real.rpow_mul hlog0.le,
    show (-2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -2 by norm_num,
    Real.rpow_neg hlog0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    div_eq_mul_inv]

private lemma le_consecPrimeSqLenCutoff_of_cube_le {x : ℝ} {k : ℕ} (hx1 : 1 < x)
    (h : (k : ℝ) ^ 3 ≤ 108 * x / (Real.log x) ^ 2) : k ≤ consecPrimeSqLenCutoff x := by
  rw [consecPrimeSqLenCutoff_def]
  refine Nat.le_floor ?_
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos hx1
  set z := (108 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ)
  have hz0 : 0 ≤ z := by positivity
  rw [← cutoff_arg_cubed hx1] at h
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg k) hz0 (by decide : 3 ≠ 0)).mp h

private lemma consecPrimeSqLenCutoff_lt_of_lt_cube {x : ℝ} {k : ℕ} (hx1 : 1 < x)
    (h : 108 * x / (Real.log x) ^ 2 < (k : ℝ) ^ 3) : consecPrimeSqLenCutoff x < k := by
  rw [consecPrimeSqLenCutoff_def]
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := Real.log_pos hx1
  set z := (108 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) * (Real.log x) ^ (-2 / 3 : ℝ)
  have hz0 : 0 ≤ z := by positivity
  rw [← cutoff_arg_cubed hx1] at h
  have hlt : z < k := (pow_lt_pow_iff_left₀ hz0 (Nat.cast_nonneg k) (by decide : 3 ≠ 0)).mp h
  exact (Nat.floor_lt hz0).mpr hlt

/-- At `x = 5000`, the explicit length cutoff evaluates to `consecPrimeSqLenCutoff 5000 = 19`, and
`(1 / 12) * 19 ^ 3 * (log 19) ^ 2` is strictly smaller than `5000`. -/
theorem errata_cutoff_cubic_log_lt_5000 :
    consecPrimeSqLenCutoff 5000 = 19 ∧
      (1 / 12 : ℝ) * ((consecPrimeSqLenCutoff 5000 : ℝ) ^ 3 *
        (Real.log (consecPrimeSqLenCutoff 5000)) ^ 2) < 5000 := by
  have hlog_hi : Real.log 5000 < (26 : ℝ) / 3 := by
    simpa using log_lt_div_of_pow_lt (x := 5000) (p := 26) (q := 3)
      (by norm_num) (by decide) (by norm_num)
  have hlog_lo : (17 : ℝ) / 2 < Real.log 5000 := by
    simpa using div_lt_log_of_pow_lt (x := 5000) (p := 17) (q := 2)
      (by decide) (by norm_num)
  have hlog_pos : 0 < Real.log 5000 := by linarith
  have hle19 : 19 ≤ consecPrimeSqLenCutoff 5000 := by
    refine le_consecPrimeSqLenCutoff_of_cube_le (by norm_num) ?_
    have hsq : (Real.log 5000) ^ 2 < ((26 : ℝ) / 3) ^ 2 :=
      pow_lt_pow_left₀ hlog_hi hlog_pos.le (by decide)
    have hdiv : (108 * 5000 : ℝ) / ((26 : ℝ) / 3) ^ 2 < 108 * 5000 / (Real.log 5000) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (pow_pos hlog_pos 2) hsq
    linarith
  have hlt20 : consecPrimeSqLenCutoff 5000 < 20 := by
    refine consecPrimeSqLenCutoff_lt_of_lt_cube (by norm_num) ?_
    have hsq : ((17 : ℝ) / 2) ^ 2 < (Real.log 5000) ^ 2 :=
      pow_lt_pow_left₀ hlog_lo (by norm_num) (by decide)
    have hdiv : (108 * 5000 : ℝ) / (Real.log 5000) ^ 2 < 108 * 5000 / ((17 : ℝ) / 2) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hsq
    linarith
  have hM : consecPrimeSqLenCutoff 5000 = 19 := by omega
  refine ⟨hM, ?_⟩
  rw [hM]
  push_cast
  have hlog19_pos : 0 < Real.log 19 := Real.log_pos (by norm_num)
  have hlog19 : Real.log 19 < (56 : ℝ) / 19 := by
    simpa using log_lt_div_of_pow_lt (x := 19) (p := 56) (q := 19)
      (by norm_num) (by decide) (by norm_num)
  have hsq19 : (Real.log 19) ^ 2 < ((56 : ℝ) / 19) ^ 2 :=
    pow_lt_pow_left₀ hlog19 hlog19_pos.le (by decide)
  linarith

private lemma ncard_biUnion_finset_le_aux {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le (f a) (⋃ i ∈ s, f i)).trans (Nat.add_le_add_left ih (f a).ncard)

private def primeChunk (start len : ℕ) : List ℕ :=
  ((List.range len).map (start + ·)).filter isPrimeLt1100

private def primeList470 : List ℕ :=
  (List.range 94).filter isPrimeLt1100 ++
    (primeChunk 94 94 ++ (primeChunk 188 94 ++ (primeChunk 282 94 ++ primeChunk 376 94)))

private def primeList470to940 : List ℕ :=
  primeChunk 470 94 ++
    (primeChunk 564 94 ++ (primeChunk 658 94 ++ (primeChunk 752 94 ++ primeChunk 846 94)))

private lemma primeListBelow_940_eq :
    primeListBelow 940 = primeList470 ++ primeList470to940 := by
  unfold primeListBelow primeList470 primeList470to940 primeChunk
  rw [show (940 : ℕ) = 846 + 94 by rfl, List.range_add, List.filter_append,
    show (846 : ℕ) = 752 + 94 by rfl, List.range_add, List.filter_append,
    show (752 : ℕ) = 658 + 94 by rfl, List.range_add, List.filter_append,
    show (658 : ℕ) = 564 + 94 by rfl, List.range_add, List.filter_append,
    show (564 : ℕ) = 470 + 94 by rfl, List.range_add, List.filter_append,
    show (470 : ℕ) = 376 + 94 by rfl, List.range_add, List.filter_append,
    show (376 : ℕ) = 282 + 94 by rfl, List.range_add, List.filter_append,
    show (282 : ℕ) = 188 + 94 by rfl, List.range_add, List.filter_append,
    show (188 : ℕ) = 94 + 94 by rfl, List.range_add, List.filter_append]
  simp only [List.append_assoc]

private lemma primeListBelow_1050_split :
    primeListBelow 1050 = primeListBelow 940 ++ (primeChunk 940 55 ++ primeChunk 995 55) := by
  unfold primeListBelow primeChunk
  rw [show (1050 : ℕ) = 995 + 55 by rfl, List.range_add, List.filter_append,
    show (995 : ℕ) = 940 + 55 by rfl, List.range_add, List.filter_append, List.append_assoc]

/-- The natural number `14720439` admits consecutive prime square representations of both length
`15` (starting at index `159`) and length `87` (starting at index `31`), both lengths lie within
`consecPrimeSqLenCutoff 14720439`, and this collision makes `consecPrimeSqCount 14720439` strictly
smaller than the sum of fixed-length counts up to the cutoff. -/
theorem errata_collision_14720439 :
    consecPrimeSqSum 159 15 = 14720439 ∧
      consecPrimeSqSum 31 87 = 14720439 ∧
      87 ≤ consecPrimeSqLenCutoff 14720439 ∧
      consecPrimeSqCount 14720439 <
        ∑ m ∈ Finset.Icc 1 (consecPrimeSqLenCutoff 14720439),
          consecPrimeSqLenCount m 14720439 := by
  have hlen940 : (primeListBelow 940).length = 159 := by
    rw [primeListBelow_940_eq, List.length_append]
    decide
  have hlen_tail : (primeChunk 940 55 ++ primeChunk 995 55).length = 17 := by
    decide
  have hlen1050 : (primeListBelow 1050).length = 176 := by
    rw [primeListBelow_1050_split, List.length_append, hlen940, hlen_tail]
  have h15 : consecPrimeSqSum 159 15 = 14720439 := by
    rw [consecPrimeSqSum_eq_from (B := 1050) (by decide) (by omega), primeListBelow_1050_split]
    unfold consecPrimeSqSumFrom
    rw [List.drop_left' hlen940]
    decide
  have h87 : consecPrimeSqSum 31 87 = 14720439 := by
    rw [consecPrimeSqSum_eq_from (B := 940) (by decide) (by omega), primeListBelow_940_eq]
    decide
  have h0_118 : 14720439 < consecPrimeSqSum 0 118 := by
    have hadd : consecPrimeSqSum 0 118 = consecPrimeSqSum 0 31 + consecPrimeSqSum 31 87 :=
      consecPrimeSqSum_add 0 31 87
    have hpos := four_mul_le_consecPrimeSqSum 0 31
    omega
  have hlog : Real.log 14720439 < 17 := by
    simpa using log_lt_div_of_pow_lt (x := 14720439) (p := 17) (q := 1)
      (by norm_num) (by decide) (by norm_num)
  have hlog_pos : 0 < Real.log 14720439 := Real.log_pos (by norm_num)
  have hM176 : 176 ≤ consecPrimeSqLenCutoff 14720439 := by
    refine le_consecPrimeSqLenCutoff_of_cube_le (by norm_num) ?_
    have hsq : (Real.log 14720439) ^ 2 < (17 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlog hlog_pos.le (by decide)
    have hdiv : (108 * 14720439 : ℝ) / (17 : ℝ) ^ 2 <
        108 * 14720439 / (Real.log 14720439) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (pow_pos hlog_pos 2) hsq
    linarith
  refine ⟨h15, h87, by omega, ?_⟩
  set M := consecPrimeSqLenCutoff 14720439
  let B : ℕ → Set ℕ := fun m ↦
    {k : ℕ | (k : ℝ) ≤ (14720439 : ℝ) ∧ ∃ n : ℕ, consecPrimeSqSum n m = k}
  have hBfin : ∀ m : ℕ, (B m).Finite := fun m ↦
    (Set.finite_Iic 14720439).subset fun k hk ↦ by exact_mod_cast hk.1
  have hBcard : ∀ m : ℕ, (B m).ncard = consecPrimeSqLenCount m 14720439 := fun m ↦
    (consecPrimeSqLenCount_def m 14720439).symm
  set I := Finset.Icc 1 M
  set J := I.erase 15
  have h15_I : 15 ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h87_J : 87 ∈ J := Finset.mem_erase.mpr ⟨by decide, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hUfin : (⋃ m ∈ J, B m).Finite := J.finite_toSet.biUnion fun m _ ↦ hBfin m
  have hIfin : (⋃ m ∈ I, B m).Finite := I.finite_toSet.biUnion fun m _ ↦ hBfin m
  have hsub : {k : ℕ | (k : ℝ) ≤ (14720439 : ℝ) ∧ IsConsecPrimeSqSum k} ⊆ ⋃ m ∈ I, B m := by
    rintro k ⟨hkx, hk⟩
    rw [isConsecPrimeSqSum_def] at hk
    rcases hk with ⟨n, m, hm1, rfl⟩
    have hle_nat : consecPrimeSqSum n m ≤ 14720439 := by exact_mod_cast hkx
    have hmM : m ≤ M := by
      by_contra hgt
      have hm118 : 118 ≤ m := by omega
      have h1 : consecPrimeSqSum 0 118 ≤ consecPrimeSqSum 0 m :=
        (strictMono_consecPrimeSqSum_right 0).monotone hm118
      have h2 : consecPrimeSqSum 0 m ≤ consecPrimeSqSum n m :=
        (strictMono_consecPrimeSqSum_left hm1).monotone (Nat.zero_le n)
      omega
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm1, hmM⟩) ⟨hkx, n, rfl⟩
  have hcount_le : consecPrimeSqCount 14720439 ≤ (⋃ m ∈ I, B m).ncard := by
    rw [consecPrimeSqCount_def]
    exact Set.ncard_le_ncard hsub hIfin
  have hunion_split : (⋃ m ∈ I, B m) = B 15 ∪ ⋃ m ∈ J, B m := by
    have hins : insert 15 J = I := Finset.insert_erase h15_I
    rw [← hins, Finset.set_biUnion_insert]
  have hinter_pos : 0 < (B 15 ∩ ⋃ m ∈ J, B m).ncard := by
    refine (Set.ncard_pos ((hBfin 15).inter_of_left _)).mpr ⟨14720439, ?_, ?_⟩
    · exact ⟨le_rfl, 159, h15⟩
    · exact Set.mem_biUnion h87_J ⟨le_rfl, 31, h87⟩
  have hadd := Set.ncard_union_add_ncard_inter (B 15) (⋃ m ∈ J, B m) (hBfin 15) hUfin
  have hJsum : (⋃ m ∈ J, B m).ncard ≤ ∑ m ∈ J, (B m).ncard :=
    ncard_biUnion_finset_le_aux J B
  have hIsum : ∑ m ∈ I, consecPrimeSqLenCount m 14720439 =
      (B 15).ncard + ∑ m ∈ J, (B m).ncard := by
    simp_rw [← hBcard]
    exact (Finset.add_sum_erase I (fun m ↦ (B m).ncard) h15_I).symm
  rw [hunion_split] at hcount_le
  omega

end ErrataCounterexamples

end Papers.arxiv_2101_07558
