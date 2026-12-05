module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "Two Identities",
   arXiv:2104.10346 (v1), https://arxiv.org/abs/2104.10346. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Representation Tail-Sum Identity

This module formalizes the 2-adic (base-2) representation tail-sum identity of Junyao Pan,
*Two Identities* (`arXiv:2104.10346v1`), Theorem 1.4 (``).

## Main declarations

- `Papers.arxiv_2104_10346.binaryUpperExp`, `Papers.arxiv_2104_10346.binaryUpperExp_def`,
  `Papers.arxiv_2104_10346.binaryUpperExp_pos`, `Papers.arxiv_2104_10346.binaryUpperExp_spec`,
  `Papers.arxiv_2104_10346.binaryUpperExp_unique`: the unique positive integer $t_i$ such that
  $2^{t_i - 1} \le i < 2^{t_i}$ for $i \ge 1$, together with its definitional unfolding and
  uniqueness.
- `Papers.arxiv_2104_10346.binaryTailValue`, `Papers.arxiv_2104_10346.binaryTailValue_def`,
  `Papers.arxiv_2104_10346.binaryTailValue_eq_div_mul`,
  `Papers.arxiv_2104_10346.binaryTailValue_unique`: the truncated 2-adic sum
  $b_i = \sum_{r = t_i}^{s_i} a_{i,r} 2^r$ of $k + i$, its definitional unfolding, evaluation as
  $\lfloor (k + i) / 2^{t_i} \rfloor \cdot 2^{t_i}$, and uniqueness across any binary
  representation of $k + i$.
- `Papers.arxiv_2104_10346.binary_tail_sum_identity`: Theorem 1.4 (``), proved
  by induction on $j$ via the four-case analysis in Section 2 of the paper.
- `Papers.arxiv_2104_10346.binary_tail_sum_identity_of_digits`: Theorem 1.4 (``)
  stated directly for arbitrary binary digit representations $d_{i,r}$, top indices $s_i$, and
  threshold exponents $t_i$.
- `Papers.arxiv_2104_10346.binary_tail_sum_identity_nonvacuous`,
  `Papers.arxiv_2104_10346.binary_tail_sum_identity_of_digits_nonvacuous`: unconditional
  non-degenerate non-vacuity witnesses for `binary_tail_sum_identity` and
  `binary_tail_sum_identity_of_digits`.

## Source correspondence

- `main.tex` lines 177–180 (Section 1: 2-adic representation and
  Theorem ``).
- `main.tex` lines 228–240 (Section 2: Proof of Theorem 1.4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_10346

open Finset

/-- For a positive integer $i$, the unique positive integer $t_i$ satisfying
$2^{t_i - 1} \le i < 2^{t_i}$, namely $\lfloor \log_2 i \rfloor + 1$. -/
def binaryUpperExp (i : ℕ) : ℕ :=
  Nat.log 2 i + 1

/-- Definitional unfolding of `binaryUpperExp`. -/
theorem binaryUpperExp_def (i : ℕ) : binaryUpperExp i = Nat.log 2 i + 1 := by
  unfold binaryUpperExp
  rfl

/-- `binaryUpperExp i` is always at least `1`. -/
theorem binaryUpperExp_pos (i : ℕ) : 1 ≤ binaryUpperExp i := by
  unfold binaryUpperExp
  omega

/-- Specification of `binaryUpperExp`: for $1 \le i$, $2^{t_i - 1} \le i < 2^{t_i}$. -/
theorem binaryUpperExp_spec {i : ℕ} (hi : 1 ≤ i) :
    2 ^ (binaryUpperExp i - 1) ≤ i ∧ i < 2 ^ binaryUpperExp i := by
  unfold binaryUpperExp
  refine ⟨?_, Nat.lt_pow_succ_log_self (by omega : 1 < 2) i⟩
  simpa using Nat.pow_log_le_self 2 (by omega : i ≠ 0)

/-- Uniqueness of $t_i$: any $t$ with $2^{t - 1} \le i < 2^t$ (for $1 \le i$) equals
`binaryUpperExp i`. -/
theorem binaryUpperExp_unique {i t : ℕ} (hi : 1 ≤ i)
    (hlo : 2 ^ (t - 1) ≤ i) (hhi : i < 2 ^ t) :
    t = binaryUpperExp i := by
  rcases binaryUpperExp_spec hi with ⟨hlo', hhi'⟩
  have ht_pos : 1 ≤ t := by
    by_contra ht0
    have ht_eq : t = 0 := by omega
    rw [ht_eq, pow_zero] at hhi
    omega
  have h1 : t - 1 < binaryUpperExp i := by
    by_contra hge
    have hpow : 2 ^ binaryUpperExp i ≤ 2 ^ (t - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2 : binaryUpperExp i - 1 < t := by
    by_contra hge
    have hpow : 2 ^ t ≤ 2 ^ (binaryUpperExp i - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

/-- The truncated 2-adic tail sum $b_i = \sum_{r = t_i}^{s_i} a_{i,r} 2^r$ of $k + i$, where
$a_{i,r}$ are the binary digits of $k + i$ and $t_i = \mathrm{binaryUpperExp}\ i$. -/
def binaryTailValue (k i : ℕ) : ℕ :=
  let t := binaryUpperExp i
  ∑ r ∈ Ico t (Nat.digits 2 (k + i)).length, (Nat.digits 2 (k + i)).getD r 0 * 2 ^ r

/-- Definitional unfolding of `binaryTailValue`. -/
theorem binaryTailValue_def (k i : ℕ) :
    binaryTailValue k i =
      ∑ r ∈ Ico (binaryUpperExp i) (Nat.digits 2 (k + i)).length,
        (Nat.digits 2 (k + i)).getD r 0 * 2 ^ r := by
  unfold binaryTailValue
  rfl

/-- Relation between `Nat.ofDigits 2 L` and the positional sum of `L.getD r 0 * 2 ^ r`. -/
private theorem sum_getD_two_pow_eq_ofDigits (L : List ℕ) :
    ∑ r ∈ range L.length, L.getD r 0 * 2 ^ r = Nat.ofDigits 2 L := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.length_cons, sum_range_succ', Nat.ofDigits_cons]
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ]
    have hmul : ∑ r ∈ range tl.length, tl.getD r 0 * 2 ^ (r + 1) =
        2 * ∑ r ∈ range tl.length, tl.getD r 0 * 2 ^ r := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      ring
    rw [hmul, ih]
    ring

/-- The full binary digit sum recovers $m$. -/
private theorem binaryDigits_sum_eq (m : ℕ) :
    ∑ r ∈ range (Nat.digits 2 m).length, (Nat.digits 2 m).getD r 0 * 2 ^ r = m := by
  rw [sum_getD_two_pow_eq_ofDigits, Nat.ofDigits_digits]

/-- The lower binary digit sum below $t$ equals $m \bmod 2^t$. -/
private theorem binaryDigits_low_sum_eq (m t : ℕ) :
    ∑ r ∈ range t, (Nat.digits 2 m).getD r 0 * 2 ^ r = m % 2 ^ t := by
  rw [Nat.self_mod_pow_eq_ofDigits_take t m (by omega : 2 ≤ 2),
    ← sum_getD_two_pow_eq_ofDigits]
  by_cases ht : t ≤ (Nat.digits 2 m).length
  · have hlen : ((Nat.digits 2 m).take t).length = t := List.length_take_of_le ht
    rw [hlen]
    refine sum_congr rfl fun r hr => ?_
    have hrt : r < t := mem_range.mp hr
    have hget : ((Nat.digits 2 m).take t).getD r 0 = (Nat.digits 2 m).getD r 0 := by
      simp [List.getD_eq_getElem?_getD, hrt]
    rw [hget]
  · have hlt : (Nat.digits 2 m).length < t := Nat.lt_of_not_ge ht
    have htake_eq : (Nat.digits 2 m).take t = Nat.digits 2 m :=
      List.take_of_length_le (le_of_lt hlt)
    rw [htake_eq]
    symm
    refine Finset.sum_subset (M := ℕ) (range_mono (le_of_lt hlt)) ?_
    intro r _ hr
    have hrge : (Nat.digits 2 m).length ≤ r := by
      have : ¬ r < (Nat.digits 2 m).length := fun h => hr (mem_range.mpr h)
      omega
    have hget : (Nat.digits 2 m).getD r 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hrge]
      rfl
    rw [hget, zero_mul]

/-- Closed-form arithmetic evaluation of `binaryTailValue`:
$b_i = \lfloor (k + i) / 2^{t_i} \rfloor \cdot 2^{t_i}$. -/
theorem binaryTailValue_eq_div_mul (k i : ℕ) :
    binaryTailValue k i = ((k + i) / 2 ^ binaryUpperExp i) * 2 ^ binaryUpperExp i := by
  unfold binaryTailValue
  dsimp only
  set m := k + i
  set t := binaryUpperExp i
  set L := (Nat.digits 2 m).length
  have hfull := binaryDigits_sum_eq m
  have hlow := binaryDigits_low_sum_eq m t
  have hdivmod : (m / 2 ^ t) * 2 ^ t + m % 2 ^ t = m := by
    rw [mul_comm]
    exact Nat.div_add_mod m (2 ^ t)
  by_cases htl : t ≤ L
  · have hsplit : ∑ r ∈ range L, (Nat.digits 2 m).getD r 0 * 2 ^ r =
        (∑ r ∈ range t, (Nat.digits 2 m).getD r 0 * 2 ^ r) +
          ∑ r ∈ Ico t L, (Nat.digits 2 m).getD r 0 * 2 ^ r :=
      (sum_range_add_sum_Ico _ htl).symm
    rw [hsplit, hlow] at hfull
    omega
  · have hlt : L < t := Nat.lt_of_not_ge htl
    have hemp : Ico t L = ∅ := Ico_eq_empty_of_le (le_of_lt hlt)
    rw [hemp, sum_empty]
    have hm_lt : m < 2 ^ t := by
      have h1 : m < 2 ^ L := Nat.lt_base_pow_length_digits (by omega : 1 < 2)
      have h2 : 2 ^ L ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (le_of_lt hlt)
      omega
    rw [Nat.div_eq_of_lt hm_lt, zero_mul]

/-- Sum of powers of 2: $\sum_{r < n} 2^r = 2^n - 1$. -/
private theorem sum_range_two_pow (n : ℕ) :
    ∑ r ∈ range n, 2 ^ r = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

/-- Pointwise monotonicity for sums over `range n` in `ℕ`. -/
private theorem sum_range_le_of_le (n : ℕ) {f g : ℕ → ℕ} (h : ∀ r < n, f r ≤ g r) :
    ∑ r ∈ range n, f r ≤ ∑ r ∈ range n, g r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact Nat.add_le_add (ih fun r hr => h r (Nat.lt_succ_of_lt hr)) (h n (Nat.lt_succ_self n))

/-- Uniqueness across any binary representation $k + i = \sum_{r=0}^s d_r 2^r$ with
$d_r \in \{0, 1\}$ and $2^{t-1} \le i < 2^t$:
$\sum_{r=t}^s d_r 2^r = \mathrm{binaryTailValue}\ k\ i$. -/
theorem binaryTailValue_unique {k i s t : ℕ} {d : ℕ → ℕ} (hi : 1 ≤ i)
    (hd : ∀ r ≤ s, d r ≤ 1)
    (hsum : ∑ r ∈ Icc 0 s, d r * 2 ^ r = k + i)
    (hlo : 2 ^ (t - 1) ≤ i) (hhi : i < 2 ^ t) :
    ∑ r ∈ Icc t s, d r * 2 ^ r = binaryTailValue k i := by
  have ht : t = binaryUpperExp i := binaryUpperExp_unique hi hlo hhi
  rw [binaryTailValue_eq_div_mul, ← ht]
  by_cases hst : s < t
  · have hemp : Icc t s = ∅ := Icc_eq_empty_of_lt hst
    rw [hemp, sum_empty]
    have hki_lt : k + i < 2 ^ t := by
      have hrng : Icc 0 s = range (s + 1) := by
        ext r
        simp only [mem_Icc, mem_range]
        omega
      have hle : ∑ r ∈ range (s + 1), d r * 2 ^ r ≤ ∑ r ∈ range (s + 1), 2 ^ r := by
        refine sum_range_le_of_le (s + 1) fun r hr => ?_
        have hrs : r ≤ s := Nat.lt_succ_iff.mp hr
        calc
          d r * 2 ^ r ≤ 1 * 2 ^ r := Nat.mul_le_mul_right _ (hd r hrs)
          _ = 2 ^ r := one_mul _
      rw [hrng] at hsum
      have hgeom := sum_range_two_pow (s + 1)
      have hpow_pos : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
      have hpow : 2 ^ (s + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.div_eq_of_lt hki_lt, zero_mul]
  · have hts : t ≤ s := Nat.le_of_not_gt hst
    have ht_pos : 1 ≤ t := ht ▸ binaryUpperExp_pos i
    have hsplit : ∑ r ∈ Icc 0 s, d r * 2 ^ r =
        (∑ r ∈ Icc 0 (t - 1), d r * 2 ^ r) + ∑ r ∈ Icc t s, d r * 2 ^ r := by
      have hunion : Icc 0 (t - 1) ∪ Icc t s = Icc 0 s := by
        ext r
        simp only [mem_union, mem_Icc]
        omega
      have hdisj : Disjoint (Icc 0 (t - 1)) (Icc t s) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [mem_Icc] at hr1 hr2
        omega
      rw [← hunion, sum_union hdisj]
    have hlow_lt : ∑ r ∈ Icc 0 (t - 1), d r * 2 ^ r < 2 ^ t := by
      have hrng : Icc 0 (t - 1) = range t := by
        ext r
        simp only [mem_Icc, mem_range]
        omega
      rw [hrng]
      have hle : ∑ r ∈ range t, d r * 2 ^ r ≤ ∑ r ∈ range t, 2 ^ r := by
        refine sum_range_le_of_le t fun r hr => ?_
        have hrs : r ≤ s := by omega
        calc
          d r * 2 ^ r ≤ 1 * 2 ^ r := Nat.mul_le_mul_right _ (hd r hrs)
          _ = 2 ^ r := one_mul _
      have hgeom := sum_range_two_pow t
      have hpow_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      omega
    have hdvd : 2 ^ t ∣ ∑ r ∈ Icc t s, d r * 2 ^ r := by
      refine Finset.dvd_sum fun r hr => ?_
      have htr : t ≤ r := (mem_Icc.mp hr).1
      exact dvd_mul_of_dvd_right (pow_dvd_pow 2 htr) _
    rcases hdvd with ⟨q, hq⟩
    rw [hsplit, hq] at hsum
    have hdiv : (k + i) / 2 ^ t = q := by
      rw [← hsum, add_comm, Nat.mul_add_div (pow_pos (by omega : 0 < 2) t),
        Nat.div_eq_of_lt hlow_lt, add_zero]
    rw [hq, hdiv, mul_comm]

/-- Upper bound on `binaryUpperExp i` when $1 \le i < 2^n$. -/
private theorem binaryUpperExp_le_of_lt_pow {i n : ℕ} (hi : 1 ≤ i) (hlt : i < 2 ^ n) :
    binaryUpperExp i ≤ n := by
  rcases binaryUpperExp_spec hi with ⟨hlo, _⟩
  by_contra hgt
  have hpow : 2 ^ n ≤ 2 ^ (binaryUpperExp i - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Lower bound on `binaryUpperExp i` when $2^n \le i$. -/
private theorem le_binaryUpperExp_of_pow_le {i n : ℕ} (hi : 1 ≤ i) (hle : 2 ^ n ≤ i) :
    n + 1 ≤ binaryUpperExp i := by
  rcases binaryUpperExp_spec hi with ⟨_, hhi⟩
  by_contra hlt
  have hpow : 2 ^ binaryUpperExp i ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Evaluation of $b_i$ when $k + i = 2^{m+1} + r$ with $0 \le r < 2^{t_i}$ and $i < 2^{m+1}$:
$b_i = 2^{m+1}$. -/
private theorem binaryTailValue_eq_pow_of_rem_lt {k i m : ℕ}
    (hi : 1 ≤ i) (hi_pow : i < 2 ^ (m + 1))
    (hlo : 2 ^ (m + 1) ≤ k + i) (hrem : k + i - 2 ^ (m + 1) < 2 ^ binaryUpperExp i) :
    binaryTailValue k i = 2 ^ (m + 1) := by
  rw [binaryTailValue_eq_div_mul]
  set t := binaryUpperExp i
  have ht_le : t ≤ m + 1 := binaryUpperExp_le_of_lt_pow hi hi_pow
  set r := k + i - 2 ^ (m + 1)
  have hdecomp : k + i = r + 2 ^ (m + 1 - t) * 2 ^ t := by
    have hpow_mul : 2 ^ (m + 1 - t) * 2 ^ t = 2 ^ (m + 1) := by
      rw [← pow_add, Nat.sub_add_cancel ht_le]
    omega
  rw [hdecomp, Nat.add_mul_div_right _ _ (pow_pos (by omega : 0 < 2) t),
    Nat.div_eq_of_lt hrem, zero_add, ← pow_add, Nat.sub_add_cancel ht_le]

/-- Evaluation of $b_i = 0$ when $2^{m+1} \le i$ and $k + i < 2^{m+2}$. -/
private theorem binaryTailValue_eq_zero_of_pow_le {k i m : ℕ}
    (hi_pow : 2 ^ (m + 1) ≤ i) (hki_pow : k + i < 2 ^ (m + 2)) :
    binaryTailValue k i = 0 := by
  rw [binaryTailValue_eq_div_mul]
  have hi : 1 ≤ i := le_trans Nat.one_le_two_pow hi_pow
  have ht_ge : m + 2 ≤ binaryUpperExp i := le_binaryUpperExp_of_pow_le hi hi_pow
  have hpow_le : 2 ^ (m + 2) ≤ 2 ^ binaryUpperExp i :=
    Nat.pow_le_pow_right (by omega) ht_ge
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hki_pow hpow_le), zero_mul]

/-- Shift property for Case 4: when $1 \le i < 2^{m+1}$, adding $2^{m+1}$ to $k$ adds
$2^{m+1}$ to `binaryTailValue k i`. -/
private theorem binaryTailValue_add_pow {k' i m : ℕ}
    (hi : 1 ≤ i) (hi_pow : i < 2 ^ (m + 1)) :
    binaryTailValue (2 ^ (m + 1) + k') i = 2 ^ (m + 1) + binaryTailValue k' i := by
  rw [binaryTailValue_eq_div_mul, binaryTailValue_eq_div_mul]
  set t := binaryUpperExp i
  have ht_le : t ≤ m + 1 := binaryUpperExp_le_of_lt_pow hi hi_pow
  have hpow_mul : 2 ^ (m + 1) = 2 ^ (m + 1 - t) * 2 ^ t := by
    rw [← pow_add, Nat.sub_add_cancel ht_le]
  have hassoc : 2 ^ (m + 1) + k' + i = (k' + i) + 2 ^ (m + 1 - t) * 2 ^ t := by
    rw [hpow_mul]
    ring
  rw [hassoc, Nat.add_mul_div_right _ _ (pow_pos (by omega : 0 < 2) t), Nat.add_mul,
    add_comm _ (2 ^ (m + 1 - t) * 2 ^ t), ← hpow_mul]

/-- Helper splitting `Icc a c` into `Icc a b` and `Icc (b + 1) c`. -/
private theorem sum_Icc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℕ) :
    ∑ i ∈ Icc a c, f i = (∑ i ∈ Icc a b, f i) + ∑ i ∈ Icc (b + 1) c, f i := by
  have hunion : Icc a b ∪ Icc (b + 1) c = Icc a c := by
    ext i
    simp only [mem_union, mem_Icc]
    omega
  have hdisj : Disjoint (Icc a b) (Icc (b + 1) c) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [mem_Icc] at hi1 hi2
    omega
  rw [← hunion, sum_union hdisj]

/-- Base case $j = 1$ of Theorem 1.4 (Section 2, line 228): $\eta = 3$, covering $k = 1$ and
$k = 2$. -/
private theorem binary_tail_sum_j_one {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k < 3) :
    k * (3 - k) = ∑ i ∈ Icc 1 (3 - k), binaryTailValue k i := by
  interval_cases k
  · have h1 : binaryTailValue 1 1 = 2 := by
      rw [binaryTailValue_eq_div_mul]
      have ht : binaryUpperExp 1 = 1 := by unfold binaryUpperExp; simp
      rw [ht]
      norm_num
    have h2 : binaryTailValue 1 2 = 0 := by
      rw [binaryTailValue_eq_div_mul]
      have ht : binaryUpperExp 2 = 2 := by decide
      rw [ht]
      norm_num
    rw [sum_Icc_split (by omega : 1 ≤ 1) (by omega : 1 ≤ 2), Icc_self, sum_singleton,
      Icc_self, sum_singleton, h1, h2]
  · have h1 : binaryTailValue 2 1 = 2 := by
      rw [binaryTailValue_eq_div_mul]
      have ht : binaryUpperExp 1 = 1 := by unfold binaryUpperExp; simp
      rw [ht]
      norm_num
    rw [Icc_self, sum_singleton, h1]

/-- Case 1 of the inductive step of Theorem 1.4 (Section 2, line 230):
$1 \le k < 2^{m+1} - 1$. -/
private theorem binary_tail_sum_case1 {m k : ℕ}
    (ih : ∀ {k' : ℕ}, 1 ≤ k' → k' < 2 ^ (m + 1) - 1 →
      k' * (2 ^ (m + 1) - 1 - k') = ∑ i ∈ Icc 1 (2 ^ (m + 1) - 1 - k'), binaryTailValue k' i)
    (hk1 : 1 ≤ k) (hk_lt : k < 2 ^ (m + 1) - 1) :
    k * (2 ^ (m + 2) - 1 - k) = ∑ i ∈ Icc 1 (2 ^ (m + 2) - 1 - k), binaryTailValue k i := by
  set b := 2 ^ (m + 1) - 1 - k
  set a := 2 ^ (m + 2) - 1 - k
  have hpow_double : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
  have ha_eq : a = b + 2 ^ (m + 1) := by omega
  have hb_pos : 1 ≤ b := by omega
  have hsplit1 := sum_Icc_split (by omega : 1 ≤ b) (by omega : b ≤ a) (binaryTailValue k)
  have hsplit2 := sum_Icc_split (by omega : b + 1 ≤ b + k) (by omega : b + k ≤ a)
    (binaryTailValue k)
  have hmid : ∑ i ∈ Icc (b + 1) (b + k), binaryTailValue k i = k * 2 ^ (m + 1) := by
    have hconst : ∀ i ∈ Icc (b + 1) (b + k), binaryTailValue k i = 2 ^ (m + 1) := by
      intro i hi
      rcases mem_Icc.mp hi with ⟨hlo, hhi⟩
      have hrem_i : k + i - 2 ^ (m + 1) < i := by omega
      exact binaryTailValue_eq_pow_of_rem_lt (by omega) (by omega) (by omega)
        (lt_trans hrem_i (binaryUpperExp_spec (by omega)).2)
    rw [sum_congr rfl hconst, sum_const, Nat.card_Icc, Nat.nsmul_eq_mul]
    have hcard : b + k + 1 - (b + 1) = k := by omega
    rw [hcard]
  have htail : ∑ i ∈ Icc (b + k + 1) a, binaryTailValue k i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rcases mem_Icc.mp hi with ⟨hlo, hhi⟩
    have hki_lt : k + i < 2 ^ (m + 2) := by
      have : k + i < 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
      rw [hpow_double]
      exact this
    exact binaryTailValue_eq_zero_of_pow_le (by omega) hki_lt
  rw [hsplit1, hsplit2, ← ih hk1 hk_lt, hmid, htail, ha_eq]
  ring

/-- Case 2 of the inductive step of Theorem 1.4 (Section 2, line 232):
$k = 2^{m+1} - 1$. -/
private theorem binary_tail_sum_case2 (m : ℕ) :
    (2 ^ (m + 1) - 1) * (2 ^ (m + 2) - 1 - (2 ^ (m + 1) - 1)) =
      ∑ i ∈ Icc 1 (2 ^ (m + 2) - 1 - (2 ^ (m + 1) - 1)),
        binaryTailValue (2 ^ (m + 1) - 1) i := by
  have hpow_pos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hpow_double : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
  have ha_eq : 2 ^ (m + 2) - 1 - (2 ^ (m + 1) - 1) = 2 ^ (m + 1) := by omega
  rw [ha_eq]
  by_cases hpow1 : 2 ^ (m + 1) = 1
  · exfalso
    have hpow2 : (2 : ℕ) ^ 1 ≤ 2 ^ (m + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · rw [sum_Icc_split (by omega : 1 ≤ 2 ^ (m + 1) - 1) (by omega : 2 ^ (m + 1) - 1 ≤ 2 ^ (m + 1))]
    have hsub_eq : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := by omega
    rw [hsub_eq, Icc_self, sum_singleton]
    have hconst : ∀ i ∈ Icc 1 (2 ^ (m + 1) - 1),
        binaryTailValue (2 ^ (m + 1) - 1) i = 2 ^ (m + 1) := by
      intro i hi
      rcases mem_Icc.mp hi with ⟨hlo, hhi⟩
      have hrem_i : 2 ^ (m + 1) - 1 + i - 2 ^ (m + 1) < i := by omega
      exact binaryTailValue_eq_pow_of_rem_lt (by omega) (by omega) (by omega)
        (lt_trans hrem_i (binaryUpperExp_spec (by omega)).2)
    have hlast : binaryTailValue (2 ^ (m + 1) - 1) (2 ^ (m + 1)) = 0 :=
      binaryTailValue_eq_zero_of_pow_le le_rfl (by omega)
    rw [sum_congr rfl hconst, sum_const, Nat.card_Icc, Nat.nsmul_eq_mul, hlast, add_zero]
    have hcard : 2 ^ (m + 1) - 1 + 1 - 1 = 2 ^ (m + 1) - 1 := by omega
    rw [hcard]

/-- Case 3 of the inductive step of Theorem 1.4 (Section 2, line 234):
$k = 2^{m+1}$. -/
private theorem binary_tail_sum_case3 (m : ℕ) :
    2 ^ (m + 1) * (2 ^ (m + 2) - 1 - 2 ^ (m + 1)) =
      ∑ i ∈ Icc 1 (2 ^ (m + 2) - 1 - 2 ^ (m + 1)), binaryTailValue (2 ^ (m + 1)) i := by
  have hpow_pos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  have hpow_double : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
  have ha_eq : 2 ^ (m + 2) - 1 - 2 ^ (m + 1) = 2 ^ (m + 1) - 1 := by omega
  rw [ha_eq]
  have hconst : ∀ i ∈ Icc 1 (2 ^ (m + 1) - 1),
      binaryTailValue (2 ^ (m + 1)) i = 2 ^ (m + 1) := by
    intro i hi
    rcases mem_Icc.mp hi with ⟨hlo, hhi⟩
    have hrem : 2 ^ (m + 1) + i - 2 ^ (m + 1) = i := Nat.add_sub_cancel_left _ _
    exact binaryTailValue_eq_pow_of_rem_lt (by omega) (by omega) (by omega)
      (by rw [hrem]; exact (binaryUpperExp_spec (by omega)).2)
  rw [sum_congr rfl hconst, sum_const, Nat.card_Icc, Nat.nsmul_eq_mul]
  have hcard : 2 ^ (m + 1) - 1 + 1 - 1 = 2 ^ (m + 1) - 1 := by omega
  rw [hcard, mul_comm]

/-- Case 4 of the inductive step of Theorem 1.4 (Section 2, line 237):
$2^{m+1} < k < 2^{m+2} - 1$. -/
private theorem binary_tail_sum_case4 {m k : ℕ}
    (ih : ∀ {k' : ℕ}, 1 ≤ k' → k' < 2 ^ (m + 1) - 1 →
      k' * (2 ^ (m + 1) - 1 - k') = ∑ i ∈ Icc 1 (2 ^ (m + 1) - 1 - k'), binaryTailValue k' i)
    (hk_gt : 2 ^ (m + 1) < k) (hk_lt : k < 2 ^ (m + 2) - 1) :
    k * (2 ^ (m + 2) - 1 - k) = ∑ i ∈ Icc 1 (2 ^ (m + 2) - 1 - k), binaryTailValue k i := by
  set k' := k - 2 ^ (m + 1)
  set a := 2 ^ (m + 2) - 1 - k
  have hpow_double : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
  have ha_eq : 2 ^ (m + 1) - 1 - k' = a := by omega
  have hk_decomp : k = 2 ^ (m + 1) + k' := by omega
  have hshift : ∑ i ∈ Icc 1 a, binaryTailValue k i =
      a * 2 ^ (m + 1) + ∑ i ∈ Icc 1 a, binaryTailValue k' i := by
    have hterm : ∀ i ∈ Icc 1 a,
        binaryTailValue k i = 2 ^ (m + 1) + binaryTailValue k' i := by
      intro i hi
      rcases mem_Icc.mp hi with ⟨hlo, hhi⟩
      rw [hk_decomp]
      exact binaryTailValue_add_pow (by omega) (by omega)
    rw [sum_congr rfl hterm, sum_add_distrib, sum_const, Nat.card_Icc, Nat.nsmul_eq_mul]
    have hcard : a + 1 - 1 = a := by omega
    rw [hcard]
  have h_ih := ih (k' := k') (by omega) (by omega)
  rw [ha_eq] at h_ih
  rw [hshift, ← h_ih]
  calc
    k * a = (k' + 2 ^ (m + 1)) * a := by rw [hk_decomp]; ring
    _ = a * 2 ^ (m + 1) + k' * a := by ring

/-- Inductive proof of Theorem 1.4 on $j \ge 1$ (Section 2, lines 228–240). -/
private theorem binary_tail_sum_by_exp (j : ℕ) (hj : 1 ≤ j) :
    ∀ {k : ℕ}, 1 ≤ k → k < 2 ^ (j + 1) - 1 →
      k * (2 ^ (j + 1) - 1 - k) = ∑ i ∈ Icc 1 (2 ^ (j + 1) - 1 - k), binaryTailValue k i := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro k hk1 hk_lt
    exact binary_tail_sum_j_one hk1 (by norm_num at hk_lt; exact hk_lt)
  | succ m _ ih =>
    intro k hk1 hk_lt
    have hpow_pos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    rcases lt_trichotomy k (2 ^ (m + 1) - 1) with h1 | h2 | h3
    · exact binary_tail_sum_case1 ih hk1 h1
    · rw [h2]
      exact binary_tail_sum_case2 m
    · rcases lt_trichotomy k (2 ^ (m + 1)) with h4 | h5 | h6
      · omega
      · rw [h5]
        exact binary_tail_sum_case3 m
      · exact binary_tail_sum_case4 ih h6 hk_lt

/-- For natural numbers $k, \eta, a, j$ with $1 \le k < \eta = \sum_{r=0}^j 2^r$ and
$a = \eta - k$, if $b_i$ is the sum of the binary terms $a_{i,r} 2^r$ of $k + i$ with $r \ge t_i$
where $2^{t_i - 1} \le i < 2^{t_i}$, then $k a = \sum_{i=1}^a b_i$. -/
theorem binary_tail_sum_identity {k η a j : ℕ}
    (hk1 : 1 ≤ k) (hkη : k < η)
    (hη : η = ∑ r ∈ range (j + 1), 2 ^ r)
    (ha : a = η - k) :
    k * a = ∑ i ∈ Icc 1 a, binaryTailValue k i := by
  have hη_pow : η = 2 ^ (j + 1) - 1 := hη.trans (sum_range_two_pow (j + 1))
  have hj : 1 ≤ j := by
    by_contra hj0
    have hj_eq : j = 0 := by omega
    rw [hj_eq] at hη_pow
    norm_num at hη_pow
    omega
  have ha_eq : a = 2 ^ (j + 1) - 1 - k := by
    rw [ha, hη_pow]
  have hk_lt : k < 2 ^ (j + 1) - 1 := by omega
  rw [ha_eq]
  exact binary_tail_sum_by_exp j hj hk1 hk_lt

/-- Arbitrary-digits formulation of the binary tail-sum identity: for $1 \le k < \eta =
\sum_{r=0}^j 2^r$ and $a = \eta - k$, given any binary representations
$k + i = \sum_{r=0}^{s_i} d_{i,r} 2^r$ with $d_{i,r} \in \{0, 1\}$ and threshold exponents $t_i$
satisfying $2^{t_i - 1} \le i < 2^{t_i}$ for $1 \le i \le a$, we have
$k a = \sum_{i=1}^a \sum_{r=t_i}^{s_i} d_{i,r} 2^r$. -/
theorem binary_tail_sum_identity_of_digits {k η a j : ℕ}
    (hk1 : 1 ≤ k) (hkη : k < η)
    (hη : η = ∑ r ∈ range (j + 1), 2 ^ r)
    (ha : a = η - k)
    {s t : ℕ → ℕ} {d : ℕ → ℕ → ℕ}
    (hd : ∀ i ∈ Icc 1 a, ∀ r ≤ s i, d i r ≤ 1)
    (hrepr : ∀ i ∈ Icc 1 a, ∑ r ∈ Icc 0 (s i), d i r * 2 ^ r = k + i)
    (ht_lo : ∀ i ∈ Icc 1 a, 2 ^ (t i - 1) ≤ i)
    (ht_hi : ∀ i ∈ Icc 1 a, i < 2 ^ t i) :
    k * a = ∑ i ∈ Icc 1 a, ∑ r ∈ Icc (t i) (s i), d i r * 2 ^ r := by
  rw [binary_tail_sum_identity hk1 hkη hη ha]
  refine sum_congr rfl fun i hi => ?_
  exact (binaryTailValue_unique (mem_Icc.mp hi).1 (hd i hi) (hrepr i hi)
    (ht_lo i hi) (ht_hi i hi)).symm

/-- Non-vacuity witness for `binary_tail_sum_identity` on the non-degenerate instances
$(k, \eta, a, j) = (3, 7, 4, 2)$ and $(5, 15, 10, 3)$. -/
theorem binary_tail_sum_identity_nonvacuous :
    (3 * 4 = ∑ i ∈ Icc 1 4, binaryTailValue 3 i) ∧
    (5 * 10 = ∑ i ∈ Icc 1 10, binaryTailValue 5 i) :=
  ⟨binary_tail_sum_identity (k := 3) (η := 7) (a := 4) (j := 2)
      (by omega) (by omega) (by simp [sum_range_succ]) (by omega),
   binary_tail_sum_identity (k := 5) (η := 15) (a := 10) (j := 3)
      (by omega) (by omega) (by simp [sum_range_succ]) (by omega)⟩

/-- Non-vacuity witness for `binary_tail_sum_identity_of_digits` on the non-degenerate instance
$(k, \eta, a, j) = (3, 7, 4, 2)$ using the canonical binary digits of $3 + i$ and
`binaryUpperExp i`. -/
theorem binary_tail_sum_identity_of_digits_nonvacuous :
    3 * 4 = ∑ i ∈ Icc 1 4,
      ∑ r ∈ Icc (binaryUpperExp i) ((Nat.digits 2 (3 + i)).length - 1),
        (Nat.digits 2 (3 + i)).getD r 0 * 2 ^ r := by
  refine binary_tail_sum_identity_of_digits (k := 3) (η := 7) (a := 4) (j := 2)
    (by omega) (by omega) (by simp [sum_range_succ]) (by omega)
    (s := fun i => (Nat.digits 2 (3 + i)).length - 1)
    (t := binaryUpperExp)
    (d := fun i r => (Nat.digits 2 (3 + i)).getD r 0) ?_ ?_ ?_ ?_
  · intro i _ r _
    by_cases hr : r < (Nat.digits 2 (3 + i)).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
      have hlt : (Nat.digits 2 (3 + i))[r] < 2 :=
        Nat.digits_lt_base (by omega : 1 < 2) (List.getElem_mem hr)
      change (Nat.digits 2 (3 + i))[r] ≤ 1
      omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hr)]
      simp
  · intro i _
    have hpos : 1 ≤ (Nat.digits 2 (3 + i)).length := by
      have hne : Nat.digits 2 (3 + i) ≠ [] :=
        Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
      exact List.length_pos_of_ne_nil hne
    have hrng : Icc 0 ((Nat.digits 2 (3 + i)).length - 1) =
        range (Nat.digits 2 (3 + i)).length := by
      ext r
      simp only [mem_Icc, mem_range]
      omega
    rw [hrng]
    exact binaryDigits_sum_eq (3 + i)
  · exact fun i hi => (binaryUpperExp_spec (mem_Icc.mp hi).1).1
  · exact fun i hi => (binaryUpperExp_spec (mem_Icc.mp hi).1).2

end Papers.arxiv_2104_10346
