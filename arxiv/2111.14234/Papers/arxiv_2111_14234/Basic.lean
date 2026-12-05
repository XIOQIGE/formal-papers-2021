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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Tactic
import TauCeti.NumberTheory.PrimeCounting

/-!
# Iterative Solution of $n = k + p_k$ and Setup for $n = a k + b p_k$

This module formalizes the core definitions, prime-counting identities, and main convergence and
solution-characterization theorems for the iterative method
$$k_0 = \pi(n), \qquad k_{j+1} = \pi(n - k_j)$$
applied to the equation $n = k + p_k$ ($n \ge 4$), adapted from Juan Luis Varona,
"On the Solution of the Equation $n = ak + bp_k$ by Means of an Iterative Method"
(`arXiv:2111.14234`, *Journal of Integer Sequences*, Vol. 24 (2021), Art. 21.10.5),
together with the general-parameter definitions (`iterStep`, `iterSeq`, `EqSol`) used in the
analysis of $n = a k + b p_k$.

## Main declarations

- `nthPrime1`: $1$-indexed $k$-th prime $p_k$ (with $p_0 = 0$), with API lemmas `nthPrime1_def`,
  `nthPrime1_zero`, `nthPrime1_of_pos`, `nthPrime1_one`, `nthPrime1_two`, `nthPrime1_prime`,
  `nthPrime1_strictMonoOn`, `nthPrime1_monoOn`, `two_le_nthPrime1`, `le_nthPrime1`,
  `primeCounting_nthPrime1`, `nthPrime1_primeCounting_le`, `nthPrime1_primeCounting_eq_iff`,
  `le_primeCounting_iff_nthPrime1_le`, `primeCounting_lt_iff_lt_nthPrime1`, and
  `two_mul_sub_le_nthPrime1_sub`.
- `primeCountingReal`: real-argument prime counting function $\pi(x) = \pi(\lfloor x \rfloor_+)$,
  with API lemmas `primeCountingReal_def`, `primeCountingReal_natCast`, `primeCountingReal_nonpos`,
  `primeCountingReal_mono`, `primeCountingReal_nthPrime1`,
  `le_primeCountingReal_iff_nthPrime1_le`, `primeCountingReal_lt_iff_lt_nthPrime1`,
  `primeCountingReal_lt_of_lt_nthPrime1`, and `primeCountingReal_div_eq_nat`.
- `iterStep`, `iterSeq`, `EqSol`: iteration step $\pi(\lfloor(n - ak)/b\rfloor_+)$, iterative
  sequence $k_j$, and equation solution predicate $1 \le k \land n = ak + bp_k$, with full
  `_def`/`_iff` API and `iterStep_eq_self_of_eqSol`.
- `strictMonoOn_add_nthPrime1`, `unique_eqSol_one`: strict monotonicity of $k + p_k$ and
  uniqueness of solutions to $n = k + p_k$.
- `antitone_nat_eventually_const`, `monotone_nat_bdd_eventually_const`,
  `antitone_iter_alternating`, `antitone_iter_even_antitone`, `antitone_iter_odd_monotone`,
  `antitone_iter_bounds`, `antitone_iter_eventually_alternating`: reusable eventual-constancy and
  alternating-iteration convergence lemmas on `ℕ`.
- `primeCounting_le_sub_two`, `one_le_iterSeq_one_one`, `iterSeq_one_antitone_even`,
  `iterSeq_one_monotone_odd`, `one_le_iterSeq_one`, `iterSeq_one_le_zero`: bounds and monotonicity
  of $k_j$ for $a = b = 1$.
- `theo_iter`: alternating convergence of $k_j$ for $n \ge 4$ to either a fixed point $k^*$ or a
  $2$-cycle $\{k', k''\}$ with $k'' = k' + 1$ and $n - k'$ prime.
- `theo_sol_fixedPoint`, `no_fixedPoint_of_cycle_one`, `theo_sol_cycle`, `theo_sol`: exact
  characterization of solutions to $n = k + p_k$ via fixed points and $2$-cycles of the iteration.

## Source correspondence

- `main.tex`:
  - : `EqSol (n : ℤ) 1 1 k`, `eqSol_one_iff`, `strictMonoOn_add_nthPrime1`,
    `unique_eqSol_one`.
  - , , , ,
    : `iterStep`, `iterSeq`, `theo_iter`.
  - , : `theo_sol_fixedPoint`, `no_fixedPoint_of_cycle_one`,
    `theo_sol_cycle`, `theo_sol`.
  - , : `EqSol`, `iterStep`, `iterSeq`,
    `iterStep_antitone_of_pos`, `iterStep_monotone_of_neg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_14234

/-! ### 1-indexed primes `nthPrime1` -/

/-- The $1$-indexed $k$-th prime number $p_k$ ($p_1 = 2, p_2 = 3, \dots$), with junk value
`0` at `k = 0`. -/
noncomputable def nthPrime1 (k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.nth Nat.Prime (k - 1)

/-- Defining equation for `nthPrime1`. -/
theorem nthPrime1_def (k : ℕ) :
    nthPrime1 k = if k = 0 then 0 else Nat.nth Nat.Prime (k - 1) :=
  rfl

/-- At index `0`, `nthPrime1 0 = 0`. -/
@[simp]
theorem nthPrime1_zero : nthPrime1 0 = 0 :=
  rfl

/-- For `1 ≤ k`, `nthPrime1 k` equals `Nat.nth Nat.Prime (k - 1)`. -/
theorem nthPrime1_of_pos {k : ℕ} (hk : 1 ≤ k) :
    nthPrime1 k = Nat.nth Nat.Prime (k - 1) := by
  rw [nthPrime1_def, ite_eq_right_iff]
  omega

/-- The first prime is $p_1 = 2$. -/
@[simp]
theorem nthPrime1_one : nthPrime1 1 = 2 := by
  rw [nthPrime1_of_pos le_rfl, Nat.sub_self, Nat.nth_prime_zero_eq_two]

/-- The second prime is $p_2 = 3$. -/
@[simp]
theorem nthPrime1_two : nthPrime1 2 = 3 := by
  rw [nthPrime1_of_pos (by decide)]
  exact Nat.nth_prime_one_eq_three

/-- For `1 ≤ k`, `nthPrime1 k` is a prime number. -/
theorem nthPrime1_prime {k : ℕ} (hk : 1 ≤ k) : (nthPrime1 k).Prime := by
  rw [nthPrime1_of_pos hk]
  exact Nat.prime_nth_prime (k - 1)

/-- The sequence $k \mapsto p_k$ is strictly increasing on $k \ge 1$. -/
theorem nthPrime1_strictMonoOn : StrictMonoOn nthPrime1 (Set.Ici 1) := by
  intro k hk l hl hkl
  have hk1 : 1 ≤ k := hk
  have hl1 : 1 ≤ l := hl
  rw [nthPrime1_of_pos hk1, nthPrime1_of_pos hl1]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

/-- The sequence $k \mapsto p_k$ is monotone on $k \ge 1$. -/
theorem nthPrime1_monoOn : MonotoneOn nthPrime1 (Set.Ici 1) :=
  nthPrime1_strictMonoOn.monotoneOn

/-- Every $p_k$ ($k \ge 1$) satisfies $2 \le p_k$. -/
theorem two_le_nthPrime1 {k : ℕ} (hk : 1 ≤ k) : 2 ≤ nthPrime1 k :=
  (nthPrime1_prime hk).two_le

/-- Every $p_k$ ($k \ge 1$) satisfies $k + 1 \le p_k$. -/
theorem le_nthPrime1 {k : ℕ} (hk : 1 ≤ k) : k + 1 ≤ nthPrime1 k := by
  rw [nthPrime1_of_pos hk]
  have h := Nat.add_two_le_nth_prime (k - 1)
  omega

/-- For $k \ge 1$, the prime counting function satisfies $\pi(p_k) = k$. -/
theorem primeCounting_nthPrime1 {k : ℕ} (hk : 1 ≤ k) :
    Nat.primeCounting (nthPrime1 k) = k := by
  rw [nthPrime1_of_pos hk, Nat.primeCounting_nth_prime, Nat.sub_add_cancel hk]

/-- Galois equivalence between $k \le \pi(m)$ and $p_k \le m$ for $k \ge 1$. -/
theorem le_primeCounting_iff_nthPrime1_le {k m : ℕ} (hk : 1 ≤ k) :
    k ≤ Nat.primeCounting m ↔ nthPrime1 k ≤ m := by
  rw [nthPrime1_of_pos hk, Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting']
  have h1 : k ≤ Nat.count Nat.Prime (m + 1) ↔ k - 1 < Nat.count Nat.Prime (m + 1) := by omega
  have h2 : Nat.nth Nat.Prime (k - 1) ≤ m ↔ Nat.nth Nat.Prime (k - 1) < m + 1 := by omega
  exact h1.trans ((Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).trans h2.symm)

/-- Strict Galois equivalence $\pi(m) < k \leftrightarrow m < p_k$ for $k \ge 1$. -/
theorem primeCounting_lt_iff_lt_nthPrime1 {k m : ℕ} (hk : 1 ≤ k) :
    Nat.primeCounting m < k ↔ m < nthPrime1 k := by
  rw [← not_le, le_primeCounting_iff_nthPrime1_le hk, not_le]

private lemma primeCounting_two : Nat.primeCounting 2 = 1 := by
  rw [← Nat.nth_prime_zero_eq_two, Nat.primeCounting_nth_prime]

/-- For $m \ge 2$, the prime $p_{\pi(m)}$ satisfies $p_{\pi(m)} \le m$. -/
theorem nthPrime1_primeCounting_le {m : ℕ} (hm : 2 ≤ m) :
    nthPrime1 (Nat.primeCounting m) ≤ m := by
  have h1 : 1 ≤ Nat.primeCounting m :=
    primeCounting_two.symm.trans_le (Nat.monotone_primeCounting hm)
  exact (le_primeCounting_iff_nthPrime1_le h1).mp le_rfl

/-- For $m \ge 2$, $p_{\pi(m)} = m$ if and only if $m$ is prime. -/
theorem nthPrime1_primeCounting_eq_iff {m : ℕ} (hm : 2 ≤ m) :
    nthPrime1 (Nat.primeCounting m) = m ↔ m.Prime := by
  have h1 : 1 ≤ Nat.primeCounting m :=
    primeCounting_two.symm.trans_le (Nat.monotone_primeCounting hm)
  constructor
  · intro h
    rw [← h]
    exact nthPrime1_prime h1
  · intro hp
    rw [nthPrime1_of_pos h1, Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
      Nat.count_succ, ite_eq_left hp]
    simp [hp]

/-- Adjacent odd primes differ by at least $2$, so $p_i + 2(j - i) \le p_j$ for $2 \le i \le j$. -/
theorem two_mul_sub_le_nthPrime1_sub {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) :
    nthPrime1 i + 2 * (j - i) ≤ nthPrime1 j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have hjm : 2 ≤ j := hi.trans hij
    have hj1 : 1 ≤ j := by omega
    have hj2 : 1 ≤ j + 1 := by omega
    have hpj : (nthPrime1 j).Prime := nthPrime1_prime hj1
    have hpj1 : (nthPrime1 (j + 1)).Prime := nthPrime1_prime hj2
    have h3j : 3 ≤ nthPrime1 j := by
      rw [← nthPrime1_two]
      exact nthPrime1_monoOn (Set.mem_Ici.mpr (by decide)) (Set.mem_Ici.mpr hj1) hjm
    have hlt : nthPrime1 j < nthPrime1 (j + 1) :=
      nthPrime1_strictMonoOn (Set.mem_Ici.mpr hj1) (Set.mem_Ici.mpr hj2) (Nat.lt_succ_self j)
    have hodd1 : Odd (nthPrime1 j) := hpj.odd_of_ne_two (by omega)
    have hodd2 : Odd (nthPrime1 (j + 1)) := hpj1.odd_of_ne_two (by omega)
    rcases hodd1 with ⟨r, hr⟩
    rcases hodd2 with ⟨s, hs⟩
    omega

/-! ### Real-argument prime counting `primeCountingReal` -/

/-- Prime counting function on real numbers, defined as $\pi(\lfloor x \rfloor_+)$. -/
noncomputable def primeCountingReal (x : ℝ) : ℕ :=
  Nat.primeCounting ⌊x⌋₊

/-- Defining equation for `primeCountingReal`. -/
theorem primeCountingReal_def (x : ℝ) :
    primeCountingReal x = Nat.primeCounting ⌊x⌋₊ :=
  rfl

/-- On natural numbers, `primeCountingReal` agrees with `Nat.primeCounting`. -/
@[simp]
theorem primeCountingReal_natCast (n : ℕ) :
    primeCountingReal (n : ℝ) = Nat.primeCounting n := by
  rw [primeCountingReal_def, Nat.floor_natCast]

/-- For nonpositive real arguments, `primeCountingReal x = 0`. -/
theorem primeCountingReal_nonpos {x : ℝ} (hx : x ≤ 0) : primeCountingReal x = 0 := by
  rw [primeCountingReal_def, Nat.floor_of_nonpos hx, Nat.primeCounting_zero]

/-- `primeCountingReal` is monotone on `ℝ`. -/
theorem primeCountingReal_mono : Monotone primeCountingReal := by
  intro x y hxy
  rw [primeCountingReal_def, primeCountingReal_def]
  exact Nat.monotone_primeCounting (Nat.floor_mono hxy)

/-- For $k \ge 1$, `primeCountingReal (nthPrime1 k : ℝ) = k`. -/
theorem primeCountingReal_nthPrime1 {k : ℕ} (hk : 1 ≤ k) :
    primeCountingReal (nthPrime1 k : ℝ) = k := by
  rw [primeCountingReal_natCast, primeCounting_nthPrime1 hk]

/-- Real Galois equivalence $k \le \pi(x) \leftrightarrow p_k \le x$ for $k \ge 1$. -/
theorem le_primeCountingReal_iff_nthPrime1_le {k : ℕ} {x : ℝ} (hk : 1 ≤ k) :
    k ≤ primeCountingReal x ↔ (nthPrime1 k : ℝ) ≤ x := by
  rw [primeCountingReal_def, le_primeCounting_iff_nthPrime1_le hk,
    Nat.le_floor_iff' (by have := two_le_nthPrime1 hk; omega)]

/-- Real strict Galois equivalence $\pi(x) < k \leftrightarrow x < p_k$ for $k \ge 1$. -/
theorem primeCountingReal_lt_iff_lt_nthPrime1 {k : ℕ} {x : ℝ} (hk : 1 ≤ k) :
    primeCountingReal x < k ↔ x < (nthPrime1 k : ℝ) := by
  rw [← not_le, le_primeCountingReal_iff_nthPrime1_le hk, not_le]

/-- If $k \ge 1$ and $x < p_k$, then $\pi(x) < k$. -/
theorem primeCountingReal_lt_of_lt_nthPrime1 {k : ℕ} {x : ℝ} (hk : 1 ≤ k)
    (hx : x < (nthPrime1 k : ℝ)) : primeCountingReal x < k :=
  (primeCountingReal_lt_iff_lt_nthPrime1 hk).mpr hx

/-- For integers $r$ and $b > 0$, $\pi(r / b)$ on `ℝ` equals $\pi(\mathrm{toNat}(r / b))$ on `ℕ`. -/
theorem primeCountingReal_div_eq_nat {r b : ℤ} (hb : 0 < b) :
    primeCountingReal ((r : ℝ) / (b : ℝ)) = Nat.primeCounting (r / b).toNat := by
  rw [primeCountingReal_def]
  congr 1
  rcases le_or_gt r 0 with hr | hr
  · have hrb_real : (r : ℝ) / (b : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hr) (by exact_mod_cast hb.le)
    have hrb_int : r / b ≤ 0 := by
      have hdecomp := Int.mul_ediv_add_emod r b
      have hmod := Int.emod_nonneg r hb.ne'
      nlinarith
    rw [Nat.floor_of_nonpos hrb_real, Int.toNat_of_nonpos hrb_int]
  · lift r to ℕ using hr.le
    lift b to ℕ using hb.le
    have hb0 : 0 < b := by omega
    rw [← Int.natCast_ediv, Int.toNat_natCast]
    simp only [Int.cast_natCast]
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ (by positivity), ← Nat.cast_mul]
      exact Nat.cast_le.mpr (Nat.div_mul_le_self r b)
    · rw [div_lt_iff₀ (by positivity), ← Nat.cast_add_one, ← Nat.cast_mul]
      exact Nat.cast_lt.mpr (by rw [Nat.add_one_mul]; exact Nat.lt_div_mul_add hb0)

/-! ### Iteration step, iterative sequence, and solution predicate -/

/-- One step $k \mapsto \pi((n - ak)/b)$ of the iterative method for $n = ak + bp_k$. -/
def iterStep (n a b : ℤ) (k : ℕ) : ℕ :=
  Nat.primeCounting ((n - a * (k : ℤ)) / b).toNat

/-- Defining equation for `iterStep`. -/
theorem iterStep_def (n a b : ℤ) (k : ℕ) :
    iterStep n a b k = Nat.primeCounting ((n - a * (k : ℤ)) / b).toNat :=
  rfl

/-- Real-division form of `iterStep` when `0 < b`. -/
theorem iterStep_eq_primeCountingReal (n a : ℤ) {b : ℤ} (hb : 0 < b) (k : ℕ) :
    iterStep n a b k = primeCountingReal (((n : ℝ) - (a : ℝ) * (k : ℝ)) / (b : ℝ)) := by
  rw [iterStep_def, ← primeCountingReal_div_eq_nat hb]
  push_cast
  rfl

/-- For `a = 1`, `b = 1`, and natural `n`, `iterStep (n : ℤ) 1 1 k = Nat.primeCounting (n - k)`. -/
theorem iterStep_eq_nat (n k : ℕ) :
    iterStep (n : ℤ) 1 1 k = Nat.primeCounting (n - k) := by
  rw [iterStep_def, Int.ediv_one]
  congr 1
  omega

/-- When `0 < a` and `0 < b`, `iterStep n a b` is antitone. -/
theorem iterStep_antitone_of_pos {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (n : ℤ) :
    Antitone (iterStep n a b) := by
  intro k₁ k₂ hk
  simp only [iterStep_eq_primeCountingReal _ _ hb]
  apply primeCountingReal_mono
  have ha' : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.le
  have hb' : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.le
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  gcongr

/-- When `a < 0` and `0 < b`, `iterStep n a b` is monotone. -/
theorem iterStep_monotone_of_neg {a b : ℤ} (ha : a < 0) (hb : 0 < b) (n : ℤ) :
    Monotone (iterStep n a b) := by
  intro k₁ k₂ hk
  simp only [iterStep_eq_primeCountingReal _ _ hb]
  apply primeCountingReal_mono
  have ha' : (a : ℝ) ≤ 0 := by exact_mod_cast ha.le
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  apply div_le_div_of_nonneg_right _ hb'.le
  nlinarith

/-- The iterative sequence starting at $k_0 = \pi(n/b)$ with $k_{j+1} = \pi((n - a k_j)/b)$. -/
def iterSeq (n a b : ℤ) : ℕ → ℕ
  | 0 => Nat.primeCounting (n / b).toNat
  | j + 1 => iterStep n a b (iterSeq n a b j)

/-- Initial term of `iterSeq`. -/
@[simp]
theorem iterSeq_zero (n a b : ℤ) :
    iterSeq n a b 0 = Nat.primeCounting (n / b).toNat :=
  rfl

/-- Successor step of `iterSeq`. -/
@[simp]
theorem iterSeq_succ (n a b : ℤ) (j : ℕ) :
    iterSeq n a b (j + 1) = iterStep n a b (iterSeq n a b j) :=
  rfl

/-- The initial term `iterSeq n a b 0` equals `iterStep n a b 0`. -/
theorem iterSeq_zero_eq_iterStep (n a b : ℤ) :
    iterSeq n a b 0 = iterStep n a b 0 := by
  simp [iterSeq_zero, iterStep_def]

/-- Real-division form of `iterSeq n a b 0` when `0 < b`. -/
theorem iterSeq_zero_eq_primeCountingReal (n a : ℤ) {b : ℤ} (hb : 0 < b) :
    iterSeq n a b 0 = primeCountingReal ((n : ℝ) / (b : ℝ)) := by
  rw [iterSeq_zero, primeCountingReal_div_eq_nat hb]

/-- Real-division form of `iterSeq n a b (j + 1)` when `0 < b`. -/
theorem iterSeq_succ_eq_primeCountingReal (n a : ℤ) {b : ℤ} (hb : 0 < b) (j : ℕ) :
    iterSeq n a b (j + 1) =
      primeCountingReal (((n : ℝ) - (a : ℝ) * (iterSeq n a b j : ℝ)) / (b : ℝ)) := by
  rw [iterSeq_succ, iterStep_eq_primeCountingReal _ _ hb]

/-- Initial term for $a = b = 1$ and natural $n$: $k_0 = \pi(n)$. -/
theorem iterSeq_zero_nat (n : ℕ) :
    iterSeq (n : ℤ) 1 1 0 = Nat.primeCounting n := by
  simp [iterSeq_zero]

/-- Successor step for $a = b = 1$ and natural $n$: $k_{j+1} = \pi(n - k_j)$. -/
theorem iterSeq_succ_nat (n j : ℕ) :
    iterSeq (n : ℤ) 1 1 (j + 1) = Nat.primeCounting (n - iterSeq (n : ℤ) 1 1 j) := by
  rw [iterSeq_succ, iterStep_eq_nat]

/-- Solution predicate for $n = a k + b p_k$ with $k \ge 1$. -/
def EqSol (n a b : ℤ) (k : ℕ) : Prop :=
  1 ≤ k ∧ n = a * (k : ℤ) + b * (nthPrime1 k : ℤ)

/-- Unfolding lemma for `EqSol`. -/
theorem eqSol_def (n a b : ℤ) (k : ℕ) :
    EqSol n a b k ↔ 1 ≤ k ∧ n = a * (k : ℤ) + b * (nthPrime1 k : ℤ) :=
  Iff.rfl

/-- Simplification characterization of `EqSol`. -/
@[simp, grind =]
theorem eqSol_iff (n a b : ℤ) (k : ℕ) :
    EqSol n a b k ↔ 1 ≤ k ∧ n = a * (k : ℤ) + b * (nthPrime1 k : ℤ) :=
  Iff.rfl

/-- Equivalence for $n = k + p_k$ ($a = b = 1$ and natural $n$). -/
theorem eqSol_one_iff (n k : ℕ) :
    EqSol (n : ℤ) 1 1 k ↔ 1 ≤ k ∧ k + nthPrime1 k = n := by
  rw [eqSol_iff]
  constructor <;> rintro ⟨hk, h⟩ <;> exact ⟨hk, by omega⟩

/-- Every solution of $n = a k + b p_k$ with $b > 0$ is a fixed point of `iterStep n a b`. -/
theorem iterStep_eq_self_of_eqSol {n a b : ℤ} (hb : 0 < b) {k : ℕ}
    (hk : EqSol n a b k) : iterStep n a b k = k := by
  rcases eqSol_iff n a b k |>.mp hk with ⟨hk1, heq⟩
  rw [iterStep_def]
  have hsub : n - a * (k : ℤ) = b * (nthPrime1 k : ℤ) := by omega
  rw [hsub, Int.mul_ediv_cancel_left _ hb.ne', Int.toNat_natCast]
  exact primeCounting_nthPrime1 hk1

/-! ### Section 1 preliminaries: strict monotonicity and uniqueness for `a = b = 1` -/

/-- The map $k \mapsto k + p_k$ is strictly increasing on $k \ge 1$. -/
theorem strictMonoOn_add_nthPrime1 :
    StrictMonoOn (fun k : ℕ ↦ k + nthPrime1 k) (Set.Ici 1) := by
  intro k hk l hl hkl
  exact add_lt_add hkl (nthPrime1_strictMonoOn hk hl hkl)

/-- For fixed $n$, the equation $n = k + p_k$ has at most one solution $k \ge 1$. -/
theorem unique_eqSol_one {n k₁ k₂ : ℕ} (h₁ : EqSol (n : ℤ) 1 1 k₁)
    (h₂ : EqSol (n : ℤ) 1 1 k₂) : k₁ = k₂ := by
  rw [eqSol_one_iff] at h₁ h₂
  exact strictMonoOn_add_nthPrime1.injOn
    (Set.mem_Ici.mpr h₁.1) (Set.mem_Ici.mpr h₂.1) (h₁.2.trans h₂.2.symm)

/-! ### Reusable eventual-constancy and alternating-iteration lemmas -/

/-- Every antitone sequence in `ℕ` is eventually constant. -/
theorem antitone_nat_eventually_const {u : ℕ → ℕ} (hu : Antitone u) :
    ∃ c J : ℕ, ∀ j, J ≤ j → u j = c := by
  let c : ℕ := sInf (Set.range u)
  have hne : (Set.range u).Nonempty := ⟨u 0, Set.mem_range_self 0⟩
  obtain ⟨J, hJ⟩ := Nat.sInf_mem hne
  refine ⟨c, J, fun j hj ↦ le_antisymm ?_ ?_⟩
  · calc
      u j ≤ u J := hu hj
      _ = c := hJ
  · exact Nat.sInf_le (Set.mem_range_self j)

/-- Every bounded monotone sequence in `ℕ` is eventually constant. -/
theorem monotone_nat_bdd_eventually_const {u : ℕ → ℕ} (hu : Monotone u) {B : ℕ}
    (hb : ∀ j, u j ≤ B) : ∃ c J : ℕ, ∀ j, J ≤ j → u j = c := by
  have hv : Antitone (fun j ↦ B - u j) := fun _ _ hij ↦ Nat.sub_le_sub_left (hu hij) B
  obtain ⟨d, J, hJ⟩ := antitone_nat_eventually_const hv
  refine ⟨B - d, J, fun j hj ↦ ?_⟩
  have hdj : B - u j = d := hJ j hj
  have hle : u j ≤ B := hb j
  omega

/-- Alternating comparison for an orbit of an antitone function $f$ with $u_0 = f(0)$:
$u_{2j+1} \le u_{2j}$ and $u_{2j+1} \le u_{2j+2}$. -/
theorem antitone_iter_alternating {f u : ℕ → ℕ} (hf : Antitone f) (hu0 : u 0 = f 0)
    (hus : ∀ j, u (j + 1) = f (u j)) (j : ℕ) :
    u (2 * j + 1) ≤ u (2 * j) ∧ u (2 * j + 1) ≤ u (2 * j + 2) := by
  induction j with
  | zero =>
    have h10 : u 1 ≤ u 0 := by
      calc
        u 1 = f (u 0) := hus 0
        _ ≤ f 0 := hf (Nat.zero_le _)
        _ = u 0 := hu0.symm
    refine ⟨h10, ?_⟩
    calc
      u 1 = f (u 0) := hus 0
      _ ≤ f (u 1) := hf h10
      _ = u 2 := (hus 1).symm
  | succ j ih =>
    have h23 : u (2 * j + 3) ≤ u (2 * j + 2) := by
      calc
        u (2 * j + 3) = f (u (2 * j + 2)) := hus (2 * j + 2)
        _ ≤ f (u (2 * j + 1)) := hf ih.2
        _ = u (2 * j + 2) := (hus (2 * j + 1)).symm
    have h34 : u (2 * j + 3) ≤ u (2 * j + 4) := by
      calc
        u (2 * j + 3) = f (u (2 * j + 2)) := hus (2 * j + 2)
        _ ≤ f (u (2 * j + 3)) := hf h23
        _ = u (2 * j + 4) := (hus (2 * j + 3)).symm
    simpa [Nat.mul_add, Nat.add_assoc] using And.intro h23 h34

/-- Even-indexed subsequence $j \mapsto u_{2j}$ of an antitone orbit with $u_0 = f(0)$ is
antitone. -/
theorem antitone_iter_even_antitone {f u : ℕ → ℕ} (hf : Antitone f) (hu0 : u 0 = f 0)
    (hus : ∀ j, u (j + 1) = f (u j)) : Antitone (fun j ↦ u (2 * j)) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  induction j with
  | zero =>
    calc
      u (2 * (0 + 1)) = f (u 1) := hus 1
      _ ≤ f 0 := hf (Nat.zero_le _)
      _ = u (2 * 0) := hu0.symm
  | succ j ih =>
    have h1 : u (2 * j + 1) ≤ u (2 * j + 3) := by
      calc
        u (2 * j + 1) = f (u (2 * j)) := hus (2 * j)
        _ ≤ f (u (2 * j + 2)) := hf ih
        _ = u (2 * j + 3) := (hus (2 * j + 2)).symm
    calc
      u (2 * (j + 1 + 1)) = f (u (2 * j + 3)) := hus (2 * j + 3)
      _ ≤ f (u (2 * j + 1)) := hf h1
      _ = u (2 * (j + 1)) := (hus (2 * j + 1)).symm

/-- Odd-indexed subsequence $j \mapsto u_{2j+1}$ of an antitone orbit with $u_0 = f(0)$ is
monotone. -/
theorem antitone_iter_odd_monotone {f u : ℕ → ℕ} (hf : Antitone f) (hu0 : u 0 = f 0)
    (hus : ∀ j, u (j + 1) = f (u j)) : Monotone (fun j ↦ u (2 * j + 1)) := by
  intro i j hij
  dsimp only
  rw [hus (2 * i), hus (2 * j)]
  exact hf (antitone_iter_even_antitone hf hu0 hus hij)

/-- Every term of an antitone orbit with $u_0 = f(0)$ lies between $u_1$ and $u_0$. -/
theorem antitone_iter_bounds {f u : ℕ → ℕ} (hf : Antitone f) (hu0 : u 0 = f 0)
    (hus : ∀ j, u (j + 1) = f (u j)) (j : ℕ) : u 1 ≤ u j ∧ u j ≤ u 0 := by
  have heven := antitone_iter_even_antitone hf hu0 hus
  have hodd := antitone_iter_odd_monotone hf hu0 hus
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · have hm1 : u 1 ≤ u (2 * m + 1) := hodd (Nat.zero_le m)
    have h12 : u (2 * m + 1) ≤ u (2 * m) := (antitone_iter_alternating hf hu0 hus m).1
    have hm0 : u (2 * m) ≤ u 0 := heven (Nat.zero_le m)
    exact ⟨hm1.trans h12, hm0⟩
  · have hm1 : u 1 ≤ u (2 * m + 1) := hodd (Nat.zero_le m)
    have h12 : u (2 * m + 1) ≤ u (2 * m) := (antitone_iter_alternating hf hu0 hus m).1
    have hm0 : u (2 * m) ≤ u 0 := heven (Nat.zero_le m)
    exact ⟨hm1, h12.trans hm0⟩

/-- Eventual stabilization of the even and odd subsequences of an antitone orbit with
$u_0 = f(0)$. -/
theorem antitone_iter_eventually_alternating {f u : ℕ → ℕ} (hf : Antitone f)
    (hu0 : u 0 = f 0) (hus : ∀ j, u (j + 1) = f (u j)) :
    ∃ k' k'' J : ℕ, k' ≤ k'' ∧ u 1 ≤ k' ∧ k'' ≤ u 0 ∧ f k'' = k' ∧ f k' = k'' ∧
      ∀ j, J ≤ j → u (2 * j) = k'' ∧ u (2 * j + 1) = k' := by
  obtain ⟨k'', J₁, hJ₁⟩ := antitone_nat_eventually_const
    (antitone_iter_even_antitone hf hu0 hus)
  obtain ⟨k', J₂, hJ₂⟩ := monotone_nat_bdd_eventually_const
    (antitone_iter_odd_monotone hf hu0 hus)
    fun j ↦ (antitone_iter_bounds hf hu0 hus (2 * j + 1)).2
  let J := max J₁ J₂
  have hstab : ∀ j, J ≤ j → u (2 * j) = k'' ∧ u (2 * j + 1) = k' :=
    fun j hj ↦ ⟨hJ₁ j ((le_max_left J₁ J₂).trans hj), hJ₂ j ((le_max_right J₁ J₂).trans hj)⟩
  have hJ_eq := hstab J le_rfl
  have hJ1_eq := hstab (J + 1) (Nat.le_succ J)
  have hk_le : k' ≤ k'' := by
    rw [← hJ_eq.1, ← hJ_eq.2]
    exact (antitone_iter_alternating hf hu0 hus J).1
  have hu1_le : u 1 ≤ k' := by
    rw [← hJ_eq.2]
    exact (antitone_iter_bounds hf hu0 hus (2 * J + 1)).1
  have hk_le0 : k'' ≤ u 0 := by
    rw [← hJ_eq.1]
    exact (antitone_iter_bounds hf hu0 hus (2 * J)).2
  have hf1 : f k'' = k' := by
    rw [← hJ_eq.1, ← hus (2 * J), hJ_eq.2]
  have hf2 : f k' = k'' := by
    rw [← hJ_eq.2, ← hus (2 * J + 1), show 2 * J + 1 + 1 = 2 * (J + 1) by omega, hJ1_eq.1]
  exact ⟨k', k'', J, hk_le, hu1_le, hk_le0, hf1, hf2, hstab⟩

/-! ### Section 1–2: Theorem 1 for `n = k + p_k` -/

/-- For $n \ge 4$, $\pi(n) \le n - 2$ since $4$ is not prime. -/
theorem primeCounting_le_sub_two {n : ℕ} (hn : 4 ≤ n) :
    Nat.primeCounting n ≤ n - 2 := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hsub : Nat.primesLE n ⊆ (Finset.Icc 2 n).erase 4 := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Icc.mpr ⟨hp.2.two_le, hp.1⟩⟩
    rintro rfl
    exact absurd hp.2 (by decide)
  have h4 : 4 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨by omega, hn⟩
  have hcard : Finset.card ((Finset.Icc 2 n).erase 4) = n - 2 := by
    rw [Finset.card_erase_of_mem h4, Nat.card_Icc]
    omega
  exact (Finset.card_le_card hsub).trans_eq hcard

/-- For $n \ge 4$, the first iterate $k_1 = \pi(n - \pi(n))$ satisfies $1 \le k_1$. -/
theorem one_le_iterSeq_one_one {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ iterSeq (n : ℤ) 1 1 1 := by
  rw [iterSeq_succ_nat, iterSeq_zero_nat]
  have hle : Nat.primeCounting n ≤ n - 2 := primeCounting_le_sub_two hn
  have h2 : 2 ≤ n - Nat.primeCounting n := by omega
  exact primeCounting_two.symm.trans_le (Nat.monotone_primeCounting h2)

/-- The even subsequence $j \mapsto k_{2j}$ for $a = b = 1$ is antitone. -/
theorem iterSeq_one_antitone_even (n : ℕ) :
    Antitone (fun j ↦ iterSeq (n : ℤ) 1 1 (2 * j)) :=
  antitone_iter_even_antitone (iterStep_antitone_of_pos Int.zero_lt_one Int.zero_lt_one n)
    (iterSeq_zero_eq_iterStep _ _ _) (iterSeq_succ _ _ _)

/-- The odd subsequence $j \mapsto k_{2j+1}$ for $a = b = 1$ is monotone. -/
theorem iterSeq_one_monotone_odd (n : ℕ) :
    Monotone (fun j ↦ iterSeq (n : ℤ) 1 1 (2 * j + 1)) :=
  antitone_iter_odd_monotone (iterStep_antitone_of_pos Int.zero_lt_one Int.zero_lt_one n)
    (iterSeq_zero_eq_iterStep _ _ _) (iterSeq_succ _ _ _)

/-- For $n \ge 4$, every iterate $k_j$ for $a = b = 1$ satisfies $1 \le k_j$. -/
theorem one_le_iterSeq_one {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    1 ≤ iterSeq (n : ℤ) 1 1 j :=
  (one_le_iterSeq_one_one hn).trans
    (antitone_iter_bounds (iterStep_antitone_of_pos Int.zero_lt_one Int.zero_lt_one n)
      (iterSeq_zero_eq_iterStep _ _ _) (iterSeq_succ _ _ _) j).1

/-- Every iterate $k_j$ for $a = b = 1$ satisfies $k_j \le k_0$. -/
theorem iterSeq_one_le_zero (n j : ℕ) :
    iterSeq (n : ℤ) 1 1 j ≤ iterSeq (n : ℤ) 1 1 0 :=
  (antitone_iter_bounds (iterStep_antitone_of_pos Int.zero_lt_one Int.zero_lt_one n)
    (iterSeq_zero_eq_iterStep _ _ _) (iterSeq_succ _ _ _) j).2

private lemma prime_sub_of_primeCounting_succ {n k' : ℕ}
    (h1 : Nat.primeCounting (n - (k' + 1)) = k')
    (h2 : Nat.primeCounting (n - k') = k' + 1) :
    2 ≤ n - k' ∧ (n - k').Prime := by
  have hge2 : 2 ≤ n - k' := by
    by_contra! hlt2
    have h0 : Nat.primeCounting (n - k') = 0 := Nat.primeCounting_eq_zero_iff.mpr (by omega)
    omega
  have hsucc : Nat.primeCounting (n - k') =
      Nat.primeCounting (n - (k' + 1)) + if (n - k').Prime then 1 else 0 := by
    rw [show n - (k' + 1) = (n - k') - 1 by omega, Nat.primeCounting_sub_one,
      Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting', Nat.count_succ]
  rw [h2, h1] at hsucc
  refine ⟨hge2, ?_⟩
  split_ifs at hsucc with hp
  · exact hp
  · omega

/-- Dynamics of the iterative method $k_0 = \pi(n)$, $k_{j+1} = \pi(n - k_j)$ for $n \ge 4$:
$(k_{2j})$ is antitone, $(k_{2j+1})$ is monotone, and after finitely many steps either the
sequence reaches a fixed point $k^* \ge 1$ or it settles into a $2$-cycle $\{k', k''\}$ with
$k' \ge 1$, $k'' = k' + 1$, and $n - k'$ prime. -/
theorem theo_iter {n : ℕ} (hn : 4 ≤ n) :
    Antitone (fun j ↦ iterSeq (n : ℤ) 1 1 (2 * j)) ∧
      Monotone (fun j ↦ iterSeq (n : ℤ) 1 1 (2 * j + 1)) ∧
      ((∃ kStar J : ℕ, 1 ≤ kStar ∧ iterStep (n : ℤ) 1 1 kStar = kStar ∧
          ∀ j, J ≤ j → iterSeq (n : ℤ) 1 1 j = kStar) ∨
        (∃ k' k'' J : ℕ, 1 ≤ k' ∧ k'' = k' + 1 ∧ Nat.Prime (n - k') ∧
          iterStep (n : ℤ) 1 1 k'' = k' ∧ iterStep (n : ℤ) 1 1 k' = k'' ∧
          ∀ j, J ≤ j → iterSeq (n : ℤ) 1 1 (2 * j) = k'' ∧
            iterSeq (n : ℤ) 1 1 (2 * j + 1) = k')) := by
  refine ⟨iterSeq_one_antitone_even n, iterSeq_one_monotone_odd n, ?_⟩
  obtain ⟨k', k'', J, hk_le, hu1_le, _, hcy1, hcy2, hstab⟩ :=
    antitone_iter_eventually_alternating
      (iterStep_antitone_of_pos Int.zero_lt_one Int.zero_lt_one (n : ℤ))
      (iterSeq_zero_eq_iterStep _ _ _) (iterSeq_succ _ _ _)
  have hk'1 : 1 ≤ k' := (one_le_iterSeq_one_one hn).trans hu1_le
  rcases hk_le.eq_or_lt with rfl | hlt
  · left
    refine ⟨k', 2 * J, hk'1, hcy1, fun m hm ↦ ?_⟩
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · exact (hstab j (by omega)).1
    · exact (hstab j (by omega)).2
  · right
    have hdiff_le1 : k'' ≤ k' + 1 := by
      by_contra! hk2
      have hpc1 : Nat.primeCounting (n - k'') = k' := by
        simpa [iterStep_eq_nat] using hcy1
      have hpc2 : Nat.primeCounting (n - k') = k'' := by
        simpa [iterStep_eq_nat] using hcy2
      have hlt_sub : n - k'' < n - k' := by
        by_contra! hle_sub
        have : k'' ≤ k' := calc
          k'' = Nat.primeCounting (n - k') := hpc2.symm
          _ ≤ Nat.primeCounting (n - k'') := Nat.monotone_primeCounting hle_sub
          _ = k' := hpc1
        omega
      have hlt_p1 : n - k'' < nthPrime1 (k' + 1) := by
        rw [← primeCounting_lt_iff_lt_nthPrime1 (by omega), hpc1]
        exact Nat.lt_succ_self k'
      have hle_p2 : nthPrime1 k'' ≤ n - k' := by
        rw [← le_primeCounting_iff_nthPrime1_le (by omega), hpc2]
      have hgap := two_mul_sub_le_nthPrime1_sub (i := k' + 1) (j := k'') (by omega) (by omega)
      omega
    have hstep : k'' = k' + 1 := by omega
    have hpc2 : Nat.primeCounting (n - k') = k' + 1 := by
      simpa [iterStep_eq_nat, hstep] using hcy2
    have hpc1 : Nat.primeCounting (n - (k' + 1)) = k' := by
      simpa [iterStep_eq_nat, hstep] using hcy1
    have hprime : (n - k').Prime := (prime_sub_of_primeCounting_succ hpc1 hpc2).2
    exact ⟨k', k'', J, hk'1, hstep, hprime, hcy1, hcy2, hstab⟩

/-! ### Section 1–2: Theorem 2 for `n = k + p_k` -/

/-- If the iterative sequence for $n \ge 4$ reaches a fixed point $k^*$, then $k^*$ maximizes
both $j$ and $j + p_j$ over $\{j \ge 1 : j + p_j \le n\}$, and $n = k + p_k$ has a solution
(uniquely $k = k^*$) if and only if $k^* + p_{k^*} = n$. -/
theorem theo_sol_fixedPoint {n : ℕ} (hn : 4 ≤ n) {kStar : ℕ}
    (hfp : ∃ J : ℕ, ∀ j, J ≤ j → iterSeq (n : ℤ) 1 1 j = kStar) :
    IsGreatest {j : ℕ | 1 ≤ j ∧ j + nthPrime1 j ≤ n} kStar ∧
      IsGreatest {m : ℕ | ∃ j : ℕ, 1 ≤ j ∧ j + nthPrime1 j ≤ n ∧ m = j + nthPrime1 j}
        (kStar + nthPrime1 kStar) ∧
      ((∃ k : ℕ, EqSol (n : ℤ) 1 1 k) ↔ kStar + nthPrime1 kStar = n) ∧
      ∀ k : ℕ, EqSol (n : ℤ) 1 1 k → k = kStar := by
  obtain ⟨J, hJ⟩ := hfp
  have hk1 : 1 ≤ kStar := by
    rw [← hJ J le_rfl]
    exact one_le_iterSeq_one hn J
  have hfix : Nat.primeCounting (n - kStar) = kStar := by
    calc
      Nat.primeCounting (n - kStar) = iterStep (n : ℤ) 1 1 kStar := (iterStep_eq_nat n kStar).symm
      _ = iterStep (n : ℤ) 1 1 (iterSeq (n : ℤ) 1 1 J) := by rw [hJ J le_rfl]
      _ = iterSeq (n : ℤ) 1 1 (J + 1) := (iterSeq_succ (n : ℤ) 1 1 J).symm
      _ = kStar := hJ (J + 1) (Nat.le_succ J)
  have hnk_ge2 : 2 ≤ n - kStar := by
    by_contra! hlt2
    have h0 : Nat.primeCounting (n - kStar) = 0 := Nat.primeCounting_eq_zero_iff.mpr (by omega)
    omega
  have hp_le : nthPrime1 kStar ≤ n - kStar := by
    calc
      nthPrime1 kStar = nthPrime1 (Nat.primeCounting (n - kStar)) := by rw [hfix]
      _ ≤ n - kStar := nthPrime1_primeCounting_le hnk_ge2
  have hk_mem : kStar ∈ {j : ℕ | 1 ≤ j ∧ j + nthPrime1 j ≤ n} :=
    ⟨hk1, by omega⟩
  have hgreatest : IsGreatest {j : ℕ | 1 ≤ j ∧ j + nthPrime1 j ≤ n} kStar := by
    refine ⟨hk_mem, fun j hj ↦ ?_⟩
    rcases hj with ⟨hj_ge1, hj_le⟩
    by_contra! hlt
    have hj1 : kStar + 1 ≤ j := hlt
    have hpj : nthPrime1 (kStar + 1) ≤ nthPrime1 j :=
      nthPrime1_monoOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr hj_ge1) hj1
    have hsub : nthPrime1 (kStar + 1) ≤ n - kStar := by omega
    have hpc : kStar + 1 ≤ Nat.primeCounting (n - kStar) :=
      (le_primeCounting_iff_nthPrime1_le (by omega)).mpr hsub
    omega
  have hgreatest_sum :
      IsGreatest {m : ℕ | ∃ j : ℕ, 1 ≤ j ∧ j + nthPrime1 j ≤ n ∧ m = j + nthPrime1 j}
        (kStar + nthPrime1 kStar) := by
    refine ⟨⟨kStar, hk1, by omega, rfl⟩, ?_⟩
    rintro m ⟨j, hj1, hj2, rfl⟩
    exact strictMonoOn_add_nthPrime1.monotoneOn
      (Set.mem_Ici.mpr hj1) (Set.mem_Ici.mpr hk1) (hgreatest.2 ⟨hj1, hj2⟩)
  have heq_iff : (∃ k : ℕ, EqSol (n : ℤ) 1 1 k) ↔ kStar + nthPrime1 kStar = n := by
    constructor
    · rintro ⟨k, hk⟩
      rw [eqSol_one_iff] at hk
      have hle : k ≤ kStar := hgreatest.2 ⟨hk.1, hk.2.le⟩
      have hsum : k + nthPrime1 k ≤ kStar + nthPrime1 kStar :=
        strictMonoOn_add_nthPrime1.monotoneOn
          (Set.mem_Ici.mpr hk.1) (Set.mem_Ici.mpr hk1) hle
      omega
    · intro heq
      exact ⟨kStar, (eqSol_one_iff n kStar).mpr ⟨hk1, heq⟩⟩
  refine ⟨hgreatest, hgreatest_sum, heq_iff, fun k hk ↦ ?_⟩
  have hkstar_sol : EqSol (n : ℤ) 1 1 kStar :=
    (eqSol_one_iff n kStar).mpr ⟨hk1, heq_iff.mp ⟨k, hk⟩⟩
  exact unique_eqSol_one hk hkstar_sol

/-- When `iterStep (n : ℤ) 1 1` has a $2$-cycle $\{k', k''\}$ with $k'' = k' + 1$, it has no
positive fixed point. -/
theorem no_fixedPoint_of_cycle_one {n k' k'' : ℕ} (hstep : k'' = k' + 1)
    (hcy1 : iterStep (n : ℤ) 1 1 k'' = k') (hcy2 : iterStep (n : ℤ) 1 1 k' = k'') :
    ¬ ∃ k : ℕ, 1 ≤ k ∧ iterStep (n : ℤ) 1 1 k = k := by
  rintro ⟨k, _, hfix⟩
  have hanti := iterStep_antitone_of_pos Int.zero_lt_one Int.zero_lt_one (n : ℤ)
  rcases le_or_gt k k' with hle | hlt
  · have hge : k'' ≤ k := by
      rw [← hcy2, ← hfix]
      exact hanti hle
    omega
  · have hle' : k'' ≤ k := by omega
    have hle : k ≤ k' := by
      rw [← hfix, ← hcy1]
      exact hanti hle'
    omega

/-- When `iterStep (n : ℤ) 1 1` has a $2$-cycle $\{k', k''\}$ with $1 \le k'$ and $k'' = k' + 1$,
the equation $n = k + p_k$ has no solution. -/
theorem theo_sol_cycle {n k' k'' : ℕ} (hk' : 1 ≤ k') (hstep : k'' = k' + 1)
    (hcy1 : iterStep (n : ℤ) 1 1 k'' = k') (hcy2 : iterStep (n : ℤ) 1 1 k' = k'') :
    ¬ ∃ k : ℕ, EqSol (n : ℤ) 1 1 k := by
  have hpc2 : Nat.primeCounting (n - k') = k' + 1 := by
    simpa [iterStep_eq_nat, hstep] using hcy2
  have hpc1 : Nat.primeCounting (n - (k' + 1)) = k' := by
    simpa [iterStep_eq_nat, hstep] using hcy1
  obtain ⟨hnk'_ge2, hprime⟩ := prime_sub_of_primeCounting_succ hpc1 hpc2
  have hp_eq : nthPrime1 k'' = n - k' := by
    rw [hstep, ← hpc2, nthPrime1_primeCounting_eq_iff hnk'_ge2]
    exact hprime
  have hlt_p : nthPrime1 k' < nthPrime1 k'' :=
    nthPrime1_strictMonoOn (Set.mem_Ici.mpr hk') (Set.mem_Ici.mpr (by omega)) (by omega)
  rintro ⟨k, hk⟩
  rw [eqSol_one_iff] at hk
  rcases le_or_gt k k' with hle | hlt
  · have hsum : k + nthPrime1 k ≤ k' + nthPrime1 k' :=
      strictMonoOn_add_nthPrime1.monotoneOn
        (Set.mem_Ici.mpr hk.1) (Set.mem_Ici.mpr hk') hle
    omega
  · have hle : k'' ≤ k := by omega
    have hsum : k'' + nthPrime1 k'' ≤ k + nthPrime1 k :=
      strictMonoOn_add_nthPrime1.monotoneOn
        (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr hk.1) hle
    omega

/-- Complete characterization of the iterative method for $n = k + p_k$ ($n \ge 4$): either
the iteration reaches a fixed point $k^*$, which solves $n' = k + p_k$ with
$n' = \max\{j + p_j \le n : j \ge 1\}$ (so $n = k + p_k$ is solvable iff $k^* + p_{k^*} = n$,
with unique solution $k^*$), or it reaches a $2$-cycle $\{k', k''\}$ with $k'' = k' + 1$, in
which case $n = k + p_k$ has no solution. -/
theorem theo_sol {n : ℕ} (hn : 4 ≤ n) :
    (∃ kStar J : ℕ, 1 ≤ kStar ∧ iterStep (n : ℤ) 1 1 kStar = kStar ∧
      (∀ j, J ≤ j → iterSeq (n : ℤ) 1 1 j = kStar) ∧
      IsGreatest {j : ℕ | 1 ≤ j ∧ j + nthPrime1 j ≤ n} kStar ∧
      IsGreatest {m : ℕ | ∃ j : ℕ, 1 ≤ j ∧ j + nthPrime1 j ≤ n ∧ m = j + nthPrime1 j}
        (kStar + nthPrime1 kStar) ∧
      ((∃ k : ℕ, EqSol (n : ℤ) 1 1 k) ↔ kStar + nthPrime1 kStar = n) ∧
      ∀ k : ℕ, EqSol (n : ℤ) 1 1 k → k = kStar) ∨
    (∃ k' k'' J : ℕ, 1 ≤ k' ∧ k'' = k' + 1 ∧ Nat.Prime (n - k') ∧
      iterStep (n : ℤ) 1 1 k'' = k' ∧ iterStep (n : ℤ) 1 1 k' = k'' ∧
      (∀ j, J ≤ j → iterSeq (n : ℤ) 1 1 (2 * j) = k'' ∧
        iterSeq (n : ℤ) 1 1 (2 * j + 1) = k') ∧
      (¬ ∃ k : ℕ, EqSol (n : ℤ) 1 1 k) ∧
      ¬ ∃ k : ℕ, 1 ≤ k ∧ iterStep (n : ℤ) 1 1 k = k) := by
  rcases (theo_iter hn).2.2 with
    ⟨kStar, J, hk1, hfix, hJ⟩ | ⟨k', k'', J, hk', hstep, hprime, hcy1, hcy2, hJ⟩
  · obtain ⟨hg1, hg2, heq, huniq⟩ := theo_sol_fixedPoint hn ⟨J, hJ⟩
    exact Or.inl ⟨kStar, J, hk1, hfix, hJ, hg1, hg2, heq, huniq⟩
  · exact Or.inr ⟨k', k'', J, hk', hstep, hprime, hcy1, hcy2, hJ,
      theo_sol_cycle hk' hstep hcy1 hcy2, no_fixedPoint_of_cycle_one hstep hcy1 hcy2⟩

end Papers.arxiv_2111_14234
