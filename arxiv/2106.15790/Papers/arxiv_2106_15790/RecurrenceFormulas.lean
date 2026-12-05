module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bunder, Joseph Tonien, "Generalized
   Fibonacci sequences and their properties", arXiv:2106.15790,
   https://arxiv.org/abs/2106.15790. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Multiplicity

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Fibonacci Recurrence Relations and Explicit Sum Formulas

This module formalizes Sections 1 and 2 of Martin Bunder and Joseph Tonien,
*Generalized Fibonacci sequences and their properties* (`arXiv:2106.15790v1`),
under standard Lean axioms.

We define the canonical `k`-order Fibonacci recurrence relation `genFibRec`, the
solution predicate `IsGenFibSeq`, the standard basis sequences `basisSeq` ($B_n(k, j)$),
the all-ones sequence `onesSeq` ($S_n(k)$), and the sequence `tSeq` ($T_n(k)$) with
initial tuple $(0, 1, \dots, 1)$. We also introduce the binary digit sum function
`binaryDigitSum` ($s_2(n)$) and the extended 2-adic valuation `twoAdicValInt` ($v_2(z)$)
on integers, prove the arithmetic identities relating binary digit sums and 2-adic
valuations of factorials, binomial coefficients, and differences, and establish the
auxiliary two-term recurrence and closed alternating-sum formulas for $S_n(k)$,
$B_n(k, j)$, and general $k$-order Fibonacci sequences $F_n(k)$.

## Main declarations

* `Papers.arxiv_2106_15790.genFibRec`: the `k`-order Fibonacci `LinearRecurrence`.
* `Papers.arxiv_2106_15790.IsGenFibSeq`: predicate $F_n = \sum_{i=1}^k F_{n-i}$ for $n \ge k$.
* `Papers.arxiv_2106_15790.basisSeq`: standard basis sequence $B_n(k, j)$ over $\mathbb{Z}$.
* `Papers.arxiv_2106_15790.onesSeq`: generalized Fibonacci sequence $S_n(k)$ with initial ones.
* `Papers.arxiv_2106_15790.tSeq`: generalized Fibonacci sequence $T_n(k)$ with $(0, 1, \dots, 1)$.
* `Papers.arxiv_2106_15790.genFibSeq_eq_sum_basisSeq`: basis expansion of any $F_n(k)$.
* `Papers.arxiv_2106_15790.binaryDigitSum`: binary digit sum $s_2(n)$ on $\mathbb{N}$.
* `Papers.arxiv_2106_15790.twoAdicValInt`: extended 2-adic valuation
  $v_2 : \mathbb{Z} \to \mathbb{N}_\infty$.
* `Papers.arxiv_2106_15790.onesSeq_eq_alternating_sum`: closed alternating sum for $S_n(k)$.
* `Papers.arxiv_2106_15790.basisSeq_eq_alternating_sum`: closed alternating sum for $B_n(k, j)$.
* `Papers.arxiv_2106_15790.genFibSeq_int_eq_alternating_sum`: closed alternating sum for $F_n(k)$.

## Source correspondence

* Section 1, equation (1) and complex solution space dimension: `genFibRec`, `IsGenFibSeq`,
  `isGenFibSeq_iff_isSolution`, `genFibRec_complex_solSpace_rank`.
* Section 1, Theorem 1 (``): `genFibSeq_eq_sum_basisSeq`,
  `genFibSeq_int_eq_sum_basisSeq`, `genFibSeq_complex_eq_sum_basisSeq`.
* Section 1, Definition 1 (``): `binaryDigitSum`, `binaryDigitSum_zero`,
  `binaryDigitSum_sum_two_pow_strictAnti`.
* Section 1, Lemma 1 (``):
  * (i) `padicValNat_two_factorial`, `padicValNat_two_factorial_int`;
  * (ii) `padicValNat_two_choose`, `padicValNat_two_choose_int`;
  * (iii) `binaryDigitSum_sub_of_lt_two_pow_padicValNat`;
  * (iv) `binaryDigitSum_sub_one`;
  * (v) `binaryDigitSum_sub_eq_sub_sum_padicValNat`.
* Section 2, Lemma 2 (``):
  * (i) `IsGenFibSeq.two_mul_sub`;
  * (ii) `IsGenFibSeq.two_pow_mul_sub_sum`.
* Section 2, Theorem 2 (``): `onesSeq_eq_alternating_sum`.
* Section 2, Lemma 3 (``):
  * (i) `tSeq_eq_sum_basisSeq`;
  * (ii) `onesSeq_eq_sum_basisSeq`, `onesSeq_eq_sum_Icc_basisSeq`;
  * (iii) `mul_basisSeq_eq_onesSeq_sub`, `basisSeq_rat_eq_one_div_mul_onesSeq_sub`,
    `basisSeq_eq_onesSeq_sub_div`.
* Section 2, Theorem 3 (``): `basisSeq_eq_alternating_sum`.
* Section 2, Lemma 4 (``):
  * (i) `basisSeq_eq_two_pow`;
  * (ii) `basisSeq_eq_two_pow_sub`;
  * (iii) `basisSeq_eq_range_three`;
  * (iv) `basisSeq_eq_range_four`;
  * (v) `basisSeq_eq_range_five`, `basisSeq_rat_eq_range_five`,
    `basisSeq_eq_range_five_choose`.
* Section 2, Theorem 4 (``): `genFibSeq_int_eq_alternating_sum`,
  `genFibSeq_eq_alternating_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_15790

/-! ### Generalized `k`-order Fibonacci recurrence and solution space -/

/-- The `k`-order Fibonacci linear recurrence over a commutative semiring `R`, with order `k`
and all `k` recurrence coefficients equal to `1`. -/
@[expose]
def genFibRec (R : Type*) [CommSemiring R] (k : ℕ) : LinearRecurrence R :=
  ⟨k, fun _ ↦ 1⟩

/-- Unfolding equation for `genFibRec`. -/
theorem genFibRec_def (R : Type*) [CommSemiring R] (k : ℕ) :
    genFibRec R k = ⟨k, fun _ ↦ 1⟩ := by rfl

/-- The order of `genFibRec R k` is `k`. -/
@[simp, grind =]
theorem genFibRec_order (R : Type*) [CommSemiring R] (k : ℕ) :
    (genFibRec R k).order = k := by rfl

/-- Every recurrence coefficient of `genFibRec R k` is `1`. -/
@[simp, grind =]
theorem genFibRec_coeffs (R : Type*) [CommSemiring R] (k : ℕ) (i : Fin k) :
    (genFibRec R k).coeffs i = 1 := by rfl

/-- Predicate asserting that `F : ℕ → R` is a generalized Fibonacci sequence of order `k`,
meaning $F_n = \sum_{i=1}^k F_{n-i}$ for all $n \ge k$. -/
def IsGenFibSeq {R : Type*} [CommSemiring R] (k : ℕ) (F : ℕ → R) : Prop :=
  ∀ n ≥ k, F n = ∑ i ∈ Finset.Icc 1 k, F (n - i)

/-- Unfolding equation for `IsGenFibSeq`. -/
theorem isGenFibSeq_def {R : Type*} [CommSemiring R] (k : ℕ) (F : ℕ → R) :
    IsGenFibSeq k F = (∀ n ≥ k, F n = ∑ i ∈ Finset.Icc 1 k, F (n - i)) := by rfl

/-- Pointwise characterization of `IsGenFibSeq`. -/
@[simp, grind =]
theorem isGenFibSeq_iff {R : Type*} [CommSemiring R] {k : ℕ} {F : ℕ → R} :
    IsGenFibSeq k F ↔ ∀ n ≥ k, F n = ∑ i ∈ Finset.Icc 1 k, F (n - i) := by rfl

private theorem sum_Icc_sub_eq_sum_range_add {R : Type*} [AddCommMonoid R]
    (k m : ℕ) (F : ℕ → R) :
    ∑ i ∈ Finset.Icc 1 k, F (m + k - i) = ∑ j ∈ Finset.range k, F (m + j) := by
  refine Finset.sum_bij (fun i _ ↦ k - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; lia
  · intro i₁ hi₁ i₂ hi₂ _; rw [Finset.mem_Icc] at hi₁ hi₂; lia
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨k - j, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
  · intro i hi; rw [Finset.mem_Icc] at hi; exact congrArg F (by lia)

/-- Additive-index characterization of `IsGenFibSeq`: $F_{m+k} = \sum_{j=0}^{k-1} F_{m+j}$
for all $m \in \mathbb{N}$. -/
theorem isGenFibSeq_iff_add {R : Type*} [CommSemiring R] {k : ℕ} {F : ℕ → R} :
    IsGenFibSeq k F ↔ ∀ m, F (m + k) = ∑ j ∈ Finset.range k, F (m + j) := by
  constructor
  · intro hF m; rw [hF (m + k) (Nat.le_add_left k m), sum_Icc_sub_eq_sum_range_add]
  · intro hF n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm k m, hF m, ← sum_Icc_sub_eq_sum_range_add]

/-- Equivalence between `IsGenFibSeq k F` and `LinearRecurrence.IsSolution` for `genFibRec R k`. -/
theorem isGenFibSeq_iff_isSolution {R : Type*} [CommSemiring R] {k : ℕ} {F : ℕ → R} :
    IsGenFibSeq k F ↔ (genFibRec R k).IsSolution F := by
  rw [isGenFibSeq_iff_add]
  dsimp only [LinearRecurrence.IsSolution, genFibRec]
  simp only [one_mul]
  exact forall_congr' fun n ↦ by rw [Fin.sum_univ_eq_sum_range (fun j ↦ F (n + j))]

/-- The zero sequence is a `k`-order Fibonacci sequence. -/
theorem IsGenFibSeq.zero {R : Type*} [CommSemiring R] (k : ℕ) :
    IsGenFibSeq k (fun _ ↦ (0 : R)) := by
  intro _ _; simp

/-- Pointwise addition preserves `k`-order Fibonacci sequences. -/
theorem IsGenFibSeq.add {R : Type*} [CommSemiring R] {k : ℕ} {F G : ℕ → R}
    (hF : IsGenFibSeq k F) (hG : IsGenFibSeq k G) :
    IsGenFibSeq k (fun n ↦ F n + G n) := by
  rw [isGenFibSeq_iff] at hF hG ⊢
  intro n hn; simp only [hF n hn, hG n hn, Finset.sum_add_distrib]

/-- Pointwise negation preserves `k`-order Fibonacci sequences over a commutative ring. -/
theorem IsGenFibSeq.neg {R : Type*} [CommRing R] {k : ℕ} {F : ℕ → R}
    (hF : IsGenFibSeq k F) : IsGenFibSeq k (fun n ↦ -F n) := by
  rw [isGenFibSeq_iff] at hF ⊢
  intro n hn; simp only [hF n hn, Finset.sum_neg_distrib]

/-- Pointwise subtraction preserves `k`-order Fibonacci sequences over a commutative ring. -/
theorem IsGenFibSeq.sub {R : Type*} [CommRing R] {k : ℕ} {F G : ℕ → R}
    (hF : IsGenFibSeq k F) (hG : IsGenFibSeq k G) :
    IsGenFibSeq k (fun n ↦ F n - G n) := by
  rw [isGenFibSeq_iff] at hF hG ⊢
  intro n hn; simp only [hF n hn, hG n hn, Finset.sum_sub_distrib]

/-- Scalar multiplication preserves `k`-order Fibonacci sequences. -/
theorem IsGenFibSeq.smul {R : Type*} [CommSemiring R] {k : ℕ} {F : ℕ → R} (c : R)
    (hF : IsGenFibSeq k F) : IsGenFibSeq k (fun n ↦ c * F n) := by
  rw [isGenFibSeq_iff] at hF ⊢
  intro n hn; simp only [hF n hn, Finset.mul_sum]

/-- Finite sums preserve `k`-order Fibonacci sequences. -/
theorem IsGenFibSeq.sum {R ι : Type*} [CommSemiring R] {k : ℕ} (s : Finset ι) (G : ι → ℕ → R)
    (hG : ∀ j ∈ s, IsGenFibSeq k (G j)) :
    IsGenFibSeq k (fun n ↦ ∑ j ∈ s, G j n) := by
  rw [isGenFibSeq_iff]
  intro n hn
  calc
    ∑ j ∈ s, G j n = ∑ j ∈ s, ∑ i ∈ Finset.Icc 1 k, G j (n - i) :=
      Finset.sum_congr rfl fun j hj ↦ isGenFibSeq_iff.mp (hG j hj) n hn
    _ = ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ s, G j (n - i) := Finset.sum_comm

/-- Index shifting preserves `k`-order Fibonacci sequences. -/
theorem IsGenFibSeq.shift {R : Type*} [CommSemiring R] {k : ℕ} {F : ℕ → R}
    (hF : IsGenFibSeq k F) (d : ℕ) : IsGenFibSeq k (fun n ↦ F (n + d)) := by
  rw [isGenFibSeq_iff_add] at hF ⊢
  intro m
  calc
    F (m + k + d) = F ((m + d) + k) := congrArg F (by lia)
    _ = ∑ j ∈ Finset.range k, F ((m + d) + j) := hF (m + d)
    _ = ∑ j ∈ Finset.range k, F (m + j + d) :=
      Finset.sum_congr rfl fun j _ ↦ congrArg F (by lia)

/-- Ring homomorphisms push forward `k`-order Fibonacci sequences. -/
theorem IsGenFibSeq.map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {k : ℕ} {F : ℕ → R} (hF : IsGenFibSeq k F) : IsGenFibSeq k (fun n ↦ f (F n)) := by
  rw [isGenFibSeq_iff] at hF ⊢
  intro n hn; simp only [hF n hn, map_sum]

/-- Integer casting pushes forward integer `k`-order Fibonacci sequences to any commutative ring. -/
theorem IsGenFibSeq.intCast {R : Type*} [CommRing R] {k : ℕ} {F : ℕ → ℤ}
    (hF : IsGenFibSeq k F) : IsGenFibSeq k (fun n ↦ (F n : R)) :=
  hF.map (Int.castRingHom R)

/-- Two `k`-order Fibonacci sequences with the same first `k` terms are equal. -/
theorem eq_of_isGenFibSeq_of_eq_on_lt {R : Type*} [CommSemiring R] {k : ℕ} {F G : ℕ → R}
    (hF : IsGenFibSeq k F) (hG : IsGenFibSeq k G) (h : ∀ j < k, F j = G j) : F = G := by
  rw [(genFibRec R k).eq_iff_eqOn_range_order F G
    (isGenFibSeq_iff_isSolution.mp hF) (isGenFibSeq_iff_isSolution.mp hG)]
  intro j hj; exact h j (Finset.mem_range.mp hj)

/-- The solution space of `k`-order Fibonacci sequences over a nontrivial commutative ring
satisfying the strong rank condition has rank `k`. -/
theorem genFibRec_solSpace_rank (R : Type*) [CommRing R] [StrongRankCondition R] (k : ℕ) :
    Module.rank R (genFibRec R k).solSpace = k :=
  (genFibRec R k).solSpace_rank

/-- The vector space of `k`-order Fibonacci sequences over $\mathbb{C}$ has dimension `k`. -/
theorem genFibRec_complex_solSpace_rank (k : ℕ) :
    Module.rank ℂ (genFibRec ℂ k).solSpace = k :=
  (genFibRec ℂ k).solSpace_rank

/-! ### Standard basis sequences $B_n(k, j)$ and named sequences $S_n(k)$, $T_n(k)$ -/

/-- The standard basis `k`-order Fibonacci sequence $B_n(k, j)$ over $\mathbb{Z}$, determined by
initial values $B_j(k, j) = 1$ (when $j < k$) and $B_i(k, j) = 0$ for $0 \le i < k$, $i \ne j$. -/
noncomputable def basisSeq (k j n : ℕ) : ℤ :=
  (genFibRec ℤ k).mkSol (fun i : Fin k ↦ if (i : ℕ) = j then 1 else 0) n

/-- Unfolding equation for `basisSeq`. -/
theorem basisSeq_def (k j n : ℕ) :
    basisSeq k j n = (genFibRec ℤ k).mkSol (fun i : Fin k ↦ if (i : ℕ) = j then 1 else 0) n := by
  rfl

/-- For every `k` and `j`, `basisSeq k j` is a `k`-order Fibonacci sequence. -/
theorem isGenFibSeq_basisSeq (k j : ℕ) : IsGenFibSeq k (basisSeq k j) :=
  isGenFibSeq_iff_isSolution.mpr ((genFibRec ℤ k).is_sol_mkSol _)

/-- Initial values of `basisSeq k j` for indices `n < k`. -/
@[simp, grind =]
theorem basisSeq_of_lt {k j n : ℕ} (hn : n < k) :
    basisSeq k j n = if n = j then 1 else 0 := by
  simpa [basisSeq] using (genFibRec ℤ k).mkSol_eq_init
    (fun i : Fin k ↦ if (i : ℕ) = j then (1 : ℤ) else 0) ⟨n, hn⟩

/-- For `j < k`, the `j`-th term of `basisSeq k j` is `1`. -/
theorem basisSeq_self {k j : ℕ} (hj : j < k) : basisSeq k j j = 1 := by simp [hj]

/-- For `n < k` with `n ≠ j`, the `n`-th term of `basisSeq k j` is `0`. -/
theorem basisSeq_eq_zero_of_lt_of_ne {k j n : ℕ} (hn : n < k) (hne : n ≠ j) :
    basisSeq k j n = 0 := by simp [hn, hne]

/-- Defining `k`-step recurrence for `basisSeq k j` when `k ≤ n`. -/
theorem basisSeq_rec {k j n : ℕ} (hn : k ≤ n) :
    basisSeq k j n = ∑ i ∈ Finset.Icc 1 k, basisSeq k j (n - i) :=
  isGenFibSeq_iff.mp (isGenFibSeq_basisSeq k j) n hn

/-- For `j < k`, the `k`-th term of `basisSeq k j` equals `1`. -/
theorem basisSeq_at_k {k j : ℕ} (hj : j < k) : basisSeq k j k = 1 := by
  have h := (isGenFibSeq_iff_add.mp (isGenFibSeq_basisSeq k j)) 0
  rw [Nat.zero_add] at h; rw [h]
  have hcongr : ∑ m ∈ Finset.range k, basisSeq k j (0 + m) =
      ∑ m ∈ Finset.range k, (if m = j then (1 : ℤ) else 0) :=
    Finset.sum_congr rfl fun m hm ↦ by rw [Nat.zero_add, basisSeq_of_lt (Finset.mem_range.mp hm)]
  rw [hcongr]; simp [Finset.mem_range.mpr hj]

/-- Every term of `basisSeq k j` is nonnegative. -/
theorem basisSeq_nonneg (k j n : ℕ) : 0 ≤ basisSeq k j n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < k
    · rw [basisSeq_of_lt hn]; split_ifs <;> lia
    · rw [basisSeq_rec (Nat.le_of_not_lt hn)]
      refine Finset.sum_nonneg fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi; exact ih (n - i) (by lia)

/-- For `j < k` and `k ≤ n`, `basisSeq k j n` is at least `1`. -/
theorem one_le_basisSeq_of_ge {k j n : ℕ} (hj : j < k) (hn : k ≤ n) :
    1 ≤ basisSeq k j n := by
  induction n, hn using Nat.le_induction with
  | base => rw [basisSeq_at_k hj]
  | succ m hm ih =>
    rw [basisSeq_rec (by lia : k ≤ m + 1)]
    have hmem : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, by lia⟩
    have hle : basisSeq k j (m + 1 - 1) ≤ ∑ i ∈ Finset.Icc 1 k, basisSeq k j (m + 1 - i) :=
      Finset.single_le_sum (fun i _ ↦ basisSeq_nonneg k j (m + 1 - i)) hmem
    simpa using le_trans ih hle

/-- For `j < k` and `k ≤ n`, `basisSeq k j n` is strictly positive. -/
theorem basisSeq_pos_of_ge {k j n : ℕ} (hj : j < k) (hn : k ≤ n) : 0 < basisSeq k j n :=
  lt_of_lt_of_le zero_lt_one (one_le_basisSeq_of_ge hj hn)

/-- For `j < k` and `k ≤ n`, `basisSeq k j n` is nonzero. -/
theorem basisSeq_ne_zero_of_ge {k j n : ℕ} (hj : j < k) (hn : k ≤ n) : basisSeq k j n ≠ 0 :=
  (basisSeq_pos_of_ge hj hn).ne'

/-- The `k`-order Fibonacci sequence $S_n(k)$ over $\mathbb{Z}$ with initial values
$(1, 1, \dots, 1)$. -/
noncomputable def onesSeq (k n : ℕ) : ℤ :=
  (genFibRec ℤ k).mkSol (fun _ : Fin k ↦ 1) n

/-- Unfolding equation for `onesSeq`. -/
theorem onesSeq_def (k n : ℕ) : onesSeq k n = (genFibRec ℤ k).mkSol (fun _ : Fin k ↦ 1) n := by
  rfl

/-- For every `k`, `onesSeq k` is a `k`-order Fibonacci sequence. -/
theorem isGenFibSeq_onesSeq (k : ℕ) : IsGenFibSeq k (onesSeq k) :=
  isGenFibSeq_iff_isSolution.mpr ((genFibRec ℤ k).is_sol_mkSol _)

/-- Initial values of `onesSeq k` for `n < k`. -/
@[simp, grind =]
theorem onesSeq_of_lt {k n : ℕ} (hn : n < k) : onesSeq k n = 1 := by
  simpa [onesSeq] using (genFibRec ℤ k).mkSol_eq_init (fun _ : Fin k ↦ (1 : ℤ)) ⟨n, hn⟩

/-- Defining `k`-step recurrence for `onesSeq k` when `k ≤ n`. -/
theorem onesSeq_rec {k n : ℕ} (hn : k ≤ n) :
    onesSeq k n = ∑ i ∈ Finset.Icc 1 k, onesSeq k (n - i) :=
  isGenFibSeq_iff.mp (isGenFibSeq_onesSeq k) n hn

/-- The `k`-th term of `onesSeq k` equals `k`. -/
theorem onesSeq_at_k (k : ℕ) : onesSeq k k = k := by
  have h := (isGenFibSeq_iff_add.mp (isGenFibSeq_onesSeq k)) 0
  rw [Nat.zero_add] at h; rw [h]
  have hcongr : ∑ m ∈ Finset.range k, onesSeq k (0 + m) = ∑ _m ∈ Finset.range k, (1 : ℤ) :=
    Finset.sum_congr rfl fun m hm ↦ by rw [Nat.zero_add, onesSeq_of_lt (Finset.mem_range.mp hm)]
  rw [hcongr]; simp

/-- The `k`-order Fibonacci sequence $T_n(k)$ over $\mathbb{Z}$ with initial values
$(0, 1, 1, \dots, 1)$. -/
noncomputable def tSeq (k n : ℕ) : ℤ :=
  (genFibRec ℤ k).mkSol (fun i : Fin k ↦ if (i : ℕ) = 0 then 0 else 1) n

/-- Unfolding equation for `tSeq`. -/
theorem tSeq_def (k n : ℕ) :
    tSeq k n = (genFibRec ℤ k).mkSol (fun i : Fin k ↦ if (i : ℕ) = 0 then 0 else 1) n := by
  rfl

/-- For every `k`, `tSeq k` is a `k`-order Fibonacci sequence. -/
theorem isGenFibSeq_tSeq (k : ℕ) : IsGenFibSeq k (tSeq k) :=
  isGenFibSeq_iff_isSolution.mpr ((genFibRec ℤ k).is_sol_mkSol _)

/-- Initial values of `tSeq k` for `n < k`. -/
@[simp, grind =]
theorem tSeq_of_lt {k n : ℕ} (hn : n < k) : tSeq k n = if n = 0 then 0 else 1 := by
  simpa [tSeq] using (genFibRec ℤ k).mkSol_eq_init
    (fun i : Fin k ↦ if (i : ℕ) = 0 then (0 : ℤ) else 1) ⟨n, hn⟩

/-- Defining `k`-step recurrence for `tSeq k` when `k ≤ n`. -/
theorem tSeq_rec {k n : ℕ} (hn : k ≤ n) :
    tSeq k n = ∑ i ∈ Finset.Icc 1 k, tSeq k (n - i) :=
  isGenFibSeq_iff.mp (isGenFibSeq_tSeq k) n hn

/-- The initial term `tSeq k 0` is `0` for every `k`. -/
@[simp, grind =]
theorem tSeq_zero (k : ℕ) : tSeq k 0 = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [tSeq_rec (le_rfl : 0 ≤ 0)]; simp
  · simp [hk]

/-- For `0 < n < k`, `tSeq k n = 1`. -/
theorem tSeq_of_pos_of_lt {k n : ℕ} (hn0 : 0 < n) (hn : n < k) : tSeq k n = 1 := by
  rw [tSeq_of_lt hn]; split_ifs <;> [lia; rfl]

/-! ### Basis expansion of any `k`-order Fibonacci sequence -/

/-- Every `k`-order Fibonacci sequence `F` over a commutative ring `R` expands uniquely in the
standard basis sequences `basisSeq k j` as $F_n = \sum_{j=0}^{k-1} F_j B_n(k, j)$ (valid for
all $k \in \mathbb{N}$, generalizing $k \ge 2$). -/
theorem genFibSeq_eq_sum_basisSeq {R : Type*} [CommRing R] {k : ℕ} {F : ℕ → R}
    (hF : IsGenFibSeq k F) (n : ℕ) :
    F n = ∑ j ∈ Finset.range k, F j * (basisSeq k j n : R) := by
  have hRHS : IsGenFibSeq k (fun m ↦ ∑ j ∈ Finset.range k, F j * (basisSeq k j m : R)) :=
    IsGenFibSeq.sum (Finset.range k) (fun j m ↦ F j * (basisSeq k j m : R))
      fun j _ ↦ ((isGenFibSeq_basisSeq k j).intCast).smul (F j)
  refine congrFun (eq_of_isGenFibSeq_of_eq_on_lt hF hRHS fun m hm ↦ ?_) n
  have hsum : ∑ j ∈ Finset.range k, F j * (basisSeq k j m : R) =
      ∑ j ∈ Finset.range k, if m = j then F j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [basisSeq_of_lt hm]; split_ifs <;> simp
  rw [hsum]; simp [Finset.mem_range.mpr hm]

/-- Integer specialization of the basis expansion $F_n = \sum_{j=0}^{k-1} F_j B_n(k, j)$. -/
theorem genFibSeq_int_eq_sum_basisSeq {k : ℕ} {F : ℕ → ℤ} (hF : IsGenFibSeq k F) (n : ℕ) :
    F n = ∑ j ∈ Finset.range k, F j * basisSeq k j n := by
  simpa using genFibSeq_eq_sum_basisSeq hF n

/-- Complex specialization of the basis expansion $F_n = \sum_{j=0}^{k-1} F_j B_n(k, j)$. -/
theorem genFibSeq_complex_eq_sum_basisSeq {k : ℕ} {F : ℕ → ℂ} (hF : IsGenFibSeq k F) (n : ℕ) :
    F n = ∑ j ∈ Finset.range k, F j * (basisSeq k j n : ℂ) :=
  genFibSeq_eq_sum_basisSeq hF n

/-! ### Binary digit sum $s_2(n)$, extended 2-adic valuation $v_2(z)$, and valuation identities -/

/-- Binary digit sum $s_2(n)$, defined as the sum of the base-`2` digits of `n`. -/
def binaryDigitSum (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- Unfolding equation for `binaryDigitSum`. -/
theorem binaryDigitSum_def (n : ℕ) : binaryDigitSum n = (Nat.digits 2 n).sum := by rfl

/-- The binary digit sum of `0` is `0`. -/
@[simp, grind =]
theorem binaryDigitSum_zero : binaryDigitSum 0 = 0 := by simp [binaryDigitSum]

/-- The binary digit sum of `1` is `1`. -/
@[simp, grind =]
theorem binaryDigitSum_one : binaryDigitSum 1 = 1 := by simp [binaryDigitSum]

/-- The binary digit sum of `n` never exceeds `n`. -/
theorem binaryDigitSum_le (n : ℕ) : binaryDigitSum n ≤ n := Nat.digit_sum_le 2 n

/-- Doubling a natural number preserves its binary digit sum. -/
@[simp]
theorem binaryDigitSum_two_mul (n : ℕ) : binaryDigitSum (2 * n) = binaryDigitSum n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [binaryDigitSum, Nat.digits_def' (by decide : 1 < 2) (by lia : 0 < 2 * n)]
    have hmod : 2 * n % 2 = 0 := by lia
    have hdiv : 2 * n / 2 = n := by lia
    rw [hmod, hdiv, List.sum_cons, Nat.zero_add, ← binaryDigitSum]

/-- Adding `1` to `2 * n` increments its binary digit sum by `1`. -/
@[simp]
theorem binaryDigitSum_two_mul_add_one (n : ℕ) :
    binaryDigitSum (2 * n + 1) = binaryDigitSum n + 1 := by
  rw [binaryDigitSum, Nat.digits_def' (by decide : 1 < 2) (by lia : 0 < 2 * n + 1)]
  have hmod : (2 * n + 1) % 2 = 1 := by lia
  have hdiv : (2 * n + 1) / 2 = n := by lia
  rw [hmod, hdiv, List.sum_cons, ← binaryDigitSum, Nat.add_comm]

/-- Multiplying by `2 ^ k` preserves the binary digit sum. -/
@[simp]
theorem binaryDigitSum_two_pow_mul (k n : ℕ) :
    binaryDigitSum (2 ^ k * n) = binaryDigitSum n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
    rw [hmul, binaryDigitSum_two_mul, ih]

/-- Every power of `2` has binary digit sum `1`. -/
@[simp]
theorem binaryDigitSum_two_pow (k : ℕ) : binaryDigitSum (2 ^ k) = 1 := by
  simpa using binaryDigitSum_two_pow_mul k 1

private theorem binaryDigitSum_two_pow_mul_add {k q m : ℕ} (hm : m < 2 ^ k) :
    binaryDigitSum (2 ^ k * q + m) = binaryDigitSum q + binaryDigitSum m := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by simp only [Nat.pow_zero] at hm; lia
    subst hm0; simp
  | succ k ih =>
    obtain ⟨d, rfl | rfl⟩ := Nat.even_or_odd' m
    · have hlt : d < 2 ^ k := by rw [Nat.pow_succ] at hm; lia
      have hexp : 2 ^ (k + 1) * q + 2 * d = 2 * (2 ^ k * q + d) := by rw [Nat.pow_succ]; ring
      rw [hexp, binaryDigitSum_two_mul, ih hlt, binaryDigitSum_two_mul]
    · have hlt : d < 2 ^ k := by rw [Nat.pow_succ] at hm; lia
      have hexp : 2 ^ (k + 1) * q + (2 * d + 1) = 2 * (2 ^ k * q + d) + 1 := by
        rw [Nat.pow_succ]; ring
      rw [hexp, binaryDigitSum_two_mul_add_one, ih hlt, binaryDigitSum_two_mul_add_one,
        Nat.add_assoc]

private theorem sum_two_pow_lt_of_strictAnti {i M : ℕ} {g : Fin i → ℕ}
    (hg : StrictAnti g) (hM : ∀ r, g r < M) :
    ∑ r : Fin i, 2 ^ g r < 2 ^ M := by
  induction i generalizing M with
  | zero => simp
  | succ i ih =>
    rw [Fin.sum_univ_succ]
    have hg' : StrictAnti (fun r : Fin i ↦ g r.succ) :=
      fun a b hab ↦ hg (Fin.succ_lt_succ_iff.mpr hab)
    have hlt : ∑ r : Fin i, 2 ^ g r.succ < 2 ^ g 0 := ih hg' fun r ↦ hg (Fin.succ_pos r)
    have hle : 2 ^ (g 0 + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide : 0 < 2) (hM 0)
    have hpow : 2 ^ (g 0 + 1) = 2 ^ g 0 + 2 ^ g 0 := by ring
    lia

/-- For any strictly decreasing sequence of exponents $n_1 > n_2 > \dots > n_i \ge 0$, the
binary digit sum of $\sum_{r=1}^i 2^{n_r}$ equals `i` (holding for `i = 0` as well). -/
theorem binaryDigitSum_sum_two_pow_strictAnti {i : ℕ} {f : Fin i → ℕ} (hf : StrictAnti f) :
    binaryDigitSum (∑ r : Fin i, 2 ^ f r) = i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Fin.sum_univ_succ]
    have hf' : StrictAnti (fun r : Fin i ↦ f r.succ) :=
      fun a b hab ↦ hf (Fin.succ_lt_succ_iff.mpr hab)
    have hlt : ∑ r : Fin i, 2 ^ f r.succ < 2 ^ f 0 :=
      sum_two_pow_lt_of_strictAnti hf' fun r ↦ hf (Fin.succ_pos r)
    have hrew : 2 ^ f 0 + ∑ r : Fin i, 2 ^ f r.succ =
        2 ^ f 0 * 1 + ∑ r : Fin i, 2 ^ f r.succ := by ring
    rw [hrew, binaryDigitSum_two_pow_mul_add hlt, binaryDigitSum_one, ih hf', Nat.add_comm]

/-- Extended 2-adic valuation $v_2(z) \in \mathbb{N}_\infty$ of an integer $z$, equal to `⊤` at
$z = 0$ and to the largest $m \in \mathbb{N}$ with $2^m \mid z$ when $z \ne 0$. -/
noncomputable def twoAdicValInt (z : ℤ) : ℕ∞ :=
  emultiplicity (2 : ℤ) z

/-- Unfolding equation for `twoAdicValInt`. -/
theorem twoAdicValInt_def (z : ℤ) : twoAdicValInt z = emultiplicity (2 : ℤ) z := by rfl

/-- The extended 2-adic valuation of `0` is `⊤`. -/
@[simp, grind =]
theorem twoAdicValInt_zero : twoAdicValInt 0 = ⊤ := by simp [twoAdicValInt]

/-- An integer has extended 2-adic valuation `⊤` if and only if it is `0`. -/
@[simp]
theorem twoAdicValInt_eq_top_iff {z : ℤ} : twoAdicValInt z = ⊤ ↔ z = 0 := by
  rw [twoAdicValInt, emultiplicity_eq_top, Int.finiteMultiplicity_iff]; simp

/-- An integer has finite extended 2-adic valuation if and only if it is nonzero. -/
theorem twoAdicValInt_ne_top_iff {z : ℤ} : twoAdicValInt z ≠ ⊤ ↔ z ≠ 0 :=
  not_congr twoAdicValInt_eq_top_iff

/-- The extended 2-adic valuation of `1` is `0`. -/
@[simp, grind =]
theorem twoAdicValInt_one : twoAdicValInt 1 = 0 :=
  emultiplicity_of_one_right Int.prime_two.not_isUnit

/-- Negation preserves the extended 2-adic valuation. -/
@[simp, grind =]
theorem twoAdicValInt_neg (z : ℤ) : twoAdicValInt (-z) = twoAdicValInt z :=
  emultiplicity_neg (2 : ℤ) z

/-- Reversing a difference preserves the extended 2-adic valuation. -/
theorem twoAdicValInt_sub_comm (a b : ℤ) : twoAdicValInt (a - b) = twoAdicValInt (b - a) := by
  rw [← twoAdicValInt_neg, neg_sub]

/-- Multiplication turns into addition under `twoAdicValInt`. -/
theorem twoAdicValInt_mul (a b : ℤ) :
    twoAdicValInt (a * b) = twoAdicValInt a + twoAdicValInt b :=
  emultiplicity_mul Int.prime_two

/-- Exponentiation scales `twoAdicValInt` by the exponent. -/
@[simp, grind =]
theorem twoAdicValInt_pow (a : ℤ) (m : ℕ) :
    twoAdicValInt (a ^ m) = m * twoAdicValInt a :=
  emultiplicity_pow Int.prime_two

/-- The extended 2-adic valuation of `2 ^ m` is `m`. -/
@[grind =]
theorem twoAdicValInt_two_pow (m : ℕ) : twoAdicValInt ((2 : ℤ) ^ m) = m :=
  emultiplicity_pow_self_of_prime Int.prime_two m

/-- The extended 2-adic valuation of `2` is `1`. -/
@[simp, grind =]
theorem twoAdicValInt_two : twoAdicValInt 2 = 1 := by simpa using twoAdicValInt_two_pow 1

/-- Multiplying by `2 ^ m` shifts `twoAdicValInt` by `m`. -/
theorem twoAdicValInt_two_pow_mul (m : ℕ) (z : ℤ) :
    twoAdicValInt ((2 : ℤ) ^ m * z) = m + twoAdicValInt z := by
  rw [twoAdicValInt_mul, twoAdicValInt_two_pow]

/-- An integer has extended 2-adic valuation `0` if and only if it is odd (`¬ 2 ∣ z`). -/
theorem twoAdicValInt_eq_zero_iff {z : ℤ} : twoAdicValInt z = 0 ↔ ¬(2 : ℤ) ∣ z :=
  emultiplicity_eq_zero

/-- Divisibility characterization of lower bounds on `twoAdicValInt`. -/
theorem le_twoAdicValInt_iff_dvd {m : ℕ} {z : ℤ} :
    (m : ℕ∞) ≤ twoAdicValInt z ↔ (2 : ℤ) ^ m ∣ z :=
  pow_dvd_iff_le_emultiplicity.symm

/-- Exact finite-valuation characterization of `twoAdicValInt`. -/
theorem twoAdicValInt_eq_natCast_iff {m : ℕ} {z : ℤ} :
    twoAdicValInt z = m ↔ (2 : ℤ) ^ m ∣ z ∧ ¬(2 : ℤ) ^ (m + 1) ∣ z :=
  emultiplicity_eq_coe

/-- For a nonzero integer `z`, `twoAdicValInt z` coincides with `padicValInt 2 z`. -/
theorem twoAdicValInt_eq_padicValInt_of_ne_zero {z : ℤ} (hz : z ≠ 0) :
    twoAdicValInt z = (padicValInt 2 z : ℕ∞) := by
  have hfin : FiniteMultiplicity (2 : ℤ) z := Int.finiteMultiplicity_iff.mpr ⟨by decide, hz⟩
  rw [twoAdicValInt, hfin.emultiplicity_eq_multiplicity, padicValInt.of_ne_one_ne_zero]
  rfl

/-- For a nonzero natural number `n`, `twoAdicValInt n` coincides with `padicValNat 2 n`. -/
theorem twoAdicValInt_natCast_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    twoAdicValInt (n : ℤ) = (padicValNat 2 n : ℕ∞) := by
  rw [twoAdicValInt_eq_padicValInt_of_ne_zero (Nat.cast_ne_zero.mpr hn), padicValInt.of_nat,
    Nat.padicValNat_def]

/-- For a positive natural number `n`, `twoAdicValInt n` coincides with `padicValNat 2 n`. -/
theorem twoAdicValInt_natCast_of_pos {n : ℕ} (hn : 0 < n) :
    twoAdicValInt (n : ℤ) = (padicValNat 2 n : ℕ∞) :=
  twoAdicValInt_natCast_of_ne_zero hn.ne'

/-- Ultrametric inequality for `twoAdicValInt` under addition. -/
theorem min_le_twoAdicValInt_add (a b : ℤ) :
    min (twoAdicValInt a) (twoAdicValInt b) ≤ twoAdicValInt (a + b) :=
  min_le_emultiplicity_add

/-- Ultrametric inequality for `twoAdicValInt` under subtraction. -/
theorem min_le_twoAdicValInt_sub (a b : ℤ) :
    min (twoAdicValInt a) (twoAdicValInt b) ≤ twoAdicValInt (a - b) := by
  simpa [sub_eq_add_neg] using min_le_twoAdicValInt_add a (-b)

/-- Strict ultrametric equality on the left for addition. -/
theorem twoAdicValInt_add_eq_left_of_lt {a b : ℤ} (h : twoAdicValInt a < twoAdicValInt b) :
    twoAdicValInt (a + b) = twoAdicValInt a := by
  rw [add_comm]; exact emultiplicity_add_of_gt h

/-- Strict ultrametric equality on the right for addition. -/
theorem twoAdicValInt_add_eq_right_of_lt {a b : ℤ} (h : twoAdicValInt b < twoAdicValInt a) :
    twoAdicValInt (a + b) = twoAdicValInt b :=
  emultiplicity_add_of_gt h

/-- Strict ultrametric equality on the left for subtraction. -/
theorem twoAdicValInt_sub_eq_left_of_lt {a b : ℤ} (h : twoAdicValInt a < twoAdicValInt b) :
    twoAdicValInt (a - b) = twoAdicValInt a := by
  rw [sub_eq_add_neg]; exact twoAdicValInt_add_eq_left_of_lt (by simpa using h)

/-- Strict ultrametric equality on the right for subtraction. -/
theorem twoAdicValInt_sub_eq_right_of_lt {a b : ℤ} (h : twoAdicValInt b < twoAdicValInt a) :
    twoAdicValInt (a - b) = twoAdicValInt b :=
  emultiplicity_sub_of_gt h

/-- Ultrametric minimum formula when two integers have distinct 2-adic valuations. -/
theorem twoAdicValInt_add_eq_min {a b : ℤ} (h : twoAdicValInt a ≠ twoAdicValInt b) :
    twoAdicValInt (a + b) = min (twoAdicValInt a) (twoAdicValInt b) :=
  emultiplicity_add_eq_min h

/-- Legendre's identity for base `2`: $v_2(n!) = n - s_2(n)$ in $\mathbb{N}$. -/
theorem padicValNat_two_factorial (n : ℕ) :
    padicValNat 2 n.factorial = n - binaryDigitSum n := by
  simpa [Nat.padicValNat_def, binaryDigitSum] using
    Nat.prime_two.sub_one_mul_multiplicity_factorial (n := n)

/-- Legendre's identity for base `2` in $\mathbb{Z}$: $v_2(n!) = n - s_2(n)$. -/
theorem padicValNat_two_factorial_int (n : ℕ) :
    (padicValNat 2 n.factorial : ℤ) = (n : ℤ) - binaryDigitSum n := by
  rw [padicValNat_two_factorial, Nat.cast_sub (binaryDigitSum_le n)]

/-- Kummer's identity for base `2` in $\mathbb{N}$: for $n \le m$,
$v_2\binom{m}{n} = s_2(n) + s_2(m - n) - s_2(m)$. -/
theorem padicValNat_two_choose {m n : ℕ} (hnm : n ≤ m) :
    padicValNat 2 (m.choose n) =
      binaryDigitSum n + binaryDigitSum (m - n) - binaryDigitSum m := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [Nat.padicValNat_def, binaryDigitSum] using
    sub_one_mul_multiplicity_choose_eq_sub_sum_digits (p := 2) hnm

/-- Kummer's identity for base `2` in $\mathbb{Z}$: for $n \le m$,
$v_2\binom{m}{n} = s_2(n) + s_2(m - n) - s_2(m)$. -/
theorem padicValNat_two_choose_int {m n : ℕ} (hnm : n ≤ m) :
    (padicValNat 2 (m.choose n) : ℤ) =
      (binaryDigitSum n : ℤ) + binaryDigitSum (m - n) - binaryDigitSum m := by
  have hmul : m.choose n * n.factorial * (m - n).factorial = m.factorial :=
    Nat.choose_mul_factorial_mul_factorial hnm
  have hc : m.choose n ≠ 0 := (Nat.choose_pos hnm).ne'
  have hnf : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hmnf : (m - n).factorial ≠ 0 := Nat.factorial_ne_zero (m - n)
  have hv : padicValNat 2 m.factorial =
      padicValNat 2 (m.choose n) + padicValNat 2 n.factorial +
        padicValNat 2 (m - n).factorial := by
    rw [← hmul]; simp only [Nat.padicValNat_def]
    have hfin1 : FiniteMultiplicity 2 (m.choose n * n.factorial * (m - n).factorial) :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero (by positivity)⟩
    have hfin2 : FiniteMultiplicity 2 (m.choose n * n.factorial) :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, Nat.pos_of_ne_zero (mul_ne_zero hc hnf)⟩
    rw [multiplicity_mul Nat.prime_two.prime hfin1, multiplicity_mul Nat.prime_two.prime hfin2]
  have hvz : (padicValNat 2 m.factorial : ℤ) =
      (padicValNat 2 (m.choose n) : ℤ) + padicValNat 2 n.factorial +
        padicValNat 2 (m - n).factorial := by exact_mod_cast hv
  rw [padicValNat_two_factorial_int m, padicValNat_two_factorial_int n,
    padicValNat_two_factorial_int (m - n), Nat.cast_sub hnm] at hvz
  linarith

private theorem binaryDigitSum_two_pow_sub_one (v : ℕ) : binaryDigitSum (2 ^ v - 1) = v := by
  induction v with
  | zero => simp
  | succ v ih =>
    have hpos : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    have hrew : 2 ^ (v + 1) - 1 = 2 * (2 ^ v - 1) + 1 := by rw [Nat.pow_succ]; lia
    rw [hrew, binaryDigitSum_two_mul_add_one, ih]

private theorem binaryDigitSum_complement {v x : ℕ} (hx : x < 2 ^ v) :
    binaryDigitSum (2 ^ v - 1 - x) + binaryDigitSum x = v := by
  induction v generalizing x with
  | zero =>
    have hx0 : x = 0 := by simp only [Nat.pow_zero] at hx; lia
    subst hx0; simp
  | succ v ih =>
    have hpos : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    obtain ⟨d, rfl | rfl⟩ := Nat.even_or_odd' x
    · have hlt : d < 2 ^ v := by rw [Nat.pow_succ] at hx; lia
      have hsub : 2 ^ (v + 1) - 1 - 2 * d = 2 * (2 ^ v - 1 - d) + 1 := by rw [Nat.pow_succ]; lia
      rw [hsub, binaryDigitSum_two_mul_add_one, binaryDigitSum_two_mul]
      have := ih hlt; lia
    · have hlt : d < 2 ^ v := by rw [Nat.pow_succ] at hx; lia
      have hsub : 2 ^ (v + 1) - 1 - (2 * d + 1) = 2 * (2 ^ v - 1 - d) := by
        rw [Nat.pow_succ]; lia
      rw [hsub, binaryDigitSum_two_mul, binaryDigitSum_two_mul_add_one]
      have := ih hlt; lia

private theorem odd_divMaxPow_two {m : ℕ} (hm : m ≠ 0) : m.divMaxPow 2 % 2 = 1 := by
  have hndvd : ¬2 ∣ m.divMaxPow 2 := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hm
  rcases Nat.mod_two_eq_zero_or_one (m.divMaxPow 2) with h | h
  · exact False.elim (hndvd (Nat.dvd_of_mod_eq_zero h))
  · exact h

private theorem exists_two_pow_padicValNat_mul_odd {m : ℕ} (hm : m ≠ 0) :
    ∃ q, m = 2 ^ padicValNat 2 m * (2 * q + 1) ∧ binaryDigitSum m = binaryDigitSum q + 1 := by
  let v := padicValNat 2 m
  let u := m.divMaxPow 2
  let q := u / 2
  have hmu : u * 2 ^ v = m := Nat.divMaxPow_mul_pow_padicValNat 2 m
  have hu_mod : u % 2 = 1 := odd_divMaxPow_two hm
  have hu_eq : u = 2 * q + 1 := by lia
  have hm_eq : m = 2 ^ v * (2 * q + 1) := by rw [← hmu, Nat.mul_comm, hu_eq]
  refine ⟨q, hm_eq, ?_⟩
  rw [hm_eq, binaryDigitSum_two_pow_mul, binaryDigitSum_two_mul_add_one]

/-- For $n > 0$, the binary digit sum of $n - 1$ satisfies $s_2(n - 1) = s_2(n) + v_2(n) - 1$. -/
theorem binaryDigitSum_sub_one {n : ℕ} (hn : 0 < n) :
    (binaryDigitSum (n - 1) : ℤ) = (binaryDigitSum n : ℤ) + padicValNat 2 n - 1 := by
  obtain ⟨q, hn_eq, hs_n⟩ := exists_two_pow_padicValNat_mul_odd hn.ne'
  set v := padicValNat 2 n
  have hpos : 1 ≤ 2 ^ v := Nat.one_le_two_pow
  have hn1_eq : n - 1 = 2 ^ (v + 1) * q + (2 ^ v - 1) := by rw [hn_eq, Nat.pow_succ]; lia
  have hlt : 2 ^ v - 1 < 2 ^ (v + 1) := by rw [Nat.pow_succ]; lia
  rw [hn1_eq, binaryDigitSum_two_pow_mul_add hlt, binaryDigitSum_two_pow_sub_one, hs_n]
  push_cast; ring

/-- If $1 \le n < 2^{v_2(m)}$, then $s_2(m - n) = s_2(m) + v_2(m) - s_2(n) - v_2(n)$. -/
theorem binaryDigitSum_sub_of_lt_two_pow_padicValNat {m n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n < 2 ^ padicValNat 2 m) :
    (binaryDigitSum (m - n) : ℤ) =
      (binaryDigitSum m : ℤ) + padicValNat 2 m - binaryDigitSum n - padicValNat 2 n := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hv0 : padicValNat 2 0 = 0 := by simp [Nat.padicValNat_def]
    rw [hv0] at hn2; lia
  obtain ⟨q, hm_eq, hs_m⟩ := exists_two_pow_padicValNat_mul_odd hm0
  set v := padicValNat 2 m
  have hmn_eq : m - n = 2 ^ (v + 1) * q + (2 ^ v - n) := by rw [hm_eq, Nat.pow_succ]; lia
  have hlt : 2 ^ v - n < 2 ^ (v + 1) := by rw [Nat.pow_succ]; lia
  have hcomp : binaryDigitSum (2 ^ v - n) + binaryDigitSum (n - 1) = v := by
    rw [show 2 ^ v - n = 2 ^ v - 1 - (n - 1) from by lia]
    exact binaryDigitSum_complement (by lia : n - 1 < 2 ^ v)
  have hs_n1 := binaryDigitSum_sub_one (by lia : 0 < n)
  have hcomp_z : (binaryDigitSum (2 ^ v - n) : ℤ) + binaryDigitSum (n - 1) = v := by
    exact_mod_cast hcomp
  rw [hmn_eq, binaryDigitSum_two_pow_mul_add hlt, hs_m]; push_cast; linarith

/-- For $m < n$, the binary digit sum difference telescopes as
$s_2(n) - s_2(m) = n - m - \sum_{i=m+1}^n v_2(i)$. -/
theorem binaryDigitSum_sub_eq_sub_sum_padicValNat {m n : ℕ} (hmn : m < n) :
    (binaryDigitSum n : ℤ) - binaryDigitSum m =
      (n : ℤ) - m - ∑ i ∈ Finset.Icc (m + 1) n, (padicValNat 2 i : ℤ) := by
  have htel : ∑ k ∈ Finset.Ico m n, ((binaryDigitSum (k + 1) : ℤ) - binaryDigitSum k) =
      (binaryDigitSum n : ℤ) - binaryDigitSum m :=
    Finset.sum_Ico_sub (fun k ↦ (binaryDigitSum k : ℤ)) hmn.le
  have hstep : ∑ k ∈ Finset.Ico m n, ((binaryDigitSum (k + 1) : ℤ) - binaryDigitSum k) =
      ∑ k ∈ Finset.Ico m n, ((1 : ℤ) - padicValNat 2 (k + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := binaryDigitSum_sub_one (by lia : 0 < k + 1)
    rw [Nat.add_sub_cancel_right] at hk; linarith
  have hbij : ∑ k ∈ Finset.Ico m n, (padicValNat 2 (k + 1) : ℤ) =
      ∑ i ∈ Finset.Icc (m + 1) n, (padicValNat 2 i : ℤ) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; lia
    · intro _ _ _ _ _; lia
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_Ico.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro _ _; rfl
  rw [← htel, hstep, Finset.sum_sub_distrib, hbij]
  have hconst : ∑ _k ∈ Finset.Ico m n, (1 : ℤ) = (n : ℤ) - m := by
    simp [Nat.cast_sub hmn.le]
  rw [hconst]

/-! ### Auxiliary two-term recurrence and explicit alternating-sum formulas -/

/-- Auxiliary two-term recurrence for any `k`-order Fibonacci sequence over a commutative ring:
for $n \ge k + 1$, $F_n = 2 F_{n-1} - F_{n-k-1}$ (valid for all $k \in \mathbb{N}$). -/
theorem IsGenFibSeq.two_mul_sub {R : Type*} [CommRing R] {k : ℕ} {F : ℕ → R}
    (hF : IsGenFibSeq k F) {n : ℕ} (hn : k + 1 ≤ n) :
    F n = 2 * F (n - 1) - F (n - k - 1) := by
  let m := n - k - 1
  have hn_eq : n = m + 1 + k := by lia
  have hn1_eq : n - 1 = m + k := by lia
  have hnk_eq : n - k - 1 = m := rfl
  have hadd := isGenFibSeq_iff_add.mp hF
  have h1 : F (m + 1 + k) = ∑ j ∈ Finset.range k, F (m + 1 + j) := hadd (m + 1)
  have h2 : F (m + k) = ∑ j ∈ Finset.range k, F (m + j) := hadd m
  have hshift : F m + ∑ j ∈ Finset.range k, F (m + 1 + j) =
      ∑ j ∈ Finset.range (k + 1), F (m + j) := by
    rw [Finset.sum_range_succ' (fun j ↦ F (m + j)) k, Nat.add_zero, add_comm]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ congrArg F (by lia)
  have htop : ∑ j ∈ Finset.range (k + 1), F (m + j) =
      (∑ j ∈ Finset.range k, F (m + j)) + F (m + k) :=
    Finset.sum_range_succ (fun j ↦ F (m + j)) k
  rw [hnk_eq, hn1_eq, hn_eq]
  rw [← h1] at hshift; rw [← h2] at htop; rw [htop] at hshift
  calc
    F (m + 1 + k) = (F m + F (m + 1 + k)) - F m := by ring
    _ = (F (m + k) + F (m + k)) - F m := by rw [hshift]
    _ = 2 * F (m + k) - F m := by ring

/-- Iterated power-of-two expansion for any `k`-order Fibonacci sequence over a commutative ring:
for $n \ge m \ge k + 1$, $F_n = 2^{n-m+1} F_{m-1} - \sum_{i=m-k-1}^{n-k-1} 2^{n-k-1-i} F_i$. -/
theorem IsGenFibSeq.two_pow_mul_sub_sum {R : Type*} [CommRing R] {k : ℕ} {F : ℕ → R}
    (hF : IsGenFibSeq k F) {m n : ℕ} (hm : k + 1 ≤ m) (hmn : m ≤ n) :
    F n = 2 ^ (n - m + 1) * F (m - 1) -
      ∑ i ∈ Finset.Icc (m - k - 1) (n - k - 1), 2 ^ (n - k - 1 - i) * F i := by
  induction n, hmn using Nat.le_induction with
  | base =>
    simp only [Nat.sub_self, zero_add, pow_one, pow_zero, Finset.Icc_self, Finset.sum_singleton,
      one_mul]
    exact hF.two_mul_sub hm
  | succ n hmn ih =>
    rw [hF.two_mul_sub (by lia : k + 1 ≤ n + 1), show n + 1 - 1 = n from by lia, ih,
      show n + 1 - k - 1 = (n - k - 1) + 1 from by lia]
    have hpow_m : (2 : R) * (2 ^ (n - m + 1) * F (m - 1)) = 2 ^ (n + 1 - m + 1) * F (m - 1) := by
      rw [show n + 1 - m + 1 = (n - m + 1) + 1 from by lia, pow_succ]; ring
    have hsum_mul : (2 : R) * ∑ i ∈ Finset.Icc (m - k - 1) (n - k - 1),
        2 ^ (n - k - 1 - i) * F i =
        ∑ i ∈ Finset.Icc (m - k - 1) (n - k - 1), 2 ^ ((n - k - 1) + 1 - i) * F i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [show (n - k - 1) + 1 - i = (n - k - 1 - i) + 1 from by lia, pow_succ]; ring
    have hsum_succ : ∑ i ∈ Finset.Icc (m - k - 1) ((n - k - 1) + 1),
        (2 : R) ^ ((n - k - 1) + 1 - i) * F i =
        (∑ i ∈ Finset.Icc (m - k - 1) (n - k - 1), 2 ^ ((n - k - 1) + 1 - i) * F i) +
          F ((n - k - 1) + 1) := by
      rw [Finset.sum_Icc_succ_top (by lia : m - k - 1 ≤ (n - k - 1) + 1)]; simp
    calc
      2 * (2 ^ (n - m + 1) * F (m - 1) -
          ∑ i ∈ Finset.Icc (m - k - 1) (n - k - 1), 2 ^ (n - k - 1 - i) * F i) -
          F ((n - k - 1) + 1)
        = 2 * (2 ^ (n - m + 1) * F (m - 1)) -
            ((2 * ∑ i ∈ Finset.Icc (m - k - 1) (n - k - 1), 2 ^ (n - k - 1 - i) * F i) +
              F ((n - k - 1) + 1)) := by ring
      _ = 2 ^ (n + 1 - m + 1) * F (m - 1) -
            ∑ i ∈ Finset.Icc (m - k - 1) ((n - k - 1) + 1),
              2 ^ ((n - k - 1) + 1 - i) * F i := by rw [hpow_m, hsum_mul, hsum_succ]

private def altSum (k m : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 ((m + 1) / (k + 1)),
    (-1 : ℤ) ^ i * ((m - i * k).choose (i - 1) : ℤ) * 2 ^ (m + 1 - i * (k + 1))

private theorem altSum_of_lt {k m : ℕ} (hm : m < k) : altSum k m = 0 := by
  rw [altSum, Nat.div_eq_of_lt (by lia : m + 1 < k + 1)]; simp

private theorem altSum_of_div_eq_one {k m : ℕ} (hm1 : k ≤ m) (hm2 : m ≤ 2 * k) :
    altSum k m = -2 ^ (m - k) := by
  rw [altSum, Nat.div_eq_of_lt_le (by lia) (by lia : m + 1 < (1 + 1) * (k + 1)), Finset.Icc_self,
    Finset.sum_singleton, show m + 1 - 1 * (k + 1) = m - k from by lia]
  simp

private theorem altSum_of_div_eq_two {k m : ℕ} (hm1 : 2 * k + 1 ≤ m) (hm2 : m ≤ 3 * k + 1) :
    altSum k m = -2 ^ (m - k) + ((m : ℤ) - 2 * k) * 2 ^ (m - 2 * k - 1) := by
  have hc2 : ((m - 2 * k).choose 1 : ℤ) = (m : ℤ) - 2 * k := by
    rw [Nat.choose_one_right, Nat.cast_sub (by lia : 2 * k ≤ m), Nat.cast_mul, Nat.cast_ofNat]
  rw [altSum, Nat.div_eq_of_lt_le (by lia) (by lia : m + 1 < (2 + 1) * (k + 1)),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    show m + 1 - 1 * (k + 1) = m - k from by lia,
    show m + 1 - 2 * (k + 1) = m - 2 * k - 1 from by lia]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.add_sub_cancel_right, hc2]; norm_num

private theorem altSum_of_div_eq_three {k m : ℕ} (hm1 : 3 * k + 2 ≤ m) (hm2 : m ≤ 4 * k + 2) :
    altSum k m = -2 ^ (m - k) + ((m : ℤ) - 2 * k) * 2 ^ (m - 2 * k - 1) -
      ((m - 3 * k).choose 2 : ℤ) * 2 ^ (m - 3 * k - 2) := by
  have hc2 : ((m - 2 * k).choose 1 : ℤ) = (m : ℤ) - 2 * k := by
    rw [Nat.choose_one_right, Nat.cast_sub (by lia : 2 * k ≤ m), Nat.cast_mul, Nat.cast_ofNat]
  rw [altSum, Nat.div_eq_of_lt_le (by lia) (by lia : m + 1 < (3 + 1) * (k + 1)),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3), Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
    Finset.Icc_self, Finset.sum_singleton, show m + 1 - 1 * (k + 1) = m - k from by lia,
    show m + 1 - 2 * (k + 1) = m - 2 * k - 1 from by lia,
    show m + 1 - 3 * (k + 1) = m - 3 * k - 2 from by lia]
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.add_sub_cancel_right, hc2,
    show (3 : ℕ) - 1 = 2 from rfl]
  norm_num; ring

private theorem altSum_rec {k n : ℕ} (hn : k + 1 ≤ n) :
    altSum k n = 2 * altSum k (n - 1) - altSum k (n - k - 1) := by
  set M := (n + 1) / (k + 1)
  have hM_le : M * (k + 1) ≤ n + 1 := Nat.div_mul_le_self (n + 1) (k + 1)
  have hM_lt : n + 1 < (M + 1) * (k + 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp (Nat.lt_succ_self M)
  have hM1 : 1 ≤ M := (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (by lia)
  have hsub_mul : (M - 1) * (k + 1) = M * (k + 1) - (k + 1) := by
    simpa using Nat.sub_mul M 1 (k + 1)
  have hM1_mul : (M - 1 + 1) * (k + 1) = M * (k + 1) := by congr 1; lia
  have hdiv_nk : (n - k - 1 + 1) / (k + 1) = M - 1 := Nat.div_eq_of_lt_le (by lia) (by lia)
  have hshift : -altSum k (n - k - 1) =
      ∑ i ∈ Finset.Icc 2 M,
        (-1 : ℤ) ^ i * ((n - 1 - i * k).choose (i - 2) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) := by
    rw [altSum, hdiv_nk, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; lia
    · intro _ _ _ _ _; lia
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_Icc.mpr ⟨by lia, by lia⟩, by lia⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      have hj_le : (j + 1) * (k + 1) ≤ n + 1 :=
        le_trans (Nat.mul_le_mul_right (k + 1) (by lia : j + 1 ≤ M)) hM_le
      have harg1 : n - k - 1 - j * k = n - 1 - (j + 1) * k := by
        have : j * k + k = (j + 1) * k := by ring
        lia
      have hexp : n - k - 1 + 1 - j * (k + 1) = n + 1 - (j + 1) * (k + 1) := by
        have : j * (k + 1) + (k + 1) = (j + 1) * (k + 1) := by ring
        lia
      rw [harg1, show j + 1 - 2 = j - 1 from by lia, hexp, pow_succ (-1 : ℤ)]; ring
  have htwo : 2 * altSum k (n - 1) =
      ∑ i ∈ Finset.Icc 1 M,
        (-1 : ℤ) ^ i * ((n - 1 - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) := by
    rw [altSum, show n - 1 + 1 = n from by lia, Finset.mul_sum]
    by_cases hexact : n + 1 = M * (k + 1)
    · have hM2 : 2 ≤ M := by
        by_contra hlt2; have hMeq1 : M = 1 := by lia
        rw [hMeq1, one_mul] at hexact; lia
      rw [Nat.div_eq_of_lt_le (by lia) (by lia : n < (M - 1 + 1) * (k + 1))]
      symm; have hM_eq : M = (M - 1) + 1 := by lia
      conv_lhs => rw [hM_eq, Finset.sum_Icc_succ_top (by lia : 1 ≤ M - 1 + 1), ← hM_eq]
      have htop_zero : (-1 : ℤ) ^ M * ((n - 1 - M * k).choose (M - 1) : ℤ) *
          2 ^ (n + 1 - M * (k + 1)) = 0 := by
        have hmk : n - 1 - M * k = M - 2 := by
          have : M * (k + 1) = M * k + M := by ring
          lia
        rw [hmk, Nat.choose_eq_zero_of_lt (by lia : M - 2 < M - 1)]; simp
      rw [htop_zero, add_zero]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have := Nat.mul_le_mul_right (k + 1) hi.2
      rw [show n + 1 - i * (k + 1) = (n - i * (k + 1)) + 1 from by lia, pow_succ]; ring
    · have hM_le_n : M * (k + 1) ≤ n := by lia
      rw [Nat.div_eq_of_lt_le hM_le_n (by lia : n < (M + 1) * (k + 1))]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have := le_trans (Nat.mul_le_mul_right (k + 1) hi.2) hM_le_n
      rw [show n + 1 - i * (k + 1) = (n - i * (k + 1)) + 1 from by lia, pow_succ]; ring
  have hsplit1 : ∀ f : ℕ → ℤ, ∑ i ∈ Finset.Icc 1 M, f i = f 1 + ∑ i ∈ Finset.Icc 2 M, f i := by
    intro f; have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    rw [hIcc, Finset.sum_insert (by simp)]
  calc
    altSum k n
      = (-1 : ℤ) ^ 1 * ((n - 1 * k).choose (1 - 1) : ℤ) * 2 ^ (n + 1 - 1 * (k + 1)) +
          ∑ i ∈ Finset.Icc 2 M,
            (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) := by
        rw [altSum]; exact hsplit1 _
    _ = ((-1 : ℤ) ^ 1 * ((n - 1 - 1 * k).choose (1 - 1) : ℤ) * 2 ^ (n + 1 - 1 * (k + 1)) +
          ∑ i ∈ Finset.Icc 2 M,
            (-1 : ℤ) ^ i * ((n - 1 - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1))) +
          ∑ i ∈ Finset.Icc 2 M,
            (-1 : ℤ) ^ i * ((n - 1 - i * k).choose (i - 2) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) := by
        rw [add_assoc]; congr 1
        · simp
        · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          have hi_le : i * (k + 1) ≤ n + 1 := le_trans (Nat.mul_le_mul_right (k + 1) hi.2) hM_le
          have hnik : (n - 1 - i * k) + 1 = n - i * k := by
            have : i * (k + 1) = i * k + i := by ring
            lia
          have hpascal : (n - i * k).choose (i - 1) =
              (n - 1 - i * k).choose (i - 1) + (n - 1 - i * k).choose (i - 2) := by
            rw [← hnik, show i - 1 = (i - 2) + 1 from by lia, Nat.choose_succ_succ, add_comm]
          have hpascal_z : ((n - i * k).choose (i - 1) : ℤ) =
              ((n - 1 - i * k).choose (i - 1) : ℤ) + (n - 1 - i * k).choose (i - 2) := by
            exact_mod_cast hpascal
          rw [hpascal_z]; ring
    _ = 2 * altSum k (n - 1) + (-altSum k (n - k - 1)) := by rw [htwo, hsplit1, hshift]
    _ = 2 * altSum k (n - 1) - altSum k (n - k - 1) := by ring

/-- Closed alternating-sum formula for $S_n(k)$:
$$S_n(k) = 1 - (k - 1) \sum_{i=1}^{\lfloor (n+1)/(k+1) \rfloor}
  (-1)^i \binom{n - ik}{i - 1} 2^{n + 1 - i(k + 1)}$$
(valid for all $k, n \in \mathbb{N}$, generalizing $k \ge 2$). -/
theorem onesSeq_eq_alternating_sum (k n : ℕ) :
    onesSeq k n =
      1 - ((k : ℤ) - 1) *
        ∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
          (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) := by
  change onesSeq k n = 1 - ((k : ℤ) - 1) * altSum k n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · rw [onesSeq_of_lt hlt, altSum_of_lt hlt]; ring
    · rw [onesSeq_at_k n, altSum_of_div_eq_one le_rfl (by lia)]
      simp only [Nat.sub_self, pow_zero]; ring
    · have hn : k + 1 ≤ n := by lia
      rw [(isGenFibSeq_onesSeq k).two_mul_sub hn, altSum_rec hn,
        ih (n - 1) (by lia), ih (n - k - 1) (by lia)]
      ring

/-! ### Relations among $B_n(k, j)$, $T_n(k)$, and $S_n(k)$ -/

/-- Expression of $T_n(k)$ as the sum $\sum_{j=1}^{k-1} B_n(k, j)$ (valid for all
$k, n \in \mathbb{N}$). -/
theorem tSeq_eq_sum_basisSeq (k n : ℕ) :
    tSeq k n = ∑ j ∈ Finset.Icc 1 (k - 1), basisSeq k j n := by
  rw [genFibSeq_int_eq_sum_basisSeq (isGenFibSeq_tSeq k) n]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia
    rw [hrange, Finset.sum_insert (by simp), tSeq_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj; rw [tSeq_of_pos_of_lt (by lia) (by lia), one_mul]

/-- Expression of $S_n(k)$ as the sum $\sum_{j=0}^{k-1} B_n(k, j)$ over `Finset.range k`
(valid for all $k, n \in \mathbb{N}$). -/
theorem onesSeq_eq_sum_basisSeq (k n : ℕ) :
    onesSeq k n = ∑ j ∈ Finset.range k, basisSeq k j n := by
  rw [genFibSeq_int_eq_sum_basisSeq (isGenFibSeq_onesSeq k) n]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [onesSeq_of_lt (Finset.mem_range.mp hj), one_mul]

/-- Closed-interval form $S_n(k) = \sum_{j=0}^{k-1} B_n(k, j)$ for $k \ge 1$. -/
theorem onesSeq_eq_sum_Icc_basisSeq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    onesSeq k n = ∑ j ∈ Finset.Icc 0 (k - 1), basisSeq k j n := by
  rw [onesSeq_eq_sum_basisSeq]
  have hrange : Finset.range k = Finset.Icc 0 (k - 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_Icc]; lia
  rw [hrange]

private noncomputable def shiftedOnesSeq (k m : ℕ) : ℤ :=
  (genFibRec ℤ k).mkSol (fun i : Fin k ↦ if (i : ℕ) = k - 1 then -((k : ℤ) - 2) else 1) m

private theorem shiftedOnesSeq_of_lt {k m : ℕ} (hm : m < k) :
    shiftedOnesSeq k m = if m = k - 1 then -((k : ℤ) - 2) else 1 := by
  simpa [shiftedOnesSeq] using (genFibRec ℤ k).mkSol_eq_init
    (fun i : Fin k ↦ if (i : ℕ) = k - 1 then -((k : ℤ) - 2) else (1 : ℤ)) ⟨m, hm⟩

private theorem shiftedOnesSeq_add_k {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    shiftedOnesSeq k (n + k) = onesSeq k n := by
  have hU : IsGenFibSeq k (shiftedOnesSeq k) :=
    isGenFibSeq_iff_isSolution.mpr ((genFibRec ℤ k).is_sol_mkSol _)
  have hshift : IsGenFibSeq k (fun m ↦ shiftedOnesSeq k (m + k)) := hU.shift k
  have hinit : ∀ m < k, shiftedOnesSeq k (m + k) = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rw [(isGenFibSeq_iff_add.mp hU) m]
      have hsplit : Finset.range k =
          Finset.Ico 0 (k - 1 - m) ∪ insert (k - 1 - m) (Finset.Ico (k - m) k) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert]
        lia
      have hdisj1 : Disjoint (Finset.Ico 0 (k - 1 - m))
          (insert (k - 1 - m) (Finset.Ico (k - m) k)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_Ico, Finset.mem_insert] at hj1 hj2; lia
      have hmem2 : k - 1 - m ∉ Finset.Ico (k - m) k := by simp only [Finset.mem_Ico]; lia
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hmem2]
      have hs1 : ∑ j ∈ Finset.Ico 0 (k - 1 - m), shiftedOnesSeq k (m + j) =
          ((k - 1 - m : ℕ) : ℤ) := by
        have hc : ∑ j ∈ Finset.Ico 0 (k - 1 - m), shiftedOnesSeq k (m + j) =
            ∑ _j ∈ Finset.Ico 0 (k - 1 - m), (1 : ℤ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj; rw [shiftedOnesSeq_of_lt (by lia)]; split_ifs <;> [lia; rfl]
        rw [hc]; simp
      have hs2 : shiftedOnesSeq k (m + (k - 1 - m)) = -((k : ℤ) - 2) := by
        rw [show m + (k - 1 - m) = k - 1 from by lia, shiftedOnesSeq_of_lt (by lia : k - 1 < k)]
        simp
      have hs3 : ∑ j ∈ Finset.Ico (k - m) k, shiftedOnesSeq k (m + j) = (m : ℤ) := by
        have hc : ∑ j ∈ Finset.Ico (k - m) k, shiftedOnesSeq k (m + j) =
            ∑ _j ∈ Finset.Ico (k - m) k, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          rw [show m + j = (m + j - k) + k from by lia, ih (m + j - k) (by lia) (by lia)]
        rw [hc]; simp [Nat.sub_sub_self hm.le]
      rw [hs1, hs2, hs3, Nat.cast_sub (by lia : m ≤ k - 1), Nat.cast_sub hk, Nat.cast_one]; ring
  refine congrFun (eq_of_isGenFibSeq_of_eq_on_lt hshift (isGenFibSeq_onesSeq k) ?_) n
  intro m hm; rw [hinit m hm, onesSeq_of_lt hm]

/-- Integer difference identity relating $B_n(k, j)$ and $S_n(k)$: for $j < k$ and $n \ge j + 1$,
$(k - 1) B_n(k, j) = S_n(k) - S_{n - j - 1}(k)$ (holding for $k = 1$ as well). -/
theorem mul_basisSeq_eq_onesSeq_sub {k j n : ℕ} (hj : j < k) (hn : j + 1 ≤ n) :
    ((k : ℤ) - 1) * basisSeq k j n = onesSeq k n - onesSeq k (n - j - 1) := by
  have hk1 : 1 ≤ k := by lia
  have hU : IsGenFibSeq k (shiftedOnesSeq k) :=
    isGenFibSeq_iff_isSolution.mpr ((genFibRec ℤ k).is_sol_mkSol _)
  let D : ℕ → ℤ := fun m ↦ shiftedOnesSeq k (m + k) - shiftedOnesSeq k (m + (k - 1 - j))
  have hD : IsGenFibSeq k D := (hU.shift k).sub (hU.shift (k - 1 - j))
  have hLHS : IsGenFibSeq k (fun m ↦ ((k : ℤ) - 1) * basisSeq k j m) :=
    (isGenFibSeq_basisSeq k j).smul ((k : ℤ) - 1)
  have heq : (fun m ↦ ((k : ℤ) - 1) * basisSeq k j m) = D := by
    refine eq_of_isGenFibSeq_of_eq_on_lt hLHS hD fun m hm ↦ ?_
    dsimp only [D]
    rw [shiftedOnesSeq_add_k hk1 m, onesSeq_of_lt hm, basisSeq_of_lt hm]
    rcases lt_trichotomy m j with hlt | rfl | hgt
    · rw [shiftedOnesSeq_of_lt (by lia : m + (k - 1 - j) < k)]
      simp [hlt.ne, show m + (k - 1 - j) ≠ k - 1 from by lia]
    · rw [show m + (k - 1 - m) = k - 1 from by lia, shiftedOnesSeq_of_lt (by lia : k - 1 < k)]
      simp only [↓reduceIte]; ring
    · rw [show m + (k - 1 - j) = (m - j - 1) + k from by lia,
        shiftedOnesSeq_add_k hk1 (m - j - 1), onesSeq_of_lt (by lia : m - j - 1 < k)]
      simp [hgt.ne']
  have hn_eq := congrFun heq n
  dsimp only [D] at hn_eq
  rw [hn_eq, shiftedOnesSeq_add_k hk1 n, show n + (k - 1 - j) = (n - j - 1) + k from by lia,
    shiftedOnesSeq_add_k hk1 (n - j - 1)]

/-- Rational division form of the relation between $B_n(k, j)$ and $S_n(k)$: for $k \ge 2$,
$j < k$, and $n \ge j + 1$, $B_n(k, j) = \frac{1}{k - 1}(S_n(k) - S_{n - j - 1}(k))$. -/
theorem basisSeq_rat_eq_one_div_mul_onesSeq_sub {k j n : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn : j + 1 ≤ n) :
    (basisSeq k j n : ℚ) =
      1 / ((k : ℚ) - 1) * ((onesSeq k n : ℚ) - onesSeq k (n - j - 1)) := by
  have hk_ne : ((k : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ k := by exact_mod_cast hk
    linarith
  have hz : (((k : ℤ) - 1) * basisSeq k j n : ℚ) =
      (onesSeq k n : ℚ) - onesSeq k (n - j - 1) := by
    exact_mod_cast mul_basisSeq_eq_onesSeq_sub hj hn
  push_cast at hz
  rw [← hz, one_div, inv_mul_cancel_left₀ hk_ne]

/-- Exact integer division form $B_n(k, j) = (S_n(k) - S_{n - j - 1}(k)) / (k - 1)$
for $k \ge 2$, $j < k$, and $n \ge j + 1$. -/
theorem basisSeq_eq_onesSeq_sub_div {k j n : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn : j + 1 ≤ n) :
    basisSeq k j n = (onesSeq k n - onesSeq k (n - j - 1)) / ((k : ℤ) - 1) := by
  rw [← mul_basisSeq_eq_onesSeq_sub hj hn, mul_comm,
    Int.mul_ediv_cancel _ (by lia : ((k : ℤ) - 1) ≠ 0)]

/-! ### Explicit alternating-sum formula and initial-range evaluations for $B_n(k, j)$ -/

/-- Closed alternating-sum formula for $B_n(k, j)$ when $k \ge 2$, $0 \le j < k$, and
$n \ge j + 1$:
\begin{align*}
B_n(k, j) &= -\sum_{i=1}^{\lfloor (n+1)/(k+1) \rfloor}
    (-1)^i \binom{n - ik}{i - 1} 2^{n + 1 - i(k + 1)} \\
  &\quad + \sum_{i=1}^{\lfloor (n-j)/(k+1) \rfloor}
    (-1)^i \binom{n - j - 1 - ik}{i - 1} 2^{n - j - i(k + 1)}.
\end{align*} -/
theorem basisSeq_eq_alternating_sum {k j n : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn : j + 1 ≤ n) :
    basisSeq k j n =
      -∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
          (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) +
        ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
          (-1 : ℤ) ^ i * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
            2 ^ (n - j - i * (k + 1)) := by
  apply mul_left_cancel₀ (by lia : ((k : ℤ) - 1) ≠ 0)
  rw [mul_basisSeq_eq_onesSeq_sub hj hn, onesSeq_eq_alternating_sum k n,
    onesSeq_eq_alternating_sum k (n - j - 1), show n - j - 1 + 1 = n - j from by lia]
  ring

private theorem basisSeq_eq_altSum_sub {k j n : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn : j + 1 ≤ n) :
    basisSeq k j n = -altSum k n + altSum k (n - j - 1) := by
  rw [basisSeq_eq_alternating_sum hk hj hn, altSum, altSum,
    show n - j - 1 + 1 = n - j from by lia]

/-- Closed form $B_n(k, j) = 2^{n - k}$ on the first interval $k \le n \le k + j$. -/
theorem basisSeq_eq_two_pow {k j n : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn1 : k ≤ n) (hn2 : n ≤ k + j) :
    basisSeq k j n = 2 ^ (n - k) := by
  rw [basisSeq_eq_altSum_sub hk hj (by lia),
    altSum_of_div_eq_one hn1 (by lia), altSum_of_lt (by lia)]
  ring

/-- Closed form $B_n(k, j) = 2^{n - k} - 2^{n - k - j - 1}$ on $k + j + 1 \le n \le 2k$. -/
theorem basisSeq_eq_two_pow_sub {k j n : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn1 : k + j + 1 ≤ n) (hn2 : n ≤ 2 * k) :
    basisSeq k j n = 2 ^ (n - k) - 2 ^ (n - k - j - 1) := by
  rw [basisSeq_eq_altSum_sub hk hj (by lia),
    altSum_of_div_eq_one (by lia) hn2, altSum_of_div_eq_one (by lia) (by lia),
    show n - j - 1 - k = n - k - j - 1 from by lia]
  ring

/-- Closed form $B_n(k, j) = 2^{n - k} - 2^{n - k - j - 1} - (n - 2k) 2^{n - 2k - 1}$ on
$2k + 1 \le n \le 2k + j + 1$. -/
theorem basisSeq_eq_range_three {k j n : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn1 : 2 * k + 1 ≤ n) (hn2 : n ≤ 2 * k + j + 1) :
    basisSeq k j n =
      2 ^ (n - k) - 2 ^ (n - k - j - 1) - ((n : ℤ) - 2 * k) * 2 ^ (n - 2 * k - 1) := by
  rw [basisSeq_eq_altSum_sub hk hj (by lia),
    altSum_of_div_eq_two hn1 (by lia), altSum_of_div_eq_one (by lia) (by lia),
    show n - j - 1 - k = n - k - j - 1 from by lia]
  ring

/-- Closed form
$B_n(k, j) = 2^{n - k} - 2^{n - k - j - 1} - (n - 2k) 2^{n - 2k - 1}
  + (n - 2k - j - 1) 2^{n - 2k - j - 2}$
on $2k + j + 2 \le n \le 3k + 1$. -/
theorem basisSeq_eq_range_four {k j n : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn1 : 2 * k + j + 2 ≤ n) (hn2 : n ≤ 3 * k + 1) :
    basisSeq k j n =
      2 ^ (n - k) - 2 ^ (n - k - j - 1) - ((n : ℤ) - 2 * k) * 2 ^ (n - 2 * k - 1) +
        ((n : ℤ) - 2 * k - j - 1) * 2 ^ (n - 2 * k - j - 2) := by
  rw [basisSeq_eq_altSum_sub hk hj (by lia),
    altSum_of_div_eq_two (by lia) hn2, altSum_of_div_eq_two (by lia) (by lia),
    show n - j - 1 - k = n - k - j - 1 from by lia,
    show n - j - 1 - 2 * k - 1 = n - 2 * k - j - 2 from by lia,
    Nat.cast_sub (by lia : 1 ≤ n - j), Nat.cast_sub (by lia : j ≤ n), Nat.cast_one]
  ring

/-- Binomial-coefficient form of $B_n(k, j)$ on $3k + 2 \le n \le 3k + j + 2$. -/
theorem basisSeq_eq_range_five_choose {k j n : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn1 : 3 * k + 2 ≤ n) (hn2 : n ≤ 3 * k + j + 2) :
    basisSeq k j n =
      2 ^ (n - k) - 2 ^ (n - k - j - 1) - ((n : ℤ) - 2 * k) * 2 ^ (n - 2 * k - 1) +
        ((n : ℤ) - 2 * k - j - 1) * 2 ^ (n - 2 * k - j - 2) +
        ((n - 3 * k).choose 2 : ℤ) * 2 ^ (n - 3 * k - 2) := by
  rw [basisSeq_eq_altSum_sub hk hj (by lia),
    altSum_of_div_eq_three hn1 (by lia), altSum_of_div_eq_two (by lia) (by lia),
    show n - j - 1 - k = n - k - j - 1 from by lia,
    show n - j - 1 - 2 * k - 1 = n - 2 * k - j - 2 from by lia,
    Nat.cast_sub (by lia : 1 ≤ n - j), Nat.cast_sub (by lia : j ≤ n), Nat.cast_one]
  ring

private theorem choose_two_int_mul_two {m : ℕ} (hm : 2 ≤ m) :
    ((m.choose 2 : ℤ) * 2) = ((m : ℤ) - 1) * m := by
  have hc : m.choose 2 * 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd]
  have hcz : ((m.choose 2 : ℤ) * 2) = (m : ℤ) * ((m - 1 : ℕ) : ℤ) := by exact_mod_cast hc
  rw [hcz, Nat.cast_sub (by lia : 1 ≤ m), Nat.cast_one]; ring

/-- Closed form of $B_n(k, j)$ on $3k + 2 \le n \le 3k + j + 2$ in $\mathbb{Z}$ using exact
division by `2`:
\begin{align*}
B_n(k, j) &= 2^{n - k} - 2^{n - k - j - 1} - (n - 2k) 2^{n - 2k - 1} \\
  &\quad + (n - 2k - j - 1) 2^{n - 2k - j - 2}
    + \frac{(n - 3k - 1)(n - 3k)}{2} 2^{n - 3k - 2}.
\end{align*} -/
theorem basisSeq_eq_range_five {k j n : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn1 : 3 * k + 2 ≤ n) (hn2 : n ≤ 3 * k + j + 2) :
    basisSeq k j n =
      2 ^ (n - k) - 2 ^ (n - k - j - 1) - ((n : ℤ) - 2 * k) * 2 ^ (n - 2 * k - 1) +
        ((n : ℤ) - 2 * k - j - 1) * 2 ^ (n - 2 * k - j - 2) +
        ((n : ℤ) - 3 * k - 1) * ((n : ℤ) - 3 * k) / 2 * 2 ^ (n - 3 * k - 2) := by
  rw [basisSeq_eq_range_five_choose hk hj hn1 hn2]
  have hmul := choose_two_int_mul_two (by lia : 2 ≤ n - 3 * k)
  rw [Nat.cast_sub (by lia : 3 * k ≤ n), Nat.cast_mul, Nat.cast_ofNat] at hmul
  have hdiv : ((n - 3 * k).choose 2 : ℤ) =
      ((n : ℤ) - 3 * k - 1) * ((n : ℤ) - 3 * k) / 2 := by
    rw [← hmul, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  rw [hdiv]

/-- Rational-field form of $B_n(k, j)$ on $3k + 2 \le n \le 3k + j + 2$ with exact field
division by `2`. -/
theorem basisSeq_rat_eq_range_five {k j n : ℕ}
    (hk : 2 ≤ k) (hj : j < k) (hn1 : 3 * k + 2 ≤ n) (hn2 : n ≤ 3 * k + j + 2) :
    (basisSeq k j n : ℚ) =
      2 ^ (n - k) - 2 ^ (n - k - j - 1) - ((n : ℚ) - 2 * k) * 2 ^ (n - 2 * k - 1) +
        ((n : ℚ) - 2 * k - j - 1) * 2 ^ (n - 2 * k - j - 2) +
        ((n : ℚ) - 3 * k - 1) * ((n : ℚ) - 3 * k) / 2 * 2 ^ (n - 3 * k - 2) := by
  have hz := basisSeq_eq_range_five_choose hk hj hn1 hn2
  have hmul : (((n - 3 * k).choose 2 : ℚ) * 2) =
      (((n - 3 * k : ℕ) : ℚ) - 1) * ((n - 3 * k : ℕ) : ℚ) := by
    exact_mod_cast choose_two_int_mul_two (by lia : 2 ≤ n - 3 * k)
  rw [Nat.cast_sub (by lia : 3 * k ≤ n), Nat.cast_mul, Nat.cast_ofNat] at hmul
  have hdiv : ((n - 3 * k).choose 2 : ℚ) =
      ((n : ℚ) - 3 * k - 1) * ((n : ℚ) - 3 * k) / 2 := by linarith
  have hq : (basisSeq k j n : ℚ) =
      2 ^ (n - k) - 2 ^ (n - k - j - 1) - ((n : ℚ) - 2 * k) * 2 ^ (n - 2 * k - 1) +
        ((n : ℚ) - 2 * k - j - 1) * 2 ^ (n - 2 * k - j - 2) +
        ((n - 3 * k).choose 2 : ℚ) * 2 ^ (n - 3 * k - 2) := by exact_mod_cast hz
  rw [hq, hdiv]

/-! ### Explicit alternating-sum formula for any `k`-order Fibonacci sequence $F_n(k)$ -/

/-- Explicit alternating-sum formula for any `k`-order Fibonacci sequence `F` over a
commutative ring `R` when $k \ge 2$ and $n \ge k$. -/
theorem genFibSeq_eq_alternating_sum {R : Type*} [CommRing R] {k : ℕ} (hk : 2 ≤ k)
    {F : ℕ → R} (hF : IsGenFibSeq k F) {n : ℕ} (hn : k ≤ n) :
    F n =
      -F k *
          ∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
            (-1 : R) ^ i * ((n - i * k).choose (i - 1) : R) * 2 ^ (n + 1 - i * (k + 1)) +
        ∑ j ∈ Finset.range k, ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
          (-1 : R) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : R) *
            2 ^ (n - j - i * (k + 1)) := by
  rw [genFibSeq_eq_sum_basisSeq hF n]
  have hFk : F k = ∑ j ∈ Finset.range k, F j := by
    simpa using (isGenFibSeq_iff_add.mp hF) 0
  let S1 : R := ∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
    (-1 : R) ^ i * ((n - i * k).choose (i - 1) : R) * 2 ^ (n + 1 - i * (k + 1))
  have hstep : ∑ j ∈ Finset.range k, F j * (basisSeq k j n : R) =
      ∑ j ∈ Finset.range k,
        (-(F j * S1) +
          ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
            (-1 : R) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : R) *
              2 ^ (n - j - i * (k + 1))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hb : (basisSeq k j n : R) = -S1 +
        ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
          (-1 : R) ^ i * ((n - j - 1 - i * k).choose (i - 1) : R) *
            2 ^ (n - j - i * (k + 1)) := by
      rw [basisSeq_eq_alternating_sum hk hj_lt (by lia : j + 1 ≤ n)]
      dsimp only [S1]
      push_cast; rfl
    have hinner : F j * ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
          (-1 : R) ^ i * ((n - j - 1 - i * k).choose (i - 1) : R) * 2 ^ (n - j - i * (k + 1)) =
        ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
          (-1 : R) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : R) *
            2 ^ (n - j - i * (k + 1)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hb, mul_add, mul_neg, hinner]
  rw [hstep, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ← hFk, neg_mul]

/-- Explicit alternating-sum formula for any integer `k`-order Fibonacci sequence $F_n(k)$
when $k \ge 2$ and $n \ge k$:
\begin{align*}
F_n(k) &= -F_k(k) \sum_{i=1}^{\lfloor (n+1)/(k+1) \rfloor}
    (-1)^i \binom{n - ik}{i - 1} 2^{n + 1 - i(k + 1)} \\
  &\quad + \sum_{j=0}^{k-1} \sum_{i=1}^{\lfloor (n-j)/(k+1) \rfloor}
    (-1)^i F_j(k) \binom{n - j - 1 - ik}{i - 1} 2^{n - j - i(k + 1)}.
\end{align*} -/
theorem genFibSeq_int_eq_alternating_sum {k : ℕ} (hk : 2 ≤ k) {F : ℕ → ℤ}
    (hF : IsGenFibSeq k F) {n : ℕ} (hn : k ≤ n) :
    F n =
      -F k *
          ∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
            (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) +
        ∑ j ∈ Finset.range k, ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
          (-1 : ℤ) ^ i * F j * ((n - j - 1 - i * k).choose (i - 1) : ℤ) *
            2 ^ (n - j - i * (k + 1)) := by
  simpa using genFibSeq_eq_alternating_sum hk hF hn

end Papers.arxiv_2106_15790

end
