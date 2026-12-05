module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Multiple Sums and
   Partition Identities", arXiv:2102.00821, https://arxiv.org/abs/2102.00821, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.200-233. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin

/-!
# Multiple Sums, Symmetric Multiple Sums, and Recurrent Sums

This module formalizes the core definitions and structural identities from Section 1 and
Section 6.1 of Roudy El Haddad, *Multiple Sums and Partition Identities* (`arXiv:2102.00821v1`).

For an indexed family of sequences $a : \mathbb{N} \to \mathbb{N} \to R$ in a semiring $R$, the
general multiple sum $P_{m,q,n}$ of order $m$ over $[q, n]$ is defined recursively on $m$ so that
multiplication order is preserved over arbitrary (not necessarily commutative) semirings, together
with its symmetric specialization $\hat{P}_{m,q,n}$ and the companion recurrent sum over
non-decreasing index tuples. Over commutative semirings, all three sums are proved equivalent to
explicit finite sums over strictly increasing (respectively non-decreasing) bounded tuples
$\mathrm{Fin}\,m \to \mathbb{N}$, yielding constant-one and constant-scaling evaluations.

## Main declarations

- **General multiple sums**: `Papers.arxiv_2102_00821.multipleSum`,
  `Papers.arxiv_2102_00821.multipleSum_def`, `Papers.arxiv_2102_00821.multipleSum_zero`,
  `Papers.arxiv_2102_00821.multipleSum_succ`,
  `Papers.arxiv_2102_00821.multipleSum_one_eq_sum`,
  `Papers.arxiv_2102_00821.multipleSum_eq_zero_of_lt`,
  `Papers.arxiv_2102_00821.multipleSum_congr`, `Papers.arxiv_2102_00821.map_multipleSum`,
  `Papers.arxiv_2102_00821.multipleSum_succ_eq_sum_Icc_ite`,
  `Papers.arxiv_2102_00821.multipleSum_eq_sum_Icc`.
- **Symmetric multiple sums**: `Papers.arxiv_2102_00821.symmMultipleSum`,
  `Papers.arxiv_2102_00821.symmMultipleSum_def`,
  `Papers.arxiv_2102_00821.symmMultipleSum_zero`,
  `Papers.arxiv_2102_00821.symmMultipleSum_succ`,
  `Papers.arxiv_2102_00821.symmMultipleSum_one_eq_sum`,
  `Papers.arxiv_2102_00821.symmMultipleSum_eq_zero_of_lt`,
  `Papers.arxiv_2102_00821.symmMultipleSum_congr`,
  `Papers.arxiv_2102_00821.map_symmMultipleSum`,
  `Papers.arxiv_2102_00821.symmMultipleSum_const_one`.
- **Recurrent sums**: `Papers.arxiv_2102_00821.recurrentSum`,
  `Papers.arxiv_2102_00821.recurrentSum_def`, `Papers.arxiv_2102_00821.recurrentSum_zero`,
  `Papers.arxiv_2102_00821.recurrentSum_succ`,
  `Papers.arxiv_2102_00821.recurrentSum_one_eq_sum`,
  `Papers.arxiv_2102_00821.recurrentSum_eq_zero_of_lt`,
  `Papers.arxiv_2102_00821.recurrentSum_congr`, `Papers.arxiv_2102_00821.map_recurrentSum`.
- **Tuple equivalences and scaling**: `Papers.arxiv_2102_00821.sum_Icc_succ_top`,
  `Papers.arxiv_2102_00821.instFintypeBoundedTuple`,
  `Papers.arxiv_2102_00821.multipleSum_eq_sum_strictMono`,
  `Papers.arxiv_2102_00821.symmMultipleSum_eq_sum_strictMono`,
  `Papers.arxiv_2102_00821.recurrentSum_eq_sum_monotone`,
  `Papers.arxiv_2102_00821.symmMultipleSum_const_mul`,
  `Papers.arxiv_2102_00821.recurrentSum_const_mul`.

## Source correspondence

Source file: `Multiple_Sums_Arxiv.tex` (`arXiv:2102.00821v1`):

- Section 1 (``, `lines 92–128`):
  - General multiple sum $P_{m,q,n}$ (``, `lines 93–100`) and Remark 3
    (`lines 123–125`): `multipleSum`, `multipleSum_zero`, `multipleSum_succ`,
    `multipleSum_eq_sum_strictMono`.
  - Symmetric multiple sum $\hat{P}_{m,q,n}$ (``, `lines 102–110`):
    `symmMultipleSum`, `symmMultipleSum_eq_sum_strictMono`.
  - Remark 1 (`lines 111–118`): `multipleSum_succ_eq_sum_Icc_ite`, `multipleSum_eq_sum_Icc`.
  - Remark 2 (`lines 119–121`): `multipleSum_eq_zero_of_lt`, `symmMultipleSum_eq_zero_of_lt`.
  - Remark 4 (`lines 126–128`) & Section 6.1 (`lines 1510–1525`): `recurrentSum`,
    `recurrentSum_eq_sum_monotone`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00821

/-! ### Interval helper and core semiring definitions -/

/-- Splitting off the top endpoint $b + 1$ from a summation over the closed interval $[a, b + 1]$
when $a \le b + 1$. -/
theorem sum_Icc_succ_top {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a ≤ b + 1) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc a (b + 1), f k = (∑ k ∈ Finset.Icc a b, f k) + f (b + 1) := by
  have hins : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hins, Finset.sum_insert (by simp), add_comm]

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The general multiple sum $P_{m,q,n}$ of order $m$ with lower bound $q$ and upper bound $n$
for an indexed family of sequences $a : \mathbb{N} \to \mathbb{N} \to R$, defined recursively by
$P_{0,q,n} = 1$ and $P_{m+1,q,n} = \sum_{k=q+m}^{n} a_{(m+1);k} P_{m,q,k-1}$. -/
def multipleSum : ℕ → ℕ → ℕ → (ℕ → ℕ → R) → R
  | 0, _, _, _ => 1
  | m + 1, q, n, a => ∑ k ∈ Finset.Icc (q + m) n, a (m + 1) k * multipleSum m q (k - 1) a

/-- Structural unfolding equation for `multipleSum`. -/
theorem multipleSum_def (m q n : ℕ) (a : ℕ → ℕ → R) :
    multipleSum m q n a =
      match m with
      | 0 => 1
      | m + 1 => ∑ k ∈ Finset.Icc (q + m) n, a (m + 1) k * multipleSum m q (k - 1) a := by
  cases m <;> rfl

/-- A multiple sum of order $0$ is identically $1$. -/
@[simp, grind =]
theorem multipleSum_zero (q n : ℕ) (a : ℕ → ℕ → R) : multipleSum 0 q n a = 1 := by rfl

/-- Recursive step for a multiple sum of order $m + 1$. -/
theorem multipleSum_succ (m q n : ℕ) (a : ℕ → ℕ → R) :
    multipleSum (m + 1) q n a =
      ∑ k ∈ Finset.Icc (q + m) n, a (m + 1) k * multipleSum m q (k - 1) a := by rfl

/-- A multiple sum of order $1$ reduces to the single sum $\sum_{k=q}^{n} a_{(1);k}$. -/
theorem multipleSum_one_eq_sum (q n : ℕ) (a : ℕ → ℕ → R) :
    multipleSum 1 q n a = ∑ k ∈ Finset.Icc q n, a 1 k := by
  simp [multipleSum_succ]

/-- When $1 \le m$ and $n + 1 < q + m$, the summation range is empty and
`multipleSum m q n a = 0`. -/
theorem multipleSum_eq_zero_of_lt {m q n : ℕ} (hm : 1 ≤ m) (hn : n + 1 < q + m)
    (a : ℕ → ℕ → R) : multipleSum m q n a = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [multipleSum_succ, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Congruence of `multipleSum` when two sequence families agree on indices $1 \le i \le m$ and
$q \le k \le n$. -/
theorem multipleSum_congr {m q n : ℕ} {a b : ℕ → ℕ → R}
    (h : ∀ i k, 1 ≤ i → i ≤ m → q ≤ k → k ≤ n → a i k = b i k) :
    multipleSum m q n a = multipleSum m q n b := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [multipleSum_succ, multipleSum_succ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have ha : a (m + 1) k = b (m + 1) k := h (m + 1) k (by omega) (by omega) (by omega) hk.2
    have hm : multipleSum m q (k - 1) a = multipleSum m q (k - 1) b :=
      ih fun i j hi1 him hqj hjk ↦ h i j hi1 (by omega) hqj (by omega)
    rw [ha, hm]

/-- Ring homomorphisms commute with `multipleSum`. -/
theorem map_multipleSum {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (m q n : ℕ)
    (a : ℕ → ℕ → R) :
    f (multipleSum m q n a) = multipleSum m q n (fun i k ↦ f (a i k)) := by
  induction m generalizing n with
  | zero => exact map_one f
  | succ m ih =>
    simp only [multipleSum_succ, map_sum, map_mul, ih]

/-- Starting the outer summation index at $q$ instead of $q + m$ leaves
`multipleSum (m + 1) q n a` unchanged once the $k = 0$ natural-subtraction artifact for
$m \ne 0$ is guarded. -/
theorem multipleSum_succ_eq_sum_Icc_ite (m q n : ℕ) (a : ℕ → ℕ → R) :
    multipleSum (m + 1) q n a =
      ∑ k ∈ Finset.Icc q n,
        if k = 0 ∧ m ≠ 0 then 0 else a (m + 1) k * multipleSum m q (k - 1) a := by
  cases m with
  | zero => simp [multipleSum_succ]
  | succ m =>
    rw [multipleSum_succ]
    have hcongr :
        (∑ k ∈ Finset.Icc (q + (m + 1)) n,
            a (m + 2) k * multipleSum (m + 1) q (k - 1) a) =
          ∑ k ∈ Finset.Icc (q + (m + 1)) n,
            if k = 0 ∧ m + 1 ≠ 0 then 0
            else a (m + 2) k * multipleSum (m + 1) q (k - 1) a := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    rw [hcongr]
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun k hk hnot ↦ ?_
    rw [Finset.mem_Icc] at hk hnot
    split_ifs with hk0
    · rfl
    · have hkpos : 1 ≤ k := by omega
      rw [multipleSum_eq_zero_of_lt (by omega) (by omega), mul_zero]

/-- When $1 \le q$, the outer index of `multipleSum (m + 1) q n a` may start at $q$ rather than
$q + m$ because intermediate terms for $q \le k < q + m$ vanish. -/
theorem multipleSum_eq_sum_Icc {q : ℕ} (hq : 1 ≤ q) (m n : ℕ) (a : ℕ → ℕ → R) :
    multipleSum (m + 1) q n a =
      ∑ k ∈ Finset.Icc q n, a (m + 1) k * multipleSum m q (k - 1) a := by
  rw [multipleSum_succ_eq_sum_Icc_ite]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk0 : k ≠ 0 := by omega
  simp [hk0]

/-- The symmetric multiple sum $\hat{P}_{m,q,n}$ for a single sequence $a : \mathbb{N} \to R$,
obtained by specializing `multipleSum` to $a_{(i);k} = a_k$ for all $i$. -/
def symmMultipleSum (m q n : ℕ) (a : ℕ → R) : R :=
  multipleSum m q n (fun _ k ↦ a k)

/-- Unfolding equation expressing `symmMultipleSum` in terms of `multipleSum`. -/
theorem symmMultipleSum_def (m q n : ℕ) (a : ℕ → R) :
    symmMultipleSum m q n a = multipleSum m q n (fun _ k ↦ a k) := by rfl

/-- A symmetric multiple sum of order $0$ is identically $1$. -/
@[simp, grind =]
theorem symmMultipleSum_zero (q n : ℕ) (a : ℕ → R) : symmMultipleSum 0 q n a = 1 := by rfl

/-- Recursive step for a symmetric multiple sum of order $m + 1$. -/
theorem symmMultipleSum_succ (m q n : ℕ) (a : ℕ → R) :
    symmMultipleSum (m + 1) q n a =
      ∑ k ∈ Finset.Icc (q + m) n, a k * symmMultipleSum m q (k - 1) a := by rfl

/-- A symmetric multiple sum of order $1$ reduces to $\sum_{k=q}^{n} a_k$. -/
theorem symmMultipleSum_one_eq_sum (q n : ℕ) (a : ℕ → R) :
    symmMultipleSum 1 q n a = ∑ k ∈ Finset.Icc q n, a k :=
  multipleSum_one_eq_sum q n (fun _ k ↦ a k)

/-- When $1 \le m$ and $n + 1 < q + m$, `symmMultipleSum m q n a = 0`. -/
theorem symmMultipleSum_eq_zero_of_lt {m q n : ℕ} (hm : 1 ≤ m) (hn : n + 1 < q + m)
    (a : ℕ → R) : symmMultipleSum m q n a = 0 :=
  multipleSum_eq_zero_of_lt hm hn (fun _ k ↦ a k)

/-- Congruence of `symmMultipleSum` when two sequences agree on $[q, n]$. -/
theorem symmMultipleSum_congr {m q n : ℕ} {a b : ℕ → R}
    (h : ∀ k, q ≤ k → k ≤ n → a k = b k) :
    symmMultipleSum m q n a = symmMultipleSum m q n b :=
  multipleSum_congr fun _ k _ _ hqk hkn ↦ h k hqk hkn

/-- Ring homomorphisms commute with `symmMultipleSum`. -/
theorem map_symmMultipleSum {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (m q n : ℕ)
    (a : ℕ → R) :
    f (symmMultipleSum m q n a) = symmMultipleSum m q n (fun k ↦ f (a k)) :=
  map_multipleSum f m q n (fun _ k ↦ a k)

/-- Evaluating `symmMultipleSum m q n` at the constant-$1$ sequence yields the binomial
coefficient $\binom{n + 1 - q}{m}$ in any semiring $R$. -/
theorem symmMultipleSum_const_one (m q n : ℕ) :
    symmMultipleSum m q n (fun _ ↦ (1 : R)) = (((n + 1 - q).choose m : ℕ) : R) := by
  by_cases hqn : n < q
  · have hsub : n + 1 - q = 0 := by omega
    rw [hsub]
    cases m with
    | zero => simp
    | succ m =>
      rw [symmMultipleSum_eq_zero_of_lt (by omega) (by omega), Nat.choose_zero_succ,
        Nat.cast_zero]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hqn)
    clear hqn
    have hsub : q + t + 1 - q = t + 1 := by omega
    rw [hsub]
    clear hsub
    induction t generalizing m with
    | zero =>
      cases m with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp [symmMultipleSum_succ]
        | succ m =>
          rw [symmMultipleSum_eq_zero_of_lt (by omega) (by omega),
            Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    | succ t ih =>
      cases m with
      | zero => simp
      | succ m =>
        by_cases hm : m ≤ t + 1
        · have hstep : q + (t + 1) = (q + t) + 1 := by omega
          rw [hstep, symmMultipleSum_succ, sum_Icc_succ_top (by omega), Nat.add_sub_cancel,
            one_mul, ← symmMultipleSum_succ, ih (m + 1), ih m, ← Nat.cast_add, add_comm,
            ← Nat.choose_succ_succ]
        · rw [symmMultipleSum_eq_zero_of_lt (by omega) (by omega),
            Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- The recurrent sum $\sum_{N_m=q}^{n} \cdots \sum_{N_1=q}^{N_2} a_{N_m}\cdots a_{N_1}$ of order
$m$ over $[q, n]$ for a sequence $a : \mathbb{N} \to R$. -/
def recurrentSum : ℕ → ℕ → ℕ → (ℕ → R) → R
  | 0, _, _, _ => 1
  | m + 1, q, n, a => ∑ k ∈ Finset.Icc q n, a k * recurrentSum m q k a

/-- Structural unfolding equation for `recurrentSum`. -/
theorem recurrentSum_def (m q n : ℕ) (a : ℕ → R) :
    recurrentSum m q n a =
      match m with
      | 0 => 1
      | m + 1 => ∑ k ∈ Finset.Icc q n, a k * recurrentSum m q k a := by
  cases m <;> rfl

/-- A recurrent sum of order $0$ is identically $1$. -/
@[simp, grind =]
theorem recurrentSum_zero (q n : ℕ) (a : ℕ → R) : recurrentSum 0 q n a = 1 := by rfl

/-- Recursive step for a recurrent sum of order $m + 1$. -/
theorem recurrentSum_succ (m q n : ℕ) (a : ℕ → R) :
    recurrentSum (m + 1) q n a = ∑ k ∈ Finset.Icc q n, a k * recurrentSum m q k a := by rfl

/-- A recurrent sum of order $1$ reduces to $\sum_{k=q}^{n} a_k$. -/
theorem recurrentSum_one_eq_sum (q n : ℕ) (a : ℕ → R) :
    recurrentSum 1 q n a = ∑ k ∈ Finset.Icc q n, a k := by
  simp [recurrentSum_succ]

/-- When $1 \le m$ and $n < q$, the summation interval is empty and `recurrentSum m q n a = 0`. -/
theorem recurrentSum_eq_zero_of_lt {m q n : ℕ} (hm : 1 ≤ m) (hn : n < q) (a : ℕ → R) :
    recurrentSum m q n a = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [recurrentSum_succ, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Congruence of `recurrentSum` when two sequences agree on $[q, n]$. -/
theorem recurrentSum_congr {m q n : ℕ} {a b : ℕ → R}
    (h : ∀ k, q ≤ k → k ≤ n → a k = b k) :
    recurrentSum m q n a = recurrentSum m q n b := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [recurrentSum_succ, recurrentSum_succ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [h k hk.1 hk.2, ih fun j hqj hjk ↦ h j hqj (hjk.trans hk.2)]

/-- Ring homomorphisms commute with `recurrentSum`. -/
theorem map_recurrentSum {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) (m q n : ℕ)
    (a : ℕ → R) :
    f (recurrentSum m q n a) = recurrentSum m q n (fun k ↦ f (a k)) := by
  induction m generalizing n with
  | zero => exact map_one f
  | succ m ih =>
    simp only [recurrentSum_succ, map_sum, map_mul, ih]

end Semiring

/-! ### Bounded tuple finiteness and commutative-semiring equivalences -/

/-- Finite-type structure on bounded tuples `Fin m → ℕ` with entries in $[q, n]$ satisfying a
decidable predicate `P`. -/
scoped instance instFintypeBoundedTuple (m q n : ℕ) (P : (Fin m → ℕ) → Prop) [DecidablePred P] :
    Fintype {N : Fin m → ℕ // P N ∧ ∀ i, q ≤ N i ∧ N i ≤ n} :=
  Fintype.ofEquiv
    {M : Fin m → Finset.Icc q n // P (fun i ↦ (M i).1)}
    { toFun := fun ⟨M, hM⟩ ↦
        ⟨fun i ↦ (M i).1, hM, fun i ↦ Finset.mem_Icc.mp (M i).2⟩
      invFun := fun ⟨N, hP, hB⟩ ↦
        ⟨fun i ↦ ⟨N i, Finset.mem_Icc.mpr (hB i)⟩, hP⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private lemma strictMono_lower_bound {m q : ℕ} {N : Fin (m + 1) → ℕ} (hN : StrictMono N)
    (hq : q ≤ N 0) : ∀ (r : ℕ) (hr : r < m + 1), q + r ≤ N ⟨r, hr⟩ := by
  intro r
  induction r with
  | zero =>
    intro _
    simpa using hq
  | succ r ih =>
    intro hr
    have hlt : (⟨r, by omega⟩ : Fin (m + 1)) < ⟨r + 1, hr⟩ := by simp [Fin.lt_def]
    have hstep := hN hlt
    have hprev := ih (by omega)
    omega

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring, `multipleSum m q n a` equals the sum over all strictly increasing
tuples $q \le N_0 < \cdots < N_{m-1} \le n$ of $\prod_{i=0}^{m-1} a_{(i+1);N_i}$. -/
theorem multipleSum_eq_sum_strictMono (m q n : ℕ) (a : ℕ → ℕ → R) :
    multipleSum m q n a =
      ∑ N : {N : Fin m → ℕ // StrictMono N ∧ ∀ i, q ≤ N i ∧ N i ≤ n},
        ∏ i : Fin m, a (i.val + 1) (N.1 i) := by
  induction m generalizing n with
  | zero =>
    let e0 : {N : Fin 0 → ℕ // StrictMono N ∧ ∀ i, q ≤ N i ∧ N i ≤ n} :=
      ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    have huniv :
        (Finset.univ : Finset {N : Fin 0 → ℕ // StrictMono N ∧ ∀ i, q ≤ N i ∧ N i ≤ n}) =
          {e0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (funext fun i ↦ i.elim0)
    rw [multipleSum_zero, huniv, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    rw [multipleSum_succ]
    have hmaps :
        ∀ x ∈ (Finset.univ :
            Finset {N : Fin (m + 1) → ℕ // StrictMono N ∧ ∀ i, q ≤ N i ∧ N i ≤ n}),
          x.1 (Fin.last m) ∈ Finset.Icc (q + m) n := by
      intro x _
      rw [Finset.mem_Icc]
      exact ⟨strictMono_lower_bound x.2.1 (x.2.2 0).1 m (by omega), (x.2.2 (Fin.last m)).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [ih (k - 1), Finset.mul_sum]
    symm
    refine Finset.sum_bij
      (fun x hx ↦
        ⟨fun i ↦ x.1 i.castSucc,
          fun i j hij ↦ x.2.1 (Fin.castSucc_lt_castSucc_iff.mpr hij),
          fun i ↦ by
            dsimp only
            rw [Finset.mem_filter] at hx
            have hlt : x.1 i.castSucc < x.1 (Fin.last m) :=
              x.2.1 (Fin.castSucc_lt_last i)
            have hi := i.isLt
            exact ⟨(x.2.2 i.castSucc).1, by omega⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        rw [Finset.mem_filter] at hx₁ hx₂
        have hfun := congrArg Subtype.val heq
        refine Subtype.ext (funext fun i ↦ ?_)
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · omega
        · exact congrFun hfun j)
      (fun y _ ↦ by
        refine ⟨⟨Fin.snoc y.1 k, ?_, ?_⟩, ?_, ?_⟩
        · intro i j
          induction j using Fin.lastCases with
          | last =>
            induction i using Fin.lastCases with
            | last => exact fun hij ↦ absurd hij (lt_irrefl _)
            | cast i' =>
              intro _
              simp only [Fin.snoc_castSucc, Fin.snoc_last]
              have hi' := i'.isLt
              have hyi := (y.2.2 i').2
              omega
          | cast j' =>
            induction i using Fin.lastCases with
            | last =>
              intro hij
              exfalso
              have hj' := j'.isLt
              rw [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij
              omega
            | cast i' =>
              intro hij
              simp only [Fin.snoc_castSucc]
              exact y.2.1 (Fin.castSucc_lt_castSucc_iff.mp hij)
        · intro i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp only [Fin.snoc_last]
            omega
          · simp only [Fin.snoc_castSucc]
            have hyi := y.2.2 i'
            omega
        · simp
        · refine Subtype.ext (funext fun i ↦ ?_)
          simp)
      (fun x hx ↦ by
        dsimp only
        rw [Finset.mem_filter] at hx
        rw [Fin.prod_univ_castSucc, Fin.val_last, hx.2, mul_comm]
        simp only [Fin.val_castSucc])

/-- Over a commutative semiring, `symmMultipleSum m q n a` equals the sum over all strictly
increasing tuples $q \le N_0 < \cdots < N_{m-1} \le n$ of $\prod_{i=0}^{m-1} a_{N_i}$. -/
theorem symmMultipleSum_eq_sum_strictMono (m q n : ℕ) (a : ℕ → R) :
    symmMultipleSum m q n a =
      ∑ N : {N : Fin m → ℕ // StrictMono N ∧ ∀ i, q ≤ N i ∧ N i ≤ n},
        ∏ i : Fin m, a (N.1 i) :=
  multipleSum_eq_sum_strictMono m q n (fun _ k ↦ a k)

/-- Over a commutative semiring, `recurrentSum m q n a` equals the sum over all non-decreasing
tuples $q \le N_0 \le \cdots \le N_{m-1} \le n$ of $\prod_{i=0}^{m-1} a_{N_i}$. -/
theorem recurrentSum_eq_sum_monotone (m q n : ℕ) (a : ℕ → R) :
    recurrentSum m q n a =
      ∑ N : {N : Fin m → ℕ // Monotone N ∧ ∀ i, q ≤ N i ∧ N i ≤ n},
        ∏ i : Fin m, a (N.1 i) := by
  induction m generalizing n with
  | zero =>
    let e0 : {N : Fin 0 → ℕ // Monotone N ∧ ∀ i, q ≤ N i ∧ N i ≤ n} :=
      ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    have huniv :
        (Finset.univ : Finset {N : Fin 0 → ℕ // Monotone N ∧ ∀ i, q ≤ N i ∧ N i ≤ n}) =
          {e0} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (funext fun i ↦ i.elim0)
    rw [recurrentSum_zero, huniv, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    rw [recurrentSum_succ]
    have hmaps :
        ∀ x ∈ (Finset.univ :
            Finset {N : Fin (m + 1) → ℕ // Monotone N ∧ ∀ i, q ≤ N i ∧ N i ≤ n}),
          x.1 (Fin.last m) ∈ Finset.Icc q n := by
      intro x _
      exact Finset.mem_Icc.mpr (x.2.2 (Fin.last m))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [ih k, Finset.mul_sum]
    symm
    refine Finset.sum_bij
      (fun x hx ↦
        ⟨fun i ↦ x.1 i.castSucc,
          fun i j hij ↦ x.2.1 (Fin.castSucc_le_castSucc_iff.mpr hij),
          fun i ↦ by
            dsimp only
            rw [Finset.mem_filter] at hx
            have hle : x.1 i.castSucc ≤ x.1 (Fin.last m) := x.2.1 (Fin.le_last i.castSucc)
            exact ⟨(x.2.2 i.castSucc).1, by omega⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        rw [Finset.mem_filter] at hx₁ hx₂
        have hfun := congrArg Subtype.val heq
        refine Subtype.ext (funext fun i ↦ ?_)
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · omega
        · exact congrFun hfun j)
      (fun y _ ↦ by
        refine ⟨⟨Fin.snoc y.1 k, ?_, ?_⟩, ?_, ?_⟩
        · intro i j
          induction j using Fin.lastCases with
          | last =>
            induction i using Fin.lastCases with
            | last => intro _; simp
            | cast i' => intro _; simp [(y.2.2 i').2]
          | cast j' =>
            induction i using Fin.lastCases with
            | last =>
              intro hij
              exfalso
              have hj' := j'.isLt
              rw [Fin.le_def, Fin.val_last, Fin.val_castSucc] at hij
              omega
            | cast i' =>
              intro hij
              simp only [Fin.snoc_castSucc]
              exact y.2.1 (Fin.castSucc_le_castSucc_iff.mp hij)
        · intro i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · simp [hk.1, hk.2]
          · simp only [Fin.snoc_castSucc]
            exact ⟨(y.2.2 i').1, (y.2.2 i').2.trans hk.2⟩
        · simp
        · refine Subtype.ext (funext fun i ↦ ?_)
          simp)
      (fun x hx ↦ by
        dsimp only
        rw [Finset.mem_filter] at hx
        rw [Fin.prod_univ_castSucc, hx.2, mul_comm])

/-- Scaling a sequence by a constant $c$ in a commutative semiring scales `symmMultipleSum m q n`
by $c^m$. -/
theorem symmMultipleSum_const_mul (c : R) (m q n : ℕ) (a : ℕ → R) :
    symmMultipleSum m q n (fun k ↦ c * a k) = c ^ m * symmMultipleSum m q n a := by
  rw [symmMultipleSum_eq_sum_strictMono, symmMultipleSum_eq_sum_strictMono, Finset.mul_sum]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Scaling a sequence by a constant $c$ in a commutative semiring scales `recurrentSum m q n`
by $c^m$. -/
theorem recurrentSum_const_mul (c : R) (m q n : ℕ) (a : ℕ → R) :
    recurrentSum m q n (fun k ↦ c * a k) = c ^ m * recurrentSum m q n a := by
  rw [recurrentSum_eq_sum_monotone, recurrentSum_eq_sum_monotone, Finset.mul_sum]
  refine Finset.sum_congr rfl fun N _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end CommSemiring

end Papers.arxiv_2102_00821

end
