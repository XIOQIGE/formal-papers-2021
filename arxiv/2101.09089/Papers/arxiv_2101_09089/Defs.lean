module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Recurrent Sums and
   Partition Identities", arXiv:2101.09089 (v1), https://arxiv.org/abs/2101.09089, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.167-199. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Recurrent Sums and Partition Multiplicity Definitions

This module defines the core objects of Roudy El Haddad, *Recurrent Sums and Partition Identities*
(`arXiv:2101.09089v1`): general and equal-sequence recurrent sums, inverted and partial nested sums,
Horner-factored variation expressions, and the multiplicity-vector equivalence for integer
partitions on Mathlib's `Nat.Partition`.

## Main declarations

- `Papers.arxiv_2101_09089.recurrentSum`: general recurrent sum $R_{m, q, n}$ of order $m$
  over $[q, n]$ for sequences $a_{(1)}, \dots, a_{(m)}$ (Eqs. (1) and (3)).
- `Papers.arxiv_2101_09089.sameRecurrentSum`: equal-sequence recurrent sum $\hat{R}_{m, q, n}$
  (Eq. (2)).
- `Papers.arxiv_2101_09089.recurrentSum_eq_sum_monotone`: identification of `recurrentSum` with
  the sum over non-decreasing tuples $q \le N_1 \le \dots \le N_m \le n$.
- `Papers.arxiv_2101_09089.invRecurrentSum`: inverted recurrent sum
  $\sum_{N_1=q}^n a_{(1);N_1} \cdots \sum_{N_m=N_{m-1}}^n a_{(m);N_m}$.
- `Papers.arxiv_2101_09089.outerRecurrentSum`: nested outer recurrent sum applied to an inner
  function of the innermost upper bound.
- `Papers.arxiv_2101_09089.hornerVariation`, `Papers.arxiv_2101_09089.hornerVariationFrom`:
  recursive Horner-factored variation expressions.
- `Papers.arxiv_2101_09089.partitionEquivMultiplicityVec`,
  `Papers.arxiv_2101_09089.partCount_eq_zero_of_gt`,
  `Papers.arxiv_2101_09089.sum_mul_partCount`,
  `Papers.arxiv_2101_09089.sum_partCount`: canonical multiplicity-vector API for `Nat.Partition`.

## Source correspondence

- `Recurrent_Sums.tex` (`arXiv:2101.09089v1`):
  - Section 1 (``), Eqs. (``), (``), Eq. (3)
  - Section 4.1 Definition (L659–681)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_09089

section RecurrentSums

variable {R : Type*} [CommSemiring R]

/-- The general recurrent sum of order `m` on `[q, n]` for the family of sequences `a`:
$R_{0, q, n} = 1$ and $R_{m+1, q, n} = \sum_{N=q}^n a_{(m+1); N} R_{m, q, N}$.
Here `a k N` denotes the $N$-th term of the $k$-th sequence $a_{(k); N}$ for $1 \le k \le m$. -/
def recurrentSum (a : ℕ → ℕ → R) : ℕ → ℕ → ℕ → R
  | 0, _, _ => 1
  | m + 1, q, n => ∑ N ∈ Finset.Icc q n, a (m + 1) N * recurrentSum a m q N

/-- Definitional recursion equation for `recurrentSum`. -/
theorem recurrentSum_def (a : ℕ → ℕ → R) (m q n : ℕ) :
    recurrentSum a m q n =
      match m with
      | 0 => 1
      | m' + 1 => ∑ N ∈ Finset.Icc q n, a (m' + 1) N * recurrentSum a m' q N := by
  cases m <;> rfl

/-- A recurrent sum of order `0` is identically `1`. -/
@[simp]
theorem recurrentSum_zero (a : ℕ → ℕ → R) (q n : ℕ) : recurrentSum a 0 q n = 1 := by rfl

/-- Recursive step for `recurrentSum`. -/
@[simp]
theorem recurrentSum_succ (a : ℕ → ℕ → R) (m q n : ℕ) :
    recurrentSum a (m + 1) q n = ∑ N ∈ Finset.Icc q n, a (m + 1) N * recurrentSum a m q N := by rfl

/-- Order-1 recurrent sum reduces to a single sum over `[q, n]`. -/
theorem recurrentSum_one (a : ℕ → ℕ → R) (q n : ℕ) :
    recurrentSum a 1 q n = ∑ N ∈ Finset.Icc q n, a 1 N := by
  simp

/-- Order-2 recurrent sum expands as a nested double sum over `[q, n]`. -/
theorem recurrentSum_two (a : ℕ → ℕ → R) (q n : ℕ) :
    recurrentSum a 2 q n = ∑ N₂ ∈ Finset.Icc q n, a 2 N₂ * ∑ N₁ ∈ Finset.Icc q N₂, a 1 N₁ := by
  simp

/-- Congruence of `recurrentSum` in the sequence family on `[1, m] × [q, n]`. -/
theorem recurrentSum_congr {a b : ℕ → ℕ → R} {m q n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 m, ∀ N ∈ Finset.Icc q n, a k N = b k N) :
    recurrentSum a m q n = recurrentSum b m q n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    simp only [recurrentSum_succ]
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    have h1 : a (m + 1) N = b (m + 1) N :=
      h (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, le_rfl⟩) N hN
    have h2 : recurrentSum a m q N = recurrentSum b m q N :=
      ih fun k hk M hM ↦ h k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        le_trans (Finset.mem_Icc.mp hk).2 (Nat.le_succ m)⟩) M
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hM).1,
          le_trans (Finset.mem_Icc.mp hM).2 (Finset.mem_Icc.mp hN).2⟩)
    rw [h1, h2]

/-- A recurrent sum of positive order vanishes when the upper bound is strictly below the lower
bound. -/
theorem recurrentSum_of_lt (a : ℕ → ℕ → R) {m q n : ℕ} (hm : 1 ≤ m) (h : n < q) :
    recurrentSum a m q n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp [Finset.Icc_eq_empty_of_lt h]

/-- At `n = q`, the recurrent sum collapses to the product $\prod_{k=1}^m a_{(k); q}$. -/
theorem recurrentSum_self (a : ℕ → ℕ → R) (m q : ℕ) :
    recurrentSum a m q q = ∏ k ∈ Finset.Icc 1 m, a k q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [recurrentSum_succ, Finset.Icc_self, Finset.sum_singleton, ih,
      Finset.prod_Icc_succ_top (Nat.succ_pos m), mul_comm]

/-- Ring homomorphism compatibility of `recurrentSum`. -/
theorem map_recurrentSum {S : Type*} [CommSemiring S] (f : R →+* S) (a : ℕ → ℕ → R)
    (m q n : ℕ) :
    f (recurrentSum a m q n) = recurrentSum (fun k N ↦ f (a k N)) m q n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    simp only [recurrentSum_succ, map_sum, map_mul, ih]

private def monotoneFinZeroEquiv (q n : ℕ) :
    {f : Fin 0 → Finset.Icc q n // Monotone f} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0⟩
  left_inv _ := Subtype.ext (funext fun i ↦ i.elim0)
  right_inv _ := rfl

private def monotoneFinSuccEquiv (m q n : ℕ) :
    {f : Fin (m + 1) → Finset.Icc q n // Monotone f} ≃
      Σ N : Finset.Icc q n, {g : Fin m → Finset.Icc q N.1 // Monotone g} where
  toFun f :=
    ⟨f.1 (Fin.last m),
      ⟨fun i ↦ ⟨(f.1 i.castSucc).1,
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (f.1 i.castSucc).2).1,
          f.2 (Fin.le_last i.castSucc)⟩⟩,
       fun _ _ hij ↦ f.2 (Fin.castSucc_le_castSucc_iff.mpr hij)⟩⟩
  invFun p :=
    ⟨fun i ↦ if h : i.1 < m then
        ⟨(p.2.1 ⟨i.1, h⟩).1,
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (p.2.1 ⟨i.1, h⟩).2).1,
            le_trans (Finset.mem_Icc.mp (p.2.1 ⟨i.1, h⟩).2).2 (Finset.mem_Icc.mp p.1.2).2⟩⟩
      else p.1,
      fun i j hij ↦ by
        dsimp only
        split_ifs with hi hj hj
        · exact p.2.2 (show (⟨i.1, hi⟩ : Fin m) ≤ ⟨j.1, hj⟩ from hij)
        · exact (Finset.mem_Icc.mp (p.2.1 ⟨i.1, hi⟩).2).2
        · omega
        · exact le_rfl⟩
  left_inv f := by
    apply Subtype.ext; funext i
    dsimp only
    split_ifs with hi
    · rfl
    · have him : i = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
      subst him; rfl
  right_inv p := by
    rcases p with ⟨N, ⟨g, hg⟩⟩
    have haux : ∀ (M : ↥(Finset.Icc q n)) (_ : M = N)
        (x : {h : Fin m → ↥(Finset.Icc q M.1) // Monotone h}),
        (∀ i, (x.1 i).1 = (g i).1) →
        (⟨M, x⟩ : Σ M : ↥(Finset.Icc q n), {h : Fin m → ↥(Finset.Icc q M.1) // Monotone h}) =
          ⟨N, ⟨g, hg⟩⟩ := by
      rintro _ rfl ⟨h, _⟩ hx
      congr 1; apply Subtype.ext; funext i; exact Subtype.ext (hx i)
    exact haux _ (dite_eq_right (lt_irrefl m)) _ (fun i ↦ by simp [Fin.is_lt])

/-- Equivalence between `recurrentSum` and the sum over non-decreasing tuples
$q \le N_1 \le \dots \le N_m \le n$. -/
theorem recurrentSum_eq_sum_monotone (a : ℕ → ℕ → R) (m q n : ℕ) :
    recurrentSum a m q n =
      ∑ f : {f : Fin m → Finset.Icc q n // Monotone f}, ∏ i : Fin m, a (i.1 + 1) (f.1 i).1 := by
  induction m generalizing n with
  | zero =>
    rw [recurrentSum_zero, Fintype.sum_equiv (monotoneFinZeroEquiv q n) _ (fun _ ↦ (1 : R))
      (fun _ ↦ by simp)]
    simp
  | succ m ih =>
    rw [recurrentSum_succ, ← Finset.sum_coe_sort (Finset.Icc q n)]
    symm
    rw [Fintype.sum_equiv (monotoneFinSuccEquiv m q n) _
      (fun p ↦ a (m + 1) p.1.1 * ∏ i : Fin m, a (i.1 + 1) (p.2.1 i).1)]
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun N _ ↦ ?_
      dsimp only
      rw [← Finset.mul_sum, ← ih N.1]
    · intro f
      rw [Fin.prod_univ_castSucc, mul_comm]
      rfl

/-- The equal-sequence recurrent sum $\hat{R}_{m, q, n}$ of order `m` on `[q, n]` for a single
sequence `a`. -/
def sameRecurrentSum (a : ℕ → R) (m q n : ℕ) : R :=
  recurrentSum (fun _ ↦ a) m q n

/-- Definitional unfolding of `sameRecurrentSum` into `recurrentSum`. -/
theorem sameRecurrentSum_def (a : ℕ → R) (m q n : ℕ) :
    sameRecurrentSum a m q n = recurrentSum (fun _ ↦ a) m q n := by rfl

/-- An equal-sequence recurrent sum of order `0` is `1`. -/
@[simp]
theorem sameRecurrentSum_zero (a : ℕ → R) (q n : ℕ) : sameRecurrentSum a 0 q n = 1 := by rfl

/-- Recursive step for `sameRecurrentSum`. -/
@[simp]
theorem sameRecurrentSum_succ (a : ℕ → R) (m q n : ℕ) :
    sameRecurrentSum a (m + 1) q n =
      ∑ N ∈ Finset.Icc q n, a N * sameRecurrentSum a m q N := by rfl

/-- Order-1 equal-sequence recurrent sum reduces to $\sum_{N=q}^n a_N$. -/
theorem sameRecurrentSum_one (a : ℕ → R) (q n : ℕ) :
    sameRecurrentSum a 1 q n = ∑ N ∈ Finset.Icc q n, a N := by
  simp

/-- Order-2 equal-sequence recurrent sum expands as a nested double sum. -/
theorem sameRecurrentSum_two (a : ℕ → R) (q n : ℕ) :
    sameRecurrentSum a 2 q n =
      ∑ N₂ ∈ Finset.Icc q n, a N₂ * ∑ N₁ ∈ Finset.Icc q N₂, a N₁ := by
  simp

/-- At `n = q`, the equal-sequence recurrent sum equals $a_q^m$. -/
theorem sameRecurrentSum_self (a : ℕ → R) (m q : ℕ) :
    sameRecurrentSum a m q q = a q ^ m := by
  rw [sameRecurrentSum_def, recurrentSum_self, Finset.prod_const, Nat.card_Icc]
  simp

/-- An equal-sequence recurrent sum of positive order vanishes when `n < q`. -/
theorem sameRecurrentSum_of_lt (a : ℕ → R) {m q n : ℕ} (hm : 1 ≤ m) (h : n < q) :
    sameRecurrentSum a m q n = 0 :=
  recurrentSum_of_lt (fun _ ↦ a) hm h

/-- Ring homomorphism compatibility of `sameRecurrentSum`. -/
theorem map_sameRecurrentSum {S : Type*} [CommSemiring S] (f : R →+* S) (a : ℕ → R)
    (m q n : ℕ) :
    f (sameRecurrentSum a m q n) = sameRecurrentSum (fun N ↦ f (a N)) m q n :=
  map_recurrentSum f (fun _ ↦ a) m q n

/-- Equivalence between `sameRecurrentSum` and the sum over non-decreasing tuples. -/
theorem sameRecurrentSum_eq_sum_monotone (a : ℕ → R) (m q n : ℕ) :
    sameRecurrentSum a m q n =
      ∑ f : {f : Fin m → Finset.Icc q n // Monotone f}, ∏ i : Fin m, a (f.1 i).1 :=
  recurrentSum_eq_sum_monotone (fun _ ↦ a) m q n

/-- Repeated constant sum identity $\sum_{N_m=1}^n \cdots \sum_{N_1=1}^{N_2} 1 = \binom{n+m-1}{m}$
for all $m, n \in \mathbb{N}$. -/
theorem sameRecurrentSum_const_one (m n : ℕ) :
    sameRecurrentSum (fun _ ↦ (1 : R)) m 1 n = ((n + m - 1).choose m : R) := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    induction n with
    | zero =>
      rw [sameRecurrentSum_of_lt _ (Nat.succ_pos m) (by decide : 0 < 1)]
      simp
    | succ n ihn =>
      rw [sameRecurrentSum_succ, Finset.sum_Icc_succ_top (Nat.succ_pos n), one_mul,
        ← sameRecurrentSum_succ, ihn, ih (n + 1)]
      have h1 : n + 1 + (m + 1) - 1 = n + m + 1 := by omega
      have h2 : n + (m + 1) - 1 = n + m := by omega
      have h3 : n + 1 + m - 1 = n + m := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ', Nat.cast_add, add_comm]

/-- Inverted recurrent sum of order `m` on `[q, n]`:
$\sum_{N_1=q}^n a_{(1);N_1} \sum_{N_2=N_1}^n a_{(2);N_2} \cdots
\sum_{N_m=N_{m-1}}^n a_{(m);N_m}$. -/
def invRecurrentSum (a : ℕ → ℕ → R) : ℕ → ℕ → ℕ → R
  | 0, _, _ => 1
  | m + 1, q, n => ∑ N ∈ Finset.Icc q n, a 1 N * invRecurrentSum (fun i ↦ a (i + 1)) m N n

/-- Definitional recursion equation for `invRecurrentSum`. -/
theorem invRecurrentSum_def (a : ℕ → ℕ → R) (m q n : ℕ) :
    invRecurrentSum a m q n =
      match m with
      | 0 => 1
      | m' + 1 => ∑ N ∈ Finset.Icc q n, a 1 N * invRecurrentSum (fun i ↦ a (i + 1)) m' N n := by
  cases m <;> rfl

/-- An inverted recurrent sum of order `0` is `1`. -/
@[simp]
theorem invRecurrentSum_zero (a : ℕ → ℕ → R) (q n : ℕ) : invRecurrentSum a 0 q n = 1 := by rfl

/-- Recursive step for `invRecurrentSum`. -/
@[simp]
theorem invRecurrentSum_succ (a : ℕ → ℕ → R) (m q n : ℕ) :
    invRecurrentSum a (m + 1) q n =
      ∑ N ∈ Finset.Icc q n, a 1 N * invRecurrentSum (fun i ↦ a (i + 1)) m N n := by rfl

/-- Order-1 inverted recurrent sum reduces to $\sum_{N=q}^n a_{(1); N}$. -/
theorem invRecurrentSum_one (a : ℕ → ℕ → R) (q n : ℕ) :
    invRecurrentSum a 1 q n = ∑ N ∈ Finset.Icc q n, a 1 N := by
  simp

/-- Order-2 inverted recurrent sum expands as
$\sum_{N_1=q}^n a_{(1);N_1} \sum_{N_2=N_1}^n a_{(2);N_2}$. -/
theorem invRecurrentSum_two (a : ℕ → ℕ → R) (q n : ℕ) :
    invRecurrentSum a 2 q n =
      ∑ N₁ ∈ Finset.Icc q n, a 1 N₁ * ∑ N₂ ∈ Finset.Icc N₁ n, a 2 N₂ := by
  simp

/-- Congruence of `invRecurrentSum` in the sequence family on `[1, m] × [q, n]`. -/
theorem invRecurrentSum_congr {a b : ℕ → ℕ → R} {m q n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 m, ∀ N ∈ Finset.Icc q n, a k N = b k N) :
    invRecurrentSum a m q n = invRecurrentSum b m q n := by
  induction m generalizing a b q with
  | zero => rfl
  | succ m ih =>
    simp only [invRecurrentSum_succ]
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    have h1 : a 1 N = b 1 N :=
      h 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos m⟩) N hN
    have h2 : invRecurrentSum (fun i ↦ a (i + 1)) m N n =
        invRecurrentSum (fun i ↦ b (i + 1)) m N n :=
      ih fun k hk M hM ↦ h (k + 1)
        (Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_right (Finset.mem_Icc.mp hk).2 1⟩) M
        (Finset.mem_Icc.mpr ⟨le_trans (Finset.mem_Icc.mp hN).1 (Finset.mem_Icc.mp hM).1,
          (Finset.mem_Icc.mp hM).2⟩)
    rw [h1, h2]

/-- Outer nested recurrent sum of depth `d` on `[q, n]` applied to an inner function `g` of the
innermost summation variable. -/
def outerRecurrentSum (a : ℕ → ℕ → R) (q : ℕ) (g : ℕ → R) : ℕ → ℕ → R
  | 0, n => g n
  | d + 1, n => ∑ N ∈ Finset.Icc q n, a (d + 1) N * outerRecurrentSum a q g d N

/-- Definitional recursion equation for `outerRecurrentSum`. -/
theorem outerRecurrentSum_def (a : ℕ → ℕ → R) (q : ℕ) (g : ℕ → R) (d n : ℕ) :
    outerRecurrentSum a q g d n =
      match d with
      | 0 => g n
      | d' + 1 => ∑ N ∈ Finset.Icc q n, a (d' + 1) N * outerRecurrentSum a q g d' N := by
  cases d <;> rfl

/-- Depth-0 `outerRecurrentSum` evaluates `g` at `n`. -/
@[simp]
theorem outerRecurrentSum_zero (a : ℕ → ℕ → R) (q : ℕ) (g : ℕ → R) (n : ℕ) :
    outerRecurrentSum a q g 0 n = g n := by rfl

/-- Recursive step for `outerRecurrentSum`. -/
@[simp]
theorem outerRecurrentSum_succ (a : ℕ → ℕ → R) (q : ℕ) (g : ℕ → R) (d n : ℕ) :
    outerRecurrentSum a q g (d + 1) n =
      ∑ N ∈ Finset.Icc q n, a (d + 1) N * outerRecurrentSum a q g d N := by rfl

/-- Congruence of `outerRecurrentSum` in the inner function `g` on `[q, n]` (and at `n` when
`d = 0`). -/
theorem outerRecurrentSum_congr_inner {a : ℕ → ℕ → R} {q d n : ℕ} {g₁ g₂ : ℕ → R}
    (h : ∀ N, (d = 0 → N = n) → (1 ≤ d → N ∈ Finset.Icc q n) → g₁ N = g₂ N) :
    outerRecurrentSum a q g₁ d n = outerRecurrentSum a q g₂ d n := by
  induction d generalizing n with
  | zero => exact h n (fun _ ↦ rfl) (fun h1 ↦ absurd h1 (by decide))
  | succ d ih =>
    simp only [outerRecurrentSum_succ]
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    congr 1
    exact ih fun M hM0 hM1 ↦ h M (fun h0 ↦ absurd h0 (Nat.succ_ne_zero d)) (fun _ ↦ by
      cases d with
      | zero => rw [hM0 rfl]; exact hN
      | succ d' =>
        have hM := hM1 (Nat.succ_pos d')
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hM).1,
          le_trans (Finset.mem_Icc.mp hM).2 (Finset.mem_Icc.mp hN).2⟩)

/-- Splitting a recurrent sum of order `m` into `m - p` outer sums over an inner recurrent sum of
order `p`. -/
theorem outerRecurrentSum_recurrentSum (a : ℕ → ℕ → R) {m p : ℕ} (hpm : p ≤ m) (q n : ℕ) :
    outerRecurrentSum (fun i ↦ a (i + p)) q (fun N ↦ recurrentSum a p q N) (m - p) n =
      recurrentSum a m q n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpm
  clear hpm
  rw [Nat.add_sub_cancel_left]
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    rw [outerRecurrentSum_succ, ← Nat.add_assoc, recurrentSum_succ]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [show d + 1 + p = p + d + 1 by omega, ih N]

/-- Recursive Horner-factored variation expression of order `m`:
$H_0 = R_{0, q, n}$ and $H_{m+1} = a_{(m+1); n+1} H_m + R_{m+1, q, n}$. -/
def hornerVariation (a : ℕ → ℕ → R) (q n : ℕ) : ℕ → R
  | 0 => recurrentSum a 0 q n
  | m + 1 => a (m + 1) (n + 1) * hornerVariation a q n m + recurrentSum a (m + 1) q n

/-- Definitional recursion equation for `hornerVariation`. -/
theorem hornerVariation_def (a : ℕ → ℕ → R) (q n m : ℕ) :
    hornerVariation a q n m =
      match m with
      | 0 => recurrentSum a 0 q n
      | m' + 1 => a (m' + 1) (n + 1) * hornerVariation a q n m' +
          recurrentSum a (m' + 1) q n := by
  cases m <;> rfl

/-- Base case `hornerVariation a q n 0 = 1`. -/
@[simp]
theorem hornerVariation_zero (a : ℕ → ℕ → R) (q n : ℕ) : hornerVariation a q n 0 = 1 := by rfl

/-- Recursive step for `hornerVariation`. -/
@[simp]
theorem hornerVariation_succ (a : ℕ → ℕ → R) (q n m : ℕ) :
    hornerVariation a q n (m + 1) =
      a (m + 1) (n + 1) * hornerVariation a q n m + recurrentSum a (m + 1) q n := by rfl

/-- Partial Horner-factored variation expression starting from order `p` for `d` additional steps:
$H^{(p)}_0 = R_{p, q, n+1}$ and $H^{(p)}_{d+1} = a_{(p+d+1); n+1} H^{(p)}_d + R_{p+d+1, q, n}$. -/
def hornerVariationFrom (a : ℕ → ℕ → R) (q n p : ℕ) : ℕ → R
  | 0 => recurrentSum a p q (n + 1)
  | d + 1 =>
    a (p + d + 1) (n + 1) * hornerVariationFrom a q n p d + recurrentSum a (p + d + 1) q n

/-- Definitional recursion equation for `hornerVariationFrom`. -/
theorem hornerVariationFrom_def (a : ℕ → ℕ → R) (q n p d : ℕ) :
    hornerVariationFrom a q n p d =
      match d with
      | 0 => recurrentSum a p q (n + 1)
      | d' + 1 => a (p + d' + 1) (n + 1) * hornerVariationFrom a q n p d' +
          recurrentSum a (p + d' + 1) q n := by
  cases d <;> rfl

/-- Base case `hornerVariationFrom a q n p 0 = recurrentSum a p q (n + 1)`. -/
@[simp]
theorem hornerVariationFrom_zero (a : ℕ → ℕ → R) (q n p : ℕ) :
    hornerVariationFrom a q n p 0 = recurrentSum a p q (n + 1) := by rfl

/-- Recursive step for `hornerVariationFrom`. -/
@[simp]
theorem hornerVariationFrom_succ (a : ℕ → ℕ → R) (q n p d : ℕ) :
    hornerVariationFrom a q n p (d + 1) =
      a (p + d + 1) (n + 1) * hornerVariationFrom a q n p d +
        recurrentSum a (p + d + 1) q n := by rfl

end RecurrentSums

section PartitionMultiplicity

/-- Any element strictly larger than `m` has multiplicity `0` in a partition of `m`. -/
theorem partCount_eq_zero_of_gt {m : ℕ} (p : Nat.Partition m) {i : ℕ} (hi : m < i) :
    p.parts.count i = 0 :=
  Multiset.count_eq_zero.mpr fun hmem ↦ not_le_of_gt hi (Nat.Partition.le_of_mem_parts hmem)

private theorem partCount_zero {m : ℕ} (p : Nat.Partition m) : p.parts.count 0 = 0 :=
  Multiset.count_eq_zero.mpr fun hmem ↦ (p.parts_pos hmem).false

private theorem mem_Icc_of_mem_parts {m : ℕ} {p : Nat.Partition m} {i : ℕ} (hi : i ∈ p.parts) :
    i ∈ Finset.Icc 1 m :=
  Finset.mem_Icc.mpr ⟨p.parts_pos hi, Nat.Partition.le_of_mem_parts hi⟩

/-- The weighted multiplicity sum of any partition of `m` equals `m`:
$\sum_{i=1}^m i \cdot y_i = m$. -/
theorem sum_mul_partCount {m : ℕ} (p : Nat.Partition m) :
    ∑ i ∈ Finset.Icc 1 m, i * p.parts.count i = m := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 m := fun i hi ↦
    mem_Icc_of_mem_parts (Multiset.mem_toFinset.mp hi)
  rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
    simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi)])]
  have hsum : ∑ i ∈ p.parts.toFinset, i * p.parts.count i = p.parts.sum := by
    rw [Finset.sum_multiset_count_of_subset p.parts p.parts.toFinset Finset.Subset.rfl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [smul_eq_mul, mul_comm]
  rw [hsum, p.parts_sum]

/-- The sum of multiplicities of a partition of `m` equals its number of parts (length). -/
theorem sum_partCount {m : ℕ} (p : Nat.Partition m) :
    ∑ i ∈ Finset.Icc 1 m, p.parts.count i = p.parts.card := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 m := fun i hi ↦
    mem_Icc_of_mem_parts (Multiset.mem_toFinset.mp hi)
  rw [← Finset.sum_subset hsub (fun i _ hi ↦
    Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi)),
    Multiset.toFinset_sum_count_eq]

/-- Every partition of `0` has empty multiset of parts. -/
theorem partition_zero_parts (p : Nat.Partition 0) : p.parts = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro i hi
  have h1 := p.parts_pos hi
  have h2 := Nat.Partition.le_of_mem_parts hi
  omega

/-- Canonical equivalence between `Nat.Partition m` and multiplicity vectors
$(y_1, \dots, y_m) \in \mathbb{N}^m$ satisfying $\sum_{i=1}^m i y_i = m$. -/
def partitionEquivMultiplicityVec (m : ℕ) :
    Nat.Partition m ≃ {y : Fin m → ℕ // ∑ i : Fin m, (i.1 + 1) * y i = m} where
  toFun p :=
    ⟨fun i ↦ p.parts.count (i.1 + 1), by
      trans ∑ i ∈ Finset.Icc 1 m, i * p.parts.count i
      · refine Finset.sum_bij (fun (i : Fin m) _ ↦ i.1 + 1)
          (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.2⟩)
          (fun i₁ _ i₂ _ h12 ↦ Fin.ext (by omega))
          (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
            by have := Finset.mem_Icc.mp hk; dsimp; omega⟩)
          (fun _ _ ↦ rfl)
      · exact sum_mul_partCount p⟩
  invFun y :=
    { parts := ∑ i : Fin m, Multiset.replicate (y.1 i) (i.1 + 1)
      parts_pos := fun {k} hk ↦ by
        rw [Multiset.mem_sum] at hk
        obtain ⟨i, _, hi⟩ := hk
        rw [Multiset.mem_replicate] at hi
        omega
      parts_sum := by
        rw [Multiset.sum_sum]
        simp only [Multiset.sum_replicate, smul_eq_mul]
        simpa [mul_comm] using y.2 }
  left_inv p := by
    apply Nat.Partition.ext
    ext k
    dsimp only
    rw [Multiset.count_sum']
    by_cases hk : 1 ≤ k ∧ k ≤ m
    · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin m)]
      · have hkeq : (⟨k - 1, by omega⟩ : Fin m).1 + 1 = k := by dsimp; omega
        simp [hkeq]
      · intro i _ hi
        have hne : i.1 + 1 ≠ k := fun h ↦ hi (Fin.ext (by dsimp; omega))
        simp [Multiset.count_replicate, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hc0 : p.parts.count k = 0 := by
        by_cases hk0 : k = 0
        · subst hk0; exact partCount_zero p
        · exact partCount_eq_zero_of_gt p (by omega)
      rw [hc0]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : i.1 + 1 ≠ k := fun h ↦ hk ⟨by omega, by omega⟩
      simp [Multiset.count_replicate, hne]
  right_inv y := by
    apply Subtype.ext; funext i
    dsimp only
    rw [Multiset.count_sum', Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Multiset.count_replicate, Fin.val_inj, hji]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Forward evaluation of `partitionEquivMultiplicityVec`. -/
@[simp]
theorem partitionEquivMultiplicityVec_apply (m : ℕ) (p : Nat.Partition m) (i : Fin m) :
    (partitionEquivMultiplicityVec m p).1 i = p.parts.count (i.1 + 1) := by rfl

/-- Multiplicity evaluation on the inverse of `partitionEquivMultiplicityVec`. -/
@[simp]
theorem partitionEquivMultiplicityVec_symm_count (m : ℕ)
    (y : {y : Fin m → ℕ // ∑ i : Fin m, (i.1 + 1) * y i = m}) (i : Fin m) :
    ((partitionEquivMultiplicityVec m).symm y).parts.count (i.1 + 1) = y.1 i := by
  rw [← partitionEquivMultiplicityVec_apply]
  exact congrFun (congrArg Subtype.val ((partitionEquivMultiplicityVec m).apply_symm_apply y)) i

end PartitionMultiplicity

end Papers.arxiv_2101_09089
