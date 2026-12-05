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

public import Papers.arxiv_2101_09089.Defs
import Mathlib.Tactic.Ring

/-!
# Variation Formulas for Recurrent Sums

This module formalizes the variation formulas for general and equal-sequence recurrent sums from
Roudy El Haddad, *Recurrent Sums and Partition Identities* (`arXiv:2101.09089v1`), expressing
$R_{m, q, n+1}$ and $R_{m, q, n+1} - R_{m, q, n}$ in terms of lower-order recurrent sums over
$[q, n]$ both in explicit product-sum form and in recursive Horner-factored form, together with
partial-order truncations starting at an intermediate order $p \le m$.

## Main declarations

- `Papers.arxiv_2101_09089.recurrentSum_succ_succ_top`: one-step upper-bound recurrence
  $R_{m+1, q, n+1} = a_{(m+1); n+1} R_{m, q, n+1} + R_{m+1, q, n}$.
- `Papers.arxiv_2101_09089.recurrentSum_variation`,
  `Papers.arxiv_2101_09089.sameRecurrentSum_variation`: full variation expansion of
  $R_{m, q, n+1}$ and $\hat{R}_{m, q, n+1}$ in terms of orders $0, \dots, m$ on $[q, n]$.
- `Papers.arxiv_2101_09089.recurrentSum_variation_tail_one`: specialization when
  $a_{(2)}, \dots, a_{(m)}$ equal $1$ on $[q, n + 1]$.
- `Papers.arxiv_2101_09089.recurrentSum_eq_hornerVariation`,
  `Papers.arxiv_2101_09089.recurrentSum_sub_eq_hornerVariation`,
  `Papers.arxiv_2101_09089.sameRecurrentSum_eq_hornerVariation`,
  `Papers.arxiv_2101_09089.sameRecurrentSum_sub_eq_hornerVariation`: recursive Horner-factored
  variation formulas.
- `Papers.arxiv_2101_09089.recurrentSum_variation_from`,
  `Papers.arxiv_2101_09089.sameRecurrentSum_variation_from`,
  `Papers.arxiv_2101_09089.recurrentSum_variation_from_tail_one`: partial variation formulas
  truncating at an arbitrary lower order $p \le m$.
- `Papers.arxiv_2101_09089.recurrentSum_eq_hornerVariationFrom`,
  `Papers.arxiv_2101_09089.sameRecurrentSum_eq_hornerVariationFrom`: partial recursive
  Horner-factored variation formulas starting at order $p \le m$.

## Source correspondence

- `Recurrent_Sums.tex` (`arXiv:2101.09089v1`):
  - Section 2 (``): Lemma 2.1, Theorems 2.1–2.4, Corollaries 2.1–2.4
    (``, ``, ``,
    ``), unnumbered Remarks (L239–245 and `` at
    L406–413), and Examples 2.1–2.6 (L135–453).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_09089

section Semiring

variable {R : Type*} [CommSemiring R]

/-- One-step upper-bound recurrence for a recurrent sum: for `q ≤ n + 1`,
$R_{m+1, q, n+1} = a_{(m+1); n+1} R_{m, q, n+1} + R_{m+1, q, n}$. -/
theorem recurrentSum_succ_succ_top (a : ℕ → ℕ → R) (m : ℕ) {q n : ℕ} (hqn : q ≤ n + 1) :
    recurrentSum a (m + 1) q (n + 1) =
      a (m + 1) (n + 1) * recurrentSum a m q (n + 1) + recurrentSum a (m + 1) q n := by
  rw [recurrentSum_succ, Finset.sum_Icc_succ_top hqn, ← recurrentSum_succ, add_comm]

/-- Full variation formula expressing $R_{m, q, n+1}$ as a linear combination of lower-order
recurrent sums $R_{k, q, n}$ ($0 \le k \le m$) weighted by products of top-point sequence values
$\prod_{j=0}^{m-k-1} a_{(m-j); n+1}$. -/
theorem recurrentSum_variation (a : ℕ → ℕ → R) (m : ℕ) {q n : ℕ} (hqn : q ≤ n + 1) :
    recurrentSum a m q (n + 1) =
      ∑ k ∈ Finset.range (m + 1),
        (∏ j ∈ Finset.range (m - k), a (m - j) (n + 1)) * recurrentSum a k q n := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [recurrentSum_succ_succ_top a m hqn, ih, Finset.mul_sum, Finset.sum_range_succ _ (m + 1)]
    simp only [Nat.sub_self, Finset.range_zero, Finset.prod_empty, one_mul]
    refine congrArg (· + recurrentSum a (m + 1) q n) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : m + 1 - k = (m - k) + 1 := by omega
    rw [hsub, Finset.prod_range_succ', Nat.sub_zero, mul_comm _ (a (m + 1) (n + 1)), ← mul_assoc]
    refine congrArg (fun p ↦ a (m + 1) (n + 1) * p * recurrentSum a k q n)
      (Finset.prod_congr rfl fun j _ ↦ ?_)
    rw [Nat.succ_sub_succ_eq_sub]

/-- Equal-sequence variation formula expressing $\hat{R}_{m, q, n+1}$ as
$\sum_{k=0}^m a_{n+1}^{m-k} \hat{R}_{k, q, n}$ for `q ≤ n + 1`. -/
theorem sameRecurrentSum_variation (a : ℕ → R) (m : ℕ) {q n : ℕ} (hqn : q ≤ n + 1) :
    sameRecurrentSum a m q (n + 1) =
      ∑ k ∈ Finset.range (m + 1), a (n + 1) ^ (m - k) * sameRecurrentSum a k q n := by
  rw [sameRecurrentSum_def, recurrentSum_variation _ m hqn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_const, Finset.card_range, ← sameRecurrentSum_def]

/-- Specialization of the variation formula when the sequences $a_{(2)}, \dots, a_{(m)}$ are
identically `1` on `[q, n + 1]`: for `1 ≤ m` and `q ≤ n + 1`,
$R_{m, q, n+1} = \sum_{k=1}^m R_{k, q, n} + a_{(1); n+1}$. -/
theorem recurrentSum_variation_tail_one (a : ℕ → ℕ → R) {m q n : ℕ} (hm : 1 ≤ m)
    (hqn : q ≤ n + 1) (ha : ∀ k ∈ Finset.Icc 2 m, ∀ N ∈ Finset.Icc q (n + 1), a k N = 1) :
    recurrentSum a m q (n + 1) =
      (∑ k ∈ Finset.Icc 1 m, recurrentSum a k q n) + a 1 (n + 1) := by
  have hn_mem : n + 1 ∈ Finset.Icc q (n + 1) := Finset.mem_Icc.mpr ⟨hqn, le_rfl⟩
  rw [recurrentSum_variation a m hqn, Finset.sum_range_succ']
  have h1 :
      (∑ k ∈ Finset.range m,
          (∏ j ∈ Finset.range (m - (k + 1)), a (m - j) (n + 1)) * recurrentSum a (k + 1) q n) =
        ∑ k ∈ Finset.Icc 1 m, recurrentSum a k q n := by
    have hrange_eq : Finset.Icc 1 m = (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun hk ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
    rw [hrange_eq, Finset.sum_map]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    dsimp only [Function.Embedding.coeFn_mk]
    have hprod : ∏ j ∈ Finset.range (m - (k + 1)), a (m - j) (n + 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj' : j < m - (k + 1) := Finset.mem_range.mp hj
      exact ha (m - j) (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m j⟩) (n + 1) hn_mem
    rw [hprod, one_mul]
  have h0 :
      (∏ j ∈ Finset.range (m - 0), a (m - j) (n + 1)) * recurrentSum a 0 q n = a 1 (n + 1) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.sub_zero, recurrentSum_zero, mul_one, Finset.prod_range_succ,
      Nat.add_sub_cancel_left]
    have hprod : ∏ j ∈ Finset.range m', a (m' + 1 - j) (n + 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj' : j < m' := Finset.mem_range.mp hj
      exact ha (m' + 1 - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (n + 1) hn_mem
    rw [hprod, one_mul]
  rw [h1, h0]

/-- Recursive Horner-factored form of the variation identity: for `q ≤ n + 1`,
$R_{m, q, n+1}$ equals `hornerVariation a q n m`. -/
theorem recurrentSum_eq_hornerVariation (a : ℕ → ℕ → R) (m : ℕ) {q n : ℕ} (hqn : q ≤ n + 1) :
    recurrentSum a m q (n + 1) = hornerVariation a q n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [recurrentSum_succ_succ_top a m hqn, ih, hornerVariation_succ]

/-- Equal-sequence recursive Horner-factored variation identity: for `q ≤ n + 1`,
$\hat{R}_{m, q, n+1}$ equals `hornerVariation (fun _ ↦ a) q n m`. -/
theorem sameRecurrentSum_eq_hornerVariation (a : ℕ → R) (m : ℕ) {q n : ℕ} (hqn : q ≤ n + 1) :
    sameRecurrentSum a m q (n + 1) = hornerVariation (fun _ ↦ a) q n m := by
  rw [sameRecurrentSum_def, recurrentSum_eq_hornerVariation _ m hqn]

/-- Partial variation formula expressing $R_{m, q, n+1}$ in terms of $R_{p, q, n+1}$ and
lower-order sums $R_{k, q, n}$ for $p + 1 \le k \le m$, valid for any $p \le m$ and
$q \le n + 1$. -/
theorem recurrentSum_variation_from (a : ℕ → ℕ → R) {m p : ℕ} (hpm : p ≤ m) {q n : ℕ}
    (hqn : q ≤ n + 1) :
    recurrentSum a m q (n + 1) =
      (∑ k ∈ Finset.Icc (p + 1) m,
        (∏ j ∈ Finset.range (m - k), a (m - j) (n + 1)) * recurrentSum a k q n) +
      (∏ j ∈ Finset.range (m - p), a (m - j) (n + 1)) * recurrentSum a p q (n + 1) := by
  rw [recurrentSum_variation a m hqn, recurrentSum_variation a p hqn]
  have hunion : Finset.range (m + 1) = Finset.Icc (p + 1) m ∪ Finset.range (p + 1) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc (p + 1) m) (Finset.range (p + 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := Finset.mem_Icc.mp hk1
    have h2 := Finset.mem_range.mp hk2
    omega
  rw [hunion, Finset.sum_union hdisj, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkp : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : m - k = (m - p) + (p - k) := by omega
  rw [hsub, Finset.prod_range_add, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj' : j < p - k := Finset.mem_range.mp hj
  have hidx : m - (m - p + j) = p - j := by omega
  rw [hidx]

/-- Equal-sequence partial variation formula expressing $\hat{R}_{m, q, n+1}$ in terms of
$\hat{R}_{p, q, n+1}$ and $\hat{R}_{k, q, n}$ for $p + 1 \le k \le m$. -/
theorem sameRecurrentSum_variation_from (a : ℕ → R) {m p : ℕ} (hpm : p ≤ m) {q n : ℕ}
    (hqn : q ≤ n + 1) :
    sameRecurrentSum a m q (n + 1) =
      (∑ k ∈ Finset.Icc (p + 1) m, a (n + 1) ^ (m - k) * sameRecurrentSum a k q n) +
      a (n + 1) ^ (m - p) * sameRecurrentSum a p q (n + 1) := by
  rw [sameRecurrentSum_def, recurrentSum_variation_from _ hpm hqn, Finset.prod_const,
    Finset.card_range, ← sameRecurrentSum_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.prod_const, Finset.card_range, ← sameRecurrentSum_def]

/-- Equal-sequence partial variation formula specialized to truncation order $p = 2$ for
$2 \le m$ and $q \le n + 1$. -/
theorem sameRecurrentSum_variation_from_two (a : ℕ → R) {m q n : ℕ} (hm : 2 ≤ m)
    (hqn : q ≤ n + 1) :
    sameRecurrentSum a m q (n + 1) =
      (∑ k ∈ Finset.Icc 3 m, a (n + 1) ^ (m - k) * sameRecurrentSum a k q n) +
      a (n + 1) ^ (m - 2) * sameRecurrentSum a 2 q (n + 1) :=
  sameRecurrentSum_variation_from a hm hqn

/-- Equal-sequence partial variation formula specialized to truncation order $p = m - 2$ for
$2 \le m$ and $q \le n + 1$:
$\hat{R}_{m, q, n+1} = \hat{R}_{m, q, n} + a_{n+1} \hat{R}_{m-1, q, n}
+ a_{n+1}^2 \hat{R}_{m-2, q, n+1}$. -/
theorem sameRecurrentSum_variation_from_sub_two (a : ℕ → R) {m q n : ℕ} (hm : 2 ≤ m)
    (hqn : q ≤ n + 1) :
    sameRecurrentSum a m q (n + 1) =
      sameRecurrentSum a m q n + a (n + 1) * sameRecurrentSum a (m - 1) q n +
        a (n + 1) ^ 2 * sameRecurrentSum a (m - 2) q (n + 1) := by
  rw [sameRecurrentSum_variation_from a (Nat.sub_le m 2) hqn]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsub2 : 2 + d - 2 = d := by omega
  have hsub1 : 2 + d - 1 = d + 1 := by omega
  have hsubd : 2 + d - d = 2 := by omega
  rw [hsub2, hsub1, hsubd]
  have hicc : Finset.Icc (d + 1) (2 + d) = {d + 1, 2 + d} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hicc, Finset.sum_pair (by omega)]
  have hd1 : 2 + d - (d + 1) = 1 := by omega
  rw [hd1, Nat.sub_self, pow_one, pow_zero, one_mul, add_comm (a (n + 1) * _)]

/-- Specialization of the partial variation formula when $a_{(2)}, \dots, a_{(m)}$ equal `1` on
`[q, n + 1]`: for `1 ≤ p`, `p ≤ m`, and `q ≤ n + 1`,
$R_{m, q, n+1} = \sum_{k=p+1}^m R_{k, q, n} + R_{p, q, n+1}$. -/
theorem recurrentSum_variation_from_tail_one (a : ℕ → ℕ → R) {m p q n : ℕ} (hp : 1 ≤ p)
    (hpm : p ≤ m) (hqn : q ≤ n + 1)
    (ha : ∀ k ∈ Finset.Icc 2 m, ∀ N ∈ Finset.Icc q (n + 1), a k N = 1) :
    recurrentSum a m q (n + 1) =
      (∑ k ∈ Finset.Icc (p + 1) m, recurrentSum a k q n) + recurrentSum a p q (n + 1) := by
  have hn_mem : n + 1 ∈ Finset.Icc q (n + 1) := Finset.mem_Icc.mpr ⟨hqn, le_rfl⟩
  rw [recurrentSum_variation_from a hpm hqn]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    have hprod : ∏ j ∈ Finset.range (m - k), a (m - j) (n + 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj' : j < m - k := Finset.mem_range.mp hj
      exact ha (m - j) (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m j⟩) (n + 1) hn_mem
    rw [hprod, one_mul]
  · have hprod : ∏ j ∈ Finset.range (m - p), a (m - j) (n + 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj' : j < m - p := Finset.mem_range.mp hj
      exact ha (m - j) (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m j⟩) (n + 1) hn_mem
    rw [hprod, one_mul]

private theorem hornerVariation_add_eq_hornerVariationFrom (a : ℕ → ℕ → R) {q n : ℕ}
    (hqn : q ≤ n + 1) (p d : ℕ) :
    hornerVariation a q n (p + d) = hornerVariationFrom a q n p d := by
  induction d with
  | zero =>
    rw [Nat.add_zero, hornerVariationFrom_zero, recurrentSum_eq_hornerVariation a p hqn]
  | succ d ih =>
    rw [← Nat.add_assoc, hornerVariation_succ, ih, hornerVariationFrom_succ]

/-- Partial recursive Horner-factored variation formula starting from an arbitrary order `p ≤ m`:
for `q ≤ n + 1`, $R_{m, q, n+1}$ equals `hornerVariationFrom a q n p (m - p)`. -/
theorem recurrentSum_eq_hornerVariationFrom (a : ℕ → ℕ → R) {m p : ℕ} (hpm : p ≤ m) {q n : ℕ}
    (hqn : q ≤ n + 1) :
    recurrentSum a m q (n + 1) = hornerVariationFrom a q n p (m - p) := by
  rw [recurrentSum_eq_hornerVariation a m hqn,
    ← hornerVariation_add_eq_hornerVariationFrom a hqn p (m - p), Nat.add_sub_of_le hpm]

/-- Equal-sequence partial recursive Horner-factored variation formula starting from order
`p ≤ m` for `q ≤ n + 1`. -/
theorem sameRecurrentSum_eq_hornerVariationFrom (a : ℕ → R) {m p : ℕ} (hpm : p ≤ m) {q n : ℕ}
    (hqn : q ≤ n + 1) :
    sameRecurrentSum a m q (n + 1) = hornerVariationFrom (fun _ ↦ a) q n p (m - p) := by
  rw [sameRecurrentSum_def, recurrentSum_eq_hornerVariationFrom _ hpm hqn]

end Semiring

section Ring

variable {R : Type*} [CommRing R]

/-- Order-2 difference variation formula for general sequences: for `q ≤ n + 1`,
$R_{2, q, n+1} - R_{2, q, n} = a_{(2); n+1} \sum_{N_1=q}^n a_{(1); N_1}
+ a_{(2); n+1} a_{(1); n+1}$. -/
theorem recurrentSum_two_sub (a : ℕ → ℕ → R) {q n : ℕ} (hqn : q ≤ n + 1) :
    recurrentSum a 2 q (n + 1) - recurrentSum a 2 q n =
      a 2 (n + 1) * (∑ N₁ ∈ Finset.Icc q n, a 1 N₁) + a 2 (n + 1) * a 1 (n + 1) := by
  rw [recurrentSum_variation a 2 hqn]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.reduceSub, Finset.prod_range_succ, Finset.prod_empty, one_mul,
    recurrentSum_zero, mul_one, recurrentSum_one]
  ring

/-- Order-2 difference variation formula for equal sequences: for `q ≤ n + 1`,
$\hat{R}_{2, q, n+1} - \hat{R}_{2, q, n} = a_{n+1} \sum_{N_1=q}^n a_{N_1} + a_{n+1}^2$. -/
theorem sameRecurrentSum_two_sub (a : ℕ → R) {q n : ℕ} (hqn : q ≤ n + 1) :
    sameRecurrentSum a 2 q (n + 1) - sameRecurrentSum a 2 q n =
      a (n + 1) * (∑ N₁ ∈ Finset.Icc q n, a N₁) + a (n + 1) ^ 2 := by
  rw [sameRecurrentSum_def, sameRecurrentSum_def, recurrentSum_two_sub _ hqn, sq]

/-- Difference form of the recursive Horner-factored variation formula: for `q ≤ n + 1`,
$R_{m+1, q, n+1} - R_{m+1, q, n} = a_{(m+1); n+1} H_m$. -/
theorem recurrentSum_sub_eq_hornerVariation (a : ℕ → ℕ → R) (m : ℕ) {q n : ℕ}
    (hqn : q ≤ n + 1) :
    recurrentSum a (m + 1) q (n + 1) - recurrentSum a (m + 1) q n =
      a (m + 1) (n + 1) * hornerVariation a q n m := by
  rw [recurrentSum_eq_hornerVariation a (m + 1) hqn, hornerVariation_succ, add_sub_cancel_right]

/-- Difference form of the equal-sequence recursive Horner-factored variation formula: for
`q ≤ n + 1`, $\hat{R}_{m+1, q, n+1} - \hat{R}_{m+1, q, n}$ equals
`a (n + 1) * hornerVariation (fun _ ↦ a) q n m`. -/
theorem sameRecurrentSum_sub_eq_hornerVariation (a : ℕ → R) (m : ℕ) {q n : ℕ}
    (hqn : q ≤ n + 1) :
    sameRecurrentSum a (m + 1) q (n + 1) - sameRecurrentSum a (m + 1) q n =
      a (n + 1) * hornerVariation (fun _ ↦ a) q n m := by
  rw [sameRecurrentSum_def, sameRecurrentSum_def, recurrentSum_sub_eq_hornerVariation _ m hqn]

/-- Factored order-2 difference variation formula for general sequences: for `q ≤ n + 1`,
$R_{2, q, n+1} - R_{2, q, n} = a_{(2); n+1} (a_{(1); n+1} + \sum_{N_1=q}^n a_{(1); N_1})$. -/
theorem recurrentSum_two_sub_factored (a : ℕ → ℕ → R) {q n : ℕ} (hqn : q ≤ n + 1) :
    recurrentSum a 2 q (n + 1) - recurrentSum a 2 q n =
      a 2 (n + 1) * (a 1 (n + 1) + ∑ N₁ ∈ Finset.Icc q n, a 1 N₁) := by
  rw [recurrentSum_sub_eq_hornerVariation a 1 hqn, hornerVariation_succ, hornerVariation_zero,
    mul_one, recurrentSum_one]

/-- Factored order-2 difference variation formula for equal sequences: for `q ≤ n + 1`,
$\hat{R}_{2, q, n+1} - \hat{R}_{2, q, n} = a_{n+1} (a_{n+1} + \sum_{N_1=q}^n a_{N_1})$. -/
theorem sameRecurrentSum_two_sub_factored (a : ℕ → R) {q n : ℕ} (hqn : q ≤ n + 1) :
    sameRecurrentSum a 2 q (n + 1) - sameRecurrentSum a 2 q n =
      a (n + 1) * (a (n + 1) + ∑ N₁ ∈ Finset.Icc q n, a N₁) := by
  rw [sameRecurrentSum_def, sameRecurrentSum_def, recurrentSum_two_sub_factored _ hqn]

/-- Equal-sequence partial Horner variation difference specialized to `p = 1` for `2 ≤ m` and
`q ≤ n + 1`. -/
theorem sameRecurrentSum_sub_eq_hornerVariationFrom_one (a : ℕ → R) {m q n : ℕ} (hm : 2 ≤ m)
    (hqn : q ≤ n + 1) :
    sameRecurrentSum a m q (n + 1) - sameRecurrentSum a m q n =
      a (n + 1) * hornerVariationFrom (fun _ ↦ a) q n 1 (m - 2) := by
  rw [sameRecurrentSum_eq_hornerVariationFrom a (by omega : 1 ≤ m) hqn]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsub1 : 2 + d - 1 = d + 1 := by omega
  have hsub2 : 2 + d - 2 = d := by omega
  have hidx : 1 + d + 1 = 2 + d := by omega
  rw [hsub1, hsub2, hornerVariationFrom_succ, hidx, ← sameRecurrentSum_def, add_sub_cancel_right]

/-- Equal-sequence partial Horner variation difference specialized to `p = m - 2` for `2 ≤ m`
and `q ≤ n + 1`:
$\hat{R}_{m, q, n+1} - \hat{R}_{m, q, n} = a_{n+1}(a_{n+1} \hat{R}_{m-2, q, n+1}
+ \hat{R}_{m-1, q, n})$. -/
theorem sameRecurrentSum_sub_eq_hornerVariationFrom_sub_two (a : ℕ → R) {m q n : ℕ}
    (hm : 2 ≤ m) (hqn : q ≤ n + 1) :
    sameRecurrentSum a m q (n + 1) - sameRecurrentSum a m q n =
      a (n + 1) *
        (a (n + 1) * sameRecurrentSum a (m - 2) q (n + 1) +
          sameRecurrentSum a (m - 1) q n) := by
  rw [sameRecurrentSum_eq_hornerVariationFrom a (Nat.sub_le m 2) hqn]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hsubd : 2 + d - (2 + d - 2) = 2 := by omega
  have hsub2 : 2 + d - 2 = d := by omega
  have hsub1 : 2 + d - 1 = d + 1 := by omega
  have hd2 : d + 1 + 1 = 2 + d := by omega
  rw [hsubd, hsub2, hsub1, hornerVariationFrom_succ, hornerVariationFrom_succ,
    hornerVariationFrom_zero, Nat.add_zero, hd2, ← sameRecurrentSum_def, ← sameRecurrentSum_def,
    ← sameRecurrentSum_def, add_sub_cancel_right]

end Ring

end Papers.arxiv_2101_09089

end
