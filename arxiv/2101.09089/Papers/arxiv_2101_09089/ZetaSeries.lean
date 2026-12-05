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

public import PaperLib.NumberTheory.MultipleZeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2101_09089.Defs

import PaperLib.NumberTheory.MultipleZeta.EulerSum
import PaperLib.NumberTheory.MultipleZeta.EvenTwoProduct
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2101_09089.Reduction

/-!
# Recurrent $p$-Series, Even Zeta Partition Identities, and Limits

This module formalizes Section 4.5.2 ("Recurrent p-series and harmonic series") of Roudy El
Haddad, *Recurrent Sums and Partition Identities* (`arXiv:2101.09089v1`), proved under standard
Lean axioms using the canonical `MultipleZeta` library and the reduction theorem from
`Papers.arxiv_2101_09089.Reduction`.

## Main declarations

- `Papers.arxiv_2101_09089.sameRecurrentSum_inv_pow_eq_unsignedHarmonicStar`,
  `Papers.arxiv_2101_09089.tendsto_sameRecurrentSum_inv_pow_even`: canonical identification of
  equal-sequence recurrent $p$-series with `MultipleZeta.unsignedHarmonicStar` and
  `MultipleZeta.multipleZetaStar`.
- `Papers.arxiv_2101_09089.multipleZetaStar_replicate_even_eq_partition_zeta`,
  `Papers.arxiv_2101_09089.multipleZetaStar_replicate_even_eq_partition_bernoulli`: partition
  formulas for $\zeta^\star(\{2p\}^m)$ in terms of even Riemann zeta values and Bernoulli numbers
  for $1 \le p$.
- `Papers.arxiv_2101_09089.recurrent_even_pseries_diverges_at_zero`,
  `Papers.arxiv_2101_09089.recurrent_even_pseries_not_tendsto_at_zero`: divergence counterexample
  at $m = 1, p = 0$.
- `Papers.arxiv_2101_09089.riemannZeta_two_re`, `riemannZeta_four_re`, `riemannZeta_six_re`,
  `riemannZeta_eight_re`, `riemannZeta_ten_re`, `riemannZeta_twelve_re`,
  `riemannZeta_fourteen_re`, `riemannZeta_sixteen_re`: tabulated values of $\zeta(2k)$ for
  $1 \le k \le 8$.
- `Papers.arxiv_2101_09089.multipleZetaStar_replicate_two_eq_zeta`,
  `Papers.arxiv_2101_09089.multipleZetaStar_replicate_two_eq_bernoulli`,
  `Papers.arxiv_2101_09089.partition_zeta_two_eq_zeta`,
  `Papers.arxiv_2101_09089.partition_zeta_two_eq_bernoulli`: closed-form evaluations of
  $\zeta^\star(\{2\}^m)$ and its partition expansion for all $m \in \mathbb{N}$.
- `Papers.arxiv_2101_09089.sum_partition_bernoulli_even`: Bernoulli partition identity at $p = 1$
  for all $m \in \mathbb{N}$, together with
  `Papers.arxiv_2101_09089.sum_partition_bernoulli_even_free_p_counterexample` at $m = 1, p = 2$.
- `Papers.arxiv_2101_09089.tendsto_riemannZeta_two_mul_re`,
  `Papers.arxiv_2101_09089.tendsto_multipleZetaStar_replicate_two`: limits
  $\lim_{m \to \infty} \zeta(2m) = 1$ and $\lim_{m \to \infty} \zeta^\star(\{2\}^m) = 2$.
- `Papers.arxiv_2101_09089.multipleZetaStar_replicate_two_four_expansion`,
  `Papers.arxiv_2101_09089.multipleZetaStar_replicate_two_four_eq_pi`,
  `Papers.arxiv_2101_09089.multipleZetaStar_replicate_two_four_eq_zeta`: explicit $m = 4$
  evaluation.
- `Papers.arxiv_2101_09089.one_le_multipleZetaStar_replicate_two`,
  `Papers.arxiv_2101_09089.tendsto_sum_multipleZetaStar_replicate_two_atTop`,
  `Papers.arxiv_2101_09089.not_summable_multipleZetaStar_replicate_two`: lower bound and
  divergence of $\sum_{m=0}^\infty \zeta^\star(\{2\}^m)$.

## Source correspondence

- `Recurrent_Sums.tex` (`arXiv:2101.09089v1`):
  - Section 4.5.2 (L1360–1524):
    - Theorem 4.4 (``, L1365–1396)
    - Even zeta table (L1397–1409)
    - Theorem 4.5 (``, L1412–1450)
    - Corollary 4.4 (unlabeled in `.tex`, L1451–1460)
    - Theorem 4.6 (``, L1463–1477)
    - Example 4.9 ($m = 4$, L1478–1491)
    - Theorem 4.7 (``, L1494–1523)

## Formalization Notes

- In Theorem 4.4 (``, L1365–1374), $p \in \mathbb{N}$ allows $p = 0$, where the
  recurrent series $\sum_{N=1}^\infty 1 / N^0$ diverges to $+\infty$
  (`recurrent_even_pseries_diverges_at_zero`, `recurrent_even_pseries_not_tendsto_at_zero`);
  the repaired statement requires $1 \le p$.
- In Corollary 4.4 (unlabeled in `.tex`, L1451–1460), a stray factor $p$ appears in
  $B_{2ip} / (2i (2ip)!)$ despite setting $p = 1$ in the proof; the formula fails at $m = 1, p = 2$
  (`sum_partition_bernoulli_even_free_p_counterexample`), and holds for all $m \in \mathbb{N}$ at
  $p = 1$ (`sum_partition_bernoulli_even`).
-/

public section

namespace Papers.arxiv_2101_09089

/-! ### Bridge to `MultipleZeta` -/

/-- Equal-sequence recurrent sums of reciprocal powers $N \mapsto 1 / N^s$ on $[1, n]$ coincide
with the finite multiple harmonic star sum `MultipleZeta.unsignedHarmonicStar` on the constant
index list `List.replicate m s`. -/
theorem sameRecurrentSum_inv_pow_eq_unsignedHarmonicStar (m n s : ℕ) :
    sameRecurrentSum (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ s) m 1 n =
      MultipleZeta.unsignedHarmonicStar n (List.replicate m s) := by
  induction m generalizing n with
  | zero =>
    rw [sameRecurrentSum_zero, List.replicate_zero, MultipleZeta.unsignedHarmonicStar_nil]
  | succ m ihm =>
    induction n with
    | zero =>
      rw [sameRecurrentSum_of_lt _ (Nat.succ_pos m) (by decide : 0 < 1), List.replicate_succ,
        MultipleZeta.unsignedHarmonicStar_zero_of_ne_nil (List.cons_ne_nil _ _)]
    | succ n ihn =>
      rw [sameRecurrentSum_succ, Finset.sum_Icc_succ_top (Nat.succ_pos n), ← sameRecurrentSum_succ,
        ihn, ihm (n + 1), List.replicate_succ,
        MultipleZeta.unsignedHarmonicStar_cons (Nat.succ_pos n) s (List.replicate m s)]
      simp

/-- For $1 \le p$, the finite recurrent $2p$-series converges as $n \to \infty$ to the multiple
zeta star value $\zeta^\star(\{2p\}^m)$. -/
theorem tendsto_sameRecurrentSum_inv_pow_even (m : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto
      (fun n : ℕ ↦ sameRecurrentSum (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ (2 * p)) m 1 n)
      Filter.atTop (nhds (MultipleZeta.multipleZetaStar (List.replicate m (2 * p)))) := by
  simp_rw [sameRecurrentSum_inv_pow_eq_unsignedHarmonicStar]
  refine MultipleZeta.tendsto_unsignedHarmonicStar ?_ ?_
  · intro c hc
    have hEq := (List.mem_replicate.mp hc).2
    omega
  · intro hne
    have hmem : (List.replicate m (2 * p)).head hne ∈ List.replicate m (2 * p) :=
      List.head_mem hne
    have hEq := (List.mem_replicate.mp hmem).2
    omega

/-! ### Auxiliary Riemann zeta and Bernoulli evaluations -/

private theorem multipleZetaStar_singleton_eq_riemannZeta_re {s : ℕ} (hs : 2 ≤ s) :
    MultipleZeta.multipleZetaStar [s] = (riemannZeta (s : ℕ)).re := by
  have h := MultipleZeta.multipleZetaStar_singleton_eq_riemannZeta hs
  simpa using congrArg Complex.re h.symm |>.symm

private theorem riemannZeta_two_mul_nat_re_zpow (k : ℕ) :
    (riemannZeta (2 * k : ℕ)).re =
      (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * (k : ℤ) - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) := by
  have h := riemannZeta_two_mul_nat' (k := k)
  have hcast : ((2 * k : ℕ) : ℂ) = 2 * (k : ℂ) := by push_cast; rfl
  have hrhs :
      ((-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * (k : ℤ) - 1) * (Real.pi : ℂ) ^ (2 * k) *
        (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) =
      (((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * (k : ℤ) - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, h, hrhs, Complex.ofReal_re]

private theorem riemannZeta_two_mul_nat_re {k : ℕ} (hk : k ≠ 0) :
    (riemannZeta (2 * k : ℕ)).re =
      (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) := by
  rw [riemannZeta_two_mul_nat_re_zpow]
  have hz : (2 * (k : ℤ) - 1) = ((2 * k - 1 : ℕ) : ℤ) := by omega
  rw [hz, zpow_natCast]

private theorem riemannZeta_two_mul_nat_re_two_pi {k : ℕ} (hk : k ≠ 0) :
    (riemannZeta (2 * k : ℕ)).re =
      (-1 : ℝ) ^ (k + 1) * (2 * Real.pi) ^ (2 * k) *
        ((bernoulli (2 * k) : ℝ) / (2 * ((2 * k).factorial : ℝ))) := by
  rw [riemannZeta_two_mul_nat_re hk, mul_pow]
  have h2pow : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  rw [h2pow]
  ring

private theorem tendsto_inv_pow_sum_riemannZeta_re {s : ℕ} (hs : 2 ≤ s) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ N ∈ Finset.Icc 1 n, (1 : ℝ) / (N : ℝ) ^ s)
      Filter.atTop (nhds (riemannZeta (s : ℕ)).re) := by
  have hEq : (fun n : ℕ ↦ ∑ N ∈ Finset.Icc 1 n, (1 : ℝ) / (N : ℝ) ^ s) =
      fun n : ℕ ↦ MultipleZeta.unsignedHarmonicStar n [s] := by
    funext n
    rw [← sameRecurrentSum_one, sameRecurrentSum_inv_pow_eq_unsignedHarmonicStar,
      List.replicate_one]
  rw [hEq, ← multipleZetaStar_singleton_eq_riemannZeta_re hs]
  refine MultipleZeta.tendsto_unsignedHarmonicStar ?_ ?_
  · intro c hc
    simp only [List.mem_singleton] at hc
    omega
  · intro _
    simpa using hs

/-! ### Partition formulas for even recurrent $p$-series and divergence at $p = 0$ -/

/-- Partition expansion of $\zeta^\star(\{2p\}^m)$ in terms of even Riemann zeta values for all
$m \in \mathbb{N}$ and $1 \le p$. -/
theorem multipleZetaStar_replicate_even_eq_partition_zeta (m : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    MultipleZeta.multipleZetaStar (List.replicate m (2 * p)) =
      ∑ q : Nat.Partition m,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / (((q.parts.count i).factorial : ℝ) * (i : ℝ) ^ q.parts.count i)) *
            (riemannZeta (2 * i * p : ℕ)).re ^ q.parts.count i := by
  have h1 := tendsto_sameRecurrentSum_inv_pow_even m hp
  have h2 : Filter.Tendsto
      (fun n : ℕ ↦ sameRecurrentSum (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ (2 * p)) m 1 n)
      Filter.atTop
      (nhds (∑ q : Nat.Partition m,
        ∏ i ∈ Finset.Icc 1 m,
          (1 / (((q.parts.count i).factorial : ℝ) * (i : ℝ) ^ q.parts.count i)) *
            (riemannZeta (2 * i * p : ℕ)).re ^ q.parts.count i)) := by
    have hfun : (fun n : ℕ ↦ sameRecurrentSum (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ (2 * p)) m 1 n) =
        fun n : ℕ ↦ ∑ q : Nat.Partition m,
          ∏ i ∈ Finset.Icc 1 m,
            (1 / (((q.parts.count i).factorial : ℝ) * (i : ℝ) ^ q.parts.count i)) *
              (∑ N ∈ Finset.Icc 1 n, (1 : ℝ) / (N : ℝ) ^ (2 * i * p)) ^ q.parts.count i := by
      funext n
      rw [reduction_theorem_one]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      have hsum : (∑ N ∈ Finset.Icc 1 n, ((1 : ℝ) / (N : ℝ) ^ (2 * p)) ^ i) =
          ∑ N ∈ Finset.Icc 1 n, (1 : ℝ) / (N : ℝ) ^ (2 * i * p) := by
        refine Finset.sum_congr rfl fun N _ ↦ ?_
        rw [one_div_pow, ← pow_mul, show 2 * p * i = 2 * i * p by ring]
      rw [hsum, mul_pow, one_div_pow]
      ring
    rw [hfun]
    refine tendsto_finsetSum _ fun q _ ↦ tendsto_finsetProd _ fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have h2ip : 2 ≤ 2 * i * p := by nlinarith
    exact ((tendsto_inv_pow_sum_riemannZeta_re h2ip).pow (q.parts.count i)).const_mul _
  exact tendsto_nhds_unique h1 h2

/-- Partition expansion of $\zeta^\star(\{2p\}^m)$ in terms of even Bernoulli numbers for all
$m \in \mathbb{N}$ and $1 \le p$. -/
theorem multipleZetaStar_replicate_even_eq_partition_bernoulli (m : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    MultipleZeta.multipleZetaStar (List.replicate m (2 * p)) =
      (-1 : ℝ) ^ (p * m) * (2 * Real.pi) ^ (2 * p * m) *
        ∑ q : Nat.Partition m,
          ∏ i ∈ Finset.Icc 1 m,
            ((-1 : ℝ) ^ q.parts.count i / ((q.parts.count i).factorial : ℝ)) *
              ((bernoulli (2 * i * p) : ℝ) /
                ((2 * (i : ℝ)) * ((2 * i * p).factorial : ℝ))) ^ q.parts.count i := by
  rw [multipleZetaStar_replicate_even_eq_partition_zeta m hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hterm : ∀ i ∈ Finset.Icc 1 m,
      (1 / (((q.parts.count i).factorial : ℝ) * (i : ℝ) ^ q.parts.count i)) *
        (riemannZeta (2 * i * p : ℕ)).re ^ q.parts.count i =
      ((-1 : ℝ) ^ (p * (i * q.parts.count i)) * (2 * Real.pi) ^ (2 * p * (i * q.parts.count i))) *
        (((-1 : ℝ) ^ q.parts.count i / ((q.parts.count i).factorial : ℝ)) *
          ((bernoulli (2 * i * p) : ℝ) /
            ((2 * (i : ℝ)) * ((2 * i * p).factorial : ℝ))) ^ q.parts.count i) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hip : i * p ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hzeta := riemannZeta_two_mul_nat_re_two_pi hip
    rw [show 2 * (i * p) = 2 * i * p by ring] at hzeta
    rw [hzeta, pow_succ]
    simp only [div_eq_mul_inv, mul_pow, inv_pow, ← pow_mul]
    have h1 : i * p * q.parts.count i = p * (i * q.parts.count i) := by ring
    have h2 : 2 * i * p * q.parts.count i = 2 * p * (i * q.parts.count i) := by ring
    rw [h1, h2]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_mul_partCount q]

/-- At $m = 1, p = 0$, the partial recurrent $2p$-series diverges to $+\infty$. -/
theorem recurrent_even_pseries_diverges_at_zero :
    Filter.Tendsto
      (fun n : ℕ ↦ sameRecurrentSum (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ (2 * 0)) 1 1 n)
      Filter.atTop Filter.atTop := by
  have hfun : (fun n : ℕ ↦ sameRecurrentSum (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ (2 * 0)) 1 1 n) =
      fun n : ℕ ↦ (n : ℝ) := by
    funext n
    rw [sameRecurrentSum_one]
    simp
  rw [hfun]
  exact tendsto_natCast_atTop_atTop

/-- At $m = 1, p = 0$, the partial recurrent $2p$-series does not converge to any real limit. -/
theorem recurrent_even_pseries_not_tendsto_at_zero (L : ℝ) :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ sameRecurrentSum (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ (2 * 0)) 1 1 n)
      Filter.atTop (nhds L) :=
  not_tendsto_nhds_of_tendsto_atTop recurrent_even_pseries_diverges_at_zero L

/-! ### Even Riemann zeta values table -/

private theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]

private theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq] at h
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5)] at h
  norm_num [Nat.choose] at h
  linarith

private theorem bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq] at h
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 7)] at h
  norm_num [Nat.choose] at h
  linarith

private theorem bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eight_eq] at h
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 7),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 9)] at h
  norm_num [Nat.choose] at h
  linarith

private theorem bernoulli_twelve_eq : bernoulli 12 = -691 / 2730 := by
  have h := sum_bernoulli 13
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eight_eq, bernoulli_ten_eq] at h
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 7),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 9),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 11)] at h
  norm_num [Nat.choose] at h
  linarith

private theorem bernoulli_fourteen_eq : bernoulli 14 = 7 / 6 := by
  have h := sum_bernoulli 15
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eight_eq, bernoulli_ten_eq, bernoulli_twelve_eq] at h
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 7),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 9),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 11),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 13)] at h
  norm_num [Nat.choose] at h
  linarith

private theorem bernoulli_sixteen_eq : bernoulli 16 = -3617 / 510 := by
  have h := sum_bernoulli 17
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eight_eq, bernoulli_ten_eq, bernoulli_twelve_eq, bernoulli_fourteen_eq] at h
  rw [bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 7),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 9),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 11),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 13),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 15)] at h
  norm_num [Nat.choose] at h
  linarith

/-- Explicit evaluation $\mathrm{Re}\,\zeta(2) = \pi^2 / 6$. -/
theorem riemannZeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  have h : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    rw [riemannZeta_two]; push_cast; rfl
  rw [h, Complex.ofReal_re]

/-- Explicit evaluation $\mathrm{Re}\,\zeta(4) = \pi^4 / 90$. -/
theorem riemannZeta_four_re : (riemannZeta 4).re = Real.pi ^ 4 / 90 := by
  have h : riemannZeta 4 = ((Real.pi ^ 4 / 90 : ℝ) : ℂ) := by
    rw [riemannZeta_four]; push_cast; rfl
  rw [h, Complex.ofReal_re]

/-- Explicit evaluation $\mathrm{Re}\,\zeta(6) = \pi^6 / 945$. -/
theorem riemannZeta_six_re : (riemannZeta 6).re = Real.pi ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat_re (k := 3) (by decide)
  norm_num [bernoulli_six_eq, Nat.factorial] at h
  rw [h]
  ring

/-- Explicit evaluation $\mathrm{Re}\,\zeta(8) = \pi^8 / 9450$. -/
theorem riemannZeta_eight_re : (riemannZeta 8).re = Real.pi ^ 8 / 9450 := by
  have h := riemannZeta_two_mul_nat_re (k := 4) (by decide)
  norm_num [bernoulli_eight_eq, Nat.factorial] at h
  rw [h]
  ring

/-- Explicit evaluation $\mathrm{Re}\,\zeta(10) = \pi^{10} / 93555$. -/
theorem riemannZeta_ten_re : (riemannZeta 10).re = Real.pi ^ 10 / 93555 := by
  have h := riemannZeta_two_mul_nat_re (k := 5) (by decide)
  norm_num [bernoulli_ten_eq, Nat.factorial] at h
  rw [h]
  ring

/-- Explicit evaluation $\mathrm{Re}\,\zeta(12) = 691 \pi^{12} / 638512875$. -/
theorem riemannZeta_twelve_re : (riemannZeta 12).re = 691 * Real.pi ^ 12 / 638512875 := by
  have h := riemannZeta_two_mul_nat_re (k := 6) (by decide)
  norm_num [bernoulli_twelve_eq, Nat.factorial] at h
  rw [h]
  ring

/-- Explicit evaluation $\mathrm{Re}\,\zeta(14) = 2 \pi^{14} / 18243225$. -/
theorem riemannZeta_fourteen_re : (riemannZeta 14).re = 2 * Real.pi ^ 14 / 18243225 := by
  have h := riemannZeta_two_mul_nat_re (k := 7) (by decide)
  norm_num [bernoulli_fourteen_eq, Nat.factorial] at h
  rw [h]
  ring

/-- Explicit evaluation $\mathrm{Re}\,\zeta(16) = 3617 \pi^{16} / 325641566250$. -/
theorem riemannZeta_sixteen_re : (riemannZeta 16).re = 3617 * Real.pi ^ 16 / 325641566250 := by
  have h := riemannZeta_two_mul_nat_re (k := 8) (by decide)
  norm_num [bernoulli_sixteen_eq, Nat.factorial] at h
  rw [h]
  ring

/-! ### Closed-form evaluation of $\zeta^\star(\{2\}^m)$ and Bernoulli partition corollary -/

/-- Closed-form evaluation of the multiple zeta star value $\zeta^\star(\{2\}^m)$ in terms of
$\zeta(2m)$ for all $m \in \mathbb{N}$ (including $m = 0$). -/
theorem multipleZetaStar_replicate_two_eq_zeta (m : ℕ) :
    MultipleZeta.multipleZetaStar (List.replicate m 2) =
      (2 - 1 / (2 : ℝ) ^ (2 * ((m : ℤ) - 1))) * (riemannZeta (2 * m : ℕ)).re := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [List.replicate_zero, MultipleZeta.multipleZetaStar_nil]
    have hz : (riemannZeta (2 * 0 : ℕ)).re = -1 / 2 := by
      simp [riemannZeta_zero]
    rw [hz]
    norm_num
  · rw [MultipleZeta.multipleZetaStar_replicate_two_eq_neg_two_mul_eulerSum hm,
      MultipleZeta.eulerSum_neg_of_two_le (s := 2 * m) (by omega),
      ← MultipleZeta.multipleZetaStar_singleton_eq_multipleZeta_singleton,
      multipleZetaStar_singleton_eq_riemannZeta_re (by omega)]
    have hpow : -2 * ((2 : ℝ) ^ (1 - ((2 * m : ℕ) : ℤ)) - 1) =
        2 - 1 / (2 : ℝ) ^ (2 * ((m : ℤ) - 1)) := by
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      have hexp : -(2 * ((m : ℤ) - 1)) = 1 + (1 - ((2 * m : ℕ) : ℤ)) := by push_cast; ring
      rw [one_div, ← zpow_neg, hexp, zpow_add₀ h2ne, zpow_one]
      ring
    rw [← mul_assoc, hpow]

/-- Closed-form evaluation of the multiple zeta star value $\zeta^\star(\{2\}^m)$ in terms of the
Bernoulli number $B_{2m}$ for all $m \in \mathbb{N}$. -/
theorem multipleZetaStar_replicate_two_eq_bernoulli (m : ℕ) :
    MultipleZeta.multipleZetaStar (List.replicate m 2) =
      (-1 : ℝ) ^ (m + 1) * 2 * ((2 : ℝ) ^ (2 * (m : ℤ) - 1) - 1) *
        (bernoulli (2 * m) : ℝ) * Real.pi ^ (2 * m) / ((2 * m).factorial : ℝ) := by
  rw [multipleZetaStar_replicate_two_eq_zeta, riemannZeta_two_mul_nat_re_zpow]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hfactor :
      (2 - 1 / (2 : ℝ) ^ (2 * ((m : ℤ) - 1))) * (2 : ℝ) ^ (2 * (m : ℤ) - 1) =
        2 * ((2 : ℝ) ^ (2 * (m : ℤ) - 1) - 1) := by
    rw [one_div, ← zpow_neg, sub_mul, ← zpow_add₀ h2ne]
    have hexp : -(2 * ((m : ℤ) - 1)) + (2 * (m : ℤ) - 1) = 1 := by ring
    rw [hexp, zpow_one]
    ring
  calc
    (2 - 1 / (2 : ℝ) ^ (2 * ((m : ℤ) - 1))) *
        ((-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * (m : ℤ) - 1) * Real.pi ^ (2 * m) *
          (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ))
      = (-1 : ℝ) ^ (m + 1) *
          ((2 - 1 / (2 : ℝ) ^ (2 * ((m : ℤ) - 1))) * (2 : ℝ) ^ (2 * (m : ℤ) - 1)) *
          (bernoulli (2 * m) : ℝ) * Real.pi ^ (2 * m) / ((2 * m).factorial : ℝ) := by ring
    _ = (-1 : ℝ) ^ (m + 1) * 2 * ((2 : ℝ) ^ (2 * (m : ℤ) - 1) - 1) *
          (bernoulli (2 * m) : ℝ) * Real.pi ^ (2 * m) / ((2 * m).factorial : ℝ) := by
        rw [hfactor]; ring

/-- Partition-sum identity expressing $\sum_{q \vdash m} \prod_{i=1}^m \frac{\zeta(2i)^{y_i}}
{y_i!\, i^{y_i}}$ as $(2 - 2^{-2(m-1)}) \zeta(2m)$ for all $m \in \mathbb{N}$. -/
theorem partition_zeta_two_eq_zeta (m : ℕ) :
    (∑ q : Nat.Partition m,
      ∏ i ∈ Finset.Icc 1 m,
        (1 / (((q.parts.count i).factorial : ℝ) * (i : ℝ) ^ q.parts.count i)) *
          (riemannZeta (2 * i : ℕ)).re ^ q.parts.count i) =
      (2 - 1 / (2 : ℝ) ^ (2 * ((m : ℤ) - 1))) * (riemannZeta (2 * m : ℕ)).re := by
  have h := multipleZetaStar_replicate_even_eq_partition_zeta m (p := 1) le_rfl
  simp only [mul_one] at h
  rw [← h, multipleZetaStar_replicate_two_eq_zeta]

/-- Partition-sum identity expressing $\sum_{q \vdash m} \prod_{i=1}^m \frac{\zeta(2i)^{y_i}}
{y_i!\, i^{y_i}}$ in terms of $B_{2m}$ and $\pi^{2m}$ for all $m \in \mathbb{N}$. -/
theorem partition_zeta_two_eq_bernoulli (m : ℕ) :
    (∑ q : Nat.Partition m,
      ∏ i ∈ Finset.Icc 1 m,
        (1 / (((q.parts.count i).factorial : ℝ) * (i : ℝ) ^ q.parts.count i)) *
          (riemannZeta (2 * i : ℕ)).re ^ q.parts.count i) =
      (-1 : ℝ) ^ (m + 1) * 2 * ((2 : ℝ) ^ (2 * (m : ℤ) - 1) - 1) *
        (bernoulli (2 * m) : ℝ) * Real.pi ^ (2 * m) / ((2 * m).factorial : ℝ) := by
  rw [partition_zeta_two_eq_zeta, ← multipleZetaStar_replicate_two_eq_zeta,
    multipleZetaStar_replicate_two_eq_bernoulli]

/-- Rational Bernoulli partition identity obtained by comparing the $p = 1$ Bernoulli partition
expansion with the closed form for $\zeta^\star(\{2\}^m)$, valid for all $m \in \mathbb{N}$. -/
theorem sum_partition_bernoulli_even (m : ℕ) :
    (∑ q : Nat.Partition m,
      ∏ i ∈ Finset.Icc 1 m,
        ((-1 : ℚ) ^ q.parts.count i / ((q.parts.count i).factorial : ℚ)) *
          (bernoulli (2 * i) / ((2 * (i : ℚ)) * ((2 * i).factorial : ℚ))) ^ q.parts.count i) =
      (1 / (2 : ℚ) ^ (2 * (m : ℤ) - 1) - 1) * (bernoulli (2 * m) / ((2 * m).factorial : ℚ)) := by
  apply Rat.cast_injective (α := ℝ)
  have h1 := multipleZetaStar_replicate_even_eq_partition_bernoulli m (p := 1) le_rfl
  have h2 := multipleZetaStar_replicate_two_eq_bernoulli m
  simp only [one_mul, mul_one] at h1
  have hEq :
      (-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m) *
        ∑ q : Nat.Partition m,
          ∏ i ∈ Finset.Icc 1 m,
            ((-1 : ℝ) ^ q.parts.count i / ((q.parts.count i).factorial : ℝ)) *
              ((bernoulli (2 * i) : ℝ) /
                ((2 * (i : ℝ)) * ((2 * i).factorial : ℝ))) ^ q.parts.count i =
      (-1 : ℝ) ^ (m + 1) * 2 * ((2 : ℝ) ^ (2 * (m : ℤ) - 1) - 1) *
        (bernoulli (2 * m) : ℝ) * Real.pi ^ (2 * m) / ((2 * m).factorial : ℝ) :=
    h1.symm.trans h2
  have hcoef : (-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero m (by norm_num)) (pow_ne_zero _ ?_)
    exact mul_ne_zero (by norm_num) Real.pi_ne_zero
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have h2pow : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * (m : ℤ) - 1) := by
    calc
      (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ ((2 * m : ℕ) : ℤ) := (zpow_natCast (2 : ℝ) (2 * m)).symm
      _ = (2 : ℝ) ^ (1 + (2 * (m : ℤ) - 1)) := by congr 1; push_cast; ring
      _ = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (2 * (m : ℤ) - 1) := zpow_add₀ h2ne _ _
      _ = 2 * (2 : ℝ) ^ (2 * (m : ℤ) - 1) := by rw [zpow_one]
  have hrhs :
      (-1 : ℝ) ^ (m + 1) * 2 * ((2 : ℝ) ^ (2 * (m : ℤ) - 1) - 1) *
        (bernoulli (2 * m) : ℝ) * Real.pi ^ (2 * m) / ((2 * m).factorial : ℝ) =
      ((-1 : ℝ) ^ m * (2 * Real.pi) ^ (2 * m)) *
        ((1 / (2 : ℝ) ^ (2 * (m : ℤ) - 1) - 1) *
          ((bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ))) := by
    have h2z : (2 : ℝ) ^ (2 * (m : ℤ) - 1) ≠ 0 := zpow_ne_zero _ h2ne
    rw [pow_succ, mul_pow, h2pow]
    field_simp [h2z]
    ring
  have hreal :
      (∑ q : Nat.Partition m,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : ℝ) ^ q.parts.count i / ((q.parts.count i).factorial : ℝ)) *
            ((bernoulli (2 * i) : ℝ) /
              ((2 * (i : ℝ)) * ((2 * i).factorial : ℝ))) ^ q.parts.count i) =
      (1 / (2 : ℝ) ^ (2 * (m : ℤ) - 1) - 1) *
        ((bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ)) :=
    mul_left_cancel₀ hcoef (hEq.trans hrhs)
  simpa using hreal

/-- Counterexample showing that replacing `2 * i` by `2 * i * p` with free `p = 2` on the left-hand
side of the Bernoulli partition identity fails already at $m = 1$. -/
theorem sum_partition_bernoulli_even_free_p_counterexample :
    (∑ q : Nat.Partition 1,
      ∏ i ∈ Finset.Icc 1 1,
        ((-1 : ℚ) ^ q.parts.count i / ((q.parts.count i).factorial : ℚ)) *
          (bernoulli (2 * i * 2) / ((2 * (i : ℚ)) * ((2 * i * 2).factorial : ℚ))) ^
            q.parts.count i) ≠
      (1 / (2 : ℚ) ^ (2 * (1 : ℤ) - 1) - 1) * (bernoulli (2 * 1) / ((2 * 1).factorial : ℚ)) := by
  have hlhs :
      (∑ q : Nat.Partition 1,
        ∏ i ∈ Finset.Icc 1 1,
          ((-1 : ℚ) ^ q.parts.count i / ((q.parts.count i).factorial : ℚ)) *
            (bernoulli (2 * i * 2) / ((2 * (i : ℚ)) * ((2 * i * 2).factorial : ℚ))) ^
              q.parts.count i) =
      -bernoulli 4 / (2 * ((4 : ℕ).factorial : ℚ)) := by
    have h1 := partition_sum_one (R := ℚ)
      (fun i ↦ -bernoulli (2 * i * 2) / (2 * ((2 * i * 2).factorial : ℚ)))
    have hcongr :
        (∑ q : Nat.Partition 1,
          ∏ i ∈ Finset.Icc 1 1,
            ((-1 : ℚ) ^ q.parts.count i / ((q.parts.count i).factorial : ℚ)) *
              (bernoulli (2 * i * 2) / ((2 * (i : ℚ)) * ((2 * i * 2).factorial : ℚ))) ^
                q.parts.count i) =
        ∑ q : Nat.Partition 1,
          ∏ i ∈ Finset.Icc 1 1,
            (1 / ((q.parts.count i).factorial : ℚ)) *
              ((1 / (i : ℚ)) *
                (-bernoulli (2 * i * 2) / (2 * ((2 * i * 2).factorial : ℚ)))) ^
                q.parts.count i := by
      refine Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      calc
        ((-1 : ℚ) ^ q.parts.count i / ((q.parts.count i).factorial : ℚ)) *
            (bernoulli (2 * i * 2) / ((2 * (i : ℚ)) * ((2 * i * 2).factorial : ℚ))) ^
              q.parts.count i
          = (1 / ((q.parts.count i).factorial : ℚ)) *
              ((-1 : ℚ) *
                (bernoulli (2 * i * 2) / ((2 * (i : ℚ)) * ((2 * i * 2).factorial : ℚ)))) ^
                q.parts.count i := by rw [mul_pow]; ring
        _ = (1 / ((q.parts.count i).factorial : ℚ)) *
              ((1 / (i : ℚ)) *
                (-bernoulli (2 * i * 2) / (2 * ((2 * i * 2).factorial : ℚ)))) ^
                q.parts.count i := by congr 2; ring
    rw [hcongr, h1]
  rw [hlhs, bernoulli_four_eq]
  norm_num [bernoulli_two, Nat.factorial]

/-! ### Asymptotic limits for $\zeta(2m)$ and $\zeta^\star(\{2\}^m)$ -/

private theorem summable_inv_nat_add_one_pow {s : ℕ} (hs : 2 ≤ s) :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ s)) := by
  have h := (Real.summable_nat_rpow_inv (p := (s : ℝ))).mpr
    (by exact_mod_cast (by omega : 1 < s))
  have hshift := (summable_nat_add_iff 1).mpr h
  refine hshift.congr fun n ↦ ?_
  rw [Real.rpow_natCast, one_div]
  push_cast
  rfl

private theorem one_le_riemannZeta_two_mul_re {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ (riemannZeta (2 * m : ℕ)).re := by
  have h2m : 2 ≤ 2 * m := by omega
  rw [← multipleZetaStar_singleton_eq_riemannZeta_re h2m, MultipleZeta.multipleZetaStar_singleton]
  have hs := summable_inv_nat_add_one_pow h2m
  rw [hs.tsum_eq_zero_add]
  have hnonneg : 0 ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 1 + 1 : ℝ) ^ (2 * m)) :=
    tsum_nonneg fun n ↦ by positivity
  simpa using add_le_add_left hnonneg 1

private theorem riemannZeta_two_mul_re_le {m : ℕ} (hm : 1 ≤ m) :
    (riemannZeta (2 * m : ℕ)).re ≤ 1 + (1 / 4 : ℝ) ^ (m - 1) := by
  have h2m : 2 ≤ 2 * m := by omega
  rw [← multipleZetaStar_singleton_eq_riemannZeta_re h2m, MultipleZeta.multipleZetaStar_singleton]
  have hs := summable_inv_nat_add_one_pow h2m
  have hs2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 + 1 : ℕ) : ℝ) ^ 2)) := by
    have hshift := (summable_nat_add_iff 1).mpr (summable_inv_nat_add_one_pow (s := 2) le_rfl)
    refine hshift.congr fun n ↦ ?_
    push_cast
    ring
  rw [hs.tsum_eq_zero_add]
  have htail :
      (∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) + 1 : ℝ) ^ (2 * m))) ≤
        (1 / 4 : ℝ) ^ (m - 1) * ∑' n : ℕ, (1 : ℝ) / (((n + 1 + 1 : ℕ) : ℝ) ^ 2) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ((summable_nat_add_iff 1).mpr hs) (hs2.mul_left _)
    have hbase : (2 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1 + 1)
    have hpow : (4 : ℝ) ^ (m - 1) * (((n + 1 + 1 : ℕ) : ℝ) ^ 2) ≤
        (((n + 1 + 1 : ℕ) : ℝ) ^ (2 * m)) := by
      have h4 : (4 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (2 * (m - 1)) := by
        rw [pow_mul]
        norm_num
      rw [h4, show 2 * m = 2 * (m - 1) + 2 by omega, pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hbase _) (by positivity)
    have hpos : (0 : ℝ) < (4 : ℝ) ^ (m - 1) * (((n + 1 + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = ((n + 1 + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, one_div_pow, one_div_mul_one_div]
    exact one_div_le_one_div_of_le hpos hpow
  have hlt : ∑' n : ℕ, (1 : ℝ) / (((n + 1 + 1 : ℕ) : ℝ) ^ 2) < 1 := by
    simpa using MultipleZeta.tsum_one_div_nat_add_sq_lt (n := 1) le_rfl
  have hbound :
      (∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) + 1 : ℝ) ^ (2 * m))) ≤ (1 / 4 : ℝ) ^ (m - 1) :=
    htail.trans (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (m - 1)])
  simpa using add_le_add_left hbound 1

/-- The real parts of even Riemann zeta values satisfy $\lim_{m \to \infty} \zeta(2m) = 1$. -/
theorem tendsto_riemannZeta_two_mul_re :
    Filter.Tendsto (fun m : ℕ ↦ (riemannZeta (2 * m : ℕ)).re) Filter.atTop (nhds 1) := by
  have hupper : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) + (1 / 4 : ℝ) ^ (m - 1))
      Filter.atTop (nhds 1) := by
    have hpow : Filter.Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m - 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_sub_atTop_nat 1)
    simpa using tendsto_const_nhds.add hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact one_le_riemannZeta_two_mul_re hm
  · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact riemannZeta_two_mul_re_le hm

/-- The multiple zeta star values $\zeta^\star(\{2\}^m)$ converge to $2$ as $m \to \infty$. -/
theorem tendsto_multipleZetaStar_replicate_two :
    Filter.Tendsto (fun m : ℕ ↦ MultipleZeta.multipleZetaStar (List.replicate m 2))
      Filter.atTop (nhds 2) := by
  have hpref : Filter.Tendsto
      (fun m : ℕ ↦ (2 : ℝ) - 1 / (2 : ℝ) ^ (2 * ((m : ℤ) - 1)))
      Filter.atTop (nhds 2) := by
    have hpow : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) - (1 / 4 : ℝ) ^ (m - 1))
        Filter.atTop (nhds 2) := by
      have h0 : Filter.Tendsto (fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m - 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_sub_atTop_nat 1)
      simpa using tendsto_const_nhds.sub h0
    refine hpow.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hexp : 2 * ((m : ℤ) - 1) = ((2 * (m - 1) : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast, pow_mul, one_div_pow]
    norm_num
  have hprod := hpref.mul tendsto_riemannZeta_two_mul_re
  simpa [multipleZetaStar_replicate_two_eq_zeta] using hprod

/-! ### Explicit evaluation for `m = 4` -/

/-- Explicit expansion of $\zeta^\star(2, 2, 2, 2)$ in terms of $\zeta(2), \zeta(4), \zeta(6)$,
and $\zeta(8)$. -/
theorem multipleZetaStar_replicate_two_four_expansion :
    MultipleZeta.multipleZetaStar (List.replicate 4 2) =
      (1 / 24 : ℝ) * (riemannZeta 2).re ^ 4 +
        (1 / 4 : ℝ) * (riemannZeta 2).re ^ 2 * (riemannZeta 4).re +
        (1 / 3 : ℝ) * (riemannZeta 2).re * (riemannZeta 6).re +
        (1 / 8 : ℝ) * (riemannZeta 4).re ^ 2 +
        (1 / 4 : ℝ) * (riemannZeta 8).re := by
  have h := multipleZetaStar_replicate_even_eq_partition_zeta 4 (p := 1) le_rfl
  simp only [mul_one] at h
  rw [h]
  have hcongr :
      (∑ q : Nat.Partition 4,
        ∏ i ∈ Finset.Icc 1 4,
          (1 / (((q.parts.count i).factorial : ℝ) * (i : ℝ) ^ q.parts.count i)) *
            (riemannZeta (2 * i : ℕ)).re ^ q.parts.count i) =
      ∑ q : Nat.Partition 4,
        ∏ i ∈ Finset.Icc 1 4,
          (1 / ((q.parts.count i).factorial : ℝ)) *
            ((1 / (i : ℝ)) * (riemannZeta (2 * i : ℕ)).re) ^ q.parts.count i := by
    refine Finset.sum_congr rfl fun q _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_pow, one_div_pow]
    ring
  rw [hcongr, partition_sum_four]
  norm_num

/-- Closed-form evaluation $\zeta^\star(2, 2, 2, 2) = (2 - 1 / 2^6)\, \zeta(8)$. -/
theorem multipleZetaStar_replicate_two_four_eq_zeta :
    MultipleZeta.multipleZetaStar (List.replicate 4 2) =
      (2 - 1 / (2 : ℝ) ^ (2 * 3)) * (riemannZeta 8).re := by
  simpa using multipleZetaStar_replicate_two_eq_zeta 4

/-- Explicit evaluation $\zeta^\star(2, 2, 2, 2) = 127 \pi^8 / 604800$. -/
theorem multipleZetaStar_replicate_two_four_eq_pi :
    MultipleZeta.multipleZetaStar (List.replicate 4 2) = 127 * Real.pi ^ 8 / 604800 := by
  rw [multipleZetaStar_replicate_two_four_eq_zeta, riemannZeta_eight_re]
  ring

/-! ### Lower bound and divergence of $\sum_{m=0}^\infty \zeta^\star(\{2\}^m)$ -/

/-- Every multiple zeta star value $\zeta^\star(\{2\}^m)$ is at least $1$ for all
$m \in \mathbb{N}$. -/
theorem one_le_multipleZetaStar_replicate_two (m : ℕ) :
    1 ≤ MultipleZeta.multipleZetaStar (List.replicate m 2) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [List.replicate_zero, MultipleZeta.multipleZetaStar_nil]
  · rw [multipleZetaStar_replicate_two_eq_zeta]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ((m : ℤ) - 1)) := by
      have hexp : 2 * ((m : ℤ) - 1) = ((2 * (m - 1) : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hpref : (1 : ℝ) ≤ 2 - 1 / (2 : ℝ) ^ (2 * ((m : ℤ) - 1)) := by
      have hdiv : 1 / (2 : ℝ) ^ (2 * ((m : ℤ) - 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hpow
      linarith
    exact one_le_mul_of_one_le_of_one_le hpref (one_le_riemannZeta_two_mul_re hm)

/-- The partial sums $\sum_{m=0}^n \zeta^\star(\{2\}^m)$ diverge to $+\infty$ as $n \to \infty$. -/
theorem tendsto_sum_multipleZetaStar_replicate_two_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ m ∈ Finset.range (n + 1), MultipleZeta.multipleZetaStar (List.replicate m 2))
      Filter.atTop Filter.atTop := by
  have hmono : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤
      ∑ m ∈ Finset.range (n + 1), MultipleZeta.multipleZetaStar (List.replicate m 2) := by
    intro n
    calc
      ((n + 1 : ℕ) : ℝ) = ∑ _m ∈ Finset.range (n + 1), (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ Finset.range (n + 1), MultipleZeta.multipleZetaStar (List.replicate m 2) :=
        Finset.sum_le_sum fun m _ ↦ one_le_multipleZetaStar_replicate_two m
  exact Filter.tendsto_atTop_mono hmono
    (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))

/-- The series $\sum_{m=0}^\infty \zeta^\star(\{2\}^m)$ is not summable. -/
theorem not_summable_multipleZetaStar_replicate_two :
    ¬ Summable (fun m : ℕ ↦ MultipleZeta.multipleZetaStar (List.replicate m 2)) := by
  intro h
  have h0 : Filter.Tendsto (fun m : ℕ ↦ MultipleZeta.multipleZetaStar (List.replicate m 2))
      Filter.atTop (nhds 0) := h.tendsto_atTop_zero
  have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_multipleZetaStar_replicate_two h0
  norm_num at h20

end Papers.arxiv_2101_09089
