module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madeline Locus Dawsey, Tyler Russell, and
   Dannie Urban, "Derivatives and Integrals of Polynomials Associated with Integer Partitions",
   arXiv:2108.00943, https://arxiv.org/abs/2108.00943 (Journal of Integer Sequences, Vol. 25
   (2022), Article 22.5.1). Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Partition.Restricted
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2108_00943.Integrals

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Average Integrals of Normalized Partition Polynomials by Length

Formalization of the fixed-length average integral $\mathrm{Avg}(n, \ell)$, the combined-partition
integral identity, the length-monotonicity conjecture, the exact formulas and comparison for
$\ell = 1$ and $\ell = 2$, and the asymptotic comparison $\mathrm{Avg}(n, 2) \le \mathrm{Avg}(n, 3)$
from Sections 1 and 6 of Dawsey, Russell, and Urban, "Derivatives and Integrals of Polynomials
Associated with Integer Partitions" (`arXiv:2108.00943`).

## Main declarations

- **Fixed-length partition finsets, averages, and combined partitions**:
  `Papers.arxiv_2108_00943.exactPartsFinset`, `Papers.arxiv_2108_00943.exactPartsFinset_def`,
    `Papers.arxiv_2108_00943.mem_exactPartsFinset`,
  `Papers.arxiv_2108_00943.card_exactPartsFinset`,
    `Papers.arxiv_2108_00943.exactPartsFinset_eq_empty_of_lt`,
  `Papers.arxiv_2108_00943.exactPartsFinset_self`,
  `Papers.arxiv_2108_00943.avgNormIntegral`, `Papers.arxiv_2108_00943.avgNormIntegral_def`,
    `Papers.arxiv_2108_00943.avgNormIntegral_eq_zero_of_lt`,
  `Papers.arxiv_2108_00943.avgNormIntegral_nonneg`,
    `Papers.arxiv_2108_00943.avgNormIntegral_le_half`,
  `Papers.arxiv_2108_00943.avgNormIntegral_self`,
  `Papers.arxiv_2108_00943.sumExactParts`, `Papers.arxiv_2108_00943.sumExactParts_def`,
  `Papers.arxiv_2108_00943.sumExactParts_parts`, `Papers.arxiv_2108_00943.card_sumExactParts`,
    `Papers.arxiv_2108_00943.count_sumExactParts`,
  `Papers.arxiv_2108_00943.avgNormIntegral_eq_integral_sumExactParts`.
- **Length-monotonicity conjecture and small-size verification**:
    `Papers.arxiv_2108_00943.AvgIntegralMonotone`,
  `Papers.arxiv_2108_00943.avgIntegralMonotone_def`,
    `Papers.arxiv_2108_00943.avgIntegralMonotone_iff`,
  `Papers.arxiv_2108_00943.avgNormIntegral_monotone_le_four`.
- **Exact formulas for $\ell = 1, 2$ and $\mathrm{Avg}(n, 1) \le \mathrm{Avg}(n, 2)$**:
  `Papers.arxiv_2108_00943.exactPartsFinset_one`, `Papers.arxiv_2108_00943.avgNormIntegral_one`,
    `Papers.arxiv_2108_00943.card_exactPartsFinset_two`,
  `Papers.arxiv_2108_00943.sumExactParts_two_count`,
    `Papers.arxiv_2108_00943.sumExactParts_two_count_of_ge`,
  `Papers.arxiv_2108_00943.avgNormIntegral_two_odd`,
  `Papers.arxiv_2108_00943.avgNormIntegral_two_even`,
  `Papers.arxiv_2108_00943.not_avgNormIntegral_two_even_printed_eq`,
  `Papers.arxiv_2108_00943.avgNormIntegral_one_le_two`,
  `Papers.arxiv_2108_00943.not_avgNormIntegral_one_le_two_at_one`.
- **Asymptotic bounds for $\ell = 2, 3$ and $\mathrm{Avg}(n, 2) \le \mathrm{Avg}(n, 3)$**:
    `Papers.arxiv_2108_00943.avgNormIntegral_two_le`,
  `Papers.arxiv_2108_00943.sumExactParts_three_count`,
  `Papers.arxiv_2108_00943.le_count_sumExactParts_three`,
  `Papers.arxiv_2108_00943.not_sum_lb_ge_integral_g_div_at_50`,
  `Papers.arxiv_2108_00943.not_avgNormIntegral_three_ge_printed_bound_at_50`,
  `Papers.arxiv_2108_00943.twelve_mul_card_exactPartsFinset_three_le`,
  `Papers.arxiv_2108_00943.le_avgNormIntegral_three`,
  `Papers.arxiv_2108_00943.avgNormIntegral_two_le_three_of_ge`,
  `Papers.arxiv_2108_00943.avgNormIntegral_two_le_three_eventually`.

## Source correspondence

Source file: `Partition_polynomials.tex`:

- Section 1, `` (lines 126–133): `Papers.arxiv_2108_00943.exactPartsFinset`,
  `Papers.arxiv_2108_00943.avgNormIntegral`, `Papers.arxiv_2108_00943.AvgIntegralMonotone`,
  `Papers.arxiv_2108_00943.avgNormIntegral_monotone_le_four`.
- Section 1, line 139 and Section 6, line 550: `Papers.arxiv_2108_00943.sumExactParts`,
  `Papers.arxiv_2108_00943.card_sumExactParts`, `Papers.arxiv_2108_00943.count_sumExactParts`,
  `Papers.arxiv_2108_00943.avgNormIntegral_eq_integral_sumExactParts`.
- Section 1, `` (lines 135–137) and Section 6 (lines 549–563):
  `Papers.arxiv_2108_00943.exactPartsFinset_one`, `Papers.arxiv_2108_00943.avgNormIntegral_one`,
    `Papers.arxiv_2108_00943.card_exactPartsFinset_two`,
  `Papers.arxiv_2108_00943.sumExactParts_two_count`,
    `Papers.arxiv_2108_00943.avgNormIntegral_two_odd`,
  `Papers.arxiv_2108_00943.avgNormIntegral_two_even`,
  `Papers.arxiv_2108_00943.not_avgNormIntegral_two_even_printed_eq`,
  `Papers.arxiv_2108_00943.avgNormIntegral_one_le_two`,
  `Papers.arxiv_2108_00943.not_avgNormIntegral_one_le_two_at_one`.
- Section 1, `` (lines 143–145) and Section 6 (lines 567–589):
    `Papers.arxiv_2108_00943.avgNormIntegral_two_le`,
  `Papers.arxiv_2108_00943.sumExactParts_three_count`,
  `Papers.arxiv_2108_00943.le_count_sumExactParts_three`,
  `Papers.arxiv_2108_00943.not_sum_lb_ge_integral_g_div_at_50`,
  `Papers.arxiv_2108_00943.not_avgNormIntegral_three_ge_printed_bound_at_50`,
  `Papers.arxiv_2108_00943.twelve_mul_card_exactPartsFinset_three_le`,
  `Papers.arxiv_2108_00943.le_avgNormIntegral_three`,
  `Papers.arxiv_2108_00943.avgNormIntegral_two_le_three_of_ge`,
  `Papers.arxiv_2108_00943.avgNormIntegral_two_le_three_eventually`.

## Formalization Notes

- Section 6, line 556 (`\mathrm{Avg}(n, 2)` for even `n`): in the combined partition
  $\lambda_2^{\mathrm{even}}$, the middle part $n / 2$ has multiplicity $2$ rather than $1$, so
  integrating $x^{n/2}$ on $[0, 1]$ contributes an extra $\frac{1}{n/2 + 1} = \frac{2}{n + 2}$
    rather than $\frac{1}{n/2} = \frac{2}{n}$. Repaired in
  `Papers.arxiv_2108_00943.avgNormIntegral_two_even`;
  the printed expression is refuted at $n = 2$ and $n = 4$ in
  `Papers.arxiv_2108_00943.not_avgNormIntegral_two_even_printed_eq`.
- Section 1, `` (line 136) and Section 6 (line 562): at $n = 1$, there are no
  partitions of size $1$ into $2$ parts (`exactPartsFinset 1 2 = ∅`), so `avgNormIntegral 1 2`
  reduces to `0 / 0 = 0` by totalized division while `avgNormIntegral 1 1 = 1 / 2`. Accordingly,
    `Papers.arxiv_2108_00943.avgNormIntegral_one_le_two` carries the domain guard $2 \le n$ (with
  sharpness at
  $n = 1$ verified in `Papers.arxiv_2108_00943.not_avgNormIntegral_one_le_two_at_one`).
- Section 6, lines 579–581 (Riemann-sum comparison in the proof of ``): because
  $x \mapsto \frac{g(x)}{x + 1}$ is decreasing on $[0, n - 2]$, the right-endpoint sum
  $\sum_{i=1}^{n-2} \frac{g(i)}{i + 1}$ (as well as $\sum_{i=1}^{n-2}
  \frac{\lfloor (n - i)/2 \rfloor}{i + 1}$ and $\ell(\lambda_3)\,\mathrm{Avg}(n, 3)$ itself) lies
  strictly below $\int_0^{n-2} \frac{g(x)}{x + 1}\,dx$ for sufficiently large $n$ (missing the
  $[0, 1]$ interval of weight $\approx \frac{n}{2}\ln 2$), as witnessed at $n = 50$ in
  `Papers.arxiv_2108_00943.not_sum_lb_ge_integral_g_div_at_50` and
  `Papers.arxiv_2108_00943.not_avgNormIntegral_three_ge_printed_bound_at_50`. Summing
  $\frac{\lfloor (n - i)/2 \rfloor}{i + 1} \ge \frac{n}{2(i + 1)} - \frac{1}{2}$ directly via
  $H_{n-1} \ge \ln n$ establishes `Papers.arxiv_2108_00943.le_avgNormIntegral_three` and proves
  `Papers.arxiv_2108_00943.avgNormIntegral_two_le_three_eventually`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2108_00943

open Nat.Partition
open scoped Nat

/-! ### Fixed-Length Partition Finsets, Averages, and Combined Partitions -/

/-- The finite set of all integer partitions of `n` consisting of exactly `ℓ` parts. -/
def exactPartsFinset (n ℓ : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p ↦ p.parts.card = ℓ

/-- Definitional unfolding of `Papers.arxiv_2108_00943.exactPartsFinset`. -/
theorem exactPartsFinset_def (n ℓ : ℕ) :
    exactPartsFinset n ℓ = Finset.univ.filter fun p ↦ p.parts.card = ℓ :=
  rfl

@[simp, grind =]
theorem mem_exactPartsFinset {n ℓ : ℕ} {p : Nat.Partition n} :
    p ∈ exactPartsFinset n ℓ ↔ p.parts.card = ℓ := by
  simp [exactPartsFinset_def]

/-- The cardinality of `exactPartsFinset n ℓ` agrees with `exactPartsCount ℓ n`. -/
theorem card_exactPartsFinset (n ℓ : ℕ) :
    (exactPartsFinset n ℓ).card = exactPartsCount ℓ n := by
  rw [exactPartsFinset_def, exactPartsCount_def]

/-- No partition of `n` has more than `n` parts, so `exactPartsFinset n ℓ` is empty when `n < ℓ`. -/
theorem exactPartsFinset_eq_empty_of_lt {n ℓ : ℕ} (h : n < ℓ) :
    exactPartsFinset n ℓ = ∅ := by
  rw [← Finset.card_eq_zero, card_exactPartsFinset]
  exact exactPartsCount_eq_zero_of_lt h

/-- The all-ones partition `TauCeti.Nat.Partition.ones n` is the unique partition of `n` into `n`
parts. -/
theorem exactPartsFinset_self (n : ℕ) :
    exactPartsFinset n n = {TauCeti.Nat.Partition.ones n} := by
  ext p
  rw [mem_exactPartsFinset, Finset.mem_singleton]
  constructor
  · intro hcard
    refine Nat.Partition.ext ?_
    rw [TauCeti.Nat.Partition.ones_parts]
    conv_rhs => rw [← hcard]
    rw [Multiset.eq_replicate_card]
    intro a ha
    by_contra hne
    have ha2 : 2 ≤ a := by have := p.parts_pos ha; omega
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha
    have hs_ge : s.card ≤ s.sum := by
      simpa using s.card_nsmul_le_sum (a := 1) fun b hb ↦
        p.parts_pos (hs ▸ Multiset.mem_cons_of_mem hb)
    have hsum := p.parts_sum
    have hc : s.card + 1 = n := by rw [← hcard, hs, Multiset.card_cons]
    rw [hs, Multiset.sum_cons] at hsum
    omega
  · rintro rfl
    simp [TauCeti.Nat.Partition.ones_parts]

/-- The average $\mathrm{Avg}(n, \ell)$ of $\int_0^1 \hat{f}_\lambda(x)\,dx$ over all partitions
$\lambda$ of size `n` into `ℓ` parts (equal to `0` when `exactPartsFinset n ℓ` is empty). -/
noncomputable def avgNormIntegral (n ℓ : ℕ) : ℝ :=
  (∑ p ∈ exactPartsFinset n ℓ, ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x) /
    ((exactPartsFinset n ℓ).card : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2108_00943.avgNormIntegral`. -/
theorem avgNormIntegral_def (n ℓ : ℕ) :
    avgNormIntegral n ℓ =
      (∑ p ∈ exactPartsFinset n ℓ, ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x) /
        ((exactPartsFinset n ℓ).card : ℝ) :=
  rfl

/-- When `n < ℓ`, `exactPartsFinset n ℓ` is empty and `avgNormIntegral n ℓ = 0`. -/
theorem avgNormIntegral_eq_zero_of_lt {n ℓ : ℕ} (h : n < ℓ) : avgNormIntegral n ℓ = 0 := by
  simp [avgNormIntegral_def, exactPartsFinset_eq_empty_of_lt h]

/-- For all `n` and `ℓ`, `avgNormIntegral n ℓ` is nonnegative. -/
theorem avgNormIntegral_nonneg (n ℓ : ℕ) : 0 ≤ avgNormIntegral n ℓ := by
  rw [avgNormIntegral_def]
  refine div_nonneg (Finset.sum_nonneg fun p _ ↦ ?_) (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (integral_normPartitionPoly_pos hn p).le

/-- Every fixed-length average `avgNormIntegral n ℓ` is at most `1 / 2`. -/
theorem avgNormIntegral_le_half (n ℓ : ℕ) : avgNormIntegral n ℓ ≤ 1 / 2 := by
  rw [avgNormIntegral_def]
  rcases Nat.eq_zero_or_pos (exactPartsFinset n ℓ).card with hc0 | hc_pos
  · rw [hc0, Nat.cast_zero, div_zero]
    norm_num
  · have hc_pos' : (0 : ℝ) < ((exactPartsFinset n ℓ).card : ℝ) := Nat.cast_pos.mpr hc_pos
    rw [div_le_iff₀ hc_pos']
    calc ∑ p ∈ exactPartsFinset n ℓ, ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x
        ≤ ∑ _p ∈ exactPartsFinset n ℓ, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ integral_normPartitionPoly_le_half p
      _ = 1 / 2 * ((exactPartsFinset n ℓ).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For `1 ≤ n`, the average integral over partitions of `n` into `n` parts equals `1 / 2`. -/
theorem avgNormIntegral_self {n : ℕ} (hn : 1 ≤ n) : avgNormIntegral n n = 1 / 2 := by
  rw [avgNormIntegral_def, exactPartsFinset_self, Finset.sum_singleton, Finset.card_singleton,
    Nat.cast_one, div_one]
  refine (integral_normPartitionPoly_eq_half_iff hn _).mpr ?_
  simp [TauCeti.Nat.Partition.ones_parts]

/-- The combined partition formed by summing the part multisets of all partitions of `n` into `ℓ`
parts, yielding a partition of `(exactPartsFinset n ℓ).card * n`. -/
def sumExactParts (n ℓ : ℕ) : Nat.Partition ((exactPartsFinset n ℓ).card * n) where
  parts := ∑ p ∈ exactPartsFinset n ℓ, p.parts
  parts_pos ha := by
    rcases Multiset.mem_sum.mp ha with ⟨p, _, hap⟩
    exact p.parts_pos hap
  parts_sum := by
    rw [Multiset.sum_sum]
    simp [Nat.Partition.parts_sum]

/-- Definitional unfolding of `Papers.arxiv_2108_00943.sumExactParts`. -/
theorem sumExactParts_def (n ℓ : ℕ) :
    sumExactParts n ℓ =
      ⟨∑ p ∈ exactPartsFinset n ℓ, p.parts,
        fun ha ↦ by
          rcases Multiset.mem_sum.mp ha with ⟨p, _, hap⟩
          exact p.parts_pos hap,
        by rw [Multiset.sum_sum]; simp [Nat.Partition.parts_sum]⟩ :=
  rfl

/-- The parts multiset of `sumExactParts n ℓ` is the sum of `p.parts` over
`p ∈ exactPartsFinset n ℓ`. -/
@[simp, grind =]
theorem sumExactParts_parts (n ℓ : ℕ) :
    (sumExactParts n ℓ).parts = ∑ p ∈ exactPartsFinset n ℓ, p.parts :=
  rfl

/-- The length of `sumExactParts n ℓ` is `ℓ` times the number of partitions of `n` into `ℓ`
parts. -/
@[grind =]
theorem card_sumExactParts (n ℓ : ℕ) :
    (sumExactParts n ℓ).parts.card = ℓ * (exactPartsFinset n ℓ).card := by
  rw [sumExactParts_parts, Multiset.card_sum]
  calc ∑ p ∈ exactPartsFinset n ℓ, p.parts.card
      = ∑ _p ∈ exactPartsFinset n ℓ, ℓ :=
        Finset.sum_congr rfl fun p hp ↦ mem_exactPartsFinset.mp hp
    _ = ℓ * (exactPartsFinset n ℓ).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The multiplicity of `i` in `sumExactParts n ℓ` is the sum of the multiplicities of `i` across
all partitions of `n` into `ℓ` parts. -/
theorem count_sumExactParts {n ℓ : ℕ} (i : ℕ) :
    (sumExactParts n ℓ).parts.count i = ∑ p ∈ exactPartsFinset n ℓ, p.parts.count i := by
  rw [sumExactParts_parts, Multiset.count_sum']

private lemma multiset_map_finset_sum {α β γ : Type*} (s : Finset α) (f : α → Multiset β)
    (g : β → γ) :
    (∑ x ∈ s, f x).map g = ∑ x ∈ s, (f x).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- For `1 ≤ ℓ`, `avgNormIntegral n ℓ` equals the integral of the normalized partition polynomial
of the combined partition `sumExactParts n ℓ`. -/
theorem avgNormIntegral_eq_integral_sumExactParts {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    avgNormIntegral n ℓ = ∫ x in (0 : ℝ)..1, (normPartitionPoly (sumExactParts n ℓ)).eval x := by
  rw [avgNormIntegral_def, integral_normPartitionPoly_eq_sum_parts, card_sumExactParts,
    sumExactParts_parts, multiset_map_finset_sum, Multiset.sum_sum]
  rcases Finset.eq_empty_or_nonempty (exactPartsFinset n ℓ) with hemp | hne
  · simp [hemp]
  · have hc_ne : ((exactPartsFinset n ℓ).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum :
        (∑ p ∈ exactPartsFinset n ℓ, ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x) =
          (∑ p ∈ exactPartsFinset n ℓ,
            (p.parts.map fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹).sum) / (ℓ : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [integral_normPartitionPoly_eq_sum_parts, mem_exactPartsFinset.mp hp]
    rw [hsum, Nat.cast_mul]
    field_simp

private lemma integral_normPartitionPoly_eq_sum_Icc_of_le {n : ℕ} (p : Nat.Partition n) {k : ℕ}
    (hk : ∀ a ∈ p.parts, a ≤ k) :
    ∫ x in (0 : ℝ)..1, (normPartitionPoly p).eval x =
      (∑ i ∈ Finset.Icc 1 k, (p.parts.count i : ℝ) / ((i : ℝ) + 1)) / (p.parts.card : ℝ) := by
  rw [integral_normPartitionPoly]
  congr 1
  rcases le_total p.largestPart k with hlk | hkl
  · refine Finset.sum_subset (Finset.Icc_subset_Icc_right hlk) fun i hi hi_not ↦ ?_
    have hi_not_mem : i ∉ p.parts := fun himem ↦
      hi_not (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, p.le_largestPart_of_mem himem⟩)
    rw [Multiset.count_eq_zero_of_notMem hi_not_mem, Nat.cast_zero, zero_div]
  · symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hkl) fun i hi hi_not ↦ ?_
    have hi_not_mem : i ∉ p.parts := fun himem ↦
      hi_not (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hk i himem⟩)
    rw [Multiset.count_eq_zero_of_notMem hi_not_mem, Nat.cast_zero, zero_div]

private lemma sum_Icc_inv_add_one {m : ℕ} :
    ∑ i ∈ Finset.Icc 1 m, ((i : ℝ) + 1)⁻¹ = (harmonic (m + 1) : ℝ) - 1 := by
  induction m with
  | zero => norm_num [harmonic_succ, harmonic_zero]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, harmonic_succ (m + 1)]
    push_cast
    ring

/-! ### Conjecture on Monotonicity of Fixed-Length Average Integrals -/

/-- Conjecture that for every positive integer `n`, the average integral $\mathrm{Avg}(n, \ell)$ is
nondecreasing in the number of parts `ℓ` across `1 ≤ ℓ < ℓ + 1 ≤ n`. -/
def AvgIntegralMonotone : Prop :=
  ∀ ⦃n ℓ : ℕ⦄, 1 ≤ ℓ → ℓ + 1 ≤ n → avgNormIntegral n ℓ ≤ avgNormIntegral n (ℓ + 1)

/-- Definitional unfolding of `Papers.arxiv_2108_00943.AvgIntegralMonotone`. -/
theorem avgIntegralMonotone_def :
    AvgIntegralMonotone =
      (∀ ⦃n ℓ : ℕ⦄, 1 ≤ ℓ → ℓ + 1 ≤ n → avgNormIntegral n ℓ ≤ avgNormIntegral n (ℓ + 1)) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2108_00943.AvgIntegralMonotone`. -/
@[grind =]
theorem avgIntegralMonotone_iff :
    AvgIntegralMonotone ↔
      ∀ ⦃n ℓ : ℕ⦄, 1 ≤ ℓ → ℓ + 1 ≤ n → avgNormIntegral n ℓ ≤ avgNormIntegral n (ℓ + 1) :=
  Iff.rfl

/-! ### Exact Formulas for `ℓ = 1` and `ℓ = 2` and `Avg(n, 1) ≤ Avg(n, 2)` -/

/-- For `1 ≤ n`, the indiscrete partition `⟨n⟩` is the unique partition of `n` into `1` part. -/
theorem exactPartsFinset_one {n : ℕ} (hn : 1 ≤ n) :
    exactPartsFinset n 1 = {indiscrete n} := by
  ext p
  rw [mem_exactPartsFinset, Finset.mem_singleton]
  constructor
  · intro hcard
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard
    have hsum := p.parts_sum
    rw [ha, Multiset.sum_singleton] at hsum
    exact Nat.Partition.ext (by rw [ha, hsum, indiscrete_parts (by omega)])
  · rintro rfl
    rw [indiscrete_parts (by omega), Multiset.card_singleton]

/-- For `1 ≤ n`, $\mathrm{Avg}(n, 1) = \frac{1}{n + 1}$. -/
theorem avgNormIntegral_one {n : ℕ} (hn : 1 ≤ n) :
    avgNormIntegral n 1 = 1 / ((n : ℝ) + 1) := by
  rw [avgNormIntegral_def, exactPartsFinset_one hn, Finset.sum_singleton, Finset.card_singleton,
    Nat.cast_one, div_one, integral_normPartitionPoly_eq_sum_parts, indiscrete_parts (by omega)]
  simp [one_div]

private def twoPart (n j : ℕ) : Nat.Partition n :=
  if h : 1 ≤ j ∧ j < n then
    ⟨j ::ₘ {n - j},
      fun ha ↦ by
        rcases Multiset.mem_cons.mp ha with rfl | ha'
        · omega
        · rw [Multiset.mem_singleton.mp ha']; omega,
      by rw [Multiset.sum_cons, Multiset.sum_singleton]; omega⟩
  else
    indiscrete n

private lemma twoPart_parts {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    (twoPart n j).parts = j ::ₘ {n - j} := by
  have h : 1 ≤ j ∧ j < n := ⟨hj1, hjn⟩
  simp [twoPart, h]

private lemma exactPartsFinset_two_eq_image (n : ℕ) :
    exactPartsFinset n 2 = (Finset.Icc 1 (n / 2)).image (twoPart n) := by
  ext p
  simp only [mem_exactPartsFinset, Finset.mem_image, Finset.mem_Icc]
  constructor
  · intro hcard
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < p.parts.card)
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha
    have hs_card : s.card = 1 := by rw [hs, Multiset.card_cons] at hcard; omega
    obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hs_card
    have ha_pos : 1 ≤ a := p.parts_pos (hs ▸ Multiset.mem_cons_self a _)
    have hb_pos : 1 ≤ b :=
      p.parts_pos (hs ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self b))
    have hab : a + b = n := by
      have := p.parts_sum
      rwa [hs, Multiset.sum_cons, Multiset.sum_singleton] at this
    refine ⟨min a b, ⟨by omega, by omega⟩, Nat.Partition.ext ?_⟩
    rw [twoPart_parts (by omega) (by omega), hs]
    rcases le_total a b with hle | hle
    · rw [min_eq_left hle, show n - a = b by omega]
    · rw [min_eq_right hle, show n - b = a by omega]
      exact Multiset.cons_swap b a 0
  · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
    rw [twoPart_parts hj1 (by omega)]
    simp

private lemma injOn_twoPart (n : ℕ) : Set.InjOn (twoPart n) (Finset.Icc 1 (n / 2)) := by
  intro j₁ hj₁ j₂ hj₂ h
  have hj₁' := Finset.mem_Icc.mp hj₁
  have hj₂' := Finset.mem_Icc.mp hj₂
  have hparts := congrArg Nat.Partition.parts h
  rw [twoPart_parts hj₁'.1 (by omega), twoPart_parts hj₂'.1 (by omega)] at hparts
  have hmem : j₁ ∈ (j₂ ::ₘ {n - j₂} : Multiset ℕ) := hparts ▸ Multiset.mem_cons_self j₁ _
  rcases Multiset.mem_cons.mp hmem with heq | heq
  · exact heq
  · rw [Multiset.mem_singleton] at heq
    omega

/-- The number of partitions of `n` into `2` parts equals `n / 2`. -/
theorem card_exactPartsFinset_two (n : ℕ) : (exactPartsFinset n 2).card = n / 2 := by
  rw [exactPartsFinset_two_eq_image, Finset.card_image_of_injOn (injOn_twoPart n), Nat.card_Icc]
  omega

/-- In `sumExactParts n 2`, each part size `1 ≤ i ≤ n - 1` appears with multiplicity `2` if
`2 * i = n` and multiplicity `1` otherwise. -/
theorem sumExactParts_two_count {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    (sumExactParts n 2).parts.count i = if 2 * i = n then 2 else 1 := by
  rw [count_sumExactParts, exactPartsFinset_two_eq_image,
    Finset.sum_image (fun x hx y hy h ↦ injOn_twoPart n hx hy h)]
  have hterm : ∀ x ∈ Finset.Icc 1 (n / 2),
      (twoPart n x).parts.count i =
        (if x = i then 1 else 0) + (if x = n - i then 1 else 0) := by
    intro x hx
    have hx' := Finset.mem_Icc.mp hx
    rw [twoPart_parts hx'.1 (by omega), Multiset.count_cons, Multiset.count_singleton]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl fun x hx ↦ hterm x hx, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_Icc]
  by_cases hmid : 2 * i = n <;> split_ifs <;> omega

/-- No part of size `i ≥ n` (or `i = 0`) occurs in `sumExactParts n 2`. -/
theorem sumExactParts_two_count_of_ge {n i : ℕ} (hi : i = 0 ∨ n ≤ i) :
    (sumExactParts n 2).parts.count i = 0 := by
  refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
  rw [sumExactParts_parts, Multiset.mem_sum] at hmem
  rcases hmem with ⟨p, hp, hip⟩
  have hp_card : p.parts.card = 2 := mem_exactPartsFinset.mp hp
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hip
  have hs_card : s.card = 1 := by rw [hs, Multiset.card_cons] at hp_card; omega
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hs_card
  have hi_pos : 1 ≤ i := p.parts_pos hip
  have hb_pos : 1 ≤ b := p.parts_pos (hs ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self b))
  have hsum := p.parts_sum
  rw [hs, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  omega

private lemma sumExactParts_two_parts_le {n a : ℕ} (ha : a ∈ (sumExactParts n 2).parts) :
    a ≤ n - 1 := by
  by_contra hlt
  have h0 : (sumExactParts n 2).parts.count a = 0 :=
    sumExactParts_two_count_of_ge (Or.inr (by omega))
  exact Multiset.count_pos.mpr ha |>.ne' h0

/-- For odd `n ≥ 3`, $\mathrm{Avg}(n, 2) = \frac{H_n - 1}{2 \lfloor n / 2 \rfloor}$. -/
theorem avgNormIntegral_two_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    avgNormIntegral n 2 = ((harmonic n : ℝ) - 1) / (2 * ((n / 2 : ℕ) : ℝ)) := by
  have hcard : ((sumExactParts n 2).parts.card : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
    rw [card_sumExactParts, card_exactPartsFinset_two, Nat.cast_mul, Nat.cast_ofNat]
  rw [avgNormIntegral_eq_integral_sumExactParts (by omega),
    integral_normPartitionPoly_eq_sum_Icc_of_le _ fun _ ha ↦ sumExactParts_two_parts_le ha, hcard]
  have hsum :
      ∑ i ∈ Finset.Icc 1 (n - 1), ((sumExactParts n 2).parts.count i : ℝ) / ((i : ℝ) + 1) =
        ∑ i ∈ Finset.Icc 1 (n - 1), ((i : ℝ) + 1)⁻¹ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    rw [sumExactParts_two_count hi'.1 hi'.2]
    have hne : 2 * i ≠ n := by
      rcases hodd with ⟨k, rfl⟩
      omega
    simp [hne, one_div]
  rw [hsum, sum_Icc_inv_add_one, Nat.sub_add_cancel (by omega)]

/-- For even `n ≥ 2`, $\mathrm{Avg}(n, 2) = \frac{H_n - 1 + 2 / (n + 2)}{2 \lfloor n / 2 \rfloor}$
(repairing the extra-part term $\frac{1}{n/2 + 1} = \frac{2}{n + 2}$ in place of $\frac{2}{n}$). -/
theorem avgNormIntegral_two_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    avgNormIntegral n 2 =
      ((harmonic n : ℝ) - 1 + 2 / ((n : ℝ) + 2)) / (2 * ((n / 2 : ℕ) : ℝ)) := by
  have hcard : ((sumExactParts n 2).parts.card : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by
    rw [card_sumExactParts, card_exactPartsFinset_two, Nat.cast_mul, Nat.cast_ofNat]
  rw [avgNormIntegral_eq_integral_sumExactParts (by omega),
    integral_normPartitionPoly_eq_sum_Icc_of_le _ fun _ ha ↦ sumExactParts_two_parts_le ha, hcard]
  rcases heven with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  have hsum :
      ∑ i ∈ Finset.Icc 1 (k + k - 1),
          ((sumExactParts (k + k) 2).parts.count i : ℝ) / ((i : ℝ) + 1) =
        (∑ i ∈ Finset.Icc 1 (k + k - 1), ((i : ℝ) + 1)⁻¹) +
          ∑ i ∈ Finset.Icc 1 (k + k - 1), if i = k then (((i : ℝ) + 1)⁻¹ : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    rw [sumExactParts_two_count hi'.1 hi'.2]
    by_cases hik : i = k
    · subst hik
      have h2i : 2 * i = i + i := by omega
      simp only [h2i, ↓reduceIte]
      push_cast
      ring
    · have hne2 : 2 * i ≠ k + k := by omega
      simp [hne2, hik, one_div]
  have hite :
      (∑ i ∈ Finset.Icc 1 (k + k - 1), if i = k then (((i : ℝ) + 1)⁻¹ : ℝ) else 0) =
        2 / (((k + k : ℕ) : ℝ) + 2) := by
    have hmem : k ∈ Finset.Icc 1 (k + k - 1) := Finset.mem_Icc.mpr ⟨hk, by omega⟩
    rw [Finset.sum_ite_eq']
    simp only [hmem, ↓reduceIte]
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hsum, hite, sum_Icc_inv_add_one, Nat.sub_add_cancel (by omega)]

/-- Refutation of the printed even-`n` formula $\frac{1}{2 \lfloor n/2 \rfloor}(H_n - 1 + 2/n)$ at
both $n = 2$ (where $\mathrm{Avg}(2, 2) = 1 / 2 \ne 3 / 4$) and $n = 4$ (where
$\mathrm{Avg}(4, 2) = 17 / 48 \ne 19 / 48$). -/
theorem not_avgNormIntegral_two_even_printed_eq :
    avgNormIntegral 2 2 ≠
        ((harmonic 2 : ℝ) - 1 + 2 / (2 : ℝ)) / (2 * ((2 / 2 : ℕ) : ℝ)) ∧
      avgNormIntegral 4 2 ≠
        ((harmonic 4 : ℝ) - 1 + 2 / (4 : ℝ)) / (2 * ((4 / 2 : ℕ) : ℝ)) := by
  constructor
  · rw [avgNormIntegral_two_even (by omega) ⟨1, rfl⟩]
    norm_num [harmonic_succ, harmonic_zero]
  · rw [avgNormIntegral_two_even (by omega) ⟨2, rfl⟩]
    norm_num [harmonic_succ, harmonic_zero]

private lemma harmonic_mono_le {a b : ℕ} (hab : a ≤ b) : harmonic a ≤ harmonic b := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
    fun _ _ _ ↦ by positivity

/-- For every integer `n ≥ 2`, $\mathrm{Avg}(n, 1) \le \mathrm{Avg}(n, 2)$. -/
theorem avgNormIntegral_one_le_two {n : ℕ} (hn : 2 ≤ n) :
    avgNormIntegral n 1 ≤ avgNormIntegral n 2 := by
  rcases eq_or_ne n 2 with rfl | hn2
  · rw [avgNormIntegral_one (by omega), avgNormIntegral_self (by omega)]
    norm_num
  rcases eq_or_ne n 3 with rfl | hn3
  · rw [avgNormIntegral_one (by omega), avgNormIntegral_two_odd (by omega) ⟨1, by omega⟩]
    norm_num [harmonic_succ, harmonic_zero]
  have hn4 : 4 ≤ n := by omega
  rw [avgNormIntegral_one (by omega)]
  have hharm4 : (1 : ℝ) ≤ (harmonic n : ℝ) - 1 := by
    have hle : (harmonic 4 : ℝ) ≤ (harmonic n : ℝ) := Rat.cast_mono (harmonic_mono_le hn4)
    have h4 : (harmonic 4 : ℝ) = 25 / 12 := by norm_num [harmonic_succ, harmonic_zero]
    linarith
  have hden_pos : (0 : ℝ) < 2 * ((n / 2 : ℕ) : ℝ) := by
    have : 1 ≤ n / 2 := by omega
    positivity
  have hden_le : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
    have : 2 * (n / 2) ≤ n + 1 := by omega
    exact_mod_cast this
  have hbase : 1 / ((n : ℝ) + 1) ≤ ((harmonic n : ℝ) - 1) / (2 * ((n / 2 : ℕ) : ℝ)) := by
    calc 1 / ((n : ℝ) + 1)
        ≤ ((harmonic n : ℝ) - 1) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right hharm4 (by positivity)
      _ ≤ ((harmonic n : ℝ) - 1) / (2 * ((n / 2 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
  rcases Nat.even_or_odd n with heven | hodd
  · rw [avgNormIntegral_two_even (by omega) heven]
    refine hbase.trans (div_le_div_of_nonneg_right ?_ hden_pos.le)
    have : (0 : ℝ) ≤ 2 / ((n : ℝ) + 2) := by positivity
    linarith
  · rw [avgNormIntegral_two_odd (by omega) hodd]
    exact hbase

/-- Sharpness of the `2 ≤ n` guard in `avgNormIntegral_one_le_two`: at `n = 1`,
`avgNormIntegral 1 1 = 1 / 2` while `exactPartsFinset 1 2` is empty (`avgNormIntegral 1 2 = 0`). -/
theorem not_avgNormIntegral_one_le_two_at_one : ¬(avgNormIntegral 1 1 ≤ avgNormIntegral 1 2) := by
  rw [avgNormIntegral_one le_rfl, avgNormIntegral_eq_zero_of_lt (by omega)]
  norm_num

private def partFourThree : Nat.Partition 4 where
  parts := 2 ::ₘ 1 ::ₘ {1}
  parts_pos ha := by
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> omega
  parts_sum := by decide

private lemma exactPartsFinset_four_three : exactPartsFinset 4 3 = {partFourThree} := by
  ext p
  rw [mem_exactPartsFinset, Finset.mem_singleton]
  constructor
  · intro hcard
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < p.parts.card)
    obtain ⟨s₁, hs₁⟩ := Multiset.exists_cons_of_mem ha
    have hs₁_card : s₁.card = 2 := by rw [hs₁, Multiset.card_cons] at hcard; omega
    obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s₁.card)
    obtain ⟨s₂, hs₂⟩ := Multiset.exists_cons_of_mem hb
    have hs₂_card : s₂.card = 1 := by rw [hs₂, Multiset.card_cons] at hs₁_card; omega
    obtain ⟨c, rfl⟩ := Multiset.card_eq_one.mp hs₂_card
    have ha1 : 1 ≤ a := p.parts_pos (hs₁ ▸ Multiset.mem_cons_self a _)
    have hb1 : 1 ≤ b :=
      p.parts_pos (hs₁ ▸ Multiset.mem_cons_of_mem (hs₂ ▸ Multiset.mem_cons_self b _))
    have hc1 : 1 ≤ c := p.parts_pos <| hs₁ ▸ Multiset.mem_cons_of_mem
      (hs₂ ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self c))
    have hsum : a + b + c = 4 := by
      have := p.parts_sum
      rw [hs₁, hs₂, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
      omega
    refine Nat.Partition.ext (Multiset.ext.mpr fun m ↦ ?_)
    rw [hs₁, hs₂]
    dsimp only [partFourThree]
    simp only [Multiset.count_cons, Multiset.count_singleton]
    rcases (show (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2)
      by omega) with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      split_ifs <;> omega
  · rintro rfl
    simp [partFourThree]

/-- Verification of `Avg(n, ℓ) ≤ Avg(n, ℓ + 1)` for all `1 ≤ ℓ < ℓ + 1 ≤ n ≤ 4`. -/
theorem avgNormIntegral_monotone_le_four {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓn : ℓ + 1 ≤ n) (hn : n ≤ 4) :
    avgNormIntegral n ℓ ≤ avgNormIntegral n (ℓ + 1) := by
  rcases eq_or_ne ℓ 1 with rfl | hℓ1
  · exact avgNormIntegral_one_le_two (by omega)
  rcases eq_or_ne (ℓ + 1) n with htop | htop
  · rw [htop, avgNormIntegral_self (by omega)]
    exact avgNormIntegral_le_half n ℓ
  have hcases : n = 4 ∧ ℓ = 2 := by omega
  rcases hcases with ⟨rfl, rfl⟩
  rw [avgNormIntegral_two_even (by omega) ⟨2, rfl⟩, avgNormIntegral_def,
    exactPartsFinset_four_three, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
    div_one, integral_normPartitionPoly_eq_sum_parts]
  dsimp only [partFourThree]
  norm_num [harmonic_succ, harmonic_zero]

/-! ### Asymptotic Bounds for `ℓ = 2, 3` and `Avg(n, 2) ≤ Avg(n, 3)` for Large `n` -/

/-- Upper bound $\mathrm{Avg}(n, 2) \le \frac{1 + \ln n}{n - 1}$ valid for every `n ≥ 2`. -/
theorem avgNormIntegral_two_le {n : ℕ} (hn : 2 ≤ n) :
    avgNormIntegral n 2 ≤ (1 + Real.log n) / ((n : ℝ) - 1) := by
  have hharm : (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rcases Nat.even_or_odd n with heven | hodd
  · rw [avgNormIntegral_two_even hn heven]
    have hden_eq : (2 * ((n / 2 : ℕ) : ℝ) : ℝ) = (n : ℝ) := by
      have : 2 * (n / 2) = n := by rcases heven with ⟨k, rfl⟩; omega
      exact_mod_cast this
    rw [hden_eq]
    have hextra : 2 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc ((harmonic n : ℝ) - 1 + 2 / ((n : ℝ) + 2)) / (n : ℝ)
        ≤ (1 + Real.log n) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (1 + Real.log n) / ((n : ℝ) - 1) :=
          div_le_div_of_nonneg_left (by linarith) hn1_pos (by linarith)
  · have hn3 : 3 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
    rw [avgNormIntegral_two_odd hn3 hodd]
    have hden_eq : (2 * ((n / 2 : ℕ) : ℝ) : ℝ) = (n : ℝ) - 1 := by
      have : 2 * (n / 2) = n - 1 := by rcases hodd with ⟨k, rfl⟩; omega
      rw [show (2 * ((n / 2 : ℕ) : ℝ) : ℝ) = ((2 * (n / 2) : ℕ) : ℝ) by push_cast; rfl, this,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [hden_eq]
    exact div_le_div_of_nonneg_right (by linarith) hn1_pos.le

private lemma card_filter_count_ge_one_three {n i : ℕ} (hi : 1 ≤ i) :
    ((exactPartsFinset n 3).filter fun p ↦ 1 ≤ p.parts.count i).card = (n - i) / 2 := by
  rcases le_or_gt (n - i) 1 with hsmall | hlarge
  · rw [show (n - i) / 2 = 0 by omega, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hcnt
    have hcard : p.parts.card = 3 := mem_exactPartsFinset.mp hp
    have himem : i ∈ p.parts := Multiset.count_pos.mp hcnt
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem himem
    have hs_card : s.card = 2 := by rw [hs, Multiset.card_cons] at hcard; omega
    have hs_ge : 2 ≤ s.sum := by
      simpa [hs_card] using s.card_nsmul_le_sum (a := 1) fun b hb ↦
        p.parts_pos (hs ▸ Multiset.mem_cons_of_mem hb)
    have hsum := p.parts_sum
    rw [hs, Multiset.sum_cons] at hsum
    omega
  · rw [← card_exactPartsFinset_two (n - i)]
    refine Finset.card_bij
      (fun p hp ↦
        ⟨p.parts.erase i,
          fun ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha),
          by
            have himem : i ∈ p.parts := Multiset.count_pos.mp (Finset.mem_filter.mp hp).2
            have hsum := p.parts_sum
            rw [← Multiset.cons_erase himem, Multiset.sum_cons] at hsum
            omega⟩)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_)
    · rw [mem_exactPartsFinset]
      dsimp only
      have hp' := Finset.mem_filter.mp hp
      have himem : i ∈ p.parts := Multiset.count_pos.mp hp'.2
      have hcard := mem_exactPartsFinset.mp hp'.1
      rw [← Multiset.cons_erase himem, Multiset.card_cons] at hcard
      omega
    · have himem₁ : i ∈ p₁.parts := Multiset.count_pos.mp (Finset.mem_filter.mp hp₁).2
      have himem₂ : i ∈ p₂.parts := Multiset.count_pos.mp (Finset.mem_filter.mp hp₂).2
      have herase : p₁.parts.erase i = p₂.parts.erase i := congrArg Nat.Partition.parts h
      exact Nat.Partition.ext <| by
        rw [← Multiset.cons_erase himem₁, ← Multiset.cons_erase himem₂, herase]
    · have hq_card : q.parts.card = 2 := mem_exactPartsFinset.mp hq
      let p : Nat.Partition n :=
        ⟨i ::ₘ q.parts,
          fun ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ by omega) q.parts_pos,
          by rw [Multiset.sum_cons, q.parts_sum]; omega⟩
      refine ⟨p, Finset.mem_filter.mpr ⟨?_, ?_⟩, Nat.Partition.ext ?_⟩
      · rw [mem_exactPartsFinset]
        simp [p, hq_card]
      · exact Multiset.count_pos.mpr (Multiset.mem_cons_self i q.parts)
      · simp [p]

private lemma card_filter_count_ge_two_three {n i : ℕ} (hi : 1 ≤ i) :
    ((exactPartsFinset n 3).filter fun p ↦ 2 ≤ p.parts.count i).card =
      if 2 * i < n then 1 else 0 := by
  split_ifs with hlt
  · let p₀ : Nat.Partition n :=
      ⟨i ::ₘ i ::ₘ {n - 2 * i},
        fun ha ↦ by
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> omega,
        by simp; omega⟩
    have hEq : ((exactPartsFinset n 3).filter fun p ↦ 2 ≤ p.parts.count i) = {p₀} := by
      ext p
      rw [Finset.mem_filter, mem_exactPartsFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hcard, hcnt⟩
        obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp hcnt)
        have hu_card : u.card = 1 := by
          rw [hu, Multiset.card_add, Multiset.card_replicate] at hcard; omega
        obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hu_card
        have hb : b = n - 2 * i := by
          have hsum := p.parts_sum
          rw [hu, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton,
            smul_eq_mul] at hsum
          omega
        refine Nat.Partition.ext ?_
        rw [hu, hb]
        rfl
      · rintro rfl
        refine ⟨by simp [p₀], ?_⟩
        dsimp only [p₀]
        rw [Multiset.count_cons_self, Multiset.count_cons_self]
        omega
    rw [hEq, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hcnt
    have hcard : p.parts.card = 3 := mem_exactPartsFinset.mp hp
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp hcnt)
    have hu_card : u.card = 1 := by
      rw [hu, Multiset.card_add, Multiset.card_replicate] at hcard; omega
    obtain ⟨b, rfl⟩ := Multiset.card_eq_one.mp hu_card
    have hb_pos : 1 ≤ b :=
      p.parts_pos (hu ▸ Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self b)))
    have hsum := p.parts_sum
    rw [hu, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_singleton, smul_eq_mul] at hsum
    omega

private lemma card_filter_count_ge_three_three {n i : ℕ} (hi : 1 ≤ i) :
    ((exactPartsFinset n 3).filter fun p ↦ 3 ≤ p.parts.count i).card =
      if 3 * i = n then 1 else 0 := by
  split_ifs with heq
  · let p₀ : Nat.Partition n :=
      ⟨Multiset.replicate 3 i,
        fun ha ↦ by rw [(Multiset.mem_replicate.mp ha).2]; omega,
        by rw [Multiset.sum_replicate, smul_eq_mul, heq]⟩
    have hEq : ((exactPartsFinset n 3).filter fun p ↦ 3 ≤ p.parts.count i) = {p₀} := by
      ext p
      rw [Finset.mem_filter, mem_exactPartsFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨hcard, hcnt⟩
        have hle := Multiset.count_le_card i p.parts
        have hcnt3 : p.parts.count i = 3 := by omega
        obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp
          (Multiset.le_count_iff_replicate_le.mp hcnt)
        have hu_card : u.card = 0 := by
          rw [hu, Multiset.card_add, Multiset.card_replicate] at hcard; omega
        rw [Multiset.card_eq_zero.mp hu_card, add_zero] at hu
        exact Nat.Partition.ext hu
      · rintro rfl
        simp [p₀]
    rw [hEq, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hcnt
    have hcard : p.parts.card = 3 := mem_exactPartsFinset.mp hp
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp hcnt)
    have hu_card : u.card = 0 := by
      rw [hu, Multiset.card_add, Multiset.card_replicate] at hcard; omega
    rw [Multiset.card_eq_zero.mp hu_card, add_zero] at hu
    have hsum := p.parts_sum
    rw [hu, Multiset.sum_replicate, smul_eq_mul] at hsum
    exact heq hsum

/-- Exact multiplicity of any positive part `i` in `sumExactParts n 3`:
`(n - i) / 2 + [2 * i < n] + [3 * i = n]`. -/
theorem sumExactParts_three_count {n i : ℕ} (hi : 1 ≤ i) :
    (sumExactParts n 3).parts.count i =
      (n - i) / 2 + (if 2 * i < n then 1 else 0) + (if 3 * i = n then 1 else 0) := by
  rw [count_sumExactParts]
  have hsplit : ∀ p ∈ exactPartsFinset n 3,
      p.parts.count i =
        (if 1 ≤ p.parts.count i then 1 else 0) +
          (if 2 ≤ p.parts.count i then 1 else 0) +
          (if 3 ≤ p.parts.count i then 1 else 0) := by
    intro p hp
    have hle : p.parts.count i ≤ 3 :=
      (Multiset.count_le_card i p.parts).trans_eq (mem_exactPartsFinset.mp hp)
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_boole, Nat.cast_id]
  rw [card_filter_count_ge_one_three hi, card_filter_count_ge_two_three hi,
    card_filter_count_ge_three_three hi]

/-- Multiplicity lower bound for `sumExactParts n 3`: for any `n` and `1 ≤ i`, part size `i`
occurs at least `(n - i) / 2` times across all partitions of `n` into `3` parts. -/
theorem le_count_sumExactParts_three (n : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    (n - i) / 2 ≤ (sumExactParts n 3).parts.count i := by
  rw [sumExactParts_three_count hi]
  omega

private lemma avgNormIntegral_three_eq_sum_Icc {n : ℕ} (hn : 3 ≤ n) :
    avgNormIntegral n 3 =
      (∑ i ∈ Finset.Icc 1 (n - 2),
        ((((n - i) / 2 + (if 2 * i < n then 1 else 0) +
            (if 3 * i = n then 1 else 0) : ℕ) : ℝ) / ((i : ℝ) + 1))) /
        (3 * (exactPartsCount 3 n : ℝ)) := by
  have hall_le : ∀ a ∈ (sumExactParts n 3).parts, a ≤ n - 2 := by
    intro a ha
    rw [sumExactParts_parts, Multiset.mem_sum] at ha
    rcases ha with ⟨p, hp, hap⟩
    have hcard : p.parts.card = 3 := mem_exactPartsFinset.mp hp
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hap
    have hs_card : s.card = 2 := by rw [hs, Multiset.card_cons] at hcard; omega
    have hs_ge : 2 ≤ s.sum := by
      simpa [hs_card] using s.card_nsmul_le_sum (a := 1) fun b hb ↦
        p.parts_pos (hs ▸ Multiset.mem_cons_of_mem hb)
    have hsum := p.parts_sum
    rw [hs, Multiset.sum_cons] at hsum
    omega
  have hcard : ((sumExactParts n 3).parts.card : ℝ) = 3 * (exactPartsCount 3 n : ℝ) := by
    rw [card_sumExactParts, card_exactPartsFinset, Nat.cast_mul, Nat.cast_ofNat]
  rw [avgNormIntegral_eq_integral_sumExactParts (by omega),
    integral_normPartitionPoly_eq_sum_Icc_of_le _ hall_le, hcard]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [sumExactParts_three_count (Finset.mem_Icc.mp hi).1]

private lemma log_49_gt : (19 / 5 : ℝ) < Real.log 49 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp_inv : (49 / 50 : ℝ) ≤ Real.exp (-(1 / 50 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 50 : ℝ))
    linarith
  have hexp_step : Real.exp (1 / 50 : ℝ) ≤ 50 / 49 := by
    have hmul :
        Real.exp (1 / 50 : ℝ) * (49 / 50) ≤
          Real.exp (1 / 50 : ℝ) * Real.exp (-(1 / 50 : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_inv (Real.exp_pos _).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hpow : Real.exp (1 / 50 : ℝ) ^ 190 ≤ (50 / 49 : ℝ) ^ 190 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hexp_step 190
  rw [← Real.exp_nat_mul] at hpow
  have h190 : (190 : ℕ) * (1 / 50 : ℝ) = 19 / 5 := by norm_num
  rw [h190] at hpow
  exact hpow.trans_lt (by norm_num)

/-- Counterexample at `n = 50` to the intermediate Riemann-sum direction on line 580:
$\sum_{i=1}^{48} \frac{\lfloor (50 - i)/2 \rfloor}{i + 1} < \int_0^{48} \frac{g(x)}{x + 1}\,dx$. -/
theorem not_sum_lb_ge_integral_g_div_at_50 :
    ∑ i ∈ Finset.Icc 1 48, (((50 - i) / 2 : ℕ) : ℝ) / ((i : ℝ) + 1) <
      (50 / 2 - 1 : ℝ) * Real.log 49 - ((48 : ℝ) - Real.log 49) * ((50 / 2 : ℝ) / 48) := by
  have hr : ∑ i ∈ Finset.Icc 1 48, (((50 - i) / 2 : ℕ) : ℝ) / ((i : ℝ) + 1) < 64 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ]
  have hlog := log_49_gt
  linarith

/-- Counterexample at `n = 50` to the displayed inequality on lines 579–581 directly on
`avgNormIntegral 50 3`: $\mathrm{Avg}(50, 3)$ itself is strictly smaller than
$\frac{1}{3 p_3(50)} \left((25 - 1)\ln 49 - (48 - \ln 49)\frac{25}{48}\right)$. -/
theorem not_avgNormIntegral_three_ge_printed_bound_at_50 :
    avgNormIntegral 50 3 <
      ((50 / 2 - 1 : ℝ) * Real.log 49 - ((48 : ℝ) - Real.log 49) * ((50 / 2 : ℝ) / 48)) /
        (3 * (exactPartsCount 3 50 : ℝ)) := by
  rw [avgNormIntegral_three_eq_sum_Icc (by omega)]
  have hp50 : 0 < exactPartsCount 3 50 := by
    have hch := choose_le_factorial_mul_exactPartsCount (k := 3) (n := 50) (by omega) (by omega)
    have hpos : 0 < (50 - 1).choose (3 - 1) := by decide
    have hfac : (3) ! = 6 := by decide
    rw [hfac] at hch
    omega
  have hden_pos : (0 : ℝ) < 3 * (exactPartsCount 3 50 : ℝ) := by positivity
  refine div_lt_div_of_pos_right ?_ hden_pos
  have hr :
      ∑ i ∈ Finset.Icc 1 (50 - 2),
        ((((50 - i) / 2 + (if 2 * i < 50 then 1 else 0) +
            (if 3 * i = 50 then 1 else 0) : ℕ) : ℝ) / ((i : ℝ) + 1)) < 67 := by
    rw [show 50 - 2 = 48 by rfl, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ]
  have hlog := log_49_gt
  linarith

/-- For every `n ≥ 2`, `12` times the number of `3`-part partitions of `n` is at most
`n * (n + 2)`. -/
theorem twelve_mul_card_exactPartsFinset_three_le {n : ℕ} (hn : 2 ≤ n) :
    12 * (exactPartsFinset n 3).card ≤ n * (n + 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 2 with rfl | hn2
    · rw [exactPartsFinset_eq_empty_of_lt (by omega)]; norm_num
    rcases eq_or_ne n 3 with rfl | hn3
    · rw [exactPartsFinset_self 3, Finset.card_singleton]; norm_num
    rcases eq_or_ne n 4 with rfl | hn4
    · rw [exactPartsFinset_four_three, Finset.card_singleton]; norm_num
    have hn5 : 5 ≤ n := by omega
    have hsplit : (exactPartsFinset n 3).card =
        ((exactPartsFinset n 3).filter fun p ↦ 1 ≤ p.parts.count 1).card +
          ((exactPartsFinset n 3).filter fun p ↦ ¬(1 ≤ p.parts.count 1)).card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have h1 : ((exactPartsFinset n 3).filter fun p ↦ 1 ≤ p.parts.count 1).card = (n - 1) / 2 :=
      card_filter_count_ge_one_three le_rfl
    have h2 : ((exactPartsFinset n 3).filter fun p ↦ ¬(1 ≤ p.parts.count 1)).card ≤
        (exactPartsFinset (n - 3) 3).card := by
      have hsum_sub : ∀ s : Multiset ℕ, (∀ a ∈ s, 2 ≤ a) → (s.map (· - 1)).sum + s.card = s.sum :=
        fun s hs ↦ by
          induction s using Multiset.induction_on with
          | empty => simp
          | cons a t iht =>
            have ha : 2 ≤ a := hs a (Multiset.mem_cons_self a t)
            have ht := iht fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
            omega
      let shift : {p : Nat.Partition n // p.parts.card = 3 ∧ ¬(1 ≤ p.parts.count 1)} →
          Nat.Partition (n - 3) := fun p ↦
        ⟨p.1.parts.map (· - 1),
          fun hb ↦ by
            obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
            have ha_pos := p.1.parts_pos ha
            have hnot1 : a ≠ 1 := fun h1 ↦ by
              subst h1
              exact p.2.2 (Multiset.count_pos.mpr ha)
            omega,
          by
            have hall2 : ∀ a ∈ p.1.parts, 2 ≤ a := fun a ha ↦ by
              have ha_pos := p.1.parts_pos ha
              have hnot1 : a ≠ 1 := fun h1 ↦ by
                subst h1; exact p.2.2 (Multiset.count_pos.mpr ha)
              omega
            have hs := hsum_sub p.1.parts hall2
            rw [p.2.1, p.1.parts_sum] at hs
            omega⟩
      refine Finset.card_le_card_of_injOn
        (fun p ↦ if hp : p.parts.card = 3 ∧ ¬(1 ≤ p.parts.count 1)
          then shift ⟨p, hp⟩ else indiscrete (n - 3))
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
      · have hp_filt := Finset.mem_filter.mp hp
        have hp' : p.parts.card = 3 ∧ ¬(1 ≤ p.parts.count 1) :=
          ⟨mem_exactPartsFinset.mp hp_filt.1, hp_filt.2⟩
        rw [Finset.mem_coe, mem_exactPartsFinset]
        dsimp only
        rw [dite_eq_left hp']
        dsimp only [shift]
        rw [Multiset.card_map]
        exact hp'.1
      · have hp₁_filt := Finset.mem_filter.mp hp₁
        have hp₂_filt := Finset.mem_filter.mp hp₂
        have hp₁' : p₁.parts.card = 3 ∧ ¬(1 ≤ p₁.parts.count 1) :=
          ⟨mem_exactPartsFinset.mp hp₁_filt.1, hp₁_filt.2⟩
        have hp₂' : p₂.parts.card = 3 ∧ ¬(1 ≤ p₂.parts.count 1) :=
          ⟨mem_exactPartsFinset.mp hp₂_filt.1, hp₂_filt.2⟩
        dsimp only at hEq
        rw [dite_eq_left hp₁', dite_eq_left hp₂'] at hEq
        have hmap := congrArg (fun q : Nat.Partition (n - 3) ↦ q.parts.map (· + 1)) hEq
        dsimp only [shift] at hmap
        have hid₁ : (p₁.parts.map (· - 1)).map (· + 1) = p₁.parts := by
          rw [Multiset.map_map]
          exact (Multiset.map_congr rfl fun a ha ↦
            Nat.sub_add_cancel (p₁.parts_pos ha)).trans (Multiset.map_id' _)
        have hid₂ : (p₂.parts.map (· - 1)).map (· + 1) = p₂.parts := by
          rw [Multiset.map_map]
          exact (Multiset.map_congr rfl fun a ha ↦
            Nat.sub_add_cancel (p₂.parts_pos ha)).trans (Multiset.map_id' _)
        rw [hid₁, hid₂] at hmap
        exact Nat.Partition.ext hmap
    have hih : 12 * (exactPartsFinset (n - 3) 3).card ≤ (n - 3) * (n - 3 + 2) :=
      ih (n - 3) (by omega) (by omega)
    have hdiv : 12 * ((n - 1) / 2) ≤ 6 * (n - 1) := by omega
    have hstep : 6 * (n - 1) + (n - 3) * (n - 3 + 2) ≤ n * (n + 2) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 3 = m + 2 by omega]
      nlinarith
    calc 12 * (exactPartsFinset n 3).card
        = 12 * ((exactPartsFinset n 3).filter fun p ↦ 1 ≤ p.parts.count 1).card +
            12 * ((exactPartsFinset n 3).filter fun p ↦ ¬(1 ≤ p.parts.count 1)).card := by
              rw [hsplit, mul_add]
      _ ≤ 6 * (n - 1) + (n - 3) * (n - 3 + 2) := by
            rw [h1]
            exact Nat.add_le_add hdiv ((Nat.mul_le_mul_left 12 h2).trans hih)
      _ ≤ n * (n + 2) := hstep

/-- Logarithmic lower bound $\frac{2 \ln n - 4}{n + 2} \le \mathrm{Avg}(n, 3)$ valid for every
`n ≥ 3`. -/
theorem le_avgNormIntegral_three {n : ℕ} (hn : 3 ≤ n) :
    (2 * Real.log n - 4) / ((n : ℝ) + 2) ≤ avgNormIntegral n 3 := by
  rcases le_or_gt (2 * Real.log (n : ℝ) - 4) 0 with hnonpos | hpos
  · exact (div_nonpos_of_nonpos_of_nonneg hnonpos (by positivity)).trans
      (avgNormIntegral_nonneg n 3)
  have hall_le : ∀ a ∈ (sumExactParts n 3).parts, a ≤ n := by
    intro a ha
    rw [sumExactParts_parts, Multiset.mem_sum] at ha
    rcases ha with ⟨p, _, hap⟩
    exact p.le_of_mem_parts hap
  rw [avgNormIntegral_eq_integral_sumExactParts (by omega),
    integral_normPartitionPoly_eq_sum_Icc_of_le _ hall_le]
  have hsub : Finset.Icc 1 (n - 2) ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right (by omega)
  have hnum_sub :
      ∑ i ∈ Finset.Icc 1 (n - 2), (((n - i) / 2 : ℕ) : ℝ) / ((i : ℝ) + 1) ≤
        ∑ i ∈ Finset.Icc 1 n, ((sumExactParts n 3).parts.count i : ℝ) / ((i : ℝ) + 1) := by
    calc ∑ i ∈ Finset.Icc 1 (n - 2), (((n - i) / 2 : ℕ) : ℝ) / ((i : ℝ) + 1)
        ≤ ∑ i ∈ Finset.Icc 1 (n - 2),
            ((sumExactParts n 3).parts.count i : ℝ) / ((i : ℝ) + 1) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' := Finset.mem_Icc.mp hi
          have hcnt := le_count_sumExactParts_three n hi'.1
          exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcnt) (by positivity)
      _ ≤ ∑ i ∈ Finset.Icc 1 n,
            ((sumExactParts n 3).parts.count i : ℝ) / ((i : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hnum_term :
      ∀ i ∈ Finset.Icc 1 (n - 2),
        ((n : ℝ) / 2) * ((i : ℝ) + 1)⁻¹ - 1 / 2 ≤
          (((n - i) / 2 : ℕ) : ℝ) / ((i : ℝ) + 1) := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hdiv_nat : n - i ≤ 2 * ((n - i) / 2) + 1 := by omega
    have hdiv_real : ((n : ℝ) - (i : ℝ) - 1) / 2 ≤ (((n - i) / 2 : ℕ) : ℝ) := by
      have hcast : ((n - i : ℕ) : ℝ) ≤ (2 * ((n - i) / 2) + 1 : ℕ) := Nat.cast_le.mpr hdiv_nat
      rw [Nat.cast_sub (by omega : i ≤ n)] at hcast
      push_cast at hcast
      linarith
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    calc ((n : ℝ) / 2) * ((i : ℝ) + 1)⁻¹ - 1 / 2
        = ((n : ℝ) - (i : ℝ) - 1) / 2 / ((i : ℝ) + 1) := by field_simp; ring
      _ ≤ (((n - i) / 2 : ℕ) : ℝ) / ((i : ℝ) + 1) :=
          div_le_div_of_nonneg_right hdiv_real hi_pos.le
  have hnum_sum :
      ((n : ℝ) / 4) * (2 * Real.log n - 4) ≤
        ∑ i ∈ Finset.Icc 1 (n - 2), (((n - i) / 2 : ℕ) : ℝ) / ((i : ℝ) + 1) := by
    have hle := Finset.sum_le_sum hnum_term
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_inv_add_one,
      show n - 2 + 1 = n - 1 by omega, Finset.sum_const, Nat.card_Icc,
      show n - 2 + 1 - 1 = n - 2 by omega, nsmul_eq_mul, Nat.cast_sub (by omega : 2 ≤ n)] at hle
    have hlog_harm : Real.log (n : ℝ) ≤ (harmonic (n - 1) : ℝ) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using log_add_one_le_harmonic (n - 1)
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hcard_pos : 0 < (sumExactParts n 3).parts.card := by
    rw [card_sumExactParts]
    have hmem : (⟨(n - 2) ::ₘ 1 ::ₘ {1}, by
        intro a ha
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> omega,
        by simp; omega⟩ : Nat.Partition n) ∈ exactPartsFinset n 3 := by
      rw [mem_exactPartsFinset]; simp
    have := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  have hcard_le : ((sumExactParts n 3).parts.card : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 2) / 4 := by
    have h12 := twelve_mul_card_exactPartsFinset_three_le (by omega : 2 ≤ n)
    have h4 : 4 * (sumExactParts n 3).parts.card ≤ n * (n + 2) := by
      rw [card_sumExactParts]; omega
    have h4' : (4 * ((sumExactParts n 3).parts.card : ℝ) : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 2) := by
      exact_mod_cast h4
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc (2 * Real.log n - 4) / ((n : ℝ) + 2)
      = (((n : ℝ) / 4) * (2 * Real.log n - 4)) / ((n : ℝ) * ((n : ℝ) + 2) / 4) := by
          field_simp
    _ ≤ (((n : ℝ) / 4) * (2 * Real.log n - 4)) / ((sumExactParts n 3).parts.card : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hcard_pos) hcard_le
    _ ≤ (∑ i ∈ Finset.Icc 1 n, ((sumExactParts n 3).parts.count i : ℝ) / ((i : ℝ) + 1)) /
          ((sumExactParts n 3).parts.card : ℝ) :=
          div_le_div_of_nonneg_right (hnum_sum.trans hnum_sub) (Nat.cast_nonneg _)

/-- Quantitative threshold form: for every `n ≥ 1000`,
$\mathrm{Avg}(n, 2) \le \mathrm{Avg}(n, 3)$. -/
theorem avgNormIntegral_two_le_three_of_ge {n : ℕ} (hn : 1000 ≤ n) :
    avgNormIntegral n 2 ≤ avgNormIntegral n 3 := by
  have hexp_inv : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have hexp_step : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have hmul : Real.exp (1 / 4 : ℝ) * (3 / 4) ≤ Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hexp_inv (Real.exp_pos _).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hpow : Real.exp (1 / 4 : ℝ) ^ 24 ≤ (4 / 3 : ℝ) ^ 24 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hexp_step 24
  rw [← Real.exp_nat_mul] at hpow
  have h24 : (24 : ℕ) * (1 / 4 : ℝ) = 6 := by norm_num
  rw [h24] at hpow
  have hn_real : (1000 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hlog6 : (6 : ℝ) < Real.log (n : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact hpow.trans_lt (by linarith [show ((4 / 3 : ℝ) ^ 24) < 1000 by norm_num])
  have hmid : (1 + Real.log n) / ((n : ℝ) - 1) ≤ (2 * Real.log n - 4) / ((n : ℝ) + 2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  exact (avgNormIntegral_two_le (by omega)).trans
    (hmid.trans (le_avgNormIntegral_three (by omega)))

/-- For sufficiently large `n`, $\mathrm{Avg}(n, 2) \le \mathrm{Avg}(n, 3)$. -/
theorem avgNormIntegral_two_le_three_eventually :
    ∀ᶠ n in Filter.atTop, avgNormIntegral n 2 ≤ avgNormIntegral n 3 :=
  Filter.eventually_atTop.mpr ⟨1000, fun _ hn ↦ avgNormIntegral_two_le_three_of_ge hn⟩

end Papers.arxiv_2108_00943
