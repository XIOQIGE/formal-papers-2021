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
public import PaperLib.Combinatorics.Enumerative.ExponentialBell

import PaperLib.Combinatorics.Enumerative.Stirling
import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Partition Identities, Stirling Weights, and Bell Polynomial Evaluations

This module formalizes the partition-multiplicity identities and Bell-polynomial evaluations from
Section 4.2 of Roudy El Haddad, *Recurrent Sums and Partition Identities* (`arXiv:2101.09089v1`).

## Main declarations

- `Papers.arxiv_2101_09089.partition_part_lt_of_card_eq`,
  `Papers.arxiv_2101_09089.partition_part_le_of_card_eq`,
  `Papers.arxiv_2101_09089.partCount_eq_zero_of_card_eq`: upper bound $i \le m - r + 1$ on any
  part of a length-$r$ partition of $m$.
- `Papers.arxiv_2101_09089.incompleteBellPoly_factorial_eq_stirlingFirst`: evaluation of
  $B_{m, r}(0!, 1!, \dots)$ as the unsigned Stirling number $\genfrac{[}{]}{0pt}{}{m}{r}$.
- `Papers.arxiv_2101_09089.sum_partition_weight_Icc_sub_card_eq`,
  `Papers.arxiv_2101_09089.sum_partition_weight_card_eq`,
  `Papers.arxiv_2101_09089.sum_partition_weight`: cycle-index weight sums over length-$r$ and
  arbitrary partitions of $m$.
- `Papers.arxiv_2101_09089.sum_partition_choose_weight_card_eq_filter`,
  `Papers.arxiv_2101_09089.sum_partition_choose_weight_card_eq`,
  `Papers.arxiv_2101_09089.sum_partition_choose_weight_card_eq_Icc`,
  `Papers.arxiv_2101_09089.sum_partition_choose_weight_card_eq_zero_of_lt`: binomial-shifted
  partition sum of fixed length $r$.
- `Papers.arxiv_2101_09089.sum_partition_choose_weight_eq_filter`,
  `Papers.arxiv_2101_09089.sum_partition_choose_weight`,
  `Papers.arxiv_2101_09089.sum_partition_choose_weight_eq_Icc`: binomial-shifted partition sum
  over all partitions of $m$.
- `Papers.arxiv_2101_09089.partition_seq_sum_card_eq_incompleteBellPoly`,
  `Papers.arxiv_2101_09089.partition_seq_sum_eq_completeBellPoly`,
  `Papers.arxiv_2101_09089.partition_sum_card_eq_Icc_sub`,
  `Papers.arxiv_2101_09089.partition_sum_card_eq_incompleteBellPoly`,
  `Papers.arxiv_2101_09089.partition_sum_eq_sum_incompleteBellPoly`,
  `Papers.arxiv_2101_09089.partition_sum_eq_completeBellPoly`: evaluation of power-sum weighted
  partition sums via incomplete and complete exponential Bell polynomials.

## Source correspondence

- `Recurrent_Sums.tex` (`arXiv:2101.09089v1`), Section 4.2:
  - Lemma 4.1 (``, L715–722)
  - Bell–Stirling evaluation (L765–768) and Lemma 4.2 (``, L747–784)
  - Lemma 4.3 (``, L787–812)
  - Lemma 4.4 and Remark (``, L815–875)
  - Lemma 4.5 and Remark (``, L881–944)
  - Proposition 4.1 (``, L946–977)

## Formalization Notes

None. In Lemma 4.4 (``), the difference $r - r_{\varphi}$ requires
$r_{\varphi} \le r$ in $\mathbb{N}$; this tacit condition is made explicit alongside the vanishing
identity for $r < r_{\varphi}$.
-/

public section

namespace Papers.arxiv_2101_09089

/-! ### Part-size bound for fixed-length partitions -/

private theorem card_parts_le {m : ℕ} (p : Nat.Partition m) : p.parts.card ≤ m := by
  simpa [p.parts_sum] using Multiset.card_nsmul_le_sum fun _ hx ↦ p.parts_pos hx

private theorem partCount_zero {m : ℕ} (p : Nat.Partition m) : p.parts.count 0 = 0 :=
  Multiset.count_eq_zero.mpr fun hmem ↦ (p.parts_pos hmem).false

private theorem sum_partition_eq_sum_range_card {M : Type*} [AddCommMonoid M] (m : ℕ)
    (f : Nat.Partition m → M) :
    ∑ p : Nat.Partition m, f p =
      ∑ r ∈ Finset.range (m + 1), ∑ p : Nat.Partition m with p.parts.card = r, f p :=
  (Finset.sum_fiberwise_of_maps_to
    (fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (card_parts_le p))) _).symm

/-- Every part of a partition of $m$ into $r$ positive parts is strictly less than $m - r + 2$. -/
theorem partition_part_lt_of_card_eq {m r : ℕ} (p : Nat.Partition m) (hr : p.parts.card = r)
    {i : ℕ} (hi : i ∈ p.parts) : i < m - r + 2 := by
  have herase_le : (p.parts.erase i).card • 1 ≤ (p.parts.erase i).sum :=
    Multiset.card_nsmul_le_sum fun _ hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx)
  have hsum : i + (p.parts.erase i).sum = m := by
    rw [← Multiset.sum_cons, Multiset.cons_erase hi, p.parts_sum]
  have hcard : (p.parts.erase i).card = r - 1 := by
    rw [Multiset.card_erase_of_mem hi, hr, Nat.pred_eq_sub_one]
  have hrpos : 0 < r := hr ▸ Multiset.card_pos_iff_exists_mem.mpr ⟨i, hi⟩
  have hrm : r ≤ m := hr ▸ card_parts_le p
  simp only [smul_eq_mul, mul_one, hcard] at herase_le
  omega

/-- Equivalent non-strict upper bound $i \le m - r + 1$ on any part $i$ of a length-$r$ partition
of $m$. -/
theorem partition_part_le_of_card_eq {m r : ℕ} (p : Nat.Partition m) (hr : p.parts.card = r)
    {i : ℕ} (hi : i ∈ p.parts) : i ≤ m - r + 1 :=
  Nat.lt_succ_iff.mp (partition_part_lt_of_card_eq p hr hi)

/-- In any partition of $m$ of length $r$, every integer $i \ge m - r + 2$ has multiplicity $0$. -/
theorem partCount_eq_zero_of_card_eq {m r : ℕ} (p : Nat.Partition m) (hr : p.parts.card = r)
    {i : ℕ} (hi : m - r + 2 ≤ i) : p.parts.count i = 0 :=
  Multiset.count_eq_zero.mpr fun hmem ↦ not_lt_of_ge hi (partition_part_lt_of_card_eq p hr hmem)

private theorem prod_Icc_eq_prod_Icc_sub_of_card_eq {M : Type*} [CommMonoid M] {m r : ℕ}
    (p : Nat.Partition m) (hp : p.parts.card = r) (f : ℕ → ℕ → M) (hf0 : ∀ i, f i 0 = 1) :
    ∏ i ∈ Finset.Icc 1 m, f i (p.parts.count i) =
      ∏ i ∈ Finset.Icc 1 (m - r + 1), f i (p.parts.count i) := by
  have hrm : r ≤ m := hp ▸ card_parts_le p
  rcases r.eq_zero_or_pos with rfl | hrpos
  · have hm0 : m = 0 := by rw [← p.parts_sum, Multiset.card_eq_zero.mp hp, Multiset.sum_zero]
    subst hm0; simp [hf0]
  · symm
    refine Finset.prod_subset (Finset.Icc_subset_Icc_right (by omega)) fun i hi hni ↦ ?_
    rw [Finset.mem_Icc] at hi hni
    rw [partCount_eq_zero_of_card_eq p hp (by omega), hf0]

/-! ### Factorial evaluation of incomplete Bell polynomials and partition Bell bridge -/

/-- Evaluating the incomplete exponential Bell polynomial $B_{m, r}$ at the factorial sequence
$x_i = (i - 1)!$ yields the unsigned Stirling number of the first kind
$\genfrac{[}{]}{0pt}{}{m}{r}$. -/
theorem incompleteBellPoly_factorial_eq_stirlingFirst {R : Type*} [CommRing R] [Algebra ℚ R]
    (m r : ℕ) :
    Combinatorics.incompleteBellPoly m r (fun i ↦ ((i - 1).factorial : R)) =
      (Nat.stirlingFirst m r : R) := by
  let y : ℕ → R := fun i ↦ (Nat.signedStirlingFirst i 1 : R)
  have hlog : PowerSeries.expGenSeries y = PowerSeries.log R := by
    rw [← PowerSeries.stirlingFirstPow_one]
    ext n; cases n with
    | zero => simp
    | succ n =>
      simp only [PowerSeries.coeff_expGenSeries_succ, PowerSeries.coeff_stirlingFirstPow, y,
        div_eq_inv_mul, map_mul, map_intCast]
  have hcoeff : PowerSeries.coeff m (PowerSeries.stirlingFirstPow R r) =
      algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * Combinatorics.incompleteBellPoly m r y := by
    rw [PowerSeries.stirlingFirstPow_eq_inv_factorial_smul_log_pow, one_div, ← hlog,
      PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow]
  rw [PowerSeries.coeff_stirlingFirstPow] at hcoeff
  have hmul := congrArg (fun a : R ↦ (m.factorial : R) * a) hcoeff
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [show (m.factorial : R) = algebraMap ℚ R (m.factorial : ℚ) by simp, ← map_mul,
    div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hm0, mul_one, map_intCast, ← mul_assoc,
    ← map_mul, mul_inv_cancel₀ hm0, map_one, one_mul] at hmul
  by_cases hlt : m < r
  · rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt hlt, Nat.stirlingFirst_eq_zero_of_lt hlt,
      Nat.cast_zero]
  · have hrm : r ≤ m := Nat.le_of_not_lt hlt
    have hcongr : Combinatorics.incompleteBellPoly m r y =
        Combinatorics.incompleteBellPoly m r
          (fun i ↦ (-1 : R) * ((-1 : R) ^ i * ((i - 1).factorial : R))) := by
      refine Combinatorics.incompleteBellPoly_congr fun i hi1 _ ↦ ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
      simp only [y, Nat.signedStirlingFirst_one_right, Nat.add_sub_cancel, Int.cast_mul,
        Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, pow_succ]
      ring
    rw [hcongr, Combinatorics.incompleteBellPoly_smul, Combinatorics.incompleteBellPoly_pow_mul,
      Nat.signedStirlingFirst_def, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast] at hmul
    have hsignL : (-1 : R) ^ (m - r) * ((-1 : R) ^ r * ((-1 : R) ^ m *
        Combinatorics.incompleteBellPoly m r (fun i ↦ ((i - 1).factorial : R)))) =
        Combinatorics.incompleteBellPoly m r (fun i ↦ ((i - 1).factorial : R)) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hrm, ← pow_add, ← two_mul,
        pow_mul]; norm_num
    have hsignR : (-1 : R) ^ (m - r) * ((-1 : R) ^ (m - r) * (Nat.stirlingFirst m r : R)) =
        (Nat.stirlingFirst m r : R) := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [← hsignL, ← hmul, hsignR]

private theorem charZero_of_ratAlgebra {R : Type*} [Field R] [Algebra ℚ R] : CharZero R :=
  ⟨fun _ _ hab ↦ Nat.cast_injective (R := ℚ) <| (algebraMap ℚ R).injective <| by
    rw [map_natCast, map_natCast, hab]⟩

private theorem factorial_pred_mul_div_factorial {R : Type*} [Field R] [Algebra ℚ R] {i : ℕ}
    (hi1 : 1 ≤ i) (c : R) :
    ((i - 1).factorial : R) * c / (i.factorial : R) = (1 / (i : R)) * c := by
  have : CharZero R := charZero_of_ratAlgebra
  have hifac : (i.factorial : R) = (i : R) * ((i - 1).factorial : R) := by
    conv_lhs => rw [← Nat.sub_add_cancel hi1, Nat.factorial_succ]
    rw [Nat.sub_add_cancel hi1, Nat.cast_mul]
  have him1 : ((i - 1).factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - 1))
  rw [hifac, mul_comm (i : R), mul_div_mul_left _ _ him1, one_div, inv_mul_eq_div]

private theorem incompleteBellPoly_eq_factorial_mul_sum_partition {R : Type*} [Field R]
    [Algebra ℚ R] {m r : ℕ} (hr : r ≤ m) (x : ℕ → R) :
    Combinatorics.incompleteBellPoly m r x = (m.factorial : R) *
      ∑ p : Nat.Partition m with p.parts.card = r, ∏ i ∈ Finset.Icc 1 (m - r + 1),
        (1 / ((p.parts.count i).factorial : R)) * (x i / (i.factorial : R)) ^ p.parts.count i := by
  rw [Combinatorics.incompleteBellPoly_eq_sum_piAntidiag_Icc hr x, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun p _ i ↦ p.parts.count i) ?_ ?_ ?_ ?_
  · intro p hp
    have hcard : p.parts.card = r := (Finset.mem_filter.mp hp).2
    have hsub : p.parts.toFinset ⊆ Finset.Icc 1 (m - r + 1) := fun i hi ↦ by
      have hmem := Multiset.mem_toFinset.mp hi
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hmem, partition_part_le_of_card_eq p hcard hmem⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [← Finset.sum_subset hsub (fun i _ hi ↦
        Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi)),
        Multiset.toFinset_sum_count_eq, hcard]
    · intro i hi0
      have hmem : i ∈ p.parts := Multiset.count_ne_zero.mp hi0
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hmem, partition_part_le_of_card_eq p hcard hmem⟩
    · rw [← Finset.sum_subset hsub (fun i _ hi ↦ by
        simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi)])]
      have hsum : ∑ i ∈ p.parts.toFinset, i * p.parts.count i = p.parts.sum := by
        rw [Finset.sum_multiset_count_of_subset p.parts p.parts.toFinset Finset.Subset.rfl]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul, mul_comm]
      rw [hsum, p.parts_sum]
  · exact fun _ _ _ _ heq ↦ Nat.Partition.ext (Multiset.ext.mpr (congrFun heq))
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hl
    let s : Multiset ℕ := ∑ i ∈ Finset.Icc 1 (m - r + 1), Multiset.replicate (l i) i
    let q : Nat.Partition m :=
      { parts := s
        parts_pos := fun {k} hk ↦ by
          obtain ⟨i, hi, hki⟩ := Multiset.mem_sum.mp hk
          rw [Multiset.mem_replicate] at hki
          have := (Finset.mem_Icc.mp hi).1; omega
        parts_sum := by
          rw [Multiset.sum_sum]; simpa [Multiset.sum_replicate, smul_eq_mul, mul_comm] using hl.2 }
    have hcnt : ∀ k, q.parts.count k = l k := fun k ↦ by
      change s.count k = l k; rw [Multiset.count_sum']
      by_cases hk : k ∈ Finset.Icc 1 (m - r + 1)
      · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [Multiset.count_replicate, hik])
          (fun h ↦ absurd hk h)]; simp
      · rw [Finset.sum_eq_zero fun i hi ↦ by
          simp [Multiset.count_replicate, show i ≠ k from fun h ↦ hk (h ▸ hi)]]
        exact (not_imp_comm.mp (hl.1.2 k) hk).symm
    refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext hcnt⟩
    change s.card = r; rw [Multiset.card_sum]; simpa [Multiset.card_replicate] using hl.1.1
  · intro p _
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const_one, map_div₀,
      map_natCast, map_prod]
    simp only [map_natCast, map_inv₀, div_eq_inv_mul]; ring

/-! ### Cycle-index weight sums over partitions of fixed and arbitrary length -/

/-- Truncated-product form of the fixed-length partition weight identity: for $r \le m$, summing
$\prod_{i=1}^{m - r + 1} \frac{1}{i^{y_i} y_i!}$ over all partitions of $m$ of length $r$ yields
$\frac{1}{m!} \genfrac{[}{]}{0pt}{}{m}{r}$. -/
theorem sum_partition_weight_Icc_sub_card_eq {R : Type*} [Field R] [Algebra ℚ R] {m r : ℕ}
    (hr : r ≤ m) :
    (∑ p : Nat.Partition m with p.parts.card = r, ∏ i ∈ Finset.Icc 1 (m - r + 1),
        (1 : R) / ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) =
      (1 / (m.factorial : R)) * (Nat.stirlingFirst m r : R) := by
  have : CharZero R := charZero_of_ratAlgebra
  have hbell := incompleteBellPoly_eq_factorial_mul_sum_partition (R := R) hr
    (fun i ↦ ((i - 1).factorial : R))
  rw [incompleteBellPoly_factorial_eq_stirlingFirst] at hbell
  have hm0 : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hbell, ← mul_assoc, one_div_mul_cancel hm0, one_mul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i hi ↦ ?_
  have hdiv := factorial_pred_mul_div_factorial (R := R) (Finset.mem_Icc.mp hi).1 1
  rw [mul_one, mul_one] at hdiv; rw [hdiv, one_div_pow]; ring

/-- For $r \le m$, summing $\prod_{i=1}^m \frac{1}{i^{y_i} y_i!}$ over all partitions of $m$ of
length $r$ yields $\frac{1}{m!} \genfrac{[}{]}{0pt}{}{m}{r}$. -/
theorem sum_partition_weight_card_eq {R : Type*} [Field R] [Algebra ℚ R] {m r : ℕ} (hr : r ≤ m) :
    (∑ p : Nat.Partition m with p.parts.card = r, ∏ i ∈ Finset.Icc 1 m,
        (1 : R) / ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) =
      (1 / (m.factorial : R)) * (Nat.stirlingFirst m r : R) := by
  rw [← sum_partition_weight_Icc_sub_card_eq hr]
  exact Finset.sum_congr rfl fun p hp ↦
    prod_Icc_eq_prod_Icc_sub_of_card_eq p (Finset.mem_filter.mp hp).2
      (fun i c ↦ (1 : R) / ((i : R) ^ c * (c.factorial : R))) (fun _ ↦ by simp)

/-- Summing $\prod_{i=1}^m \frac{1}{i^{y_i} y_i!}$ over all partitions of $m$ equals $1$. -/
theorem sum_partition_weight {R : Type*} [Field R] [Algebra ℚ R] (m : ℕ) :
    (∑ p : Nat.Partition m, ∏ i ∈ Finset.Icc 1 m,
        (1 : R) / ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) = 1 := by
  have : CharZero R := charZero_of_ratAlgebra
  have hm0 : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [sum_partition_eq_sum_range_card]
  trans ∑ r ∈ Finset.range (m + 1), (1 / (m.factorial : R)) * (Nat.stirlingFirst m r : R)
  · exact Finset.sum_congr rfl fun r hr ↦
      sum_partition_weight_card_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  · rw [← Finset.mul_sum, ← Nat.cast_sum, Nat.sum_stirlingFirst, one_div_mul_cancel hm0]

/-! ### Binomial-shifted partition weight identities -/

private theorem parts_le_iff_forall_Icc {m k : ℕ} (φ : Nat.Partition k) (hkm : k ≤ m)
    (p : Nat.Partition m) :
    φ.parts ≤ p.parts ↔ ∀ i ∈ Finset.Icc 1 m, φ.parts.count i ≤ p.parts.count i := by
  rw [Multiset.le_iff_count]
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  rcases i.eq_zero_or_pos with rfl | hipos
  · simp [partCount_zero φ]
  · by_cases him : i ≤ m
    · exact h i (Finset.mem_Icc.mpr ⟨hipos, him⟩)
    · rw [partCount_eq_zero_of_gt φ (by omega)]; exact Nat.zero_le _

private theorem choose_weight_prod_eq_mul_sub {R : Type*} [Field R] [Algebra ℚ R] {m k : ℕ}
    (φ : Nat.Partition k) (p : Nat.Partition m) (hφp : φ.parts ≤ p.parts)
    (q : Nat.Partition (m - k)) (hq : q.parts = p.parts - φ.parts) :
    (∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (φ.parts.count i) : R) /
        ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) =
      (∏ i ∈ Finset.Icc 1 m,
          (1 : R) / ((i : R) ^ φ.parts.count i * ((φ.parts.count i).factorial : R))) *
        ∏ i ∈ Finset.Icc 1 (m - k),
          (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i).factorial : R)) := by
  have : CharZero R := charZero_of_ratAlgebra
  trans (∏ i ∈ Finset.Icc 1 m,
      (1 : R) / ((i : R) ^ φ.parts.count i * ((φ.parts.count i).factorial : R))) *
    ∏ i ∈ Finset.Icc 1 m,
      (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i).factorial : R))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hle : φ.parts.count i ≤ p.parts.count i := Multiset.le_iff_count.mp hφp i
    have hqi : q.parts.count i = p.parts.count i - φ.parts.count i := by rw [hq, Multiset.count_sub]
    have hch : ((p.parts.count i).choose (φ.parts.count i) : R) *
        ((φ.parts.count i).factorial : R) * ((q.parts.count i).factorial : R) =
        ((p.parts.count i).factorial : R) := by
      rw [hqi, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hle]
    have hpow : (i : R) ^ p.parts.count i =
        (i : R) ^ φ.parts.count i * (i : R) ^ q.parts.count i := by
      rw [hqi, ← pow_add, Nat.add_sub_of_le hle]
    have hi0 : (i : R) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
    have hfac (n : ℕ) : (n.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hf0 := hfac (p.parts.count i); have hf1 := hfac (φ.parts.count i)
    have hf2 := hfac (q.parts.count i)
    rw [hpow]; field_simp; linear_combination hch
  · congr 1; symm
    refine Finset.prod_subset (Finset.Icc_subset_Icc_right (Nat.sub_le m k)) fun i hi hni ↦ ?_
    rw [Finset.mem_Icc] at hi hni; rw [partCount_eq_zero_of_gt q (by omega)]; simp

private theorem prod_weight_Icc_eq_Icc_part {R : Type*} [Field R] {m k : ℕ}
    (φ : Nat.Partition k) (hkm : k ≤ m) :
    (∏ i ∈ Finset.Icc 1 m,
        (1 : R) / ((i : R) ^ φ.parts.count i * ((φ.parts.count i).factorial : R))) =
      ∏ i ∈ Finset.Icc 1 k,
        (1 : R) / ((i : R) ^ φ.parts.count i * ((φ.parts.count i).factorial : R)) := by
  symm
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hkm) fun i hi hni ↦ ?_
  rw [Finset.mem_Icc] at hi hni; rw [partCount_eq_zero_of_gt φ (by omega)]; simp

private def subPartition {m k : ℕ} (φ : Nat.Partition k) (p : Nat.Partition m)
    (hφp : φ.parts ≤ p.parts) : Nat.Partition (m - k) where
  parts := p.parts - φ.parts
  parts_pos := fun hx ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  parts_sum := by
    have hadd : (p.parts - φ.parts).sum + φ.parts.sum = p.parts.sum := by
      rw [← Multiset.sum_add, tsub_add_cancel_of_le hφp]
    rw [p.parts_sum, φ.parts_sum] at hadd; omega

private theorem subPartition_inj {m k : ℕ} {φ : Nat.Partition k} {p₁ p₂ : Nat.Partition m}
    {h₁ : φ.parts ≤ p₁.parts} {h₂ : φ.parts ≤ p₂.parts}
    (heq : subPartition φ p₁ h₁ = subPartition φ p₂ h₂) : p₁ = p₂ := by
  have hparts : p₁.parts - φ.parts = p₂.parts - φ.parts := congrArg Nat.Partition.parts heq
  exact Nat.Partition.ext (by rw [← tsub_add_cancel_of_le h₁, hparts, tsub_add_cancel_of_le h₂])

private def addPartition {m k : ℕ} (φ : Nat.Partition k) (hkm : k ≤ m)
    (q : Nat.Partition (m - k)) : Nat.Partition m where
  parts := q.parts + φ.parts
  parts_pos := fun hx ↦ (Multiset.mem_add.mp hx).elim q.parts_pos φ.parts_pos
  parts_sum := by rw [Multiset.sum_add, q.parts_sum, φ.parts_sum, Nat.sub_add_cancel hkm]

/-- Restricting the binomial-shifted partition sum of fixed length $r$ to partitions dominating
$\varphi$ componentwise on $[1, m]$ leaves the sum unchanged, because $\binom{y_i}{\varphi_i} = 0$
whenever $y_i < \varphi_i$. -/
theorem sum_partition_choose_weight_card_eq_filter {R : Type*} [Field R] (m : ℕ) {k : ℕ}
    (φ : Nat.Partition k) (r : ℕ) :
    (∑ p : Nat.Partition m with p.parts.card = r, ∏ i ∈ Finset.Icc 1 m,
        ((p.parts.count i).choose (φ.parts.count i) : R) /
          ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) =
      ∑ p : Nat.Partition m with
          p.parts.card = r ∧ ∀ i ∈ Finset.Icc 1 m, φ.parts.count i ≤ p.parts.count i,
        ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (φ.parts.count i) : R) /
          ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R)) := by
  symm
  refine Finset.sum_subset (fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1) fun p hp hnp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hnp
  push Not at hnp; obtain ⟨i, hi, hlt⟩ := hnp hp
  exact Finset.prod_eq_zero hi (by simp [Nat.choose_eq_zero_of_lt hlt])

/-- Vanishing of the binomial-shifted fixed-length partition sum when $k \le m$ and
$r < |\varphi|$: no partition of $m$ of length $r$ can dominate a partition $\varphi$ of $k$ having
more than $r$ parts. -/
theorem sum_partition_choose_weight_card_eq_zero_of_lt {R : Type*} [Field R] {m k r : ℕ}
    (φ : Nat.Partition k) (hkm : k ≤ m) (hr : r < φ.parts.card) :
    (∑ p : Nat.Partition m with p.parts.card = r, ∏ i ∈ Finset.Icc 1 m,
        ((p.parts.count i).choose (φ.parts.count i) : R) /
          ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) = 0 := by
  rw [sum_partition_choose_weight_card_eq_filter]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hcard_le := Multiset.card_le_card ((parts_le_iff_forall_Icc φ hkm p).mpr hp.2)
  omega

/-- Binomial-shifted fixed-length partition sum: for a partition $\varphi$ of $k \le m$ and
$|\varphi| \le r$, summing $\prod_{i=1}^m \frac{\binom{y_i}{\varphi_i}}{i^{y_i} y_i!}$ over all
length-$r$ partitions of $m$ yields
$\frac{1}{(m - k)!} \genfrac{[}{]}{0pt}{}{m - k}{r - |\varphi|}
\prod_{i=1}^m \frac{1}{i^{\varphi_i} \varphi_i!}$. -/
theorem sum_partition_choose_weight_card_eq {R : Type*} [Field R] [Algebra ℚ R] {m k r : ℕ}
    (φ : Nat.Partition k) (hkm : k ≤ m) (hr : φ.parts.card ≤ r) :
    (∑ p : Nat.Partition m with p.parts.card = r, ∏ i ∈ Finset.Icc 1 m,
        ((p.parts.count i).choose (φ.parts.count i) : R) /
          ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) =
      (1 / ((m - k).factorial : R)) * (Nat.stirlingFirst (m - k) (r - φ.parts.card) : R) *
        ∏ i ∈ Finset.Icc 1 m,
          (1 : R) / ((i : R) ^ φ.parts.count i * ((φ.parts.count i).factorial : R)) := by
  rw [sum_partition_choose_weight_card_eq_filter]
  trans (∏ i ∈ Finset.Icc 1 m,
      (1 : R) / ((i : R) ^ φ.parts.count i * ((φ.parts.count i).factorial : R))) *
    ∑ q : Nat.Partition (m - k) with q.parts.card = r - φ.parts.card, ∏ i ∈ Finset.Icc 1 (m - k),
      (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i).factorial : R))
  · rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun p hp ↦ subPartition φ p
        ((parts_le_iff_forall_Icc φ hkm p).mpr (Finset.mem_filter.mp hp).2.2))
      ?_ (fun _ _ _ _ ↦ subPartition_inj) ?_ ?_
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have hφp : φ.parts ≤ p.parts := (parts_le_iff_forall_Icc φ hkm p).mpr hp'.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, subPartition,
        Multiset.card_sub hφp, hp'.1]
    · intro q hq
      let p : Nat.Partition m := addPartition φ hkm q
      have hφp : φ.parts ≤ p.parts := le_add_left le_rfl
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
        (parts_le_iff_forall_Icc φ hkm p).mp hφp⟩, Nat.Partition.ext Multiset.add_sub_cancel_right⟩
      change (q.parts + φ.parts).card = r
      rw [Multiset.card_add, (Finset.mem_filter.mp hq).2, Nat.sub_add_cancel hr]
    · intro p hp
      have hφp := (parts_le_iff_forall_Icc φ hkm p).mpr (Finset.mem_filter.mp hp).2.2
      exact choose_weight_prod_eq_mul_sub φ p hφp (subPartition φ p hφp) rfl
  · by_cases hle : r - φ.parts.card ≤ m - k
    · rw [sum_partition_weight_card_eq hle, mul_comm]
    · rw [Finset.sum_eq_zero fun q hq ↦ by
        have := (Finset.mem_filter.mp hq).2; have := card_parts_le q; omega,
        Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_of_not_ge hle)]; simp

/-- Truncated right-hand product form of the binomial-shifted fixed-length partition sum,
restricting the product over $\varphi$ from $[1, m]$ to $[1, k]$. -/
theorem sum_partition_choose_weight_card_eq_Icc {R : Type*} [Field R] [Algebra ℚ R] {m k r : ℕ}
    (φ : Nat.Partition k) (hkm : k ≤ m) (hr : φ.parts.card ≤ r) :
    (∑ p : Nat.Partition m with p.parts.card = r, ∏ i ∈ Finset.Icc 1 m,
        ((p.parts.count i).choose (φ.parts.count i) : R) /
          ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) =
      (1 / ((m - k).factorial : R)) * (Nat.stirlingFirst (m - k) (r - φ.parts.card) : R) *
        ∏ i ∈ Finset.Icc 1 k,
          (1 : R) / ((i : R) ^ φ.parts.count i * ((φ.parts.count i).factorial : R)) := by
  rw [sum_partition_choose_weight_card_eq φ hkm hr, prod_weight_Icc_eq_Icc_part φ hkm]

/-- Restricting the full binomial-shifted partition sum over `Nat.Partition m` to partitions
dominating $\varphi$ componentwise on $[1, m]$ leaves the sum unchanged. -/
theorem sum_partition_choose_weight_eq_filter {R : Type*} [Field R] (m : ℕ) {k : ℕ}
    (φ : Nat.Partition k) :
    (∑ p : Nat.Partition m, ∏ i ∈ Finset.Icc 1 m,
        ((p.parts.count i).choose (φ.parts.count i) : R) /
          ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) =
      ∑ p : Nat.Partition m with ∀ i ∈ Finset.Icc 1 m, φ.parts.count i ≤ p.parts.count i,
        ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (φ.parts.count i) : R) /
          ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R)) := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hnp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnp
  push Not at hnp; obtain ⟨i, hi, hlt⟩ := hnp
  exact Finset.prod_eq_zero hi (by simp [Nat.choose_eq_zero_of_lt hlt])

/-- Binomial-shifted partition sum over all partitions of $m$: for any partition $\varphi$ of
$k \le m$, summing $\prod_{i=1}^m \frac{\binom{y_i}{\varphi_i}}{i^{y_i} y_i!}$ over all partitions
of $m$ yields $\prod_{i=1}^m \frac{1}{i^{\varphi_i} \varphi_i!}$. -/
theorem sum_partition_choose_weight {R : Type*} [Field R] [Algebra ℚ R] {m k : ℕ}
    (φ : Nat.Partition k) (hkm : k ≤ m) :
    (∑ p : Nat.Partition m, ∏ i ∈ Finset.Icc 1 m,
        ((p.parts.count i).choose (φ.parts.count i) : R) /
          ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) =
      ∏ i ∈ Finset.Icc 1 m,
        (1 : R) / ((i : R) ^ φ.parts.count i * ((φ.parts.count i).factorial : R)) := by
  rw [sum_partition_choose_weight_eq_filter]
  trans (∏ i ∈ Finset.Icc 1 m,
      (1 : R) / ((i : R) ^ φ.parts.count i * ((φ.parts.count i).factorial : R))) *
    ∑ q : Nat.Partition (m - k), ∏ i ∈ Finset.Icc 1 (m - k),
      (1 : R) / ((i : R) ^ q.parts.count i * ((q.parts.count i).factorial : R))
  · rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun p hp ↦ subPartition φ p
        ((parts_le_iff_forall_Icc φ hkm p).mpr (Finset.mem_filter.mp hp).2))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ ↦ subPartition_inj) ?_ ?_
    · intro q _
      let p : Nat.Partition m := addPartition φ hkm q
      have hφp : φ.parts ≤ p.parts := le_add_left le_rfl
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (parts_le_iff_forall_Icc φ hkm p).mp hφp⟩, Nat.Partition.ext Multiset.add_sub_cancel_right⟩
    · intro p hp
      have hφp := (parts_le_iff_forall_Icc φ hkm p).mpr (Finset.mem_filter.mp hp).2
      exact choose_weight_prod_eq_mul_sub φ p hφp (subPartition φ p hφp) rfl
  · rw [sum_partition_weight, mul_one]

/-- Truncated right-hand product form of `sum_partition_choose_weight`, restricting the product
over $\varphi$ from $[1, m]$ to $[1, k]$. -/
theorem sum_partition_choose_weight_eq_Icc {R : Type*} [Field R] [Algebra ℚ R] {m k : ℕ}
    (φ : Nat.Partition k) (hkm : k ≤ m) :
    (∑ p : Nat.Partition m, ∏ i ∈ Finset.Icc 1 m,
        ((p.parts.count i).choose (φ.parts.count i) : R) /
          ((i : R) ^ p.parts.count i * ((p.parts.count i).factorial : R))) =
      ∏ i ∈ Finset.Icc 1 k,
        (1 : R) / ((i : R) ^ φ.parts.count i * ((φ.parts.count i).factorial : R)) := by
  rw [sum_partition_choose_weight φ hkm, prod_weight_Icc_eq_Icc_part φ hkm]

/-! ### Partition sums and exponential Bell polynomials -/

/-- General fixed-length partition sum identity in terms of the incomplete exponential Bell
polynomial: for $r \le m$ and any sequence $s : \mathbb{N} \to R$, summing
$\prod_{i=1}^m \frac{1}{y_i!} (\frac{1}{i} s_i)^{y_i}$ over length-$r$ partitions of $m$ gives
$\frac{1}{m!} B_{m, r}((i - 1)!\, s_i)$. -/
theorem partition_seq_sum_card_eq_incompleteBellPoly {R : Type*} [Field R] [Algebra ℚ R]
    (s : ℕ → R) {m r : ℕ} (hr : r ≤ m) :
    (∑ p : Nat.Partition m with p.parts.card = r, ∏ i ∈ Finset.Icc 1 m,
        (1 / ((p.parts.count i).factorial : R)) * ((1 / (i : R)) * s i) ^ p.parts.count i) =
      (1 / (m.factorial : R)) *
        Combinatorics.incompleteBellPoly m r (fun i ↦ ((i - 1).factorial : R) * s i) := by
  have : CharZero R := charZero_of_ratAlgebra
  have hbell := incompleteBellPoly_eq_factorial_mul_sum_partition hr
    (fun i ↦ ((i - 1).factorial : R) * s i)
  have hm0 : (m.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [hbell, ← mul_assoc, one_div_mul_cancel hm0, one_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [prod_Icc_eq_prod_Icc_sub_of_card_eq p (Finset.mem_filter.mp hp).2
    (fun i c ↦ (1 / (c.factorial : R)) * ((1 / (i : R)) * s i) ^ c) (fun _ ↦ by simp)]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [factorial_pred_mul_div_factorial (Finset.mem_Icc.mp hi).1 (s i)]

/-- General partition sum identity in terms of the complete exponential Bell polynomial: for any
sequence $s : \mathbb{N} \to R$, summing $\prod_{i=1}^m \frac{1}{y_i!} (\frac{1}{i} s_i)^{y_i}$
over all partitions of $m$ gives $\frac{1}{m!} B_m((i - 1)!\, s_i)$. -/
theorem partition_seq_sum_eq_completeBellPoly {R : Type*} [Field R] [Algebra ℚ R]
    (s : ℕ → R) (m : ℕ) :
    (∑ p : Nat.Partition m, ∏ i ∈ Finset.Icc 1 m,
        (1 / ((p.parts.count i).factorial : R)) * ((1 / (i : R)) * s i) ^ p.parts.count i) =
      (1 / (m.factorial : R)) *
        Combinatorics.completeBellPoly m (fun i ↦ ((i - 1).factorial : R) * s i) := by
  rw [sum_partition_eq_sum_range_card, Combinatorics.completeBellPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r hr ↦
    partition_seq_sum_card_eq_incompleteBellPoly s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))

/-- Truncated-product form of the fixed-length power-sum partition identity, restricting the
product from $[1, m]$ to $[1, m - r + 1]$. -/
theorem partition_sum_card_eq_Icc_sub {R : Type*} [Field R] (a : ℕ → R) (m r q n : ℕ) :
    (∑ p : Nat.Partition m with p.parts.card = r, ∏ i ∈ Finset.Icc 1 m,
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, a N ^ i) ^ p.parts.count i) =
      ∑ p : Nat.Partition m with p.parts.card = r, ∏ i ∈ Finset.Icc 1 (m - r + 1),
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, a N ^ i) ^ p.parts.count i :=
  Finset.sum_congr rfl fun p hp ↦
    prod_Icc_eq_prod_Icc_sub_of_card_eq p (Finset.mem_filter.mp hp).2
      (fun i c ↦ (1 / (c.factorial : R)) * ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, a N ^ i) ^ c)
      (fun _ ↦ by simp)

/-- Fixed-length power-sum partition identity in terms of the incomplete exponential Bell
polynomial $B_{m, r}$ evaluated at $x_i = (i - 1)! \sum_{N=q}^n a_N^i$. -/
theorem partition_sum_card_eq_incompleteBellPoly {R : Type*} [Field R] [Algebra ℚ R]
    (a : ℕ → R) {m r : ℕ} (hr : r ≤ m) (q n : ℕ) :
    (∑ p : Nat.Partition m with p.parts.card = r, ∏ i ∈ Finset.Icc 1 m,
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, a N ^ i) ^ p.parts.count i) =
      (1 / (m.factorial : R)) * Combinatorics.incompleteBellPoly m r
        (fun i ↦ ((i - 1).factorial : R) * ∑ N ∈ Finset.Icc q n, a N ^ i) :=
  partition_seq_sum_card_eq_incompleteBellPoly (fun i ↦ ∑ N ∈ Finset.Icc q n, a N ^ i) hr

/-- Power-sum partition identity expressing the sum over all partitions of $m$ as
$\frac{1}{m!} \sum_{r=0}^m B_{m, r}(x_1, \dots, x_{m-r+1})$ with
$x_i = (i - 1)! \sum_{N=q}^n a_N^i$. -/
theorem partition_sum_eq_sum_incompleteBellPoly {R : Type*} [Field R] [Algebra ℚ R]
    (a : ℕ → R) (m q n : ℕ) :
    (∑ p : Nat.Partition m, ∏ i ∈ Finset.Icc 1 m,
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, a N ^ i) ^ p.parts.count i) =
      (1 / (m.factorial : R)) * ∑ r ∈ Finset.range (m + 1),
        Combinatorics.incompleteBellPoly m r
          (fun i ↦ ((i - 1).factorial : R) * ∑ N ∈ Finset.Icc q n, a N ^ i) := by
  rw [partition_seq_sum_eq_completeBellPoly (fun i ↦ ∑ N ∈ Finset.Icc q n, a N ^ i) m,
    Combinatorics.completeBellPoly_def]

/-- Power-sum partition identity in terms of the complete exponential Bell polynomial $B_m$
evaluated at $x_i = (i - 1)! \sum_{N=q}^n a_N^i$. -/
theorem partition_sum_eq_completeBellPoly {R : Type*} [Field R] [Algebra ℚ R]
    (a : ℕ → R) (m q n : ℕ) :
    (∑ p : Nat.Partition m, ∏ i ∈ Finset.Icc 1 m,
        (1 / ((p.parts.count i).factorial : R)) *
          ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, a N ^ i) ^ p.parts.count i) =
      (1 / (m.factorial : R)) * Combinatorics.completeBellPoly m
        (fun i ↦ ((i - 1).factorial : R) * ∑ N ∈ Finset.Icc q n, a N ^ i) :=
  partition_seq_sum_eq_completeBellPoly (fun i ↦ ∑ N ∈ Finset.Icc q n, a N ^ i) m

end Papers.arxiv_2101_09089
