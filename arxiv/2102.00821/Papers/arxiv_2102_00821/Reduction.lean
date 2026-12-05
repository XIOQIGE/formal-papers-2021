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

public import Papers.arxiv_2102_00821.Defs
public import Papers.arxiv_2102_00821.Partitions

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2102_00821.PartitionWeights
import Papers.arxiv_2102_00821.Variation

/-!
# Reduction Theorems for Symmetric Multiple Sums and Recurrent Sums

This module formalizes the reduction theorems and corollaries from Sections 3.2, 3.3, and 6.1 of
Roudy El Haddad, *Multiple Sums and Partition Identities* (`arXiv:2102.00821v1`), all proved
unconditionally under standard Lean axioms.

Over any field `R` of characteristic zero, `symmMultipleSum m q n a` and `recurrentSum m q n a`
are expressed as sums over integer partitions `p : m.Partition` of products of power sums
`∑ N ∈ Finset.Icc q n, a N ^ i`, via `altWeight p` and `unsignedWeight p` respectively. From
these we derive the `q = 1` specialization, the binomial constant-one identity (`n = 1, 2, m`
instances), the consecutive-product formula, the Section 3.3 cases `m = 1..4`, and a witness.

## Main declarations

- **Symmetric multiple sum reduction**: `symmMultipleSum_eq_sum_altWeight`,
  `symmMultipleSum_eq_sum_partitions`, `symmMultipleSum_eq_sum_partitions_sub_card`,
  `symmMultipleSum_eq_sum_partitions_sub_sum_count` (all in `Papers.arxiv_2102_00821`).
- **Corollaries & examples**: `symmMultipleSum_one_eq_sum_partitions`,
  `symmMultipleSum_one_const_one`, `neg_one_pow_mul_sum_partitions_div_eq_choose`,
  `neg_one_pow_mul_sum_partitions_div_eq_choose_rat`, `sum_partitions_neg_one_div_eq_choose`,
  `sum_partitions_neg_one_div_eq`, `sum_partitions_neg_two_div_eq`,
  `sum_partitions_neg_self_div_eq`, `symmMultipleSum_sub_add_one_eq_prod`,
  `prod_Icc_eq_sum_partitions`.
- **Particular cases (`m = 1..4`)**: `symmMultipleSum_one_one`, `symmMultipleSum_two`,
  `symmMultipleSum_two_one`, `symmMultipleSum_three`, `symmMultipleSum_three_one`,
  `symmMultipleSum_four`, `symmMultipleSum_four_one`.
- **Recurrent sum reduction & witness**: `recurrentSum_succ_eq_sum_pow`,
  `recurrentSum_eq_sum_unsignedWeight`, `recurrentSum_eq_sum_partitions`,
  `recurrentSum_one_const_one_eq_choose`, `reduction_rat_witness`.

## Source correspondence (`Multiple_Sums_Arxiv.tex`, `arXiv:2102.00821v1`)

- Theorem 3.1 & Remark (`lines 627–636`): `symmMultipleSum_eq_sum_partitions*`,
  `symmMultipleSum_eq_sum_altWeight`.
- Corollaries 3.1–3.3 & Examples (`lines 782–858`): `symmMultipleSum_one_eq_sum_partitions`,
  `symmMultipleSum_one_const_one`, `neg_one_pow_mul_sum_partitions_div_eq_choose*`,
  `sum_partitions_neg_*`, `symmMultipleSum_sub_add_one_eq_prod`, `prod_Icc_eq_sum_partitions`.
- Section 3.3 (`lines 859–889`) & Section 6.1–6.2 cited identities (`lines 1538–1541, 1631,
  1689, 1730`): `symmMultipleSum_{one,two,three,four}*` and `recurrentSum_*`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00821

open scoped Finset Nat
open Nat Nat.Partition

/-! ### Partition binomial expansion and cast helpers -/

private def partsOf {m : ℕ} (φ : ∀ i, i ∈ Finset.Icc 1 m → ℕ) : Multiset ℕ :=
  ∑ i ∈ (Finset.Icc 1 m).attach, Multiset.replicate (φ i.1 i.2) i.1

private theorem count_partsOf {m : ℕ} (φ : ∀ i, i ∈ Finset.Icc 1 m → ℕ) (j : ℕ) :
    (partsOf φ).count j =
      ∑ i ∈ (Finset.Icc 1 m).attach, (Multiset.replicate (φ i.1 i.2) i.1).count j := by
  let countHom : Multiset ℕ →+ ℕ :=
    { toFun := Multiset.count j
      map_zero' := Multiset.count_zero j
      map_add' := Multiset.count_add j }
  exact map_sum countHom _ _

private theorem count_partsOf_of_mem {m : ℕ} (φ : ∀ i, i ∈ Finset.Icc 1 m → ℕ)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 m) : (partsOf φ).count j = φ j hj := by
  rw [count_partsOf, Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro i _ hne
    have hne' : i.1 ≠ j := fun h ↦ hne (Subtype.ext h)
    simp [Multiset.count_replicate, hne']
  · intro hnot; exact absurd (Finset.mem_attach _ ⟨j, hj⟩) hnot

private theorem count_partsOf_of_notMem {m : ℕ} (φ : ∀ i, i ∈ Finset.Icc 1 m → ℕ)
    {j : ℕ} (hj : j ∉ Finset.Icc 1 m) : (partsOf φ).count j = 0 := by
  rw [count_partsOf, Finset.sum_eq_zero]
  intro i _
  have hne : i.1 ≠ j := fun h ↦ hj (h ▸ i.2)
  simp [Multiset.count_replicate, hne]

private theorem partsOf_pos {m : ℕ} (φ : ∀ i, i ∈ Finset.Icc 1 m → ℕ) :
    ∀ {j : ℕ}, j ∈ partsOf φ → 0 < j := by
  intro j hj; by_contra hle
  have hj0 : j = 0 := by omega
  subst hj0
  have hcnt0 : (partsOf φ).count 0 = 0 := count_partsOf_of_notMem φ (by simp)
  have hpos : 0 < (partsOf φ).count 0 := Multiset.count_pos.mpr hj
  omega

private theorem sum_partsOf {m : ℕ} (φ : ∀ i, i ∈ Finset.Icc 1 m → ℕ) :
    (partsOf φ).sum = ∑ i ∈ (Finset.Icc 1 m).attach, i.1 * φ i.1 i.2 := by
  let sumHom : Multiset ℕ →+ ℕ :=
    { toFun := Multiset.sum
      map_zero' := Multiset.sum_zero
      map_add' := Multiset.sum_add }
  refine (map_sum sumHom _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  change (Multiset.replicate (φ i.1 i.2) i.1).sum = i.1 * φ i.1 i.2
  rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

private theorem sigma_partition_ext {r₁ r₂ : ℕ} {q₁ : r₁.Partition} {q₂ : r₂.Partition}
    (h : q₁.parts = q₂.parts) : (⟨r₁, q₁⟩ : (r : ℕ) × r.Partition) = ⟨r₂, q₂⟩ := by
  have hr : r₁ = r₂ := by rw [← q₁.parts_sum, h, q₂.parts_sum]
  subst hr; exact congrArg (Sigma.mk _) (Nat.Partition.ext h)

private theorem prod_Icc_pow_count_parts_of_le {R : Type*} [CommMonoid R] {r M : ℕ}
    (hrm : r ≤ M) (q : r.Partition) (S : ℕ → R) :
    (∏ i ∈ Finset.Icc 1 M, S i ^ q.parts.count i) =
      ∏ i ∈ Finset.Icc 1 r, S i ^ q.parts.count i := by
  symm
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right hrm) fun i hi hnot ↦ ?_
  rw [Finset.mem_Icc] at hi hnot; rw [count_parts_eq_zero_of_gt q (by omega), pow_zero]

private theorem prod_Icc_pow_pow_count_parts {R : Type*} [CommMonoid R] {m : ℕ}
    (p : m.Partition) (x : R) :
    (∏ i ∈ Finset.Icc 1 m, (x ^ i) ^ p.parts.count i) = x ^ m := by
  simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, sum_Icc_self_mul_count_parts]

private theorem prod_Icc_zero_pow_count_parts {R : Type*} [CommMonoidWithZero R] {m : ℕ}
    (hm : 1 ≤ m) (p : m.Partition) :
    (∏ i ∈ Finset.Icc 1 m, (0 : R) ^ p.parts.count i) = 0 := by
  have hne : p.parts ≠ 0 := fun h0 ↦ by
    have hs := p.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
  obtain ⟨j, hj⟩ := Multiset.exists_mem_of_ne_zero hne
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨p.parts_pos hj, p.le_of_mem_parts hj⟩)
    (zero_pow (Multiset.count_pos.mpr hj).ne')

private theorem prod_add_pow_count_parts {R : Type*} [CommSemiring R] {m : ℕ}
    (p : m.Partition) (S : ℕ → R) (x : R) :
    (∏ i ∈ Finset.Icc 1 m, (S i + x ^ i) ^ p.parts.count i) =
      ∑ r ∈ Finset.range (m + 1), ∑ q : r.Partition,
        x ^ (m - r) * (∏ i ∈ Finset.Icc 1 m, S i ^ q.parts.count i) *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : R) := by
  rw [Finset.prod_congr rfl (fun i _ ↦ add_pow (S i) (x ^ i) (p.parts.count i)), Finset.prod_sum]
  let S₀ := (Finset.Icc 1 m).pi fun i ↦ Finset.range (p.parts.count i + 1)
  let T : Finset ((r : ℕ) × r.Partition) := (Finset.range (m + 1)).sigma fun _ ↦ Finset.univ
  let e : (∀ i, i ∈ Finset.Icc 1 m → ℕ) → (r : ℕ) × r.Partition :=
    fun φ ↦ ⟨(partsOf φ).sum, ⟨partsOf φ, partsOf_pos φ, rfl⟩⟩
  have heq :
      (∑ φ ∈ S₀, ∏ i ∈ (Finset.Icc 1 m).attach,
          S i.1 ^ φ i.1 i.2 * (x ^ i.1) ^ (p.parts.count i.1 - φ i.1 i.2) *
            ((p.parts.count i.1).choose (φ i.1 i.2) : R)) =
        ∑ y ∈ T, x ^ (m - y.1) * (∏ i ∈ Finset.Icc 1 m, S i ^ y.2.parts.count i) *
          ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (y.2.parts.count i) : R) := by
    refine Finset.sum_of_injOn e ?_ ?_ ?_ ?_
    · intro φ₁ _ φ₂ _ he
      have hparts : partsOf φ₁ = partsOf φ₂ :=
        congrArg (fun z : (r : ℕ) × r.Partition ↦ z.2.parts) he
      funext i hi; simpa [count_partsOf_of_mem _ hi] using congrArg (Multiset.count i) hparts
    · intro φ hφ
      rw [Finset.mem_coe, Finset.mem_pi] at hφ
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩)
      have hsum_le : (partsOf φ).sum ≤ m := by
        rw [sum_partsOf]
        calc ∑ i ∈ (Finset.Icc 1 m).attach, i.1 * φ i.1 i.2
            ≤ ∑ i ∈ (Finset.Icc 1 m).attach, i.1 * p.parts.count i.1 :=
              Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hφ i.1 i.2)))
          _ = ∑ i ∈ Finset.Icc 1 m, i * p.parts.count i :=
              Finset.sum_attach (Finset.Icc 1 m) (fun i ↦ i * p.parts.count i)
          _ = m := sum_Icc_self_mul_count_parts p
      exact Nat.lt_succ_of_le hsum_le
    · intro ⟨r, q⟩ hy hnot
      rw [Finset.mem_sigma, Finset.mem_range] at hy
      have hrle : r ≤ m := Nat.lt_succ_iff.mp hy.1
      by_cases hle : ∀ i ∈ Finset.Icc 1 m, q.parts.count i ≤ p.parts.count i
      · exfalso; apply hnot
        refine ⟨fun i _ ↦ q.parts.count i,
          Finset.mem_pi.mpr fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i hi)),
          sigma_partition_ext ?_⟩
        ext j
        by_cases hj : j ∈ Finset.Icc 1 m
        · rw [count_partsOf_of_mem _ hj]
        · rw [count_partsOf_of_notMem _ hj]; symm
          rcases eq_or_ne j 0 with rfl | hj0
          · exact q.count_parts_zero
          · rw [Finset.mem_Icc] at hj; exact count_parts_eq_zero_of_gt q (by omega)
      · rw [prod_choose_count_parts_eq_zero_of_not_forall_le p q hle, mul_zero]
    · intro φ hφ
      rw [Finset.mem_pi] at hφ; dsimp only [e]
      have hle : ∀ i ∈ (Finset.Icc 1 m).attach, φ i.1 i.2 ≤ p.parts.count i.1 :=
        fun i _ ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (hφ i.1 i.2))
      have hcnt : ∀ i ∈ (Finset.Icc 1 m).attach, (partsOf φ).count i.1 = φ i.1 i.2 :=
        fun i _ ↦ count_partsOf_of_mem φ i.2
      have hS : (∏ i ∈ (Finset.Icc 1 m).attach, S i.1 ^ φ i.1 i.2) =
          ∏ i ∈ Finset.Icc 1 m, S i ^ (partsOf φ).count i :=
        (Finset.prod_congr rfl fun i hi ↦ by rw [hcnt i hi]).trans (Finset.prod_attach _ _)
      have hC :
          (∏ i ∈ (Finset.Icc 1 m).attach, ((p.parts.count i.1).choose (φ i.1 i.2) : R)) =
            ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose ((partsOf φ).count i) : R) :=
        (Finset.prod_congr rfl fun i hi ↦ by rw [hcnt i hi]).trans (Finset.prod_attach _ _)
      have hadd : (∑ i ∈ (Finset.Icc 1 m).attach, i.1 * (p.parts.count i.1 - φ i.1 i.2)) +
          (partsOf φ).sum = m := by
        rw [sum_partsOf, ← Finset.sum_add_distrib]
        calc (∑ i ∈ (Finset.Icc 1 m).attach,
                (i.1 * (p.parts.count i.1 - φ i.1 i.2) + i.1 * φ i.1 i.2))
            = ∑ i ∈ (Finset.Icc 1 m).attach, i.1 * p.parts.count i.1 :=
              Finset.sum_congr rfl fun i hi ↦ by rw [← Nat.mul_add, Nat.sub_add_cancel (hle i hi)]
          _ = ∑ i ∈ Finset.Icc 1 m, i * p.parts.count i :=
              Finset.sum_attach (Finset.Icc 1 m) (fun i ↦ i * p.parts.count i)
          _ = m := sum_Icc_self_mul_count_parts p
      have hx :
          (∏ i ∈ (Finset.Icc 1 m).attach, (x ^ i.1) ^ (p.parts.count i.1 - φ i.1 i.2)) =
            x ^ (m - (partsOf φ).sum) := by
        simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum, show
          (∑ i ∈ (Finset.Icc 1 m).attach, i.1 * (p.parts.count i.1 - φ i.1 i.2)) =
            m - (partsOf φ).sum by omega]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hS, hC, hx]; ring
  rw [heq, Finset.sum_sigma]

private theorem sum_weight_prod_add_pow {R : Type*} [CommSemiring R] {m : ℕ}
    (w : m.Partition → R) (S : ℕ → R) (x : R) :
    (∑ p : m.Partition, w p * ∏ i ∈ Finset.Icc 1 m, (S i + x ^ i) ^ p.parts.count i) =
      ∑ r ∈ Finset.range (m + 1), ∑ q' : r.Partition,
        (x ^ (m - r) * ∏ i ∈ Finset.Icc 1 m, S i ^ q'.parts.count i) *
          ∑ p : m.Partition, w p *
            ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q'.parts.count i) : R) := by
  have h1 :
      (∑ p : m.Partition, w p * ∏ i ∈ Finset.Icc 1 m, (S i + x ^ i) ^ p.parts.count i) =
        ∑ p : m.Partition, ∑ r ∈ Finset.range (m + 1), ∑ q' : r.Partition,
          (x ^ (m - r) * ∏ i ∈ Finset.Icc 1 m, S i ^ q'.parts.count i) *
            (w p * ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q'.parts.count i) : R)) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [prod_add_pow_count_parts p S x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]

section FieldCharZero

variable {R : Type*} [Field R] [CharZero R]

private theorem sum_altWeight_mul_choose_cast {r m : ℕ} (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition, (altWeight p : R) *
        ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : R)) =
      if m - r ≤ 1 then (-1 : R) ^ (m - r) * (altWeight q : R) else 0 := by
  have h := congrArg (Rat.castHom R) (sum_altWeight_mul_choose hrm q)
  simp only [map_sum, map_mul, map_prod, map_natCast, map_pow, map_neg, map_one, map_zero,
    Rat.coe_castHom, apply_ite (Rat.castHom R)] at h
  exact h

private theorem sum_unsignedWeight_mul_choose_cast {r m : ℕ} (hrm : r ≤ m) (q : r.Partition) :
    (∑ p : m.Partition, (unsignedWeight p : R) *
        ∏ i ∈ Finset.Icc 1 m, ((p.parts.count i).choose (q.parts.count i) : R)) =
      (unsignedWeight q : R) := by
  have h := congrArg (Rat.castHom R) (sum_unsignedWeight_mul_choose hrm q)
  simp only [map_sum, map_mul, map_prod, map_natCast, Rat.coe_castHom] at h
  exact h

private theorem altWeight_mul_prod_pow_cast {m : ℕ} (p : m.Partition) (s : ℕ → R) :
    (altWeight p : R) * (∏ i ∈ Finset.Icc 1 m, s i ^ p.parts.count i) =
      ∏ i ∈ Finset.Icc 1 m,
        ((-1 : R) ^ p.parts.count i / ((p.parts.count i)! : R)) *
          (s i / (i : R)) ^ p.parts.count i := by
  have halt : (altWeight p : R) = ∏ i ∈ Finset.Icc 1 m,
      (-1 : R) ^ p.parts.count i / ((i : R) ^ p.parts.count i * ((p.parts.count i)! : R)) := by
    have h := congrArg (Rat.castHom R) (altWeight_eq_prod p)
    simp only [map_prod, map_div₀, map_pow, map_neg, map_one, map_mul, map_natCast,
      Rat.coe_castHom] at h
    exact h
  rw [halt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi0 : (i : R) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
  have hf0 : ((p.parts.count i)! : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_pow]; field_simp

private theorem unsignedWeight_mul_prod_pow_cast {m : ℕ} (p : m.Partition) (s : ℕ → R) :
    (unsignedWeight p : R) * (∏ i ∈ Finset.Icc 1 m, s i ^ p.parts.count i) =
      ∏ i ∈ Finset.Icc 1 m,
        ((1 : R) / ((p.parts.count i)! : R)) * (s i / (i : R)) ^ p.parts.count i := by
  have hunsign : (unsignedWeight p : R) = ∏ i ∈ Finset.Icc 1 m,
      (1 : R) / ((i : R) ^ p.parts.count i * ((p.parts.count i)! : R)) := by
    have h := congrArg (Rat.castHom R) (unsignedWeight_eq_prod p)
    simp only [map_prod, map_div₀, map_one, map_mul, map_pow, map_natCast,
      Rat.coe_castHom] at h
    exact h
  rw [hunsign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi0 : (i : R) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
  have hf0 : ((p.parts.count i)! : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_pow]; field_simp

/-! ### Reduction theorem for symmetric multiple sums -/

omit [CharZero R] in
private theorem symmMultipleSum_eq_sum_altWeight_lt {m q n : ℕ} (hn : n < q) (a : ℕ → R) :
    symmMultipleSum m q n a =
      (-1 : R) ^ m * ∑ p : m.Partition,
        (altWeight p : R) *
          ∏ i ∈ Finset.Icc 1 m, (∑ N ∈ Finset.Icc q n, a N ^ i) ^ p.parts.count i := by
  simp_rw [Finset.Icc_eq_empty_of_lt hn, Finset.sum_empty]
  cases m with
  | zero =>
    rw [symmMultipleSum_zero, pow_zero, one_mul, Fintype.sum_unique, Finset.Icc_eq_empty
      (by omega), Finset.prod_empty, mul_one, altWeight_zero, Rat.cast_one]
  | succ m =>
    rw [symmMultipleSum_eq_zero_of_lt (by omega) (by omega),
      Finset.sum_eq_zero fun p _ ↦ by rw [prod_Icc_zero_pow_count_parts (by omega) p, mul_zero],
      mul_zero]

private theorem symmMultipleSum_eq_sum_altWeight_self (m q : ℕ) (a : ℕ → R) :
    symmMultipleSum m q q a =
      (-1 : R) ^ m * ∑ p : m.Partition,
        (altWeight p : R) *
          ∏ i ∈ Finset.Icc 1 m, (∑ N ∈ Finset.Icc q q, a N ^ i) ^ p.parts.count i := by
  simp_rw [Finset.Icc_self, Finset.sum_singleton, prod_Icc_pow_pow_count_parts, ← Finset.sum_mul]
  have halt : (∑ p : m.Partition, (altWeight p : R)) = if m ≤ 1 then (-1 : R) ^ m else 0 := by
    have h := congrArg (Rat.castHom R) (sum_altWeight m)
    simp only [map_sum, map_pow, map_neg, map_one, map_zero, Rat.coe_castHom,
      apply_ite (Rat.castHom R)] at h
    exact h
  rw [halt]
  rcases m with _ | _ | m
  · simp
  · simp [symmMultipleSum_one_eq_sum]
  · rw [ite_eq_right_iff.mpr (by omega), zero_mul, mul_zero,
      symmMultipleSum_eq_zero_of_lt (by omega) (by omega)]

private theorem symmMultipleSum_eq_sum_altWeight_step {q n : ℕ} (hq : q ≤ n + 1) (a : ℕ → R)
    (ih : ∀ m : ℕ, symmMultipleSum m q n a =
      (-1 : R) ^ m * ∑ p : m.Partition,
        (altWeight p : R) *
          ∏ i ∈ Finset.Icc 1 m, (∑ N ∈ Finset.Icc q n, a N ^ i) ^ p.parts.count i) :
    ∀ m : ℕ, symmMultipleSum m q (n + 1) a =
      (-1 : R) ^ m * ∑ p : m.Partition,
        (altWeight p : R) *
          ∏ i ∈ Finset.Icc 1 m, (∑ N ∈ Finset.Icc q (n + 1), a N ^ i) ^ p.parts.count i := by
  intro m; cases m with
  | zero =>
    rw [symmMultipleSum_zero, pow_zero, one_mul, Fintype.sum_unique, Finset.Icc_eq_empty
      (by omega), Finset.prod_empty, mul_one, altWeight_zero, Rat.cast_one]
  | succ m =>
    let S : ℕ → R := fun i ↦ ∑ N ∈ Finset.Icc q n, a N ^ i
    simp_rw [fun i ↦ sum_Icc_succ_top hq (fun N ↦ a N ^ i)]
    change symmMultipleSum (m + 1) q (n + 1) a = (-1 : R) ^ (m + 1) *
      ∑ p : (m + 1).Partition, (altWeight p : R) *
        ∏ i ∈ Finset.Icc 1 (m + 1), (S i + a (n + 1) ^ i) ^ p.parts.count i
    rw [sum_weight_prod_add_pow (fun p ↦ (altWeight p : R)) S (a (n + 1))]
    have hexp : ∀ r ∈ Finset.range (m + 2), ∀ q' : r.Partition,
        (∑ p : (m + 1).Partition, (altWeight p : R) *
          ∏ i ∈ Finset.Icc 1 (m + 1), ((p.parts.count i).choose (q'.parts.count i) : R)) =
        if m + 1 - r ≤ 1 then (-1 : R) ^ (m + 1 - r) * (altWeight q' : R) else 0 :=
      fun r hr q' ↦ sum_altWeight_mul_choose_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) q'
    rw [Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun q' _ ↦ by rw [hexp r hr q'],
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun r hr ↦
        Finset.sum_eq_zero fun _ _ ↦ by
          have hrm := Finset.mem_range.mp hr; rw [ite_eq_right_iff.mpr (by omega), mul_zero]),
      zero_add, mul_add]
    have htop : (-1 : R) ^ (m + 1) * ∑ q' : (m + 1).Partition,
        (a (n + 1) ^ (m + 1 - (m + 1)) * ∏ i ∈ Finset.Icc 1 (m + 1), S i ^ q'.parts.count i) *
          (if m + 1 - (m + 1) ≤ 1 then (-1 : R) ^ (m + 1 - (m + 1)) * (altWeight q' : R)
          else 0) = symmMultipleSum (m + 1) q n a := by
      have hc : (∑ q' : (m + 1).Partition,
          (a (n + 1) ^ (m + 1 - (m + 1)) * ∏ i ∈ Finset.Icc 1 (m + 1), S i ^ q'.parts.count i) *
            (if m + 1 - (m + 1) ≤ 1 then (-1 : R) ^ (m + 1 - (m + 1)) * (altWeight q' : R)
            else 0)) =
          ∑ q' : (m + 1).Partition,
            (altWeight q' : R) * ∏ i ∈ Finset.Icc 1 (m + 1), S i ^ q'.parts.count i :=
        Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
      rw [hc, ← ih (m + 1)]
    have hmid : (-1 : R) ^ (m + 1) * ∑ q' : m.Partition,
        (a (n + 1) ^ (m + 1 - m) * ∏ i ∈ Finset.Icc 1 (m + 1), S i ^ q'.parts.count i) *
          (if m + 1 - m ≤ 1 then (-1 : R) ^ (m + 1 - m) * (altWeight q' : R) else 0) =
        a (n + 1) * symmMultipleSum m q n a := by
      have hc : (∑ q' : m.Partition,
          (a (n + 1) ^ (m + 1 - m) * ∏ i ∈ Finset.Icc 1 (m + 1), S i ^ q'.parts.count i) *
            (if m + 1 - m ≤ 1 then (-1 : R) ^ (m + 1 - m) * (altWeight q' : R) else 0)) =
          ((-1 : R) * a (n + 1)) * ∑ q' : m.Partition,
            (altWeight q' : R) * ∏ i ∈ Finset.Icc 1 m, S i ^ q'.parts.count i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ ↦ ?_
        rw [show m + 1 - m = 1 by omega, ite_eq_left_iff.mpr (by omega), pow_one, pow_one,
          prod_Icc_pow_count_parts_of_le (by omega) q' S]; ring
      rw [hc, ih m, ← mul_assoc, show (-1 : R) ^ (m + 1) * ((-1 : R) * a (n + 1)) =
        a (n + 1) * (-1 : R) ^ m by rw [pow_succ]; ring, mul_assoc]
    rw [htop, hmid, add_comm (a (n + 1) * _),
      symmMultipleSum_succ_right (m := m + 1) (by omega) hq a]
    simp

/-- Reduction formula for symmetric multiple sums in terms of `altWeight`: expresses
$\hat{P}_{m,q,n}$ as $(-1)^m \sum_{p \vdash m} \mathrm{altWeight}(p)
\prod_{i=1}^{m} \bigl(\sum_{N=q}^{n} a_N^i\bigr)^{c_i(p)}$. -/
theorem symmMultipleSum_eq_sum_altWeight (m q n : ℕ) (a : ℕ → R) :
    symmMultipleSum m q n a =
      (-1 : R) ^ m * ∑ p : m.Partition,
        (altWeight p : R) *
          ∏ i ∈ Finset.Icc 1 m, (∑ N ∈ Finset.Icc q n, a N ^ i) ^ p.parts.count i := by
  by_cases hqn : n < q
  · exact symmMultipleSum_eq_sum_altWeight_lt hqn a
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hqn)
    clear hqn
    induction t generalizing m with
    | zero => rw [Nat.add_zero]; exact symmMultipleSum_eq_sum_altWeight_self m q a
    | succ t ih =>
      rw [← Nat.add_assoc]; exact symmMultipleSum_eq_sum_altWeight_step (by omega) a ih m

/-- Reduction theorem for symmetric multiple sums: over any field of characteristic zero,
$\sum_{q \le N_1 < \cdots < N_m \le n} a_{N_m}\cdots a_{N_1}$ equals
$(-1)^m \sum_{p \vdash m} \prod_{i=1}^{m} \frac{(-1)^{c_i(p)}}{c_i(p)!}
\left(\frac{1}{i}\sum_{N=q}^{n} a_N^i\right)^{c_i(p)}$. -/
theorem symmMultipleSum_eq_sum_partitions (m q n : ℕ) (a : ℕ → R) :
    symmMultipleSum m q n a =
      (-1 : R) ^ m * ∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ p.parts.count i / ((p.parts.count i)! : R)) *
            ((∑ N ∈ Finset.Icc q n, a N ^ i) / (i : R)) ^ p.parts.count i := by
  rw [symmMultipleSum_eq_sum_altWeight]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦
    altWeight_mul_prod_pow_cast p (fun i ↦ ∑ N ∈ Finset.Icc q n, a N ^ i)

/-- Absorbed-sign form of the reduction theorem for symmetric multiple sums using
$(-1)^{m - |p|}$. -/
theorem symmMultipleSum_eq_sum_partitions_sub_card (m q n : ℕ) (a : ℕ → R) :
    symmMultipleSum m q n a =
      ∑ p : m.Partition,
        (-1 : R) ^ (m - p.parts.card) *
          ∏ i ∈ Finset.Icc 1 m,
            ((1 : R) / ((p.parts.count i)! : R)) *
              ((∑ N ∈ Finset.Icc q n, a N ^ i) / (i : R)) ^ p.parts.count i := by
  rw [symmMultipleSum_eq_sum_altWeight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have halt : (altWeight p : R) = (-1 : R) ^ p.parts.card * (unsignedWeight p : R) := by
    have h := congrArg (Rat.castHom R) (altWeight_eq_neg_one_pow_mul_unsignedWeight p)
    simp only [map_mul, map_pow, map_neg, map_one, Rat.coe_castHom] at h
    exact h
  have hsign : (-1 : R) ^ m * (-1 : R) ^ p.parts.card = (-1 : R) ^ (m - p.parts.card) := by
    calc (-1 : R) ^ m * (-1 : R) ^ p.parts.card
        = (-1 : R) ^ (m - p.parts.card + p.parts.card) * (-1 : R) ^ p.parts.card := by
          rw [Nat.sub_add_cancel (card_parts_le p)]
      _ = (-1 : R) ^ (m - p.parts.card) * ((-1 : R) ^ p.parts.card * (-1 : R) ^ p.parts.card) :=
          by rw [pow_add, mul_assoc]
      _ = (-1 : R) ^ (m - p.parts.card) := by rw [← mul_pow]; simp
  rw [halt, ← unsignedWeight_mul_prod_pow_cast p (fun i ↦ ∑ N ∈ Finset.Icc q n, a N ^ i),
    ← mul_assoc, ← mul_assoc _ ((-1 : R) ^ p.parts.card), hsign, mul_assoc]

/-- Absorbed-sign form of the reduction theorem for symmetric multiple sums written with
$\sum_{i=1}^{m} c_i(p)$ in place of $|p|$. -/
theorem symmMultipleSum_eq_sum_partitions_sub_sum_count (m q n : ℕ) (a : ℕ → R) :
    symmMultipleSum m q n a =
      ∑ p : m.Partition,
        (-1 : R) ^ (m - ∑ i ∈ Finset.Icc 1 m, p.parts.count i) *
          ∏ i ∈ Finset.Icc 1 m,
            ((1 : R) / ((p.parts.count i)! : R)) *
              ((∑ N ∈ Finset.Icc q n, a N ^ i) / (i : R)) ^ p.parts.count i := by
  simp_rw [sum_Icc_self_count_parts]
  exact symmMultipleSum_eq_sum_partitions_sub_card m q n a

/-! ### Corollaries and examples -/

/-- Specialization of the reduction theorem to symmetric multiple sums starting at index `1`. -/
theorem symmMultipleSum_one_eq_sum_partitions (m n : ℕ) (a : ℕ → R) :
    symmMultipleSum m 1 n a =
      (-1 : R) ^ m * ∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ p.parts.count i / ((p.parts.count i)! : R)) *
            ((∑ N ∈ Finset.Icc 1 n, a N ^ i) / (i : R)) ^ p.parts.count i :=
  symmMultipleSum_eq_sum_partitions m 1 n a

end FieldCharZero

/-- Evaluation of the constant-$1$ symmetric multiple sum starting at `1`:
$\sum_{1 \le N_1 < \cdots < N_m \le n} 1 = \binom{n}{m}$ in any semiring. -/
theorem symmMultipleSum_one_const_one {R : Type*} [Semiring R] (m n : ℕ) :
    symmMultipleSum m 1 n (fun _ ↦ (1 : R)) = (n.choose m : R) := by
  simpa using symmMultipleSum_const_one (R := R) m 1 n

section CorollariesField

variable {R : Type*} [Field R] [CharZero R]

/-- Binomial partition identity over any field of characteristic zero:
$(-1)^m \sum_{p \vdash m} \prod_{i=1}^{m} \frac{(-1)^{c_i(p)}}{c_i(p)!}
\left(\frac{n}{i}\right)^{c_i(p)} = \binom{n}{m}$. -/
theorem neg_one_pow_mul_sum_partitions_div_eq_choose (m n : ℕ) :
    (-1 : R) ^ m * ∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ p.parts.count i / ((p.parts.count i)! : R)) *
            ((n : R) / (i : R)) ^ p.parts.count i =
      (n.choose m : R) := by
  have h := symmMultipleSum_one_eq_sum_partitions m n (fun _ ↦ (1 : R))
  have hsum : ∀ i, (∑ N ∈ Finset.Icc 1 n, (1 : R) ^ i) = (n : R) :=
    fun i ↦ by simp [Finset.sum_const, Nat.card_Icc]
  simp_rw [hsum] at h
  rw [← h, symmMultipleSum_one_const_one]

/-- Rational specialization of the binomial partition identity. -/
theorem neg_one_pow_mul_sum_partitions_div_eq_choose_rat (m n : ℕ) :
    (-1 : ℚ) ^ m * ∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : ℚ) ^ p.parts.count i / ((p.parts.count i)! : ℚ)) *
            ((n : ℚ) / (i : ℚ)) ^ p.parts.count i =
      (n.choose m : ℚ) :=
  neg_one_pow_mul_sum_partitions_div_eq_choose (R := ℚ) m n

private theorem sum_partitions_neg_natCast_div_eq (m n : ℕ) :
    (∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          (-(n : R)) ^ p.parts.count i /
            (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i)) =
      (-1 : R) ^ m * (n.choose m : R) := by
  have h := congrArg ((-1 : R) ^ m * ·) (neg_one_pow_mul_sum_partitions_div_eq_choose (R := R) m n)
  have hsign : (-1 : R) ^ m * ((-1 : R) ^ m *
      ∑ p : m.Partition, ∏ i ∈ Finset.Icc 1 m,
        ((-1 : R) ^ p.parts.count i / ((p.parts.count i)! : R)) *
          ((n : R) / (i : R)) ^ p.parts.count i) =
      ∑ p : m.Partition, ∏ i ∈ Finset.Icc 1 m,
        (-(n : R)) ^ p.parts.count i /
          (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i) := by
    rw [← mul_assoc, ← mul_pow]
    simp only [mul_neg, mul_one, neg_neg, one_pow, one_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rw [div_pow, neg_eq_neg_one_mul (n : R), mul_pow]; ring
  rwa [hsign] at h

/-- Binomial example at `n = 1`: equals `(-1)^m * choose 1 m`. -/
theorem sum_partitions_neg_one_div_eq_choose (m : ℕ) :
    (∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          (-1 : R) ^ p.parts.count i /
            (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i)) =
      (-1 : R) ^ m * ((1 : ℕ).choose m : R) := by
  simpa using sum_partitions_neg_natCast_div_eq (R := R) m 1

/-- Binomial example at `n = 1`: equals `(-1)^m` for `m ≤ 1` and `0` for `m ≥ 2`. -/
theorem sum_partitions_neg_one_div_eq (m : ℕ) :
    (∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          (-1 : R) ^ p.parts.count i /
            (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i)) =
      if m ≤ 1 then (-1 : R) ^ m else 0 := by
  rw [sum_partitions_neg_one_div_eq_choose]
  rcases m with _ | _ | m
  · simp
  · simp
  · rw [ite_eq_right_iff.mpr (by omega), Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero, mul_zero]

/-- Binomial example at `n = 2`: equals `(-1)^m * choose 2 m`. -/
theorem sum_partitions_neg_two_div_eq (m : ℕ) :
    (∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          (-2 : R) ^ p.parts.count i /
            (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i)) =
      (-1 : R) ^ m * ((2 : ℕ).choose m : R) := by
  simpa using sum_partitions_neg_natCast_div_eq (R := R) m 2

/-- Binomial example at `n = m`: equals `(-1)^m`. -/
theorem sum_partitions_neg_self_div_eq (m : ℕ) :
    (∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          (-(m : R)) ^ p.parts.count i /
            (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i)) =
      (-1 : R) ^ m := by
  rw [sum_partitions_neg_natCast_div_eq (R := R) m m, Nat.choose_self, Nat.cast_one, mul_one]

end CorollariesField

/-- Evaluation of the full-length symmetric multiple sum over `[q, n]` as the product
$\prod_{j=q}^{n} a_j$ in any commutative semiring when `q ≤ n`. -/
theorem symmMultipleSum_sub_add_one_eq_prod {R : Type*} [CommSemiring R] {q n : ℕ}
    (hq : q ≤ n) (a : ℕ → R) :
    symmMultipleSum (n - q + 1) q n a = ∏ j ∈ Finset.Icc q n, a j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
  have hsub : q + t - q + 1 = t + 1 := by omega
  rw [hsub]; clear hq hsub
  induction t with
  | zero => simp [symmMultipleSum_one_eq_sum]
  | succ t ih =>
    have hstep : q + (t + 1) = (q + t) + 1 := by omega
    rw [hstep, symmMultipleSum_succ, ← hstep]
    have hIcc : Finset.Icc (q + t + 1) (q + t + 1) = {q + t + 1} := Finset.Icc_self _
    rw [hstep, hIcc, Finset.sum_singleton, Nat.add_sub_cancel, ih]
    have hins : Finset.Icc q (q + t + 1) = insert (q + t + 1) (Finset.Icc q (q + t)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.prod_insert (by simp)]

/-- Representation of a finite product $\prod_{j=q}^{n} a_j$ as a partition sum when `q ≤ n` over
any field of characteristic zero. -/
theorem prod_Icc_eq_sum_partitions {R : Type*} [Field R] [CharZero R] {q n : ℕ}
    (hq : q ≤ n) (a : ℕ → R) :
    (-1 : R) ^ (n - q + 1) * ∑ p : (n - q + 1).Partition,
        ∏ i ∈ Finset.Icc 1 (n - q + 1),
          ((-1 : R) ^ p.parts.count i / ((p.parts.count i)! : R)) *
            ((∑ N ∈ Finset.Icc q n, a N ^ i) / (i : R)) ^ p.parts.count i =
      ∏ j ∈ Finset.Icc q n, a j := by
  rw [← symmMultipleSum_eq_sum_partitions, symmMultipleSum_sub_add_one_eq_prod hq]

/-! ### Particular cases for small orders (`m = 1, 2, 3, 4`) -/

private theorem partition_eq_of_count_eq {m : ℕ} {p q : m.Partition}
    (h : ∀ i ∈ Finset.Icc 1 m, p.parts.count i = q.parts.count i) : p = q := by
  refine Nat.Partition.ext (Nat.Partition.parts_eq_of_count_succ fun k ↦ ?_)
  by_cases hk : k + 1 ≤ m
  · exact h (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
  · rw [count_parts_eq_zero_of_gt p (by omega), count_parts_eq_zero_of_gt q (by omega)]

private theorem partition_eq_of_parts_le4 {m : ℕ} (hm : m ≤ 4) {p q : m.Partition}
    {l : Multiset ℕ} (hq : q.parts = l) (a b c d : ℕ)
    (hl1 : l.count 1 = a) (hl2 : l.count 2 = b) (hl3 : l.count 3 = c) (hl4 : l.count 4 = d)
    (h1 : p.parts.count 1 = a) (h2 : p.parts.count 2 = b)
    (h3 : p.parts.count 3 = c) (h4 : p.parts.count 4 = d) : p = q :=
  partition_eq_of_count_eq fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;>
      simp [hq, hl1, hl2, hl3, hl4, h1, h2, h3, h4]

private theorem partition_ne_of_count {m : ℕ} {p q : m.Partition} (k : ℕ)
    (h : p.parts.count k ≠ q.parts.count k) : p ≠ q :=
  fun hpq ↦ h (congrArg (fun r : m.Partition ↦ r.parts.count k) hpq)

private theorem partition_univ_two :
    (Finset.univ : Finset (2 : ℕ).Partition) = {indiscrete 2, TauCeti.Nat.Partition.ones 2} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum : p.parts.count 1 + 2 * p.parts.count 2 = 2 := by
    have h := sum_Icc_self_mul_count_parts p
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton] at h; omega
  have h3 := count_parts_eq_zero_of_gt p (by omega : 2 < 3)
  have h4 := count_parts_eq_zero_of_gt p (by omega : 2 < 4)
  rcases h2 : p.parts.count 2 with _ | _ | c2
  · right; exact partition_eq_of_parts_le4 (by omega) (TauCeti.Nat.Partition.ones_parts 2)
      2 0 0 0 (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
  · left; exact partition_eq_of_parts_le4 (by omega) (indiscrete_parts (by decide))
      0 1 0 0 (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
  · omega

private theorem partition_univ_three :
    (Finset.univ : Finset (3 : ℕ).Partition) =
      {indiscrete 3, TauCeti.Nat.Partition.singletonSecondRow 1,
        TauCeti.Nat.Partition.ones 3} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum : p.parts.count 1 + 2 * p.parts.count 2 + 3 * p.parts.count 3 = 3 := by
    have h := sum_Icc_self_mul_count_parts p
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at h; omega
  have h4 := count_parts_eq_zero_of_gt p (by omega : 3 < 4)
  rcases h3 : p.parts.count 3 with _ | _ | c3
  · rcases h2 : p.parts.count 2 with _ | _ | c2
    · right; right; exact partition_eq_of_parts_le4 (by omega)
        (TauCeti.Nat.Partition.ones_parts 3) 3 0 0 0
        (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
    · right; left; exact partition_eq_of_parts_le4 (by omega)
        (TauCeti.Nat.Partition.singletonSecondRow_parts 1) 1 1 0 0
        (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
    · omega
  · left; exact partition_eq_of_parts_le4 (by omega) (indiscrete_parts (by decide))
      0 0 1 0 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) h3 h4
  · omega

private def partitionTwoTwo : (4 : ℕ).Partition where
  parts := {2, 2}
  parts_pos hi := by simp at hi; omega
  parts_sum := by decide

private def partitionTwoOneOne : (4 : ℕ).Partition where
  parts := {2, 1, 1}
  parts_pos hi := by simp at hi; omega
  parts_sum := by decide

private theorem partition_univ_four :
    (Finset.univ : Finset (4 : ℕ).Partition) =
      {indiscrete 4, TauCeti.Nat.Partition.singletonSecondRow 2,
        partitionTwoTwo, partitionTwoOneOne, TauCeti.Nat.Partition.ones 4} := by
  ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum :
      p.parts.count 1 + 2 * p.parts.count 2 + 3 * p.parts.count 3 + 4 * p.parts.count 4 = 4 := by
    have h := sum_Icc_self_mul_count_parts p
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    omega
  rcases h4 : p.parts.count 4 with _ | _ | c4
  · rcases h3 : p.parts.count 3 with _ | _ | c3
    · rcases h2 : p.parts.count 2 with _ | _ | _ | c2
      · right; right; right; right; exact partition_eq_of_parts_le4 (by omega)
          (TauCeti.Nat.Partition.ones_parts 4) 4 0 0 0
          (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
      · right; right; right; left; exact partition_eq_of_parts_le4 (by omega) rfl 2 1 0 0
          (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
      · right; right; left; exact partition_eq_of_parts_le4 (by omega) rfl 0 2 0 0
          (by decide) (by decide) (by decide) (by decide) (by omega) h2 h3 h4
      · omega
    · right; left; exact partition_eq_of_parts_le4 (by omega)
        (TauCeti.Nat.Partition.singletonSecondRow_parts 2) 1 0 1 0
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) h3 h4
    · omega
  · left; exact partition_eq_of_parts_le4 (by omega) (indiscrete_parts (by decide))
      0 0 0 1 (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) h4
  · omega

/-- Particular case `m = 1, q = 1`: $\sum_{1 \le N_1 \le n} a_{N_1} = \sum_{N=1}^{n} a_N$. -/
theorem symmMultipleSum_one_one {R : Type*} [Semiring R] (n : ℕ) (a : ℕ → R) :
    symmMultipleSum 1 1 n a = ∑ N ∈ Finset.Icc 1 n, a N :=
  symmMultipleSum_one_eq_sum 1 n a

section ParticularCases

variable {R : Type*} [Field R] [CharZero R]

/-- Particular case `m = 2`: reduction of $\hat{P}_{2,q,n}$ in terms of linear and quadratic power
sums. -/
theorem symmMultipleSum_two (q n : ℕ) (a : ℕ → R) :
    symmMultipleSum 2 q n a =
      (1 / 2 : R) * (∑ N ∈ Finset.Icc q n, a N) ^ 2 -
        (1 / 2 : R) * ∑ N ∈ Finset.Icc q n, a N ^ 2 := by
  rw [symmMultipleSum_eq_sum_partitions, partition_univ_two]
  have hne : indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := partition_ne_of_count 2
    (by simp [TauCeti.Nat.Partition.ones_parts])
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton,
    show Finset.Icc 1 2 = {1, 2} by decide]
  simp only [Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true, Finset.prod_insert,
    Finset.prod_singleton, indiscrete_parts (by decide : (2 : ℕ) ≠ 0),
    TauCeti.Nat.Partition.ones_parts]
  norm_num [Multiset.count_replicate, Nat.factorial_succ, Nat.factorial_zero]; ring

/-- Particular case `m = 2, q = 1`. -/
theorem symmMultipleSum_two_one (n : ℕ) (a : ℕ → R) :
    symmMultipleSum 2 1 n a =
      (1 / 2 : R) * (∑ N ∈ Finset.Icc 1 n, a N) ^ 2 -
        (1 / 2 : R) * ∑ N ∈ Finset.Icc 1 n, a N ^ 2 :=
  symmMultipleSum_two 1 n a

/-- Particular case `m = 3`: reduction of $\hat{P}_{3,q,n}$ in terms of power sums up to degree
`3`. -/
theorem symmMultipleSum_three (q n : ℕ) (a : ℕ → R) :
    symmMultipleSum 3 q n a =
      (1 / 6 : R) * (∑ N ∈ Finset.Icc q n, a N) ^ 3 -
        (1 / 2 : R) * (∑ N ∈ Finset.Icc q n, a N) * (∑ N ∈ Finset.Icc q n, a N ^ 2) +
        (1 / 3 : R) * ∑ N ∈ Finset.Icc q n, a N ^ 3 := by
  rw [symmMultipleSum_eq_sum_partitions, partition_univ_three]
  have h12 : indiscrete 3 ≠ TauCeti.Nat.Partition.singletonSecondRow 1 := partition_ne_of_count 3
    (by simp [TauCeti.Nat.Partition.singletonSecondRow_parts])
  have h13 : indiscrete 3 ≠ TauCeti.Nat.Partition.ones 3 := partition_ne_of_count 3
    (by simp [TauCeti.Nat.Partition.ones_parts])
  have h23 : TauCeti.Nat.Partition.singletonSecondRow 1 ≠ TauCeti.Nat.Partition.ones 3 :=
    partition_ne_of_count 2 (by simp [TauCeti.Nat.Partition.singletonSecondRow_parts,
      TauCeti.Nat.Partition.ones_parts])
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, show Finset.Icc 1 3 = {1, 2, 3} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    indiscrete_parts (by decide : (3 : ℕ) ≠ 0),
    TauCeti.Nat.Partition.singletonSecondRow_parts, TauCeti.Nat.Partition.ones_parts]
  norm_num [Multiset.count_replicate, Nat.factorial_succ, Nat.factorial_zero]; ring

/-- Particular case `m = 3, q = 1`. -/
theorem symmMultipleSum_three_one (n : ℕ) (a : ℕ → R) :
    symmMultipleSum 3 1 n a =
      (1 / 6 : R) * (∑ N ∈ Finset.Icc 1 n, a N) ^ 3 -
        (1 / 2 : R) * (∑ N ∈ Finset.Icc 1 n, a N) * (∑ N ∈ Finset.Icc 1 n, a N ^ 2) +
        (1 / 3 : R) * ∑ N ∈ Finset.Icc 1 n, a N ^ 3 :=
  symmMultipleSum_three 1 n a

/-- Particular case `m = 4`: reduction of $\hat{P}_{4,q,n}$ in terms of power sums up to degree
`4`. -/
theorem symmMultipleSum_four (q n : ℕ) (a : ℕ → R) :
    symmMultipleSum 4 q n a =
      (1 / 24 : R) * (∑ N ∈ Finset.Icc q n, a N) ^ 4 -
        (1 / 4 : R) * (∑ N ∈ Finset.Icc q n, a N) ^ 2 * (∑ N ∈ Finset.Icc q n, a N ^ 2) +
        (1 / 3 : R) * (∑ N ∈ Finset.Icc q n, a N) * (∑ N ∈ Finset.Icc q n, a N ^ 3) +
        (1 / 8 : R) * (∑ N ∈ Finset.Icc q n, a N ^ 2) ^ 2 -
        (1 / 4 : R) * ∑ N ∈ Finset.Icc q n, a N ^ 4 := by
  rw [symmMultipleSum_eq_sum_partitions, partition_univ_four]
  have h1 : ∀ r : (4 : ℕ).Partition, r.parts.count 4 = 0 → indiscrete 4 ≠ r := fun r hr ↦
    partition_ne_of_count 4 (by simp [hr])
  have h2 : ∀ r : (4 : ℕ).Partition, r.parts.count 3 = 0 →
      TauCeti.Nat.Partition.singletonSecondRow 2 ≠ r := fun r hr ↦
    partition_ne_of_count 3 (by simp [TauCeti.Nat.Partition.singletonSecondRow_parts, hr])
  have h3 : ∀ r : (4 : ℕ).Partition, r.parts.count 2 ≠ 2 → partitionTwoTwo ≠ r := fun r hr ↦
    partition_ne_of_count 2 (by
      rw [show partitionTwoTwo.parts.count 2 = 2 by decide]
      exact hr.symm)
  have h45 : partitionTwoOneOne ≠ TauCeti.Nat.Partition.ones 4 := partition_ne_of_count 2
    (by simp [partitionTwoOneOne, TauCeti.Nat.Partition.ones_parts])
  rw [Finset.sum_insert (by simp [
        h1 (TauCeti.Nat.Partition.singletonSecondRow 2)
          (by rw [TauCeti.Nat.Partition.singletonSecondRow_parts]; decide),
        h1 partitionTwoTwo (by decide), h1 partitionTwoOneOne (by decide),
        h1 (TauCeti.Nat.Partition.ones 4) (by rw [TauCeti.Nat.Partition.ones_parts]; decide)]),
    Finset.sum_insert (by simp [h2 partitionTwoTwo (by decide),
        h2 partitionTwoOneOne (by decide),
        h2 (TauCeti.Nat.Partition.ones 4) (by rw [TauCeti.Nat.Partition.ones_parts]; decide)]),
    Finset.sum_insert (by simp [h3 partitionTwoOneOne (by decide),
        h3 (TauCeti.Nat.Partition.ones 4) (by rw [TauCeti.Nat.Partition.ones_parts]; decide)]),
    Finset.sum_insert (by simp [h45]), Finset.sum_singleton,
    show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton,
    indiscrete_parts (by decide : (4 : ℕ) ≠ 0),
    TauCeti.Nat.Partition.singletonSecondRow_parts, partitionTwoTwo, partitionTwoOneOne,
    TauCeti.Nat.Partition.ones_parts]
  norm_num [Multiset.count_replicate, Nat.factorial_succ, Nat.factorial_zero]; ring

/-- Particular case `m = 4, q = 1`. -/
theorem symmMultipleSum_four_one (n : ℕ) (a : ℕ → R) :
    symmMultipleSum 4 1 n a =
      (1 / 24 : R) * (∑ N ∈ Finset.Icc 1 n, a N) ^ 4 -
        (1 / 4 : R) * (∑ N ∈ Finset.Icc 1 n, a N) ^ 2 * (∑ N ∈ Finset.Icc 1 n, a N ^ 2) +
        (1 / 3 : R) * (∑ N ∈ Finset.Icc 1 n, a N) * (∑ N ∈ Finset.Icc 1 n, a N ^ 3) +
        (1 / 8 : R) * (∑ N ∈ Finset.Icc 1 n, a N ^ 2) ^ 2 -
        (1 / 4 : R) * ∑ N ∈ Finset.Icc 1 n, a N ^ 4 :=
  symmMultipleSum_four 1 n a

end ParticularCases

/-! ### Recurrent-sum reduction theorem -/

/-- Upper-bound expansion for recurrent sums: when `q ≤ n + 1`,
`recurrentSum m q (n + 1) a = ∑ j ∈ Finset.range (m + 1), a (n + 1) ^ (m - j) *
recurrentSum j q n a`. -/
theorem recurrentSum_succ_eq_sum_pow {R : Type*} [CommSemiring R] (m q n : ℕ)
    (hq : q ≤ n + 1) (a : ℕ → R) :
    recurrentSum m q (n + 1) a =
      ∑ j ∈ Finset.range (m + 1), a (n + 1) ^ (m - j) * recurrentSum j q n a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [recurrentSum_succ_right (m := m + 1) (by omega) hq a, Nat.add_sub_cancel, ih,
      Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    rw [add_comm (recurrentSum (m + 1) q n a)]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show m + 1 - j = (m - j) + 1 by omega]; ring

section RecurrentField

variable {R : Type*} [Field R] [CharZero R]

omit [CharZero R] in
private theorem recurrentSum_eq_sum_unsignedWeight_lt {m q n : ℕ} (hn : n < q) (a : ℕ → R) :
    recurrentSum m q n a =
      ∑ p : m.Partition,
        (unsignedWeight p : R) *
          ∏ i ∈ Finset.Icc 1 m, (∑ N ∈ Finset.Icc q n, a N ^ i) ^ p.parts.count i := by
  simp_rw [Finset.Icc_eq_empty_of_lt hn, Finset.sum_empty]
  cases m with
  | zero =>
    rw [recurrentSum_zero, Fintype.sum_unique, Finset.Icc_eq_empty (by omega),
      Finset.prod_empty, mul_one, unsignedWeight_zero, Rat.cast_one]
  | succ m =>
    rw [recurrentSum_eq_zero_of_lt (by omega) hn]; symm
    exact Finset.sum_eq_zero fun p _ ↦ by
      rw [prod_Icc_zero_pow_count_parts (by omega) p, mul_zero]

omit [CharZero R] in
private theorem recurrentSum_self (m q : ℕ) (a : ℕ → R) : recurrentSum m q q a = a q ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [recurrentSum_succ, Finset.Icc_self, Finset.sum_singleton, ih]; ring

private theorem recurrentSum_eq_sum_unsignedWeight_self (m q : ℕ) (a : ℕ → R) :
    recurrentSum m q q a =
      ∑ p : m.Partition,
        (unsignedWeight p : R) *
          ∏ i ∈ Finset.Icc 1 m, (∑ N ∈ Finset.Icc q q, a N ^ i) ^ p.parts.count i := by
  simp_rw [Finset.Icc_self, Finset.sum_singleton, prod_Icc_pow_pow_count_parts, ← Finset.sum_mul]
  have hsum : (∑ p : m.Partition, (unsignedWeight p : R)) = 1 := by
    have h := congrArg (Rat.castHom R) (sum_unsignedWeight m)
    simpa only [map_sum, map_one, Rat.coe_castHom] using h
  rw [hsum, one_mul, recurrentSum_self]

private theorem recurrentSum_eq_sum_unsignedWeight_step {q n : ℕ} (hq : q ≤ n + 1)
    (a : ℕ → R)
    (ih : ∀ m : ℕ, recurrentSum m q n a =
      ∑ p : m.Partition,
        (unsignedWeight p : R) *
          ∏ i ∈ Finset.Icc 1 m, (∑ N ∈ Finset.Icc q n, a N ^ i) ^ p.parts.count i) :
    ∀ m : ℕ, recurrentSum m q (n + 1) a =
      ∑ p : m.Partition,
        (unsignedWeight p : R) *
          ∏ i ∈ Finset.Icc 1 m, (∑ N ∈ Finset.Icc q (n + 1), a N ^ i) ^ p.parts.count i := by
  intro m
  let S : ℕ → R := fun i ↦ ∑ N ∈ Finset.Icc q n, a N ^ i
  simp_rw [fun i ↦ sum_Icc_succ_top hq (fun N ↦ a N ^ i)]
  change recurrentSum m q (n + 1) a = ∑ p : m.Partition, (unsignedWeight p : R) *
    ∏ i ∈ Finset.Icc 1 m, (S i + a (n + 1) ^ i) ^ p.parts.count i
  rw [sum_weight_prod_add_pow (fun p ↦ (unsignedWeight p : R)) S (a (n + 1)),
    recurrentSum_succ_eq_sum_pow m q n hq a]
  symm; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [ih r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [sum_unsignedWeight_mul_choose_cast hrle q', prod_Icc_pow_count_parts_of_le hrle q' S]; ring

/-- Reduction formula for recurrent sums in terms of `unsignedWeight`: expresses
`recurrentSum m q n a` as
$\sum_{p \vdash m} \mathrm{unsignedWeight}(p) \prod_{i=1}^{m}
\bigl(\sum_{N=q}^{n} a_N^i\bigr)^{c_i(p)}$. -/
theorem recurrentSum_eq_sum_unsignedWeight (m q n : ℕ) (a : ℕ → R) :
    recurrentSum m q n a =
      ∑ p : m.Partition,
        (unsignedWeight p : R) *
          ∏ i ∈ Finset.Icc 1 m, (∑ N ∈ Finset.Icc q n, a N ^ i) ^ p.parts.count i := by
  by_cases hqn : n < q
  · exact recurrentSum_eq_sum_unsignedWeight_lt hqn a
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hqn)
    clear hqn; induction t generalizing m with
    | zero => rw [Nat.add_zero]; exact recurrentSum_eq_sum_unsignedWeight_self m q a
    | succ t ih =>
      rw [← Nat.add_assoc]; exact recurrentSum_eq_sum_unsignedWeight_step (by omega) a ih m

/-- Reduction theorem for recurrent sums: over any field of characteristic zero,
$\sum_{N_m=q}^{n} \cdots \sum_{N_1=q}^{N_2} a_{N_m}\cdots a_{N_1}$ equals
$\sum_{p \vdash m} \prod_{i=1}^{m} \frac{1}{c_i(p)!}
\left(\frac{1}{i}\sum_{N=q}^{n} a_N^i\right)^{c_i(p)}$. -/
theorem recurrentSum_eq_sum_partitions (m q n : ℕ) (a : ℕ → R) :
    recurrentSum m q n a =
      ∑ p : m.Partition,
        ∏ i ∈ Finset.Icc 1 m,
          ((1 : R) / ((p.parts.count i)! : R)) *
            ((∑ N ∈ Finset.Icc q n, a N ^ i) / (i : R)) ^ p.parts.count i := by
  rw [recurrentSum_eq_sum_unsignedWeight]
  exact Finset.sum_congr rfl fun p _ ↦
    unsignedWeight_mul_prod_pow_cast p (fun i ↦ ∑ N ∈ Finset.Icc q n, a N ^ i)

/-- Constant-$1$ evaluation of recurrent sums starting at `1`:
$\sum_{N_m=1}^{n} \cdots \sum_{N_1=1}^{N_2} 1 = \binom{n + m - 1}{m}$ over any field of
characteristic zero. -/
theorem recurrentSum_one_const_one_eq_choose (m n : ℕ) :
    recurrentSum m 1 n (fun _ ↦ (1 : R)) = ((n + m - 1).choose m : R) := by
  rw [recurrentSum_eq_sum_unsignedWeight]
  have hsum : ∀ i, (∑ N ∈ Finset.Icc 1 n, (1 : R) ^ i) = (n : R) :=
    fun i ↦ by simp [Finset.sum_const, Nat.card_Icc]
  simp_rw [hsum, Finset.prod_pow_eq_pow_sum, sum_Icc_self_count_parts]
  have h := congrArg (Rat.castHom R) (sum_unsignedWeight_mul_natCast_pow m n)
  simpa only [map_sum, map_mul, map_pow, map_natCast, Rat.coe_castHom] using h

end RecurrentField

/-! ### Concrete non-vacuity witness over the rationals -/

/-- Concrete joint evaluation witness on $\mathbb{Q}$ for $a_k = k$ at $m = 3$, $q = 1$, $n = 4$,
verifying that $\hat{P}_{3,1,4} = 50$ and the recurrent sum of order $3$ equals $350$, matching
both partition-sum reduction theorems and the explicit degree-three polynomial formula. -/
theorem reduction_rat_witness :
    let a : ℕ → ℚ := fun k ↦ (k : ℚ)
    symmMultipleSum 3 1 4 a = 50 ∧
      (-1 : ℚ) ^ 3 * ∑ p : (3 : ℕ).Partition,
        ∏ i ∈ Finset.Icc 1 3,
          ((-1 : ℚ) ^ p.parts.count i / ((p.parts.count i)! : ℚ)) *
            ((∑ N ∈ Finset.Icc 1 4, a N ^ i) / (i : ℚ)) ^ p.parts.count i = 50 ∧
      recurrentSum 3 1 4 a = 350 ∧
      ∑ p : (3 : ℕ).Partition,
        ∏ i ∈ Finset.Icc 1 3,
          ((1 : ℚ) / ((p.parts.count i)! : ℚ)) *
            ((∑ N ∈ Finset.Icc 1 4, a N ^ i) / (i : ℚ)) ^ p.parts.count i = 350 := by
  intro a
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  have hsymm : symmMultipleSum 3 1 4 a = 50 := by
    rw [symmMultipleSum_three_one, hIcc]; simp [a]; norm_num
  have hrec : recurrentSum 3 1 4 a = 350 := by
    simp only [recurrentSum_succ, recurrentSum_zero, mul_one,
      sum_Icc_succ_top (a := 1) (b := 3) (by omega),
      sum_Icc_succ_top (a := 1) (b := 2) (by omega),
      sum_Icc_succ_top (a := 1) (b := 1) (by omega),
      Finset.Icc_self, Finset.sum_singleton, a]
    norm_num
  refine ⟨hsymm, ?_, hrec, ?_⟩
  · rw [← symmMultipleSum_eq_sum_partitions, hsymm]
  · rw [← recurrentSum_eq_sum_partitions, hrec]

end Papers.arxiv_2102_00821

end
