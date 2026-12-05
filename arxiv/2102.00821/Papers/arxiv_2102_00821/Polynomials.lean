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

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.Polynomial.Vieta
public import Papers.arxiv_2102_00821.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2102_00821.Partitions
import Papers.arxiv_2102_00821.Reduction

/-!
# Applications of Symmetric Multiple Sums to Polynomials

This module formalizes all polynomial applications and generalized binomial identities from
Section 4 (Sections 4.1–4.3, excluding the MZV corollaries) of Roudy El Haddad, *Multiple Sums
and Partition Identities* (`arXiv:2102.00821v1`), all proved unconditionally under standard Lean
axioms.

We establish the Viète root-coefficient bridge connecting `symmMultipleSum`, elementary symmetric
polynomials `Multiset.esymm`, and a sequence `polyRootSeq P` indexing the roots of a split
polynomial `P`. This yields the partition-sum expression for normalized polynomial coefficients,
its particular cases `m = 0, 1, 2, 3, 4, n`, the derivative root-power relation linking `f` and
`derivative^[k] f` (including the invariance of average roots and a disproof of the source setup's
omitted falling-factorial factor), and the generalized binomial and factorial identities.

## Main declarations

- **Viète and root-sequence bridge**: `symmMultipleSum_eq_esymm_Icc`, `prod_X_sub_C_Icc_coeff`,
  `prod_X_add_C_Icc_coeff`, `polyRootSeq`, `polyRootSeq_def`, `polyRootSeq_zero`,
  `polyRootSeq_eq_zero_of_natDegree_lt`, `map_Icc_polyRootSeq_eq_roots`,
  `prod_Icc_X_sub_C_polyRootSeq`, `sum_Icc_polyRootSeq_pow`, `prod_Icc_polyRootSeq`,
  `symmMultipleSum_polyRootSeq_eq_esymm`.
- **Coefficient–root formulas**: `coeff_div_leadingCoeff_eq_symmMultipleSum`,
  `coeff_sub_div_leadingCoeff_eq_symmMultipleSum`,
  `coeff_sub_div_leadingCoeff_eq_sum_partitions`, `coeff_natDegree_div_leadingCoeff`,
  `coeff_sub_one_div_leadingCoeff`, `coeff_sub_two_div_leadingCoeff`,
  `coeff_sub_three_div_leadingCoeff`, `coeff_sub_four_div_leadingCoeff`,
  `coeff_zero_div_leadingCoeff_eq_prod`.
- **Higher-derivative root relations & setup disproof**:
  `section_4_2_setup_factorization_disproof`, `natDegree_iterate_derivative_eq`,
  `iterate_derivative_ne_zero`, `leadingCoeff_iterate_derivative`,
  `iterate_derivative_eq_descFactorial_mul_prod_roots`, `coeff_iterate_derivative_ratio`,
  `factorial_div_mul_sum_partitions_polyRootSeq_eq_iterate_derivative`,
  `sum_polyRootSeq_div_natDegree_eq_iterate_derivative`,
  `roots_sum_div_natDegree_eq_iterate_derivative`.
- **Generalized binomial identities & witness**: `general_sum_of_multiple_sums`,
  `general_sum_of_multiple_sums_partitions`, `alternating_sum_of_multiple_sums`,
  `alternating_sum_of_multiple_sums_partitions`, `sum_of_multiple_sums`,
  `generalized_binomial_theorem`, `generalized_binomial_theorem_partitions`,
  `prod_Icc_natCast_add_one_eq_factorial`, `sum_of_multiple_sums_nat`,
  `polynomials_rat_witness`.

## Source correspondence

Source file: `Multiple_Sums_Arxiv.tex` (`arXiv:2102.00821v1`),
Section 4 (``, `lines 992–1163, 1193–1198`):

- Section 4.1 (`lines 995–1067`): Viète formulas (`lines 1008, 1012`) as
  `coeff_div_leadingCoeff_eq_symmMultipleSum` and `coeff_sub_div_leadingCoeff_eq_symmMultipleSum`;
  Theorem 4.1 (``, `lines 1016–1021`) as
  `coeff_sub_div_leadingCoeff_eq_sum_partitions`; particular cases `m = 0, 1, 2, 3, 4, n`
  (`lines 1030–1067`).
- Section 4.2 (`lines 1068–1108`): Theorem (`lines 1070–1082`) as
  `factorial_div_mul_sum_partitions_polyRootSeq_eq_iterate_derivative`, proof coefficient ratio
  (`lines 1086–1088`) as `coeff_iterate_derivative_ratio`, Corollary 4.1
  (``, `lines 1094–1108`) as
  `sum_polyRootSeq_div_natDegree_eq_iterate_derivative` and
  `roots_sum_div_natDegree_eq_iterate_derivative`.
- Section 4.3 (`lines 1109–1163, 1193–1198`): Theorem ``
  (`lines 1111–1120`), Corollary `` (`lines 1130–1139`),
  Corollary `` (`lines 1140–1145`), Theorem ``
  (`lines 1146–1155`), and Corollary `` (`lines 1193–1198`).

## Formalization Notes

- Section 4.2 (`lines 1075, 1099`): The setup writes $f^{(k)}(x) = a_n \prod_{i=1}^{n-k}
  (x - r_{(k);i})$, omitting the factor $\frac{n!}{(n-k)!}$ on $a_n$. Formalized by the disproof
  `section_4_2_setup_factorization_disproof` (witnessed by $f(X) = X^2, k = 1$) alongside the
  corrected factorization `iterate_derivative_eq_descFactorial_mul_prod_roots`. The proof
  (`lines 1086–1088`) and conclusions of the Section 4.2 theorem and Corollary 4.1 are unaffected.
-/

public section

namespace Papers.arxiv_2102_00821

open scoped Finset Nat Polynomial
open Polynomial

/-! ### Viète and polynomial root bridge -/

/-- Over any commutative semiring, the symmetric multiple sum `symmMultipleSum m 1 n r` equals
the elementary symmetric polynomial `((Finset.Icc 1 n).val.map r).esymm m`. -/
theorem symmMultipleSum_eq_esymm_Icc {R : Type*} [CommSemiring R] (m n : ℕ) (r : ℕ → R) :
    symmMultipleSum m 1 n r = ((Finset.Icc 1 n).val.map r).esymm m := by
  rw [symmMultipleSum_eq_sum_strictMono, Finset.esymm_map_val]
  refine Finset.sum_bij
    (fun N _ ↦ Finset.univ.image N.1)
    (fun N _ ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.image_subset_iff.mpr fun i _ ↦ Finset.mem_Icc.mpr (N.2.2 i),
        by rw [Finset.card_image_of_injective _ N.2.1.injective, Finset.card_fin]⟩)
    (fun N₁ _ N₂ _ heq ↦ by
      have hcard : (Finset.univ.image N₁.1).card = m := by
        rw [Finset.card_image_of_injective _ N₁.2.1.injective, Finset.card_fin]
      have h1 : N₁.1 = (Finset.univ.image N₁.1).orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique hcard
          (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) N₁.2.1
      have h2 : N₂.1 = (Finset.univ.image N₁.1).orderEmbOfFin hcard :=
        Finset.orderEmbOfFin_unique hcard
          (fun i ↦ heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) N₂.2.1
      exact Subtype.ext (h1.trans h2.symm))
    (fun t ht ↦ by
      obtain ⟨ht_sub, ht_card⟩ := Finset.mem_powersetCard.mp ht
      let f := t.orderEmbOfFin ht_card
      refine ⟨⟨f, f.strictMono, fun i ↦
        Finset.mem_Icc.mp (ht_sub (Finset.orderEmbOfFin_mem t ht_card i))⟩,
        Finset.mem_univ _, Finset.image_orderEmbOfFin_univ t ht_card⟩)
    (fun N _ ↦ by
      rw [Finset.prod_image (fun x _ y _ hxy ↦ N.2.1.injective hxy)])

/-- Coefficient of $X^{n - m}$ in $\prod_{i=1}^n (X - r_i)$ over any commutative ring, expressed
via `symmMultipleSum`. -/
theorem prod_X_sub_C_Icc_coeff {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≤ n) (r : ℕ → R) :
    (∏ i ∈ Finset.Icc 1 n, (X - C (r i))).coeff (n - m) =
      (-1 : R) ^ m * symmMultipleSum m 1 n r := by
  let s : Multiset R := (Finset.Icc 1 n).val.map r
  have hcard : s.card = n := by
    simp [s, Nat.card_Icc]
  have hprod : (s.map fun t ↦ X - C t).prod = ∏ i ∈ Finset.Icc 1 n, (X - C (r i)) := by
    rw [Finset.prod_eq_multiset_prod]
    simp only [s, Multiset.map_map, Function.comp_def]
  rw [← hprod, Multiset.prod_X_sub_C_coeff s (by rw [hcard]; omega), hcard,
    show n - (n - m) = m by omega, symmMultipleSum_eq_esymm_Icc]

/-- Coefficient of $X^{n - m}$ in $\prod_{i=1}^n (X + r_i)$ over any commutative semiring,
expressed via `symmMultipleSum`. -/
theorem prod_X_add_C_Icc_coeff {R : Type*} [CommSemiring R] {m n : ℕ} (hm : m ≤ n) (r : ℕ → R) :
    (∏ i ∈ Finset.Icc 1 n, (X + C (r i))).coeff (n - m) = symmMultipleSum m 1 n r := by
  have hcard : (Finset.Icc 1 n).val.card = n := by simp [Nat.card_Icc]
  have hprod :
      ((Finset.Icc 1 n).val.map fun i ↦ X + C (r i)).prod =
        ∏ i ∈ Finset.Icc 1 n, (X + C (r i)) :=
    (Finset.prod_eq_multiset_prod _ _).symm
  rw [← hprod, Multiset.prod_X_add_C_coeff' (Finset.Icc 1 n).val r (by rw [hcard]; omega),
    hcard, show n - (n - m) = m by omega, symmMultipleSum_eq_esymm_Icc]

/-- Sequence indexing the roots of a polynomial `P : F[X]` on `1 ≤ k ≤ P.roots.toList.length`
(and `0` outside), matching $r_1, \dots, r_n$ when `P` splits. -/
noncomputable def polyRootSeq {F : Type*} [Field F] (P : F[X]) (k : ℕ) : F :=
  if h : 1 ≤ k ∧ k ≤ P.roots.toList.length then P.roots.toList[k - 1]'(by omega) else 0

/-- Definitional unfolding of `polyRootSeq`. -/
theorem polyRootSeq_def {F : Type*} [Field F] (P : F[X]) (k : ℕ) :
    polyRootSeq P k =
      if h : 1 ≤ k ∧ k ≤ P.roots.toList.length then P.roots.toList[k - 1]'(by omega) else 0 := by
  rfl

/-- `polyRootSeq` vanishes at index `0`. -/
@[simp]
theorem polyRootSeq_zero {F : Type*} [Field F] (P : F[X]) : polyRootSeq P 0 = 0 := by
  simp [polyRootSeq_def]

/-- `polyRootSeq` vanishes above `P.natDegree`. -/
theorem polyRootSeq_eq_zero_of_natDegree_lt {F : Type*} [Field F] {P : F[X]} {k : ℕ}
    (hk : P.natDegree < k) : polyRootSeq P k = 0 := by
  rw [polyRootSeq_def]
  split_ifs with h
  · exfalso
    have hle := h.2
    rw [Multiset.length_toList] at hle
    by_cases hP : P = 0
    · subst hP; simp at hle; omega
    · exact absurd (hle.trans (Polynomial.card_roots' P)) (not_le_of_gt hk)
  · rfl

private lemma map_Icc_getElem_eq_take {α : Type*} (d : α) (l : List α) {m : ℕ}
    (hm : m ≤ l.length) :
    (Finset.Icc 1 m).val.map
        (fun k ↦ if h : 1 ≤ k ∧ k ≤ l.length then l[k - 1]'(by omega) else d) =
      ((l.take m : List α) : Multiset α) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    have hval :
        (if h : 1 ≤ m + 1 ∧ m + 1 ≤ l.length then l[m + 1 - 1]'(by omega) else d) =
          l[m]'(by omega) := by
      split_ifs with h
      · simp
      · omega
    rw [hIcc, Finset.insert_val_of_notMem hnot, Multiset.map_cons, ih (by omega), hval,
      List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    exact Multiset.coe_eq_coe.mpr (List.perm_append_singleton _ _).symm

/-- Mapping `polyRootSeq P` over `Finset.Icc 1 P.natDegree` recovers the multiset `P.roots`
whenever `P` splits. -/
theorem map_Icc_polyRootSeq_eq_roots {F : Type*} [Field F] {P : F[X]} (hsplit : P.Splits) :
    (Finset.Icc 1 P.natDegree).val.map (polyRootSeq P) = P.roots := by
  have hlen : P.roots.toList.length = P.natDegree := by
    rw [Multiset.length_toList, hsplit.natDegree_eq_card_roots]
  have hfun : (polyRootSeq P) =
      fun k ↦ if h : 1 ≤ k ∧ k ≤ P.roots.toList.length then P.roots.toList[k - 1]'(by omega)
        else 0 :=
    funext (polyRootSeq_def P)
  rw [hfun, map_Icc_getElem_eq_take 0 P.roots.toList (le_of_eq hlen.symm), ← hlen,
    List.take_length, Multiset.coe_toList]

/-- Product of linear factors `(X - C (polyRootSeq P i))` over `1 ≤ i ≤ P.natDegree` equals
`(P.roots.map (X - C ·)).prod` when `P` splits. -/
theorem prod_Icc_X_sub_C_polyRootSeq {F : Type*} [Field F] {P : F[X]} (hsplit : P.Splits) :
    ∏ i ∈ Finset.Icc 1 P.natDegree, (X - C (polyRootSeq P i)) =
      (P.roots.map (X - C ·)).prod := by
  rw [Finset.prod_eq_multiset_prod, ← map_Icc_polyRootSeq_eq_roots hsplit, Multiset.map_map]
  rfl

/-- Sum of $i$-th powers of `polyRootSeq P` over `1 ≤ N ≤ P.natDegree` equals
`(P.roots.map (· ^ i)).sum` when `P` splits. -/
theorem sum_Icc_polyRootSeq_pow {F : Type*} [Field F] {P : F[X]} (hsplit : P.Splits) (i : ℕ) :
    ∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N ^ i = (P.roots.map (· ^ i)).sum := by
  rw [Finset.sum_eq_multiset_sum, ← map_Icc_polyRootSeq_eq_roots hsplit, Multiset.map_map]
  rfl

/-- Product of `polyRootSeq P` over `1 ≤ i ≤ P.natDegree` equals `P.roots.prod` when `P`
splits. -/
theorem prod_Icc_polyRootSeq {F : Type*} [Field F] {P : F[X]} (hsplit : P.Splits) :
    ∏ i ∈ Finset.Icc 1 P.natDegree, polyRootSeq P i = P.roots.prod := by
  rw [Finset.prod_eq_multiset_prod, map_Icc_polyRootSeq_eq_roots hsplit]

/-- Symmetric multiple sum of `polyRootSeq P` of order `m` equals `P.roots.esymm m` when `P`
splits. -/
theorem symmMultipleSum_polyRootSeq_eq_esymm {F : Type*} [Field F] {P : F[X]}
    (hsplit : P.Splits) (m : ℕ) :
    symmMultipleSum m 1 P.natDegree (polyRootSeq P) = P.roots.esymm m := by
  rw [symmMultipleSum_eq_esymm_Icc, map_Icc_polyRootSeq_eq_roots hsplit]

/-! ### Relation between the roots and coefficients of a polynomial -/

/-- Viète's formula for the normalized coefficient `P.coeff m / P.leadingCoeff` of a nonzero
split polynomial `P : F[X]` (`m ≤ P.natDegree`) in terms of `symmMultipleSum`. -/
theorem coeff_div_leadingCoeff_eq_symmMultipleSum {F : Type*} [Field F] {P : F[X]}
    (hP : P ≠ 0) (hsplit : P.Splits) {m : ℕ} (hm : m ≤ P.natDegree) :
    P.coeff m / P.leadingCoeff =
      (-1 : F) ^ (P.natDegree - m) *
        symmMultipleSum (P.natDegree - m) 1 P.natDegree (polyRootSeq P) := by
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  rw [Polynomial.coeff_eq_esymm_roots_of_splits hsplit hm,
    ← symmMultipleSum_polyRootSeq_eq_esymm hsplit, mul_assoc, mul_div_cancel_left₀ _ hlc]

/-- Complement-indexed Viète formula for `P.coeff (P.natDegree - m) / P.leadingCoeff` of a
nonzero split polynomial `P : F[X]` (`m ≤ P.natDegree`). -/
theorem coeff_sub_div_leadingCoeff_eq_symmMultipleSum {F : Type*} [Field F] {P : F[X]}
    (hP : P ≠ 0) (hsplit : P.Splits) {m : ℕ} (hm : m ≤ P.natDegree) :
    P.coeff (P.natDegree - m) / P.leadingCoeff =
      (-1 : F) ^ m * symmMultipleSum m 1 P.natDegree (polyRootSeq P) := by
  have h := coeff_div_leadingCoeff_eq_symmMultipleSum hP hsplit (Nat.sub_le P.natDegree m)
  rwa [Nat.sub_sub_self hm] at h

/-- Normalized coefficient formula expressing `P.coeff (P.natDegree - m) / P.leadingCoeff` over
a characteristic-zero field as a sum over partitions of `m` of products of root power sums. -/
theorem coeff_sub_div_leadingCoeff_eq_sum_partitions {F : Type*} [Field F] [CharZero F]
    {P : F[X]} (hP : P ≠ 0) (hsplit : P.Splits) {m : ℕ} (hm : m ≤ P.natDegree) :
    P.coeff (P.natDegree - m) / P.leadingCoeff =
      ∑ p : m.Partition, ∏ i ∈ Finset.Icc 1 m,
        ((-1 : F) ^ p.parts.count i / ((p.parts.count i)! : F)) *
          ((∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N ^ i) / (i : F)) ^
            p.parts.count i := by
  rw [coeff_sub_div_leadingCoeff_eq_symmMultipleSum hP hsplit hm,
    symmMultipleSum_one_eq_sum_partitions, ← mul_assoc, ← mul_pow]
  simp

/-- Degree-zero case (`m = 0`) of the normalized coefficient formula. -/
theorem coeff_natDegree_div_leadingCoeff {F : Type*} [Field F] {P : F[X]} (hP : P ≠ 0) :
    P.coeff (P.natDegree - 0) / P.leadingCoeff = 1 := by
  rw [Nat.sub_zero, Polynomial.coeff_natDegree, div_self (Polynomial.leadingCoeff_ne_zero.mpr hP)]

/-- Linear-shift case (`m = 1`) relating `P.coeff (P.natDegree - 1) / P.leadingCoeff` to the
negative sum of the roots. -/
theorem coeff_sub_one_div_leadingCoeff {F : Type*} [Field F] {P : F[X]}
    (hP : P ≠ 0) (hsplit : P.Splits) (hdeg : 1 ≤ P.natDegree) :
    P.coeff (P.natDegree - 1) / P.leadingCoeff =
      - ∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N := by
  rw [coeff_sub_div_leadingCoeff_eq_symmMultipleSum hP hsplit hdeg,
    symmMultipleSum_one_one, pow_one, neg_one_mul]

/-- Order-two case (`m = 2`) expressing `P.coeff (P.natDegree - 2) / P.leadingCoeff` via linear
and quadratic root power sums. -/
theorem coeff_sub_two_div_leadingCoeff {F : Type*} [Field F] [CharZero F] {P : F[X]}
    (hP : P ≠ 0) (hsplit : P.Splits) (hdeg : 2 ≤ P.natDegree) :
    P.coeff (P.natDegree - 2) / P.leadingCoeff =
      (1 / 2 : F) * (∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N) ^ 2 -
        (1 / 2 : F) * ∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N ^ 2 := by
  rw [coeff_sub_div_leadingCoeff_eq_symmMultipleSum hP hsplit hdeg,
    symmMultipleSum_two_one, show (-1 : F) ^ 2 = 1 by norm_num, one_mul]

/-- Order-three case (`m = 3`) expressing `P.coeff (P.natDegree - 3) / P.leadingCoeff` via root
power sums up to degree `3`. -/
theorem coeff_sub_three_div_leadingCoeff {F : Type*} [Field F] [CharZero F] {P : F[X]}
    (hP : P ≠ 0) (hsplit : P.Splits) (hdeg : 3 ≤ P.natDegree) :
    P.coeff (P.natDegree - 3) / P.leadingCoeff =
      -(1 / 6 : F) * (∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N) ^ 3 +
        (1 / 2 : F) * (∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N) *
          (∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N ^ 2) -
        (1 / 3 : F) * ∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N ^ 3 := by
  rw [coeff_sub_div_leadingCoeff_eq_symmMultipleSum hP hsplit hdeg,
    symmMultipleSum_three_one, show (-1 : F) ^ 3 = -1 by norm_num]
  ring

/-- Order-four case (`m = 4`) expressing `P.coeff (P.natDegree - 4) / P.leadingCoeff` via root
power sums up to degree `4`. -/
theorem coeff_sub_four_div_leadingCoeff {F : Type*} [Field F] [CharZero F] {P : F[X]}
    (hP : P ≠ 0) (hsplit : P.Splits) (hdeg : 4 ≤ P.natDegree) :
    P.coeff (P.natDegree - 4) / P.leadingCoeff =
      (1 / 24 : F) * (∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N) ^ 4 -
        (1 / 4 : F) * (∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N) ^ 2 *
          (∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N ^ 2) +
        (1 / 3 : F) * (∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N) *
          (∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N ^ 3) +
        (1 / 8 : F) * (∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N ^ 2) ^ 2 -
        (1 / 4 : F) * ∑ N ∈ Finset.Icc 1 P.natDegree, polyRootSeq P N ^ 4 := by
  rw [coeff_sub_div_leadingCoeff_eq_symmMultipleSum hP hsplit hdeg,
    symmMultipleSum_four_one, show (-1 : F) ^ 4 = 1 by norm_num, one_mul]

/-- Constant-term case (`m = P.natDegree`) relating `P.coeff 0 / P.leadingCoeff` to the product
of all roots. -/
theorem coeff_zero_div_leadingCoeff_eq_prod {F : Type*} [Field F] {P : F[X]}
    (hP : P ≠ 0) (hsplit : P.Splits) :
    P.coeff 0 / P.leadingCoeff =
      (-1 : F) ^ P.natDegree * ∏ i ∈ Finset.Icc 1 P.natDegree, polyRootSeq P i := by
  have h := coeff_div_leadingCoeff_eq_symmMultipleSum hP hsplit (Nat.zero_le P.natDegree)
  rw [Nat.sub_zero] at h
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · simp [h, h0]
  · rw [h]
    have hpos1 : 1 ≤ P.natDegree := hpos
    have hprod := symmMultipleSum_sub_add_one_eq_prod (R := F) hpos1 (polyRootSeq P)
    rw [show P.natDegree - 1 + 1 = P.natDegree by omega] at hprod
    rw [hprod]

/-! ### Relation between the roots of a polynomial and its derivatives -/

/-- Disproof of the naive derivative factorization omitting the falling-factorial factor
$\frac{n!}{(n-k)!}$ on the leading coefficient of $f$, witnessed over $\mathbb{Q}[X]$ by
$f = X^2$ and $k = 1$. -/
theorem section_4_2_setup_factorization_disproof :
    ¬ ∀ (f : ℚ[X]) (k : ℕ), f ≠ 0 → k ≤ f.natDegree →
      (Polynomial.derivative^[k] f).Splits →
        Polynomial.derivative^[k] f =
          Polynomial.C f.leadingCoeff *
            ((Polynomial.derivative^[k] f).roots.map (Polynomial.X - Polynomial.C ·)).prod := by
  intro h
  have hspec := h (Polynomial.X ^ 2) 1
    (pow_ne_zero 2 Polynomial.X_ne_zero)
    (by simp)
    (Polynomial.Splits.of_natDegree_le_one (by
      have hle := Polynomial.natDegree_derivative_le (Polynomial.X ^ 2 : ℚ[X])
      simp only [Function.iterate_one, Polynomial.natDegree_X_pow] at hle ⊢
      omega))
  have hderiv : Polynomial.derivative^[1] (Polynomial.X ^ 2 : ℚ[X]) =
      Polynomial.C 2 * Polynomial.X := by
    simp [Polynomial.C_ofNat]
    norm_num
  have hroots : (Polynomial.derivative^[1] (Polynomial.X ^ 2 : ℚ[X])).roots = {0} := by
    rw [hderiv, Polynomial.roots_C_mul _ (by norm_num), Polynomial.roots_X]
  have hlc : (Polynomial.X ^ 2 : ℚ[X]).leadingCoeff = 1 := Polynomial.leadingCoeff_X_pow 2
  rw [hroots, hderiv, hlc] at hspec
  have hcoeff := congrArg (fun p : ℚ[X] ↦ p.coeff 1) hspec
  simp [Polynomial.C_ofNat] at hcoeff

/-- Over a field of characteristic zero, differentiating a nonzero polynomial `f`
`k ≤ f.natDegree` times yields a nonzero polynomial. -/
theorem iterate_derivative_ne_zero {F : Type*} [Field F] [CharZero F] {f : F[X]}
    (hf0 : f ≠ 0) {k : ℕ} (hk : k ≤ f.natDegree) :
    Polynomial.derivative^[k] f ≠ 0 := by
  intro hzero
  have hc := congrArg (fun p : F[X] ↦ p.coeff (f.natDegree - k)) hzero
  rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hk, Polynomial.coeff_zero,
    nsmul_eq_mul, ← Polynomial.leadingCoeff] at hc
  have hdesc : (f.natDegree.descFactorial k : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  exact mul_ne_zero hdesc (Polynomial.leadingCoeff_ne_zero.mpr hf0) hc

/-- Over a field of characteristic zero, `(derivative^[k] f).natDegree = f.natDegree - k` when
`k ≤ f.natDegree` (and `f ≠ 0`). -/
theorem natDegree_iterate_derivative_eq {F : Type*} [Field F] [CharZero F] {f : F[X]}
    (hf0 : f ≠ 0) {k : ℕ} (hk : k ≤ f.natDegree) :
    (Polynomial.derivative^[k] f).natDegree = f.natDegree - k := by
  refine le_antisymm (Polynomial.natDegree_iterate_derivative f k) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hk, nsmul_eq_mul,
    ← Polynomial.leadingCoeff]
  have hdesc : (f.natDegree.descFactorial k : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk).ne'
  exact mul_ne_zero hdesc (Polynomial.leadingCoeff_ne_zero.mpr hf0)

/-- Leading coefficient of `derivative^[k] f` when `k ≤ f.natDegree` over a characteristic-zero
field: equals `(f.natDegree.descFactorial k : F) * f.leadingCoeff`. -/
theorem leadingCoeff_iterate_derivative {F : Type*} [Field F] [CharZero F] {f : F[X]}
    {k : ℕ} (hk : k ≤ f.natDegree) :
    (Polynomial.derivative^[k] f).leadingCoeff =
      (f.natDegree.descFactorial k : F) * f.leadingCoeff := by
  by_cases hf0 : f = 0
  · subst hf0
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by simpa using hk)
    subst hk0
    simp
  · rw [Polynomial.leadingCoeff, natDegree_iterate_derivative_eq hf0 hk,
      Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hk, nsmul_eq_mul,
      Polynomial.leadingCoeff]

/-- Corrected split-root factorization of `derivative^[k] f`: its leading factor is
`(f.natDegree.descFactorial k : F) * f.leadingCoeff`. -/
theorem iterate_derivative_eq_descFactorial_mul_prod_roots {F : Type*} [Field F] [CharZero F]
    {f : F[X]} {k : ℕ} (hk : k ≤ f.natDegree) (hfks : (Polynomial.derivative^[k] f).Splits) :
    Polynomial.derivative^[k] f =
      Polynomial.C ((f.natDegree.descFactorial k : F) * f.leadingCoeff) *
        ((Polynomial.derivative^[k] f).roots.map (Polynomial.X - Polynomial.C ·)).prod := by
  conv_lhs => rw [hfks.eq_prod_roots]
  rw [leadingCoeff_iterate_derivative hk]

private lemma descFactorial_cast_eq_div {F : Type*} [Field F] [CharZero F] {n k : ℕ}
    (hk : k ≤ n) :
    (n.descFactorial k : F) = (n ! : F) / ((n - k)! : F) := by
  have hdvd : (n - k)! ∣ n ! := Nat.factorial_dvd_factorial (Nat.sub_le n k)
  have hnat : n.descFactorial k * (n - k)! = n ! := by
    rw [Nat.descFactorial_eq_div hk, Nat.div_mul_cancel hdvd]
  have hcast := congrArg (Nat.cast (R := F)) hnat
  rw [Nat.cast_mul] at hcast
  have hne : ((n - k)! : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact eq_div_of_mul_eq hne hcast

/-- Normalized coefficient ratio of the `k`-th derivative of a nonzero polynomial over a
characteristic-zero field when `m + k ≤ f.natDegree`. -/
theorem coeff_iterate_derivative_ratio {F : Type*} [Field F] [CharZero F] {f : F[X]}
    (hf0 : f ≠ 0) {m k : ℕ} (hmk : m + k ≤ f.natDegree) :
    (Polynomial.derivative^[k] f).coeff (f.natDegree - k - m) /
        (Polynomial.derivative^[k] f).leadingCoeff =
      (((f.natDegree - m)! : F) / (f.natDegree ! : F)) /
          (((f.natDegree - m - k)! : F) / ((f.natDegree - k)! : F)) *
        (f.coeff (f.natDegree - m) / f.leadingCoeff) := by
  have hk : k ≤ f.natDegree := by omega
  have hk_m : k ≤ f.natDegree - m := by omega
  rw [Polynomial.coeff_iterate_derivative,
    show f.natDegree - k - m + k = f.natDegree - m by omega,
    nsmul_eq_mul, leadingCoeff_iterate_derivative hk, descFactorial_cast_eq_div hk,
    descFactorial_cast_eq_div hk_m]
  have h1 : ((f.natDegree ! : F)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (((f.natDegree - k)! : F)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (((f.natDegree - m)! : F)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (((f.natDegree - m - k)! : F)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  field_simp

/-- Partition-sum relation linking the roots of `f` and the roots of its `k`-th derivative
`derivative^[k] f` whenever both split and `m + k ≤ f.natDegree`. -/
theorem factorial_div_mul_sum_partitions_polyRootSeq_eq_iterate_derivative {F : Type*}
    [Field F] [CharZero F] {f : F[X]} (hf0 : f ≠ 0) (hfs : f.Splits) {m k : ℕ}
    (hfks : (Polynomial.derivative^[k] f).Splits) (hmk : m + k ≤ f.natDegree) :
    ((f.natDegree - m)! : F) / (f.natDegree ! : F) *
        ∑ p : m.Partition, ∏ i ∈ Finset.Icc 1 m,
          ((-1 : F) ^ p.parts.count i / ((p.parts.count i)! : F)) *
            ((∑ N ∈ Finset.Icc 1 f.natDegree, polyRootSeq f N ^ i) / (i : F)) ^ p.parts.count i =
      ((f.natDegree - m - k)! : F) / ((f.natDegree - k)! : F) *
        ∑ p : m.Partition, ∏ i ∈ Finset.Icc 1 m,
          ((-1 : F) ^ p.parts.count i / ((p.parts.count i)! : F)) *
            ((∑ N ∈ Finset.Icc 1 (f.natDegree - k),
                polyRootSeq (Polynomial.derivative^[k] f) N ^ i) / (i : F)) ^
              p.parts.count i := by
  have hk : k ≤ f.natDegree := by omega
  have hfk0 : Polynomial.derivative^[k] f ≠ 0 := iterate_derivative_ne_zero hf0 hk
  have hdeg : (Polynomial.derivative^[k] f).natDegree = f.natDegree - k :=
    natDegree_iterate_derivative_eq hf0 hk
  rw [← coeff_sub_div_leadingCoeff_eq_sum_partitions hf0 hfs (by omega)]
  have hfk_part := coeff_sub_div_leadingCoeff_eq_sum_partitions hfk0 hfks (m := m) (by omega)
  rw [hdeg] at hfk_part
  rw [← hfk_part, coeff_iterate_derivative_ratio hf0 hmk]
  have h1 : (((f.natDegree - m - k)! : F)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (((f.natDegree - k)! : F)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Invariance of the average root of a split polynomial under `k`-fold differentiation (`k <
f.natDegree`). -/
theorem sum_polyRootSeq_div_natDegree_eq_iterate_derivative {F : Type*} [Field F] [CharZero F]
    {f : F[X]} (hf0 : f ≠ 0) (hfs : f.Splits) {k : ℕ}
    (hfks : (Polynomial.derivative^[k] f).Splits) (hk : k < f.natDegree) :
    (∑ N ∈ Finset.Icc 1 f.natDegree, polyRootSeq f N) / (f.natDegree : F) =
      (∑ N ∈ Finset.Icc 1 (f.natDegree - k),
          polyRootSeq (Polynomial.derivative^[k] f) N) / ((f.natDegree - k : ℕ) : F) := by
  have hthm := factorial_div_mul_sum_partitions_polyRootSeq_eq_iterate_derivative
    hf0 hfs hfks (m := 1) (by omega)
  simp only [Fintype.sum_unique, Finset.Icc_self, Finset.prod_singleton,
    Nat.Partition.partition_one_parts, Multiset.count_singleton_self, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one] at hthm
  have hf1 : ((f.natDegree - 1)! : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfk1 : ((f.natDegree - 1 - k)! : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfrac1 : ((f.natDegree - 1)! : F) / (f.natDegree ! : F) = 1 / (f.natDegree : F) := by
    rw [← Nat.mul_factorial_pred (by omega : f.natDegree ≠ 0), Nat.cast_mul]
    calc ((f.natDegree - 1)! : F) / ((f.natDegree : F) * ((f.natDegree - 1)! : F))
        = (1 * ((f.natDegree - 1)! : F)) / ((f.natDegree : F) * ((f.natDegree - 1)! : F)) := by
          rw [one_mul]
      _ = 1 / (f.natDegree : F) := mul_div_mul_right _ _ hf1
  have hfrac2 :
      ((f.natDegree - 1 - k)! : F) / ((f.natDegree - k)! : F) =
        1 / ((f.natDegree - k : ℕ) : F) := by
    rw [← Nat.mul_factorial_pred (by omega : f.natDegree - k ≠ 0), Nat.cast_mul,
      show f.natDegree - k - 1 = f.natDegree - 1 - k by omega]
    calc ((f.natDegree - 1 - k)! : F) /
          (((f.natDegree - k : ℕ) : F) * ((f.natDegree - 1 - k)! : F))
        = (1 * ((f.natDegree - 1 - k)! : F)) /
            (((f.natDegree - k : ℕ) : F) * ((f.natDegree - 1 - k)! : F)) := by rw [one_mul]
      _ = 1 / ((f.natDegree - k : ℕ) : F) := mul_div_mul_right _ _ hfk1
  rw [hfrac1, hfrac2] at hthm
  have hneg := congrArg (- ·) hthm
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hneg

/-- Multiset-root-sum form of the invariance of the average root under `k`-fold differentiation
(`k < f.natDegree`). -/
theorem roots_sum_div_natDegree_eq_iterate_derivative {F : Type*} [Field F] [CharZero F]
    {f : F[X]} (hf0 : f ≠ 0) (hfs : f.Splits) {k : ℕ}
    (hfks : (Polynomial.derivative^[k] f).Splits) (hk : k < f.natDegree) :
    f.roots.sum / (f.natDegree : F) =
      (Polynomial.derivative^[k] f).roots.sum / ((f.natDegree - k : ℕ) : F) := by
  have h1 : f.roots.sum = ∑ N ∈ Finset.Icc 1 f.natDegree, polyRootSeq f N := by
    simpa using (sum_Icc_polyRootSeq_pow hfs 1).symm
  have h2 : (Polynomial.derivative^[k] f).roots.sum =
      ∑ N ∈ Finset.Icc 1 (f.natDegree - k), polyRootSeq (Polynomial.derivative^[k] f) N := by
    have h : (Polynomial.derivative^[k] f).roots.sum =
        ∑ N ∈ Finset.Icc 1 (Polynomial.derivative^[k] f).natDegree,
          polyRootSeq (Polynomial.derivative^[k] f) N := by
      simpa using (sum_Icc_polyRootSeq_pow hfks 1).symm
    rwa [natDegree_iterate_derivative_eq hf0 hk.le] at h
  rw [h1, h2]
  exact sum_polyRootSeq_div_natDegree_eq_iterate_derivative hf0 hfs hfks hk

/-! ### Generalized binomial theorem and multiple-sum product identities -/

/-- General polynomial identity relating symmetric multiple sums of $r_1, \dots, r_n$ to
$(-1)^n \prod_{i=1}^n (r_i - x)$ over any commutative ring. -/
theorem general_sum_of_multiple_sums {R : Type*} [CommRing R] (n : ℕ) (x : R) (r : ℕ → R) :
    ∑ m ∈ Finset.range (n + 1),
        (-1 : R) ^ m * x ^ (n - m) * symmMultipleSum m 1 n r =
      (-1 : R) ^ n * ∏ i ∈ Finset.Icc 1 n, (r i - x) := by
  let P : R[X] := ∏ i ∈ Finset.Icc 1 n, (X - C (r i))
  have hdeg : P.natDegree < n + 1 := by
    have hsum : ∑ i ∈ Finset.Icc 1 n, (X - C (r i)).natDegree ≤ ∑ _i ∈ Finset.Icc 1 n, 1 :=
      Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_X_sub_C_le (r i)
    simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at hsum
    exact lt_of_le_of_lt ((Polynomial.natDegree_prod_le _ _).trans hsum) (Nat.lt_succ_self n)
  have heval : P.eval x = ∑ k ∈ Finset.range (n + 1), P.coeff k * x ^ k :=
    Polynomial.eval_eq_sum_range' hdeg x
  have hrefl :
      ∑ k ∈ Finset.range (n + 1), P.coeff k * x ^ k =
        ∑ m ∈ Finset.range (n + 1), P.coeff (n - m) * x ^ (n - m) := by
    simpa [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun k ↦ P.coeff k * x ^ k) (n + 1)).symm
  have hlhs :
      ∑ m ∈ Finset.range (n + 1),
          (-1 : R) ^ m * x ^ (n - m) * symmMultipleSum m 1 n r =
        P.eval x := by
    rw [heval, hrefl]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [prod_X_sub_C_Icc_coeff (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) r]
    ring
  have hrhs : P.eval x = (-1 : R) ^ n * ∏ i ∈ Finset.Icc 1 n, (r i - x) := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hneg : ∀ i, x - r i = (-1 : R) * (r i - x) := fun i ↦ by ring
    simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp
  exact hlhs.trans hrhs

/-- Partition-sum form of `general_sum_of_multiple_sums` over a field of characteristic zero. -/
theorem general_sum_of_multiple_sums_partitions {R : Type*} [Field R] [CharZero R] (n : ℕ)
    (x : R) (r : ℕ → R) :
    ∑ m ∈ Finset.range (n + 1),
        x ^ (n - m) * ∑ p : m.Partition, ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ p.parts.count i / ((p.parts.count i)! : R)) *
            ((∑ N ∈ Finset.Icc 1 n, r N ^ i) / (i : R)) ^ p.parts.count i =
      (-1 : R) ^ n * ∏ i ∈ Finset.Icc 1 n, (r i - x) := by
  rw [← general_sum_of_multiple_sums n x r]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [symmMultipleSum_one_eq_sum_partitions]
  have hsign : (-1 : R) ^ m * (-1 : R) ^ m = 1 := by rw [← mul_pow]; simp
  calc x ^ (n - m) * _ = ((-1 : R) ^ m * (-1 : R) ^ m) * (x ^ (n - m) * _) := by
        rw [hsign, one_mul]
    _ = (-1 : R) ^ m * x ^ (n - m) * ((-1 : R) ^ m * _) := by ring

/-- Alternating sum of symmetric multiple sums evaluated as $(-1)^n \prod_{i=1}^n (r_i - 1)$
over any commutative ring. -/
theorem alternating_sum_of_multiple_sums {R : Type*} [CommRing R] (n : ℕ) (r : ℕ → R) :
    ∑ m ∈ Finset.range (n + 1), (-1 : R) ^ m * symmMultipleSum m 1 n r =
      (-1 : R) ^ n * ∏ i ∈ Finset.Icc 1 n, (r i - 1) := by
  simpa using general_sum_of_multiple_sums n (1 : R) r

/-- Partition-sum form of `alternating_sum_of_multiple_sums` over a field of characteristic
zero. -/
theorem alternating_sum_of_multiple_sums_partitions {R : Type*} [Field R] [CharZero R] (n : ℕ)
    (r : ℕ → R) :
    ∑ m ∈ Finset.range (n + 1),
        ∑ p : m.Partition, ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ p.parts.count i / ((p.parts.count i)! : R)) *
            ((∑ N ∈ Finset.Icc 1 n, r N ^ i) / (i : R)) ^ p.parts.count i =
      (-1 : R) ^ n * ∏ i ∈ Finset.Icc 1 n, (r i - 1) := by
  simpa using general_sum_of_multiple_sums_partitions n (1 : R) r

/-- Total sum of symmetric multiple sums $\sum_{m=0}^n \hat{P}_{m,1,n}(r) = \prod_{N=1}^n
(r_N + 1)$ over any commutative semiring. -/
theorem sum_of_multiple_sums {R : Type*} [CommSemiring R] (n : ℕ) (r : ℕ → R) :
    ∑ m ∈ Finset.range (n + 1), symmMultipleSum m 1 n r =
      ∏ N ∈ Finset.Icc 1 n, (r N + 1) := by
  let P : R[X] := ∏ i ∈ Finset.Icc 1 n, (X + C (r i))
  have hdeg : P.natDegree < n + 1 := by
    have hsum : ∑ i ∈ Finset.Icc 1 n, (X + C (r i)).natDegree ≤ ∑ _i ∈ Finset.Icc 1 n, 1 :=
      Finset.sum_le_sum fun i _ ↦
        le_trans (Polynomial.natDegree_add_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
    simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at hsum
    exact lt_of_le_of_lt ((Polynomial.natDegree_prod_le _ _).trans hsum) (Nat.lt_succ_self n)
  have heval : P.eval 1 = ∑ k ∈ Finset.range (n + 1), P.coeff k * 1 ^ k :=
    Polynomial.eval_eq_sum_range' hdeg 1
  have hrefl :
      ∑ k ∈ Finset.range (n + 1), P.coeff k =
        ∑ m ∈ Finset.range (n + 1), P.coeff (n - m) := by
    simpa [Nat.add_sub_cancel] using (Finset.sum_range_reflect (fun k ↦ P.coeff k) (n + 1)).symm
  have hlhs : ∑ m ∈ Finset.range (n + 1), symmMultipleSum m 1 n r = P.eval 1 := by
    simp only [one_pow, mul_one] at heval
    rw [heval, hrefl]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact (prod_X_add_C_Icc_coeff (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) r).symm
  have hrhs : P.eval 1 = ∏ N ∈ Finset.Icc 1 n, (r N + 1) := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_congr rfl fun N _ ↦ add_comm _ _
  exact hlhs.trans hrhs

/-- Generalized binomial theorem expressing $\prod_{i=1}^n (a_i + b_i)$ via symmetric multiple
sums of $a_i / b_i$ when $b_i \ne 0$ for all $1 \le i \le n$. -/
theorem generalized_binomial_theorem {R : Type*} [Field R] (n : ℕ) (a b : ℕ → R)
    (hb : ∀ i ∈ Finset.Icc 1 n, b i ≠ 0) :
    ∏ i ∈ Finset.Icc 1 n, (a i + b i) =
      (∏ i ∈ Finset.Icc 1 n, b i) *
        ∑ m ∈ Finset.range (n + 1), symmMultipleSum m 1 n (fun i ↦ a i / b i) := by
  rw [sum_of_multiple_sums, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [mul_add, mul_one, mul_div_cancel₀ _ (hb i hi), add_comm]

/-- Partition-sum form of the generalized binomial theorem over a field of characteristic zero. -/
theorem generalized_binomial_theorem_partitions {R : Type*} [Field R] [CharZero R] (n : ℕ)
    (a b : ℕ → R) (hb : ∀ i ∈ Finset.Icc 1 n, b i ≠ 0) :
    ∏ i ∈ Finset.Icc 1 n, (a i + b i) =
      (∏ i ∈ Finset.Icc 1 n, b i) *
        ∑ m ∈ Finset.range (n + 1),
          (-1 : R) ^ m * ∑ p : m.Partition, ∏ i ∈ Finset.Icc 1 m,
            ((-1 : R) ^ p.parts.count i / ((p.parts.count i)! : R)) *
              ((∑ N ∈ Finset.Icc 1 n, (a N / b N) ^ i) / (i : R)) ^ p.parts.count i := by
  rw [generalized_binomial_theorem n a b hb]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦
    symmMultipleSum_one_eq_sum_partitions m n (fun i ↦ a i / b i)

/-- Product of `(N : R) + 1` over `1 ≤ N ≤ n` equals `((n + 1)! : R)` in any semiring. -/
theorem prod_Icc_natCast_add_one_eq_factorial {R : Type*} [CommSemiring R] (n : ℕ) :
    ∏ N ∈ Finset.Icc 1 n, ((N : R) + 1) = ((n + 1)! : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ (n + 1), Nat.cast_mul]
    push_cast
    ring

/-- Sum of symmetric multiple sums of the identity sequence `fun k ↦ (k : R)` over
`0 ≤ m ≤ n`, equal to both $\prod_{N=1}^n (N + 1)$ and `(n + 1)!`. -/
theorem sum_of_multiple_sums_nat {R : Type*} [CommSemiring R] (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), symmMultipleSum m 1 n (fun k ↦ (k : R)) =
        ∏ N ∈ Finset.Icc 1 n, ((N : R) + 1) ∧
      ∏ N ∈ Finset.Icc 1 n, ((N : R) + 1) = ((n + 1)! : R) :=
  ⟨sum_of_multiple_sums n (fun k ↦ (k : R)), prod_Icc_natCast_add_one_eq_factorial n⟩

/-! ### Concrete rational witness -/

/-- Concrete evaluation witness over `ℚ` verifying the partition-sum coefficient formula (`m = 2`)
and first-derivative average-root invariance (`k = 1`) on $g(X) = (X - 1)(X - 4)(X - 9)$, together
with the generalized binomial theorem for $a = (1, 2, 3)$ and $b = (2, 3, 5)$. -/
theorem polynomials_rat_witness :
    let g : ℚ[X] := (X - C 1) * (X - C 4) * (X - C 9)
    let a : ℕ → ℚ := fun i ↦ (i : ℚ)
    let b : ℕ → ℚ := fun i ↦ if i = 1 then 2 else if i = 2 then 3 else 5
    g.Splits ∧
      (Polynomial.derivative^[1] g).Splits ∧
      g.coeff (g.natDegree - 2) / g.leadingCoeff = 49 ∧
      (∑ p : (2 : ℕ).Partition, ∏ i ∈ Finset.Icc 1 2,
        ((-1 : ℚ) ^ p.parts.count i / ((p.parts.count i)! : ℚ)) *
          ((∑ N ∈ Finset.Icc 1 g.natDegree, polyRootSeq g N ^ i) / (i : ℚ)) ^
            p.parts.count i) = 49 ∧
      (∑ N ∈ Finset.Icc 1 g.natDegree, polyRootSeq g N) / (g.natDegree : ℚ) = 14 / 3 ∧
      (∑ N ∈ Finset.Icc 1 (g.natDegree - 1),
          polyRootSeq (Polynomial.derivative^[1] g) N) / ((g.natDegree - 1 : ℕ) : ℚ) = 14 / 3 ∧
      ∏ i ∈ Finset.Icc 1 3, (a i + b i) = 120 ∧
      (∏ i ∈ Finset.Icc 1 3, b i) *
        ∑ m ∈ Finset.range 4, symmMultipleSum m 1 3 (fun i ↦ a i / b i) = 120 := by
  intro g a b
  have hg_split : g.Splits :=
    ((Polynomial.Splits.X_sub_C 1).mul (Polynomial.Splits.X_sub_C 4)).mul
      (Polynomial.Splits.X_sub_C 9)
  have hg_monic : g.Monic :=
    ((Polynomial.monic_X_sub_C 1).mul (Polynomial.monic_X_sub_C 4)).mul
      (Polynomial.monic_X_sub_C 9)
  have hg0 : g ≠ 0 := hg_monic.ne_zero
  have hg14_monic : ((X - C (1 : ℚ)) * (X - C 4)).Monic :=
    (Polynomial.monic_X_sub_C 1).mul (Polynomial.monic_X_sub_C 4)
  have hg_deg : g.natDegree = 3 := by
    dsimp [g]
    rw [hg14_monic.natDegree_mul (Polynomial.monic_X_sub_C 9),
      (Polynomial.monic_X_sub_C 1).natDegree_mul (Polynomial.monic_X_sub_C 4),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hg_expand : g = X ^ 3 - C 14 * X ^ 2 + C 49 * X - C 36 := by
    dsimp [g]; simp only [Polynomial.C_ofNat, map_one]; ring
  have hdg : Polynomial.derivative^[1] g = C 3 * X ^ 2 - C 28 * X + C 49 := by
    rw [Function.iterate_one, hg_expand]
    simp only [Polynomial.C_ofNat, map_sub, map_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one, Polynomial.C_eq_natCast]
    push_cast; ring
  have hdg_fac :
      Polynomial.derivative^[1] g = C 3 * ((X - C (7 / 3 : ℚ)) * (X - C 7)) := by
    have hsum : C (7 / 3 : ℚ) + C 7 = C (28 / 3 : ℚ) := by rw [← map_add]; norm_num
    have h3 : C (3 : ℚ) * C (28 / 3 : ℚ) = C 28 := by rw [← map_mul]; norm_num
    have h49 : C (3 : ℚ) * (C (7 / 3 : ℚ) * C 7) = C 49 := by rw [← map_mul, ← map_mul]; norm_num
    rw [hdg]
    calc C 3 * X ^ 2 - C 28 * X + C 49
        = C 3 * X ^ 2 - (C 3 * C (28 / 3 : ℚ)) * X + C 3 * (C (7 / 3 : ℚ) * C 7) := by
          rw [h3, h49]
      _ = C 3 * ((X - C (7 / 3 : ℚ)) * (X - C 7)) := by rw [← hsum]; ring
  have hdg_split : (Polynomial.derivative^[1] g).Splits := by
    rw [hdg_fac]
    exact (Polynomial.Splits.C _).mul
      ((Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _))
  have hroots_g : g.roots = {1, 4, 9} := by
    dsimp [g]
    have h12 : (X - C (1 : ℚ)) * (X - C 4) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero 4)
    rw [Polynomial.roots_mul (mul_ne_zero h12 (Polynomial.X_sub_C_ne_zero 9)),
      Polynomial.roots_mul h12, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]; rfl
  have hroots_dg : (Polynomial.derivative^[1] g).roots = {7 / 3, 7} := by
    rw [hdg_fac, Polynomial.roots_C_mul _ (by norm_num),
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  have hcoeff2 : g.coeff (g.natDegree - 2) / g.leadingCoeff = 49 := by
    rw [hg_deg, hg_monic.leadingCoeff, div_one, hg_expand]; simp [Polynomial.C_ofNat]
  have hpart2 :
      (∑ p : (2 : ℕ).Partition, ∏ i ∈ Finset.Icc 1 2,
        ((-1 : ℚ) ^ p.parts.count i / ((p.parts.count i)! : ℚ)) *
          ((∑ N ∈ Finset.Icc 1 g.natDegree, polyRootSeq g N ^ i) / (i : ℚ)) ^
            p.parts.count i) = 49 := by
    rw [← coeff_sub_div_leadingCoeff_eq_sum_partitions hg0 hg_split (by omega), hcoeff2]
  have havg_g :
      (∑ N ∈ Finset.Icc 1 g.natDegree, polyRootSeq g N) / (g.natDegree : ℚ) = 14 / 3 := by
    have h1 := sum_Icc_polyRootSeq_pow hg_split 1
    simp only [pow_one] at h1; rw [h1, hroots_g, hg_deg]; simp; norm_num
  have havg_dg :
      (∑ N ∈ Finset.Icc 1 (g.natDegree - 1),
          polyRootSeq (Polynomial.derivative^[1] g) N) / ((g.natDegree - 1 : ℕ) : ℚ) =
        14 / 3 := by
    have h1 := sum_Icc_polyRootSeq_pow hdg_split 1
    rw [natDegree_iterate_derivative_eq hg0 (by omega)] at h1
    simp only [pow_one] at h1; rw [h1, hroots_dg, hg_deg]; simp; norm_num
  have hprod_ab : ∏ i ∈ Finset.Icc 1 3, (a i + b i) = 120 := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]; norm_num [a, b]
  have hgen_bt :
      (∏ i ∈ Finset.Icc 1 3, b i) *
        ∑ m ∈ Finset.range 4, symmMultipleSum m 1 3 (fun i ↦ a i / b i) = 120 := by
    rw [← generalized_binomial_theorem 3 a b (fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;> norm_num [b])]
    exact hprod_ab
  exact ⟨hg_split, hdg_split, hcoeff2, hpart2, havg_g, havg_dg, hprod_ab, hgen_bt⟩

end Papers.arxiv_2102_00821

end
