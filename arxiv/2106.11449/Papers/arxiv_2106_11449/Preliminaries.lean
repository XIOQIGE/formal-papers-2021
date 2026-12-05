module
/- Source paper attribution (adapted work):
   Authors: Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat.
   Title: "On the Solutions of Three Variable Frobenius Related Problems Using Order Reduction
   Approach", arXiv:2106.11449 (arXiv:2106.11449v1), https://arxiv.org/abs/2106.11449
   Copyright © 2021 Tian-Xiao He, Peter J.-S. Shiue, and Rama Venkat.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties of any kind (see Section 5 disclaimer of warranties in CC BY 4.0).
   Adaptation notice: This file is part of an AI-generated Lean 4 formalization adapted and
   modified from the mathematical statements and proofs of the source preprint.
   Non-endorsement: Nothing in this formalization implies endorsement by the original authors. -/

public import PaperLib.NumberTheory.Diophantine.GeneralizedFrobenius
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.FrobeniusNumber

import Mathlib.Tactic.LinearCombination

/-!
# Preliminaries for Three-Variable Frobenius Related Problems

This module develops the foundational arithmetic, Diophantine solution-set, slice-decomposition,
Sylvester Frobenius, denumerant bridges, and restricted-partition infrastructure for Tian-Xiao He,
Peter J.-S. Shiue, and Rama Venkat, *On the Solutions of Three Variable Frobenius Related Problems
Using Order Reduction Approach* (`arXiv:2106.11449v1`).

## Main declarations

- **Restricted partition counts**: `Papers.«arxiv-2106.11449».restrictedPartitionCount`,
  `Papers.«arxiv-2106.11449».restrictedPartitionCount_def`,
  `Papers.«arxiv-2106.11449».restrictedPartitionCount_zero`,
  `Papers.«arxiv-2106.11449».restrictedPartitionCount_empty_of_pos`,
  `Papers.«arxiv-2106.11449».restrictedPartitionCount_pair_comm`.
- **Two-variable nonnegative Diophantine equations, denumerant, and partition bridge**:
  `Papers.«arxiv-2106.11449».twoVarSolSet`, `Papers.«arxiv-2106.11449».twoVarSolSet_def`,
  `Papers.«arxiv-2106.11449».mem_twoVarSolSet_iff`,
  `Papers.«arxiv-2106.11449».twoVarSolSet_nonempty_iff_mem_closure`,
  `Papers.«arxiv-2106.11449».twoVarSolFinset`, `Papers.«arxiv-2106.11449».twoVarSolFinset_def`,
  `Papers.«arxiv-2106.11449».mem_twoVarSolFinset_iff`,
  `Papers.«arxiv-2106.11449».mem_twoVarSolFinset_iff_of_pos`,
  `Papers.«arxiv-2106.11449».coe_twoVarSolFinset_of_pos`,
  `Papers.«arxiv-2106.11449».finite_twoVarSolSet`, `Papers.«arxiv-2106.11449».twoVarSolCount`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_def`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_eq_card_finset`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_zero_of_pos`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_comm`, `Papers.«arxiv-2106.11449».twoVarSolCount_mul`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_div_of_dvd`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_eq_zero_of_not_dvd`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_eq_zero_of_not_gcd_dvd`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_pos_iff_of_pos`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_eq_denumerant`,
  `Papers.«arxiv-2106.11449».twoVarSolEquivRestrictedPartition`,
  `Papers.«arxiv-2106.11449».twoVarSolEquivRestrictedPartition_apply_parts`,
  `Papers.«arxiv-2106.11449».twoVarSolEquivRestrictedPartition_symm_apply_coe`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_eq_restrictedPartitionCount`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_one_one_two_ne_restrictedPartitionCount`.
- **Three-variable McNugget / Frobenius equations, slices, denumerant, and partition bridge**:
  `Papers.«arxiv-2106.11449».threeVarSolSet`, `Papers.«arxiv-2106.11449».threeVarSolSet_def`,
  `Papers.«arxiv-2106.11449».mem_threeVarSolSet_iff`,
  `Papers.«arxiv-2106.11449».IsMcNuggetThree`, `Papers.«arxiv-2106.11449».isMcNuggetThree_def`,
  `Papers.«arxiv-2106.11449».isMcNuggetThree_iff`,
  `Papers.«arxiv-2106.11449».isMcNuggetThree_iff_mem_closure`,
  `Papers.«arxiv-2106.11449».threeVarSolFinset`,
  `Papers.«arxiv-2106.11449».threeVarSolFinset_def`,
  `Papers.«arxiv-2106.11449».mem_threeVarSolFinset_iff`,
  `Papers.«arxiv-2106.11449».mem_threeVarSolFinset_iff_of_pos`,
  `Papers.«arxiv-2106.11449».coe_threeVarSolFinset_of_pos`,
  `Papers.«arxiv-2106.11449».finite_threeVarSolSet`,
  `Papers.«arxiv-2106.11449».threeVarSolCount`, `Papers.«arxiv-2106.11449».threeVarSolCount_def`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_card_finset`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_zero_of_pos`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_pos_iff_of_pos`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_denumerant`,
  `Papers.«arxiv-2106.11449».threeVarSliceFinset`,
  `Papers.«arxiv-2106.11449».threeVarSliceFinset_def`,
  `Papers.«arxiv-2106.11449».mem_threeVarSliceFinset_iff`,
  `Papers.«arxiv-2106.11449».mem_threeVarSliceFinset_iff_of_pos`,
  `Papers.«arxiv-2106.11449».threeVarSliceFinset_eq_filter_of_pos`,
  `Papers.«arxiv-2106.11449».card_threeVarSliceFinset_of_le`,
  `Papers.«arxiv-2106.11449».threeVarSolFinset_eq_biUnion_slices`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_sum_twoVarSolCount`,
  `Papers.«arxiv-2106.11449».threeVarSolEquivRestrictedPartition`,
  `Papers.«arxiv-2106.11449».threeVarSolEquivRestrictedPartition_apply_parts`,
  `Papers.«arxiv-2106.11449».threeVarSolEquivRestrictedPartition_symm_apply_coe`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_restrictedPartitionCount`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_two_two_three_four_ne_restrictedPartitionCount`.
- **Sylvester Frobenius results and Chicken McNugget theorem**:
  `Papers.«arxiv-2106.11449».sylvester_frobeniusNumber`,
  `Papers.«arxiv-2106.11449».sylvester_frobeniusNumber_eq_sub_one_mul`,
  `Papers.«arxiv-2106.11449».xor_mem_closure_pair`,
  `Papers.«arxiv-2106.11449».card_notMem_closure_pair_range`,
  `Papers.«arxiv-2106.11449».ncard_pos_notMem_closure_pair`,
  `Papers.«arxiv-2106.11449».two_mul_ncard_pos_notMem_closure_pair`,
  `Papers.«arxiv-2106.11449».frobeniusNumber_nine_twenty`.
- **Two-variable integer linear Diophantine equations and four-step modular-Bézout method**:
  `Papers.«arxiv-2106.11449».exists_linear_diophantine_iff_gcd_dvd`,
  `Papers.«arxiv-2106.11449».linear_diophantine_eq_iff_exists_mul_div_gcd`,
  `Papers.«arxiv-2106.11449».nonneg_add_sub_div_gcd_iff_mul_le`,
  `Papers.«arxiv-2106.11449».nonneg_add_sub_div_gcd_iff_rat`,
  `Papers.«arxiv-2106.11449».linear_diophantine_add_sub_mul`,
  `Papers.«arxiv-2106.11449».linear_diophantine_eq_iff_exists_mul_of_gcd_eq_one`,
  `Papers.«arxiv-2106.11449».not_forall_linear_diophantine_eq_exists_mul_six_nine_84`,
  `Papers.«arxiv-2106.11449».exists_mul_modEq_of_gcd_dvd`,
  `Papers.«arxiv-2106.11449».minMulModSol`, `Papers.«arxiv-2106.11449».minMulModSol_def`,
  `Papers.«arxiv-2106.11449».minMulModSol_spec`, `Papers.«arxiv-2106.11449».minMulModSol_le`,
  `Papers.«arxiv-2106.11449».isLeast_minMulModSol`,
  `Papers.«arxiv-2106.11449».modBezout_eq_of_gcd_dvd`,
  `Papers.«arxiv-2106.11449».modBezout_mem_twoVarSolSet_of_nonneg`,
  `Papers.«arxiv-2106.11449».twoVarSolSet_nonempty_iff_modBezout_x_nonneg`,
  `Papers.«arxiv-2106.11449».twoVarSolSet_nonempty_iff_modBezout_nonneg`,
  `Papers.«arxiv-2106.11449».modBezout_four_step`,
  `Papers.«arxiv-2106.11449».twoVarSolFinset_three_five_14`,
  `Papers.«arxiv-2106.11449».twoVarSolFinset_three_four_five`.

## Source correspondence

- `arXiv:2106.11449v1`, Section 1 (lines 131–162): Sylvester Frobenius results (`a₁ a₂ - a₁ - a₂`,
  `(m - 1)(n - 1) / 2`, and `151` for `{9, 20}`) in
  `Papers.«arxiv-2106.11449».sylvester_frobeniusNumber`,
  `Papers.«arxiv-2106.11449».xor_mem_closure_pair`,
  `Papers.«arxiv-2106.11449».card_notMem_closure_pair_range`,
  `Papers.«arxiv-2106.11449».ncard_pos_notMem_closure_pair`,
  `Papers.«arxiv-2106.11449».two_mul_ncard_pos_notMem_closure_pair`, and
  `Papers.«arxiv-2106.11449».frobeniusNumber_nine_twenty`; Eq. `\label{0.0}`, counts
  `N(p, q, \ell, n)`, and `p_A(n)` in `Papers.«arxiv-2106.11449».restrictedPartitionCount`,
  `Papers.«arxiv-2106.11449».twoVarSolSet`, `Papers.«arxiv-2106.11449».twoVarSolCount`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_eq_denumerant`,
  `Papers.«arxiv-2106.11449».twoVarSolEquivRestrictedPartition`,
  `Papers.«arxiv-2106.11449».twoVarSolCount_eq_restrictedPartitionCount`,
  `Papers.«arxiv-2106.11449».threeVarSolSet`, `Papers.«arxiv-2106.11449».IsMcNuggetThree`,
  `Papers.«arxiv-2106.11449».threeVarSolCount`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_denumerant`,
  `Papers.«arxiv-2106.11449».threeVarSolEquivRestrictedPartition`, and
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_restrictedPartitionCount`.
- `arXiv:2106.11449v1`, Section 2 (lines 448–516): Proposition 2.3 (`\label{pro:1.2}`) in
  `Papers.«arxiv-2106.11449».linear_diophantine_add_sub_mul`,
  `Papers.«arxiv-2106.11449».linear_diophantine_eq_iff_exists_mul_of_gcd_eq_one`, and
  `Papers.«arxiv-2106.11449».not_forall_linear_diophantine_eq_exists_mul_six_nine_84`; four-step
  modular-Bézout method and illustrations `3x + 5z = 14`, `3x + 4y = 5` in
  `Papers.«arxiv-2106.11449».minMulModSol`,
  `Papers.«arxiv-2106.11449».twoVarSolSet_nonempty_iff_modBezout_x_nonneg`,
  `Papers.«arxiv-2106.11449».modBezout_four_step`,
  `Papers.«arxiv-2106.11449».twoVarSolFinset_three_five_14`, and
  `Papers.«arxiv-2106.11449».twoVarSolFinset_three_four_five`.
- `arXiv:2106.11449v1`, Section 3 (lines 560–597, 635–641, 741): Lemma 3.1 (`\label{lem:1.2}`,
  `\label{0.10}`, `\label{0.12}`, `\label{0.13}`) in
  `Papers.«arxiv-2106.11449».exists_linear_diophantine_iff_gcd_dvd`,
  `Papers.«arxiv-2106.11449».linear_diophantine_eq_iff_exists_mul_div_gcd`,
  `Papers.«arxiv-2106.11449».nonneg_add_sub_div_gcd_iff_mul_le`, and
  `Papers.«arxiv-2106.11449».nonneg_add_sub_div_gcd_iff_rat`; exhaustive slice decomposition
  `S(z_i)` in `Papers.«arxiv-2106.11449».threeVarSliceFinset`,
  `Papers.«arxiv-2106.11449».threeVarSolFinset_eq_biUnion_slices`, and
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_sum_twoVarSolCount`.

## Formalization notes

- **Section 1, line 161 (`arXiv:2106.11449v1`)**: Identifying `N(a, b, c, n) = p_{\{a, b, c\}}(n)`
  requires pairwise distinct positive generators (`a ≠ b`, `a ≠ c`, `b ≠ c`) because `{a, b, c}`
  collapses duplicates (`Papers.«arxiv-2106.11449».twoVarSolCount_eq_restrictedPartitionCount`,
  `Papers.«arxiv-2106.11449».threeVarSolCount_eq_restrictedPartitionCount`, separated by
  `Papers.«arxiv-2106.11449».twoVarSolCount_one_one_two_ne_restrictedPartitionCount` and
  `Papers.«arxiv-2106.11449».threeVarSolCount_two_two_three_four_ne_restrictedPartitionCount`).
- **Section 2, Proposition 2.3 (`\label{pro:1.2}`, `arXiv:2106.11449v1`, lines 448–450)**: All
  solutions have the form `(x_0 + q t, y_0 - p t)` when `\gcd(p, q) = 1`
  (`Papers.«arxiv-2106.11449».linear_diophantine_eq_iff_exists_mul_of_gcd_eq_one`, unconditional
  forward direction `Papers.«arxiv-2106.11449».linear_diophantine_add_sub_mul`); for
  `\gcd(p, q) > 1`, step sizes divide by `\gcd(p, q)` as in Lemma 3.1
  (`Papers.«arxiv-2106.11449».linear_diophantine_eq_iff_exists_mul_div_gcd`, separated on
  `(6, 9, 84)` by
  `Papers.«arxiv-2106.11449».not_forall_linear_diophantine_eq_exists_mul_six_nine_84`).
-/

public section

namespace Papers.arxiv_2106_11449

open scoped Finset

/-! ### Restricted partition counts -/

/-- Number of partitions `p_A(n)` of `n` whose parts all belong to `A : Finset ℕ`. -/
def restrictedPartitionCount (A : Finset ℕ) (n : ℕ) : ℕ :=
  #(Nat.Partition.restricted n (· ∈ A))

theorem restrictedPartitionCount_def (A : Finset ℕ) (n : ℕ) :
    restrictedPartitionCount A n = #(Nat.Partition.restricted n (· ∈ A)) := by rfl

private theorem mem_partition_restricted_iff {n : ℕ} {p : ℕ → Prop} [DecidablePred p]
    {π : n.Partition} : π ∈ Nat.Partition.restricted n p ↔ ∀ i ∈ π.parts, p i := by
  simp [Nat.Partition.restricted]

/-- The empty partition is the unique partition of `0` with parts in `A`. -/
@[simp, grind =]
theorem restrictedPartitionCount_zero (A : Finset ℕ) : restrictedPartitionCount A 0 = 1 := by
  have huniv : Nat.Partition.restricted 0 (· ∈ A) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun π ↦ by simp [mem_partition_restricted_iff]
  rw [restrictedPartitionCount_def, huniv, Finset.card_univ]; exact Fintype.card_unique

/-- No positive integer has a partition with parts restricted to the empty set. -/
theorem restrictedPartitionCount_empty_of_pos {n : ℕ} (hn : 0 < n) :
    restrictedPartitionCount ∅ n = 0 := by
  rw [restrictedPartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ; rw [mem_partition_restricted_iff] at hπ
  have hparts_zero : π.parts = 0 :=
    Multiset.eq_zero_of_forall_notMem fun i hi ↦ by simpa using hπ i hi
  have hsum := π.parts_sum; rw [hparts_zero, Multiset.sum_zero] at hsum; omega

/-- Symmetry of `restrictedPartitionCount` in a two-element part set `{a, b}`. -/
theorem restrictedPartitionCount_pair_comm (a b n : ℕ) :
    restrictedPartitionCount {a, b} n = restrictedPartitionCount {b, a} n := by
  rw [Finset.pair_comm]

/-! ### Two-variable nonnegative Diophantine equations and partition bridge -/

/-- Set of nonnegative integer pairs `(x, y)` satisfying `a * x + b * y = n`. -/
def twoVarSolSet (a b n : ℕ) : Set (ℕ × ℕ) := {s | a * s.1 + b * s.2 = n}

theorem twoVarSolSet_def (a b n : ℕ) : twoVarSolSet a b n = {s | a * s.1 + b * s.2 = n} := by rfl

@[simp, grind =]
theorem mem_twoVarSolSet_iff {a b n : ℕ} {s : ℕ × ℕ} :
    s ∈ twoVarSolSet a b n ↔ a * s.1 + b * s.2 = n := by rfl

/-- `twoVarSolSet a b n` is nonempty if and only if `n ∈ AddSubmonoid.closure {a, b}`. -/
theorem twoVarSolSet_nonempty_iff_mem_closure {a b n : ℕ} :
    (twoVarSolSet a b n).Nonempty ↔ n ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := by
  rw [AddSubmonoid.mem_closure_pair]
  exact ⟨fun ⟨⟨x, y⟩, hxy⟩ ↦
      ⟨x, y, by simpa only [mem_twoVarSolSet_iff, smul_eq_mul, mul_comm] using hxy⟩,
    fun ⟨x, y, hxy⟩ ↦
      ⟨(x, y), by simpa only [mem_twoVarSolSet_iff, smul_eq_mul, mul_comm] using hxy⟩⟩

/-- Finite set of bounded solutions `(x, y) ∈ [0, n]²` to `a * x + b * y = n`. -/
def twoVarSolFinset (a b n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter (fun s ↦ a * s.1 + b * s.2 = n)

theorem twoVarSolFinset_def (a b n : ℕ) : twoVarSolFinset a b n =
    ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
      (fun s ↦ a * s.1 + b * s.2 = n) := by rfl

@[simp, grind =]
theorem mem_twoVarSolFinset_iff {a b n : ℕ} {s : ℕ × ℕ} :
    s ∈ twoVarSolFinset a b n ↔ s.1 < n + 1 ∧ s.2 < n + 1 ∧ a * s.1 + b * s.2 = n := by
  simp [twoVarSolFinset_def, and_assoc]

/-- For `0 < a` and `0 < b`, `twoVarSolFinset a b n` contains every nonnegative solution `(x, y)`
of `a * x + b * y = n`. -/
theorem mem_twoVarSolFinset_iff_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} {s : ℕ × ℕ} :
    s ∈ twoVarSolFinset a b n ↔ a * s.1 + b * s.2 = n := by
  rw [mem_twoVarSolFinset_iff]; refine ⟨fun h ↦ h.2.2, fun h ↦ ?_⟩
  have hx := Nat.le_mul_of_pos_left s.1 ha; have hy := Nat.le_mul_of_pos_left s.2 hb
  exact ⟨by omega, by omega, h⟩

/-- Coercion `(twoVarSolFinset a b n : Set (ℕ × ℕ)) = twoVarSolSet a b n` when `0 < a, b`. -/
theorem coe_twoVarSolFinset_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (twoVarSolFinset a b n : Set (ℕ × ℕ)) = twoVarSolSet a b n := by
  ext s; simp [mem_twoVarSolFinset_iff_of_pos ha hb]

/-- Finiteness of `twoVarSolSet a b n` for positive coefficients `0 < a` and `0 < b`. -/
theorem finite_twoVarSolSet {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (twoVarSolSet a b n).Finite := by
  rw [← coe_twoVarSolFinset_of_pos ha hb n]; exact Finset.finite_toSet _

/-- Number of nonnegative integer solutions `(x, y)` to `a * x + b * y = n`. -/
noncomputable def twoVarSolCount (a b n : ℕ) : ℕ := (twoVarSolSet a b n).ncard

theorem twoVarSolCount_def (a b n : ℕ) : twoVarSolCount a b n = (twoVarSolSet a b n).ncard := by
  rfl

/-- For `0 < a` and `0 < b`, `twoVarSolCount a b n` equals `#(twoVarSolFinset a b n)`. -/
theorem twoVarSolCount_eq_card_finset {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    twoVarSolCount a b n = #(twoVarSolFinset a b n) := by
  rw [twoVarSolCount_def, ← coe_twoVarSolFinset_of_pos ha hb n, Set.ncard_coe_finset]

/-- For `0 < a` and `0 < b`, `(0, 0)` is the unique nonnegative solution to `a * x + b * y = 0`. -/
theorem twoVarSolCount_zero_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    twoVarSolCount a b 0 = 1 := by
  rw [twoVarSolCount_eq_card_finset ha hb]
  have hfin : twoVarSolFinset a b 0 = {(0, 0)} := by
    ext ⟨x, y⟩; simp only [mem_twoVarSolFinset_iff_of_pos ha hb, Finset.mem_singleton,
      Prod.mk.injEq, Nat.add_eq_zero_iff, mul_eq_zero]; omega
  simp [hfin]

/-- Symmetry of `twoVarSolCount` in its two coefficients `a` and `b`. -/
theorem twoVarSolCount_comm (a b n : ℕ) : twoVarSolCount a b n = twoVarSolCount b a n := by
  rw [twoVarSolCount_def, twoVarSolCount_def]
  have himg : Prod.swap '' twoVarSolSet a b n = twoVarSolSet b a n := by
    ext ⟨x, y⟩; simp only [Set.mem_image, Prod.exists, mem_twoVarSolSet_iff, Prod.swap_prod_mk,
      Prod.mk.injEq]
    exact ⟨fun ⟨u, v, huv, hx, hy⟩ ↦ by subst hx hy; omega, fun hxy ↦ ⟨y, x, by omega, rfl, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Prod.swap_injective]

/-- Scaling invariance of `twoVarSolCount` by any positive common factor `0 < u`. -/
theorem twoVarSolCount_mul {a b n u : ℕ} (hu : 0 < u) :
    twoVarSolCount (u * a) (u * b) (u * n) = twoVarSolCount a b n := by
  rw [twoVarSolCount_def, twoVarSolCount_def]
  congr 1; ext ⟨x, y⟩; simp only [mem_twoVarSolSet_iff]
  have hfactor : u * a * x + u * b * y = u * (a * x + b * y) := by ring
  rw [hfactor, Nat.mul_right_inj hu.ne']

/-- Exact division reduction of `twoVarSolCount` by any positive common divisor `0 < u`. -/
theorem twoVarSolCount_div_of_dvd {a b n u : ℕ} (hu : 0 < u)
    (ha : u ∣ a) (hb : u ∣ b) (hn : u ∣ n) :
    twoVarSolCount a b n = twoVarSolCount (a / u) (b / u) (n / u) := by
  have h := twoVarSolCount_mul (a := a / u) (b := b / u) (n := n / u) hu
  rwa [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb, Nat.mul_div_cancel' hn] at h

/-- Divisibility obstruction: if `d` divides `a` and `b` but not `n`, then `a * x + b * y = n` has
zero nonnegative solutions. -/
theorem twoVarSolCount_eq_zero_of_not_dvd {a b n d : ℕ}
    (ha : d ∣ a) (hb : d ∣ b) (hn : ¬ d ∣ n) : twoVarSolCount a b n = 0 := by
  rw [twoVarSolCount_def]
  have hempty : twoVarSolSet a b n = ∅ := by
    ext ⟨x, y⟩; simp only [mem_twoVarSolSet_iff, Set.mem_empty_iff_false, iff_false]
    exact fun hxy ↦ hn (hxy ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))
  simp [hempty]

/-- Greatest-common-divisor obstruction: if `¬ Nat.gcd a b ∣ n`, then `twoVarSolCount a b n = 0`. -/
theorem twoVarSolCount_eq_zero_of_not_gcd_dvd {a b n : ℕ} (hn : ¬ Nat.gcd a b ∣ n) :
    twoVarSolCount a b n = 0 :=
  twoVarSolCount_eq_zero_of_not_dvd (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b) hn

/-- For `0 < a` and `0 < b`, `0 < twoVarSolCount a b n` holds if and only if `twoVarSolSet a b n`
is nonempty. -/
theorem twoVarSolCount_pos_iff_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} :
    0 < twoVarSolCount a b n ↔ (twoVarSolSet a b n).Nonempty := by
  rw [twoVarSolCount_def]; exact Set.ncard_pos (finite_twoVarSolSet ha hb n)

/-- Bridge between `twoVarSolCount a b n` and Sylvester's denumerant `Nat.denumerant ![a, b] n`. -/
theorem twoVarSolCount_eq_denumerant (a b n : ℕ) :
    twoVarSolCount a b n = Nat.denumerant ![a, b] n := by
  rw [twoVarSolCount_def, Nat.denumerant_def]
  let f : ℕ × ℕ → Fin 2 → ℕ := fun s ↦ ![s.1, s.2]
  have hf : Function.Injective f := fun s₁ s₂ h ↦ Prod.ext (congr_fun h 0) (congr_fun h 1)
  have himg : f '' twoVarSolSet a b n = Nat.coinRepSet ![a, b] n := by
    ext x
    rw [Set.mem_image, Nat.mem_coinRepSet_iff, Fin.sum_univ_two]
    constructor
    · rintro ⟨⟨u, v⟩, huv, rfl⟩
      rw [mem_twoVarSolSet_iff] at huv
      exact_mod_cast huv
    · intro hsum
      refine ⟨(x 0, x 1), ?_, ?_⟩
      · rw [mem_twoVarSolSet_iff]
        exact_mod_cast hsum
      · ext i; fin_cases i <;> rfl
  rw [← himg, Set.ncard_image_of_injective _ hf]

private theorem multiset_eq_replicate_add_of_subset_pair {m : Multiset ℕ} {a b : ℕ} (hab : a ≠ b)
    (hm : ∀ i ∈ m, i ∈ ({a, b} : Finset ℕ)) :
    Multiset.replicate (m.count a) a + Multiset.replicate (m.count b) b = m := by
  rw [Multiset.ext]; intro z
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  rcases eq_or_ne a z with rfl | haz
  · simp [hab.symm]
  · rcases eq_or_ne b z with rfl | hbz
    · simp [haz]
    · have hnot : z ∉ m := fun hz ↦ by have hmem := hm z hz; simp [haz.symm, hbz.symm] at hmem
      simp [haz, hbz, Multiset.count_eq_zero_of_notMem hnot]

/-- Explicit equivalence between nonnegative integer solutions `(x, y)` of `a * x + b * y = n` and
partitions of `n` with parts restricted to `{a, b}` when `0 < a`, `0 < b`, and `a ≠ b`. -/
def twoVarSolEquivRestrictedPartition {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (n : ℕ) :
    twoVarSolFinset a b n ≃ Nat.Partition.restricted n (· ∈ ({a, b} : Finset ℕ)) where
  toFun s :=
    ⟨⟨Multiset.replicate s.1.1 a + Multiset.replicate s.1.2 b,
      fun hi ↦ (Multiset.mem_add.mp hi).elim
        (fun hia ↦ (Multiset.eq_of_mem_replicate hia).symm ▸ ha)
        (fun hib ↦ (Multiset.eq_of_mem_replicate hib).symm ▸ hb),
      by
        have hs := (mem_twoVarSolFinset_iff_of_pos ha hb).mp s.2
        rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
          smul_eq_mul]
        linarith⟩,
      mem_partition_restricted_iff.mpr fun i hi ↦ (Multiset.mem_add.mp hi).elim
        (fun hia ↦ by simp [Multiset.eq_of_mem_replicate hia])
        (fun hib ↦ by simp [Multiset.eq_of_mem_replicate hib])⟩
  invFun p :=
    ⟨(p.1.parts.count a, p.1.parts.count b), by
      rw [mem_twoVarSolFinset_iff_of_pos ha hb]
      have hparts := multiset_eq_replicate_add_of_subset_pair hab
        (mem_partition_restricted_iff.mp p.2)
      have hsum : (Multiset.replicate (p.1.parts.count a) a +
          Multiset.replicate (p.1.parts.count b) b).sum = n := by rw [hparts, p.1.parts_sum]
      rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
        smul_eq_mul] at hsum
      linarith⟩
  left_inv s := by ext <;> simp [Multiset.count_replicate, hab, hab.symm]
  right_inv p := by
    ext1; apply Nat.Partition.ext
    exact multiset_eq_replicate_add_of_subset_pair hab (mem_partition_restricted_iff.mp p.2)

@[simp, grind =]
theorem twoVarSolEquivRestrictedPartition_apply_parts {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (n : ℕ) (s : twoVarSolFinset a b n) :
    ((twoVarSolEquivRestrictedPartition ha hb hab n s) : n.Partition).parts =
      Multiset.replicate s.1.1 a + Multiset.replicate s.1.2 b := by rfl

@[simp, grind =]
theorem twoVarSolEquivRestrictedPartition_symm_apply_coe {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (n : ℕ) (p : Nat.Partition.restricted n (· ∈ ({a, b} : Finset ℕ))) :
    ((twoVarSolEquivRestrictedPartition ha hb hab n).symm p : ℕ × ℕ) =
      (p.1.parts.count a, p.1.parts.count b) := by rfl

/-- For distinct positive integers `a ≠ b`, `twoVarSolCount a b n` equals
`restrictedPartitionCount {a, b} n`. -/
theorem twoVarSolCount_eq_restrictedPartitionCount {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (n : ℕ) : twoVarSolCount a b n = restrictedPartitionCount {a, b} n := by
  rw [twoVarSolCount_eq_card_finset ha hb, restrictedPartitionCount_def]
  exact Finset.card_eq_of_equiv (twoVarSolEquivRestrictedPartition ha hb hab n)

/-- Sharpness of `a ≠ b`: for `a = b = 1` and `n = 2` (with `\gcd(1, 1) = 1`),
`twoVarSolCount 1 1 2 = 3` whereas `restrictedPartitionCount {1, 1} 2 = 1`. -/
theorem twoVarSolCount_one_one_two_ne_restrictedPartitionCount :
    twoVarSolCount 1 1 2 = 3 ∧ restrictedPartitionCount {1, 1} 2 = 1 ∧
      twoVarSolCount 1 1 2 ≠ restrictedPartitionCount {1, 1} 2 := by
  have hsol : twoVarSolCount 1 1 2 = 3 := by
    rw [twoVarSolCount_eq_card_finset (by decide) (by decide)]; decide
  have hpart : restrictedPartitionCount {1, 1} 2 = 1 := by
    rw [restrictedPartitionCount_def]
    have huniq : Nat.Partition.restricted 2 (· ∈ ({1, 1} : Finset ℕ)) =
        {⟨{1, 1}, by simp, by decide⟩} := by
      ext π; rw [mem_partition_restricted_iff, Finset.mem_singleton, Nat.Partition.ext_iff]
      refine ⟨fun hπ ↦ ?_, fun hparts i hi ↦ by rw [hparts] at hi; simpa using hi⟩
      have hrep : π.parts = Multiset.replicate (Multiset.card π.parts) 1 :=
        Multiset.eq_replicate_card.mpr fun i hi ↦ by simpa using hπ i hi
      have hcard : Multiset.card π.parts = 2 := by
        have hs := π.parts_sum; rwa [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      rw [hrep, hcard]; rfl
    rw [huniq, Finset.card_singleton]
  exact ⟨hsol, hpart, by omega⟩

/-! ### Three-variable McNugget / Frobenius equations, slices, and partition bridge -/

/-- Set of nonnegative integer triples `(x, y, z)` satisfying `p * x + q * y + l * z = n`. -/
def threeVarSolSet (p q l n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {s | p * s.1 + q * s.2.1 + l * s.2.2 = n}

theorem threeVarSolSet_def (p q l n : ℕ) :
    threeVarSolSet p q l n = {s | p * s.1 + q * s.2.1 + l * s.2.2 = n} := by rfl

@[simp, grind =]
theorem mem_threeVarSolSet_iff {p q l n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ threeVarSolSet p q l n ↔ p * s.1 + q * s.2.1 + l * s.2.2 = n := by rfl

/-- `n` is a McNugget number of order `3` associated with `(p, q, l)` if there exists a nonnegative
integer triple `(x, y, z)` satisfying `p * x + q * y + l * z = n`. -/
def IsMcNuggetThree (p q l n : ℕ) : Prop := (threeVarSolSet p q l n).Nonempty

theorem isMcNuggetThree_def (p q l n : ℕ) :
    IsMcNuggetThree p q l n = (threeVarSolSet p q l n).Nonempty := by rfl

@[simp, grind =]
theorem isMcNuggetThree_iff {p q l n : ℕ} :
    IsMcNuggetThree p q l n ↔ ∃ x y z : ℕ, p * x + q * y + l * z = n := by
  rw [isMcNuggetThree_def]
  exact ⟨fun ⟨⟨x, y, z⟩, h⟩ ↦ ⟨x, y, z, h⟩, fun ⟨x, y, z, h⟩ ↦ ⟨(x, y, z), h⟩⟩

/-- Equivalence between `IsMcNuggetThree p q l n` and membership in
`AddSubmonoid.closure ({p, q, l} : Set ℕ)`. -/
theorem isMcNuggetThree_iff_mem_closure {p q l n : ℕ} :
    IsMcNuggetThree p q l n ↔ n ∈ AddSubmonoid.closure ({p, q, l} : Set ℕ) := by
  rw [isMcNuggetThree_iff]
  refine ⟨?_, fun hn ↦ AddSubmonoid.closure_induction ?_ ⟨0, 0, 0, by simp⟩ ?_ hn⟩
  · rintro ⟨x, y, z, rfl⟩
    have hp0 : p ∈ AddSubmonoid.closure ({p, q, l} : Set ℕ) := AddSubmonoid.subset_closure (by simp)
    have hq0 : q ∈ AddSubmonoid.closure ({p, q, l} : Set ℕ) := AddSubmonoid.subset_closure (by simp)
    have hl0 : l ∈ AddSubmonoid.closure ({p, q, l} : Set ℕ) := AddSubmonoid.subset_closure (by simp)
    have hp : p * x ∈ AddSubmonoid.closure ({p, q, l} : Set ℕ) := by
      simpa only [smul_eq_mul, mul_comm] using nsmul_mem hp0 x
    have hq : q * y ∈ AddSubmonoid.closure ({p, q, l} : Set ℕ) := by
      simpa only [smul_eq_mul, mul_comm] using nsmul_mem hq0 y
    have hl : l * z ∈ AddSubmonoid.closure ({p, q, l} : Set ℕ) := by
      simpa only [smul_eq_mul, mul_comm] using nsmul_mem hl0 z
    exact add_mem (add_mem hp hq) hl
  · rintro m (rfl | rfl | rfl)
    exacts [⟨1, 0, 0, by simp⟩, ⟨0, 1, 0, by simp⟩, ⟨0, 0, 1, by simp⟩]
  · rintro u v _ _ ⟨x₁, y₁, z₁, h₁⟩ ⟨x₂, y₂, z₂, h₂⟩
    exact ⟨x₁ + x₂, y₁ + y₂, z₁ + z₂, by linear_combination h₁ + h₂⟩

/-- Finite set of bounded triples `(x, y, z) ∈ [0, n]³` solving `p * x + q * y + l * z = n`. -/
def threeVarSolFinset (p q l n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
    (fun s ↦ p * s.1 + q * s.2.1 + l * s.2.2 = n)

theorem threeVarSolFinset_def (p q l n : ℕ) :
    threeVarSolFinset p q l n =
      ((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1)))).filter
        (fun s ↦ p * s.1 + q * s.2.1 + l * s.2.2 = n) := by rfl

@[simp, grind =]
theorem mem_threeVarSolFinset_iff {p q l n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ threeVarSolFinset p q l n ↔
      s.1 < n + 1 ∧ s.2.1 < n + 1 ∧ s.2.2 < n + 1 ∧ p * s.1 + q * s.2.1 + l * s.2.2 = n := by
  simp [threeVarSolFinset_def, and_assoc]

/-- For `0 < p`, `0 < q`, and `0 < l`, `threeVarSolFinset p q l n` contains every nonnegative
solution triple `(x, y, z)` of `p * x + q * y + l * z = n`. -/
theorem mem_threeVarSolFinset_iff_of_pos {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l)
    {n : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ threeVarSolFinset p q l n ↔ p * s.1 + q * s.2.1 + l * s.2.2 = n := by
  rw [mem_threeVarSolFinset_iff]; refine ⟨fun h ↦ h.2.2.2, fun h ↦ ?_⟩
  have hx := Nat.le_mul_of_pos_left s.1 hp
  have hy := Nat.le_mul_of_pos_left s.2.1 hq
  have hz := Nat.le_mul_of_pos_left s.2.2 hl
  exact ⟨by omega, by omega, by omega, h⟩

/-- Coercion from `threeVarSolFinset p q l n` to `Set (ℕ × ℕ × ℕ)` equals `threeVarSolSet p q l n`
when `0 < p`, `0 < q`, and `0 < l`. -/
theorem coe_threeVarSolFinset_of_pos {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l) (n : ℕ) :
    (threeVarSolFinset p q l n : Set (ℕ × ℕ × ℕ)) = threeVarSolSet p q l n := by
  ext s; simp [mem_threeVarSolFinset_iff_of_pos hp hq hl]

/-- Finiteness of `threeVarSolSet p q l n` for `0 < p`, `0 < q`, and `0 < l`. -/
theorem finite_threeVarSolSet {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l) (n : ℕ) :
    (threeVarSolSet p q l n).Finite := by
  rw [← coe_threeVarSolFinset_of_pos hp hq hl n]; exact Finset.finite_toSet _

/-- Number `N(p, q, l, n)` of nonnegative integer triples `(x, y, z)` satisfying
`p * x + q * y + l * z = n`. -/
noncomputable def threeVarSolCount (p q l n : ℕ) : ℕ := (threeVarSolSet p q l n).ncard

theorem threeVarSolCount_def (p q l n : ℕ) :
    threeVarSolCount p q l n = (threeVarSolSet p q l n).ncard := by rfl

/-- For `0 < p`, `0 < q`, and `0 < l`, `threeVarSolCount p q l n` equals
`#(threeVarSolFinset p q l n)`. -/
theorem threeVarSolCount_eq_card_finset {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l)
    (n : ℕ) : threeVarSolCount p q l n = #(threeVarSolFinset p q l n) := by
  rw [threeVarSolCount_def, ← coe_threeVarSolFinset_of_pos hp hq hl n, Set.ncard_coe_finset]

/-- For `0 < p`, `0 < q`, and `0 < l`, `(0, 0, 0)` is the unique nonnegative solution to
`p * x + q * y + l * z = 0`. -/
theorem threeVarSolCount_zero_of_pos {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l) :
    threeVarSolCount p q l 0 = 1 := by
  rw [threeVarSolCount_eq_card_finset hp hq hl]
  have hfin : threeVarSolFinset p q l 0 = {(0, 0, 0)} := by
    ext ⟨x, y, z⟩; simp only [mem_threeVarSolFinset_iff_of_pos hp hq hl, Finset.mem_singleton,
      Prod.mk.injEq, Nat.add_eq_zero_iff, mul_eq_zero]; omega
  simp [hfin]

/-- For `0 < p`, `0 < q`, and `0 < l`, `0 < threeVarSolCount p q l n` holds if and only if
`IsMcNuggetThree p q l n`. -/
theorem threeVarSolCount_pos_iff_of_pos {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l)
    {n : ℕ} : 0 < threeVarSolCount p q l n ↔ IsMcNuggetThree p q l n := by
  rw [threeVarSolCount_def, isMcNuggetThree_def]
  exact Set.ncard_pos (finite_threeVarSolSet hp hq hl n)

/-- Bridge between `threeVarSolCount p q l n` and Sylvester's denumerant
`Nat.denumerant ![p, q, l] n`. -/
theorem threeVarSolCount_eq_denumerant (p q l n : ℕ) :
    threeVarSolCount p q l n = Nat.denumerant ![p, q, l] n := by
  rw [threeVarSolCount_def, Nat.denumerant_def]
  let f : ℕ × ℕ × ℕ → Fin 3 → ℕ := fun s ↦ ![s.1, s.2.1, s.2.2]
  have hf : Function.Injective f :=
    fun s₁ s₂ h ↦ Prod.ext (congr_fun h 0) (Prod.ext (congr_fun h 1) (congr_fun h 2))
  have himg : f '' threeVarSolSet p q l n = Nat.coinRepSet ![p, q, l] n := by
    ext x
    rw [Set.mem_image, Nat.mem_coinRepSet_iff, Fin.sum_univ_three]
    constructor
    · rintro ⟨⟨u, v, w⟩, huvw, rfl⟩
      rw [mem_threeVarSolSet_iff] at huvw
      exact_mod_cast huvw
    · intro hsum
      refine ⟨(x 0, x 1, x 2), ?_, ?_⟩
      · rw [mem_threeVarSolSet_iff]
        change (p : ℤ) * (x 0 : ℤ) + (q : ℤ) * (x 1 : ℤ) + (l : ℤ) * (x 2 : ℤ) = (n : ℤ) at hsum
        exact_mod_cast hsum
      · ext i; fin_cases i <;> rfl
  rw [← himg, Set.ncard_image_of_injective _ hf]

/-- Slice finset `S(l * z)` consisting of bounded nonnegative triples `(x, y, z)` with fixed third
coordinate `z` satisfying `p * x + q * y + l * z = n`. -/
def threeVarSliceFinset (p q l n z : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ {z})).filter
    (fun s ↦ p * s.1 + q * s.2.1 + l * s.2.2 = n)

theorem threeVarSliceFinset_def (p q l n z : ℕ) :
    threeVarSliceFinset p q l n z =
      ((Finset.range (n + 1)) ×ˢ ((Finset.range (n + 1)) ×ˢ {z})).filter
        (fun s ↦ p * s.1 + q * s.2.1 + l * s.2.2 = n) := by rfl

@[simp, grind =]
theorem mem_threeVarSliceFinset_iff {p q l n z : ℕ} {s : ℕ × ℕ × ℕ} :
    s ∈ threeVarSliceFinset p q l n z ↔
      s.1 < n + 1 ∧ s.2.1 < n + 1 ∧ s.2.2 = z ∧ p * s.1 + q * s.2.1 + l * s.2.2 = n := by
  rcases s with ⟨x, y, w⟩; simp [threeVarSliceFinset_def, and_assoc, eq_comm]

/-- For `0 < p` and `0 < q`, `s ∈ threeVarSliceFinset p q l n z` holds if and only if `s.2.2 = z`
and `p * s.1 + q * s.2.1 + l * z = n`. -/
theorem mem_threeVarSliceFinset_iff_of_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {l n z : ℕ}
    {s : ℕ × ℕ × ℕ} :
    s ∈ threeVarSliceFinset p q l n z ↔ s.2.2 = z ∧ p * s.1 + q * s.2.1 + l * z = n := by
  rw [mem_threeVarSliceFinset_iff]
  refine ⟨fun ⟨_, _, hz, hs⟩ ↦ ⟨hz, hz ▸ hs⟩, fun ⟨hz, hs⟩ ↦ ?_⟩
  have hx := Nat.le_mul_of_pos_left s.1 hp
  have hy := Nat.le_mul_of_pos_left s.2.1 hq
  exact ⟨by omega, by omega, hz, hz.symm ▸ hs⟩

/-- When `0 < l`, `threeVarSliceFinset p q l n z` coincides with filtering
`threeVarSolFinset p q l n` by `s.2.2 = z`. -/
theorem threeVarSliceFinset_eq_filter_of_pos {p q l : ℕ} (hl : 0 < l) (n z : ℕ) :
    threeVarSliceFinset p q l n z = (threeVarSolFinset p q l n).filter (fun s ↦ s.2.2 = z) := by
  ext ⟨x, y, w⟩
  simp only [mem_threeVarSliceFinset_iff, Finset.mem_filter, mem_threeVarSolFinset_iff]
  refine ⟨fun ⟨hx, hy, hw, hsum⟩ ↦ ?_, fun ⟨⟨hx, hy, _, hsum⟩, hw⟩ ↦ ⟨hx, hy, hw, hsum⟩⟩
  have hwl := Nat.le_mul_of_pos_left w hl
  exact ⟨⟨hx, hy, by omega, hsum⟩, hw⟩

/-- When `0 < p`, `0 < q`, and `l * z ≤ n`, the cardinality of the slice at `z` equals the
two-variable solution count `twoVarSolCount p q (n - l * z)`. -/
theorem card_threeVarSliceFinset_of_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {l n z : ℕ}
    (hlz : l * z ≤ n) :
    #(threeVarSliceFinset p q l n z) = twoVarSolCount p q (n - l * z) := by
  rw [twoVarSolCount_eq_card_finset hp hq]
  refine Finset.card_bij (fun s _ ↦ (s.1, s.2.1)) ?_ ?_ ?_
  · intro ⟨x, y, w⟩ hs
    rw [mem_threeVarSliceFinset_iff_of_pos hp hq] at hs; rw [mem_twoVarSolFinset_iff_of_pos hp hq]
    dsimp only at hs ⊢; omega
  · intro ⟨x₁, y₁, w₁⟩ hs₁ ⟨x₂, y₂, w₂⟩ hs₂ heq
    rw [mem_threeVarSliceFinset_iff_of_pos hp hq] at hs₁ hs₂; simp only [Prod.mk.injEq] at heq ⊢
    dsimp only at hs₁ hs₂; exact ⟨heq.1, heq.2, hs₁.1.trans hs₂.1.symm⟩
  · intro ⟨x, y⟩ hs; rw [mem_twoVarSolFinset_iff_of_pos hp hq] at hs
    refine ⟨(x, y, z), ?_, rfl⟩; rw [mem_threeVarSliceFinset_iff_of_pos hp hq]
    dsimp only at hs ⊢; exact ⟨rfl, by omega⟩

/-- Exhaustive slice decomposition: for `0 < p`, `0 < q`, and `0 < l`, `threeVarSolFinset p q l n`
is the disjoint union of `threeVarSliceFinset p q l n z` over `0 ≤ z ≤ n / l`. -/
theorem threeVarSolFinset_eq_biUnion_slices {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l)
    (n : ℕ) : threeVarSolFinset p q l n =
      (Finset.range (n / l + 1)).biUnion (threeVarSliceFinset p q l n) := by
  ext ⟨x, y, z⟩
  simp only [mem_threeVarSolFinset_iff_of_pos hp hq hl, Finset.mem_biUnion, Finset.mem_range,
    mem_threeVarSliceFinset_iff_of_pos hp hq]
  refine ⟨fun hsum ↦ ?_, fun ⟨_, _, rfl, hsum⟩ ↦ hsum⟩
  have hlz : l * z ≤ n := by omega
  exact ⟨z, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hl).mpr (by simpa [mul_comm] using hlz)),
    rfl, hsum⟩

/-- Order-reduction summation identity: for `0 < p`, `0 < q`, and `0 < l`,
`threeVarSolCount p q l n` equals the sum of `twoVarSolCount p q (n - l * z)` over
`0 ≤ z ≤ n / l`. -/
theorem threeVarSolCount_eq_sum_twoVarSolCount {p q l : ℕ} (hp : 0 < p) (hq : 0 < q) (hl : 0 < l)
    (n : ℕ) :
    threeVarSolCount p q l n = ∑ z ∈ Finset.range (n / l + 1), twoVarSolCount p q (n - l * z) := by
  rw [threeVarSolCount_eq_card_finset hp hq hl, threeVarSolFinset_eq_biUnion_slices hp hq hl,
    Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hz
    exact card_threeVarSliceFinset_of_le hp hq
      ((Nat.mul_le_mul_left l hz).trans (Nat.mul_div_le n l))
  · intro z₁ _ z₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro s hs₁ hs₂
    rw [mem_threeVarSliceFinset_iff_of_pos hp hq] at hs₁ hs₂; exact hne (hs₁.1.symm.trans hs₂.1)

private theorem multiset_eq_replicate_add_three_of_subset {m : Multiset ℕ} {a b c : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hm : ∀ i ∈ m, i ∈ ({a, b, c} : Finset ℕ)) :
    Multiset.replicate (m.count a) a + Multiset.replicate (m.count b) b +
        Multiset.replicate (m.count c) c = m := by
  rw [Multiset.ext]; intro z
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate,
    Multiset.count_replicate]
  rcases eq_or_ne a z with rfl | haz
  · simp [hab.symm, hac.symm]
  · rcases eq_or_ne b z with rfl | hbz
    · simp [haz, hbc.symm]
    · rcases eq_or_ne c z with rfl | hcz
      · simp [haz, hbz]
      · have hnot : z ∉ m := fun hz ↦ by
          have hmem := hm z hz; simp [haz.symm, hbz.symm, hcz.symm] at hmem
        simp [haz, hbz, hcz, Multiset.count_eq_zero_of_notMem hnot]

/-- Explicit equivalence between nonnegative integer solutions `(x, y, z)` of
`a * x + b * y + c * z = n` and partitions of `n` with parts restricted to `{a, b, c}` for pairwise
distinct positive integers `a, b, c`. -/
def threeVarSolEquivRestrictedPartition {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (n : ℕ) :
    threeVarSolFinset a b c n ≃ Nat.Partition.restricted n (· ∈ ({a, b, c} : Finset ℕ)) where
  toFun s :=
    ⟨⟨Multiset.replicate s.1.1 a + Multiset.replicate s.1.2.1 b + Multiset.replicate s.1.2.2 c,
      fun hi ↦ (Multiset.mem_add.mp hi).elim
        (fun h ↦ (Multiset.mem_add.mp h).elim (fun h₁ ↦ (Multiset.eq_of_mem_replicate h₁).symm ▸ ha)
          (fun h₂ ↦ (Multiset.eq_of_mem_replicate h₂).symm ▸ hb))
        (fun h₃ ↦ (Multiset.eq_of_mem_replicate h₃).symm ▸ hc),
      by
        have hs := (mem_threeVarSolFinset_iff_of_pos ha hb hc).mp s.2
        rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
          Multiset.sum_replicate, smul_eq_mul, smul_eq_mul, smul_eq_mul]; linarith⟩,
      mem_partition_restricted_iff.mpr fun i hi ↦ (Multiset.mem_add.mp hi).elim
        (fun h ↦ (Multiset.mem_add.mp h).elim (fun h₁ ↦ by simp [Multiset.eq_of_mem_replicate h₁])
          (fun h₂ ↦ by simp [Multiset.eq_of_mem_replicate h₂]))
        (fun h₃ ↦ by simp [Multiset.eq_of_mem_replicate h₃])⟩
  invFun p :=
    ⟨(p.1.parts.count a, p.1.parts.count b, p.1.parts.count c), by
      rw [mem_threeVarSolFinset_iff_of_pos ha hb hc]
      have hparts := multiset_eq_replicate_add_three_of_subset hab hac hbc
        (mem_partition_restricted_iff.mp p.2)
      have hsum : (Multiset.replicate (p.1.parts.count a) a +
          Multiset.replicate (p.1.parts.count b) b +
          Multiset.replicate (p.1.parts.count c) c).sum = n := by rw [hparts, p.1.parts_sum]
      rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
        Multiset.sum_replicate, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hsum; linarith⟩
  left_inv s := by
    ext <;> simp [Multiset.count_replicate, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
  right_inv p := by
    ext1; apply Nat.Partition.ext
    exact multiset_eq_replicate_add_three_of_subset hab hac hbc
      (mem_partition_restricted_iff.mp p.2)

@[simp, grind =]
theorem threeVarSolEquivRestrictedPartition_apply_parts {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (n : ℕ)
    (s : threeVarSolFinset a b c n) :
    ((threeVarSolEquivRestrictedPartition ha hb hc hab hac hbc n s) : n.Partition).parts =
      Multiset.replicate s.1.1 a + Multiset.replicate s.1.2.1 b +
        Multiset.replicate s.1.2.2 c := by rfl

@[simp, grind =]
theorem threeVarSolEquivRestrictedPartition_symm_apply_coe {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (n : ℕ)
    (p : Nat.Partition.restricted n (· ∈ ({a, b, c} : Finset ℕ))) :
    ((threeVarSolEquivRestrictedPartition ha hb hc hab hac hbc n).symm p : ℕ × ℕ × ℕ) =
      (p.1.parts.count a, p.1.parts.count b, p.1.parts.count c) := by rfl

/-- For pairwise distinct positive integers `a, b, c`, `threeVarSolCount a b c n` equals
`restrictedPartitionCount {a, b, c} n`. -/
theorem threeVarSolCount_eq_restrictedPartitionCount {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (n : ℕ) :
    threeVarSolCount a b c n = restrictedPartitionCount {a, b, c} n := by
  rw [threeVarSolCount_eq_card_finset ha hb hc, restrictedPartitionCount_def]
  exact Finset.card_eq_of_equiv (threeVarSolEquivRestrictedPartition ha hb hc hab hac hbc n)

/-- Duplicate-part separation witness `(a, b, c, n) = (2, 2, 3, 4)` (`0 < 2 ≤ 2 ≤ 3` and
`\gcd(2, 2, 3) = 1`): `threeVarSolCount 2 2 3 4 = 3` whereas
`restrictedPartitionCount {2, 2, 3} 4 = 1`. -/
theorem threeVarSolCount_two_two_three_four_ne_restrictedPartitionCount :
    threeVarSolCount 2 2 3 4 = 3 ∧ restrictedPartitionCount {2, 2, 3} 4 = 1 ∧
      threeVarSolCount 2 2 3 4 ≠ restrictedPartitionCount {2, 2, 3} 4 := by
  have hsol : threeVarSolCount 2 2 3 4 = 3 := by
    rw [threeVarSolCount_eq_card_finset (by decide) (by decide) (by decide)]; decide
  have hpart : restrictedPartitionCount {2, 2, 3} 4 = 1 := by
    have hset : ({2, 2, 3} : Finset ℕ) = {2, 3} := by decide
    rw [hset, ← twoVarSolCount_eq_restrictedPartitionCount (by decide) (by decide) (by decide),
      twoVarSolCount_eq_card_finset (by decide) (by decide)]
    decide
  exact ⟨hsol, hpart, by omega⟩

/-! ### Sylvester Frobenius dichotomy, non-representable count, and `(9, 20)` McNugget theorem -/

/-- Sylvester's two-variable Frobenius number theorem: for coprime integers `a₁ > 1` and `a₂ > 1`,
the Frobenius number of `{a₁, a₂}` is `a₁ * a₂ - a₁ - a₂`. -/
theorem sylvester_frobeniusNumber {a₁ a₂ : ℕ} (hcop : Nat.Coprime a₁ a₂) (ha₁ : 1 < a₁)
    (ha₂ : 1 < a₂) : FrobeniusNumber (a₁ * a₂ - a₁ - a₂) {a₁, a₂} :=
  frobeniusNumber_pair hcop ha₁ ha₂

/-- Equivalent `(a₁ - 1) * (a₂ - 1) - 1` form of Sylvester's two-variable Frobenius number
theorem for coprime integers `a₁ > 1` and `a₂ > 1`. -/
theorem sylvester_frobeniusNumber_eq_sub_one_mul {a₁ a₂ : ℕ} (hcop : Nat.Coprime a₁ a₂)
    (ha₁ : 1 < a₁) (ha₂ : 1 < a₂) : FrobeniusNumber ((a₁ - 1) * (a₂ - 1) - 1) {a₁, a₂} := by
  have hmul : (a₁ - 1) * (a₂ - 1) + (a₁ + a₂) = a₁ * a₂ + 1 := by
    have h1 : 1 ≤ a₁ := ha₁.le; have h2 : 1 ≤ a₂ := ha₂.le; zify [h1, h2]; ring
  have heq : (a₁ - 1) * (a₂ - 1) - 1 = a₁ * a₂ - a₁ - a₂ := by omega
  exact heq ▸ sylvester_frobeniusNumber hcop ha₁ ha₂

/-- Sylvester's complementary pair dichotomy: for coprime `m > 1` and `n > 1` and any
`k ≤ (m - 1) * (n - 1) - 1`, exactly one of `k` and `(m - 1) * (n - 1) - 1 - k` belongs to
`AddSubmonoid.closure ({m, n} : Set ℕ)`. -/
theorem xor_mem_closure_pair {m n k : ℕ} (hcop : Nat.Coprime m n) (hm : 1 < m) (hn : 1 < n)
    (hk : k ≤ (m - 1) * (n - 1) - 1) :
    Xor (k ∈ AddSubmonoid.closure ({m, n} : Set ℕ))
      ((m - 1) * (n - 1) - 1 - k ∈ AddSubmonoid.closure ({m, n} : Set ℕ)) := by
  have hmn_le : m + n ≤ m * n := by nlinarith
  have hmul : (m - 1) * (n - 1) + (m + n) = m * n + 1 := by
    have hm1 : 1 ≤ m := hm.le; have hn1 : 1 ≤ n := hn.le; zify [hm1, hn1]; ring
  have hg_eq : (m - 1) * (n - 1) - 1 = m * n - m - n := by omega
  have hg_int : (((m - 1) * (n - 1) - 1 : ℕ) : ℤ) = (m : ℤ) * n - m - n := by omega
  have hnot_both : ¬ (k ∈ AddSubmonoid.closure ({m, n} : Set ℕ) ∧
      (m - 1) * (n - 1) - 1 - k ∈ AddSubmonoid.closure ({m, n} : Set ℕ)) := by
    rintro ⟨hk_mem, hgk_mem⟩; have hsum := add_mem hk_mem hgk_mem
    rw [Nat.add_sub_cancel' hk, hg_eq] at hsum
    exact (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop hm hn)).1 hsum
  have hor : k ∈ AddSubmonoid.closure ({m, n} : Set ℕ) ∨
      (m - 1) * (n - 1) - 1 - k ∈ AddSubmonoid.closure ({m, n} : Set ℕ) := by
    have hn_pos : (0 : ℤ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
      simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab m n).symm
    let a : ℤ := ((k : ℤ) * Nat.gcdA m n) % (n : ℤ)
    have ha_nonneg : 0 ≤ a := Int.emod_nonneg _ hn_pos.ne'
    have ha_lt : a < n := Int.emod_lt_of_pos _ hn_pos
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (Int.mod_modEq ((k : ℤ) * Nat.gcdA m n) n)
    obtain ⟨b, hb⟩ : (n : ℤ) ∣ (k : ℤ) - (m : ℤ) * a :=
      ⟨(k : ℤ) * Nat.gcdB m n + (m : ℤ) * q, by linear_combination -(k : ℤ) * hbez + (m : ℤ) * hq⟩
    have hk_ab : (k : ℤ) = (m : ℤ) * a + (n : ℤ) * b := by linarith
    rcases le_or_gt 0 b with hb_nonneg | hb_neg
    · left; rw [AddSubmonoid.mem_closure_pair]; refine ⟨a.toNat, b.toNat, ?_⟩
      simp only [smul_eq_mul]; zify
      rw [Int.toNat_of_nonneg ha_nonneg, Int.toNat_of_nonneg hb_nonneg]; linarith
    · right; rw [AddSubmonoid.mem_closure_pair]
      let a' : ℤ := (n : ℤ) - 1 - a; let b' : ℤ := -1 - b
      have ha'_nonneg : 0 ≤ a' := by omega
      have hb'_nonneg : 0 ≤ b' := by omega
      refine ⟨a'.toNat, b'.toNat, ?_⟩; simp only [smul_eq_mul]; zify [hk]
      rw [hg_int, Int.toNat_of_nonneg ha'_nonneg, Int.toNat_of_nonneg hb'_nonneg]
      dsimp only [a', b']; linear_combination hk_ab
  exact hor.elim (fun h1 ↦ Or.inl ⟨h1, fun h2 ↦ hnot_both ⟨h1, h2⟩⟩)
    (fun h2 ↦ Or.inr ⟨h2, fun h1 ↦ hnot_both ⟨h1, h2⟩⟩)

/-- Exact finite-range count of non-representable nonnegative integers below the Sylvester
conductor `(m - 1) * (n - 1)` for coprime positive integers `m` and `n`. -/
theorem card_notMem_closure_pair_range {m n : ℕ}
    [DecidablePred (· ∈ AddSubmonoid.closure ({m, n} : Set ℕ))]
    (hcop : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) :
    #{k ∈ Finset.range ((m - 1) * (n - 1)) | k ∉ AddSubmonoid.closure ({m, n} : Set ℕ)} =
      (m - 1) * (n - 1) / 2 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1; · simp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1; · simp
  set N := (m - 1) * (n - 1)
  let P : ℕ → Prop := fun k ↦ k ∈ AddSubmonoid.closure ({m, n} : Set ℕ)
  have hbij : #{k ∈ Finset.range N | ¬ P k} = #{k ∈ Finset.range N | P k} := by
    refine Finset.card_bij (fun k _ ↦ N - 1 - k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      rcases xor_mem_closure_pair hcop hm1 hn1 (k := k) (by omega) with ⟨h1, -⟩ | ⟨h2, -⟩
      · exact absurd h1 hk.2
      · exact ⟨by omega, h2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨N - 1 - j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      rcases xor_mem_closure_pair hcop hm1 hn1 (k := j) (by omega) with ⟨-, hnot⟩ | ⟨-, hnot⟩
      · exact ⟨by omega, hnot⟩
      · exact absurd hj.2 hnot
  have hadd : #{k ∈ Finset.range N | P k} + #{k ∈ Finset.range N | ¬ P k} = N := by
    simpa [Finset.card_range] using
      (Finset.card_filter_add_card_filter_not P (s := Finset.range N))
  change #{k ∈ Finset.range N | ¬ P k} = N / 2
  omega

/-- Exact count of positive integers that cannot be expressed in the form `a * m + b * n` with
`a, b ∈ ℕ` for coprime positive integers `m` and `n`. -/
theorem ncard_pos_notMem_closure_pair {m n : ℕ} (hcop : Nat.Coprime m n) (hm : 0 < m)
    (hn : 0 < n) :
    Set.ncard {k : ℕ | 0 < k ∧ k ∉ AddSubmonoid.closure ({m, n} : Set ℕ)} =
      (m - 1) * (n - 1) / 2 := by
  classical
  have hcond := Nat.frobeniusConductor_pair hm hn hcop
  have hgcd : ({m, n} : Finset ℕ).gcd id = 1 := by
    simpa [Finset.gcd_insert, Finset.gcd_singleton, gcd_eq_nat_gcd] using hcop.gcd_eq_one
  have hset : {k : ℕ | 0 < k ∧ k ∉ AddSubmonoid.closure ({m, n} : Set ℕ)} =
      (({k ∈ Finset.range ((m - 1) * (n - 1)) |
          k ∉ AddSubmonoid.closure ({m, n} : Set ℕ)} : Finset ℕ) : Set ℕ) := by
    ext k; simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hk_not⟩ ↦ ⟨?_, hk_not⟩, fun ⟨_, hk_not⟩ ↦ ⟨?_, hk_not⟩⟩
    · by_contra hk_ge
      have hle : Nat.frobeniusConductor ({m, n} : Finset ℕ) ≤ k := by rw [hcond]; omega
      have hmem := Nat.mem_closure_of_ge_frobeniusConductor_of_gcd_eq_one hgcd hle
      rw [Finset.coe_insert, Finset.coe_singleton] at hmem; exact hk_not hmem
    · exact Nat.pos_of_ne_zero fun hk0 ↦ hk_not (hk0 ▸ zero_mem _)
  rw [hset, Set.ncard_coe_finset, card_notMem_closure_pair_range hcop hm hn]

/-- Exact-division parity guard for Sylvester's gap count: for coprime positive integers `m` and
`n`, `2 ∣ (m - 1) * (n - 1)` and twice the count of positive non-representable integers equals
`(m - 1) * (n - 1)`. -/
theorem two_mul_ncard_pos_notMem_closure_pair {m n : ℕ} (hcop : Nat.Coprime m n) (hm : 0 < m)
    (hn : 0 < n) :
    2 * Set.ncard {k : ℕ | 0 < k ∧ k ∉ AddSubmonoid.closure ({m, n} : Set ℕ)} =
      (m - 1) * (n - 1) := by
  rw [ncard_pos_notMem_closure_pair hcop hm hn]
  have hdvd : 2 ∣ (m - 1) * (n - 1) := by
    by_cases hm2 : 2 ∣ m
    · have hn2 : ¬ 2 ∣ n := fun hn2 ↦ by
        have h2 : 2 ∣ Nat.gcd m n := Nat.dvd_gcd hm2 hn2
        rw [hcop.gcd_eq_one] at h2; omega
      exact dvd_mul_of_dvd_right ⟨(n - 1) / 2, by omega⟩ (m - 1)
    · exact dvd_mul_of_dvd_left ⟨(m - 1) / 2, by omega⟩ (n - 1)
  exact Nat.mul_div_cancel' hdvd

/-- Classical `(9, 20)` Chicken McNugget theorem: `151` is the Frobenius number of `{9, 20}`. -/
theorem frobeniusNumber_nine_twenty : FrobeniusNumber 151 {9, 20} :=
  frobeniusNumber_pair (m := 9) (n := 20) (by decide) (by decide) (by decide)

/-! ### Two-variable integer linear Diophantine equations -/

/-- Bézout solvability criterion: the integer linear Diophantine equation `p * x + q * y = r` has
an integer solution `(x, y)` if and only if `(Int.gcd p q : ℤ)` divides `r`. -/
theorem exists_linear_diophantine_iff_gcd_dvd (p q r : ℤ) :
    (∃ x y : ℤ, p * x + q * y = r) ↔ (Int.gcd p q : ℤ) ∣ r := by
  refine ⟨fun ⟨_, _, h⟩ ↦ h ▸ dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left p q) _)
    (dvd_mul_of_dvd_left (Int.gcd_dvd_right p q) _), ?_⟩
  rintro ⟨c, rfl⟩
  exact ⟨Int.gcdA p q * c, Int.gcdB p q * c,
    by linear_combination c * (Int.gcd_eq_gcd_ab p q).symm⟩

/-- General lattice parametrization of all integer solutions `(x', y')` to `p * x + q * y = r`
around a particular solution `(x₀, y₀)` when `p ≠ 0 ∨ q ≠ 0`. -/
theorem linear_diophantine_eq_iff_exists_mul_div_gcd {p q r x₀ y₀ : ℤ}
    (hpq : p ≠ 0 ∨ q ≠ 0) (h₀ : p * x₀ + q * y₀ = r) (x' y' : ℤ) :
    p * x' + q * y' = r ↔
      ∃ k : ℤ, x' = x₀ + (q / Int.gcd p q) * k ∧ y' = y₀ - (p / Int.gcd p q) * k := by
  set d : ℤ := (Int.gcd p q : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr <|
    hpq.elim (fun hp ↦ Int.gcd_pos_of_ne_zero_left q hp)
      (fun hq ↦ Int.gcd_pos_of_ne_zero_right p hq)
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hp_eq : d * (p / d) = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
  have hq_eq : d * (q / d) = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
  set p₁ : ℤ := p / d; set q₁ : ℤ := q / d
  constructor
  · intro h'
    have hbez : p₁ * Int.gcdA p q + q₁ * Int.gcdB p q = 1 := by
      apply mul_left_cancel₀ hd_ne
      calc d * (p₁ * Int.gcdA p q + q₁ * Int.gcdB p q)
          = (d * p₁) * Int.gcdA p q + (d * q₁) * Int.gcdB p q := by ring
        _ = d * 1 := by rw [hp_eq, hq_eq, ← Int.gcd_eq_gcd_ab p q, mul_one]
    have hrel : p₁ * (x' - x₀) = q₁ * (y₀ - y') := by
      apply mul_left_cancel₀ hd_ne
      calc d * (p₁ * (x' - x₀)) = p * (x' - x₀) := by rw [← mul_assoc, hp_eq]
        _ = q * (y₀ - y') := by linear_combination h' - h₀
        _ = d * (q₁ * (y₀ - y')) := by rw [← mul_assoc, hq_eq]
    refine ⟨Int.gcdA p q * (y₀ - y') + Int.gcdB p q * (x' - x₀), ?_, ?_⟩
    · linear_combination -(x' - x₀) * hbez + Int.gcdA p q * hrel
    · linear_combination (y₀ - y') * hbez + Int.gcdB p q * hrel
  · rintro ⟨k, rfl, rfl⟩
    have hpq₁ : p * q₁ = q * p₁ := by
      calc p * q₁ = (d * p₁) * q₁ := by rw [hp_eq]
        _ = q * p₁ := by rw [mul_right_comm, hq_eq]
    linear_combination h₀ + k * hpq₁

/-- Integer cross-multiplied characterization of the nonnegativity parameter interval `K` for
`(x₀ + (q / gcd(p, q)) * k, y₀ - (p / gcd(p, q)) * k)` when `p ≠ 0 ∨ q ≠ 0`. -/
theorem nonneg_add_sub_div_gcd_iff_mul_le {p q x₀ y₀ k : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    0 ≤ x₀ + (q / Int.gcd p q) * k ∧ 0 ≤ y₀ - (p / Int.gcd p q) * k ↔
      -(x₀ * (Int.gcd p q : ℤ)) ≤ q * k ∧ p * k ≤ y₀ * (Int.gcd p q : ℤ) := by
  set d : ℤ := (Int.gcd p q : ℤ)
  have hd_pos : 0 < d := Int.natCast_pos.mpr <|
    hpq.elim (fun hp ↦ Int.gcd_pos_of_ne_zero_left q hp)
      (fun hq ↦ Int.gcd_pos_of_ne_zero_right p hq)
  have hp_eq : d * (p / d) = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
  have hq_eq : d * (q / d) = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
  have hx_eq : d * (x₀ + (q / d) * k) = x₀ * d + q * k := by
    calc d * (x₀ + (q / d) * k) = x₀ * d + (d * (q / d)) * k := by ring
      _ = x₀ * d + q * k := by rw [hq_eq]
  have hy_eq : d * (y₀ - (p / d) * k) = y₀ * d - p * k := by
    calc d * (y₀ - (p / d) * k) = y₀ * d - (d * (p / d)) * k := by ring
      _ = y₀ * d - p * k := by rw [hp_eq]
  exact ⟨fun ⟨hx, hy⟩ ↦
      ⟨by linarith [mul_nonneg hd_pos.le hx], by linarith [mul_nonneg hd_pos.le hy]⟩,
    fun ⟨hx, hy⟩ ↦
      ⟨nonneg_of_mul_nonneg_right (by linarith) hd_pos,
        nonneg_of_mul_nonneg_right (by linarith) hd_pos⟩⟩

/-- Rational interval characterization `-(x₀ * gcd(p, q)) / q ≤ k ≤ (y₀ * gcd(p, q)) / p` of
nonnegative parameterized solutions when `0 < p` and `0 < q`. -/
theorem nonneg_add_sub_div_gcd_iff_rat {p q x₀ y₀ k : ℤ} (hp : 0 < p) (hq : 0 < q) :
    0 ≤ x₀ + (q / Int.gcd p q) * k ∧ 0 ≤ y₀ - (p / Int.gcd p q) * k ↔
      -(x₀ * (Int.gcd p q : ℚ)) / q ≤ (k : ℚ) ∧ (k : ℚ) ≤ (y₀ * (Int.gcd p q : ℚ)) / p := by
  rw [nonneg_add_sub_div_gcd_iff_mul_le (Or.inl hp.ne')]
  have hp_rat : (0 : ℚ) < p := by exact_mod_cast hp
  have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ hq_rat, le_div_iff₀ hp_rat]
  constructor
  · rintro ⟨hx, hy⟩
    have hx_rat : (-((x₀ * (Int.gcd p q : ℤ) : ℤ)) : ℚ) ≤ ((q * k : ℤ) : ℚ) := by exact_mod_cast hx
    have hy_rat : ((p * k : ℤ) : ℚ) ≤ ((y₀ * (Int.gcd p q : ℤ) : ℤ) : ℚ) := by exact_mod_cast hy
    push_cast at hx_rat hy_rat; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx_rat, hy_rat⟩
    have hx' : (-((x₀ * (Int.gcd p q : ℤ) : ℤ)) : ℚ) ≤ ((q * k : ℤ) : ℚ) := by push_cast; linarith
    have hy' : ((p * k : ℤ) : ℚ) ≤ ((y₀ * (Int.gcd p q : ℤ) : ℚ) : ℚ) := by push_cast; linarith
    exact ⟨by exact_mod_cast hx', by exact_mod_cast hy'⟩

/-- Unconditional forward direction for unreduced shifts: if `p * x₀ + q * y₀ = m`, then
`(x₀ + q * t, y₀ - p * t)` satisfies `p * x + q * y = m` for every `t : ℤ`. -/
theorem linear_diophantine_add_sub_mul {p q m x₀ y₀ : ℤ} (h₀ : p * x₀ + q * y₀ = m) (t : ℤ) :
    p * (x₀ + q * t) + q * (y₀ - p * t) = m := by linear_combination h₀

/-- Coprime biconditional parametrization: when `Int.gcd p q = 1` and `p * x₀ + q * y₀ = m`, an
integer pair `(x, y)` solves `p * x + q * y = m` if and only if `x = x₀ + q * t` and
`y = y₀ - p * t` for some `t : ℤ`. -/
theorem linear_diophantine_eq_iff_exists_mul_of_gcd_eq_one {p q m x₀ y₀ : ℤ}
    (hcop : Int.gcd p q = 1) (h₀ : p * x₀ + q * y₀ = m) (x y : ℤ) :
    p * x + q * y = m ↔ ∃ t : ℤ, x = x₀ + q * t ∧ y = y₀ - p * t := by
  have hpq : p ≠ 0 ∨ q ≠ 0 := by by_contra h0; push Not at h0; simp [h0.1, h0.2] at hcop
  simpa [hcop] using linear_diophantine_eq_iff_exists_mul_div_gcd hpq h₀ x y

/-- Concrete non-coprime witness on `(p, q, m) = (6, 9, 84)`: both `(2, 8)` and `(5, 6)` solve
`6 * x + 9 * y = 84`, yet no `t : ℤ` satisfies `5 = 2 + 9 * t` and `6 = 8 - 6 * t`. -/
theorem not_forall_linear_diophantine_eq_exists_mul_six_nine_84 :
    (6 : ℤ) * 2 + 9 * 8 = 84 ∧ (6 : ℤ) * 5 + 9 * 6 = 84 ∧
      ¬ ∃ t : ℤ, (5 : ℤ) = 2 + 9 * t ∧ (6 : ℤ) = 8 - 6 * t := by
  refine ⟨by norm_num, by norm_num, ?_⟩; rintro ⟨t, ht, -⟩; omega

/-! ### Four-step modular-Bézout nonnegative solution method -/

/-- Whenever `Nat.gcd p q ∣ m`, there exists a nonnegative integer `y` satisfying the congruence
`(q : ℤ) * y ≡ m [ZMOD p]`. -/
theorem exists_mul_modEq_of_gcd_dvd {p q m : ℕ} (hdvd : Nat.gcd p q ∣ m) :
    ∃ y : ℕ, (q : ℤ) * y ≡ m [ZMOD p] := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [Nat.gcd_zero_left] at hdvd; obtain ⟨y, rfl⟩ := hdvd; exact ⟨y, by simp [Int.ModEq]⟩
  · have hdvd_int : (Int.gcd (p : ℤ) (q : ℤ) : ℤ) ∣ (m : ℤ) := by
      simpa [Int.gcd_natCast_natCast] using Int.natCast_dvd_natCast.mpr hdvd
    obtain ⟨x₁, y₁, hxy₁⟩ := (exists_linear_diophantine_iff_gcd_dvd p q m).mpr hdvd_int
    have hp_int : (0 : ℤ) < p := by exact_mod_cast hp
    let y₀ : ℕ := (y₁ % (p : ℤ)).toNat
    have hy₀_eq : (y₀ : ℤ) = y₁ % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg y₁ hp_int.ne')
    refine ⟨y₀, ((hy₀_eq ▸ Int.mod_modEq y₁ p).mul_left q).trans ?_⟩
    exact Int.modEq_iff_dvd.mpr ⟨x₁, by linarith⟩

/-- Least nonnegative integer `y'` satisfying `(q : ℤ) * y' ≡ m [ZMOD p]` when
`Nat.gcd p q ∣ m`. -/
def minMulModSol (p q m : ℕ) (hdvd : Nat.gcd p q ∣ m) : ℕ :=
  Nat.find (exists_mul_modEq_of_gcd_dvd hdvd)

theorem minMulModSol_def (p q m : ℕ) (hdvd : Nat.gcd p q ∣ m) :
    minMulModSol p q m hdvd = Nat.find (exists_mul_modEq_of_gcd_dvd hdvd) := by rfl

/-- Congruence specification for `minMulModSol`. -/
@[simp]
theorem minMulModSol_spec {p q m : ℕ} (hdvd : Nat.gcd p q ∣ m) :
    (q : ℤ) * minMulModSol p q m hdvd ≡ m [ZMOD p] :=
  Nat.find_spec (exists_mul_modEq_of_gcd_dvd hdvd)

/-- Minimality of `minMulModSol` among nonnegative solutions to `(q : ℤ) * y ≡ m [ZMOD p]`. -/
theorem minMulModSol_le {p q m y : ℕ} (hdvd : Nat.gcd p q ∣ m)
    (hy : (q : ℤ) * y ≡ m [ZMOD p]) : minMulModSol p q m hdvd ≤ y :=
  Nat.find_le hy

/-- `minMulModSol p q m hdvd` is the least element of `{y : ℕ | (q : ℤ) * y ≡ m [ZMOD p]}`. -/
theorem isLeast_minMulModSol {p q m : ℕ} (hdvd : Nat.gcd p q ∣ m) :
    IsLeast {y : ℕ | (q : ℤ) * y ≡ m [ZMOD p]} (minMulModSol p q m hdvd) :=
  ⟨minMulModSol_spec hdvd, fun _ hy ↦ minMulModSol_le hdvd hy⟩

/-- Exact linear equation `(p : ℤ) * x' + (q : ℤ) * y' = m` for `y' = minMulModSol p q m hdvd` and
`x' = ((m : ℤ) - q * y') / p`. -/
theorem modBezout_eq_of_gcd_dvd {p q m : ℕ} (hdvd : Nat.gcd p q ∣ m) :
    (p : ℤ) * (((m : ℤ) - (q : ℤ) * minMulModSol p q m hdvd) / (p : ℤ)) +
        (q : ℤ) * minMulModSol p q m hdvd = m := by
  have hmul := Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (minMulModSol_spec hdvd))
  linarith

/-- If `x' = ((m : ℤ) - q * y') / p` is nonnegative, then `(x'.toNat, y')` belongs directly to
`twoVarSolSet p q m`. -/
theorem modBezout_mem_twoVarSolSet_of_nonneg {p q m : ℕ} (hdvd : Nat.gcd p q ∣ m)
    (hx' : 0 ≤ ((m : ℤ) - (q : ℤ) * minMulModSol p q m hdvd) / (p : ℤ)) :
    ((((m : ℤ) - (q : ℤ) * minMulModSol p q m hdvd) / (p : ℤ)).toNat, minMulModSol p q m hdvd) ∈
      twoVarSolSet p q m := by
  rw [mem_twoVarSolSet_iff]
  have heq := modBezout_eq_of_gcd_dvd hdvd
  zify; rw [Int.toNat_of_nonneg hx']; exact heq

/-- Direct equivalence for the four-step modular-Bézout method: for `0 < p` and
`Nat.gcd p q ∣ m`, `twoVarSolSet p q m` is nonempty if and only if
`x' = ((m : ℤ) - q * minMulModSol p q m hdvd) / p` is nonnegative. -/
theorem twoVarSolSet_nonempty_iff_modBezout_x_nonneg {p q m : ℕ} (hp : 0 < p)
    (hdvd : Nat.gcd p q ∣ m) :
    (twoVarSolSet p q m).Nonempty ↔
      0 ≤ ((m : ℤ) - (q : ℤ) * minMulModSol p q m hdvd) / (p : ℤ) := by
  refine ⟨?_, fun hx' ↦ ⟨_, modBezout_mem_twoVarSolSet_of_nonneg hdvd hx'⟩⟩
  rintro ⟨⟨x, y⟩, hxy⟩
  rw [mem_twoVarSolSet_iff] at hxy; dsimp only at hxy
  have hmod_y : (q : ℤ) * y ≡ (m : ℤ) [ZMOD p] :=
    Int.modEq_iff_dvd.mpr ⟨(x : ℤ), by zify at hxy; linarith⟩
  have hy'_le : minMulModSol p q m hdvd ≤ y := minMulModSol_le hdvd hmod_y
  have hqy'_le : q * minMulModSol p q m hdvd ≤ m := by
    have h1 := Nat.mul_le_mul_left q hy'_le; omega
  exact Int.ediv_nonneg (by zify at hqy'_le; linarith) (by exact_mod_cast hp.le)

/-- Solvability criterion of the four-step modular-Bézout method: for `0 < p` and
`Nat.gcd p q ∣ m`, `twoVarSolSet p q m` is nonempty if and only if there exists `k : ℕ` shifting
`(x', y')` into the nonnegative quadrant. -/
theorem twoVarSolSet_nonempty_iff_modBezout_nonneg {p q m : ℕ} (hp : 0 < p)
    (hdvd : Nat.gcd p q ∣ m) :
    (twoVarSolSet p q m).Nonempty ↔
      ∃ k : ℕ,
        0 ≤ ((m : ℤ) - (q : ℤ) * minMulModSol p q m hdvd) / (p : ℤ) +
            (q / Nat.gcd p q : ℤ) * k ∧
          0 ≤ (minMulModSol p q m hdvd : ℤ) - (p / Nat.gcd p q : ℤ) * k := by
  set y' := minMulModSol p q m hdvd
  set x' : ℤ := ((m : ℤ) - (q : ℤ) * y') / (p : ℤ)
  have heq : (p : ℤ) * x' + (q : ℤ) * y' = m := modBezout_eq_of_gcd_dvd hdvd
  constructor
  · rintro ⟨⟨x, y⟩, hxy⟩
    rw [mem_twoVarSolSet_iff] at hxy; dsimp only at hxy
    have hmod_y : (q : ℤ) * y ≡ (m : ℤ) [ZMOD p] :=
      Int.modEq_iff_dvd.mpr ⟨(x : ℤ), by zify at hxy; linarith⟩
    have hy'_le : y' ≤ y := minMulModSol_le hdvd hmod_y
    have hqy'_le : q * y' ≤ m := by
      have h1 := Nat.mul_le_mul_left q hy'_le; omega
    have hx'_nonneg : 0 ≤ x' :=
      Int.ediv_nonneg (by zify at hqy'_le; linarith) (by exact_mod_cast hp.le)
    exact ⟨0, by simpa using hx'_nonneg, by simp⟩
  · rintro ⟨k, hxk, hyk⟩
    set x₀ : ℤ := x' + (q / Nat.gcd p q : ℤ) * k
    set y₀ : ℤ := (y' : ℤ) - (p / Nat.gcd p q : ℤ) * k
    have hp_int_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
    have hsol : (p : ℤ) * x₀ + (q : ℤ) * y₀ = m := by
      refine (linear_diophantine_eq_iff_exists_mul_div_gcd (Or.inl hp_int_ne) heq x₀ y₀).mpr
        ⟨k, ?_, ?_⟩
      · simp [x₀, Int.gcd_natCast_natCast]
      · simp [y₀, Int.gcd_natCast_natCast]
    refine ⟨(x₀.toNat, y₀.toNat), ?_⟩
    rw [mem_twoVarSolSet_iff]; zify; rw [Int.toNat_of_nonneg hxk, Int.toNat_of_nonneg hyk]
    exact hsol

/-- Combined soundness theorem for the four-step modular-Bézout method for nonnegative solutions of
`p * x + q * y = m` when `0 < p`, `0 < q`, and `Nat.gcd p q ∣ m`. -/
theorem modBezout_four_step {p q m : ℕ} (hp : 0 < p) (hq : 0 < q) (hdvd : Nat.gcd p q ∣ m) :
    let y' := minMulModSol p q m hdvd
    let x' : ℤ := ((m : ℤ) - (q : ℤ) * y') / (p : ℤ)
    IsLeast {y : ℕ | (q : ℤ) * y ≡ m [ZMOD p]} y' ∧
      (p : ℤ) * x' + (q : ℤ) * y' = m ∧
      (0 ≤ x' → (x'.toNat, y') ∈ twoVarSolSet p q m) ∧
      ((twoVarSolSet p q m).Nonempty ↔
        ∃ k : ℕ, 0 ≤ x' + (q / Nat.gcd p q : ℤ) * k ∧
          0 ≤ (y' : ℤ) - (p / Nat.gcd p q : ℤ) * k) ∧
      (0 < twoVarSolCount p q m ↔
        ∃ k : ℕ, 0 ≤ x' + (q / Nat.gcd p q : ℤ) * k ∧
          0 ≤ (y' : ℤ) - (p / Nat.gcd p q : ℤ) * k) :=
  ⟨isLeast_minMulModSol hdvd, modBezout_eq_of_gcd_dvd hdvd,
    modBezout_mem_twoVarSolSet_of_nonneg hdvd,
    twoVarSolSet_nonempty_iff_modBezout_nonneg hp hdvd,
    (twoVarSolCount_pos_iff_of_pos hp hq).trans
      (twoVarSolSet_nonempty_iff_modBezout_nonneg hp hdvd)⟩

/-- Worked illustration of the modular-Bézout method: `(3, 1)` is the unique nonnegative integer
solution of `3 * x + 5 * y = 14`. -/
theorem twoVarSolFinset_three_five_14 : twoVarSolFinset 3 5 14 = {(3, 1)} := by decide

/-- Worked non-existence illustration: `3 * x + 4 * y = 5` has no nonnegative integer solutions. -/
theorem twoVarSolFinset_three_four_five : twoVarSolFinset 3 4 5 = ∅ := by decide

end Papers.arxiv_2106_11449
