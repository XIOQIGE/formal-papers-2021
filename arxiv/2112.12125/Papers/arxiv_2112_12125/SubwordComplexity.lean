module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriele Fici and Jeffrey Shallit,
"Properties of a Class of Toeplitz Words", arXiv:2112.12125 (v1),
https://arxiv.org/abs/2112.12125.
Original paper copyright (c) 2021 Gabriele Fici and Jeffrey Shallit, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.RightSpecial
public import Papers.arxiv_2112_12125.RightSpecial

/-!
# Subword Complexity of Infinite Stewart Words

This module formalizes the infinite-word subword complexity theorem from **Section 10** (*Subword
complexity*, lines 619–674) of Gabriele Fici and Jeffrey Shallit, *Properties of a Class of Toeplitz
Words* (`arXiv:2112.12125v1`, `fici-arxiv.tex`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Building on the finite-word `Walnut` right-special analysis (`rtspec`, `twors`, `threers`) in
`Papers.arxiv_2112_12125.RightSpecial` and the canonical right-special factor and binary Cassaigne
first-difference API (`InfiniteWord.IsRightSpecial`, `InfiniteWord.rightSpecialFactorsOfLength`,
`InfiniteWord.rightSpecialCount`, `InfiniteWord.oneSidedComplexity_succ_bool`) in
`PaperLib.Combinatorics.Words.RightSpecial`, we establish:

1. **Right-special bridge**: equivalence between `InfiniteWord.IsRightSpecial` (and membership in
   `InfiniteWord.rightSpecialFactorsOfLength`) for `infiniteStewartWord fill t` and finite
   non-wrapping right-special boolean factors `IsRightSpecialBooleanFactor (prefixPatterns t ℓ)`
   (`isRightSpecial_infiniteStewartWord_iff_of_le`, `isRightSpecial_infiniteStewartWord_iff`,
   `mem_rightSpecialFactorsOfLength_infiniteStewartWord_iff`).
2. **Exact right-special counts**: `InfiniteWord.rightSpecialCount (infiniteStewartWord fill t) 0 =
   1` (`rightSpecialFactorsOfLength_infiniteStewartWord_zero`,
   `rightSpecialCount_infiniteStewartWord_zero`) and
   `InfiniteWord.rightSpecialCount (infiniteStewartWord fill t) n = 2` for every `n ≥ 1`
   (`rightSpecialCount_infiniteStewartWord`).
3. **Linear subword complexity $\rho(n) = 2n$**: base case
   `oneSidedComplexity_infiniteStewartWord_one` ($\rho(1) = 2$), main theorem
   `oneSidedComplexity_infiniteStewartWord` ($\rho(n) = 2n$ for all $n \ge 1$), and specializations
   to `stewartChoralWord` (`oneSidedComplexity_stewartChoralWord`) and `sierpinskiGasketWord`
   (`oneSidedComplexity_sierpinskiGasketWord`).

## Source correspondence

Corresponds to `fici-arxiv.tex`, Section 10 (lines 619–674):
- Right-special characterization of infinite Stewart words (lines 631–642):
  `isRightSpecial_infiniteStewartWord_iff_of_le`, `isRightSpecial_infiniteStewartWord_iff`,
  `mem_rightSpecialFactorsOfLength_infiniteStewartWord_iff`,
  `rightSpecialCount_infiniteStewartWord`.
- Theorem (lines 625–670) and Rote-sequence remark (lines 672–674):
  `oneSidedComplexity_infiniteStewartWord_one`, `oneSidedComplexity_infiniteStewartWord`,
  `oneSidedComplexity_stewartChoralWord`, `oneSidedComplexity_sierpinskiGasketWord`.
-/

@[expose] public section

namespace Papers.arxiv_2112_12125

private theorem add_one_le_three_pow_add_one (n : ℕ) : n + 1 ≤ 3 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ']; omega

private theorem isRightSpecial_bool_iff {w : ℕ → Bool} {u : List Bool} :
    InfiniteWord.IsRightSpecial w u ↔
      u ++ [false] ∈ InfiniteWord.oneSidedWordFactors w ∧
        u ++ [true] ∈ InfiniteWord.oneSidedWordFactors w := by
  rw [InfiniteWord.isRightSpecial_iff]
  refine ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ?_, fun ⟨hf, ht⟩ ↦ ⟨false, true, by decide, hf, ht⟩⟩
  cases a <;> cases b <;> simp_all

/-! ### 1. Right-Special Factor Bridge for Infinite Stewart Words -/

/-- For `ℓ ≥ 2` and `u : List Bool` with `u.length + 1 ≤ 3 ^ (ℓ - 2)`, `u` is a right-special
factor of `infiniteStewartWord fill t` if and only if `u` is a non-wrapping right-special boolean
factor of `stewartWord (prefixPatterns t ℓ)`. -/
theorem isRightSpecial_infiniteStewartWord_iff_of_le
    (fill : Bool) (t : ℕ → StewartPattern) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {u : List Bool} (hu : u.length + 1 ≤ 3 ^ (ℓ - 2)) :
    InfiniteWord.IsRightSpecial (infiniteStewartWord fill t) u ↔
      IsRightSpecialBooleanFactor (prefixPatterns t ℓ) u := by
  rw [isRightSpecial_bool_iff, isRightSpecialBooleanFactor_iff,
    mem_oneSidedWordFactors_infiniteStewartWord_iff fill t hℓ (u ++ [false]) (by simpa using hu),
    mem_oneSidedWordFactors_infiniteStewartWord_iff fill t hℓ (u ++ [true]) (by simpa using hu)]

/-- A boolean word `u : List Bool` is a right-special factor of `infiniteStewartWord fill t` if
and only if `u` is a non-wrapping right-special boolean factor of
`stewartWord (prefixPatterns t (u.length + 3))`. -/
theorem isRightSpecial_infiniteStewartWord_iff
    (fill : Bool) (t : ℕ → StewartPattern) (u : List Bool) :
    InfiniteWord.IsRightSpecial (infiniteStewartWord fill t) u ↔
      IsRightSpecialBooleanFactor (prefixPatterns t (u.length + 3)) u :=
  isRightSpecial_infiniteStewartWord_iff_of_le fill t (by omega)
    (by simpa using add_one_le_three_pow_add_one u.length)

/-- A boolean word `u : List Bool` belongs to
`InfiniteWord.rightSpecialFactorsOfLength (infiniteStewartWord fill t) n` if and only if
`u.length = n` and `u` is a non-wrapping right-special boolean factor of
`stewartWord (prefixPatterns t (n + 3))`. -/
theorem mem_rightSpecialFactorsOfLength_infiniteStewartWord_iff
    (fill : Bool) (t : ℕ → StewartPattern) (n : ℕ) (u : List Bool) :
    u ∈ InfiniteWord.rightSpecialFactorsOfLength (infiniteStewartWord fill t) n ↔
      u.length = n ∧ IsRightSpecialBooleanFactor (prefixPatterns t (n + 3)) u := by
  rw [InfiniteWord.mem_rightSpecialFactorsOfLength_iff_length,
    isRightSpecial_infiniteStewartWord_iff]
  exact and_congr_right fun hlen ↦ by rw [hlen]

/-! ### 2. Exact Number of Right-Special Factors -/

/-- The empty word `[]` is the unique right-special factor of length `0` in
`infiniteStewartWord fill t`. -/
theorem rightSpecialFactorsOfLength_infiniteStewartWord_zero
    (fill : Bool) (t : ℕ → StewartPattern) :
    InfiniteWord.rightSpecialFactorsOfLength (infiniteStewartWord fill t) 0 = {[]} := by
  ext u
  rw [mem_rightSpecialFactorsOfLength_infiniteStewartWord_iff, Set.mem_singleton_iff,
    List.length_eq_zero_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  subst h
  have h01 := two_bool_infix_stewartWord_of_three_le_length
    (by simp : 3 ≤ (prefixPatterns t 3).length) false true
  exact ⟨List.IsInfix.trans ⟨[], [StewartSymbol.ofBool true], rfl⟩ h01,
    List.IsInfix.trans ⟨[StewartSymbol.ofBool false], [], rfl⟩ h01⟩

/-- Every infinite Stewart word `infiniteStewartWord fill t` has `1` right-special factor of
length `0`. -/
theorem rightSpecialCount_infiniteStewartWord_zero
    (fill : Bool) (t : ℕ → StewartPattern) :
    InfiniteWord.rightSpecialCount (infiniteStewartWord fill t) 0 = 1 := by
  rw [InfiniteWord.rightSpecialCount_def, rightSpecialFactorsOfLength_infiniteStewartWord_zero,
    Set.ncard_singleton]

/-- For every infinite Stewart word `infiniteStewartWord fill t` and length `n ≥ 1`, there are
exactly $2$ right-special factors of length `n`. -/
theorem rightSpecialCount_infiniteStewartWord
    (fill : Bool) (t : ℕ → StewartPattern) {n : ℕ} (hn : 1 ≤ n) :
    InfiniteWord.rightSpecialCount (infiniteStewartWord fill t) n = 2 := by
  let t_pref := prefixPatterns t (n + 3)
  have ht_len : t_pref.length = n + 3 := length_prefixPatterns t (n + 3)
  rw [InfiniteWord.rightSpecialCount_def]
  have hle : (InfiniteWord.rightSpecialFactorsOfLength (infiniteStewartWord fill t) n).ncard ≤
      2 := by
    have hsub : InfiniteWord.rightSpecialFactorsOfLength (infiniteStewartWord fill t) n ⊆
        (walnutRightSpecialFinset t_pref n : Set (List Bool)) := fun u hu ↦ by
      rw [mem_rightSpecialFactorsOfLength_infiniteStewartWord_iff] at hu
      rw [Finset.mem_coe, mem_walnutRightSpecialFinset_iff]
      exact ⟨hu.1, hu.2.isWalnutRightSpecialBooleanFactor⟩
    exact (Set.ncard_le_ncard hsub (walnutRightSpecialFinset t_pref n).finite_toSet).trans
      ((Set.ncard_coe_finset (walnutRightSpecialFinset t_pref n)).trans_le
        (card_walnutRightSpecial_le_two t_pref hn))
  have hge : 2 ≤
      (InfiniteWord.rightSpecialFactorsOfLength (infiniteStewartWord fill t) n).ncard := by
    have hbound : n + 1 ≤ 3 ^ (t_pref.length - 2) := by
      rw [ht_len]; simpa using add_one_le_three_pow_add_one n
    rcases exists_two_rightSpecialBooleanFactor (by omega) hn hbound with
      ⟨u₁, u₂, hlen₁, hlen₂, hne, hrs₁, hrs₂⟩
    have hsub : ({u₁, u₂} : Set (List Bool)) ⊆
        InfiniteWord.rightSpecialFactorsOfLength (infiniteStewartWord fill t) n := fun u hu ↦ by
      rcases Set.mem_insert_iff.mp hu with rfl | hu₂
      · exact (mem_rightSpecialFactorsOfLength_infiniteStewartWord_iff _ _ _ _).mpr ⟨hlen₁, hrs₁⟩
      · rw [Set.mem_singleton_iff.mp hu₂]
        exact (mem_rightSpecialFactorsOfLength_infiniteStewartWord_iff _ _ _ _).mpr ⟨hlen₂, hrs₂⟩
    rw [← Set.ncard_pair hne]
    exact Set.ncard_le_ncard hsub
      (InfiniteWord.rightSpecialFactorsOfLength_finite (infiniteStewartWord fill t) n)
  exact le_antisymm hle hge

/-! ### 3. Linear Subword Complexity $\rho(n) = 2n$ -/

/-- Every infinite Stewart word `infiniteStewartWord fill t` has subword complexity $\rho(1) = 2$
at length $1$ (both `false` and `true` occur). -/
theorem oneSidedComplexity_infiniteStewartWord_one
    (fill : Bool) (t : ℕ → StewartPattern) :
    InfiniteWord.oneSidedComplexity (infiniteStewartWord fill t) 1 = 2 := by
  rw [InfiniteWord.oneSidedComplexity_succ_bool _ 0, InfiniteWord.oneSidedComplexity_zero,
    rightSpecialCount_infiniteStewartWord_zero]

/-- **Subword complexity of infinite Stewart words (Section 10)**: for every boolean hole fill
`fill : Bool`, pattern sequence `t : ℕ → StewartPattern`, and factor length `n ≥ 1`, the infinite
Stewart word `infiniteStewartWord fill t` has subword complexity $\rho(n) = 2n$. -/
theorem oneSidedComplexity_infiniteStewartWord
    (fill : Bool) (t : ℕ → StewartPattern) {n : ℕ} (hn : 1 ≤ n) :
    InfiniteWord.oneSidedComplexity (infiniteStewartWord fill t) n = 2 * n := by
  induction n, hn using Nat.le_induction with
  | base => simpa using oneSidedComplexity_infiniteStewartWord_one fill t
  | succ k hk ih =>
    rw [InfiniteWord.oneSidedComplexity_succ_bool, ih,
      rightSpecialCount_infiniteStewartWord fill t hk]
    omega

/-- The Stewart choral sequence `stewartChoralWord` (OEIS `A116178`) has subword complexity
$\rho(n) = 2n$ for all $n \ge 1$. -/
theorem oneSidedComplexity_stewartChoralWord {n : ℕ} (hn : 1 ≤ n) :
    InfiniteWord.oneSidedComplexity stewartChoralWord n = 2 * n :=
  oneSidedComplexity_infiniteStewartWord false stewartChoralPattern hn

/-- The Sierpiński gasket word `sierpinskiGasketWord` (OEIS `A156595`) has subword complexity
$\rho(n) = 2n$ for all $n \ge 1$. -/
theorem oneSidedComplexity_sierpinskiGasketWord {n : ℕ} (hn : 1 ≤ n) :
    InfiniteWord.oneSidedComplexity sierpinskiGasketWord n = 2 * n :=
  oneSidedComplexity_infiniteStewartWord false sierpinskiGasketPattern hn

end Papers.arxiv_2112_12125
