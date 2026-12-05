module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jazmín Mantilla, Wilson Olaya-León, and José L. Ramírez, "Palindromic and Colored Superdiagonal
Compositions", arXiv:2101.07733 (v1), https://arxiv.org/abs/2101.07733. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.List.Palindrome
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Palindromic and Colored Superdiagonal Compositions: Core Carriers and Predicates

Foundational predicates, integer binomial coefficients, the total carrier
$\mathcal{S}_{\mathsf{Pal}}$, and counting sequences $s(n, k)$ and $s(n)$ for *Palindromic and
Colored Superdiagonal Compositions* by Jazmín Mantilla, Wilson Olaya-León, and José L. Ramírez
(`arXiv:2101.07733v1`).

## Main declarations

- `Papers.arxiv_2101_07733.IsPalindromic`,
  `Papers.arxiv_2101_07733.IsSuperdiagonal`,
  `Papers.arxiv_2101_07733.IsPalindromicSuperdiagonal`: composition restriction predicates and
  characterizations on `Composition n`.
- `Papers.arxiv_2101_07733.subsetChoose`, `Papers.arxiv_2101_07733.subsetBinom`:
  subset-counting integer binomial coefficients vanishing at negative upper indices.
- `Papers.arxiv_2101_07733.PalindromicSuperdiagComp`: total carrier
  $\mathcal{S}_{\mathsf{Pal}}$ with weight $|\sigma|$, part count $\rho(\sigma)$, and fiber
  equivalences `fiberEquiv` and `weightFiberEquiv`.
- `Papers.arxiv_2101_07733.palindromicSuperdiagPartsCount`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagCount`: counting sequences $s(n, k)$ and $s(n)$
  and their sum decompositions.
- `Papers.arxiv_2101_07733.NColorComposition`,
  `Papers.arxiv_2101_07733.NColorComposition.IsSuperdiagonal`,
  `Papers.arxiv_2101_07733.coloredSuperdiagPartsCount`,
  `Papers.arxiv_2101_07733.coloredSuperdiagCount`: Agarwal's $n$-color compositions and colored
  superdiagonal counting sequences $c(n, m)$ and $c(n)$.

## Source correspondence

Source file: `PalindromicSuperDiagonal.tex` (`arXiv:2101.07733v1`):

- Section 1 (Equation (1), lines 85--117): `IsPalindromic`, `IsSuperdiagonal`,
  `IsPalindromicSuperdiagonal`, `choose_succ_two_le_of_isSuperdiagonal`, `NColorComposition`,
  `NColorComposition.card_filter_comp_eq`, `NColorComposition.IsSuperdiagonal`.
- Section 1 (lines 100--101) & Section 2 (Theorem 2.2): `subsetChoose`, `subsetBinom`.
- Section 2 (lines 123, 133, 163): `PalindromicSuperdiagComp`, `.weight`, `.numParts`,
  `.fiberEquiv`, `.weightFiberEquiv`, `palindromicSuperdiagPartsCount`,
  `palindromicSuperdiagCount`, `palindromicSuperdiagCount_eq_tsum_pos`.
- Section 3 (lines 216--218): `coloredSuperdiagPartsCount`, `coloredSuperdiagCount`,
  `coloredSuperdiagCount_eq_tsum`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2101_07733

/-! ### 1. Palindromic and Superdiagonal Predicates on `Composition n` -/

/-- A composition `c` of `n` is palindromic (self-inverse) if reversing its sequence of blocks
yields `c` itself. -/
def IsPalindromic {n : ℕ} (c : Composition n) : Prop :=
  c.reverse = c

/-- Definitional unfolding of `IsPalindromic`. -/
theorem isPalindromic_def {n : ℕ} (c : Composition n) :
    IsPalindromic c = (c.reverse = c) :=
  rfl

/-- Decidability of `IsPalindromic`. -/
instance instDecidableIsPalindromic {n : ℕ} (c : Composition n) : Decidable (IsPalindromic c) :=
  inferInstanceAs (Decidable (c.reverse = c))

/-- A composition is palindromic if and only if it equals its reversal. -/
@[simp, grind =]
theorem isPalindromic_iff_reverse_eq {n : ℕ} {c : Composition n} :
    IsPalindromic c ↔ c.reverse = c :=
  Iff.rfl

/-- A composition is palindromic if and only if its block list is a palindrome. -/
theorem isPalindromic_iff_blocks_palindrome {n : ℕ} {c : Composition n} :
    IsPalindromic c ↔ c.blocks.Palindrome := by
  rw [isPalindromic_iff_reverse_eq, Composition.ext_iff, Composition.reverse_blocks,
    List.Palindrome.iff_reverse_eq]

/-- A composition is palindromic if and only if its block function is invariant under `Fin.rev`. -/
theorem isPalindromic_iff_blocksFun_rev {n : ℕ} {c : Composition n} :
    IsPalindromic c ↔ ∀ i : Fin c.length, c.blocksFun i = c.blocksFun i.rev := by
  rw [isPalindromic_iff_reverse_eq, Composition.ext_iff, Composition.reverse_blocks,
    List.ext_getElem_iff]
  simp only [List.length_reverse, true_and]
  constructor
  · intro h i
    have hi := h i.1 (by simp [i.2]) i.2
    rw [List.getElem_reverse] at hi
    simpa [Composition.blocksFun, Fin.rev, Nat.sub_sub, Nat.add_comm 1] using hi.symm
  · intro h i _ h₂
    have hi' := h ⟨i, h₂⟩
    rw [List.getElem_reverse]
    simpa [Composition.blocksFun, Fin.rev, Nat.sub_sub, Nat.add_comm 1] using hi'.symm

/-- Reversing a composition preserves palindromicity. -/
theorem isPalindromic_reverse {n : ℕ} (c : Composition n) :
    IsPalindromic c.reverse ↔ IsPalindromic c := by
  simp [eq_comm]

/-- The all-ones composition of `n` is palindromic. -/
theorem isPalindromic_ones (n : ℕ) : IsPalindromic (Composition.ones n) :=
  Composition.reverse_ones

/-- For positive `n`, the single-block composition of `n` is palindromic. -/
theorem isPalindromic_single {n : ℕ} (hn : 0 < n) : IsPalindromic (Composition.single n hn) :=
  Composition.reverse_single hn

/-- Casting the weight of a composition preserves palindromicity. -/
theorem isPalindromic_cast {m n : ℕ} (c : Composition m) (hmn : m = n) :
    IsPalindromic (c.cast hmn) ↔ IsPalindromic c := by
  subst hmn
  rfl

/-- A composition `c` of `n` is superdiagonal if its `(i + 1)`-th block has size at least `i + 1`
for every `i : Fin c.length`. -/
def IsSuperdiagonal {n : ℕ} (c : Composition n) : Prop :=
  ∀ i : Fin c.length, (i : ℕ) + 1 ≤ c.blocksFun i

/-- Definitional unfolding of `IsSuperdiagonal`. -/
theorem isSuperdiagonal_def {n : ℕ} (c : Composition n) :
    IsSuperdiagonal c = ∀ i : Fin c.length, (i : ℕ) + 1 ≤ c.blocksFun i :=
  rfl

/-- Decidability of `IsSuperdiagonal`. -/
instance instDecidableIsSuperdiagonal {n : ℕ} (c : Composition n) :
    Decidable (IsSuperdiagonal c) :=
  inferInstanceAs (Decidable (∀ i : Fin c.length, (i : ℕ) + 1 ≤ c.blocksFun i))

/-- Unfolding equivalence for `IsSuperdiagonal`. -/
@[simp, grind =]
theorem isSuperdiagonal_iff {n : ℕ} {c : Composition n} :
    IsSuperdiagonal c ↔ ∀ i : Fin c.length, (i : ℕ) + 1 ≤ c.blocksFun i :=
  Iff.rfl

/-- Characterization of `IsSuperdiagonal` via `0`-indexed list indexing on `c.blocks`. -/
theorem isSuperdiagonal_iff_blocks_getElem {n : ℕ} {c : Composition n} :
    IsSuperdiagonal c ↔ ∀ (i : ℕ) (hi : i < c.blocks.length), i + 1 ≤ c.blocks[i] := by
  rw [isSuperdiagonal_iff, Fin.forall_iff]
  rfl

/-- For positive `n`, the single-block composition of `n` is superdiagonal. -/
theorem isSuperdiagonal_single {n : ℕ} (hn : 0 < n) :
    IsSuperdiagonal (Composition.single n hn) := by
  rw [isSuperdiagonal_iff]
  intro i
  have hi : (i : ℕ) = 0 := by
    have hlt := i.2
    simp only [Composition.single_length] at hlt
    omega
  rw [Composition.single_blocksFun, hi]
  omega

private lemma sum_fin_val_eq_choose_two : ∀ k : ℕ, (∑ i : Fin k, (i : ℕ)) = k.choose 2
  | 0 => rfl
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_val_eq_choose_two k, Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]

private lemma sum_fin_succ_eq_choose_succ_two (k : ℕ) :
    (∑ i : Fin k, ((i : ℕ) + 1)) = (k + 1).choose 2 := by
  rw [Finset.sum_add_distrib, sum_fin_val_eq_choose_two, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one, Nat.choose_succ_succ k 1, Nat.choose_one_right,
    add_comm]

/-- Every superdiagonal composition `c` of `n` satisfies `(c.length + 1).choose 2 ≤ n`. -/
theorem choose_succ_two_le_of_isSuperdiagonal {n : ℕ} {c : Composition n}
    (hc : IsSuperdiagonal c) : (c.length + 1).choose 2 ≤ n := by
  rw [isSuperdiagonal_iff] at hc
  calc
    (c.length + 1).choose 2 = ∑ i : Fin c.length, ((i : ℕ) + 1) :=
      (sum_fin_succ_eq_choose_succ_two c.length).symm
    _ ≤ ∑ i : Fin c.length, c.blocksFun i := Finset.sum_le_sum fun i _ ↦ hc i
    _ = n := c.sum_blocksFun

/-- Every superdiagonal composition `c` of `n` satisfies `c.length.choose 2 + c.length ≤ n`. -/
theorem choose_two_add_length_le_of_isSuperdiagonal {n : ℕ} {c : Composition n}
    (hc : IsSuperdiagonal c) : c.length.choose 2 + c.length ≤ n := by
  have h := choose_succ_two_le_of_isSuperdiagonal hc
  rw [Nat.choose_succ_succ c.length 1, Nat.choose_one_right, add_comm] at h
  exact h

/-- Casting the weight of a composition preserves superdiagonality. -/
theorem isSuperdiagonal_cast {m n : ℕ} (c : Composition m) (hmn : m = n) :
    IsSuperdiagonal (c.cast hmn) ↔ IsSuperdiagonal c := by
  subst hmn
  rfl

/-- A composition `c` of `n` is palindromic superdiagonal if it is both palindromic and
superdiagonal. -/
def IsPalindromicSuperdiagonal {n : ℕ} (c : Composition n) : Prop :=
  IsPalindromic c ∧ IsSuperdiagonal c

/-- Definitional unfolding of `IsPalindromicSuperdiagonal`. -/
theorem isPalindromicSuperdiagonal_def {n : ℕ} (c : Composition n) :
    IsPalindromicSuperdiagonal c = (IsPalindromic c ∧ IsSuperdiagonal c) :=
  rfl

/-- Decidability of `IsPalindromicSuperdiagonal`. -/
instance instDecidableIsPalindromicSuperdiagonal {n : ℕ} (c : Composition n) :
    Decidable (IsPalindromicSuperdiagonal c) :=
  inferInstanceAs (Decidable (IsPalindromic c ∧ IsSuperdiagonal c))

/-- Unfolding equivalence for `IsPalindromicSuperdiagonal`. -/
@[simp, grind =]
theorem isPalindromicSuperdiagonal_iff {n : ℕ} {c : Composition n} :
    IsPalindromicSuperdiagonal c ↔ IsPalindromic c ∧ IsSuperdiagonal c :=
  Iff.rfl

/-- For positive `n`, the single-block composition of `n` is palindromic superdiagonal. -/
theorem isPalindromicSuperdiagonal_single {n : ℕ} (hn : 0 < n) :
    IsPalindromicSuperdiagonal (Composition.single n hn) :=
  ⟨isPalindromic_single hn, isSuperdiagonal_single hn⟩

/-- Casting the weight of a composition preserves `IsPalindromicSuperdiagonal`. -/
theorem isPalindromicSuperdiagonal_cast {m n : ℕ} (c : Composition m) (hmn : m = n) :
    IsPalindromicSuperdiagonal (c.cast hmn) ↔ IsPalindromicSuperdiagonal c := by
  subst hmn
  rfl

/-! ### 2. Subset-Counting Integer Binomial Coefficients -/

/-- Subset-counting binomial coefficient $\binom{n}{k}$ for $n \in \mathbb{Z}$ and
$k \in \mathbb{N}$: returns `n.toNat.choose k` when `0 ≤ n` and `0` when `n < 0`. Unlike the
polynomial extension `Ring.choose`, this vanishes whenever the upper index `n` is negative
(even at `k = 0`). -/
def subsetChoose (n : ℤ) (k : ℕ) : ℕ :=
  if 0 ≤ n then n.toNat.choose k else 0

/-- Definitional unfolding of `subsetChoose`. -/
theorem subsetChoose_def (n : ℤ) (k : ℕ) :
    subsetChoose n k = if 0 ≤ n then n.toNat.choose k else 0 :=
  rfl

/-- On natural-number upper arguments, `subsetChoose` agrees with `Nat.choose`. -/
@[simp, grind =]
theorem subsetChoose_natCast (n k : ℕ) : subsetChoose (n : ℤ) k = n.choose k := by
  simp [subsetChoose_def]

/-- When `n < 0`, `subsetChoose n k` vanishes. -/
theorem subsetChoose_of_neg {n : ℤ} (hn : n < 0) (k : ℕ) : subsetChoose n k = 0 := by
  rw [subsetChoose_def, ite_eq_right_iff]
  omega

/-- When `n < k`, `subsetChoose n k` vanishes. -/
theorem subsetChoose_of_lt {n : ℤ} {k : ℕ} (h : n < (k : ℤ)) : subsetChoose n k = 0 := by
  rw [subsetChoose_def]
  split_ifs with hn
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

/-- For nonnegative `n`, `subsetChoose n 0 = 1`. -/
theorem subsetChoose_zero_right {n : ℤ} (hn : 0 ≤ n) : subsetChoose n 0 = 1 := by
  simp [subsetChoose_def, hn]

/-- For nonnegative `n : ℤ`, casting `subsetChoose n k` to `ℤ` agrees with `Ring.choose n k`. -/
theorem natCast_subsetChoose_eq_ringChoose {n : ℤ} (hn : 0 ≤ n) (k : ℕ) :
    (subsetChoose n k : ℤ) = Ring.choose n k := by
  lift n to ℕ using hn
  rw [subsetChoose_natCast, Ring.choose_natCast]

/-- Two-integer subset-counting binomial coefficient $\binom{n}{k}$ for $n, k \in \mathbb{Z}$:
returns `n.toNat.choose k.toNat` when `0 ≤ n` and `0 ≤ k`, and `0` otherwise. -/
def subsetBinom (n k : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ k then n.toNat.choose k.toNat else 0

/-- Definitional unfolding of `subsetBinom`. -/
theorem subsetBinom_def (n k : ℤ) :
    subsetBinom n k = if 0 ≤ n ∧ 0 ≤ k then n.toNat.choose k.toNat else 0 :=
  rfl

/-- Evaluating `subsetBinom` at a cast natural lower index reduces to `subsetChoose`. -/
@[simp, grind =]
theorem subsetBinom_natCast_right (n : ℤ) (k : ℕ) : subsetBinom n (k : ℤ) = subsetChoose n k := by
  simp [subsetBinom_def, subsetChoose_def]

/-- On cast natural numbers, `subsetBinom` agrees with `Nat.choose`. -/
@[grind =]
theorem subsetBinom_natCast (n k : ℕ) : subsetBinom (n : ℤ) (k : ℤ) = n.choose k := by
  simp

/-- When `n < 0`, `subsetBinom n k` vanishes. -/
theorem subsetBinom_of_neg_left {n : ℤ} (hn : n < 0) (k : ℤ) : subsetBinom n k = 0 := by
  rw [subsetBinom_def, ite_eq_right_iff]
  omega

/-- When `k < 0`, `subsetBinom n k` vanishes. -/
theorem subsetBinom_of_neg_right (n : ℤ) {k : ℤ} (hk : k < 0) : subsetBinom n k = 0 := by
  rw [subsetBinom_def, ite_eq_right_iff]
  omega

/-- When `n < k`, `subsetBinom n k` vanishes. -/
theorem subsetBinom_of_lt {n k : ℤ} (h : n < k) : subsetBinom n k = 0 := by
  rw [subsetBinom_def]
  split_ifs with hnk
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

/-! ### 3. Total Carrier $\mathcal{S}_{\mathsf{Pal}}$ and Counting Sequences $s(n, k)$, $s(n)$ -/

/-- The total carrier $\mathcal{S}_{\mathsf{Pal}}$ of all palindromic superdiagonal compositions
across all weights $n \in \mathbb{N}$. -/
def PalindromicSuperdiagComp : Type :=
  Σ n : ℕ, {c : Composition n // IsPalindromicSuperdiagonal c}

/-- Decidable equality on `PalindromicSuperdiagComp`. -/
instance PalindromicSuperdiagComp.instDecidableEq : DecidableEq PalindromicSuperdiagComp :=
  inferInstanceAs (DecidableEq (Σ n : ℕ, {c : Composition n // IsPalindromicSuperdiagonal c}))

/-- Countability of `PalindromicSuperdiagComp`. -/
instance PalindromicSuperdiagComp.instCountable : Countable PalindromicSuperdiagComp :=
  inferInstanceAs (Countable (Σ n : ℕ, {c : Composition n // IsPalindromicSuperdiagonal c}))

/-- Default inhabitant of `PalindromicSuperdiagComp`, given by the empty composition of `0`. -/
instance PalindromicSuperdiagComp.instInhabited : Inhabited PalindromicSuperdiagComp :=
  ⟨⟨0, ⟨Composition.ones 0, isPalindromic_ones 0, fun i ↦ Fin.elim0 i⟩⟩⟩

/-- The weight $|\sigma| = n$ of a palindromic superdiagonal composition
$\sigma \in \mathcal{S}_{\mathsf{Pal}}$. -/
def PalindromicSuperdiagComp.weight (σ : PalindromicSuperdiagComp) : ℕ :=
  σ.1

/-- Definitional unfolding of `PalindromicSuperdiagComp.weight`. -/
theorem PalindromicSuperdiagComp.weight_def (σ : PalindromicSuperdiagComp) :
    σ.weight = σ.1 :=
  rfl

/-- Evaluation of `PalindromicSuperdiagComp.weight` on a sigma pair. -/
@[simp, grind =]
theorem PalindromicSuperdiagComp.weight_mk (n : ℕ)
    (c : {c : Composition n // IsPalindromicSuperdiagonal c}) :
    PalindromicSuperdiagComp.weight ⟨n, c⟩ = n :=
  rfl

/-- The number of parts $\rho(\sigma)$ of a palindromic superdiagonal composition
$\sigma \in \mathcal{S}_{\mathsf{Pal}}$. -/
def PalindromicSuperdiagComp.numParts (σ : PalindromicSuperdiagComp) : ℕ :=
  σ.2.1.length

/-- Definitional unfolding of `PalindromicSuperdiagComp.numParts`. -/
theorem PalindromicSuperdiagComp.numParts_def (σ : PalindromicSuperdiagComp) :
    σ.numParts = σ.2.1.length :=
  rfl

/-- Evaluation of `PalindromicSuperdiagComp.numParts` on a sigma pair. -/
@[simp, grind =]
theorem PalindromicSuperdiagComp.numParts_mk (n : ℕ)
    (c : {c : Composition n // IsPalindromicSuperdiagonal c}) :
    PalindromicSuperdiagComp.numParts ⟨n, c⟩ = c.1.length :=
  rfl

/-- Equivalence between the `(n, k)` weight-and-parts fiber of `PalindromicSuperdiagComp` and the
subtype of `k`-part palindromic superdiagonal compositions of `n`. -/
def PalindromicSuperdiagComp.fiberEquiv (n k : ℕ) :
    {σ : PalindromicSuperdiagComp // σ.weight = n ∧ σ.numParts = k} ≃
      {c : Composition n // IsPalindromicSuperdiagonal c ∧ c.length = k} where
  toFun x := ⟨x.1.2.1.cast x.2.1,
    (isPalindromicSuperdiagonal_cast x.1.2.1 x.2.1).mpr x.1.2.2,
    (congrArg List.length (Composition.cast_blocks x.1.2.1 x.2.1)).trans x.2.2⟩
  invFun c := ⟨⟨n, ⟨c.1, c.2.1⟩⟩, rfl, c.2.2⟩
  left_inv := by
    rintro ⟨⟨m, ⟨⟨blocks, hp, hs⟩, hc⟩⟩, rfl, hk⟩
    rfl
  right_inv := by
    rintro ⟨⟨blocks, hp, hs⟩, hc, hk⟩
    rfl

/-- Forward evaluation of `PalindromicSuperdiagComp.fiberEquiv`. -/
@[simp]
theorem PalindromicSuperdiagComp.fiberEquiv_apply (n k : ℕ)
    (x : {σ : PalindromicSuperdiagComp // σ.weight = n ∧ σ.numParts = k}) :
    (PalindromicSuperdiagComp.fiberEquiv n k x).1 = x.1.2.1.cast x.2.1 :=
  rfl

/-- Inverse evaluation of `PalindromicSuperdiagComp.fiberEquiv`. -/
@[simp]
theorem PalindromicSuperdiagComp.fiberEquiv_symm_apply (n k : ℕ)
    (c : {c : Composition n // IsPalindromicSuperdiagonal c ∧ c.length = k}) :
    (PalindromicSuperdiagComp.fiberEquiv n k).symm c = ⟨⟨n, ⟨c.1, c.2.1⟩⟩, rfl, c.2.2⟩ :=
  rfl

/-- Equivalence between the weight-`n` fiber of `PalindromicSuperdiagComp` and the subtype of
palindromic superdiagonal compositions of `n`. -/
def PalindromicSuperdiagComp.weightFiberEquiv (n : ℕ) :
    {σ : PalindromicSuperdiagComp // σ.weight = n} ≃
      {c : Composition n // IsPalindromicSuperdiagonal c} where
  toFun x := ⟨x.1.2.1.cast x.2, (isPalindromicSuperdiagonal_cast _ _).mpr x.1.2.2⟩
  invFun c := ⟨⟨n, c⟩, rfl⟩
  left_inv := by rintro ⟨⟨m, ⟨c, hc⟩⟩, rfl⟩; rfl
  right_inv := by rintro ⟨c, hc⟩; rfl

/-- Forward evaluation of `PalindromicSuperdiagComp.weightFiberEquiv`. -/
@[simp]
theorem PalindromicSuperdiagComp.weightFiberEquiv_apply (n : ℕ)
    (x : {σ : PalindromicSuperdiagComp // σ.weight = n}) :
    (PalindromicSuperdiagComp.weightFiberEquiv n x).1 = x.1.2.1.cast x.2 :=
  rfl

/-- Inverse evaluation of `PalindromicSuperdiagComp.weightFiberEquiv`. -/
@[simp]
theorem PalindromicSuperdiagComp.weightFiberEquiv_symm_apply (n : ℕ)
    (c : {c : Composition n // IsPalindromicSuperdiagonal c}) :
    (PalindromicSuperdiagComp.weightFiberEquiv n).symm c = ⟨⟨n, c⟩, rfl⟩ :=
  rfl

/-- The number $s(n, k)$ of palindromic superdiagonal compositions of $n$ with exactly $k$ parts. -/
def palindromicSuperdiagPartsCount (n k : ℕ) : ℕ :=
  #{c : Composition n | IsPalindromicSuperdiagonal c ∧ c.length = k}

/-- Definitional unfolding of `palindromicSuperdiagPartsCount`. -/
theorem palindromicSuperdiagPartsCount_def (n k : ℕ) :
    palindromicSuperdiagPartsCount n k =
      #{c : Composition n | IsPalindromicSuperdiagonal c ∧ c.length = k} :=
  rfl

/-- There is a unique `0`-part palindromic superdiagonal composition of `0`. -/
@[simp]
theorem palindromicSuperdiagPartsCount_zero_zero :
    palindromicSuperdiagPartsCount 0 0 = 1 := by
  rw [palindromicSuperdiagPartsCount_def]
  decide

/-- No composition of `0` has `k + 1` parts. -/
@[simp]
theorem palindromicSuperdiagPartsCount_zero_succ (k : ℕ) :
    palindromicSuperdiagPartsCount 0 (k + 1) = 0 := by
  rw [palindromicSuperdiagPartsCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have h0 : c.length = 0 := c.length_eq_zero.mpr rfl
  omega

/-- No composition of `n + 1` has `0` parts. -/
@[simp]
theorem palindromicSuperdiagPartsCount_succ_zero (n : ℕ) :
    palindromicSuperdiagPartsCount (n + 1) 0 = 0 := by
  rw [palindromicSuperdiagPartsCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  exact (c.length_pos_of_pos (Nat.succ_pos n)).ne' hc.2

/-- If `n < (k + 1).choose 2`, there are no `k`-part palindromic superdiagonal compositions of
`n`. -/
theorem palindromicSuperdiagPartsCount_eq_zero_of_lt {n k : ℕ} (h : n < (k + 1).choose 2) :
    palindromicSuperdiagPartsCount n k = 0 := by
  rw [palindromicSuperdiagPartsCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ ⟨hc, hlen⟩
  rw [isPalindromicSuperdiagonal_iff] at hc
  have hle := choose_succ_two_le_of_isSuperdiagonal hc.2
  rw [hlen] at hle
  omega

/-- If `n < k`, there are no `k`-part palindromic superdiagonal compositions of `n`. -/
theorem palindromicSuperdiagPartsCount_eq_zero_of_length_gt {n k : ℕ} (h : n < k) :
    palindromicSuperdiagPartsCount n k = 0 := by
  rw [palindromicSuperdiagPartsCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ ⟨_, hlen⟩
  have hle := c.length_le
  omega

/-- The cardinality of the `(n, k)` fiber of `PalindromicSuperdiagComp` equals
`palindromicSuperdiagPartsCount n k`. -/
theorem natCard_palindromicSuperdiagComp_fiber (n k : ℕ) :
    Nat.card {σ : PalindromicSuperdiagComp // σ.weight = n ∧ σ.numParts = k} =
      palindromicSuperdiagPartsCount n k := by
  rw [Nat.card_congr (PalindromicSuperdiagComp.fiberEquiv n k), Nat.card_eq_fintype_card,
    Fintype.card_subtype, palindromicSuperdiagPartsCount_def]

/-- The total number $s(n)$ of palindromic superdiagonal compositions of $n$. -/
def palindromicSuperdiagCount (n : ℕ) : ℕ :=
  #{c : Composition n | IsPalindromicSuperdiagonal c}

/-- Definitional unfolding of `palindromicSuperdiagCount`. -/
theorem palindromicSuperdiagCount_def (n : ℕ) :
    palindromicSuperdiagCount n = #{c : Composition n | IsPalindromicSuperdiagonal c} :=
  rfl

/-- At `n = 0`, there is a single (empty) palindromic superdiagonal composition. -/
@[simp]
theorem palindromicSuperdiagCount_zero : palindromicSuperdiagCount 0 = 1 := by
  rw [palindromicSuperdiagCount_def]
  decide

/-- Decomposition of $s(n)$ by part count over `0 ≤ k ≤ n`. -/
theorem palindromicSuperdiagCount_eq_sum_range (n : ℕ) :
    palindromicSuperdiagCount n =
      ∑ k ∈ Finset.range (n + 1), palindromicSuperdiagPartsCount n k := by
  rw [palindromicSuperdiagCount_def,
    Finset.card_eq_sum_card_fiberwise (f := Composition.length) (t := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [palindromicSuperdiagPartsCount_def, Finset.filter_filter]
  · intro c _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le c.length_le)

/-- For `1 ≤ n`, $s(n)$ equals the finite sum $\sum_{k=1}^n s(n, k)$. -/
theorem palindromicSuperdiagCount_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) :
    palindromicSuperdiagCount n =
      ∑ k ∈ Finset.Icc 1 n, palindromicSuperdiagPartsCount n k := by
  rcases n with _ | m
  · omega
  · rw [palindromicSuperdiagCount_eq_sum_range, Finset.range_eq_Ico,
      ← Finset.insert_Ico_succ_left_eq_Ico (Nat.succ_pos (m + 1)),
      Finset.sum_insert (by simp), palindromicSuperdiagPartsCount_succ_zero, zero_add]
    rfl

/-- `palindromicSuperdiagPartsCount n` sums to `palindromicSuperdiagCount n`. -/
theorem hasSum_palindromicSuperdiagPartsCount (n : ℕ) :
    HasSum (palindromicSuperdiagPartsCount n) (palindromicSuperdiagCount n) := by
  rw [palindromicSuperdiagCount_eq_sum_range]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
  exact palindromicSuperdiagPartsCount_eq_zero_of_length_gt hk

/-- `palindromicSuperdiagPartsCount n` is summable over `ℕ`. -/
theorem summable_palindromicSuperdiagPartsCount (n : ℕ) :
    Summable (palindromicSuperdiagPartsCount n) :=
  (hasSum_palindromicSuperdiagPartsCount n).summable

/-- $s(n)$ equals the infinite series $\sum_{k=0}^\infty s(n, k)$. -/
theorem palindromicSuperdiagCount_eq_tsum (n : ℕ) :
    palindromicSuperdiagCount n = ∑' k : ℕ, palindromicSuperdiagPartsCount n k :=
  (hasSum_palindromicSuperdiagPartsCount n).tsum_eq.symm

/-- The positive-part series `k ↦ if 1 ≤ k then s(n, k) else 0` is summable for all `n : ℕ`. -/
theorem summable_ite_one_le_palindromicSuperdiagPartsCount (n : ℕ) :
    Summable (fun k : ℕ ↦ if 1 ≤ k then palindromicSuperdiagPartsCount n k else 0) := by
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
  split_ifs
  · exact palindromicSuperdiagPartsCount_eq_zero_of_length_gt hk
  · rfl

/-- For `1 ≤ n`, $s(n)$ equals $\sum_{k \ge 1} s(n, k)$. -/
theorem palindromicSuperdiagCount_eq_tsum_pos {n : ℕ} (hn : 1 ≤ n) :
    palindromicSuperdiagCount n =
      ∑' k : ℕ, if 1 ≤ k then palindromicSuperdiagPartsCount n k else 0 := by
  rcases n with _ | m
  · omega
  · rw [palindromicSuperdiagCount_eq_tsum]
    congr 1
    ext k
    rcases k with _ | k
    · simp
    · simp

/-! ### 4. Agarwal's $n$-Color Compositions and Colored Superdiagonal Compositions -/

/-- An $n$-color composition (colored composition in the sense of Agarwal) of `n`: an underlying
composition `comp` of `n` together with a choice of color in `Fin (comp.blocksFun i)` (`{1, ..., m}`
for a part of size `m`) for each block `i : Fin comp.length`. -/
@[ext]
structure NColorComposition (n : ℕ) where
  /-- The underlying integer composition of `n`. -/
  comp : Composition n
  /-- Assignment of one of `comp.blocksFun i` colors to each part `i`. -/
  color : ∀ i : Fin comp.length, Fin (comp.blocksFun i)

/-- Equivalence between `NColorComposition n` and the dependent sigma type over `Composition n`. -/
def NColorComposition.equivSigma (n : ℕ) :
    NColorComposition n ≃ Σ c : Composition n, ∀ i : Fin c.length, Fin (c.blocksFun i) where
  toFun σ := ⟨σ.comp, σ.color⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `NColorComposition.equivSigma`. -/
@[simp]
theorem NColorComposition.equivSigma_apply (n : ℕ) (σ : NColorComposition n) :
    NColorComposition.equivSigma n σ = ⟨σ.comp, σ.color⟩ :=
  rfl

/-- Inverse evaluation of `NColorComposition.equivSigma`. -/
@[simp]
theorem NColorComposition.equivSigma_symm_apply (n : ℕ)
    (p : Σ c : Composition n, ∀ i : Fin c.length, Fin (c.blocksFun i)) :
    (NColorComposition.equivSigma n).symm p = ⟨p.1, p.2⟩ :=
  rfl

/-- Decidable equality on `NColorComposition n`. -/
instance NColorComposition.instDecidableEq (n : ℕ) : DecidableEq (NColorComposition n) :=
  Equiv.decidableEq (NColorComposition.equivSigma n)

/-- Finite-type instance on `NColorComposition n`. -/
instance NColorComposition.instFintype (n : ℕ) : Fintype (NColorComposition n) :=
  Fintype.ofEquiv _ (NColorComposition.equivSigma n).symm

/-- There is a unique `0`-color composition of `0`, given by the empty composition with empty
coloring. -/
instance NColorComposition.instUniqueZero : Unique (NColorComposition 0) where
  default := ⟨Composition.ones 0, fun i ↦ Fin.elim0 i⟩
  uniq σ := by
    obtain ⟨c, col⟩ := σ
    have hc : c = Composition.ones 0 := c.eq_ones_iff_le_length.mpr (Nat.zero_le _)
    subst hc
    congr
    funext i
    exact Fin.elim0 i

/-- The number of $n$-color compositions with fixed underlying composition `c` equals the product
of the block sizes `c.blocks.prod`. -/
theorem NColorComposition.card_filter_comp_eq {n : ℕ} (c : Composition n) :
    #{σ : NColorComposition n | σ.comp = c} = c.blocks.prod := by
  have hbij : #{σ : NColorComposition n | σ.comp = c} =
      Fintype.card (∀ i : Fin c.length, Fin (c.blocksFun i)) := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij (fun col _ ↦ (⟨c, col⟩ : NColorComposition n)) ?_ ?_ ?_
    · intro col _
      simp
    · intro col₁ _ col₂ _ h
      injection h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨c', col⟩ := σ
      dsimp at hσ
      subst hσ
      exact ⟨col, Finset.mem_univ _, rfl⟩
  rw [hbij, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [← List.prod_ofFn, c.ofFn_blocksFun]

/-- An $n$-color composition is superdiagonal if its underlying composition is superdiagonal. -/
def NColorComposition.IsSuperdiagonal {n : ℕ} (σ : NColorComposition n) : Prop :=
  Papers.arxiv_2101_07733.IsSuperdiagonal σ.comp

/-- Definitional unfolding of `NColorComposition.IsSuperdiagonal`. -/
theorem NColorComposition.isSuperdiagonal_def {n : ℕ} (σ : NColorComposition n) :
    σ.IsSuperdiagonal = Papers.arxiv_2101_07733.IsSuperdiagonal σ.comp :=
  rfl

/-- Unfolding equivalence for `NColorComposition.IsSuperdiagonal`. -/
@[simp, grind =]
theorem NColorComposition.isSuperdiagonal_iff {n : ℕ} {σ : NColorComposition n} :
    σ.IsSuperdiagonal ↔ Papers.arxiv_2101_07733.IsSuperdiagonal σ.comp :=
  Iff.rfl

/-- Decidability of `NColorComposition.IsSuperdiagonal`. -/
instance NColorComposition.instDecidableIsSuperdiagonal {n : ℕ} (σ : NColorComposition n) :
    Decidable σ.IsSuperdiagonal :=
  inferInstanceAs (Decidable (Papers.arxiv_2101_07733.IsSuperdiagonal σ.comp))

/-- The number of colored superdiagonal compositions of `n` with exactly `m` parts. -/
def coloredSuperdiagPartsCount (n m : ℕ) : ℕ :=
  #{σ : NColorComposition n | σ.IsSuperdiagonal ∧ σ.comp.length = m}

/-- Definitional unfolding of `coloredSuperdiagPartsCount`. -/
theorem coloredSuperdiagPartsCount_def (n m : ℕ) :
    coloredSuperdiagPartsCount n m =
      #{σ : NColorComposition n | σ.IsSuperdiagonal ∧ σ.comp.length = m} :=
  rfl

/-- Expressing `coloredSuperdiagPartsCount n m` as the sum of block products over `m`-part
superdiagonal compositions of `n`. -/
theorem coloredSuperdiagPartsCount_eq_sum_blocks_prod (n m : ℕ) :
    coloredSuperdiagPartsCount n m =
      ∑ c ∈ {c : Composition n | IsSuperdiagonal c ∧ c.length = m}, c.blocks.prod := by
  rw [coloredSuperdiagPartsCount_def,
    Finset.card_eq_sum_card_fiberwise (f := NColorComposition.comp)
      (t := {c : Composition n | IsSuperdiagonal c ∧ c.length = m})]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [← NColorComposition.card_filter_comp_eq c]
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, NColorComposition.isSuperdiagonal_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [h] using hc, h⟩⟩
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      NColorComposition.isSuperdiagonal_iff] at hσ ⊢
    exact hσ

/-- At `n = 0, m = 0`, there is a unique colored superdiagonal composition. -/
@[simp]
theorem coloredSuperdiagPartsCount_zero_zero : coloredSuperdiagPartsCount 0 0 = 1 := by
  decide

/-- No colored superdiagonal composition of `0` has `m + 1` parts. -/
@[simp]
theorem coloredSuperdiagPartsCount_zero_succ (m : ℕ) :
    coloredSuperdiagPartsCount 0 (m + 1) = 0 := by
  rw [coloredSuperdiagPartsCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ ⟨_, hlen⟩
  have h0 : σ.comp.length = 0 := σ.comp.length_eq_zero.mpr rfl
  omega

/-- No colored superdiagonal composition of `n + 1` has `0` parts. -/
@[simp]
theorem coloredSuperdiagPartsCount_succ_zero (n : ℕ) :
    coloredSuperdiagPartsCount (n + 1) 0 = 0 := by
  rw [coloredSuperdiagPartsCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ ⟨_, hlen⟩
  exact (σ.comp.length_pos_of_pos (Nat.succ_pos n)).ne' hlen

/-- If `n < (m + 1).choose 2`, there are no `m`-part colored superdiagonal compositions of `n`. -/
theorem coloredSuperdiagPartsCount_eq_zero_of_lt {n m : ℕ} (h : n < (m + 1).choose 2) :
    coloredSuperdiagPartsCount n m = 0 := by
  rw [coloredSuperdiagPartsCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ ⟨hsup, hlen⟩
  have hle := choose_succ_two_le_of_isSuperdiagonal (NColorComposition.isSuperdiagonal_iff.mp hsup)
  rw [hlen] at hle
  omega

private lemma coloredSuperdiagPartsCount_eq_zero_of_length_gt {n m : ℕ} (h : n < m) :
    coloredSuperdiagPartsCount n m = 0 := by
  rw [coloredSuperdiagPartsCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ ⟨_, hlen⟩
  have hle := σ.comp.length_le
  omega

/-- The total number $c(n)$ of colored superdiagonal compositions of $n$. -/
def coloredSuperdiagCount (n : ℕ) : ℕ :=
  #{σ : NColorComposition n | σ.IsSuperdiagonal}

/-- Definitional unfolding of `coloredSuperdiagCount`. -/
theorem coloredSuperdiagCount_def (n : ℕ) :
    coloredSuperdiagCount n = #{σ : NColorComposition n | σ.IsSuperdiagonal} :=
  rfl

/-- At `n = 0`, there is a single (empty) colored superdiagonal composition. -/
@[simp]
theorem coloredSuperdiagCount_zero : coloredSuperdiagCount 0 = 1 := by
  decide

/-- Expressing $c(n)$ as the sum of block products over all superdiagonal compositions of $n$. -/
theorem coloredSuperdiagCount_eq_sum_blocks_prod (n : ℕ) :
    coloredSuperdiagCount n = ∑ c ∈ {c : Composition n | IsSuperdiagonal c}, c.blocks.prod := by
  rw [coloredSuperdiagCount_def,
    Finset.card_eq_sum_card_fiberwise (f := NColorComposition.comp)
      (t := {c : Composition n | IsSuperdiagonal c})]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [← NColorComposition.card_filter_comp_eq c]
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, NColorComposition.isSuperdiagonal_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [h] using hc, h⟩⟩
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      NColorComposition.isSuperdiagonal_iff] at hσ ⊢
    exact hσ

/-- Decomposition of $c(n)$ by part count over `0 ≤ m ≤ n`. -/
theorem coloredSuperdiagCount_eq_sum_range (n : ℕ) :
    coloredSuperdiagCount n =
      ∑ m ∈ Finset.range (n + 1), coloredSuperdiagPartsCount n m := by
  rw [coloredSuperdiagCount_def,
    Finset.card_eq_sum_card_fiberwise (f := fun σ : NColorComposition n ↦ σ.comp.length)
      (t := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coloredSuperdiagPartsCount_def, Finset.filter_filter]
  · intro σ _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le σ.comp.length_le)

/-- `coloredSuperdiagPartsCount n` sums to `coloredSuperdiagCount n`. -/
theorem hasSum_coloredSuperdiagPartsCount (n : ℕ) :
    HasSum (coloredSuperdiagPartsCount n) (coloredSuperdiagCount n) := by
  rw [coloredSuperdiagCount_eq_sum_range]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hm
  exact coloredSuperdiagPartsCount_eq_zero_of_length_gt hm

/-- `coloredSuperdiagPartsCount n` is summable over `ℕ`. -/
theorem summable_coloredSuperdiagPartsCount (n : ℕ) :
    Summable (coloredSuperdiagPartsCount n) :=
  (hasSum_coloredSuperdiagPartsCount n).summable

/-- $c(n)$ equals the infinite series $\sum_{m=0}^\infty c(n, m)$. -/
theorem coloredSuperdiagCount_eq_tsum (n : ℕ) :
    coloredSuperdiagCount n = ∑' m : ℕ, coloredSuperdiagPartsCount n m :=
  (hasSum_coloredSuperdiagPartsCount n).tsum_eq.symm

end Papers.arxiv_2101_07733
