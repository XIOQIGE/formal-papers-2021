module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianrui Xie, "On Symmetric Invertible
   Binary Pairing Functions", arXiv:2105.10752 (v1, 2021-05-22),
   https://arxiv.org/abs/2105.10752. Original paper copyright (c) 2021 Jianrui Xie, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode; Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Data.Nat.CantorPairing
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Algebraic Preliminaries for Symmetric Binary Pairing Functions

This module formalizes Sections 1–2 definitions and algebraic preliminaries from Jianrui Xie,
*On Symmetric Invertible Binary Pairing Functions* (`arXiv:2105.10752v1`, 2021-05-22):
1. Cantor's diagonal pairing rational formula and verification of the enumeration table
   (noting that at `(5, 9)`, `Nat.cantorPair 5 9 = 114`, whereas the printed figure gives `104`).
2. Extremum identities for `max` and `min` via `|x - y|`, the one-sided signum `sgnPrime`, and
   uniqueness of the least non-negative residue modulo `m > 0`.
3. Ordered subsets (`OrderedSubset`), the positive-integer pair universe `pairUniv` (`S_U`),
   antidiagonal slices `diagSlice i` (`S_i`) of size `⌊i / 2⌋`, the ordered sector
   `orderedPairSet` (`S_O`), binary strict monotonicity (`IsBinaryStrictlyMonotone`), and
   symmetric transposition sets (`symmetricSet`, `IsSymmetricSetOf`).

## Main declarations

* `Papers.arxiv_2105_10752.cantorPair_eq_half_rat`,
  `Papers.arxiv_2105_10752.bijective_cantorPair`,
  `Papers.arxiv_2105_10752.cantorPair_fig1_rows`: Cantor pairing formula and table check.
* `Papers.arxiv_2105_10752.two_mul_max_eq_add_add_abs_sub`,
  `Papers.arxiv_2105_10752.two_mul_min_eq_add_sub_abs_sub`,
  `Papers.arxiv_2105_10752.max_eq_half_add_add_abs_sub`,
  `Papers.arxiv_2105_10752.min_eq_half_add_sub_abs_sub`,
  `Papers.arxiv_2105_10752.sgnPrime`, `Papers.arxiv_2105_10752.leastNonnegResidue_spec`:
  extremum identities, one-sided signum, and least non-negative residue.
* `Papers.arxiv_2105_10752.OrderedSubset`, `Papers.arxiv_2105_10752.pairUniv`,
  `Papers.arxiv_2105_10752.diagSlice`, `Papers.arxiv_2105_10752.diagSliceSubset`,
  `Papers.arxiv_2105_10752.diagSliceOrderIso`, `Papers.arxiv_2105_10752.diagSliceNth`,
  `Papers.arxiv_2105_10752.card_diagSlice`, `Papers.arxiv_2105_10752.orderedPairSet`,
  `Papers.arxiv_2105_10752.orderedPairSubset`,
  `Papers.arxiv_2105_10752.IsBinaryStrictlyMonotone`, `Papers.arxiv_2105_10752.symmetricSet`,
  `Papers.arxiv_2105_10752.IsSymmetricSetOf`: ordered subsets, slices, and symmetry predicates.

## Source correspondence

* `20210522.tex` (`arXiv:2105.10752v1`):
  - Section 1, Eq. (1) & Figure 1: `cantorPair_eq_half_rat`, `bijective_cantorPair`,
    `cantorPair_fig1_rows`
  - Section 2, Eqs. (2)–(3): `two_mul_max_eq_add_add_abs_sub`, `two_mul_min_eq_add_sub_abs_sub`,
    `max_eq_half_add_add_abs_sub`, `min_eq_half_add_sub_abs_sub`
  - Section 2, Eq. (4): `sgnPrime`, `sgnPrime_eq_sign_sq_add_sign_div_two`, `cast_sgnPrime_rat`
  - Section 2, `%` declaration: `leastNonnegResidue_spec`, `leastNonnegResidue_unique`
  - Section 2, ``: `OrderedSubset`
  - Section 2, `` & Eq. (5): `pairUniv`, `mem_pairUniv`
  - Section 2, ``: `diagSlice`, `diagSliceSubset`, `diagSliceOrderIso`,
    `diagSliceNth`, `diagSliceFirst`, `diagSliceLast`, `card_diagSlice`
  - Section 2, `` (carrier & order): `orderedPairSet`, `orderedPairKey`,
    `instLinearOrderLexOrderedPairSet`, `orderedPairSubset`
  - Section 2, ``: `IsBinaryStrictlyMonotone`
  - Section 2, ``: `symmetricSet`, `IsSymmetricSetOf`,
    `isSymmetricSetOf_iff_eq`.

## Formalization Notes

* Section 1, Figure 1 (`20210522.tex:89`, `arXiv:2105.10752v1`): prints `104` at row `5`,
  column `9`, whereas `C(5, 9) = 114` (`cantorPair_fig1_rows`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2105_10752

open Function

/-! ### Section 1: Cantor pairing function and Figure 1 -/

/-- Rational formula for Cantor's pairing function:
`C(m, n) = (1 / 2) * (m + n) * (m + n + 1) + n`. -/
theorem cantorPair_eq_half_rat (m n : ℕ) :
    (Nat.cantorPair m n : ℚ) =
      (1 / 2 : ℚ) * ((m : ℚ) + n) * ((m : ℚ) + n + 1) + n := by
  have htwo : ((2 * Nat.cantorPair m n : ℕ) : ℚ) =
      (((m + n) * (m + n + 1) + 2 * n : ℕ) : ℚ) := by
    exact_mod_cast Nat.two_mul_cantorPair m n
  push_cast at htwo
  linarith

/-- Cantor's pairing function `Function.uncurry Nat.cantorPair : ℕ × ℕ → ℕ` is a bijection. -/
theorem bijective_cantorPair : Bijective (uncurry Nat.cantorPair) :=
  Nat.bijective_uncurry_cantorPair

/-- Verification of the `10 × 10` table of Cantor pairing values `C(m, n)` for `0 ≤ m, n ≤ 9`. -/
theorem cantorPair_fig1_rows :
    (List.range 10).map (fun m ↦ (List.range 10).map (fun n ↦ Nat.cantorPair m n)) =
      [ [0,  2,  5,  9, 14, 20, 27, 35, 44,  54],
        [1,  4,  8, 13, 19, 26, 34, 43, 53,  64],
        [3,  7, 12, 18, 25, 33, 42, 52, 63,  75],
        [6, 11, 17, 24, 32, 41, 51, 62, 74,  87],
        [10, 16, 23, 31, 40, 50, 61, 73, 86, 100],
        [15, 22, 30, 39, 49, 60, 72, 85, 99, 114],
        [21, 29, 38, 48, 59, 71, 84, 98, 113, 129],
        [28, 37, 47, 58, 70, 83, 97, 112, 128, 145],
        [36, 46, 57, 69, 82, 96, 111, 127, 144, 162],
        [45, 56, 68, 81, 95, 110, 126, 143, 161, 180] ] := by
  simp only [Nat.cantorPair_eq_mul_div_two]
  decide

/-! ### Section 2: Extremum identities, `sgn'`, and least non-negative residue -/

/-- Twice `max x y` equals `x + y + |x - y|` in any linearly ordered abelian group. -/
theorem two_mul_max_eq_add_add_abs_sub {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (x y : α) :
    2 • max x y = x + y + |x - y| := by
  simpa only [abs_sub_comm] using two_nsmul_sup_eq_add_add_abs_sub x y

/-- Twice `min x y` equals `x + y - |x - y|` in any linearly ordered abelian group. -/
theorem two_mul_min_eq_add_sub_abs_sub {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (x y : α) :
    2 • min x y = x + y - |x - y| := by
  simpa only [abs_sub_comm] using two_nsmul_inf_eq_add_sub_abs_sub x y

/-- Extremum representation `max x y = (1 / 2) * (x + y + |x - y|)` in any ordered field. -/
theorem max_eq_half_add_add_abs_sub {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (x y : α) :
    max x y = (1 / 2 : α) * (x + y + |x - y|) := by
  have h := two_mul_max_eq_add_add_abs_sub x y
  rw [two_nsmul, ← two_mul] at h
  have h2ne : (2 : α) ≠ 0 := two_ne_zero
  rw [← h, ← mul_assoc, one_div, inv_mul_cancel₀ h2ne, one_mul]

/-- Extremum representation `min x y = (1 / 2) * (x + y - |x - y|)` in any ordered field. -/
theorem min_eq_half_add_sub_abs_sub {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (x y : α) :
    min x y = (1 / 2 : α) * (x + y - |x - y|) := by
  have h := two_mul_min_eq_add_sub_abs_sub x y
  rw [two_nsmul, ← two_mul] at h
  have h2ne : (2 : α) ≠ 0 := two_ne_zero
  rw [← h, ← mul_assoc, one_div, inv_mul_cancel₀ h2ne, one_mul]

/-- One-sided signum function `sgn'(x)`, equal to `0` for `x ≤ 0` and `1` for `x > 0`. -/
@[pp_nodot]
def sgnPrime (x : ℤ) : ℤ :=
  if 0 < x then 1 else 0

/-- Definitional formula for `sgnPrime`. -/
theorem sgnPrime_def (x : ℤ) : sgnPrime x = if 0 < x then 1 else 0 := by
  rfl

@[simp, grind =]
theorem sgnPrime_of_nonpos {x : ℤ} (hx : x ≤ 0) : sgnPrime x = 0 := by
  simp [sgnPrime_def, hx]

@[simp, grind =]
theorem sgnPrime_of_pos {x : ℤ} (hx : 0 < x) : sgnPrime x = 1 := by
  simp [sgnPrime_def, hx]

/-- Value of `sgnPrime` at `0`. -/
theorem sgnPrime_zero : sgnPrime 0 = 0 :=
  sgnPrime_of_nonpos le_rfl

/-- Twice `sgnPrime x` equals `Int.sign x ^ 2 + Int.sign x`. -/
theorem two_mul_sgnPrime (x : ℤ) : 2 * sgnPrime x = Int.sign x ^ 2 + Int.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hs : Int.sign x = -1 := Int.sign_eq_neg_one_iff_neg.mpr hx
    rw [sgnPrime_of_nonpos hx.le, hs]
    norm_num
  · simp
  · have hs : Int.sign x = 1 := Int.sign_eq_one_iff_pos.mpr hx
    rw [sgnPrime_of_pos hx, hs]
    norm_num

/-- Integer algebraic identity `sgnPrime x = (Int.sign x ^ 2 + Int.sign x) / 2`. -/
theorem sgnPrime_eq_sign_sq_add_sign_div_two (x : ℤ) :
    sgnPrime x = (Int.sign x ^ 2 + Int.sign x) / 2 := by
  have h := two_mul_sgnPrime x
  omega

/-- Rational algebraic identity `(sgnPrime x : ℚ) = ((Int.sign x : ℚ) ^ 2 + Int.sign x) / 2`. -/
theorem cast_sgnPrime_rat (x : ℤ) :
    (sgnPrime x : ℚ) = ((Int.sign x : ℚ) ^ 2 + Int.sign x) / 2 := by
  have h : ((2 * sgnPrime x : ℤ) : ℚ) = ((Int.sign x ^ 2 + Int.sign x : ℤ) : ℚ) := by
    exact_mod_cast two_mul_sgnPrime x
  push_cast at h
  linarith

/-- For `m > 0`, `n % (m : ℤ)` is the least non-negative residue of `n` modulo `m`. -/
theorem leastNonnegResidue_spec (n : ℤ) {m : ℕ} (hm : 0 < m) :
    0 ≤ n % (m : ℤ) ∧ n % (m : ℤ) < m ∧ (m : ℤ) ∣ (n - n % (m : ℤ)) := by
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  refine ⟨Int.emod_nonneg n hm_pos.ne', Int.emod_lt_of_pos n hm_pos, ?_⟩
  rw [← dvd_neg, neg_sub]
  exact ((Int.emod_eq_iff hm_pos.ne').mp rfl).2.2

/-- Uniqueness of the least non-negative residue modulo `m > 0`. -/
theorem leastNonnegResidue_unique (n r : ℤ) {m : ℕ} (hm : 0 < m) (h0 : 0 ≤ r) (hlt : r < m)
    (hdvd : (m : ℤ) ∣ n - r) :
    r = n % (m : ℤ) := by
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  refine ((Int.emod_eq_iff hm_pos.ne').mpr ⟨h0, ?_, ?_⟩).symm
  · simpa using hlt
  · rw [← dvd_neg, neg_sub]
    exact hdvd

/-! ### Section 2: Ordered subsets, diagonal slices `S_i`, and `S_O` carrier -/

/-- An *ordered subset* of an unordered ambient set `B : Set α`: a subset `carrier ⊆ B`
equipped with a total order `order : LinearOrder (Lex carrier)` (using `Lex` so any ambient
partial order on `α` cannot conflict with the subset order). -/
structure OrderedSubset {α : Type*} (B : Set α) where
  /-- Underlying subset of `B`. -/
  carrier : Set α
  /-- Inclusion into the ambient unordered set `B`. -/
  subset_mem : carrier ⊆ B
  /-- Linear order on `Lex carrier`. -/
  order : LinearOrder (Lex carrier)

instance instMembershipOrderedSubset {α : Type*} {B : Set α} :
    Membership α (OrderedSubset B) where
  mem A x := x ∈ A.carrier

@[simp]
theorem mem_orderedSubset_iff {α : Type*} {B : Set α} {A : OrderedSubset B} {x : α} :
    x ∈ A ↔ x ∈ A.carrier :=
  Iff.rfl

/-- Unordered set `S_U = {(x, y) | x ∈ ℕ+, y ∈ ℕ+}` of all positive integer pairs. -/
@[expose]
def pairUniv : Set (ℕ+ × ℕ+) :=
  Set.univ

/-- Definitional formula for `pairUniv`. -/
theorem pairUniv_def : pairUniv = Set.univ := by
  rfl

@[simp]
theorem mem_pairUniv (p : ℕ+ × ℕ+) : p ∈ pairUniv :=
  Set.mem_univ p

/-- The `i`-th antidiagonal ordered subset `S_i = {(x, y) ∈ S_U | x + y = i, x ≥ y}`.
Nonempty precisely when `1 < i`. -/
@[expose]
def diagSlice (i : ℕ+) : Set (ℕ+ × ℕ+) :=
  {p | p.1 + p.2 = i ∧ p.2 ≤ p.1}

/-- Definitional formula for `diagSlice`. -/
theorem diagSlice_def (i : ℕ+) : diagSlice i = {p : ℕ+ × ℕ+ | p.1 + p.2 = i ∧ p.2 ≤ p.1} := by
  rfl

@[simp, grind =]
theorem mem_diagSlice {i : ℕ+} {p : ℕ+ × ℕ+} :
    p ∈ diagSlice i ↔ p.1 + p.2 = i ∧ p.2 ≤ p.1 :=
  Iff.rfl

/-- Any element `(x, y) ∈ diagSlice i` forces `1 < i`. -/
theorem one_lt_of_mem_diagSlice {i : ℕ+} {p : ℕ+ × ℕ+} (hp : p ∈ diagSlice i) : 1 < i := by
  rw [mem_diagSlice] at hp
  have hx : 1 ≤ (p.1 : ℕ) := p.1.pos
  have hy : 1 ≤ (p.2 : ℕ) := p.2.pos
  have hsum : (p.1 : ℕ) + p.2 = i := by simpa using congrArg (fun k : ℕ+ ↦ (k : ℕ)) hp.1
  exact (PNat.coe_lt_coe 1 i).mp (by simp only [PNat.one_coe]; omega)

/-- Injectivity of the second coordinate on `Lex (diagSlice i)`. -/
theorem diagSlice_snd_injective (i : ℕ+) :
    Injective (fun p : Lex (diagSlice i) ↦ (ofLex p).1.2) := by
  intro p q hy
  rcases p with ⟨⟨x₁, y₁⟩, hp₁⟩
  rcases q with ⟨⟨x₂, y₂⟩, hp₂⟩
  rw [mem_diagSlice] at hp₁ hp₂
  have hsum₁ : (x₁ : ℕ) + y₁ = i := by
    simpa [PNat.add_coe] using congrArg (fun k : ℕ+ ↦ (k : ℕ)) hp₁.1
  have hsum₂ : (x₂ : ℕ) + y₂ = i := by
    simpa [PNat.add_coe] using congrArg (fun k : ℕ+ ↦ (k : ℕ)) hp₂.1
  have hy' : y₁ = y₂ := hy
  subst hy'
  have hx : x₁ = x₂ := PNat.eq (by omega)
  subst hx
  rfl

/-- Canonical total order on `Lex (diagSlice i)` ordered strictly by increasing second
coordinate `y`. -/
instance instLinearOrderLexDiagSlice (i : ℕ+) : LinearOrder (Lex (diagSlice i)) :=
  LinearOrder.lift' (fun p : Lex (diagSlice i) ↦ (ofLex p).1.2) (diagSlice_snd_injective i)

@[simp, grind =]
theorem diagSlice_lt_iff {i : ℕ+} (p q : Lex (diagSlice i)) :
    p < q ↔ (ofLex p).1.2 < (ofLex q).1.2 :=
  Iff.rfl

@[simp, grind =]
theorem diagSlice_le_iff {i : ℕ+} (p q : Lex (diagSlice i)) :
    p ≤ q ↔ (ofLex p).1.2 ≤ (ofLex q).1.2 :=
  Iff.rfl

/-- `diagSlice i` packaged as an `OrderedSubset pairUniv`. -/
@[expose]
def diagSliceSubset (i : ℕ+) : OrderedSubset pairUniv where
  carrier := diagSlice i
  subset_mem := Set.subset_univ _
  order := instLinearOrderLexDiagSlice i

@[simp]
theorem diagSliceSubset_carrier (i : ℕ+) : (diagSliceSubset i).carrier = diagSlice i := by
  rfl

/-- Order of `diagSliceSubset i`. -/
theorem diagSliceSubset_order (i : ℕ+) :
    (diagSliceSubset i).order = instLinearOrderLexDiagSlice i := by
  rfl

/-- Explicit order isomorphism `Fin ((i : ℕ) / 2) ≃o Lex (diagSlice i)`, listing `diagSlice i` as
`(i - 1, 1), (i - 2, 2), ..., (i - ⌊i / 2⌋, ⌊i / 2⌋)`. -/
def diagSliceOrderIso (i : ℕ+) : Fin ((i : ℕ) / 2) ≃o Lex (diagSlice i) where
  toFun k :=
    toLex ⟨((⟨(i : ℕ) - (k.1 + 1), by have hk := k.2; omega⟩ : ℕ+),
        (⟨k.1 + 1, Nat.succ_pos _⟩ : ℕ+)),
      mem_diagSlice.mpr ⟨PNat.eq (by
        change ((i : ℕ) - (k.1 + 1)) + (k.1 + 1) = (i : ℕ)
        have hk := k.2
        omega),
        (PNat.coe_le_coe _ _).mp (by
          change k.1 + 1 ≤ (i : ℕ) - (k.1 + 1)
          have hk := k.2
          omega)⟩⟩
  invFun p := ⟨((ofLex p).1.2 : ℕ) - 1, by
    have hp := mem_diagSlice.mp (ofLex p).2
    have hy : 1 ≤ ((ofLex p).1.2 : ℕ) := (ofLex p).1.2.pos
    have hsum : ((ofLex p).1.1 : ℕ) + (ofLex p).1.2 = i := by
      simpa using congrArg (fun k : ℕ+ ↦ (k : ℕ)) hp.1
    have hle : ((ofLex p).1.2 : ℕ) ≤ (ofLex p).1.1 := (PNat.coe_le_coe _ _).mpr hp.2
    omega⟩
  left_inv k := by
    ext
    dsimp
  right_inv p := by
    apply ofLex.injective
    apply Subtype.ext
    apply Prod.ext <;> apply PNat.eq
    · change (i : ℕ) - (((ofLex p).1.2 : ℕ) - 1 + 1) = (ofLex p).1.1
      have hp := mem_diagSlice.mp (ofLex p).2
      have hsum : ((ofLex p).1.1 : ℕ) + (ofLex p).1.2 = i := by
        simpa using congrArg (fun k : ℕ+ ↦ (k : ℕ)) hp.1
      have hy : 1 ≤ ((ofLex p).1.2 : ℕ) := (ofLex p).1.2.pos
      omega
    · change ((ofLex p).1.2 : ℕ) - 1 + 1 = (ofLex p).1.2
      have hy : 1 ≤ ((ofLex p).1.2 : ℕ) := (ofLex p).1.2.pos
      omega
  map_rel_iff' {a b} := by
    refine (PNat.coe_le_coe (⟨a.1 + 1, Nat.succ_pos _⟩ : ℕ+)
      (⟨b.1 + 1, Nat.succ_pos _⟩ : ℕ+)).symm.trans ?_
    change a.1 + 1 ≤ b.1 + 1 ↔ a ≤ b
    exact Nat.add_le_add_iff_right.trans Fin.le_def.symm

@[simp, grind =]
theorem coe_diagSliceOrderIso_apply_fst (i : ℕ+) (k : Fin ((i : ℕ) / 2)) :
    ((ofLex (diagSliceOrderIso i k)).1.1 : ℕ) = (i : ℕ) - (k.1 + 1) := by
  rfl

@[simp, grind =]
theorem coe_diagSliceOrderIso_apply_snd (i : ℕ+) (k : Fin ((i : ℕ) / 2)) :
    ((ofLex (diagSliceOrderIso i k)).1.2 : ℕ) = k.1 + 1 := by
  rfl

@[simp, grind =]
theorem val_diagSliceOrderIso_symm_apply (i : ℕ+) (p : Lex (diagSlice i)) :
    ((diagSliceOrderIso i).symm p).1 = ((ofLex p).1.2 : ℕ) - 1 := by
  rfl

/-- Finite enumeration instance for `diagSlice i` derived from `diagSliceOrderIso i`. -/
instance instFintypeDiagSlice (i : ℕ+) : Fintype (diagSlice i) :=
  Fintype.ofEquiv _ (Equiv.trans (diagSliceOrderIso i).toEquiv ofLex)

/-- The cardinality of `diagSlice i` is `⌊i / 2⌋`. -/
theorem card_diagSlice (i : ℕ+) : Fintype.card (diagSlice i) = (i : ℕ) / 2 := by
  rw [Fintype.card_congr (Equiv.trans toLex (diagSliceOrderIso i).symm.toEquiv), Fintype.card_fin]

/-- `diagSlice i` is nonempty iff `1 < i`. -/
theorem diagSlice_nonempty_iff {i : ℕ+} : (diagSlice i).Nonempty ↔ 1 < i := by
  constructor
  · rintro ⟨p, hp⟩
    exact one_lt_of_mem_diagSlice hp
  · intro hi
    have hlt : 0 < (i : ℕ) / 2 := by
      have hi' : 1 < (i : ℕ) := by simpa using (PNat.coe_lt_coe 1 i).mpr hi
      omega
    exact ⟨(ofLex (diagSliceOrderIso i ⟨0, hlt⟩)).1, (ofLex (diagSliceOrderIso i ⟨0, hlt⟩)).2⟩

/-- 1-based indexing `S_i(a)` on `diagSlice i` for `1 ≤ a ≤ ⌊i / 2⌋`. -/
def diagSliceNth (i a : ℕ+) (ha : (a : ℕ) ≤ (i : ℕ) / 2) : Lex (diagSlice i) :=
  diagSliceOrderIso i ⟨(a : ℕ) - 1, by have ha1 : 1 ≤ (a : ℕ) := a.pos; omega⟩

/-- Definitional formula for `diagSliceNth`. -/
theorem diagSliceNth_def (i a : ℕ+) (ha : (a : ℕ) ≤ (i : ℕ) / 2) :
    diagSliceNth i a ha =
      diagSliceOrderIso i ⟨(a : ℕ) - 1, by have ha1 : 1 ≤ (a : ℕ) := a.pos; omega⟩ := by
  rfl

@[simp, grind =]
theorem coe_diagSliceNth (i a : ℕ+) (ha : (a : ℕ) ≤ (i : ℕ) / 2) :
    (ofLex (diagSliceNth i a ha)).1 =
      ((⟨(i : ℕ) - a, by have ha1 : 1 ≤ (a : ℕ) := a.pos; omega⟩ : ℕ+), a) := by
  rw [diagSliceNth_def]
  apply Prod.ext <;> apply PNat.eq
  · rw [coe_diagSliceOrderIso_apply_fst]
    have ha1 : 1 ≤ (a : ℕ) := a.pos
    dsimp
    omega
  · rw [coe_diagSliceOrderIso_apply_snd]
    have ha1 : 1 ≤ (a : ℕ) := a.pos
    dsimp
    omega

/-- Monotonicity of 1-based indexing `S_i(a)` with respect to the second coordinate:
`y₁ < y₂ ↔ a < b`. -/
theorem diagSliceNth_snd_lt_iff {i a b : ℕ+} (ha : (a : ℕ) ≤ (i : ℕ) / 2)
    (hb : (b : ℕ) ≤ (i : ℕ) / 2) :
    (ofLex (diagSliceNth i a ha)).1.2 < (ofLex (diagSliceNth i b hb)).1.2 ↔ a < b := by
  simp [coe_diagSliceNth]

/-- Strict order on 1-based indexing: `diagSliceNth i a < diagSliceNth i b ↔ a < b`. -/
theorem diagSliceNth_lt_iff {i a b : ℕ+} (ha : (a : ℕ) ≤ (i : ℕ) / 2)
    (hb : (b : ℕ) ≤ (i : ℕ) / 2) :
    diagSliceNth i a ha < diagSliceNth i b hb ↔ a < b :=
  (diagSlice_lt_iff _ _).trans (diagSliceNth_snd_lt_iff ha hb)

/-- The first element `(i - 1, 1)` of `diagSlice i` when `1 < i`. -/
def diagSliceFirst (i : ℕ+) (hi : 1 < i) : Lex (diagSlice i) :=
  diagSliceNth i 1 (by
    have hi' : 1 < (i : ℕ) := by simpa using (PNat.coe_lt_coe 1 i).mpr hi
    simp only [PNat.one_coe]
    omega)

/-- Definitional formula for `diagSliceFirst`. -/
theorem diagSliceFirst_def (i : ℕ+) (hi : 1 < i) :
    diagSliceFirst i hi =
      diagSliceNth i 1 (by
        have hi' : 1 < (i : ℕ) := by simpa using (PNat.coe_lt_coe 1 i).mpr hi
        simp only [PNat.one_coe]
        omega) := by
  rfl

@[simp, grind =]
theorem coe_diagSliceFirst (i : ℕ+) (hi : 1 < i) :
    (ofLex (diagSliceFirst i hi)).1 =
      ((⟨(i : ℕ) - 1, by
        have hi' : 1 < (i : ℕ) := by simpa using (PNat.coe_lt_coe 1 i).mpr hi
        omega⟩ : ℕ+), 1) := by
  rw [diagSliceFirst_def, coe_diagSliceNth]
  apply Prod.ext <;> apply PNat.eq <;> rfl

/-- `(i - 1, 1)` is the minimum element of `diagSlice i`. -/
theorem diagSliceFirst_le {i : ℕ+} (hi : 1 < i) (p : Lex (diagSlice i)) :
    diagSliceFirst i hi ≤ p := by
  rw [diagSlice_le_iff, coe_diagSliceFirst]
  exact one_le

/-- The last element `(i - ⌊i / 2⌋, ⌊i / 2⌋)` of `diagSlice i` when `1 < i`. -/
def diagSliceLast (i : ℕ+) (hi : 1 < i) : Lex (diagSlice i) :=
  diagSliceNth i (⟨(i : ℕ) / 2, by
    have hi' : 1 < (i : ℕ) := by simpa using (PNat.coe_lt_coe 1 i).mpr hi
    omega⟩ : ℕ+) le_rfl

/-- Definitional formula for `diagSliceLast`. -/
theorem diagSliceLast_def (i : ℕ+) (hi : 1 < i) :
    diagSliceLast i hi =
      diagSliceNth i (⟨(i : ℕ) / 2, by
        have hi' : 1 < (i : ℕ) := by simpa using (PNat.coe_lt_coe 1 i).mpr hi
        omega⟩ : ℕ+) le_rfl := by
  rfl

@[simp, grind =]
theorem coe_diagSliceLast (i : ℕ+) (hi : 1 < i) :
    (ofLex (diagSliceLast i hi)).1 =
      ((⟨(i : ℕ) - (i : ℕ) / 2, by
        have hi' : 1 < (i : ℕ) := by simpa using (PNat.coe_lt_coe 1 i).mpr hi
        omega⟩ : ℕ+),
        (⟨(i : ℕ) / 2, by
          have hi' : 1 < (i : ℕ) := by simpa using (PNat.coe_lt_coe 1 i).mpr hi
          omega⟩ : ℕ+)) := by
  rw [diagSliceLast_def]
  exact (coe_diagSliceNth i _ le_rfl).trans (Prod.ext (PNat.eq rfl) (PNat.eq rfl))

/-- `(i - ⌊i / 2⌋, ⌊i / 2⌋)` is the maximum element of `diagSlice i`. -/
theorem le_diagSliceLast {i : ℕ+} (hi : 1 < i) (p : Lex (diagSlice i)) :
    p ≤ diagSliceLast i hi := by
  rw [diagSlice_le_iff, coe_diagSliceLast]
  have hp := mem_diagSlice.mp (ofLex p).2
  have hsum : ((ofLex p).1.1 : ℕ) + (ofLex p).1.2 = i := by
    simpa using congrArg (fun k : ℕ+ ↦ (k : ℕ)) hp.1
  have hle : ((ofLex p).1.2 : ℕ) ≤ (ofLex p).1.1 := (PNat.coe_le_coe _ _).mpr hp.2
  exact (PNat.coe_le_coe _ _).mp (by dsimp; omega)

/-- The canonical ordered sector `S_O = {(x, y) ∈ S_U | y ≤ x}`. -/
@[expose]
def orderedPairSet : Set (ℕ+ × ℕ+) :=
  {p | p.2 ≤ p.1}

/-- Definitional formula for `orderedPairSet`. -/
theorem orderedPairSet_def : orderedPairSet = {p : ℕ+ × ℕ+ | p.2 ≤ p.1} := by
  rfl

@[simp, grind =]
theorem mem_orderedPairSet {p : ℕ+ × ℕ+} : p ∈ orderedPairSet ↔ p.2 ≤ p.1 :=
  Iff.rfl

/-- Antidiagonal-lexicographic key `(x + y, y) : ℕ+ ×ₗ ℕ+` on `Lex orderedPairSet`. -/
def orderedPairKey (p : Lex orderedPairSet) : ℕ+ ×ₗ ℕ+ :=
  toLex ((ofLex p).1.1 + (ofLex p).1.2, (ofLex p).1.2)

/-- Definitional formula for `orderedPairKey`. -/
theorem orderedPairKey_def (p : Lex orderedPairSet) :
    orderedPairKey p = toLex ((ofLex p).1.1 + (ofLex p).1.2, (ofLex p).1.2) := by
  rfl

/-- Injectivity of `orderedPairKey` on `Lex orderedPairSet`. -/
theorem orderedPairKey_injective : Injective orderedPairKey := by
  intro p q hk
  rcases p with ⟨⟨x₁, y₁⟩, h₁⟩
  rcases q with ⟨⟨x₂, y₂⟩, h₂⟩
  have hpair : (x₁ + y₁, y₁) = (x₂ + y₂, y₂) := congrArg ofLex hk
  rcases Prod.ext_iff.mp hpair with ⟨hsum, hy⟩
  dsimp at hsum hy
  subst hy
  have hx : x₁ = x₂ := by
    apply PNat.eq
    have h1 : (x₁ : ℕ) + y₁ = (x₂ : ℕ) + y₁ := by
      simpa using congrArg (fun k : ℕ+ ↦ (k : ℕ)) hsum
    omega
  subst hx
  rfl

/-- Canonical antidiagonal-lexicographic total order on `Lex orderedPairSet`, lifted directly
from `ℕ+ ×ₗ ℕ+` via `(x, y) ↦ toLex (x + y, y)`. -/
instance instLinearOrderLexOrderedPairSet : LinearOrder (Lex orderedPairSet) :=
  LinearOrder.lift' orderedPairKey orderedPairKey_injective

/-- Strict antidiagonal-lexicographic order characterization on `Lex orderedPairSet`. -/
theorem orderedPairSet_lt_iff (p q : Lex orderedPairSet) :
    p < q ↔ (ofLex p).1.1 + (ofLex p).1.2 < (ofLex q).1.1 + (ofLex q).1.2 ∨
      ((ofLex p).1.1 + (ofLex p).1.2 = (ofLex q).1.1 + (ofLex q).1.2 ∧
        (ofLex p).1.2 < (ofLex q).1.2) :=
  Prod.Lex.toLex_lt_toLex

/-- Non-strict antidiagonal-lexicographic order characterization on `Lex orderedPairSet`. -/
theorem orderedPairSet_le_iff (p q : Lex orderedPairSet) :
    p ≤ q ↔ (ofLex p).1.1 + (ofLex p).1.2 < (ofLex q).1.1 + (ofLex q).1.2 ∨
      ((ofLex p).1.1 + (ofLex p).1.2 = (ofLex q).1.1 + (ofLex q).1.2 ∧
        (ofLex p).1.2 ≤ (ofLex q).1.2) :=
  Prod.Lex.toLex_le_toLex

/-- `orderedPairSet` packaged as an `OrderedSubset pairUniv`. -/
@[expose]
def orderedPairSubset : OrderedSubset pairUniv where
  carrier := orderedPairSet
  subset_mem := Set.subset_univ _
  order := instLinearOrderLexOrderedPairSet

@[simp]
theorem orderedPairSubset_carrier : orderedPairSubset.carrier = orderedPairSet := by
  rfl

/-- Order of `orderedPairSubset`. -/
theorem orderedPairSubset_order : orderedPairSubset.order = instLinearOrderLexOrderedPairSet := by
  rfl

/-- A binary function `F : ℕ+ → ℕ+ → β` is *binary strictly monotone* on an ordered domain
`D : Set (ℕ+ × ℕ+)` (equipped with `[LinearOrder (Lex D)]`) if `F` is either strictly increasing
or strictly decreasing along `D`. -/
def IsBinaryStrictlyMonotone {β : Type*} [LT β] (D : Set (ℕ+ × ℕ+)) [LinearOrder (Lex D)]
    (F : ℕ+ → ℕ+ → β) : Prop :=
  (∀ ⦃p q : Lex D⦄, p < q → F (ofLex p).1.1 (ofLex p).1.2 < F (ofLex q).1.1 (ofLex q).1.2) ∨
    (∀ ⦃p q : Lex D⦄, p < q → F (ofLex q).1.1 (ofLex q).1.2 < F (ofLex p).1.1 (ofLex p).1.2)

/-- Definitional characterization of `IsBinaryStrictlyMonotone`. -/
theorem isBinaryStrictlyMonotone_def {β : Type*} [LT β] (D : Set (ℕ+ × ℕ+))
    [LinearOrder (Lex D)] (F : ℕ+ → ℕ+ → β) :
    IsBinaryStrictlyMonotone D F ↔
      (∀ ⦃p q : Lex D⦄, p < q → F (ofLex p).1.1 (ofLex p).1.2 < F (ofLex q).1.1 (ofLex q).1.2) ∨
        (∀ ⦃p q : Lex D⦄, p < q → F (ofLex q).1.1 (ofLex q).1.2 < F (ofLex p).1.1 (ofLex p).1.2) :=
  Iff.rfl

/-- The *symmetric set* `S-M = {(x, y) | (y, x) ∈ M}` of a binary relation/set `M`. -/
@[expose]
def symmetricSet {α : Type*} (M : Set (α × α)) : Set (α × α) :=
  {p | (p.2, p.1) ∈ M}

/-- Definitional formula for `symmetricSet`. -/
theorem symmetricSet_def {α : Type*} (M : Set (α × α)) :
    symmetricSet M = {p | (p.2, p.1) ∈ M} := by
  rfl

@[simp, grind =]
theorem mem_symmetricSet {α : Type*} {M : Set (α × α)} {p : α × α} :
    p ∈ symmetricSet M ↔ (p.2, p.1) ∈ M :=
  Iff.rfl

/-- Predicate that `N` is the symmetric set of `M`: `(x, y) ∈ M → (y, x) ∈ N` and
`(x, y) ∈ N → (y, x) ∈ M`. -/
def IsSymmetricSetOf {α : Type*} (N M : Set (α × α)) : Prop :=
  (∀ x y, (x, y) ∈ M → (y, x) ∈ N) ∧ (∀ x y, (x, y) ∈ N → (y, x) ∈ M)

/-- `IsSymmetricSetOf N M` uniquely characterizes `N` as `symmetricSet M`. -/
theorem isSymmetricSetOf_iff_eq {α : Type*} (N M : Set (α × α)) :
    IsSymmetricSetOf N M ↔ N = symmetricSet M := by
  constructor
  · rintro ⟨hMN, hNM⟩
    ext ⟨x, y⟩
    exact ⟨fun h ↦ hNM x y h, fun h ↦ hMN y x h⟩
  · rintro rfl
    exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

@[simp, grind =]
theorem symmetricSet_symmetricSet {α : Type*} (M : Set (α × α)) :
    symmetricSet (symmetricSet M) = M := by
  rfl

end Papers.arxiv_2105_10752
