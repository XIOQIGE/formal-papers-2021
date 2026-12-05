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

public import Papers.arxiv_2112_12125.FactorPersistence

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat

/-!
# Right-Special Boolean Factors of Finite Stewart Toeplitz Words

This module formalizes the finite right-special factor analysis (`rtspec`, `threers`, `twors`)
from Section 10 of Gabriele Fici and Jeffrey Shallit, *Properties of a Class of Toeplitz Words*
(`arXiv:2112.12125v1`, `fici-arxiv.tex`):

1. **Right-special boolean factors (`rtspec`)**: `IsRightSpecialBooleanFactor`,
   `IsRightSpecialAt`, `IsWalnutRightSpecialBooleanFactor`, and
   `IsRightSpecialBooleanFactor.isWalnutRightSpecialBooleanFactor`.
2. **At most two right-special factors of length $n \ge 1$ (`threers`)**:
   `boolWordsOfLength`, `walnutRightSpecialFinset`, `card_walnutRightSpecial_le_two`, and
   `not_exists_three_rightSpecial_stewartGet`.
3. **At least two right-special factors of length $n \ge 1$ (`twors`)**:
   `two_bool_infix_stewartWord_of_three_le_length`, `exists_two_rightSpecialBooleanFactor`,
   `exists_two_rightSpecialBooleanFactor_of_le_three_pow_sub_three`, and
   `exists_two_rightSpecial_stewartGet`.
-/

@[expose] public section

namespace Papers.arxiv_2112_12125

/-! ### 1. Right-Special Boolean Factors of Finite Toeplitz Words (`rtspec`) -/

/-- A boolean word `u : List Bool` is a **right-special boolean factor** of the finite Toeplitz
word `stewartWord t` if both boolean extensions `u ++ [false]` and `u ++ [true]` occur as
contiguous factors (`List.IsInfix`) of `stewartWord t`. -/
def IsRightSpecialBooleanFactor (t : List StewartPattern) (u : List Bool) : Prop :=
  (u ++ [false]).map StewartSymbol.ofBool <:+: stewartWord t ∧
    (u ++ [true]).map StewartSymbol.ofBool <:+: stewartWord t

/-- Definitional unfolding of `IsRightSpecialBooleanFactor`. -/
theorem isRightSpecialBooleanFactor_def (t : List StewartPattern) (u : List Bool) :
    IsRightSpecialBooleanFactor t u =
      ((u ++ [false]).map StewartSymbol.ofBool <:+: stewartWord t ∧
        (u ++ [true]).map StewartSymbol.ofBool <:+: stewartWord t) := rfl

@[simp, grind =] theorem isRightSpecialBooleanFactor_iff
    {t : List StewartPattern} {u : List Bool} :
    IsRightSpecialBooleanFactor t u ↔
      (u ++ [false]).map StewartSymbol.ofBool <:+: stewartWord t ∧
        (u ++ [true]).map StewartSymbol.ofBool <:+: stewartWord t := Iff.rfl

/-- Decidability of `IsRightSpecialBooleanFactor`. -/
instance instDecidableIsRightSpecialBooleanFactor (t : List StewartPattern) (u : List Bool) :
    Decidable (IsRightSpecialBooleanFactor t u) :=
  inferInstanceAs (Decidable ((u ++ [false]).map StewartSymbol.ofBool <:+: stewartWord t ∧
    (u ++ [true]).map StewartSymbol.ofBool <:+: stewartWord t))

/-- The index-based `Walnut` right-special predicate `rtspec(i, n, t)`: the length-`n` slice of
`stewartGet t` at index `i` is boolean, and there exists an index `j` whose length-`n` slice is
boolean, equals the slice at `i`, and is followed at offset `n` by a different symbol
`stewartGet t (i + n) ≠ stewartGet t (j + n)`. -/
def IsRightSpecialAt (t : List StewartPattern) (n i : ℕ) : Prop :=
  (∀ k < n, (stewartGet t (i + k)).isBoolean = true) ∧
    ∃ j : ℕ, (∀ k < n, (stewartGet t (j + k)).isBoolean = true) ∧
      stewartGet t (i + n) ≠ stewartGet t (j + n) ∧
      ∀ k < n, stewartGet t (i + k) = stewartGet t (j + k)

/-- Definitional unfolding of `IsRightSpecialAt`. -/
theorem isRightSpecialAt_def (t : List StewartPattern) (n i : ℕ) :
    IsRightSpecialAt t n i =
      ((∀ k < n, (stewartGet t (i + k)).isBoolean = true) ∧
        ∃ j : ℕ, (∀ k < n, (stewartGet t (j + k)).isBoolean = true) ∧
          stewartGet t (i + n) ≠ stewartGet t (j + n) ∧
          ∀ k < n, stewartGet t (i + k) = stewartGet t (j + k)) := rfl

@[simp, grind =] theorem isRightSpecialAt_iff {t : List StewartPattern} {n i : ℕ} :
    IsRightSpecialAt t n i ↔
      (∀ k < n, (stewartGet t (i + k)).isBoolean = true) ∧
        ∃ j : ℕ, (∀ k < n, (stewartGet t (j + k)).isBoolean = true) ∧
          stewartGet t (i + n) ≠ stewartGet t (j + n) ∧
          ∀ k < n, stewartGet t (i + k) = stewartGet t (j + k) := Iff.rfl

private theorem stewartGet_mod_add (t : List StewartPattern) (i k : ℕ) :
    stewartGet t (i % 3 ^ t.length + k) = stewartGet t (i + k) := by
  rw [← stewartGet_mod t (i % 3 ^ t.length + k), ← stewartGet_mod t (i + k)]
  exact congrArg (stewartGet t) (Nat.ModEq.add_right k (Nat.mod_modEq i (3 ^ t.length)))

private theorem stewartGet_add_mul_period (t : List StewartPattern) (i m k : ℕ) :
    stewartGet t (i + m * 3 ^ t.length + k) = stewartGet t (i + k) := by
  rw [← stewartGet_mod_add, Nat.add_mul_mod_self_right, stewartGet_mod_add]

/-- `IsRightSpecialAt t n` is periodic in `i` with period $3^{|t|}$. -/
@[grind =] theorem isRightSpecialAt_mod (t : List StewartPattern) (n i : ℕ) :
    IsRightSpecialAt t n (i % 3 ^ t.length) ↔ IsRightSpecialAt t n i := by
  simp only [IsRightSpecialAt, stewartGet_mod_add]

/-- Bounded-quantifier characterization of `IsRightSpecialAt t n i` within one period
$3^{|t|}$. -/
theorem isRightSpecialAt_iff_exists_lt (t : List StewartPattern) (n i : ℕ) :
    IsRightSpecialAt t n i ↔
      (∀ k < n, (stewartGet t (i + k)).isBoolean = true) ∧
        ∃ j < 3 ^ t.length, (∀ k < n, (stewartGet t (j + k)).isBoolean = true) ∧
          stewartGet t (i + n) ≠ stewartGet t (j + n) ∧
          ∀ k < n, stewartGet t (i + k) = stewartGet t (j + k) :=
  and_congr_right' ⟨fun ⟨j, hbool, hne, heq⟩ ↦
    ⟨j % 3 ^ t.length, Nat.mod_lt j (Nat.pow_pos (by decide)),
      fun k hk ↦ by rw [stewartGet_mod_add]; exact hbool k hk,
      by rw [stewartGet_mod_add]; exact hne,
      fun k hk ↦ by rw [stewartGet_mod_add]; exact heq k hk⟩,
    fun ⟨j, _, hbool, hne, heq⟩ ↦ ⟨j, hbool, hne, heq⟩⟩

/-- Decidability of `IsRightSpecialAt`. -/
instance instDecidableIsRightSpecialAt (t : List StewartPattern) (n i : ℕ) :
    Decidable (IsRightSpecialAt t n i) :=
  decidable_of_iff' _ (isRightSpecialAt_iff_exists_lt t n i)

/-- A boolean word `u : List Bool` is a **`Walnut` right-special boolean factor** of `t` if it
occurs at some index `i` satisfying `IsRightSpecialAt t u.length i`. -/
def IsWalnutRightSpecialBooleanFactor (t : List StewartPattern) (u : List Bool) : Prop :=
  ∃ i : ℕ, IsRightSpecialAt t u.length i ∧
    ∀ k (hk : k < u.length), stewartGet t (i + k) = StewartSymbol.ofBool u[k]

/-- Definitional unfolding of `IsWalnutRightSpecialBooleanFactor`. -/
theorem isWalnutRightSpecialBooleanFactor_def (t : List StewartPattern) (u : List Bool) :
    IsWalnutRightSpecialBooleanFactor t u =
      (∃ i : ℕ, IsRightSpecialAt t u.length i ∧
        ∀ k (hk : k < u.length), stewartGet t (i + k) = StewartSymbol.ofBool u[k]) := rfl

@[simp, grind =] theorem isWalnutRightSpecialBooleanFactor_iff
    {t : List StewartPattern} {u : List Bool} :
    IsWalnutRightSpecialBooleanFactor t u ↔
      ∃ i : ℕ, IsRightSpecialAt t u.length i ∧
        ∀ k (hk : k < u.length), stewartGet t (i + k) = StewartSymbol.ofBool u[k] := Iff.rfl

/-- Bounded-quantifier characterization of `IsWalnutRightSpecialBooleanFactor` within a single
period $3^{|t|}$. -/
theorem isWalnutRightSpecialBooleanFactor_iff_exists_lt
    (t : List StewartPattern) (u : List Bool) :
    IsWalnutRightSpecialBooleanFactor t u ↔
      ∃ i < 3 ^ t.length, IsRightSpecialAt t u.length i ∧
        ∀ k (hk : k < u.length), stewartGet t (i + k) = StewartSymbol.ofBool u[k] :=
  ⟨fun ⟨i, hrs, hget⟩ ↦ ⟨i % 3 ^ t.length, Nat.mod_lt i (Nat.pow_pos (by decide)),
    (isRightSpecialAt_mod t u.length i).mpr hrs,
    fun k hk ↦ by rw [stewartGet_mod_add]; exact hget k hk⟩,
  fun ⟨i, _, hrs, hget⟩ ↦ ⟨i, hrs, hget⟩⟩

/-- Decidability of `IsWalnutRightSpecialBooleanFactor`. -/
instance instDecidableIsWalnutRightSpecialBooleanFactor
    (t : List StewartPattern) (u : List Bool) :
    Decidable (IsWalnutRightSpecialBooleanFactor t u) :=
  decidable_of_iff' _ (isWalnutRightSpecialBooleanFactor_iff_exists_lt t u)

/-- Every non-wrapping right-special boolean factor of `stewartWord t` is a `Walnut` right-special
boolean factor of `t`. -/
theorem IsRightSpecialBooleanFactor.isWalnutRightSpecialBooleanFactor
    {t : List StewartPattern} {u : List Bool} (h : IsRightSpecialBooleanFactor t u) :
    IsWalnutRightSpecialBooleanFactor t u := by
  rcases h with ⟨hfalse, htrue⟩
  rw [infix_stewartWord_iff] at hfalse htrue
  rcases hfalse with ⟨i, _, hi⟩; rcases htrue with ⟨j, _, hj⟩
  have hi_get : ∀ k (hk : k < u.length), stewartGet t (i + k) = StewartSymbol.ofBool u[k] :=
    fun k hk ↦ by
      have h1 := hi k (by simp; omega); rwa [List.getElem_map, List.getElem_append_left hk] at h1
  have hj_get : ∀ k (hk : k < u.length), stewartGet t (j + k) = StewartSymbol.ofBool u[k] :=
    fun k hk ↦ by
      have h1 := hj k (by simp; omega); rwa [List.getElem_map, List.getElem_append_left hk] at h1
  refine ⟨i, ⟨fun k hk ↦ by rw [hi_get k hk]; exact StewartSymbol.isBoolean_ofBool _,
    j, fun k hk ↦ by rw [hj_get k hk]; exact StewartSymbol.isBoolean_ofBool _,
    by have h1 : stewartGet t (i + u.length) = .zero := by simpa using hi u.length (by simp)
       have h2 : stewartGet t (j + u.length) = .one := by simpa using hj u.length (by simp)
       rw [h1, h2]; decide,
    fun k hk ↦ by rw [hi_get k hk, hj_get k hk]⟩, hi_get⟩

/-! ### 2. At Most Two Right-Special Factors of Length `n ≥ 1` (`threers`) -/

/-- The finite set of all boolean words `u : List Bool` of length `n`. -/
def boolWordsOfLength (n : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).map ⟨List.ofFn, List.ofFn_injective⟩

/-- Definitional unfolding of `boolWordsOfLength`. -/
theorem boolWordsOfLength_def (n : ℕ) :
    boolWordsOfLength n =
      (Finset.univ : Finset (Fin n → Bool)).map ⟨List.ofFn, List.ofFn_injective⟩ := rfl

@[simp, grind =] theorem mem_boolWordsOfLength_iff {n : ℕ} {u : List Bool} :
    u ∈ boolWordsOfLength n ↔ u.length = n := by
  simp only [boolWordsOfLength, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and]
  refine ⟨by rintro ⟨f, rfl⟩; simp, fun hu ↦ ⟨fun k ↦ u[k.val]'(by omega), ?_⟩⟩
  exact List.ext_getElem (by simp [hu]) fun k _ _ ↦ by simp

/-- The finite set of length-`n` boolean words `u` satisfying
`IsWalnutRightSpecialBooleanFactor t u`. -/
def walnutRightSpecialFinset (t : List StewartPattern) (n : ℕ) : Finset (List Bool) :=
  (boolWordsOfLength n).filter (IsWalnutRightSpecialBooleanFactor t)

/-- Definitional unfolding of `walnutRightSpecialFinset`. -/
theorem walnutRightSpecialFinset_def (t : List StewartPattern) (n : ℕ) :
    walnutRightSpecialFinset t n =
      (boolWordsOfLength n).filter (IsWalnutRightSpecialBooleanFactor t) := rfl

@[simp, grind =] theorem mem_walnutRightSpecialFinset_iff
    {t : List StewartPattern} {n : ℕ} {u : List Bool} :
    u ∈ walnutRightSpecialFinset t n ↔
      u.length = n ∧ IsWalnutRightSpecialBooleanFactor t u := by
  simp [walnutRightSpecialFinset]

private theorem stewartGet_add_two_of_eq_ofBool (g : StewartPattern)
    (t' : List StewartPattern) (a : ℕ) (b : Bool)
    (h0 : stewartGet (g :: t') a = StewartSymbol.ofBool b)
    (h1 : stewartGet (g :: t') (a + 1) = StewartSymbol.ofBool b) :
    stewartGet (g :: t') (a + 2) = StewartSymbol.ofBool (!b) := by
  let r : Fin 3 := Fin.ofNat 3 a
  have hr1 : Fin.ofNat 3 (a + 1) = r + 1 := Fin.ext (by simp [r, Fin.add_def])
  have hr2 : Fin.ofNat 3 (a + 2) = r + 2 := Fin.ext (by simp [r, Fin.add_def])
  have hp : ∀ (g : StewartPattern) (r : Fin 3) (b : Bool),
      (r = g.holePos → g.patternGet (r + 1) = .ofBool b →
        g.patternGet (r + 2) = .ofBool (!b)) ∧
      (r + 1 = g.holePos → g.patternGet r = .ofBool b →
        g.patternGet (r + 2) = .ofBool (!b)) ∧
      g.patternGet r ≠ g.patternGet (r + 1) := by decide
  rw [stewartGet_cons] at h0 h1 ⊢; rw [hr1] at h1; rw [hr2]
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  by_cases ha0 : a % 3 = (g.holePos : ℕ)
  · simp only [show (a + 1) % 3 ≠ (g.holePos : ℕ) by omega, ↓reduceIte] at h1
    simp only [show (a + 2) % 3 ≠ (g.holePos : ℕ) by omega, ↓reduceIte]
    exact (hp g r b).1 (Fin.ext ha0) h1
  · by_cases ha1 : (a + 1) % 3 = (g.holePos : ℕ)
    · simp only [ha0, ↓reduceIte] at h0
      simp only [show (a + 2) % 3 ≠ (g.holePos : ℕ) by omega, ↓reduceIte]
      exact (hp g r b).2.1 (hr1 ▸ Fin.ext ha1) h0
    · simp only [ha0, ↓reduceIte] at h0; simp only [ha1, ↓reduceIte] at h1
      exact absurd (h0.trans h1.symm) (hp g r b).2.2

private theorem add_mod_three_eq_holePos_of_isRightSpecialAt
    (g : StewartPattern) (t' : List StewartPattern) {n i j : ℕ} (hn : 3 ≤ n)
    (hne : stewartGet (g :: t') (i + n) ≠ stewartGet (g :: t') (j + n))
    (heq : ∀ k < n, stewartGet (g :: t') (i + k) = stewartGet (g :: t') (j + k)) :
    (i + n) % 3 = (g.holePos : ℕ) ∧ (j + n) % 3 = (g.holePos : ℕ) := by
  have step (k : ℕ) (hik : (i + k) % 3 ≠ (g.holePos : ℕ))
      (hjk : (j + k) % 3 ≠ (g.holePos : ℕ)) (hk : k < n) : i % 3 = j % 3 := by
    have hkeq := heq k hk
    rw [stewartGet_cons, stewartGet_cons] at hkeq
    simp only [hik, hjk, ↓reduceIte] at hkeq
    have hfin := congrArg Fin.val (g.patternGet_injective hkeq)
    change (i + k) % 3 = (j + k) % 3 at hfin; omega
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  have hmod : i % 3 = j % 3 := by
    by_cases c0 : (i + 0) % 3 ≠ (g.holePos : ℕ) ∧ (j + 0) % 3 ≠ (g.holePos : ℕ)
    · exact step 0 c0.1 c0.2 (by omega)
    · by_cases c1 : (i + 1) % 3 ≠ (g.holePos : ℕ) ∧ (j + 1) % 3 ≠ (g.holePos : ℕ)
      · exact step 1 c1.1 c1.2 (by omega)
      · exact step 2 (by omega) (by omega) (by omega)
  have hmod_n : (i + n) % 3 = (j + n) % 3 := by omega
  have hi : (i + n) % 3 = (g.holePos : ℕ) := by
    by_contra hni
    rw [stewartGet_cons, stewartGet_cons] at hne
    simp only [hni, show (j + n) % 3 ≠ (g.holePos : ℕ) by omega, ↓reduceIte] at hne
    exact hne (congrArg g.patternGet (Fin.ext hmod_n))
  exact ⟨hi, by omega⟩

private def compressRightSpecial (n : ℕ) (u : List Bool) : List Bool :=
  (List.range (n / 3)).map fun r ↦ u.getD (n - 3 * (n / 3 - r)) false

private def expandRightSpecial (g : StewartPattern) (n : ℕ) (u' : List Bool) : List Bool :=
  (List.range n).map fun k ↦
    if (n - k) % 3 = 0 then u'.getD (n / 3 - (n - k) / 3) false
    else (g.patternGet (Fin.ofNat 3 ((g.holePos : ℕ) + 3 * n - (n - k)))).toBool false

@[simp] private theorem length_compressRightSpecial (n : ℕ) (u : List Bool) :
    (compressRightSpecial n u).length = n / 3 := by simp [compressRightSpecial]

private theorem getElem_compressRightSpecial {n : ℕ} {u : List Bool} (hu : u.length = n)
    (r : ℕ) (hr : r < n / 3) :
    (compressRightSpecial n u)[r]'(by simp [hr]) = u[n - 3 * (n / 3 - r)]'(by omega) := by
  simp [compressRightSpecial, List.getD,
    List.getElem?_eq_getElem (by omega : n - 3 * (n / 3 - r) < u.length)]

@[simp] private theorem length_expandRightSpecial (g : StewartPattern) (n : ℕ) (u' : List Bool) :
    (expandRightSpecial g n u').length = n := by simp [expandRightSpecial]

private theorem compressRightSpecial_expandRightSpecial (g : StewartPattern) (n : ℕ)
    {u' : List Bool} (hu' : u'.length = n / 3) :
    compressRightSpecial n (expandRightSpecial g n u') = u' := by
  refine List.ext_getElem (by simp [hu']) fun r hr1 _ ↦ ?_
  rw [getElem_compressRightSpecial (length_expandRightSpecial g n u') r (by simpa using hr1)]
  simp [expandRightSpecial, show (n - (n - 3 * (n / 3 - r))) % 3 = 0 by omega,
    show n / 3 - (n - (n - 3 * (n / 3 - r))) / 3 = r by omega,
    List.getD, List.getElem?_eq_getElem (by simpa [hu'] using hr1 : r < u'.length)]

private theorem stewartGet_cons_eq_ofBool_expandRightSpecial
    (g : StewartPattern) (t' : List StewartPattern) {n i' : ℕ}
    {u' : List Bool} (hu' : u'.length = n / 3)
    {i : ℕ} (hi : i + n = 3 * (i' + n / 3) + (g.holePos : ℕ))
    (hget : ∀ r (hr : r < n / 3),
      stewartGet t' (i' + r) = StewartSymbol.ofBool (u'[r]'(by omega)))
    (k : ℕ) (hk : k < n) :
    stewartGet (g :: t') (i + k) =
      StewartSymbol.ofBool ((expandRightSpecial g n u')[k]'(by simp [hk])) := by
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  rw [stewartGet_cons]; simp only [expandRightSpecial, List.getElem_map, List.getElem_range]
  by_cases hmod : (n - k) % 3 = 0
  · simp only [show (i + k) % 3 = (g.holePos : ℕ) by omega, hmod, ↓reduceIte,
      show (i + k) / 3 = i' + (n / 3 - (n - k) / 3) by omega,
      hget _ (by omega : n / 3 - (n - k) / 3 < n / 3), List.getD,
      List.getElem?_eq_getElem (by omega : n / 3 - (n - k) / 3 < u'.length), Option.getD_some]
  · have hik_mod : (i + k) % 3 ≠ (g.holePos : ℕ) := by omega
    have hfin_eq : Fin.ofNat 3 (i + k) = Fin.ofNat 3 ((g.holePos : ℕ) + 3 * n - (n - k)) :=
      Fin.ext (by change (i + k) % 3 = ((g.holePos : ℕ) + 3 * n - (n - k)) % 3; omega)
    simp only [hik_mod, hmod, ↓reduceIte, hfin_eq]
    exact (StewartSymbol.ofBool_toBool_of_isBoolean ((g.isBoolean_patternGet_iff _).mpr
      (by rw [← hfin_eq, ne_eq, Fin.ext_iff]; exact hik_mod)) false).symm

private theorem stewartGet_cons_mul_three_add_holePos
    (g : StewartPattern) (t' : List StewartPattern) (q : ℕ) :
    stewartGet (g :: t') (3 * q + (g.holePos : ℕ)) = stewartGet t' q := by
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  rw [stewartGet_cons]
  simp [show (3 * q + (g.holePos : ℕ)) % 3 = (g.holePos : ℕ) by omega,
    show (3 * q + (g.holePos : ℕ)) / 3 = q by omega]

private theorem compressRightSpecial_mem_and_eq_expandRightSpecial
    (g : StewartPattern) (t' : List StewartPattern) {n : ℕ} (hn : 3 ≤ n)
    {u : List Bool} (hu : u ∈ walnutRightSpecialFinset (g :: t') n) :
    compressRightSpecial n u ∈ walnutRightSpecialFinset t' (n / 3) ∧
      u = expandRightSpecial g n (compressRightSpecial n u) := by
  rw [mem_walnutRightSpecialFinset_iff] at hu
  rcases hu with ⟨rfl, i, ⟨_, j, _, hne, heq⟩, higet⟩
  have hmod := add_mod_three_eq_holePos_of_isRightSpecialAt g t' hn hne heq
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  let m := u.length / 3
  let i' := (i + u.length) / 3 - m; let j' := (j + u.length) / 3 - m
  have hi_eq : i + u.length = 3 * (i' + m) + (g.holePos : ℕ) := by dsimp [i', m]; omega
  have hj_eq : j + u.length = 3 * (j' + m) + (g.holePos : ℕ) := by dsimp [j', m]; omega
  let u' := compressRightSpecial u.length u
  have hu'len : u'.length = m := length_compressRightSpecial u.length u
  have at_grid {x : ℕ} (x' : ℕ) (hx : x + u.length = 3 * (x' + m) + (g.holePos : ℕ))
      (hxk : ∀ k < u.length, stewartGet (g :: t') (x + k) = stewartGet (g :: t') (i + k)) :
      ∀ r (hr : r < m), stewartGet t' (x' + r) = StewartSymbol.ofBool (u'[r]'(by omega)) :=
    fun r hr ↦ by
      have hk : u.length - 3 * (m - r) < u.length := by dsimp [m]; omega
      rw [← stewartGet_cons_mul_three_add_holePos g t' (x' + r),
        show 3 * (x' + r) + (g.holePos : ℕ) = x + (u.length - 3 * (m - r)) by omega,
        hxk _ hk, higet _ hk]
      congr 1; exact (getElem_compressRightSpecial rfl r hr).symm
  have hi'_get := at_grid i' hi_eq fun _ _ ↦ rfl
  have hj'_get := at_grid j' hj_eq fun k hk ↦ (heq k hk).symm
  have hne' : stewartGet t' (i' + m) ≠ stewartGet t' (j' + m) := fun hEq ↦ hne <| by
    rw [hi_eq, hj_eq, stewartGet_cons_mul_three_add_holePos,
      stewartGet_cons_mul_three_add_holePos, hEq]
  refine ⟨mem_walnutRightSpecialFinset_iff.mpr ⟨hu'len, i',
    ⟨fun r hr ↦ by rw [hi'_get r (hu'len ▸ hr)]; exact StewartSymbol.isBoolean_ofBool _,
     j', fun r hr ↦ by rw [hj'_get r (hu'len ▸ hr)]; exact StewartSymbol.isBoolean_ofBool _,
     by simpa [hu'len] using hne',
     fun r hr ↦ by rw [hi'_get r (hu'len ▸ hr), hj'_get r (hu'len ▸ hr)]⟩,
    fun r hr ↦ hi'_get r (hu'len ▸ hr)⟩, List.ext_getElem (by simp) fun k hk1 _ ↦ ?_⟩
  rw [← StewartSymbol.ofBool_inj, ← higet k hk1]
  exact stewartGet_cons_eq_ofBool_expandRightSpecial g t' hu'len hi_eq hi'_get k hk1

/-- For every finite pattern sequence `t : List StewartPattern` and length `n ≥ 1`, there are at
most $2$ `Walnut` right-special boolean factors of length `n` in `stewartGet t`. -/
theorem card_walnutRightSpecial_le_two (t : List StewartPattern) {n : ℕ} (hn : 1 ≤ n) :
    (walnutRightSpecialFinset t n).card ≤ 2 := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn3
    · have hsub : walnutRightSpecialFinset t 1 ⊆ ({[false], [true]} : Finset (List Bool)) := by
        intro u hu
        rcases List.length_eq_one_iff.mp (mem_walnutRightSpecialFinset_iff.mp hu).1 with ⟨b, rfl⟩
        cases b <;> decide
      exact (Finset.card_le_card hsub).trans (by decide)
    · have hsub : walnutRightSpecialFinset t 2 ⊆
          ({[false, true], [true, false]} : Finset (List Bool)) := by
        intro u hu
        rcases mem_walnutRightSpecialFinset_iff.mp hu with
          ⟨hulen, i, ⟨hibool, j, _, hne, heq⟩, higet⟩
        rcases List.length_eq_two.mp hulen with ⟨b₀, b₁, rfl⟩
        cases t with
        | nil => have h0 := hibool 0 (by simp); simp at h0
        | cons g t' =>
          have hne_b : b₀ ≠ b₁ := by
            rintro rfl
            have hi0 : stewartGet (g :: t') i = .ofBool b₀ := by simpa using higet 0 (by simp)
            have hi1 : stewartGet (g :: t') (i + 1) = .ofBool b₀ := by
              simpa using higet 1 (by simp)
            exact hne ((stewartGet_add_two_of_eq_ofBool g t' i b₀ hi0 hi1).trans
              (stewartGet_add_two_of_eq_ofBool g t' j b₀
                (by simpa [hi0] using (heq 0 (by simp)).symm)
                (by simpa [hi1] using (heq 1 (by simp)).symm)).symm)
          cases b₀ <;> cases b₁ <;> simp_all
      exact (Finset.card_le_card hsub).trans (by decide)
    · cases t with
      | nil =>
        suffices walnutRightSpecialFinset [] n = ∅ by simp [this]
        exact Finset.eq_empty_iff_forall_notMem.mpr fun _ hu ↦ by
          rcases mem_walnutRightSpecialFinset_iff.mp hu with ⟨_, i, ⟨hb, _⟩, _⟩
          simpa using hb 0 (by omega)
      | cons g t' =>
        have hle : (walnutRightSpecialFinset (g :: t') n).card ≤
            (walnutRightSpecialFinset t' (n / 3)).card :=
          Finset.card_le_card_of_injOn (compressRightSpecial n)
            (fun _ hu ↦ (compressRightSpecial_mem_and_eq_expandRightSpecial g t' hn3 hu).1)
            (fun _ hu₁ _ hu₂ hEq ↦ by
              rw [(compressRightSpecial_mem_and_eq_expandRightSpecial g t' hn3 hu₁).2,
                (compressRightSpecial_mem_and_eq_expandRightSpecial g t' hn3 hu₂).2, hEq])
        exact hle.trans (ih (n / 3) (by omega) t' (by omega))

/-- **`Walnut` formula `threers`**: for every finite Stewart pattern sequence
`t : List StewartPattern` and factor length `n ≥ 1`, there do not exist three indices
`i₁, i₂, i₃ : ℕ` satisfying `IsRightSpecialAt t n` whose length-`n` factors in `stewartGet t` are
pairwise distinct. -/
theorem not_exists_three_rightSpecial_stewartGet (t : List StewartPattern) {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ i₁ i₂ i₃ : ℕ,
      IsRightSpecialAt t n i₁ ∧ IsRightSpecialAt t n i₂ ∧ IsRightSpecialAt t n i₃ ∧
      (¬ ∀ k < n, stewartGet t (i₁ + k) = stewartGet t (i₂ + k)) ∧
      (¬ ∀ k < n, stewartGet t (i₂ + k) = stewartGet t (i₃ + k)) ∧
      (¬ ∀ k < n, stewartGet t (i₁ + k) = stewartGet t (i₃ + k)) := by
  rintro ⟨i₁, i₂, i₃, hrs₁, hrs₂, hrs₃, hne₁₂, hne₂₃, hne₁₃⟩
  let mkWord (i : ℕ) : List Bool := (List.range n).map fun k ↦ (stewartGet t (i + k)).toBool false
  have hmem {i : ℕ} (hrs : IsRightSpecialAt t n i) :
      mkWord i ∈ walnutRightSpecialFinset t n := by
    refine mem_walnutRightSpecialFinset_iff.mpr ⟨by simp [mkWord], i, by simpa [mkWord] using hrs,
      fun k hk ↦ ?_⟩
    simp only [mkWord, List.length_map, List.length_range] at hk
    simp only [mkWord, List.getElem_map, List.getElem_range]
    exact (StewartSymbol.ofBool_toBool_of_isBoolean (hrs.1 k hk) false).symm
  have hne_w {a b : ℕ} (ha : IsRightSpecialAt t n a) (hb : IsRightSpecialAt t n b)
      (hne : ¬ ∀ k < n, stewartGet t (a + k) = stewartGet t (b + k)) : mkWord a ≠ mkWord b := by
    intro hEq; refine hne fun k hk ↦ ?_
    have h1 := congrArg (fun w : List Bool ↦ w[k]?) hEq
    simp only [mkWord, List.getElem?_map, List.getElem?_range hk, Option.map_some,
      Option.some.injEq] at h1
    rw [← StewartSymbol.ofBool_toBool_of_isBoolean (ha.1 k hk) false,
      ← StewartSymbol.ofBool_toBool_of_isBoolean (hb.1 k hk) false, h1]
  let S : Finset (List Bool) := {mkWord i₁, mkWord i₂, mkWord i₃}
  have hS_sub : S ⊆ walnutRightSpecialFinset t n := by
    simp [S, Finset.insert_subset_iff, hmem hrs₁, hmem hrs₂, hmem hrs₃]
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_w hrs₂ hrs₃ hne₂₃]
    · simp [hne_w hrs₁ hrs₂ hne₁₂, hne_w hrs₁ hrs₃ hne₁₃]
  have hle := (Finset.card_le_card hS_sub).trans (card_walnutRightSpecial_le_two t hn)
  omega

/-! ### 3. At Least Two Right-Special Factors of Length `n ≥ 1` (`twors`) -/

private theorem exists_mem_Icc_one_three_stewartGet_cons_eq_ofBool
    (g : StewartPattern) (t : List StewartPattern) (b : Bool) :
    ∃ q' ∈ Finset.Icc (1 : ℕ) 3, stewartGet (g :: t) q' = StewartSymbol.ofBool b := by
  let p := if b then (g.onePos : ℕ) else (g.zeroPos : ℕ)
  let q' := if p = 0 then 3 else p
  have hmem : q' ∈ Finset.Icc (1 : ℕ) 3 := by revert g b; decide
  have hne : q' % 3 ≠ (g.holePos : ℕ) := by revert g b; decide
  have hget : g.patternGet (Fin.ofNat 3 q') = StewartSymbol.ofBool b := by revert g b; decide
  exact ⟨q', hmem, by rw [stewartGet_cons]; simp only [hne, ↓reduceIte, hget]⟩

private theorem five_window_infix_stewartWord_of_three_le_length
    (g₁ g₂ g₃ : StewartPattern) (t_rest : List StewartPattern) (b : Bool) :
    ([g₁.cyclicSign, !g₁.cyclicSign, b, g₁.cyclicSign, !g₁.cyclicSign].map
      StewartSymbol.ofBool) <:+: stewartWord (g₁ :: g₂ :: g₃ :: t_rest) := by
  rcases exists_mem_Icc_one_three_stewartGet_cons_eq_ofBool g₂ (g₃ :: t_rest) b with
    ⟨q', hq', hq'Eq⟩
  rw [Finset.mem_Icc] at hq'
  have hg₁ : (g₁.holePos : ℕ) < 3 := g₁.holePos.isLt
  have hpow : 1 ≤ 3 ^ t_rest.length := Nat.one_le_pow _ 3 (by decide)
  let i := 3 * q' + (g₁.holePos : ℕ) - 2
  rw [infix_stewartWord_iff]
  refine ⟨i, by simp; omega, fun k hk ↦ ?_⟩
  simp only [List.length_map, List.length_cons, List.length_nil] at hk
  rcases (show k = 2 ∨ (k = 0 ∨ k = 3) ∨ (k = 1 ∨ k = 4) by omega) with rfl | hk1 | hk2
  · rw [show i + 2 = 3 * q' + (g₁.holePos : ℕ) by dsimp [i]; omega,
      stewartGet_cons_mul_three_add_holePos, hq'Eq]; rfl
  · have hmod : (i + k) % 3 ≠ (g₁.holePos : ℕ) := by dsimp [i]; omega
    have hfin : Fin.ofNat 3 (i + k) = g₁.holePos + 1 := Fin.ext (by simp [i, Fin.add_def]; omega)
    rw [stewartGet_cons]; simp only [hmod, ↓reduceIte, hfin, g₁.patternGet_holePos_add_one]
    rcases hk1 with rfl | rfl <;> rfl
  · have hmod : (i + k) % 3 ≠ (g₁.holePos : ℕ) := by dsimp [i]; omega
    have hfin : Fin.ofNat 3 (i + k) = g₁.holePos + 2 := Fin.ext (by simp [i, Fin.add_def]; omega)
    rw [stewartGet_cons]; simp only [hmod, ↓reduceIte, hfin, g₁.patternGet_holePos_add_two]
    rcases hk2 with rfl | rfl <;> rfl

private theorem three_alt_infix_stewartWord_of_three_le_length
    {t : List StewartPattern} (ht : 3 ≤ t.length) (c b : Bool) :
    ([c, !c, b].map StewartSymbol.ofBool) <:+: stewartWord t := by
  rcases t with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, t_rest⟩⟩⟩
  · simp at ht
  · simp at ht
  · simp at ht
  · have hsub : ∃ b₁ : Bool, ([c, !c, b].map StewartSymbol.ofBool) <:+:
        ([g₁.cyclicSign, !g₁.cyclicSign, b₁, g₁.cyclicSign, !g₁.cyclicSign].map
          StewartSymbol.ofBool) := by
      cases h : g₁.cyclicSign <;> cases c <;> cases b <;> decide
    rcases hsub with ⟨b₁, hinfix⟩
    exact hinfix.trans (five_window_infix_stewartWord_of_three_le_length g₁ g₂ g₃ t_rest b₁)

private theorem isRightSpecialBooleanFactor_length_two_of_three_le_length
    {t : List StewartPattern} (ht : 3 ≤ t.length) (c : Bool) :
    IsRightSpecialBooleanFactor t [c, !c] :=
  ⟨three_alt_infix_stewartWord_of_three_le_length ht c false,
    three_alt_infix_stewartWord_of_three_le_length ht c true⟩

/-- Every boolean word `[b₀, b₁]` of length $2$ occurs as a contiguous factor of `stewartWord t`
whenever `3 ≤ t.length`. -/
theorem two_bool_infix_stewartWord_of_three_le_length
    {t : List StewartPattern} (ht : 3 ≤ t.length) (b₀ b₁ : Bool) :
    ([b₀, b₁].map StewartSymbol.ofBool) <:+: stewartWord t := by
  have hex : ∃ c b : Bool,
      ([b₀, b₁].map StewartSymbol.ofBool) <:+: ([c, !c, b].map StewartSymbol.ofBool) := by
    cases b₀ <;> cases b₁ <;> decide
  rcases hex with ⟨c, b, hinfix⟩
  exact hinfix.trans (three_alt_infix_stewartWord_of_three_le_length ht c b)

private theorem isRightSpecialBooleanFactor_length_one_of_three_le_length
    {t : List StewartPattern} (ht : 3 ≤ t.length) (b : Bool) :
    IsRightSpecialBooleanFactor t [b] :=
  ⟨two_bool_infix_stewartWord_of_three_le_length ht b false,
    two_bool_infix_stewartWord_of_three_le_length ht b true⟩

private theorem stewartGet_append_mul_add (t₀ u : List StewartPattern) (q : ℕ)
    {k : ℕ} (hk : k < 3 ^ t₀.length) :
    stewartGet (t₀ ++ u) (q * 3 ^ t₀.length + k) =
      if k = holeIndex t₀ then stewartGet u q else stewartGet t₀ k := by
  have hpos : 0 < 3 ^ t₀.length := Nat.pow_pos (by decide)
  rw [stewartGet_append, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk,
    Nat.mul_add_div hpos, Nat.div_eq_of_lt hk, Nat.add_zero]

private theorem exists_boolean_factor_ge_one {t : List StewartPattern}
    (ht : 2 ≤ t.length) {w : List StewartSymbol}
    (hw : w.length ≤ 3 ^ (t.length - 2)) (hwbool : IsBooleanWord w)
    (hwinfix : w <:+: stewartWord t) :
    ∃ i : ℕ, 1 ≤ i ∧ i + w.length ≤ 3 ^ t.length ∧
      ∀ k (hk : k < w.length), stewartGet t (i + k) = w[k] := by
  rw [infix_stewartWord_iff] at hwinfix
  rcases hwinfix with ⟨j, hj, hget⟩
  by_cases hj1 : 1 ≤ j
  · exact ⟨j, hj1, hj, hget⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    let t₀ := t.take (t.length - 2)
    rcases List.length_eq_two.mp (show (t.drop (t.length - 2)).length = 2 by simp; omega) with
      ⟨g₁, g₂, hdrop⟩
    have htEq : t = t₀ ++ [g₁, g₂] := by
      rw [← hdrop]; exact (List.take_append_drop (t.length - 2) t).symm
    let L := 3 ^ t₀.length
    have hwL : w.length ≤ L := (by simp [L, t₀] : L = 3 ^ (t.length - 2)) ▸ hw
    have hL_pos : 1 ≤ L := Nat.one_le_pow _ 3 (by decide)
    have hlen_t : 3 ^ t.length = 9 * L := by
      have h1 : t.length = t₀.length + 2 := by simpa using congrArg List.length htEq
      rw [h1, pow_add]; dsimp [L]; omega
    have h0_lt : ∀ {k : ℕ} (hk : k < w.length), k ≠ holeIndex t₀ →
        stewartGet t₀ k = w[k] := fun {k} hk hne ↦ by
      have h0k := hget k hk
      have h0 := stewartGet_append_mul_add t₀ [g₁, g₂] 0 (lt_of_lt_of_le hk hwL)
      simp only [Nat.zero_mul, Nat.zero_add, hne, ↓reduceIte] at h0
      rwa [Nat.zero_add, htEq, h0] at h0k
    by_cases hhit : holeIndex t₀ < w.length
    · have hb_eq : StewartSymbol.ofBool (w[holeIndex t₀].toBool false) = w[holeIndex t₀] :=
        StewartSymbol.ofBool_toBool_of_isBoolean (hwbool _ (List.getElem_mem hhit)) false
      rcases exists_mem_Icc_one_three_stewartGet_cons_eq_ofBool g₁ [g₂]
          (w[holeIndex t₀].toBool false) with ⟨q', hq'm, hq'Eq⟩
      rw [Finset.mem_Icc] at hq'm
      have hq'L : L ≤ q' * L ∧ q' * L ≤ 3 * L :=
        ⟨by simpa using Nat.mul_le_mul_right L hq'm.1, Nat.mul_le_mul_right L hq'm.2⟩
      refine ⟨q' * L, by omega, by rw [hlen_t]; omega, fun k hk ↦ ?_⟩
      rw [htEq, stewartGet_append_mul_add t₀ [g₁, g₂] q' (lt_of_lt_of_le hk hwL)]
      split_ifs with hkEq
      · subst hkEq; exact hq'Eq.trans hb_eq
      · exact h0_lt hk hkEq
    · refine ⟨L, hL_pos, by rw [hlen_t]; omega, fun k hk ↦ ?_⟩
      have hne : k ≠ holeIndex t₀ := by omega
      rw [htEq, ← Nat.one_mul L, stewartGet_append_mul_add t₀ [g₁, g₂] 1 (lt_of_lt_of_le hk hwL)]
      simp only [hne, ↓reduceIte]; exact h0_lt hk hne

private theorem expandRightSpecial_append_infix_stewartWord_cons
    (g : StewartPattern) {t' : List StewartPattern} (ht' : 2 ≤ t'.length)
    {n : ℕ} (hm : n / 3 + 1 ≤ 3 ^ (t'.length - 2))
    {u' : List Bool} (hu' : u'.length = n / 3) (b : Bool)
    (hinfix : (u' ++ [b]).map StewartSymbol.ofBool <:+: stewartWord t') :
    (expandRightSpecial g n u' ++ [b]).map StewartSymbol.ofBool <:+:
      stewartWord (g :: t') := by
  have hlen_ub : ((u' ++ [b]).map StewartSymbol.ofBool).length = n / 3 + 1 := by simp [hu']
  rcases exists_boolean_factor_ge_one ht' (hlen_ub.symm ▸ hm)
      (isBooleanWord_map_ofBool _) hinfix with ⟨i', hi'1, hi'le, hi'get⟩
  rw [hlen_ub] at hi'le
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  let m := n / 3; let i := 3 * (i' + m) + (g.holePos : ℕ) - n
  have hi_eq : i + n = 3 * (i' + m) + (g.holePos : ℕ) := by dsimp [i, m]; omega
  have hi'_get_u : ∀ r (hr : r < m),
      stewartGet t' (i' + r) = StewartSymbol.ofBool (u'[r]'(by omega)) := fun r hr ↦ by
    have h1 := hi'get r (by rw [hlen_ub]; dsimp [m] at hr; omega)
    rwa [List.getElem_map, List.getElem_append_left (by omega)] at h1
  have hi'_get_b : stewartGet t' (i' + m) = StewartSymbol.ofBool b := by
    simpa [m, hu'] using hi'get m (by rw [hlen_ub]; dsimp [m]; omega)
  rw [infix_stewartWord_iff]
  refine ⟨i, by simp [pow_succ']; dsimp [m] at hi_eq hi'le; omega, fun k hk ↦ ?_⟩
  simp only [List.length_map, List.length_append, length_expandRightSpecial,
    List.length_singleton] at hk
  rcases (show k < n ∨ k = n by omega) with hkn | rfl
  · rw [List.getElem_map, List.getElem_append_left (by simp [hkn])]
    exact stewartGet_cons_eq_ofBool_expandRightSpecial g t' hu' hi_eq hi'_get_u k hkn
  · simp only [List.getElem_map, length_expandRightSpecial, le_refl, List.getElem_append_right,
      Nat.sub_self, List.getElem_singleton]
    rw [hi_eq, stewartGet_cons_mul_three_add_holePos, hi'_get_b]

private theorem isRightSpecialBooleanFactor_expandRightSpecial
    (g : StewartPattern) {t' : List StewartPattern} (ht' : 2 ≤ t'.length)
    {n : ℕ} (hm : n / 3 + 1 ≤ 3 ^ (t'.length - 2))
    {u' : List Bool} (hu' : u'.length = n / 3)
    (hrs : IsRightSpecialBooleanFactor t' u') :
    IsRightSpecialBooleanFactor (g :: t') (expandRightSpecial g n u') :=
  ⟨expandRightSpecial_append_infix_stewartWord_cons g ht' hm hu' false hrs.1,
    expandRightSpecial_append_infix_stewartWord_cons g ht' hm hu' true hrs.2⟩

/-- For every finite Stewart pattern sequence `t : List StewartPattern` of length `3 ≤ t.length`
and factor length `1 ≤ n` with `n + 1 ≤ 3 ^ (t.length - 2)`, there exist at least two distinct
boolean words `u₁, u₂ : List Bool` of length `n` that are non-wrapping right-special boolean
factors of `stewartWord t` (`IsRightSpecialBooleanFactor t`). -/
theorem exists_two_rightSpecialBooleanFactor {t : List StewartPattern} {n : ℕ}
    (ht : 3 ≤ t.length) (hn1 : 1 ≤ n) (hn : n + 1 ≤ 3 ^ (t.length - 2)) :
    ∃ u₁ u₂ : List Bool,
      u₁.length = n ∧ u₂.length = n ∧ u₁ ≠ u₂ ∧
      IsRightSpecialBooleanFactor t u₁ ∧ IsRightSpecialBooleanFactor t u₂ := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn3
    · exact ⟨[false], [true], rfl, rfl, by decide,
        isRightSpecialBooleanFactor_length_one_of_three_le_length ht false,
        isRightSpecialBooleanFactor_length_one_of_three_le_length ht true⟩
    · exact ⟨[false, true], [true, false], rfl, rfl, by decide,
        isRightSpecialBooleanFactor_length_two_of_three_le_length ht false,
        isRightSpecialBooleanFactor_length_two_of_three_le_length ht true⟩
    · cases t with
      | nil => simp at ht
      | cons g t' =>
        have ht'3 : 3 ≤ t'.length := by
          by_contra hlt
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 3)
            (show (g :: t').length - 2 ≤ 1 by simp; omega)
          omega
        have hm : n / 3 + 1 ≤ 3 ^ (t'.length - 2) := by
          rw [show (g :: t').length - 2 = (t'.length - 2) + 1 by simp; omega, pow_succ'] at hn
          omega
        rcases ih (n / 3) (by omega) ht'3 (by omega) hm with
          ⟨u₁', u₂', hlen₁, hlen₂, hne', hrs₁', hrs₂'⟩
        refine ⟨expandRightSpecial g n u₁', expandRightSpecial g n u₂',
          length_expandRightSpecial g n u₁', length_expandRightSpecial g n u₂',
          fun hEq ↦ hne' (by
            simpa [compressRightSpecial_expandRightSpecial, hlen₁, hlen₂] using
              congrArg (compressRightSpecial n) hEq),
          isRightSpecialBooleanFactor_expandRightSpecial g (by omega) hm hlen₁ hrs₁',
          isRightSpecialBooleanFactor_expandRightSpecial g (by omega) hm hlen₂ hrs₂'⟩

/-- For every finite Stewart pattern sequence `t : List StewartPattern` of length `3 ≤ t.length`
and factor length `1 ≤ n ≤ 3 ^ (t.length - 3)`, there exist at least two distinct boolean words
`u₁, u₂ : List Bool` of length `n` satisfying `IsRightSpecialBooleanFactor t`. -/
theorem exists_two_rightSpecialBooleanFactor_of_le_three_pow_sub_three
    {t : List StewartPattern} {n : ℕ}
    (ht : 3 ≤ t.length) (hn1 : 1 ≤ n) (hn : n ≤ 3 ^ (t.length - 3)) :
    ∃ u₁ u₂ : List Bool,
      u₁.length = n ∧ u₂.length = n ∧ u₁ ≠ u₂ ∧
      IsRightSpecialBooleanFactor t u₁ ∧ IsRightSpecialBooleanFactor t u₂ := by
  have hpow : 3 ^ (t.length - 2) = 3 * 3 ^ (t.length - 3) := by
    rw [show t.length - 2 = (t.length - 3) + 1 by omega, pow_succ']
  have hpos : 1 ≤ 3 ^ (t.length - 3) := Nat.one_le_pow _ 3 (by decide)
  exact exists_two_rightSpecialBooleanFactor ht hn1 (by omega)

private theorem isWalnutRightSpecialBooleanFactor_pair (g₁ g₂ : StewartPattern) (b : Bool) :
    IsWalnutRightSpecialBooleanFactor [g₁, g₂] [b] := by
  rw [isWalnutRightSpecialBooleanFactor_iff_exists_lt]
  simp only [isRightSpecialAt_iff_exists_lt, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.reducePow, Nat.lt_one_iff, forall_eq, Nat.add_zero, List.getElem_singleton,
    stewartGet_cons, stewartGet_nil]
  cases g₁ <;> cases g₂ <;> cases b <;> decide

private theorem isWalnutRightSpecialBooleanFactor_expandRightSpecial
    (g : StewartPattern) (t' : List StewartPattern) {n : ℕ}
    {u' : List Bool} (hu' : u'.length = n / 3)
    (hrs : IsWalnutRightSpecialBooleanFactor t' u') :
    IsWalnutRightSpecialBooleanFactor (g :: t') (expandRightSpecial g n u') := by
  rcases hrs with ⟨i'₀, ⟨_, j'₀, _, hne'₀, heq'₀⟩, hi'get₀⟩
  let P := 3 ^ t'.length; have hP : 1 ≤ P := Nat.one_le_pow _ 3 (by decide)
  let i' := i'₀ + 1 * P; let j' := j'₀ + 1 * P; let m := n / 3
  have shift_get {x₀ : ℕ} (hx : ∀ r (hr : r < u'.length),
      stewartGet t' (x₀ + r) = StewartSymbol.ofBool u'[r]) (r : ℕ) (hr : r < m) :
      stewartGet t' (x₀ + 1 * P + r) = StewartSymbol.ofBool (u'[r]'(by omega)) := by
    rw [stewartGet_add_mul_period]; exact hx r (hu'.symm ▸ hr)
  have hi'_get := shift_get hi'get₀
  have hj'_get := shift_get fun r hr ↦ (heq'₀ r hr).symm.trans (hi'get₀ r hr)
  have hne' : stewartGet t' (i' + m) ≠ stewartGet t' (j' + m) := by
    dsimp [i', j', P, m]
    rw [stewartGet_add_mul_period, stewartGet_add_mul_period, ← hu']; exact hne'₀
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  let i := 3 * (i' + m) + (g.holePos : ℕ) - n; let j := 3 * (j' + m) + (g.holePos : ℕ) - n
  have hi_eq : i + n = 3 * (i' + m) + (g.holePos : ℕ) := by dsimp [i, i', m]; omega
  have hj_eq : j + n = 3 * (j' + m) + (g.holePos : ℕ) := by dsimp [j, j', m]; omega
  have hi_get := stewartGet_cons_eq_ofBool_expandRightSpecial g t' hu' hi_eq hi'_get
  have hj_get := stewartGet_cons_eq_ofBool_expandRightSpecial g t' hu' hj_eq hj'_get
  refine ⟨i, ⟨fun k hk ↦ by
      rw [hi_get k (by simpa using hk)]; exact StewartSymbol.isBoolean_ofBool _,
    j, fun k hk ↦ by rw [hj_get k (by simpa using hk)]; exact StewartSymbol.isBoolean_ofBool _,
    by simp only [length_expandRightSpecial]
       rwa [hi_eq, hj_eq, stewartGet_cons_mul_three_add_holePos,
         stewartGet_cons_mul_three_add_holePos],
    fun k hk ↦ by rw [hi_get k (by simpa using hk), hj_get k (by simpa using hk)]⟩,
    fun k hk ↦ hi_get k (by simpa using hk)⟩

private theorem exists_two_walnutRightSpecialBooleanFactor {t : List StewartPattern} {n : ℕ}
    (ht : 2 ≤ t.length) (hn1 : 1 ≤ n) (hn : n ≤ 3 ^ (t.length - 2)) :
    ∃ u₁ u₂ : List Bool,
      u₁.length = n ∧ u₂.length = n ∧ u₁ ≠ u₂ ∧
      IsWalnutRightSpecialBooleanFactor t u₁ ∧ IsWalnutRightSpecialBooleanFactor t u₂ := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    have ht3_of (h2 : 2 ≤ n) : 3 ≤ t.length := by
      by_contra hlt; have : t.length = 2 := by omega
      rw [this] at hn; simp at hn; omega
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn3
    · by_cases ht3 : 3 ≤ t.length
      · let mk (b : Bool) := (isRightSpecialBooleanFactor_length_one_of_three_le_length
          ht3 b).isWalnutRightSpecialBooleanFactor
        exact ⟨[false], [true], rfl, rfl, by decide, mk false, mk true⟩
      · rcases List.length_eq_two.mp (show t.length = 2 by omega) with ⟨g₁, g₂, rfl⟩
        exact ⟨[false], [true], rfl, rfl, by decide,
          isWalnutRightSpecialBooleanFactor_pair g₁ g₂ false,
          isWalnutRightSpecialBooleanFactor_pair g₁ g₂ true⟩
    · let mk (c : Bool) := (isRightSpecialBooleanFactor_length_two_of_three_le_length
        (ht3_of (by decide)) c).isWalnutRightSpecialBooleanFactor
      exact ⟨[false, true], [true, false], rfl, rfl, by decide, mk false, mk true⟩
    · have ht3 := ht3_of (by omega)
      cases t with
      | nil => simp at ht3
      | cons g t' =>
        have ht'2 : 2 ≤ t'.length := by simp at ht3; omega
        have hm : n / 3 ≤ 3 ^ (t'.length - 2) := by
          rw [show (g :: t').length - 2 = (t'.length - 2) + 1 by simp; omega, pow_succ'] at hn
          omega
        rcases ih (n / 3) (by omega) ht'2 (by omega) hm with
          ⟨u₁', u₂', hlen₁, hlen₂, hne', hrs₁', hrs₂'⟩
        refine ⟨expandRightSpecial g n u₁', expandRightSpecial g n u₂',
          length_expandRightSpecial g n u₁', length_expandRightSpecial g n u₂',
          fun hEq ↦ hne' (by
            simpa [compressRightSpecial_expandRightSpecial, hlen₁, hlen₂] using
              congrArg (compressRightSpecial n) hEq),
          isWalnutRightSpecialBooleanFactor_expandRightSpecial g t' hlen₁ hrs₁',
          isWalnutRightSpecialBooleanFactor_expandRightSpecial g t' hlen₂ hrs₂'⟩

/-- **`Walnut` formula `twors`**: for every finite Stewart pattern sequence
`t : List StewartPattern` of length `2 ≤ t.length` and factor length `1 ≤ n ≤ 3 ^ (t.length - 2)`,
there exist two indices `i₁, i₂ < 3 ^ t.length` satisfying `IsRightSpecialAt t n i₁` and
`IsRightSpecialAt t n i₂` whose length-`n` factors in `stewartGet t` are distinct. -/
theorem exists_two_rightSpecial_stewartGet {t : List StewartPattern} {n : ℕ}
    (ht : 2 ≤ t.length) (hn1 : 1 ≤ n) (hn : n ≤ 3 ^ (t.length - 2)) :
    ∃ i₁ i₂ : ℕ, i₁ < 3 ^ t.length ∧ i₂ < 3 ^ t.length ∧
      IsRightSpecialAt t n i₁ ∧ IsRightSpecialAt t n i₂ ∧
      ¬ ∀ k < n, stewartGet t (i₁ + k) = stewartGet t (i₂ + k) := by
  rcases exists_two_walnutRightSpecialBooleanFactor ht hn1 hn with
    ⟨u₁, u₂, hlen₁, hlen₂, hne, hrs₁, hrs₂⟩
  rw [isWalnutRightSpecialBooleanFactor_iff_exists_lt] at hrs₁ hrs₂
  rcases hrs₁ with ⟨i₁, hi₁lt, hi₁rs, hi₁get⟩
  rcases hrs₂ with ⟨i₂, hi₂lt, hi₂rs, hi₂get⟩
  rw [hlen₁] at hi₁rs; rw [hlen₂] at hi₂rs
  refine ⟨i₁, i₂, hi₁lt, hi₂lt, hi₁rs, hi₂rs, fun hEq ↦ hne ?_⟩
  refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun k hk₁ hk₂ ↦ ?_
  rw [← StewartSymbol.ofBool_inj, ← hi₁get k hk₁, ← hi₂get k hk₂]
  exact hEq k (hlen₁ ▸ hk₁)

end Papers.arxiv_2112_12125
