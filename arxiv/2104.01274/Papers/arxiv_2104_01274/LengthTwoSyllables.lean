module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian H. A. Streib,
   "Minimal Presentation of PSL(2, Z) Using Continuant Matrices with Integer Coefficients",
   arXiv:2104.01274 (v1), https://arxiv.org/abs/2104.01274. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_01274.Continuants
public import Papers.arxiv_2104_01274.Presentation
public import Papers.arxiv_2104_01274.WordNormalForm

import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Proper and Pure Sequences and Length-One/Length-Two `PSL(2, ℤ)` Conjugacy Table

Formalizes Definition 5.1 and Example 5.2 (`01_ordner/07_Conjugacy.tex`) together with the exact
`conjClassSP` table, syllable-count bounds, length-`2` to length-`1` conjugacy characterization,
and single-matrix injectivity for lengths `1` and `2` in Christian H. A. Streib, *Minimal
Presentation of $PSL(2,\mathbb{Z})$ Using Continuant Matrices with Integer Coefficients*
(`arXiv:2104.01274v1`).

## Main declarations

* `HasCyclic232`, `HasCyclicNeg232`, `IsCyclicTwoThrees`, `IsCyclicNegTwoThrees`, `IsProperSeq`,
  `isProperSeq_iff_explicit`, `IsPureSeq`, `IsProperMatrix`, `IsPureMatrix`: proper and pure
  sequences/matrices, rotation and sign-negation invariance, and Example 5.2
  (`isPureSeq_example_a`, `isProperSeq_example_a`, `not_isProperSeq_example_b`).
* `conjClassSP_continuant_singleton_*`, `length_one_count_le_one`: exact `{S, P}` conjugacy
  invariant table and syllable-count bound for length-`1` continuants.
* `isConj_continuant_pair_swap`, `isConj_continuant_one_pair`, `isConj_continuant_neg_one_pair`,
  `conjClassSP_continuant_pair_*`, `length_two_syllable_bound`,
  `continuant_pair_isConj_length_one_iff`: complete `{S, P}` conjugacy table, syllable-count
  trichotomy, and exact length-`2`-to-`1` conjugacy characterization.
* `continuant_singleton_ne_one`, `continuant_pair_eq_one_iff`, `continuant_singleton_ne_pair`,
  `continuant_singleton_injective`, `continuant_pair_injective`: single-matrix separation and
  injectivity for lengths `1` and `2`.

## Source correspondence

From `01_ordner/07_Conjugacy.tex` (``,
`arXiv:2104.01274v1`):

* Definition 5.1 (``): `HasCyclic232`, `HasCyclicNeg232`, `IsCyclicTwoThrees`,
  `IsCyclicNegTwoThrees`, `IsProperSeq`, `isProperSeq_iff_explicit`, `IsPureSeq`,
  `IsProperMatrix`, `IsPureMatrix`.
* Example 5.2: `isPureSeq_example_a`, `isProperSeq_example_a`, `not_isProperSeq_example_b`.
* Lemma 5.12(i), (iii) (``): `isConj_continuant_pair_swap`,
  `isConj_continuant_one_pair`, `isConj_continuant_pair_one`, `isConj_continuant_neg_one_pair`,
  `isConj_continuant_pair_neg_one`.

## Formalization Notes

* In `01_ordner/07_Conjugacy.tex` lines 322–362 (`arXiv:2104.01274v1`), Lemma 5.12(iv) and
  Corollary 5.13 characterize conjugacy-minimality of length-`2` continuants by excluding entries
  with absolute value `1`. As proved in `continuant_pair_isConj_length_one_iff`, the four pairs
  `[2, 3]`, `[3, 2]` (conjugate to `[-4]`) and `[-2, -3]`, `[-3, -2]` (conjugate to `[4]`) also
  reduce to length `1` under conjugation in `PSL(2, ℤ)`.
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup

open _root_.Matrix _root_.Matrix.ProjectiveSpecialLinearGroup

/-! ### 1. Proper and Pure Sequences and Matrices -/

/-- A cyclic permutation of `c` contains `[2, 3, …, 3, 2]` (`l = 0` captures adjacent or wrapping
`2, 2`). -/
def HasCyclic232 (c : List ℤ) : Prop :=
  ∃ c', List.IsRotated c c' ∧
    ∃ u v : List ℤ, ∃ l : ℕ, c' = u ++ [2] ++ List.replicate l 3 ++ [2] ++ v
theorem hasCyclic232_def (c : List ℤ) : HasCyclic232 c ↔ ∃ c', List.IsRotated c c' ∧
    ∃ u v : List ℤ, ∃ l : ℕ, c' = u ++ [2] ++ List.replicate l 3 ++ [2] ++ v := Iff.rfl
@[simp, grind =] theorem hasCyclic232_iff (c : List ℤ) : HasCyclic232 c ↔ ∃ c', List.IsRotated c c'
    ∧ ∃ u v : List ℤ, ∃ l : ℕ, c' = u ++ [2] ++ List.replicate l 3 ++ [2] ++ v := Iff.rfl

/-- A cyclic permutation of `c` contains `[-2, -3, …, -3, -2]` (`l = 0` captures adjacent or
wrapping `-2, -2`). -/
def HasCyclicNeg232 (c : List ℤ) : Prop :=
  ∃ c', List.IsRotated c c' ∧
    ∃ u v : List ℤ, ∃ l : ℕ, c' = u ++ [-2] ++ List.replicate l (-3) ++ [-2] ++ v
theorem hasCyclicNeg232_def (c : List ℤ) : HasCyclicNeg232 c ↔ ∃ c', List.IsRotated c c' ∧
    ∃ u v : List ℤ, ∃ l : ℕ, c' = u ++ [-2] ++ List.replicate l (-3) ++ [-2] ++ v := Iff.rfl
@[simp, grind =] theorem hasCyclicNeg232_iff (c : List ℤ) : HasCyclicNeg232 c ↔
    ∃ c', List.IsRotated c c' ∧
      ∃ u v : List ℤ, ∃ l : ℕ, c' = u ++ [-2] ++ List.replicate l (-3) ++ [-2] ++ v := Iff.rfl

/-- The sequence `c` is a cyclic permutation of `(2, 3, …, 3)` (`l ≥ 0` copies of `3`). -/
def IsCyclicTwoThrees (c : List ℤ) : Prop := ∃ l : ℕ, List.IsRotated c (2 :: List.replicate l 3)
theorem isCyclicTwoThrees_def (c : List ℤ) :
    IsCyclicTwoThrees c ↔ ∃ l : ℕ, List.IsRotated c (2 :: List.replicate l 3) := Iff.rfl
@[simp, grind =] theorem isCyclicTwoThrees_iff (c : List ℤ) :
    IsCyclicTwoThrees c ↔ ∃ l : ℕ, List.IsRotated c (2 :: List.replicate l 3) := Iff.rfl

/-- The sequence `c` is a cyclic permutation of `(-2, -3, …, -3)` (`l ≥ 0` copies of `-3`). -/
def IsCyclicNegTwoThrees (c : List ℤ) : Prop :=
  ∃ l : ℕ, List.IsRotated c (-2 :: List.replicate l (-3))
theorem isCyclicNegTwoThrees_def (c : List ℤ) :
    IsCyclicNegTwoThrees c ↔ ∃ l : ℕ, List.IsRotated c (-2 :: List.replicate l (-3)) := Iff.rfl
@[simp, grind =] theorem isCyclicNegTwoThrees_iff (c : List ℤ) :
    IsCyclicNegTwoThrees c ↔ ∃ l : ℕ, List.IsRotated c (-2 :: List.replicate l (-3)) := Iff.rfl

theorem hasCyclic232_iff_of_isRotated {c₁ c₂ : List ℤ} (h : List.IsRotated c₁ c₂) :
    HasCyclic232 c₁ ↔ HasCyclic232 c₂ :=
  ⟨fun ⟨c', r, x⟩ ↦ ⟨c', h.symm.trans r, x⟩, fun ⟨c', r, x⟩ ↦ ⟨c', h.trans r, x⟩⟩
theorem hasCyclicNeg232_iff_of_isRotated {c₁ c₂ : List ℤ} (h : List.IsRotated c₁ c₂) :
    HasCyclicNeg232 c₁ ↔ HasCyclicNeg232 c₂ :=
  ⟨fun ⟨c', r, x⟩ ↦ ⟨c', h.symm.trans r, x⟩, fun ⟨c', r, x⟩ ↦ ⟨c', h.trans r, x⟩⟩
theorem isCyclicTwoThrees_iff_of_isRotated {c₁ c₂ : List ℤ} (h : List.IsRotated c₁ c₂) :
    IsCyclicTwoThrees c₁ ↔ IsCyclicTwoThrees c₂ :=
  ⟨fun ⟨l, r⟩ ↦ ⟨l, h.symm.trans r⟩, fun ⟨l, r⟩ ↦ ⟨l, h.trans r⟩⟩
theorem isCyclicNegTwoThrees_iff_of_isRotated {c₁ c₂ : List ℤ} (h : List.IsRotated c₁ c₂) :
    IsCyclicNegTwoThrees c₁ ↔ IsCyclicNegTwoThrees c₂ :=
  ⟨fun ⟨l, r⟩ ↦ ⟨l, h.symm.trans r⟩, fun ⟨l, r⟩ ↦ ⟨l, h.trans r⟩⟩

private lemma map_neg_neg (c : List ℤ) : (c.map Neg.neg).map Neg.neg = c := by simp [List.map_map]
theorem hasCyclic232_map_neg_iff (c : List ℤ) :
    HasCyclic232 (c.map Neg.neg) ↔ HasCyclicNeg232 c := by
  constructor <;> (rintro ⟨_, hr, u, v, l, rfl⟩; exact ⟨_, by
    simpa [map_neg_neg] using hr.map Neg.neg, u.map Neg.neg, v.map Neg.neg, l, by simp⟩)
theorem hasCyclicNeg232_map_neg_iff (c : List ℤ) :
    HasCyclicNeg232 (c.map Neg.neg) ↔ HasCyclic232 c := by
  rw [← hasCyclic232_map_neg_iff, map_neg_neg]
theorem isCyclicTwoThrees_map_neg_iff (c : List ℤ) :
    IsCyclicTwoThrees (c.map Neg.neg) ↔ IsCyclicNegTwoThrees c :=
  ⟨fun ⟨l, hr⟩ ↦ ⟨l, by simpa [map_neg_neg, List.map_replicate] using hr.map Neg.neg⟩,
   fun ⟨l, hr⟩ ↦ ⟨l, by simpa [List.map_replicate] using hr.map Neg.neg⟩⟩
theorem isCyclicNegTwoThrees_map_neg_iff (c : List ℤ) :
    IsCyclicNegTwoThrees (c.map Neg.neg) ↔ IsCyclicTwoThrees c := by
  rw [← isCyclicTwoThrees_map_neg_iff, map_neg_neg]

/-- A nonempty integer sequence `c` is **proper** if every entry satisfies `2 ≤ |x|`, no cyclic
permutation contains `(2, 3, …, 3, 2)` or `(-2, -3, …, -3, -2)`, and `c` is not a cyclic permutation
of `(2, 3, …, 3)` or `(-2, -3, …, -3)`. -/
def IsProperSeq (c : List ℤ) : Prop :=
  c ≠ [] ∧ (∀ x ∈ c, 2 ≤ |x|) ∧ ¬ HasCyclic232 c ∧ ¬ HasCyclicNeg232 c ∧
    ¬ IsCyclicTwoThrees c ∧ ¬ IsCyclicNegTwoThrees c
theorem isProperSeq_def (c : List ℤ) : IsProperSeq c ↔
    c ≠ [] ∧ (∀ x ∈ c, 2 ≤ |x|) ∧ ¬ HasCyclic232 c ∧ ¬ HasCyclicNeg232 c ∧
      ¬ IsCyclicTwoThrees c ∧ ¬ IsCyclicNegTwoThrees c := Iff.rfl
@[simp, grind =] theorem isProperSeq_iff (c : List ℤ) : IsProperSeq c ↔
    c ≠ [] ∧ (∀ x ∈ c, 2 ≤ |x|) ∧ ¬ HasCyclic232 c ∧ ¬ HasCyclicNeg232 c ∧
      ¬ IsCyclicTwoThrees c ∧ ¬ IsCyclicNegTwoThrees c := Iff.rfl
theorem IsProperSeq.ne_nil {c : List ℤ} (h : IsProperSeq c) : c ≠ [] := h.1
theorem IsProperSeq.two_le_abs {c : List ℤ} (h : IsProperSeq c) {x : ℤ} (hx : x ∈ c) :
    2 ≤ |x| := h.2.1 x hx
theorem IsProperSeq.not_hasCyclic232 {c : List ℤ} (h : IsProperSeq c) : ¬ HasCyclic232 c := h.2.2.1
theorem IsProperSeq.not_hasCyclicNeg232 {c : List ℤ} (h : IsProperSeq c) :
    ¬ HasCyclicNeg232 c := h.2.2.2.1
theorem IsProperSeq.not_isCyclicTwoThrees {c : List ℤ} (h : IsProperSeq c) :
    ¬ IsCyclicTwoThrees c := h.2.2.2.2.1
theorem IsProperSeq.not_isCyclicNegTwoThrees {c : List ℤ} (h : IsProperSeq c) :
    ¬ IsCyclicNegTwoThrees c := h.2.2.2.2.2

/-- Cyclic equivalence preserves `IsProperSeq`. -/
theorem isProperSeq_iff_of_isRotated {c₁ c₂ : List ℤ} (h : List.IsRotated c₁ c₂) :
    IsProperSeq c₁ ↔ IsProperSeq c₂ := by
  have hnil : c₁ ≠ [] ↔ c₂ ≠ [] := by simp only [ne_eq, ← List.length_eq_zero_iff, h.perm.length_eq]
  rw [isProperSeq_def, isProperSeq_def, hnil, hasCyclic232_iff_of_isRotated h,
    hasCyclicNeg232_iff_of_isRotated h, isCyclicTwoThrees_iff_of_isRotated h,
    isCyclicNegTwoThrees_iff_of_isRotated h]; simp only [h.mem_iff]
/-- Rotating a proper sequence yields a proper sequence. -/
theorem IsProperSeq.rotate {c : List ℤ} (h : IsProperSeq c) (k : ℕ) :
    IsProperSeq (c.rotate k) := (isProperSeq_iff_of_isRotated ⟨k, rfl⟩).mp h
/-- Sign negation preserves `IsProperSeq`. -/
theorem isProperSeq_map_neg_iff (c : List ℤ) : IsProperSeq (c.map Neg.neg) ↔ IsProperSeq c := by
  have habs : (∀ x ∈ c.map Neg.neg, 2 ≤ |x|) ↔ ∀ x ∈ c, 2 ≤ |x| :=
    ⟨fun h x hx ↦ by simpa [abs_neg] using h (-x) (List.mem_map_of_mem hx),
     fun h y hy ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; simpa [abs_neg] using h x hx⟩
  rw [isProperSeq_def, isProperSeq_def, ne_eq, List.map_eq_nil_iff, habs,
    hasCyclic232_map_neg_iff, hasCyclicNeg232_map_neg_iff, isCyclicTwoThrees_map_neg_iff,
    isCyclicNegTwoThrees_map_neg_iff]; tauto
/-- Negating every entry of a proper sequence yields a proper sequence. -/
theorem IsProperSeq.map_neg {c : List ℤ} (h : IsProperSeq c) : IsProperSeq (c.map Neg.neg) :=
  (isProperSeq_map_neg_iff c).mpr h

private lemma exists_rotated_pair_iff (a : ℤ) (c : List ℤ) :
    (∃ c', List.IsRotated c c' ∧ ∃ u v : List ℤ, c' = u ++ [a, a] ++ v) ↔
      (∃ u v : List ℤ, c = u ++ [a, a] ++ v) ∨
        (2 ≤ c.length ∧ c.head? = some a ∧ c.getLast? = some a) := by
  refine ⟨fun ⟨_, ⟨n, rfl⟩, u, v, hrot⟩ ↦ ?_, ?_⟩
  · rw [List.rotate_eq_drop_append_take_mod] at hrot
    set q := c.drop (n % c.length); set p := c.take (n % c.length)
    have hc : c = p ++ q := (List.take_append_drop _ c).symm
    by_cases h1 : u.length + 2 ≤ q.length
    · left; set r := v.take (q.length - (u.length + 2))
      have hq : q = u ++ [a, a] ++ r := by
        have ht : (q ++ p).take q.length = q := List.take_left
        rw [hrot, List.take_append, List.take_of_length_le (by simp; omega),
          show (u ++ [a, a]).length = u.length + 2 by simp] at ht; exact ht.symm
      exact ⟨p ++ u, r, by rw [hc, hq]; simp⟩
    · by_cases h2 : q.length ≤ u.length
      · left; set s := u.drop q.length
        have hp : p = s ++ [a, a] ++ v := by
          have hd : (q ++ p).drop q.length = p := List.drop_left
          rw [hrot, List.append_assoc, List.drop_append_of_le_length h2, ← List.append_assoc] at hd
          exact hd.symm
        exact ⟨s, v ++ q, by rw [hc, hp]; simp⟩
      · right; have hqu : q.length = u.length + 1 := by omega
        have hsp : u ++ [a, a] ++ v = (u ++ [a]) ++ (a :: v) := by simp
        have hq : q = u ++ [a] := by
          have ht : (q ++ p).take (u.length + 1) = q := by rw [← hqu]; exact List.take_left
          rw [hrot, hsp, show u.length + 1 = (u ++ [a]).length by simp, List.take_left] at ht
          exact ht.symm
        have hp : p = a :: v := by
          have hd : (q ++ p).drop (u.length + 1) = p := by rw [← hqu]; exact List.drop_left
          rw [hrot, hsp, show u.length + 1 = (u ++ [a]).length by simp, List.drop_left] at hd
          exact hd.symm
        rw [hc, hp, hq]; refine ⟨by simp; omega, by simp, ?_⟩
        rw [List.cons_append, List.getLast?_cons_of_ne_nil (by simp),
          List.getLast?_append_of_ne_nil _ (by simp)]; simp
  · rintro (⟨u, v, rfl⟩ | ⟨hlen, hhead, hlast⟩)
    · exact ⟨_, List.IsRotated.refl _, u, v, rfl⟩
    · rcases c with _ | ⟨x, rest⟩; · simp at hlen
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      have hne : rest ≠ [] := by intro h0; subst h0; simp at hlen
      rw [List.getLast?_cons_of_ne_nil hne, List.getLast?_eq_some_getLast hne,
        Option.some.injEq] at hlast
      set r := rest.dropLast
      have hrest : rest = r ++ [x] := by rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
      refine ⟨r ++ [x, x] ++ [], ?_, r, [], rfl⟩
      rw [show x :: rest = [x] ++ (r ++ [x]) by rw [hrest]; rfl,
        show r ++ [x, x] ++ [] = (r ++ [x]) ++ [x] by simp]; exact List.isRotated_append

/-- Equivalence between `IsProperSeq` and the six explicit propriety conditions (no entry in
`{-1, 0, 1}`, no adjacent or wrapping `2`/`-2`, no cyclic `(±2, ±3, …, ±3, ±2)`, and not a cyclic
permutation of `(±2, ±3, …, ±3)`). -/
theorem isProperSeq_iff_explicit (c : List ℤ) :
    IsProperSeq c ↔
      c ≠ [] ∧ (∀ x ∈ c, x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1) ∧
      (¬ ∃ u v : List ℤ, c = u ++ [2, 2] ++ v) ∧ (¬ ∃ u v : List ℤ, c = u ++ [-2, -2] ++ v) ∧
      ¬ (c.head? = some 2 ∧ c.getLast? = some 2) ∧
      ¬ (c.head? = some (-2) ∧ c.getLast? = some (-2)) ∧
      (¬ ∃ c', List.IsRotated c c' ∧
        ∃ u v : List ℤ, ∃ l : ℕ, 1 ≤ l ∧ c' = u ++ [2] ++ List.replicate l 3 ++ [2] ++ v) ∧
      (¬ ∃ c', List.IsRotated c c' ∧
        ∃ u v : List ℤ, ∃ l : ℕ, 1 ≤ l ∧ c' = u ++ [-2] ++ List.replicate l (-3) ++ [-2] ++ v) ∧
      ¬ IsCyclicTwoThrees c ∧ ¬ IsCyclicNegTwoThrees c := by
  have habs : (∀ x ∈ c, 2 ≤ |x|) ↔ ∀ x ∈ c, x ≠ -1 ∧ x ≠ 0 ∧ x ≠ 1 :=
    forall₂_congr fun x _ ↦ by
      rcases le_or_gt 0 x with hx | hx <;> [rw [abs_of_nonneg hx]; rw [abs_of_neg hx]] <;> omega
  have hsp : ∀ a b : ℤ,
      (∃ c', List.IsRotated c c' ∧
          ∃ u v : List ℤ, ∃ l : ℕ, c' = u ++ [a] ++ List.replicate l b ++ [a] ++ v) ↔
        (∃ c', List.IsRotated c c' ∧ ∃ u v : List ℤ, c' = u ++ [a, a] ++ v) ∨
        (∃ c', List.IsRotated c c' ∧
          ∃ u v : List ℤ, ∃ l : ℕ, 1 ≤ l ∧ c' = u ++ [a] ++ List.replicate l b ++ [a] ++ v) :=
    fun a b ↦ ⟨fun ⟨c', hr, u, v, l, heq⟩ ↦ match l with
        | 0 => .inl ⟨c', hr, u, v, by simpa [List.append_assoc] using heq⟩
        | k + 1 => .inr ⟨c', hr, u, v, k + 1, Nat.succ_pos _, heq⟩,
      fun h ↦ h.elim (fun ⟨c', hr, u, v, heq⟩ ↦ ⟨c', hr, u, v, 0, by simpa [List.append_assoc]
        using heq⟩) fun ⟨c', hr, u, v, l, _, heq⟩ ↦ ⟨c', hr, u, v, l, heq⟩⟩
  have hlen1 : ∀ a : ℤ, c.head? = some a → ¬ 2 ≤ c.length → c = [a] := fun a hh hlen ↦ by
    rcases c with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp at hh
    · simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; rfl
    · simp at hlen
  rw [isProperSeq_def, habs, hasCyclic232_def, hasCyclicNeg232_def, hsp 2 3, hsp (-2) (-3),
    exists_rotated_pair_iff 2, exists_rotated_pair_iff (-2)]
  refine ⟨fun ⟨hne, ha, h2, hm2, ht2, htm2⟩ ↦
    ⟨hne, ha, fun h ↦ h2 (.inl (.inl h)), fun h ↦ hm2 (.inl (.inl h)),
      fun ⟨hh, hl⟩ ↦ if hlen : 2 ≤ c.length then h2 (.inl (.inr ⟨hlen, hh, hl⟩))
        else ht2 ⟨0, by rw [hlen1 2 hh hlen]; exact List.IsRotated.refl _⟩,
      fun ⟨hh, hl⟩ ↦ if hlen : 2 ≤ c.length then hm2 (.inl (.inr ⟨hlen, hh, hl⟩))
        else htm2 ⟨0, by rw [hlen1 (-2) hh hlen]; exact List.IsRotated.refl _⟩,
      fun h ↦ h2 (.inr h), fun h ↦ hm2 (.inr h), ht2, htm2⟩,
    fun ⟨hne, ha, h22, hm22, hbe2, hbem2, h232', hm232', ht2, htm2⟩ ↦
      ⟨hne, ha, fun h ↦ h.elim (fun h' ↦ h'.elim h22 (fun ⟨_, hh, hl⟩ ↦ hbe2 ⟨hh, hl⟩)) h232',
        fun h ↦ h.elim (fun h' ↦ h'.elim hm22 (fun ⟨_, hh, hl⟩ ↦ hbem2 ⟨hh, hl⟩)) hm232',
        ht2, htm2⟩⟩

/-- An integer sequence `c` is **pure** if it is proper and contains no entry equal to `-2`. -/
def IsPureSeq (c : List ℤ) : Prop := IsProperSeq c ∧ ∀ x ∈ c, x ≠ -2
theorem isPureSeq_def (c : List ℤ) : IsPureSeq c ↔ IsProperSeq c ∧ ∀ x ∈ c, x ≠ -2 := Iff.rfl
@[simp, grind =] theorem isPureSeq_iff (c : List ℤ) :
    IsPureSeq c ↔ IsProperSeq c ∧ ∀ x ∈ c, x ≠ -2 := Iff.rfl
theorem IsPureSeq.isProperSeq {c : List ℤ} (h : IsPureSeq c) : IsProperSeq c := h.1
theorem IsPureSeq.ne_neg_two {c : List ℤ} (h : IsPureSeq c) {x : ℤ} (hx : x ∈ c) :
    x ≠ -2 := h.2 x hx
theorem isPureSeq_iff_of_isRotated {c₁ c₂ : List ℤ} (h : List.IsRotated c₁ c₂) :
    IsPureSeq c₁ ↔ IsPureSeq c₂ := by
  rw [isPureSeq_def, isPureSeq_def, isProperSeq_iff_of_isRotated h]; simp only [h.mem_iff]
theorem IsPureSeq.rotate {c : List ℤ} (h : IsPureSeq c) (k : ℕ) : IsPureSeq (c.rotate k) :=
  (isPureSeq_iff_of_isRotated ⟨k, rfl⟩).mp h

/-- An element `g ∈ PSL(2, ℤ)` is **proper** if it admits a proper continuant presentation. -/
def IsProperMatrix (g : PSL(2, ℤ)) : Prop := ∃ c, IsPresentation g c ∧ IsProperSeq c
theorem isProperMatrix_def (g : PSL(2, ℤ)) :
    IsProperMatrix g ↔ ∃ c, IsPresentation g c ∧ IsProperSeq c := Iff.rfl
@[simp, grind =] theorem isProperMatrix_iff (g : PSL(2, ℤ)) :
    IsProperMatrix g ↔ ∃ c, IsPresentation g c ∧ IsProperSeq c := Iff.rfl
/-- An element `g ∈ PSL(2, ℤ)` is **pure** if it admits a pure continuant presentation. -/
def IsPureMatrix (g : PSL(2, ℤ)) : Prop := ∃ c, IsPresentation g c ∧ IsPureSeq c
theorem isPureMatrix_def (g : PSL(2, ℤ)) :
    IsPureMatrix g ↔ ∃ c, IsPresentation g c ∧ IsPureSeq c := Iff.rfl
@[simp, grind =] theorem isPureMatrix_iff (g : PSL(2, ℤ)) :
    IsPureMatrix g ↔ ∃ c, IsPresentation g c ∧ IsPureSeq c := Iff.rfl
theorem IsPureMatrix.isProperMatrix {g : PSL(2, ℤ)} (h : IsPureMatrix g) : IsProperMatrix g :=
  let ⟨c, hp, hpu⟩ := h; ⟨c, hp, hpu.isProperSeq⟩

/-- Worked pure sequence `[2, 3, 5, 2, 4, -6, -8, 2, -4]`. -/
theorem isPureSeq_example_a : IsPureSeq [2, 3, 5, 2, 4, -6, -8, 2, -4] := by
  set c : List ℤ := [2, 3, 5, 2, 4, -6, -8, 2, -4]
  have hne : ∀ x ∈ c, x ≠ -2 := by decide
  refine ⟨⟨by decide, by decide, ?_, ?_, ?_, ?_⟩, hne⟩
  · rintro ⟨_, hrot, u, v, l, rfl⟩
    obtain ⟨n, hn⟩ : List.IsRotated c ((2 :: List.replicate l 3 ++ [2]) ++ (v ++ u)) :=
      hrot.trans (by
        rw [show u ++ [2] ++ List.replicate l 3 ++ [2] ++ v =
            u ++ ((2 :: List.replicate l 3 ++ [2]) ++ v) by simp,
          show (2 :: List.replicate l 3 ++ [2]) ++ (v ++ u) =
            ((2 :: List.replicate l 3 ++ [2]) ++ v) ++ u by simp]; exact List.isRotated_append)
    exact absurd (⟨n % c.length, List.mem_range.mpr (Nat.mod_lt n (by decide)), l,
      List.mem_range.mpr (by have := congrArg List.length hn; simp at this; omega),
      by rw [List.rotate_mod, hn]; exact ⟨v ++ u, rfl⟩⟩ :
      ∃ k ∈ List.range c.length, ∃ l ∈ List.range c.length,
        (2 :: List.replicate l 3 ++ [2]) <+: c.rotate k) (by decide)
  · rintro ⟨_, hr, _, _, _, heq⟩; exact hne (-2) (hr.mem_iff.mpr (by simp [heq])) rfl
  · rintro ⟨l, hr⟩; have hm : (5 : ℤ) ∈ 2 :: List.replicate l 3 := hr.mem_iff.mp (by decide)
    simp at hm
  · rintro ⟨_, hr⟩; exact hne (-2) (hr.mem_iff.mpr (by simp)) rfl
/-- Worked proper sequence `[2, 3, 5, 2, 4, -6, -8, 2, -4]`. -/
theorem isProperSeq_example_a : IsProperSeq [2, 3, 5, 2, 4, -6, -8, 2, -4] :=
  isPureSeq_example_a.isProperSeq
/-- Worked non-proper sequence `[2, 4, -4, -5, 2, 3, 3, 3]`, whose rotation contains
`[2, 3, 3, 3, 2]`. -/
theorem not_isProperSeq_example_b : ¬ IsProperSeq [2, 4, -4, -5, 2, 3, 3, 3] := fun h ↦
  h.not_hasCyclic232 ⟨[4, -4, -5, 2, 3, 3, 3, 2], ⟨1, rfl⟩, [4, -4, -5], [], 3, rfl⟩

/-! ### 2. Complete `conjClassSP` Table for Length-One Continuants -/

theorem conjClassSP_continuant_singleton_zero : conjClassSP (continuant [0]) = .ellS := by
  rw [continuant_singleton, conjClassSP_singleContinuant_zero]
theorem conjClassSP_continuant_singleton_one : conjClassSP (continuant [1]) = .ellP1 := by
  rw [continuant_singleton, conjClassSP_singleContinuant_one]
theorem conjClassSP_continuant_singleton_neg_one : conjClassSP (continuant [-1]) = .ellP2 := by
  rw [continuant_singleton, conjClassSP_singleContinuant_neg_one]
theorem conjClassSP_continuant_singleton_of_two_le {a : ℤ} (ha : 2 ≤ a) :
    conjClassSP (continuant [a]) = .hyp (.two :: List.replicate (a - 2).toNat .one) := by
  simpa using conjClassSP_continuant_pos (d := [a]) (by simp) (by simpa using ha)
theorem conjClassSP_continuant_singleton_of_le_neg_two {a : ℤ} (ha : a ≤ -2) :
    conjClassSP (continuant [a]) = .hyp (.one :: List.replicate (-a - 2).toNat .two) := by
  simpa using conjClassSP_continuant_map_neg (b := [-a]) (by simp) (by simp; omega)
/-- No length-`1` continuant represents the identity class in `PSL(2, ℤ)`. -/
theorem conjClassSP_continuant_singleton_ne_id (a : ℤ) : conjClassSP (continuant [a]) ≠ .id := by
  rcases lt_trichotomy a 0 with _ | rfl | _
  · rcases eq_or_ne a (-1) with rfl | _
    · rw [conjClassSP_continuant_singleton_neg_one]; simp
    · rw [conjClassSP_continuant_singleton_of_le_neg_two (by omega)]; simp
  · rw [conjClassSP_continuant_singleton_zero]; simp
  · rcases eq_or_ne a 1 with rfl | _
    · rw [conjClassSP_continuant_singleton_one]; simp
    · rw [conjClassSP_continuant_singleton_of_two_le (by omega)]; simp
/-- For every `a : ℤ`, if `conjClassSP (continuant [a]) = .hyp s`, then `s.count .one = 1` or
`s.count .two = 1`. -/
theorem length_one_count_eq_one {a : ℤ} {s : List PSyllable}
    (h : conjClassSP (continuant [a]) = .hyp s) : s.count .one = 1 ∨ s.count .two = 1 := by
  rcases lt_trichotomy a 0 with _ | rfl | _
  · rcases eq_or_ne a (-1) with rfl | _
    · rw [conjClassSP_continuant_singleton_neg_one] at h; cases h
    · rw [conjClassSP_continuant_singleton_of_le_neg_two (by omega)] at h
      cases h; exact .inl (by simp [List.count_replicate])
  · rw [conjClassSP_continuant_singleton_zero] at h; cases h
  · rcases eq_or_ne a 1 with rfl | _
    · rw [conjClassSP_continuant_singleton_one] at h; cases h
    · rw [conjClassSP_continuant_singleton_of_two_le (by omega)] at h
      cases h; exact .inr (by simp [List.count_replicate])
/-- For every `a : ℤ`, if `conjClassSP (continuant [a]) = .hyp s`, then either `s.count .one ≤ 1`
or `s.count .two ≤ 1`. -/
theorem length_one_count_le_one {a : ℤ} {s : List PSyllable}
    (h : conjClassSP (continuant [a]) = .hyp s) : s.count .one ≤ 1 ∨ s.count .two ≤ 1 :=
  (length_one_count_eq_one h).imp le_of_eq le_of_eq

/-! ### 3. Complete `conjClassSP` Table for Length-Two Continuants -/

/-- Swapping the two entries of a length-`2` continuant yields a conjugate element of `PSL(2, ℤ)`.
-/
theorem isConj_continuant_pair_swap (a₁ a₂ : ℤ) :
    IsConj (continuant [a₁, a₂]) (continuant [a₂, a₁]) :=
  isConj_iff.mpr ⟨(continuant [a₁])⁻¹, by simp⟩

private lemma replicate_PS_eq_wordOfPSyllables (e : PSyllable) :
    ∀ n : ℕ, (List.replicate n [e.toToken, .S]).flatten = wordOfPSyllables (List.replicate n e)
  | 0 => by simp
  | n + 1 => by simp [List.replicate_succ, replicate_PS_eq_wordOfPSyllables e n]

private lemma isRotated_of_isConj_hyp {g₁ g₂ : PSL(2, ℤ)} {s₁ s₂ : List PSyllable}
    (hc : IsConj g₁ g₂) (h₁ : conjClassSP g₁ = .hyp s₁) (h₂ : conjClassSP g₂ = .hyp s₂) :
    List.IsRotated s₁ s₂ := by
  have heq := (isConj_iff_conjClassSP_equiv _ _).mp hc
  rwa [h₁, h₂, ConjClassSP.equiv_hyp_iff] at heq

private lemma conjClassSP_eq_hyp_replicate_of_isConj {g₁ g₂ : PSL(2, ℤ)} {n : ℕ} {e : PSyllable}
    (hc : IsConj g₁ g₂) (h₂ : conjClassSP g₂ = .hyp (List.replicate n e)) :
    conjClassSP g₁ = .hyp (List.replicate n e) := by
  have heq := (isConj_iff_conjClassSP_equiv _ _).mp hc; rw [h₂] at heq
  cases h₁ : conjClassSP g₁ with
  | id | ellS | ellP1 | ellP2 => rw [h₁] at heq; exact absurd heq (by simp [ConjClassSP.equiv_def])
  | hyp s =>
    obtain ⟨k, hk⟩ := (isRotated_of_isConj_hyp hc h₁ h₂).symm; rw [← hk, List.rotate_replicate]

private lemma conjClassSP_evalSPWord_wordOfPSyllables {exps : List PSyllable} (hne : exps ≠ []) :
    conjClassSP (evalSPWord (wordOfPSyllables exps)) = .hyp exps := by
  rw [conjClassSP_evalSPWord, reduceSPWord_eq_self (isReducedSPWord_wordOfPSyllables _),
    conjClassOfReduced_wordOfPSyllables hne]

theorem conjClassSP_continuant_pair_zero_zero : conjClassSP (continuant [0, 0]) = .id := by
  rw [continuant_zero_zero, conjClassSP_one]
theorem conjClassSP_continuant_pair_pos_zero {a : ℤ} (ha : 1 ≤ a) :
    conjClassSP (continuant [a, 0]) = .hyp (List.replicate a.toNat .one) := by
  have heval : continuant [a, 0] = evalSPWord (wordOfPSyllables (List.replicate a.toNat .one)) := by
    rw [continuant_cons, continuant_singleton, ← evalSPWord_spSingle a, ← evalSPWord_spSingle 0,
      ← evalSPWord_append, spSingle_def a, spSingle_zero, ite_eq_right (by omega),
      ite_eq_left (by omega), ← PSyllable.toToken_one, replicate_PS_eq_wordOfPSyllables .one,
      show a.toNat = (a - 1).toNat + 1 by omega, List.replicate_succ', wordOfPSyllables_append]
    simp [List.append_assoc]
  rw [heval, conjClassSP_evalSPWord_wordOfPSyllables (by simp; omega)]
theorem conjClassSP_continuant_pair_neg_zero {a : ℤ} (ha : a ≤ -1) :
    conjClassSP (continuant [a, 0]) = .hyp (List.replicate (-a).toNat .two) := by
  set w : List SPToken := wordOfPSyllables (List.replicate (-a).toNat .two)
  refine conjClassSP_eq_hyp_replicate_of_isConj ?_
    (conjClassSP_evalSPWord_wordOfPSyllables (by simp; omega))
  have hform : continuant [a, 0] = evalSPToken .S * evalSPWord w * evalSPToken .S := by
    rw [continuant_cons, continuant_singleton, ← evalSPWord_spSingle a, ← evalSPWord_spSingle 0,
      spSingle_def a, spSingle_zero, ite_eq_right (by omega), ite_eq_right (by omega),
      ← PSyllable.toToken_two, replicate_PS_eq_wordOfPSyllables .two]; simp [w, mul_assoc]
  exact isConj_iff.mpr ⟨evalSPToken .S, by
    rw [hform, ← evalSPToken_inv, SPToken.inv_S]
    calc evalSPToken .S * (evalSPToken .S * evalSPWord w * evalSPToken .S) * evalSPToken .S
        = (evalSPToken .S * evalSPToken .S) * evalSPWord w *
          (evalSPToken .S * evalSPToken .S) := by group
      _ = evalSPWord w := by rw [evalSPToken_S_mul_S, one_mul, mul_one]⟩
theorem conjClassSP_continuant_pair_zero_pos {a : ℤ} (ha : 1 ≤ a) :
    conjClassSP (continuant [0, a]) = .hyp (List.replicate a.toNat .one) :=
  conjClassSP_eq_hyp_replicate_of_isConj (isConj_continuant_pair_swap 0 a)
    (conjClassSP_continuant_pair_pos_zero ha)
theorem conjClassSP_continuant_pair_zero_neg {a : ℤ} (ha : a ≤ -1) :
    conjClassSP (continuant [0, a]) = .hyp (List.replicate (-a).toNat .two) :=
  conjClassSP_eq_hyp_replicate_of_isConj (isConj_continuant_pair_swap 0 a)
    (conjClassSP_continuant_pair_neg_zero ha)

private lemma isConj_continuant_unit_pair {u v a b : ℤ}
    (hpair : continuant [0, u, a] = continuant [v, b]) :
    IsConj (continuant [u, a]) (continuant [b + v]) := by
  have h0inv : (singleContinuant (0 : ℤ))⁻¹ = singleContinuant 0 :=
    inv_eq_of_mul_eq_one_right (by simpa [continuant_cons, continuant_singleton] using
      (continuant_zero_zero (R := ℤ)))
  refine isConj_iff.mpr ⟨(singleContinuant v)⁻¹ * singleContinuant 0, ?_⟩
  calc ((singleContinuant v)⁻¹ * singleContinuant 0) * continuant [u, a] *
        ((singleContinuant v)⁻¹ * singleContinuant 0)⁻¹
      = (singleContinuant v)⁻¹ * (continuant [0, u, a] * singleContinuant 0) *
          singleContinuant v := by simp [continuant_cons, h0inv, mul_assoc]
    _ = (singleContinuant v)⁻¹ * (singleContinuant v * continuant [b, 0]) *
          singleContinuant v := by rw [hpair]; simp [continuant_cons, mul_assoc]
    _ = continuant [b, 0, v] := by simp [continuant_cons, mul_assoc]
    _ = continuant [b + v] := continuant_triple_zero b v

/-- Every length-`2` continuant `[1, a]` is conjugate in `PSL(2, ℤ)` to `[a - 2]`. -/
theorem isConj_continuant_one_pair (a : ℤ) : IsConj (continuant [1, a]) (continuant [a - 2]) := by
  have h := isConj_continuant_unit_pair (u := 1) (v := -1) (a := a) (b := a - 1)
    (by simpa using (continuant_pair_eq_add_one (-1 : ℤ) (a - 1)).symm)
  rwa [show a - 1 + -1 = a - 2 by omega] at h
/-- Every length-`2` continuant `[a, 1]` is conjugate in `PSL(2, ℤ)` to `[a - 2]`. -/
theorem isConj_continuant_pair_one (a : ℤ) : IsConj (continuant [a, 1]) (continuant [a - 2]) :=
  (isConj_continuant_pair_swap a 1).trans (isConj_continuant_one_pair a)
/-- Every length-`2` continuant `[-1, a]` is conjugate in `PSL(2, ℤ)` to `[a + 2]`. -/
theorem isConj_continuant_neg_one_pair (a : ℤ) :
    IsConj (continuant [-1, a]) (continuant [a + 2]) := by
  have h := isConj_continuant_unit_pair (u := -1) (v := 1) (a := a) (b := a + 1)
    (by simpa using (continuant_pair_eq_sub_one (1 : ℤ) (a + 1)).symm)
  rwa [show a + 1 + 1 = a + 2 by omega] at h
/-- Every length-`2` continuant `[a, -1]` is conjugate in `PSL(2, ℤ)` to `[a + 2]`. -/
theorem isConj_continuant_pair_neg_one (a : ℤ) :
    IsConj (continuant [a, -1]) (continuant [a + 2]) :=
  (isConj_continuant_pair_swap a (-1)).trans (isConj_continuant_neg_one_pair a)

theorem conjClassSP_continuant_pair_of_two_le {a₁ a₂ : ℤ} (h₁ : 2 ≤ a₁) (h₂ : 2 ≤ a₂) :
    conjClassSP (continuant [a₁, a₂]) =
      .hyp (.two :: List.replicate (a₁ - 2).toNat .one ++
        .two :: List.replicate (a₂ - 2).toNat .one) := by
  simpa using conjClassSP_continuant_pos (d := [a₁, a₂]) (by simp) (by simp [h₁, h₂])
theorem conjClassSP_continuant_pair_of_le_neg_two {a₁ a₂ : ℤ} (h₁ : a₁ ≤ -2) (h₂ : a₂ ≤ -2) :
    conjClassSP (continuant [a₁, a₂]) =
      .hyp (.one :: List.replicate (-a₁ - 2).toNat .two ++
        .one :: List.replicate (-a₂ - 2).toNat .two) := by
  simpa using conjClassSP_continuant_map_neg (b := [-a₁, -a₂]) (by simp) (by simp; omega)
theorem conjClassSP_continuant_pair_of_pos_neg {a₁ a₂ : ℤ} (h₁ : 1 ≤ a₁) (h₂ : a₂ ≤ -1) :
    conjClassSP (continuant [a₁, a₂]) =
      .hyp (List.replicate a₁.toNat .one ++ List.replicate (-a₂).toNat .two) := by
  have heval : continuant [a₁, a₂] = evalSPWord (wordOfPSyllables
      (List.replicate a₁.toNat .one ++ List.replicate (-a₂).toNat .two)) := by
    rw [continuant_cons, continuant_singleton, ← evalSPWord_spSingle a₁, ← evalSPWord_spSingle a₂,
      ← evalSPWord_append, spSingle_def a₁, spSingle_def a₂, ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ← PSyllable.toToken_one, ← PSyllable.toToken_two, replicate_PS_eq_wordOfPSyllables .one,
      replicate_PS_eq_wordOfPSyllables .two, show a₁.toNat = (a₁ - 1).toNat + 1 by omega,
      List.replicate_succ', wordOfPSyllables_append, wordOfPSyllables_append]; simp
  rw [heval, conjClassSP_evalSPWord_wordOfPSyllables (by simp; omega)]
theorem conjClassSP_continuant_pair_of_neg_pos {a₁ a₂ : ℤ} (h₁ : a₁ ≤ -1) (h₂ : 1 ≤ a₂) :
    ConjClassSP.Equiv (conjClassSP (continuant [a₁, a₂]))
      (.hyp (List.replicate (-a₁).toNat .two ++ List.replicate a₂.toNat .one)) := by
  have h := (isConj_iff_conjClassSP_equiv _ _).mp (isConj_continuant_pair_swap a₁ a₂)
  rw [conjClassSP_continuant_pair_of_pos_neg h₂ h₁] at h
  cases hc : conjClassSP (continuant [a₁, a₂]) with
  | id | ellS | ellP1 | ellP2 => rw [hc] at h; exact absurd h (by simp [ConjClassSP.equiv_def])
  | hyp s =>
    rw [hc, ConjClassSP.equiv_hyp_iff] at h; rw [ConjClassSP.equiv_hyp_iff]
    exact h.trans List.isRotated_append

private lemma length_one_count_eq_one_of_isConj {x : ℤ} {g : PSL(2, ℤ)} {s : List PSyllable}
    (hc : IsConj g (continuant [x])) (h : conjClassSP g = .hyp s) :
    s.count .one = 1 ∨ s.count .two = 1 := by
  have heq := (isConj_iff_conjClassSP_equiv _ _).mp hc; rw [h] at heq
  cases hx : conjClassSP (continuant [x]) with
  | id | ellS | ellP1 | ellP2 => rw [hx] at heq; exact absurd heq (by simp [ConjClassSP.equiv_def])
  | hyp t =>
    simpa [(isRotated_of_isConj_hyp hc h hx).perm.count_eq] using length_one_count_eq_one hx

private lemma conjClassSP_pair_nonunit_cases {a₁ a₂ : ℤ} (h1 : |a₁| ≠ 1) (h2 : |a₂| ≠ 1) :
    (a₁ = 0 ∧ a₂ = 0 ∧ conjClassSP (continuant [a₁, a₂]) = .id) ∨
    ∃ s, conjClassSP (continuant [a₁, a₂]) = .hyp s ∧
      ((s.count .one = 2 ∧ s.count .two = (-a₁ - 2).toNat + (-a₂ - 2).toNat ∧
          a₁ ≤ -2 ∧ a₂ ≤ -2) ∨
       (s.count .two = 2 ∧ s.count .one = (a₁ - 2).toNat + (a₂ - 2).toNat ∧ 2 ≤ a₁ ∧ 2 ≤ a₂) ∨
       (s.count .one = 0 ∧ 2 ≤ s.count .two) ∨ (s.count .two = 0 ∧ 2 ≤ s.count .one) ∨
       (2 ≤ s.count .one ∧ 2 ≤ s.count .two ∧ ∃ A B, 2 ≤ A ∧ 2 ≤ B ∧
         List.IsRotated s (List.replicate A .one ++ List.replicate B .two))) := by
  have ha1 : a₁ ≠ 1 ∧ a₁ ≠ -1 := ⟨fun e ↦ h1 (by simp [e]), fun e ↦ h1 (by simp [e])⟩
  have ha2 : a₂ ≠ 1 ∧ a₂ ≠ -1 := ⟨fun e ↦ h2 (by simp [e]), fun e ↦ h2 (by simp [e])⟩
  rcases lt_trichotomy a₁ 0 with _ | rfl | _ <;> rcases lt_trichotomy a₂ 0 with _ | rfl | _
  · exact .inr ⟨_, conjClassSP_continuant_pair_of_le_neg_two (by omega) (by omega),
      .inl ⟨by simp [List.count_replicate], by simp, by omega, by omega⟩⟩
  · exact .inr ⟨_, conjClassSP_continuant_pair_neg_zero (by omega),
      .inr (.inr (.inl ⟨by simp [List.count_replicate], by simp; omega⟩))⟩
  · have h := conjClassSP_continuant_pair_of_neg_pos (a₁ := a₁) (a₂ := a₂) (by omega) (by omega)
    cases hc : conjClassSP (continuant [a₁, a₂]) with
    | id | ellS | ellP1 | ellP2 => rw [hc] at h; exact absurd h (by simp [ConjClassSP.equiv_def])
    | hyp s =>
      rw [hc, ConjClassSP.equiv_hyp_iff] at h
      exact .inr ⟨s, rfl, .inr (.inr (.inr (.inr ⟨by rw [h.perm.count_eq]; simp; omega,
        by rw [h.perm.count_eq]; simp; omega, a₂.toNat, (-a₁).toNat, by omega, by omega,
        h.trans List.isRotated_append⟩)))⟩
  · exact .inr ⟨_, conjClassSP_continuant_pair_zero_neg (by omega),
      .inr (.inr (.inl ⟨by simp [List.count_replicate], by simp; omega⟩))⟩
  · exact .inl ⟨rfl, rfl, conjClassSP_continuant_pair_zero_zero⟩
  · exact .inr ⟨_, conjClassSP_continuant_pair_zero_pos (by omega),
      .inr (.inr (.inr (.inl ⟨by simp [List.count_replicate], by simp; omega⟩)))⟩
  · exact .inr ⟨_, conjClassSP_continuant_pair_of_pos_neg (by omega) (by omega),
      .inr (.inr (.inr (.inr ⟨by simp; omega, by simp; omega,
        a₁.toNat, (-a₂).toNat, by omega, by omega, List.IsRotated.refl _⟩)))⟩
  · exact .inr ⟨_, conjClassSP_continuant_pair_pos_zero (by omega),
      .inr (.inr (.inr (.inl ⟨by simp [List.count_replicate], by simp; omega⟩)))⟩
  · exact .inr ⟨_, conjClassSP_continuant_pair_of_two_le (by omega) (by omega),
      .inr (.inl ⟨by simp [List.count_replicate], by simp, by omega, by omega⟩)⟩

/-- Syllable-count trichotomy for length-`2` continuants: if
`conjClassSP (continuant [a₁, a₂]) = .hyp s`, then either `s.count .one ≤ 2`, or `s.count .two ≤ 2`,
or `s` is a rotation of `List.replicate A .one ++ List.replicate B .two` with `2 ≤ A` and `2 ≤ B`.
-/
theorem length_two_syllable_bound {a₁ a₂ : ℤ} {s : List PSyllable}
    (h : conjClassSP (continuant [a₁, a₂]) = .hyp s) :
    s.count .one ≤ 2 ∨ s.count .two ≤ 2 ∨
      ∃ A B, 2 ≤ A ∧ 2 ≤ B ∧ List.IsRotated s (List.replicate A .one ++ List.replicate B .two) := by
  have of1 : ∀ {x}, IsConj (continuant [a₁, a₂]) (continuant [x]) →
      s.count .one ≤ 2 ∨ s.count .two ≤ 2 := fun hc ↦
    (length_one_count_eq_one_of_isConj hc h).imp (by omega) (by omega)
  by_cases h1 : |a₁| = 1
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1 with rfl | rfl <;>
      exact (of1 (by first | exact isConj_continuant_one_pair _ |
        exact isConj_continuant_neg_one_pair _)).imp id Or.inl
  by_cases h2 : |a₂| = 1
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with rfl | rfl <;>
      exact (of1 (by first | exact isConj_continuant_pair_one _ |
        exact isConj_continuant_pair_neg_one _)).imp id Or.inl
  rcases conjClassSP_pair_nonunit_cases h1 h2 with ⟨_, _, hid⟩ | ⟨s', hs', hcases⟩
  · rw [hid] at h; cases h
  · rw [hs'] at h; cases h
    rcases hcases with ⟨c1, _⟩ | ⟨c2, _⟩ | ⟨c1, _⟩ | ⟨c2, _⟩ | ⟨_, _, hex⟩ <;>
      first | exact .inr (.inr hex) | omega

/-- Conjugacy-invariant form of `length_two_syllable_bound`. -/
theorem length_two_syllable_bound_of_isConj {a₁ a₂ : ℤ} {g : PSL(2, ℤ)} {s : List PSyllable}
    (hc : IsConj (continuant [a₁, a₂]) g) (h : conjClassSP g = .hyp s) :
    s.count .one ≤ 2 ∨ s.count .two ≤ 2 ∨
      ∃ A B, 2 ≤ A ∧ 2 ≤ B ∧ List.IsRotated s (List.replicate A .one ++ List.replicate B .two) := by
  have heq := (isConj_iff_conjClassSP_equiv _ _).mp hc; rw [h] at heq
  cases h2 : conjClassSP (continuant [a₁, a₂]) with
  | id | ellS | ellP1 | ellP2 => rw [h2] at heq; exact absurd heq (by simp [ConjClassSP.equiv_def])
  | hyp t =>
    have hr := isRotated_of_isConj_hyp hc h2 h
    rcases length_two_syllable_bound h2 with h1 | h2' | ⟨A, B, hA, hB, hrot⟩
    · exact .inl (by simpa [hr.perm.count_eq] using h1)
    · exact .inr (.inl (by simpa [hr.perm.count_eq] using h2'))
    · exact .inr (.inr ⟨A, B, hA, hB, hr.symm.trans hrot⟩)

/-- Exact characterization of length-`2` continuants conjugate in `PSL(2, ℤ)` to a length-`1`
continuant: `[a₁, a₂]` is conjugate to some `[x]` if and only if `|a₁| = 1`, `|a₂| = 1`, or
`(a₁, a₂) ∈ {(2, 3), (3, 2), (-2, -3), (-3, -2)}`. -/
theorem continuant_pair_isConj_length_one_iff (a₁ a₂ : ℤ) :
    (∃ x : ℤ, IsConj (continuant [a₁, a₂]) (continuant [x])) ↔
      |a₁| = 1 ∨ |a₂| = 1 ∨ (a₁ = 2 ∧ a₂ = 3) ∨ (a₁ = 3 ∧ a₂ = 2) ∨
        (a₁ = -2 ∧ a₂ = -3) ∨ (a₁ = -3 ∧ a₂ = -2) := by
  constructor
  · rintro ⟨x, hconj⟩
    by_cases h1 : |a₁| = 1; · exact .inl h1
    by_cases h2 : |a₂| = 1; · exact .inr (.inl h2)
    rcases conjClassSP_pair_nonunit_cases h1 h2 with ⟨_, _, hid⟩ | ⟨s, hs, hcases⟩
    · have heq := (isConj_iff_conjClassSP_equiv _ _).mp hconj; rw [hid] at heq
      cases hx : conjClassSP (continuant [x]) with
      | id => exact absurd hx (conjClassSP_continuant_singleton_ne_id x)
      | ellS | ellP1 | ellP2 | hyp _ =>
        rw [hx] at heq; exact absurd heq (by simp [ConjClassSP.equiv_def])
    · have hcnt := length_one_count_eq_one_of_isConj hconj hs
      rcases hcases with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  · have h23 : IsConj (continuant [2, 3]) (continuant [-4]) := by
      rw [isConj_iff_conjClassSP_equiv, conjClassSP_continuant_pair_of_two_le (by omega) (by omega),
        conjClassSP_continuant_singleton_of_le_neg_two (by omega), ConjClassSP.equiv_hyp_iff]
      exact ⟨2, rfl⟩
    have hm23 : IsConj (continuant [-2, -3]) (continuant [4]) := by
      rw [isConj_iff_conjClassSP_equiv,
        conjClassSP_continuant_pair_of_le_neg_two (by omega) (by omega),
        conjClassSP_continuant_singleton_of_two_le (by omega), ConjClassSP.equiv_hyp_iff]
      exact ⟨2, rfl⟩
    rintro (h1 | h2 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h1 with rfl | rfl
      · exact ⟨a₂ - 2, isConj_continuant_one_pair a₂⟩
      · exact ⟨a₂ + 2, isConj_continuant_neg_one_pair a₂⟩
    · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h2 with rfl | rfl
      · exact ⟨a₁ - 2, isConj_continuant_pair_one a₁⟩
      · exact ⟨a₁ + 2, isConj_continuant_pair_neg_one a₁⟩
    · exact ⟨-4, h23⟩
    · exact ⟨-4, (isConj_continuant_pair_swap 3 2).trans h23⟩
    · exact ⟨4, hm23⟩
    · exact ⟨4, (isConj_continuant_pair_swap (-3) (-2)).trans hm23⟩

/-! ### 4. Single-Matrix Separation and Injectivity for Lengths One and Two -/

private lemma coe_sl_pair (a₁ a₂ : ℤ) :
    ((SpecialLinearGroup.continuant [a₁, a₂] : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = -a₁ ∧
      ((SpecialLinearGroup.continuant [a₁, a₂] : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = a₂ ∧
      ((SpecialLinearGroup.continuant [a₁, a₂] : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -1 :=
  ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two], by simp [Matrix.mul_apply, Fin.sum_univ_two],
    by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- No length-`1` continuant equals `1` in `PSL(2, ℤ)`. -/
theorem continuant_singleton_ne_one (x : ℤ) : continuant [x] ≠ 1 := fun h ↦ by
  rw [← mk_continuant, ← QuotientGroup.mk_one, mk_eq_mk_iff] at h
  rcases h with h | h <;>
    have := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0) h <;>
    simp [SpecialLinearGroup.coe_neg] at this
/-- A length-`2` continuant equals `1` in `PSL(2, ℤ)` if and only if both entries are `0`. -/
theorem continuant_pair_eq_one_iff (a₁ a₂ : ℤ) : continuant [a₁, a₂] = 1 ↔ a₁ = 0 ∧ a₂ = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂, continuant_zero_zero]⟩
  rw [← mk_continuant, ← QuotientGroup.mk_one, mk_eq_mk_iff] at h
  obtain ⟨h01e, h10e, h11e⟩ := coe_sl_pair a₁ a₂
  rcases h with h | h
  · have := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1) h
    rw [h11e] at this; simp at this
  · have h01 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
    have h10 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0) h
    rw [SpecialLinearGroup.coe_neg, Matrix.neg_apply, h01e] at h01
    rw [SpecialLinearGroup.coe_neg, Matrix.neg_apply, h10e] at h10
    exact ⟨by simpa using h01.symm, by simpa using h10.symm⟩
/-- No length-`1` continuant equals a length-`2` continuant in `PSL(2, ℤ)`. -/
theorem continuant_singleton_ne_pair (x a₁ a₂ : ℤ) : continuant [x] ≠ continuant [a₁, a₂] := by
  intro h; rw [← mk_continuant, ← mk_continuant, mk_eq_mk_iff] at h
  obtain ⟨_, _, h11e⟩ := coe_sl_pair a₁ a₂
  rcases h with h | h <;>
    have h11 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1) h
  · rw [h11e] at h11; simp at h11
  · rw [SpecialLinearGroup.coe_neg, Matrix.neg_apply, h11e] at h11; simp at h11
/-- The length-`1` continuant map `x ↦ continuant [x]` is injective into `PSL(2, ℤ)`. -/
theorem continuant_singleton_injective : Function.Injective (fun x : ℤ ↦ continuant [x]) := by
  intro x y h; dsimp only at h; rw [← mk_continuant, ← mk_continuant, mk_eq_mk_iff] at h
  rcases h with h | h
  · simpa using (congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h).symm
  · have := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0) h
    simp [SpecialLinearGroup.coe_neg] at this
/-- The length-`2` continuant map `(a₁, a₂) ↦ continuant [a₁, a₂]` is injective into `PSL(2, ℤ)`.
-/
theorem continuant_pair_injective {a₁ a₂ b₁ b₂ : ℤ}
    (h : continuant [a₁, a₂] = continuant [b₁, b₂]) : a₁ = b₁ ∧ a₂ = b₂ := by
  rw [← mk_continuant, ← mk_continuant, mk_eq_mk_iff] at h
  obtain ⟨ha01, ha10, ha11⟩ := coe_sl_pair a₁ a₂; obtain ⟨hb01, hb10, hb11⟩ := coe_sl_pair b₁ b₂
  rcases h with h | h
  · have h01 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
    have h10 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0) h
    rw [ha01, hb01] at h01; rw [ha10, hb10] at h10; exact ⟨by omega, h10.symm⟩
  · have h11 := congrArg (fun M : SL(2, ℤ) ↦ (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1) h
    rw [SpecialLinearGroup.coe_neg, Matrix.neg_apply, ha11, hb11] at h11; omega

end Papers.arxiv_2104_01274.Matrix.ProjectiveSpecialLinearGroup
