module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tero Harju, "A Note on Squares in Binary
   Words", arXiv:2108.04572, https://arxiv.org/abs/2108.04572. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.OverlapSuffix
public import PaperLib.Combinatorics.Words.RunLength
public import PaperLib.Combinatorics.Words.SquareCentre
public import PaperLib.Computability.AutomaticSequence.ThueMorse

import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap

/-!
# Shared Definitions for "A Note on Squares in Binary Words" (`arXiv:2108.04572`)

This module defines the paper-specific predicates and infinite-family words used across the
formalization of Tero Harju, *"A Note on Squares in Binary Words"* (`arXiv:2108.04572`,
compiled lines `1–452` of `Overlap2021.tex`):

- `IsPrefixSpecial` and `IsSuffixSpecial`: the prefix-special words `001001`, `110110` and
  suffix-special words `100100`, `011011` (`Overlap2021.tex:253–257`), which cannot be extended
  on the left (respectively right) without creating an overlap and therefore occur only as
  prefixes (respectively suffixes) of overlap-free binary words.
- `alphaWord n` (`α_n`) and `wStar n` (`w_n`): the Thue–Morse factor of length `3 * 2 ^ n`
  starting after the prefix of length `4` (`Overlap2021.tex:385–390`), and the overlap-free
  extremal word `[false, false] ++ alphaWord n ++ (alphaWord n).dropLast`
  (`Overlap2021.tex:417–423`) attaining `2 * M(w_n) = |w_n| + 3`.

## Main declarations

- `Papers.arxiv_2108_04572.IsPrefixSpecial`, `Papers.arxiv_2108_04572.IsSuffixSpecial`:
  prefix-special and suffix-special binary words, decidability, invariances, square centres, and
  boundary-only occurrence theorems inside overlap-free words.
- `Papers.arxiv_2108_04572.alphaWord`, `Papers.arxiv_2108_04572.wStar`:
  canonical slices `α_n` of `TauCeti.thueMorse` and extremal words `w_n` with length and
  prefix/factor APIs.

## Source correspondence

- `Overlap2021.tex:253–257`: prefix-special words (`001001`, `110110`) and suffix-special words
  (`100100`, `011011`) and their restriction to prefixes/suffixes of overlap-free words.
- `Overlap2021.tex:385–390`, `Overlap2021.tex:417–423`: `α_n` (`alphaWord n`) and `w_n`
  (`wStar n`).

## Formalization Notes

None for the definitions in this module.
-/

public section

namespace Papers.arxiv_2108_04572

open List

/-! ### Prefix-special and suffix-special binary words (`Overlap2021.tex:253–257`) -/

/-- A binary word is *prefix-special* if it is `001001` or `110110`. -/
def IsPrefixSpecial (w : List Bool) : Prop :=
  w = [false, false, true, false, false, true] ∨
    w = [true, true, false, true, true, false]

/-- Unfolding lemma for `IsPrefixSpecial`. -/
lemma isPrefixSpecial_def (w : List Bool) :
    IsPrefixSpecial w =
      (w = [false, false, true, false, false, true] ∨
        w = [true, true, false, true, true, false]) := by
  rw [IsPrefixSpecial]

@[simp, grind =] lemma isPrefixSpecial_iff {w : List Bool} :
    IsPrefixSpecial w ↔
      w = [false, false, true, false, false, true] ∨
        w = [true, true, false, true, true, false] := by
  rw [isPrefixSpecial_def]

/-- Decidability of `IsPrefixSpecial`. -/
instance instDecidableIsPrefixSpecial (w : List Bool) : Decidable (IsPrefixSpecial w) :=
  decidable_of_iff _ isPrefixSpecial_iff.symm

/-- A binary word is *suffix-special* if it is `100100` or `011011`. -/
def IsSuffixSpecial (w : List Bool) : Prop :=
  w = [true, false, false, true, false, false] ∨
    w = [false, true, true, false, true, true]

/-- Unfolding lemma for `IsSuffixSpecial`. -/
lemma isSuffixSpecial_def (w : List Bool) :
    IsSuffixSpecial w =
      (w = [true, false, false, true, false, false] ∨
        w = [false, true, true, false, true, true]) := by
  rw [IsSuffixSpecial]

@[simp, grind =] lemma isSuffixSpecial_iff {w : List Bool} :
    IsSuffixSpecial w ↔
      w = [true, false, false, true, false, false] ∨
        w = [false, true, true, false, true, true] := by
  rw [isSuffixSpecial_def]

/-- Decidability of `IsSuffixSpecial`. -/
instance instDecidableIsSuffixSpecial (w : List Bool) : Decidable (IsSuffixSpecial w) :=
  decidable_of_iff _ isSuffixSpecial_iff.symm

/-- Non-vacuity witness: `[false, false, true, false, false, true]` is prefix-special. -/
lemma isPrefixSpecial_witness : IsPrefixSpecial [false, false, true, false, false, true] := by
  rw [isPrefixSpecial_iff]; exact Or.inl rfl

/-- Non-tautology witness: the empty word is not prefix-special. -/
lemma not_isPrefixSpecial_nil : ¬ IsPrefixSpecial [] := by
  rw [isPrefixSpecial_iff]; decide

/-- Non-vacuity witness: `[true, false, false, true, false, false]` is suffix-special. -/
lemma isSuffixSpecial_witness : IsSuffixSpecial [true, false, false, true, false, false] := by
  rw [isSuffixSpecial_iff]; exact Or.inl rfl

/-- Non-tautology witness: the empty word is not suffix-special. -/
lemma not_isSuffixSpecial_nil : ¬ IsSuffixSpecial [] := by
  rw [isSuffixSpecial_iff]; decide

/-- Reversing a word swaps `IsPrefixSpecial` and `IsSuffixSpecial`. -/
lemma isSuffixSpecial_reverse_iff {w : List Bool} :
    IsSuffixSpecial w.reverse ↔ IsPrefixSpecial w := by
  rw [isSuffixSpecial_iff, isPrefixSpecial_iff]
  constructor
  · rintro (h | h) <;>
      · have hr := congrArg List.reverse h
        rw [reverse_reverse] at hr
        simp [hr]
  · rintro (rfl | rfl) <;> decide

/-- Reversing a word swaps `IsSuffixSpecial` and `IsPrefixSpecial`. -/
lemma isPrefixSpecial_reverse_iff {w : List Bool} :
    IsPrefixSpecial w.reverse ↔ IsSuffixSpecial w := by
  simpa only [reverse_reverse] using (isSuffixSpecial_reverse_iff (w := w.reverse)).symm

/-- Bitwise complementation preserves and reflects `IsPrefixSpecial`. -/
lemma isPrefixSpecial_bitCompl_iff {w : List Bool} :
    IsPrefixSpecial (bitCompl w) ↔ IsPrefixSpecial w := by
  rw [isPrefixSpecial_iff, isPrefixSpecial_iff]
  constructor
  · rintro (h | h) <;>
      · have hc := congrArg bitCompl h
        rw [bitCompl_bitCompl] at hc
        simp [hc]
  · rintro (rfl | rfl) <;> decide

/-- Bitwise complementation preserves and reflects `IsSuffixSpecial`. -/
lemma isSuffixSpecial_bitCompl_iff {w : List Bool} :
    IsSuffixSpecial (bitCompl w) ↔ IsSuffixSpecial w := by
  rw [isSuffixSpecial_iff, isSuffixSpecial_iff]
  constructor
  · rintro (h | h) <;>
      · have hc := congrArg bitCompl h
        rw [bitCompl_bitCompl] at hc
        simp [hc]
  · rintro (rfl | rfl) <;> decide

/-- Every prefix-special word has length `6`. -/
lemma IsPrefixSpecial.length_eq {s : List Bool} (hs : IsPrefixSpecial s) : s.length = 6 := by
  rw [isPrefixSpecial_iff] at hs
  rcases hs with rfl | rfl <;> rfl

/-- Every suffix-special word has length `6`. -/
lemma IsSuffixSpecial.length_eq {s : List Bool} (hs : IsSuffixSpecial s) : s.length = 6 := by
  rw [isSuffixSpecial_iff] at hs
  rcases hs with rfl | rfl <;> rfl

/-- Every prefix-special word is overlap-free. -/
lemma IsPrefixSpecial.isOverlapFree {s : List Bool} (hs : IsPrefixSpecial s) :
    IsOverlapFree s := by
  rw [isPrefixSpecial_iff] at hs
  rcases hs with rfl | rfl <;> decide

/-- Every suffix-special word is overlap-free. -/
lemma IsSuffixSpecial.isOverlapFree {s : List Bool} (hs : IsSuffixSpecial s) :
    IsOverlapFree s := by
  rw [isSuffixSpecial_iff] at hs
  rcases hs with rfl | rfl <;> decide

/-- Prefix-special words have square centres `{1, 3, 4}`. -/
lemma IsPrefixSpecial.squareCentres_eq {s : List Bool} (hs : IsPrefixSpecial s) :
    s.squareCentres = {1, 3, 4} := by
  rw [isPrefixSpecial_iff] at hs
  rcases hs with rfl | rfl <;>
    · rw [squareCentres_eq_filter_exists_len]; decide

/-- Suffix-special words have square centres `{2, 3, 5}`. -/
lemma IsSuffixSpecial.squareCentres_eq {s : List Bool} (hs : IsSuffixSpecial s) :
    s.squareCentres = {2, 3, 5} := by
  rw [isSuffixSpecial_iff] at hs
  rcases hs with rfl | rfl <;>
    · rw [squareCentres_eq_filter_exists_len]; decide

/-- Positions `3` and `4` are consecutive square centres in every prefix-special word. -/
lemma IsPrefixSpecial.isSquareCentre_three_four {s : List Bool} (hs : IsPrefixSpecial s) :
    IsSquareCentre 3 s ∧ IsSquareCentre 4 s := by
  have hmem := hs.squareCentres_eq
  rw [← mem_squareCentres, ← mem_squareCentres, hmem]
  decide

/-- Positions `2` and `3` are consecutive square centres in every suffix-special word. -/
lemma IsSuffixSpecial.isSquareCentre_two_three {s : List Bool} (hs : IsSuffixSpecial s) :
    IsSquareCentre 2 s ∧ IsSquareCentre 3 s := by
  have hmem := hs.squareCentres_eq
  rw [← mem_squareCentres, ← mem_squareCentres, hmem]
  decide

/-- Prepending any binary letter to a prefix-special word produces an overlap. -/
theorem not_isOverlapFree_cons_of_isPrefixSpecial {s : List Bool} (hs : IsPrefixSpecial s)
    (a : Bool) : ¬ IsOverlapFree (a :: s) := by
  rw [isPrefixSpecial_iff] at hs
  rcases hs with rfl | rfl <;> cases a <;> decide

/-- Appending any binary letter to a suffix-special word produces an overlap. -/
theorem not_isOverlapFree_append_singleton_of_isSuffixSpecial {s : List Bool}
    (hs : IsSuffixSpecial s) (a : Bool) : ¬ IsOverlapFree (s ++ [a]) := by
  rw [isSuffixSpecial_iff] at hs
  rcases hs with rfl | rfl <;> cases a <;> decide

/-- A prefix-special word can occur in an overlap-free word `w` only as a prefix of `w`. -/
theorem isPrefix_of_isPrefixSpecial_of_infix {s w : List Bool}
    (hw : IsOverlapFree w) (hs : IsPrefixSpecial s) (hinf : s <:+: w) : s <+: w := by
  rcases hinf with ⟨l, r, rfl⟩
  rcases eq_or_ne l [] with rfl | hl
  · exact ⟨r, rfl⟩
  · exfalso
    have hl_rev := exists_cons_of_ne_nil (reverse_ne_nil_iff.mpr hl)
    rcases hl_rev with ⟨a, l', hl'⟩
    have hl_eq : l = l'.reverse ++ [a] := by
      have := congrArg List.reverse hl'
      simpa only [reverse_reverse, reverse_cons] using this
    have hinf_as : a :: s <:+: l ++ s ++ r := ⟨l'.reverse, r, by
      rw [hl_eq]; simp only [singleton_append, append_assoc]⟩
    exact not_isOverlapFree_cons_of_isPrefixSpecial hs a (hw.of_infix hinf_as)

/-- A suffix-special word can occur in an overlap-free word `w` only as a suffix of `w`. -/
theorem isSuffix_of_isSuffixSpecial_of_infix {s w : List Bool}
    (hw : IsOverlapFree w) (hs : IsSuffixSpecial s) (hinf : s <:+: w) : s <:+ w := by
  rw [← reverse_prefix]
  refine isPrefix_of_isPrefixSpecial_of_infix hw.reverse ?_ ?_
  · rwa [isPrefixSpecial_reverse_iff]
  · exact reverse_infix.mpr hinf

/-! ### Extremal family words (`Overlap2021.tex:385–390, 417–423`) -/

/-- The Thue–Morse factor `α_n = infSlice TauCeti.thueMorse 4 (3 * 2 ^ n)` of length `3 * 2 ^ n`
starting after the prefix of length `4` (`Overlap2021.tex:385–390`). -/
def alphaWord (n : ℕ) : List Bool :=
  infSlice TauCeti.thueMorse 4 (3 * 2 ^ n)

/-- Unfolding lemma for `alphaWord`. -/
lemma alphaWord_def (n : ℕ) :
    alphaWord n = infSlice TauCeti.thueMorse 4 (3 * 2 ^ n) := by
  rw [alphaWord]

@[simp, grind =] lemma length_alphaWord (n : ℕ) : (alphaWord n).length = 3 * 2 ^ n := by
  rw [alphaWord_def, length_infSlice]

/-- Indexing into `alphaWord n` reads `TauCeti.thueMorse (4 + j)`. -/
lemma getElem_alphaWord {n j : ℕ} (hj : j < (alphaWord n).length) :
    (alphaWord n)[j] = TauCeti.thueMorse (4 + j) := by
  simp only [alphaWord_def, getElem_infSlice]

/-- Every `alphaWord n` is a contiguous factor of `TauCeti.thueMorse`. -/
lemma isFactorOfInf_alphaWord (n : ℕ) : IsFactorOfInf (alphaWord n) TauCeti.thueMorse := by
  rw [alphaWord_def]; exact isFactorOfInf_infSlice TauCeti.thueMorse 4 (3 * 2 ^ n)

/-- Every `alphaWord n` is overlap-free. -/
theorem isOverlapFree_alphaWord (n : ℕ) : IsOverlapFree (alphaWord n) := by
  rw [alphaWord_def]; exact isOverlapFree_infSlice_thueMorse 4 (3 * 2 ^ n)

/-- Concrete witness `α_1 = 100110` (`Overlap2021.tex:388`). -/
lemma alphaWord_one : alphaWord 1 = [true, false, false, true, true, false] := by
  rw [alphaWord_def, show (3 * 2 ^ 1 : ℕ) = min 6 (16 - 4) by decide,
    ← infSlice_take, ← infPrefix_drop, PaperLib.ThueMorse.infPrefix_thueMorse_sixteen]
  rfl

/-- For every `n ≥ 1`, `alphaWord 1` is a prefix of `alphaWord n`. -/
lemma alphaWord_one_isPrefix {n : ℕ} (hn : 1 ≤ n) : alphaWord 1 <+: alphaWord n := by
  have hle : 3 * 2 ^ 1 ≤ 3 * 2 ^ n :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hn)
  refine ⟨infSlice TauCeti.thueMorse (4 + 3 * 2 ^ 1) (3 * 2 ^ n - 3 * 2 ^ 1), ?_⟩
  rw [alphaWord_def, alphaWord_def, ← infSlice_add, Nat.add_sub_cancel' hle]

/-- For every `n ≥ 1`, `[true, false, false, true]` is a prefix of `alphaWord n`. -/
lemma prefix_one_zero_zero_one_alphaWord {n : ℕ} (hn : 1 ≤ n) :
    [true, false, false, true] <+: alphaWord n := by
  have hpref : [true, false, false, true] <+: alphaWord 1 := by
    rw [alphaWord_one]; exact ⟨[true, false], rfl⟩
  exact hpref.trans (alphaWord_one_isPrefix hn)

/-- The extremal overlap-free word `w_n = [false, false] ++ α_n ++ ᾱ_n` (`Overlap2021.tex:421`),
where `ᾱ_n` drops the last letter of `α_n`. -/
def wStar (n : ℕ) : List Bool :=
  [false, false] ++ alphaWord n ++ (alphaWord n).dropLast

/-- Unfolding lemma for `wStar`. -/
lemma wStar_def (n : ℕ) :
    wStar n = [false, false] ++ alphaWord n ++ (alphaWord n).dropLast := by
  rw [wStar]

/-- For every `n : ℕ`, `wStar n` has odd length `6 * 2 ^ n + 1`. -/
@[simp, grind =] lemma length_wStar (n : ℕ) : (wStar n).length = 6 * 2 ^ n + 1 := by
  have hpos : 0 < 3 * 2 ^ n := Nat.mul_pos (by decide) (pow_pos (by decide) n)
  rw [wStar_def, length_append, length_append, length_cons, length_cons, length_nil,
    length_dropLast, length_alphaWord]
  omega

/-- For `n ≥ 1`, `wStar n` begins with the prefix-special block `001001`. -/
lemma prefix_zero_zero_one_zero_zero_one_wStar {n : ℕ} (hn : 1 ≤ n) :
    [false, false, true, false, false, true] <+: wStar n := by
  rcases prefix_one_zero_zero_one_alphaWord hn with ⟨r, hr⟩
  refine ⟨r ++ (alphaWord n).dropLast, ?_⟩
  rw [wStar_def, ← hr]
  simp only [cons_append, nil_append]

/-- For `n ≥ 1`, `wStar n` begins with a prefix-special prefix of length `6`. -/
lemma isPrefixSpecial_take_six_wStar {n : ℕ} (hn : 1 ≤ n) :
    IsPrefixSpecial ((wStar n).take 6) := by
  rcases prefix_zero_zero_one_zero_zero_one_wStar hn with ⟨r, hr⟩
  rw [← hr, show ([false, false, true, false, false, true] ++ r).take 6 =
    [false, false, true, false, false, true] from by
      simpa only [show (6 : ℕ) = [false, false, true, false, false, true].length by rfl]
        using take_left]
  exact isPrefixSpecial_witness

end Papers.arxiv_2108_04572
