module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jazmín Mantilla, Wilson Olaya-León, and José L. Ramírez, "Palindromic and Colored Superdiagonal
Compositions", arXiv:2101.07733 (v1), https://arxiv.org/abs/2101.07733. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2101_07733.Defs

/-!
# Introductory Palindromic and Superdiagonal Composition Enumerations

Formalization of the cited introductory enumeration formulas and worked examples from Section 1 of
*Palindromic and Colored Superdiagonal Compositions* by Jazmín Mantilla, Wilson Olaya-León, and
José L. Ramírez (`arXiv:2101.07733v1`):

- **Hoggatt--Bicknell enumerations**: total number of palindromic compositions ($2^{\lfloor n/2
  \rfloor}$) and palindromic compositions with parts in $\{1, 2\}$ (interleaved Fibonacci
  sequence).
- **Deutsch et al. enumeration**: number of superdiagonal compositions of $n$ via staircase
  subtraction and subset-counting integer binomial coefficients.
- **Worked $n = 4$ examples**: enumeration of all $8$ compositions of $4$ and the $4$
  palindromic compositions of $4$.

## Main declarations

- `Papers.arxiv_2101_07733.card_filter_isPalindromic`: Hoggatt--Bicknell count $2^{\lfloor n/2
  \rfloor}$.
- `Papers.arxiv_2101_07733.card_filter_isPalindromic_one_or_two`: Hoggatt--Bicknell $\{1, 2\}$-
  part palindromic count.
- `Papers.arxiv_2101_07733.card_filter_isSuperdiagonal_and_length_eq`,
  `Papers.arxiv_2101_07733.card_filter_isSuperdiagonal_eq_sum_Icc`,
  `Papers.arxiv_2101_07733.card_filter_isSuperdiagonal_eq_tsum`: Deutsch et al. superdiagonal
  enumeration.
- `Papers.arxiv_2101_07733.compositionsFourList`,
  `Papers.arxiv_2101_07733.univ_composition_four_eq`,
  `Papers.arxiv_2101_07733.card_filter_isPalindromic_four`,
  `Papers.arxiv_2101_07733.card_nColorComposition_four`,
  `Papers.arxiv_2101_07733.coloredSuperdiagCount_four`,
  `Papers.arxiv_2101_07733.filter_isSuperdiagonal_nColorComposition_four_eq`: worked $n = 4$
  checks.

## Source correspondence

Source file: `PalindromicSuperDiagonal.tex` (`arXiv:2101.07733v1`):

- Section 1 (Equation (1), lines 86--117): `compositionsFourList`, `univ_composition_four_eq`,
  `card_filter_isPalindromic_four`, `card_filter_isPalindromic`,
  `card_filter_isPalindromic_one_or_two`, `card_filter_isPalindromic_one_or_two_first_13`,
  `card_nColorComposition_four`, `coloredSuperdiagCount_four`,
  `filter_isSuperdiagonal_nColorComposition_four_eq`.
- Section 1 (lines 100--101): `card_filter_isSuperdiagonal_and_length_eq`,
  `summable_ite_one_le_superdiagChoose`, `card_filter_isSuperdiagonal_eq_sum_Icc`,
  `hasSum_ite_one_le_superdiagChoose`, `card_filter_isSuperdiagonal_eq_tsum`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_07733

/-! ### 1. Hoggatt--Bicknell Palindromic Enumerations -/

private def padEnds {m : ℕ} (k : ℕ) (hk : 0 < k) (d : Composition m) :
    Composition (m + 2 * k) where
  blocks := k :: (d.blocks ++ [k])
  blocks_pos {x} hx := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact hk
    · exact d.blocks_pos hx
    · exact hk
  blocks_sum := by
    simp only [List.sum_cons, List.sum_append, List.sum_nil, d.blocks_sum]
    omega

private lemma isPalindromic_padEnds {m : ℕ} (k : ℕ) (hk : 0 < k) {d : Composition m}
    (hd : IsPalindromic d) : IsPalindromic (padEnds k hk d) := by
  rw [isPalindromic_iff_blocks_palindrome] at hd ⊢
  exact List.Palindrome.cons_concat k hd

private def incEndsList : List ℕ → List ℕ
  | [] => [2]
  | [x] => [x + 2]
  | x :: y :: xs =>
      (x + 1) :: ((y :: xs).dropLast ++ [(y :: xs).getLast (List.cons_ne_nil y xs) + 1])

private lemma incEndsList_pos : ∀ {l : List ℕ}, (∀ {x}, x ∈ l → 0 < x) →
    ∀ {x}, x ∈ incEndsList l → 0 < x
  | [], _, x, hx => by
    simp only [incEndsList, List.mem_singleton] at hx
    omega
  | [a], _, x, hx => by
    simp only [incEndsList, List.mem_singleton] at hx
    omega
  | a :: b :: xs, hpos, x, hx => by
    simp only [incEndsList, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · omega
    · have hmem : x ∈ b :: xs := by
        rw [← List.dropLast_append_getLast (List.cons_ne_nil b xs)]
        exact List.mem_append_left _ hx
      exact hpos (List.mem_cons_of_mem a hmem)
    · omega

private lemma incEndsList_sum : ∀ l : List ℕ, (incEndsList l).sum = l.sum + 2
  | [] => rfl
  | [a] => by simp [incEndsList]
  | a :: b :: xs => by
    have hsplit : ((b :: xs).dropLast ++ [(b :: xs).getLast (List.cons_ne_nil b xs)]).sum =
        (b :: xs).sum := by
      rw [List.dropLast_append_getLast (List.cons_ne_nil b xs)]
    simp only [List.sum_append, List.sum_cons, List.sum_nil] at hsplit
    simp only [incEndsList, List.sum_cons, List.sum_append, List.sum_nil]
    omega

private lemma dropLast_cons_append_singleton (a : ℕ) :
    ∀ (x : ℕ) (xs : List ℕ), (x :: (xs ++ [a])).dropLast = x :: xs
  | _, [] => rfl
  | x, y :: ys => congrArg (x :: ·) (dropLast_cons_append_singleton a y ys)

private lemma getLast_cons_append_singleton (a : ℕ) :
    ∀ (x : ℕ) (xs : List ℕ) (h : x :: (xs ++ [a]) ≠ []), (x :: (xs ++ [a])).getLast h = a
  | _, [], _ => rfl
  | _, y :: ys, _ => getLast_cons_append_singleton a y ys (List.cons_ne_nil y _)

private lemma incEndsList_cons_concat (a : ℕ) :
    ∀ mid : List ℕ, incEndsList (a :: (mid ++ [a])) = (a + 1) :: (mid ++ [a + 1])
  | [] => rfl
  | x :: xs => by
    simp only [List.cons_append, incEndsList, List.cons.injEq, true_and]
    rw [dropLast_cons_append_singleton, getLast_cons_append_singleton]
    rfl

private lemma incEndsList_palindrome {l : List ℕ} (hl : l.Palindrome) :
    (incEndsList l).Palindrome := by
  rcases hl with _ | ⟨x⟩ | @⟨x, mid, hmid⟩
  · exact List.Palindrome.singleton 2
  · exact List.Palindrome.singleton (x + 2)
  · rw [incEndsList_cons_concat]
    exact List.Palindrome.cons_concat (x + 1) hmid

private lemma incEndsList_inj {l₁ l₂ : List ℕ}
    (h₁ : ∀ {x}, x ∈ l₁ → 0 < x) (h₂ : ∀ {x}, x ∈ l₂ → 0 < x)
    (heq : incEndsList l₁ = incEndsList l₂) : l₁ = l₂ := by
  match l₁, l₂ with
  | [], [] => rfl
  | [], [b] =>
    have hb : 0 < b := h₂ (by simp)
    simp only [incEndsList, List.cons.injEq, and_true] at heq
    omega
  | [], b :: c :: ys => simp [incEndsList] at heq
  | [a], [] =>
    have ha : 0 < a := h₁ (by simp)
    simp only [incEndsList, List.cons.injEq, and_true] at heq
    omega
  | [a], [b] =>
    simp only [incEndsList, List.cons.injEq, and_true] at heq
    congr 1; omega
  | [a], b :: c :: ys => simp [incEndsList] at heq
  | a :: b :: xs, [] => simp [incEndsList] at heq
  | a :: b :: xs, [c] => simp [incEndsList] at heq
  | a :: b :: xs, c :: d :: ys =>
    simp only [incEndsList, List.cons.injEq] at heq
    rcases heq with ⟨hac, htail⟩
    have hdrop : (b :: xs).dropLast = (d :: ys).dropLast :=
      List.append_inj_left' htail rfl
    have hlast : (b :: xs).getLast (List.cons_ne_nil b xs) + 1 =
        (d :: ys).getLast (List.cons_ne_nil d ys) + 1 := by
      have := List.append_inj_right' htail rfl
      simpa using this
    have hlast' : (b :: xs).getLast (List.cons_ne_nil b xs) =
        (d :: ys).getLast (List.cons_ne_nil d ys) := by omega
    have hbd : b :: xs = d :: ys := by
      rw [← List.dropLast_append_getLast (List.cons_ne_nil b xs),
        ← List.dropLast_append_getLast (List.cons_ne_nil d ys), hdrop, hlast']
    have ha : a = c := by omega
    rw [ha, hbd]

private def incEnds {n : ℕ} (d : Composition n) : Composition (n + 2) where
  blocks := incEndsList d.blocks
  blocks_pos hx := incEndsList_pos d.blocks_pos hx
  blocks_sum := by rw [incEndsList_sum, d.blocks_sum]

private lemma card_filter_isPalindromic_add_two (m : ℕ) :
    #{c : Composition (m + 2) | IsPalindromic c} =
      #{c : Composition m | IsPalindromic c} + #{c : Composition m | IsPalindromic c} := by
  let S2 : Finset (Composition (m + 2)) := {c : Composition (m + 2) | IsPalindromic c}
  let S0 : Finset (Composition m) := {c : Composition m | IsPalindromic c}
  change #S2 = #S0 + #S0
  let f1 : Composition m → Composition (m + 2) := fun d ↦ padEnds 1 (by omega) d
  let f2 : Composition m → Composition (m + 2) := incEnds
  have hf1_inj : Function.Injective f1 := by
    intro d₁ d₂ h
    ext1
    have hb : (f1 d₁).blocks = (f1 d₂).blocks := congrArg Composition.blocks h
    simp only [f1, padEnds, List.cons.injEq, true_and] at hb
    exact List.append_inj_left' hb rfl
  have hf2_inj : Function.Injective f2 := by
    intro d₁ d₂ h
    exact Composition.ext
      (incEndsList_inj d₁.blocks_pos d₂.blocks_pos (congrArg Composition.blocks h))
  have hdisj : Disjoint (S0.image f1) (S0.image f2) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases Finset.mem_image.mp hc1 with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨d₂, _, h2⟩
    have hb : (f1 d₁).blocks = (f2 d₂).blocks := congrArg Composition.blocks h2.symm
    cases hd₂ : d₂.blocks with
    | nil => simp [f1, f2, padEnds, incEnds, hd₂, incEndsList] at hb
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [f1, f2, padEnds, incEnds, hd₂, incEndsList, List.cons.injEq] at hb
        omega
      | cons b xs =>
        have ha : 0 < a := d₂.blocks_pos (by rw [hd₂]; simp)
        simp only [f1, f2, padEnds, incEnds, hd₂, incEndsList, List.cons.injEq] at hb
        omega
  have hunion : S2 = S0.image f1 ∪ S0.image f2 := by
    ext c
    simp only [S2, S0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hpal
      have hpal' : c.blocks.Palindrome := isPalindromic_iff_blocks_palindrome.mp hpal
      rcases c with ⟨bl, hpos, hsum⟩
      dsimp at hpal'
      rcases hpal' with _ | ⟨x⟩ | @⟨x, mid, hmid⟩
      · simp at hsum
      · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        right
        by_cases hm0 : m = 0
        · let d : Composition m := ⟨[], by simp, by simp [hm0]⟩
          refine ⟨d, isPalindromic_iff_blocks_palindrome.mpr List.Palindrome.nil, ?_⟩
          ext1
          simp [f2, incEnds, incEndsList, d, hsum, hm0]
        · let d : Composition m := ⟨[m], fun {y} hy ↦ by simp at hy; omega, by simp⟩
          refine ⟨d, isPalindromic_iff_blocks_palindrome.mpr (List.Palindrome.singleton m), ?_⟩
          ext1
          simp [f2, incEnds, incEndsList, d, hsum]
      · have hx_pos : 0 < x := hpos (by simp)
        simp only [List.sum_cons, List.sum_append, List.sum_nil] at hsum
        by_cases hx1 : x = 1
        · left
          let d : Composition m := ⟨mid, fun {y} hy ↦ hpos (by simp [hy]), by omega⟩
          refine ⟨d, isPalindromic_iff_blocks_palindrome.mpr hmid, ?_⟩
          ext1
          simp [f1, padEnds, d, hx1]
        · right
          let d : Composition m :=
            ⟨(x - 1) :: (mid ++ [x - 1]),
              fun {y} hy ↦ by
                simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
                rcases hy with rfl | hy | rfl
                · omega
                · exact hpos (by simp [hy])
                · omega,
              by simp only [List.sum_cons, List.sum_append, List.sum_nil]; omega⟩
          refine ⟨d, isPalindromic_iff_blocks_palindrome.mpr
            (List.Palindrome.cons_concat (x - 1) hmid), ?_⟩
          ext1
          simp only [f2, incEnds, d]
          rw [incEndsList_cons_concat]
          have hxm : x - 1 + 1 = x := by omega
          rw [hxm]
    · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
      · exact isPalindromic_padEnds 1 (by omega) hd
      · rw [isPalindromic_iff_blocks_palindrome] at hd ⊢
        exact incEndsList_palindrome hd
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf1_inj,
    Finset.card_image_of_injective _ hf2_inj]

/-- Hoggatt--Bicknell enumeration of palindromic compositions: the number of palindromic
compositions of `n` equals `2 ^ (n / 2)`. -/
theorem card_filter_isPalindromic (n : ℕ) :
    #{c : Composition n | IsPalindromic c} = 2 ^ (n / 2) := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      have huniv : ({c : Composition 0 | IsPalindromic c} : Finset (Composition 0)) =
          {Composition.ones 0} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; exact c.eq_ones_iff_le_length.mpr (Nat.zero_le _)
        · rintro rfl; exact isPalindromic_ones 0
      rw [huniv, Finset.card_singleton]; rfl
    | 1 =>
      have huniv : ({c : Composition 1 | IsPalindromic c} : Finset (Composition 1)) =
          {Composition.ones 1} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; exact c.eq_ones_iff_le_length.mpr (c.length_pos_of_pos Nat.one_pos)
        · rintro rfl; exact isPalindromic_ones 1
      rw [huniv, Finset.card_singleton]; rfl
    | k + 2 =>
      rw [card_filter_isPalindromic_add_two, ih k (by omega),
        show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ]
      omega

private def oneTwoPalCount (n : ℕ) : ℕ :=
  #{c : Composition n | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2}

private lemma oneTwoPalCount_add_four (n : ℕ) :
    oneTwoPalCount (n + 4) = oneTwoPalCount (n + 2) + oneTwoPalCount n := by
  let S4 : Finset (Composition (n + 4)) :=
    {c : Composition (n + 4) | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2}
  let S2 : Finset (Composition (n + 2)) :=
    {c : Composition (n + 2) | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2}
  let S0 : Finset (Composition n) :=
    {c : Composition n | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2}
  change #S4 = #S2 + #S0
  let f1 : Composition (n + 2) → Composition (n + 4) := fun d ↦
    (padEnds 1 (by omega) d).cast (by omega)
  let f2 : Composition n → Composition (n + 4) := fun d ↦
    (padEnds 2 (by omega) d).cast (by omega)
  have hf1_inj : Function.Injective f1 := by
    intro d₁ d₂ h
    ext1
    have hb : (f1 d₁).blocks = (f1 d₂).blocks := congrArg Composition.blocks h
    simp only [f1, Composition.cast_blocks, padEnds, List.cons.injEq, true_and] at hb
    exact List.append_inj_left' hb rfl
  have hf2_inj : Function.Injective f2 := by
    intro d₁ d₂ h
    ext1
    have hb : (f2 d₁).blocks = (f2 d₂).blocks := congrArg Composition.blocks h
    simp only [f2, Composition.cast_blocks, padEnds, List.cons.injEq, true_and] at hb
    exact List.append_inj_left' hb rfl
  have hdisj : Disjoint (S2.image f1) (S0.image f2) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rcases Finset.mem_image.mp hc1 with ⟨d₁, _, rfl⟩
    rcases Finset.mem_image.mp hc2 with ⟨d₂, _, h2⟩
    have hb : (f2 d₂).blocks = (f1 d₁).blocks := congrArg Composition.blocks h2
    simp [f1, f2, padEnds] at hb
  have hunion : S4 = S2.image f1 ∪ S0.image f2 := by
    ext c
    simp only [S4, S2, S0, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hpal, hmem⟩
      have hpal' : c.blocks.Palindrome := isPalindromic_iff_blocks_palindrome.mp hpal
      rcases c with ⟨bl, hpos, hsum⟩
      dsimp at hpal' hmem
      rcases hpal' with _ | ⟨x⟩ | @⟨x, mid, hmid_pal⟩
      · simp at hsum
      · have hx := hmem x (by simp)
        simp only [List.sum_cons, List.sum_nil] at hsum
        omega
      · have hx : x = 1 ∨ x = 2 := hmem x (by simp)
        have hmid_pos : ∀ {y}, y ∈ mid → 0 < y := fun hy ↦ hpos (by simp [hy])
        have hmid_mem : ∀ y ∈ mid, y = 1 ∨ y = 2 := fun y hy ↦ hmem y (by simp [hy])
        simp only [List.sum_cons, List.sum_append, List.sum_nil] at hsum
        rcases hx with rfl | rfl
        · left
          let d : Composition (n + 2) := ⟨mid, hmid_pos, by omega⟩
          refine ⟨d, ⟨isPalindromic_iff_blocks_palindrome.mpr hmid_pal, hmid_mem⟩, ?_⟩
          ext1
          simp [f1, padEnds, d]
        · right
          let d : Composition n := ⟨mid, hmid_pos, by omega⟩
          refine ⟨d, ⟨isPalindromic_iff_blocks_palindrome.mpr hmid_pal, hmid_mem⟩, ?_⟩
          ext1
          simp [f2, padEnds, d]
    · rintro (⟨d, ⟨hd_pal, hd_mem⟩, rfl⟩ | ⟨d, ⟨hd_pal, hd_mem⟩, rfl⟩)
      · refine ⟨(isPalindromic_cast _ _).mpr (isPalindromic_padEnds 1 (by omega) hd_pal), ?_⟩
        intro y hy
        simp only [f1, Composition.cast_blocks, padEnds, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false] at hy
        rcases hy with rfl | hy | rfl
        · exact Or.inl rfl
        · exact hd_mem y hy
        · exact Or.inl rfl
      · refine ⟨(isPalindromic_cast _ _).mpr (isPalindromic_padEnds 2 (by omega) hd_pal), ?_⟩
        intro y hy
        simp only [f2, Composition.cast_blocks, padEnds, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false] at hy
        rcases hy with rfl | hy | rfl
        · exact Or.inr rfl
        · exact hd_mem y hy
        · exact Or.inr rfl
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf1_inj,
    Finset.card_image_of_injective _ hf2_inj]

private lemma oneTwoPalCount_zero : oneTwoPalCount 0 = 1 := by
  have huniv : ({c : Composition 0 | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2} :
      Finset (Composition 0)) = {Composition.ones 0} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; exact c.eq_ones_iff_le_length.mpr (Nat.zero_le _)
    · rintro rfl; exact ⟨isPalindromic_ones 0, by simp⟩
  change #{c : Composition 0 | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2} = 1
  rw [huniv, Finset.card_singleton]

private lemma oneTwoPalCount_one : oneTwoPalCount 1 = 1 := by
  have huniv : ({c : Composition 1 | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2} :
      Finset (Composition 1)) = {Composition.ones 1} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; exact c.eq_ones_iff_le_length.mpr (c.length_pos_of_pos Nat.one_pos)
    · rintro rfl; exact ⟨isPalindromic_ones 1, by simp [Composition.ones_blocks]⟩
  change #{c : Composition 1 | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2} = 1
  rw [huniv, Finset.card_singleton]

private lemma oneTwoPalCount_two : oneTwoPalCount 2 = 2 := by
  change #{c : Composition 2 | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2} = 2
  have heq : ({c : Composition 2 | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2} :
      Finset (Composition 2)) =
      ({c : Composition 2 | IsPalindromic c} : Finset (Composition 2)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro _ x hx
    have h1 := c.one_le_blocks hx
    have h2 := c.blocks_le hx
    omega
  rw [heq, card_filter_isPalindromic]
  norm_num

private lemma oneTwoPalCount_three : oneTwoPalCount 3 = 1 := by
  let c₁ : Composition 3 := Composition.ones 3
  let c₂ : Composition 3 := Composition.single 3 (by omega)
  have hne : c₁ ≠ c₂ := by
    intro h
    have hlen := congrArg Composition.length h
    simp [c₁, c₂] at hlen
  have hpal : ({c : Composition 3 | IsPalindromic c} : Finset (Composition 3)) = {c₁, c₂} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hc with rfl | rfl
      · exact isPalindromic_ones 3
      · exact isPalindromic_single (by omega)
    · rw [card_filter_isPalindromic, Finset.card_pair hne]
      norm_num
  have hfilt : ({c : Composition 3 | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2} :
      Finset (Composition 3)) = {c₁} := by
    ext c
    have hmem : c ∈ ({c : Composition 3 | IsPalindromic c} : Finset (Composition 3)) ↔
        c = c₁ ∨ c = c₂ := by
      rw [hpal]
      simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hb⟩
      rcases hmem.mp hp with rfl | rfl
      · rfl
      · exfalso
        have h3 := hb 3 (by simp [c₂])
        omega
    · rintro rfl
      exact ⟨isPalindromic_ones 3, fun x hx ↦ Or.inl (by simpa [c₁] using hx)⟩
  change #{c : Composition 3 | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2} = 1
  rw [hfilt, Finset.card_singleton]

/-- Hoggatt--Bicknell enumeration of palindromic compositions with parts in `{1, 2}`: their count
is the interleaved Fibonacci sequence (`F_{n/2 + 2}` for even `n`, `F_{(n + 1)/2}` for odd `n`). -/
theorem card_filter_isPalindromic_one_or_two (n : ℕ) :
    #{c : Composition n | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2} =
      if Even n then Nat.fib (n / 2 + 2) else Nat.fib ((n + 1) / 2) := by
  change oneTwoPalCount n = _
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => exact oneTwoPalCount_zero
    | 1 => exact oneTwoPalCount_one
    | 2 => exact oneTwoPalCount_two
    | 3 => exact oneTwoPalCount_three
    | k + 4 =>
      rw [oneTwoPalCount_add_four, ih (k + 2) (by omega), ih k (by omega)]
      rcases k.even_or_odd with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have he0 : Even (r + r) := ⟨r, rfl⟩
        have he2 : Even (r + r + 2) := ⟨r + 1, by omega⟩
        have he4 : Even (r + r + 4) := ⟨r + 2, by omega⟩
        simp only [he0, he2, he4, ↓reduceIte]
        have hd0 : (r + r) / 2 + 2 = r + 2 := by omega
        have hd2 : (r + r + 2) / 2 + 2 = r + 2 + 1 := by omega
        have hd4 : (r + r + 4) / 2 + 2 = r + 2 + 2 := by omega
        rw [hd0, hd2, hd4, Nat.fib_add_two (n := r + 2)]
        omega
      · have ho0 : ¬ Even (2 * r + 1) := Nat.not_even_iff_odd.mpr ⟨r, rfl⟩
        have ho2 : ¬ Even (2 * r + 1 + 2) := Nat.not_even_iff_odd.mpr ⟨r + 1, by omega⟩
        have ho4 : ¬ Even (2 * r + 1 + 4) := Nat.not_even_iff_odd.mpr ⟨r + 2, by omega⟩
        simp only [ho0, ho2, ho4, ↓reduceIte]
        have hd0 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
        have hd2 : (2 * r + 1 + 2 + 1) / 2 = r + 1 + 1 := by omega
        have hd4 : (2 * r + 1 + 4 + 1) / 2 = r + 1 + 2 := by omega
        rw [hd0, hd2, hd4, Nat.fib_add_two (n := r + 1)]
        omega

/-- Initial 13 terms ($0 \le n \le 12$) of the `{1, 2}`-part palindromic composition count,
forming the interleaved Fibonacci sequence `1, 1, 2, 1, 3, 2, 5, 3, 8, 5, 13, 8, 21`. -/
theorem card_filter_isPalindromic_one_or_two_first_13 :
    List.ofFn (fun i : Fin 13 ↦
      #{c : Composition i | IsPalindromic c ∧ ∀ x ∈ c.blocks, x = 1 ∨ x = 2}) =
      [1, 1, 2, 1, 3, 2, 5, 3, 8, 5, 13, 8, 21] := by
  simp_rw [card_filter_isPalindromic_one_or_two]
  decide

/-! ### 2. Deutsch et al. Superdiagonal Enumeration -/

private def consOne {n : ℕ} (d : Composition n) : Composition (n + 1) where
  blocks := 1 :: d.blocks
  blocks_pos {x} hx := by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.one_pos
    · exact d.blocks_pos hx
  blocks_sum := by
    simp only [List.sum_cons, d.blocks_sum]
    omega

private lemma consOne_injective (n : ℕ) : Function.Injective (@consOne n) := by
  intro d₁ d₂ heq
  have hb := congrArg Composition.blocks heq
  simp only [consOne, List.cons.injEq, true_and] at hb
  exact Composition.ext hb

private lemma blocks_ne_nil_of_succ {m : ℕ} (d : Composition (m + 1)) : d.blocks ≠ [] := by
  intro h
  have hsum := d.blocks_sum
  rw [h, List.sum_nil] at hsum
  omega

private def incHead {m : ℕ} (d : Composition (m + 1)) : Composition (m + 2) where
  blocks := match d.blocks with
    | [] => [m + 2]
    | a :: tl => (a + 1) :: tl
  blocks_pos {x} hx := by
    cases h : d.blocks with
    | nil => exact absurd h (blocks_ne_nil_of_succ d)
    | cons a tl =>
      rw [h] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact d.blocks_pos (by rw [h]; exact List.mem_cons_of_mem a hx)
  blocks_sum := by
    cases h : d.blocks with
    | nil => simp
    | cons a tl =>
      have hsum := d.blocks_sum
      rw [h, List.sum_cons] at hsum
      simp only [List.sum_cons]
      omega

private lemma incHead_blocks {m : ℕ} {d : Composition (m + 1)} {a : ℕ} {tl : List ℕ}
    (h : d.blocks = a :: tl) : (incHead d).blocks = (a + 1) :: tl := by
  simp [incHead, h]

private lemma incHead_length {m : ℕ} (d : Composition (m + 1)) :
    (incHead d).length = d.length := by
  cases h : d.blocks with
  | nil => exact absurd h (blocks_ne_nil_of_succ d)
  | cons a tl => simp [Composition.length, incHead, h]

private lemma incHead_injective (m : ℕ) : Function.Injective (@incHead m) := by
  intro d₁ d₂ heq
  have hb := congrArg Composition.blocks heq
  cases h₁ : d₁.blocks with
  | nil => exact absurd h₁ (blocks_ne_nil_of_succ d₁)
  | cons a₁ tl₁ =>
    cases h₂ : d₂.blocks with
    | nil => exact absurd h₂ (blocks_ne_nil_of_succ d₂)
    | cons a₂ tl₂ =>
      rw [incHead_blocks h₁, incHead_blocks h₂] at hb
      injection hb with ha htl
      ext1
      rw [h₁, h₂, htl]
      congr 1
      omega

private lemma consOne_ne_incHead {m : ℕ} (d₁ d₂ : Composition (m + 1)) :
    consOne d₁ ≠ incHead d₂ := by
  intro heq
  have hb := congrArg Composition.blocks heq
  cases h₂ : d₂.blocks with
  | nil => exact absurd h₂ (blocks_ne_nil_of_succ d₂)
  | cons a₂ tl₂ =>
    have ha₂ : 0 < a₂ := d₂.blocks_pos (by rw [h₂]; simp)
    rw [incHead_blocks h₂] at hb
    simp only [consOne, List.cons.injEq] at hb
    omega

private lemma card_filter_length_eq_choose_succ :
    ∀ (m j : ℕ), #{c : Composition (m + 1) | c.length = j + 1} = m.choose j
  | 0, j => by
    rcases j with _ | j
    · have heq : ({c : Composition 1 | c.length = 1} : Finset (Composition 1)) =
          {Composition.ones 1} := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _
          exact c.eq_ones_iff_le_length.mpr (c.length_pos_of_pos Nat.one_pos)
        · rintro rfl
          simp
      rw [heq, Finset.card_singleton, Nat.choose_zero_right]
    · have heq : ({c : Composition 1 | c.length = j + 2} : Finset (Composition 1)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro c _ h
        have hle := c.length_le
        omega
      rw [heq, Finset.card_empty, Nat.choose_eq_zero_of_lt (Nat.succ_pos j)]
  | m + 1, 0 => by
    have heq : ({c : Composition (m + 2) | c.length = 1} : Finset (Composition (m + 2))) =
        {Composition.single (m + 2) (by omega)} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hlen
        ext1
        cases h : c.blocks with
        | nil => simp [Composition.length, h] at hlen
        | cons a tl =>
          cases tl with
          | nil =>
            have hsum := c.blocks_sum
            rw [h, List.sum_cons, List.sum_nil, add_zero] at hsum
            simp [Composition.single, hsum]
          | cons b tl' => simp [Composition.length, h] at hlen
      · rintro rfl
        simp
    rw [heq, Finset.card_singleton, Nat.choose_zero_right]
  | m + 1, j + 1 => by
    let S : Finset (Composition (m + 2)) := {c : Composition (m + 2) | c.length = j + 2}
    let S₁ : Finset (Composition (m + 1)) := {d : Composition (m + 1) | d.length = j + 1}
    let S₂ : Finset (Composition (m + 1)) := {d : Composition (m + 1) | d.length = j + 2}
    change #S = (m + 1).choose (j + 1)
    have hdisj : Disjoint (S₁.image consOne) (S₂.image incHead) := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rcases Finset.mem_image.mp hc₁ with ⟨d₁, _, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨d₂, _, h2⟩
      exact consOne_ne_incHead d₁ d₂ h2.symm
    have hunion : S = S₁.image consOne ∪ S₂.image incHead := by
      ext c
      simp only [S, S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hlen
        cases h : c.blocks with
        | nil => simp [Composition.length, h] at hlen
        | cons a tl =>
          have ha_pos : 0 < a := c.blocks_pos (by rw [h]; simp)
          have hsum := c.blocks_sum
          rw [h, List.sum_cons] at hsum
          have htl_len : tl.length = j + 1 := by
            simp [Composition.length, h] at hlen
            omega
          by_cases ha1 : a = 1
          · left
            let d : Composition (m + 1) :=
              ⟨tl, fun {x} hx ↦ c.blocks_pos (by rw [h]; exact List.mem_cons_of_mem a hx),
                by omega⟩
            refine ⟨d, htl_len, ?_⟩
            ext1
            simp [consOne, d, h, ha1]
          · right
            let d : Composition (m + 1) :=
              ⟨(a - 1) :: tl, fun {x} hx ↦ by
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx
                · omega
                · exact c.blocks_pos (by rw [h]; exact List.mem_cons_of_mem a hx),
                by simp only [List.sum_cons]; omega⟩
            refine ⟨d, by simp [Composition.length, d, htl_len], ?_⟩
            ext1
            rw [incHead_blocks (a := a - 1) (tl := tl) rfl, h]
            congr 1
            omega
      · rintro (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩)
        · simp only [Composition.length, consOne, List.length_cons]
          exact congrArg (· + 1) hd
        · rw [incHead_length, hd]
    rw [hunion, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (consOne_injective (m + 1)),
      Finset.card_image_of_injective _ (incHead_injective m),
      card_filter_length_eq_choose_succ m j,
      card_filter_length_eq_choose_succ m (j + 1),
      Nat.choose_succ_succ]

private lemma card_filter_length_eq_choose {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    #{c : Composition n | c.length = k} = (n - 1).choose (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact card_filter_length_eq_choose_succ m j

private lemma sum_fin_val_eq_choose_two : ∀ k : ℕ, (∑ i : Fin k, (i : ℕ)) = k.choose 2
  | 0 => rfl
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_val_eq_choose_two k, Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]

private def unshiftSuperdiagonal {n k : ℕ} (c : Composition n)
    (hc : IsSuperdiagonal c) (hlen : c.length = k) : Composition (n - k.choose 2) where
  blocks := List.ofFn fun i : Fin c.length ↦ c.blocksFun i - (i : ℕ)
  blocks_pos {x} hx := by
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    have hi := isSuperdiagonal_iff.mp hc i
    omega
  blocks_sum := by
    rw [List.sum_ofFn]
    have hadd : (∑ i : Fin c.length, (c.blocksFun i - (i : ℕ))) +
        (∑ i : Fin c.length, (i : ℕ)) = ∑ i : Fin c.length, c.blocksFun i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := isSuperdiagonal_iff.mp hc i
      omega
    rw [sum_fin_val_eq_choose_two, c.sum_blocksFun] at hadd
    have hch : c.length.choose 2 = k.choose 2 := by rw [hlen]
    omega

private def shiftToSuperdiagonal {n k : ℕ} (hle : k.choose 2 ≤ n)
    (d : Composition (n - k.choose 2)) (hlen : d.length = k) : Composition n where
  blocks := List.ofFn fun i : Fin d.length ↦ d.blocksFun i + (i : ℕ)
  blocks_pos {x} hx := by
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩
    have hi := d.one_le_blocksFun i
    omega
  blocks_sum := by
    rw [List.sum_ofFn, Finset.sum_add_distrib, d.sum_blocksFun,
      sum_fin_val_eq_choose_two, hlen]
    omega

/-- Deutsch et al. enumeration of `k`-part superdiagonal compositions: for `1 ≤ n`, the number of
superdiagonal compositions of `n` with `k` parts equals
`subsetChoose (n - k.choose 2 - 1) (k - 1)` for `1 ≤ k`, and `0` for `k = 0`. -/
theorem card_filter_isSuperdiagonal_and_length_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    #{c : Composition n | IsSuperdiagonal c ∧ c.length = k} =
      if 1 ≤ k then subsetChoose ((n : ℤ) - (k.choose 2 : ℤ) - 1) (k - 1) else 0 := by
  have hchoose : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]
  split_ifs with hk
  · by_cases hlt : n < (k + 1).choose 2
    · have hlhs : #{c : Composition n | IsSuperdiagonal c ∧ c.length = k} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c _ ⟨hc, hlen⟩
        have hle := choose_succ_two_le_of_isSuperdiagonal hc
        rw [hlen] at hle
        omega
      rw [hlhs, subsetChoose_of_lt]
      omega
    · push Not at hlt
      have hkle : k.choose 2 + k ≤ n := by omega
      have hpos_sub : 1 ≤ n - k.choose 2 := by omega
      have hbij : #{c : Composition n | IsSuperdiagonal c ∧ c.length = k} =
          #{d : Composition (n - k.choose 2) | d.length = k} := by
        refine Finset.card_bij
          (fun c hc ↦ unshiftSuperdiagonal c
            (Finset.mem_filter.mp hc).2.1 (Finset.mem_filter.mp hc).2.2) ?_ ?_ ?_
        · intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          simp [unshiftSuperdiagonal, Composition.length, hc.2]
        · intro c₁ hc₁ c₂ hc₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          have hb : (unshiftSuperdiagonal c₁ hc₁.1 hc₁.2).blocks =
              (unshiftSuperdiagonal c₂ hc₂.1 hc₂.2).blocks :=
            congrArg Composition.blocks heq
          ext1
          rw [← c₁.ofFn_blocksFun, ← c₂.ofFn_blocksFun]
          apply List.ext_getElem
          · simp [hc₁.2, hc₂.2]
          · intro i hi₁ hi₂
            simp only [List.length_ofFn] at hi₁ hi₂
            have hget := congrArg (fun l ↦ l[i]?.getD 0) hb
            simp only [unshiftSuperdiagonal, List.getElem?_ofFn, hi₁, hi₂, ↓reduceDIte,
              Option.getD_some] at hget
            have hle₁ := isSuperdiagonal_iff.mp hc₁.1 ⟨i, hi₁⟩
            have hle₂ := isSuperdiagonal_iff.mp hc₂.1 ⟨i, hi₂⟩
            dsimp at hle₁ hle₂
            simp only [List.getElem_ofFn]
            omega
        · intro d hd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
          let c := shiftToSuperdiagonal (by omega : k.choose 2 ≤ n) d hd
          have hc_len : c.length = k := by
            simp [c, shiftToSuperdiagonal, Composition.length, hd]
          have hc_sup : IsSuperdiagonal c := by
            rw [isSuperdiagonal_iff_blocks_getElem]
            intro i hi
            simp only [c, shiftToSuperdiagonal, List.length_ofFn] at hi
            simp only [c, shiftToSuperdiagonal, List.getElem_ofFn]
            have h1 := d.one_le_blocksFun ⟨i, hi⟩
            omega
          refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_sup, hc_len⟩, ?_⟩
          ext1
          rw [← d.ofFn_blocksFun]
          apply List.ext_getElem
          · simp [unshiftSuperdiagonal, hc_len, hd]
          · intro i hi₁ hi₂
            simp only [unshiftSuperdiagonal, List.getElem_ofFn, c, shiftToSuperdiagonal,
              Composition.blocksFun, List.get_eq_getElem]
            dsimp
            omega
      rw [hbij, card_filter_length_eq_choose hpos_sub hk]
      have hcast : ((n : ℤ) - (k.choose 2 : ℤ) - 1) = ((n - k.choose 2 - 1 : ℕ) : ℤ) := by
        omega
      rw [hcast, subsetChoose_natCast]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ ⟨_, hlen⟩
    have hpos := c.length_pos_of_pos hn
    omega

/-- The Deutsch et al. summand `k ↦ if 1 ≤ k then subsetChoose (n - k.choose 2 - 1) (k - 1) else 0`
is summable for every `n : ℕ`. -/
theorem summable_ite_one_le_superdiagChoose (n : ℕ) :
    Summable (fun k : ℕ ↦
      if 1 ≤ k then subsetChoose ((n : ℤ) - (k.choose 2 : ℤ) - 1) (k - 1) else 0) := by
  refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
  split_ifs with hk1
  · exact subsetChoose_of_lt (by omega)
  · rfl

/-- For `1 ≤ n`, the total number of superdiagonal compositions of `n` equals the finite sum
$\sum_{k=1}^n \binom{n - \binom{k}{2} - 1}{k - 1}$. -/
theorem card_filter_isSuperdiagonal_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) :
    #{c : Composition n | IsSuperdiagonal c} =
      ∑ k ∈ Finset.Icc 1 n, subsetChoose ((n : ℤ) - (k.choose 2 : ℤ) - 1) (k - 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Composition.length) (t := Finset.Icc 1 n)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Finset.filter_filter, card_filter_isSuperdiagonal_and_length_eq hn k]
    simp [hk.1]
  · intro c _
    exact Finset.mem_Icc.mpr ⟨c.length_pos_of_pos hn, c.length_le⟩

/-- For `1 ≤ n`, the Deutsch et al. summand has sum equal to the total number of superdiagonal
compositions of `n`. -/
theorem hasSum_ite_one_le_superdiagChoose {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦
      if 1 ≤ k then subsetChoose ((n : ℤ) - (k.choose 2 : ℤ) - 1) (k - 1) else 0)
      #{c : Composition n | IsSuperdiagonal c} := by
  rw [card_filter_isSuperdiagonal_eq_sum_Icc hn]
  have hsum : (∑ k ∈ Finset.Icc 1 n, subsetChoose ((n : ℤ) - (k.choose 2 : ℤ) - 1) (k - 1)) =
      ∑ k ∈ Finset.Icc 1 n,
        (if 1 ≤ k then subsetChoose ((n : ℤ) - (k.choose 2 : ℤ) - 1) (k - 1) else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [(Finset.mem_Icc.mp hk).1]
  rw [hsum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc, not_and_or] at hk
  rcases hk with hk1 | hkn
  · simp [hk1]
  · split_ifs with hk1
    · exact subsetChoose_of_lt (by omega)
    · rfl

/-- Deutsch et al. enumeration of superdiagonal compositions: for `1 ≤ n`, the total number of
superdiagonal compositions of `n` equals $\sum_{k \ge 1} \binom{n - \binom{k}{2} - 1}{k - 1}$. -/
theorem card_filter_isSuperdiagonal_eq_tsum {n : ℕ} (hn : 1 ≤ n) :
    #{c : Composition n | IsSuperdiagonal c} =
      ∑' k : ℕ, if 1 ≤ k then subsetChoose ((n : ℤ) - (k.choose 2 : ℤ) - 1) (k - 1) else 0 :=
  (hasSum_ite_one_le_superdiagChoose hn).tsum_eq.symm

/-! ### 3. Worked `n = 4` Examples -/

/-- Explicit list of all `8` compositions of `4`: `(4)`, `(3, 1)`, `(1, 3)`, `(2, 2)`,
`(2, 1, 1)`, `(1, 2, 1)`, `(1, 1, 2)`, and `(1, 1, 1, 1)`. -/
@[expose] def compositionsFourList : List (Composition 4) :=
  [ ⟨[4], by decide, rfl⟩,
    ⟨[3, 1], by decide, rfl⟩,
    ⟨[1, 3], by decide, rfl⟩,
    ⟨[2, 2], by decide, rfl⟩,
    ⟨[2, 1, 1], by decide, rfl⟩,
    ⟨[1, 2, 1], by decide, rfl⟩,
    ⟨[1, 1, 2], by decide, rfl⟩,
    ⟨[1, 1, 1, 1], by decide, rfl⟩ ]

/-- The list `compositionsFourList` has no duplicates. -/
theorem nodup_compositionsFourList : compositionsFourList.Nodup := by
  have hblocks : (compositionsFourList.map Composition.blocks).Nodup := by decide
  exact List.Nodup.of_map Composition.blocks hblocks

/-- `Finset.univ` for `Composition 4` coincides with `compositionsFourList.toFinset`. -/
theorem univ_composition_four_eq :
    (Finset.univ : Finset (Composition 4)) = compositionsFourList.toFinset := by
  have hcard4 : Fintype.card (Composition 4) = 8 := by
    rw [← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := Composition.length) (t := Finset.Icc 1 4)
        (fun c _ ↦ Finset.mem_Icc.mpr ⟨c.length_pos_of_pos (by omega), c.length_le⟩)]
    have hterm : ∀ k ∈ Finset.Icc 1 4,
        #{c : Composition 4 | c.length = k} = (4 - 1).choose (k - 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact card_filter_length_eq_choose (by omega) hk.1
    rw [Finset.sum_congr rfl hterm]
    decide
  symm
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup nodup_compositionsFourList, hcard4]
  rfl

/-- Worked example: there are `4` palindromic compositions of `4`, namely `(4)`, `(2, 2)`,
`(1, 2, 1)`, and `(1, 1, 1, 1)`. -/
theorem card_filter_isPalindromic_four :
    #{c : Composition 4 | IsPalindromic c} = 4 := by
  rw [card_filter_isPalindromic]
  norm_num

private lemma sum_toFinset_eq_sum_map {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ {l : List α}, l.Nodup → (∑ x ∈ l.toFinset, f x) = (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h.1),
      sum_toFinset_eq_sum_map f h.2, List.map_cons, List.sum_cons]

/-- Worked example: there are `21` colored ($n$-color) compositions of `4`. -/
theorem card_nColorComposition_four :
    Fintype.card (NColorComposition 4) = 21 := by
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := NColorComposition.comp)
      (t := (Finset.univ : Finset (Composition 4))) (fun _ _ ↦ Finset.mem_univ _)]
  simp only [NColorComposition.card_filter_comp_eq]
  rw [univ_composition_four_eq, sum_toFinset_eq_sum_map _ nodup_compositionsFourList]
  rfl

/-- Worked example: there are `11` colored superdiagonal compositions of `4`. -/
theorem coloredSuperdiagCount_four :
    coloredSuperdiagCount 4 = 11 := by
  rw [coloredSuperdiagCount_eq_sum_blocks_prod, Finset.sum_filter,
    univ_composition_four_eq, sum_toFinset_eq_sum_map _ nodup_compositionsFourList]
  decide

/-- Helper constructor for concrete `NColorComposition 4` witnesses. -/
private def mkNColor4 (blocks : List ℕ) (hpos : ∀ {x}, x ∈ blocks → 0 < x)
    (hsum : blocks.sum = 4) (cols : List ℕ)
    (hcol : ∀ i : Fin blocks.length, cols[i]?.getD 0 < blocks[i]) :
    NColorComposition 4 :=
  let c : Composition 4 := ⟨blocks, hpos, hsum⟩
  ⟨c, fun i ↦ ⟨cols[i]?.getD 0, hcol ⟨i.1, i.2⟩⟩⟩

/-- Explicit list of all `11` colored superdiagonal compositions of `4`. -/
def coloredSuperdiagFourList : List (NColorComposition 4) :=
  [ mkNColor4 [4] (by decide) rfl [0] (by decide),
    mkNColor4 [4] (by decide) rfl [1] (by decide),
    mkNColor4 [4] (by decide) rfl [2] (by decide),
    mkNColor4 [4] (by decide) rfl [3] (by decide),
    mkNColor4 [1, 3] (by decide) rfl [0, 0] (by decide),
    mkNColor4 [1, 3] (by decide) rfl [0, 1] (by decide),
    mkNColor4 [1, 3] (by decide) rfl [0, 2] (by decide),
    mkNColor4 [2, 2] (by decide) rfl [0, 0] (by decide),
    mkNColor4 [2, 2] (by decide) rfl [0, 1] (by decide),
    mkNColor4 [2, 2] (by decide) rfl [1, 0] (by decide),
    mkNColor4 [2, 2] (by decide) rfl [1, 1] (by decide) ]

private def coloredSuperdiagFourCode (σ : NColorComposition 4) : List ℕ × List ℕ :=
  (σ.comp.blocks, List.ofFn fun i ↦ (σ.color i : ℕ))

private lemma coloredSuperdiagFourCode_injective :
    Function.Injective coloredSuperdiagFourCode := by
  intro σ₁ σ₂ h
  have hb : σ₁.comp.blocks = σ₂.comp.blocks := congrArg Prod.fst h
  have hc : σ₁.comp = σ₂.comp := Composition.ext hb
  rcases σ₁ with ⟨c₁, col₁⟩
  rcases σ₂ with ⟨c₂, col₂⟩
  dsimp at hc
  subst hc
  have hcol_list :
      (List.ofFn fun i ↦ (col₁ i : ℕ)) = (List.ofFn fun i ↦ (col₂ i : ℕ)) :=
    congrArg Prod.snd h
  congr 1
  funext i
  have hget := congrArg (fun l : List ℕ ↦ l[i.1]?) hcol_list
  simp only [List.getElem?_ofFn, i.2, ↓reduceDIte, Option.some.injEq] at hget
  exact Fin.ext hget

/-- Exact enumeration of all `11` colored superdiagonal compositions of `4` (Equation (1)):
`(4₁), (4₂), (4₃), (4₄), (1₁, 3₁), (1₁, 3₂), (1₁, 3₃), (2₁, 2₁), (2₁, 2₂), (2₂, 2₁),
(2₂, 2₂)`. -/
theorem filter_isSuperdiagonal_nColorComposition_four_eq :
    ({σ : NColorComposition 4 | σ.IsSuperdiagonal} : Finset (NColorComposition 4)) =
      coloredSuperdiagFourList.toFinset := by
  have hnodup : coloredSuperdiagFourList.Nodup := by
    have hcode : (coloredSuperdiagFourList.map coloredSuperdiagFourCode).Nodup := by decide
    have hinj : Function.Injective coloredSuperdiagFourCode := coloredSuperdiagFourCode_injective
    exact List.Nodup.of_map coloredSuperdiagFourCode hcode
  have hsub : coloredSuperdiagFourList.toFinset ⊆
      ({σ : NColorComposition 4 | σ.IsSuperdiagonal} : Finset (NColorComposition 4)) := by
    intro σ hσ
    rw [List.mem_toFinset] at hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, NColorComposition.isSuperdiagonal_iff,
      isSuperdiagonal_iff_blocks_getElem]
    simp only [coloredSuperdiagFourList, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  symm
  exact Finset.eq_of_subset_of_card_le hsub
    (by rw [List.toFinset_card_of_nodup hnodup, ← coloredSuperdiagCount_def,
      coloredSuperdiagCount_four]; rfl)

end Papers.arxiv_2101_07733
