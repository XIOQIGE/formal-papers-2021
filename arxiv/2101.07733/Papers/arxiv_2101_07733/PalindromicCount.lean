module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jazmín Mantilla, Wilson Olaya-León, and José L. Ramírez, "Palindromic and Colored Superdiagonal
Compositions", arXiv:2101.07733 (v1), https://arxiv.org/abs/2101.07733. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2101_07733.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Palindromic Superdiagonal Compositions: Closed Combinatorial Formulas

Formalization of the explicit binomial enumeration formulas for $s(n, k)$ from Section 2 of
*Palindromic and Colored Superdiagonal Compositions* by Jazmín Mantilla, Wilson Olaya-León, and
José L. Ramírez (`arXiv:2101.07733v1`).

## Main declarations

- `Papers.arxiv_2101_07733.palindromicSuperdiagPartsCount_odd_two_mul`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagPartsCount_two_mul_eq_zero_of_lt`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagPartsCount_two_mul_eq_choose`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagPartsCount_two_mul`: closed binomial formula for
  $s(2n, 2k)$.
- `Papers.arxiv_2101_07733.palindromicSuperdiagPartsCount_two_mul_sub_one_eq_zero_of_lt`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagPartsCount_two_mul_sub_one_eq_choose`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagPartsCount_two_mul_sub_one`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagPartsCount_even_two_mul_sub_one`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagPartsCount_odd_two_mul_sub_one`: closed binomial
  formulas for $s(n, 2k - 1)$, $s(2n, 2k - 1)$, and $s(2n - 1, 2k - 1)$.

## Source correspondence

Source file: `PalindromicSuperDiagonal.tex` (`arXiv:2101.07733v1`):

- Section 2 (Theorem 2.2, lines 195--213): `palindromicSuperdiagPartsCount_odd_two_mul`,
  `palindromicSuperdiagPartsCount_two_mul_eq_zero_of_lt`,
  `palindromicSuperdiagPartsCount_two_mul_eq_choose`, `palindromicSuperdiagPartsCount_two_mul`,
  `palindromicSuperdiagPartsCount_two_mul_sub_one_eq_zero_of_lt`,
  `palindromicSuperdiagPartsCount_two_mul_sub_one_eq_choose`,
  `palindromicSuperdiagPartsCount_two_mul_sub_one`,
  `palindromicSuperdiagPartsCount_even_two_mul_sub_one`,
  `palindromicSuperdiagPartsCount_odd_two_mul_sub_one`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_07733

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

private lemma two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith

private lemma sum_fin_val_eq_choose_two : ∀ k : ℕ, (∑ i : Fin k, (i : ℕ)) = k.choose 2
  | 0 => rfl
  | k + 1 => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
    rw [sum_fin_val_eq_choose_two k, Nat.choose_succ_succ k 1, Nat.choose_one_right, add_comm]

private lemma sum_fin_rev_add_const (k c : ℕ) :
    (∑ i : Fin k, (c + (k - 1 - (i : ℕ)))) = k * c + k.choose 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrev : (∑ i : Fin k, (k - 1 - (i : ℕ))) = ∑ i : Fin k, ((Fin.revPerm i : Fin k) : ℕ) :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [hrev, Equiv.sum_comp Fin.revPerm (fun i : Fin k ↦ (i : ℕ)), sum_fin_val_eq_choose_two]

private lemma sum_two_mul_sub_one_sub (k : ℕ) :
    (∑ i : Fin k, (2 * k - 1 - (i : ℕ))) = (k + 1).choose 2 + 2 * k.choose 2 := by
  have hrew : (∑ i : Fin k, (2 * k - 1 - (i : ℕ))) = ∑ i : Fin k, (k + (k - 1 - (i : ℕ))) :=
    Finset.sum_congr rfl fun i _ ↦ by omega
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have h1 := two_mul_choose_two_add k; rw [hrew, sum_fin_rev_add_const, hch]; nlinarith

private lemma two_mul_shiftEven_add (k : ℕ) :
    2 * ((k + 1).choose 2 + 2 * k.choose 2 + k) = 3 * k ^ 2 + k := by
  have h1 := two_mul_choose_two_add k; have h2 := two_mul_choose_two_add (k + 1); linarith

private lemma sum_two_mul_sub_odd (m : ℕ) :
    (∑ i : Fin m, (2 * m - (i : ℕ))) = m ^ 2 + m + m.choose 2 := by
  have hrew : (∑ i : Fin m, (2 * m - (i : ℕ))) = ∑ i : Fin m, (m + 1 + (m - 1 - (i : ℕ))) :=
    Finset.sum_congr rfl fun i _ ↦ by omega
  rw [hrew, sum_fin_rev_add_const]; ring

private lemma composition_eq_of_blocksFun {N k : ℕ} {c₁ c₂ : Composition N} (h₁ : c₁.length = k)
    (h₂ : c₂.length = k)
    (h : ∀ j (hj : j < k), c₁.blocksFun ⟨j, h₁ ▸ hj⟩ = c₂.blocksFun ⟨j, h₂ ▸ hj⟩) :
    c₁ = c₂ := by
  ext1; rw [← c₁.ofFn_blocksFun, ← c₂.ofFn_blocksFun]
  have hl : (List.ofFn c₁.blocksFun).length = (List.ofFn c₂.blocksFun).length := by simp [h₁, h₂]
  refine List.ext_getElem hl fun j hj₁ _ ↦ ?_
  simp only [List.getElem_ofFn]; exact h j (by simp only [List.length_ofFn, h₁] at hj₁; exact hj₁)

private lemma blocksFun_eq_of_getElem? {N : ℕ} {c : Composition N} {i v : ℕ}
    (hi : i < c.length) (h : c.blocks[i]? = some v) : c.blocksFun ⟨i, hi⟩ = v := by
  rw [List.getElem?_eq_getElem (by rw [c.blocks_length]; exact hi)] at h; exact Option.some.inj h

private lemma sum_blocksFun_cast {N k : ℕ} (c : Composition N) (hk : c.length = k) :
    (∑ i : Fin k, c.blocksFun ⟨(i : ℕ), by omega⟩) = N := by
  have h : (∑ i : Fin k, c.blocksFun ⟨(i : ℕ), by omega⟩) = ∑ j : Fin c.length, c.blocksFun j :=
    Fintype.sum_equiv (Fin.castOrderIso hk.symm).toEquiv _ _ fun _ ↦ rfl
  rw [h, c.sum_blocksFun]

private lemma blocksFun_mirror {N : ℕ} {c : Composition N} (hc : IsPalindromic c)
    (i : ℕ) (hi : i < c.length) :
    c.blocksFun ⟨i, hi⟩ = c.blocksFun ⟨c.length - 1 - i, by omega⟩ := by
  convert (isPalindromic_iff_blocksFun_rev.mp hc) ⟨i, hi⟩ using 2
  ext; simp only [Fin.val_rev]; omega

private lemma blocksFun_mirror_lower_bound {N : ℕ} {c : Composition N}
    (hc : IsPalindromicSuperdiagonal c) {i : ℕ} (hi : i < c.length) :
    c.length - i ≤ c.blocksFun ⟨i, hi⟩ := by
  rw [isPalindromicSuperdiagonal_iff] at hc; have hm := blocksFun_mirror hc.1 i hi
  have hsup := (isSuperdiagonal_iff.mp hc.2) ⟨c.length - 1 - i, by omega⟩
  dsimp at hsup; omega

private lemma sum_blocksFun_mirror_half {N m k : ℕ} {c : Composition N} (hpal : IsPalindromic c)
    (hlen : c.length = k + m) : (∑ i : Fin m, c.blocksFun ⟨k + (i : ℕ), by omega⟩) =
      ∑ i : Fin m, c.blocksFun ⟨(i : ℕ), by omega⟩ := by
  have h1 : (∑ i : Fin m, c.blocksFun ⟨k + (i : ℕ), by omega⟩) =
      ∑ i : Fin m, c.blocksFun ⟨((Fin.revPerm i : Fin m) : ℕ), by omega⟩ :=
    Finset.sum_congr rfl fun i _ ↦ by
      convert blocksFun_mirror hpal (k + (i : ℕ)) (by omega) using 2
      ext; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [h1]; exact Equiv.sum_comp Fin.revPerm (fun i : Fin m ↦ c.blocksFun ⟨(i : ℕ), by omega⟩)

private lemma sum_blocksFun_even_half {N k : ℕ} {c : Composition N} (hpal : IsPalindromic c)
    (hlen : c.length = 2 * k) : 2 * (∑ i : Fin k, c.blocksFun ⟨(i : ℕ), by omega⟩) = N := by
  have hsum := sum_blocksFun_cast c (by omega : c.length = k + k)
  rw [Fin.sum_univ_add] at hsum; simp only [Fin.val_castAdd, Fin.val_natAdd] at hsum
  rw [sum_blocksFun_mirror_half hpal (by omega : c.length = k + k)] at hsum; omega

private lemma sum_blocksFun_odd_half {N m : ℕ} {c : Composition N} (hpal : IsPalindromic c)
    (hlen : c.length = 2 * m + 1) :
    2 * (∑ i : Fin m, c.blocksFun ⟨(i : ℕ), by omega⟩) + c.blocksFun ⟨m, by omega⟩ = N := by
  have hsum := sum_blocksFun_cast c (by omega : c.length = m + (1 + m))
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at hsum
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.sum_univ_one, Fin.val_zero, add_zero,
    ← add_assoc] at hsum
  rw [sum_blocksFun_mirror_half hpal (by omega : c.length = (m + 1) + m)] at hsum; omega

/-- No palindromic superdiagonal composition of odd weight has an even number of parts. -/
theorem palindromicSuperdiagPartsCount_odd_two_mul (n k : ℕ) :
    palindromicSuperdiagPartsCount (2 * n + 1) (2 * k) = 0 := by
  rw [palindromicSuperdiagPartsCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ ⟨hc, hlen⟩
  have := sum_blocksFun_even_half (isPalindromicSuperdiagonal_iff.mp hc).1 hlen; omega

/-- If `2 * n < 3 * k ^ 2 + k`, `palindromicSuperdiagPartsCount (2 * n) (2 * k) = 0`. -/
theorem palindromicSuperdiagPartsCount_two_mul_eq_zero_of_lt {n k : ℕ}
    (h : 2 * n < 3 * k ^ 2 + k) : palindromicSuperdiagPartsCount (2 * n) (2 * k) = 0 := by
  rw [palindromicSuperdiagPartsCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ ⟨hc, hlen⟩
  have := sum_blocksFun_even_half (isPalindromicSuperdiagonal_iff.mp hc).1 hlen
  have hlow : (∑ i : Fin k, (2 * k - (i : ℕ))) ≤ ∑ i : Fin k, c.blocksFun ⟨(i : ℕ), by omega⟩ :=
    Finset.sum_le_sum fun i _ ↦ by
      have := blocksFun_mirror_lower_bound hc (by omega : (i : ℕ) < c.length); omega
  have hrew : (∑ i : Fin k, (2 * k - (i : ℕ))) = ∑ i : Fin k, ((2 * k - 1 - (i : ℕ)) + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by omega
  rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, sum_two_mul_sub_one_sub] at hlow
  have h2 := two_mul_shiftEven_add k; omega

private def unshiftEven {n k : ℕ} (c : Composition (2 * n)) (hc : IsPalindromicSuperdiagonal c)
    (hlen : c.length = 2 * k) : Composition (n - ((k + 1).choose 2 + 2 * k.choose 2)) where
  blocks := List.ofFn fun i : Fin k ↦ c.blocksFun ⟨(i : ℕ), by omega⟩ - (2 * k - 1 - (i : ℕ))
  blocks_pos {x} hx := by
    rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
    have := blocksFun_mirror_lower_bound hc (by omega : (i : ℕ) < c.length); omega
  blocks_sum := by
    rw [List.sum_ofFn]
    have := sum_blocksFun_even_half (isPalindromicSuperdiagonal_iff.mp hc).1 hlen
    have hadd : (∑ i : Fin k, (c.blocksFun ⟨(i : ℕ), by omega⟩ - (2 * k - 1 - (i : ℕ)))) +
        (∑ i : Fin k, (2 * k - 1 - (i : ℕ))) = ∑ i : Fin k, c.blocksFun ⟨(i : ℕ), by omega⟩ := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        have := blocksFun_mirror_lower_bound hc (by omega : (i : ℕ) < c.length); omega
    rw [sum_two_mul_sub_one_sub] at hadd; omega

private def shiftToEven {n k : ℕ} (hle : (k + 1).choose 2 + 2 * k.choose 2 ≤ n)
    (d : Composition (n - ((k + 1).choose 2 + 2 * k.choose 2))) (hlen : d.length = k) :
    Composition (2 * n) where
  blocks := (List.ofFn fun i : Fin k ↦ d.blocksFun ⟨(i : ℕ), by omega⟩ + (2 * k - 1 - (i : ℕ))) ++
    (List.ofFn fun i : Fin k ↦ d.blocksFun ⟨(i : ℕ), by omega⟩ + (2 * k - 1 - (i : ℕ))).reverse
  blocks_pos {x} hx := by
    simp only [List.mem_append, List.mem_reverse, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> omega
  blocks_sum := by
    simp only [List.sum_append, List.sum_reverse, List.sum_ofFn]
    rw [Finset.sum_add_distrib, sum_blocksFun_cast d hlen, sum_two_mul_sub_one_sub]; omega

private lemma shiftToEven_mem {n k : ℕ} (hle : (k + 1).choose 2 + 2 * k.choose 2 ≤ n)
    (d : Composition (n - ((k + 1).choose 2 + 2 * k.choose 2))) (hlen : d.length = k) :
    IsPalindromicSuperdiagonal (shiftToEven hle d hlen) ∧
      (shiftToEven hle d hlen).length = 2 * k := by
  have hlen' : (shiftToEven hle d hlen).length = 2 * k := by
    simp [Composition.length, shiftToEven]; omega
  refine ⟨isPalindromicSuperdiagonal_iff.mpr ⟨?_, ?_⟩, hlen'⟩
  · rw [isPalindromic_iff_blocks_palindrome, List.Palindrome.iff_reverse_eq]
    dsimp only [shiftToEven]; simp [List.reverse_append]
  · rw [isSuperdiagonal_iff_blocks_getElem]; intro j hj
    have hj2 : j < 2 * k := by simpa [Composition.length, hlen'] using hj
    have hval : (shiftToEven hle d hlen).blocks[j]? = if hjk : j < k then
        some (d.blocksFun ⟨j, by omega⟩ + (2 * k - 1 - j)) else
        some (d.blocksFun ⟨k - 1 - (j - k), by omega⟩ + (2 * k - 1 - (k - 1 - (j - k)))) := by
      dsimp only [shiftToEven]; split_ifs with hjk
      · rw [List.getElem?_append_left (by simp [hjk]), List.getElem?_ofFn, dite_eq_left hjk]
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_reverse (by simp; omega),
          List.length_ofFn, List.getElem?_ofFn, dite_eq_left (by omega)]
    rw [List.getElem?_eq_getElem hj] at hval; split_ifs at hval with hjk
    · have := d.one_le_blocksFun ⟨j, by omega⟩; injection hval with hv; omega
    · have := d.one_le_blocksFun ⟨k - 1 - (j - k), by omega⟩; injection hval with hv; omega

/-- For `1 ≤ k` and `3 * k ^ 2 + k ≤ 2 * n`, `s(2 * n, 2 * k)` equals
`(n - (k + 1).choose 2 - 2 * k.choose 2 - 1).choose (k - 1)`. -/
theorem palindromicSuperdiagPartsCount_two_mul_eq_choose {n k : ℕ} (hk : 1 ≤ k)
    (hn : 3 * k ^ 2 + k ≤ 2 * n) : palindromicSuperdiagPartsCount (2 * n) (2 * k) =
      (n - (k + 1).choose 2 - 2 * k.choose 2 - 1).choose (k - 1) := by
  have h2 := two_mul_shiftEven_add k; have hle0 : (k + 1).choose 2 + 2 * k.choose 2 ≤ n := by omega
  have hpos : 1 ≤ n - ((k + 1).choose 2 + 2 * k.choose 2) := by omega
  let N := n - ((k + 1).choose 2 + 2 * k.choose 2)
  have hbij : palindromicSuperdiagPartsCount (2 * n) (2 * k) =
      #{d : Composition N | d.length = k} := by
    rw [palindromicSuperdiagPartsCount_def]; refine Finset.card_bij
      (fun c hc ↦ unshiftEven c (Finset.mem_filter.mp hc).2.1 (Finset.mem_filter.mp hc).2.2)
      (fun c _ ↦ by simp [unshiftEven, Composition.length]) ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      have hb := congrArg Composition.blocks heq
      have hlt : ∀ t (ht : t < k), c₁.blocksFun ⟨t, by omega⟩ = c₂.blocksFun ⟨t, by omega⟩ := by
        intro t ht; have hget := congrArg (fun l ↦ l[t]?.getD 0) hb
        simp only [unshiftEven, List.getElem?_ofFn, ht, ↓reduceDIte, Option.getD_some] at hget
        have := blocksFun_mirror_lower_bound hc₁.1 (by omega : t < c₁.length)
        have := blocksFun_mirror_lower_bound hc₂.1 (by omega : t < c₂.length); omega
      refine composition_eq_of_blocksFun hc₁.2 hc₂.2 fun j hj ↦ ?_
      by_cases hjk : j < k
      · exact hlt j hjk
      · rw [blocksFun_mirror (isPalindromicSuperdiagonal_iff.mp hc₁.1).1 j (by omega),
          blocksFun_mirror (isPalindromicSuperdiagonal_iff.mp hc₂.1).1 j (by omega)]
        simp only [hc₁.2, hc₂.2]; exact hlt (2 * k - 1 - j) (by omega)
    · intro d hd; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      obtain ⟨hmem_ps, hmem_len⟩ := shiftToEven_mem hle0 d hd
      have hlen_u : (unshiftEven (shiftToEven hle0 d hd) hmem_ps hmem_len).length = k := by
        simp [unshiftEven, Composition.length]
      refine ⟨shiftToEven hle0 d hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_ps, hmem_len⟩,
        composition_eq_of_blocksFun hlen_u hd fun i hi ↦ ?_⟩
      have hval : (shiftToEven hle0 d hd).blocksFun ⟨i, by omega⟩ = d.blocksFun ⟨i, by omega⟩ +
          (2 * k - 1 - i) := blocksFun_eq_of_getElem? (by omega) (by
        dsimp only [shiftToEven]
        rw [List.getElem?_append_left (by simp [hi]), List.getElem?_ofFn, dite_eq_left hi])
      exact blocksFun_eq_of_getElem? (hlen_u.symm ▸ hi) (by
        simp only [unshiftEven, List.getElem?_ofFn, dite_eq_left hi, hval, Nat.add_sub_cancel])
  rw [hbij, card_filter_length_eq_choose hpos hk]; congr 1; omega

/-- Explicit subset-binomial formula for `s(2 * n, 2 * k)` when `1 ≤ k`:
$s(2n, 2k) = \binom{n - \binom{k+1}{2} - 2\binom{k}{2} - 1}{k - 1}$. -/
theorem palindromicSuperdiagPartsCount_two_mul {k : ℕ} (n : ℕ) (hk : 1 ≤ k) :
    palindromicSuperdiagPartsCount (2 * n) (2 * k) =
      subsetChoose ((n : ℤ) - ((k + 1).choose 2 : ℤ) - 2 * (k.choose 2 : ℤ) - 1) (k - 1) := by
  have h2 := two_mul_shiftEven_add k; by_cases hlt : 2 * n < 3 * k ^ 2 + k
  · rw [palindromicSuperdiagPartsCount_two_mul_eq_zero_of_lt hlt, subsetChoose_of_lt]; omega
  · push Not at hlt; rw [palindromicSuperdiagPartsCount_two_mul_eq_choose hk hlt]
    have hcast : (n : ℤ) - ((k + 1).choose 2 : ℤ) - 2 * (k.choose 2 : ℤ) - 1 =
        ((n - (k + 1).choose 2 - 2 * k.choose 2 - 1 : ℕ) : ℤ) := by omega
    rw [hcast, subsetChoose_natCast]

/-- If `n + 2 * k < 3 * k ^ 2` and `1 ≤ k`, `palindromicSuperdiagPartsCount n (2 * k - 1) = 0`. -/
theorem palindromicSuperdiagPartsCount_two_mul_sub_one_eq_zero_of_lt {n k : ℕ} (hk : 1 ≤ k)
    (h : n + 2 * k < 3 * k ^ 2) : palindromicSuperdiagPartsCount n (2 * k - 1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, palindromicSuperdiagPartsCount_def,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro c _ ⟨hc, hlen⟩
  have hsum := sum_blocksFun_odd_half (isPalindromicSuperdiagonal_iff.mp hc).1 hlen
  have hmid : m + 1 ≤ c.blocksFun ⟨m, by omega⟩ :=
    (isSuperdiagonal_iff.mp (isPalindromicSuperdiagonal_iff.mp hc).2) ⟨m, by omega⟩
  have hlow : (∑ i : Fin m, (2 * m + 1 - (i : ℕ))) ≤
      ∑ i : Fin m, c.blocksFun ⟨(i : ℕ), by omega⟩ := Finset.sum_le_sum fun i _ ↦ by
    have := blocksFun_mirror_lower_bound hc (by omega : (i : ℕ) < c.length); omega
  have hrew : (∑ i : Fin m, (2 * m + 1 - (i : ℕ))) = ∑ i : Fin m, ((2 * m - (i : ℕ)) + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by omega
  rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, sum_two_mul_sub_odd] at hlow
  have h2 := two_mul_choose_two_add m; zify at h2 h; nlinarith

private lemma odd_blocks_parity {n m : ℕ} {c : Composition n} (hpal : IsPalindromic c)
    (hlen : c.length = 2 * m + 1) (hmin : 3 * m ^ 2 + 4 * m + 1 ≤ n)
    (hmid : m + 1 ≤ c.blocksFun ⟨m, by omega⟩) :
    (c.blocksFun ⟨m, by omega⟩ - (m + 1)) % 2 = (n - (3 * m ^ 2 + 4 * m + 1)) % 2 := by
  have hsum := sum_blocksFun_odd_half hpal hlen; obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
  have heq : 3 * m ^ 2 + 4 * m + 1 = 2 * (3 * t) + (m + 1) := by linarith
  rw [heq] at hmin ⊢; omega

private def unshiftOdd {n m : ℕ} (c : Composition n) (hc : IsPalindromicSuperdiagonal c)
    (hlen : c.length = 2 * m + 1) (hmin : 3 * m ^ 2 + 4 * m + 1 ≤ n) :
    Composition ((n - (3 * m ^ 2 + 4 * m + 1)) / 2 + m + 1) where
  blocks := (List.ofFn fun i : Fin m ↦ c.blocksFun ⟨(i : ℕ), by omega⟩ - (2 * m - (i : ℕ))) ++
    [(c.blocksFun ⟨m, by omega⟩ - (m + 1)) / 2 + 1]
  blocks_pos {x} hx := by
    simp only [List.mem_append, List.mem_ofFn, List.mem_singleton] at hx
    rcases hx with ⟨i, rfl⟩ | rfl
    · have := blocksFun_mirror_lower_bound hc (by omega : (i : ℕ) < c.length); omega
    · omega
  blocks_sum := by
    simp only [List.sum_append, List.sum_ofFn, List.sum_singleton]
    have hpal := (isPalindromicSuperdiagonal_iff.mp hc).1
    have hsum := sum_blocksFun_odd_half hpal hlen
    have hmid : m + 1 ≤ c.blocksFun ⟨m, by omega⟩ :=
      (isSuperdiagonal_iff.mp (isPalindromicSuperdiagonal_iff.mp hc).2) ⟨m, by omega⟩
    have hadd : (∑ i : Fin m, (c.blocksFun ⟨(i : ℕ), by omega⟩ - (2 * m - (i : ℕ)))) +
        (∑ i : Fin m, (2 * m - (i : ℕ))) = ∑ i : Fin m, c.blocksFun ⟨(i : ℕ), by omega⟩ := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
        have := blocksFun_mirror_lower_bound hc (by omega : (i : ℕ) < c.length); omega
    rw [sum_two_mul_sub_odd] at hadd; have h2 := two_mul_choose_two_add m
    have hpar := odd_blocks_parity hpal hlen hmin hmid
    have hc2 := Nat.div_add_mod (c.blocksFun ⟨m, by omega⟩ - (m + 1)) 2
    have hn2 := Nat.div_add_mod (n - (3 * m ^ 2 + 4 * m + 1)) 2
    zify [hmin, hmid] at hsum hadd h2 hpar hc2 hn2 ⊢; linarith

private def shiftToOdd {n m : ℕ} (hmin : 3 * m ^ 2 + 4 * m + 1 ≤ n)
    (d : Composition ((n - (3 * m ^ 2 + 4 * m + 1)) / 2 + m + 1)) (hlen : d.length = m + 1) :
    Composition n where
  blocks := (List.ofFn fun i : Fin m ↦ d.blocksFun ⟨(i : ℕ), by omega⟩ + (2 * m - (i : ℕ))) ++
    ((m + 1) + (n - (3 * m ^ 2 + 4 * m + 1)) % 2 + 2 * (d.blocksFun ⟨m, by omega⟩ - 1)) ::
    (List.ofFn fun i : Fin m ↦ d.blocksFun ⟨(i : ℕ), by omega⟩ + (2 * m - (i : ℕ))).reverse
  blocks_pos {x} hx := by
    simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ <;> omega
  blocks_sum := by
    simp only [List.sum_append, List.sum_cons, List.sum_reverse, List.sum_ofFn]
    have hdsum := sum_blocksFun_cast d hlen; rw [Fin.sum_univ_castSucc] at hdsum
    simp only [Fin.val_castSucc, Fin.val_last] at hdsum
    have h1 := d.one_le_blocksFun ⟨m, by omega⟩; have h2 := two_mul_choose_two_add m
    have hdiv := Nat.div_add_mod (n - (3 * m ^ 2 + 4 * m + 1)) 2
    rw [Finset.sum_add_distrib, sum_two_mul_sub_odd]; zify [hmin, h1] at hdsum h2 hdiv ⊢; linarith

private lemma shiftToOdd_mem {n m : ℕ} (hmin : 3 * m ^ 2 + 4 * m + 1 ≤ n)
    (d : Composition ((n - (3 * m ^ 2 + 4 * m + 1)) / 2 + m + 1)) (hlen : d.length = m + 1) :
    IsPalindromicSuperdiagonal (shiftToOdd hmin d hlen) ∧
      (shiftToOdd hmin d hlen).length = 2 * m + 1 := by
  have hlen' : (shiftToOdd hmin d hlen).length = 2 * m + 1 := by
    simp [Composition.length, shiftToOdd]; omega
  refine ⟨isPalindromicSuperdiagonal_iff.mpr ⟨?_, ?_⟩, hlen'⟩
  · rw [isPalindromic_iff_blocks_palindrome, List.Palindrome.iff_reverse_eq]
    dsimp only [shiftToOdd]; simp [List.reverse_append]
  · rw [isSuperdiagonal_iff_blocks_getElem]; intro j hj
    have hj2 : j < 2 * m + 1 := by simpa [Composition.length, hlen'] using hj
    have hval : (shiftToOdd hmin d hlen).blocks[j]? =
        if hjm : j < m then some (d.blocksFun ⟨j, by omega⟩ + (2 * m - j))
        else if hjeq : j = m then
          some (m + 1 + (n - (3 * m ^ 2 + 4 * m + 1)) % 2 + 2 * (d.blocksFun ⟨m, by omega⟩ - 1))
        else some (d.blocksFun ⟨2 * m - j, by omega⟩ + (2 * m - (2 * m - j))) := by
      dsimp only [shiftToOdd]; split_ifs with hjm hjeq
      · rw [List.getElem?_append_left (by simp [hjm]), List.getElem?_ofFn, dite_eq_left hjm]
      · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn,
          show j - m = 0 by omega, List.getElem?_cons_zero]
      · rw [List.getElem?_append_right (by simp; omega), List.length_ofFn,
          show j - m = (j - m - 1) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_reverse (by simp; omega), List.length_ofFn, List.getElem?_ofFn,
          dite_eq_left (by omega)]
        dsimp only; congr 2; · congr 1; ext; dsimp; omega
        · omega
    rw [List.getElem?_eq_getElem hj] at hval; split_ifs at hval with hjm hjeq
    · have := d.one_le_blocksFun ⟨j, by omega⟩; injection hval with hv; omega
    · injection hval with hv; omega
    · have := d.one_le_blocksFun ⟨2 * m - j, by omega⟩; injection hval with hv; omega

/-- For `1 ≤ k` and `3 * k ^ 2 ≤ n + 2 * k`, the number of `(2 * k - 1)`-part palindromic
superdiagonal compositions of `n` equals `((n + 2 * k - 3 * k ^ 2) / 2 + k - 1).choose (k - 1)`. -/
theorem palindromicSuperdiagPartsCount_two_mul_sub_one_eq_choose {n k : ℕ} (hk : 1 ≤ k)
    (hn : 3 * k ^ 2 ≤ n + 2 * k) : palindromicSuperdiagPartsCount n (2 * k - 1) =
      ((n + 2 * k - 3 * k ^ 2) / 2 + k - 1).choose (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hmin : 3 * m ^ 2 + 4 * m + 1 ≤ n := by zify at hn ⊢; linarith
  let N := (n - (3 * m ^ 2 + 4 * m + 1)) / 2 + m + 1; have hpos : 1 ≤ N := by omega
  have hbij : palindromicSuperdiagPartsCount n (2 * m + 1) =
      #{d : Composition N | d.length = m + 1} := by
    rw [palindromicSuperdiagPartsCount_def]; refine Finset.card_bij
      (fun c hc ↦ unshiftOdd c (Finset.mem_filter.mp hc).2.1 (Finset.mem_filter.mp hc).2.2 hmin)
      (fun c _ ↦ by simp [unshiftOdd, Composition.length]) ?_ ?_
    · intro c₁ hc₁ c₂ hc₂ heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
      have hb := congrArg Composition.blocks heq
      have hpal₁ := (isPalindromicSuperdiagonal_iff.mp hc₁.1).1
      have hpal₂ := (isPalindromicSuperdiagonal_iff.mp hc₂.1).1
      have hlt : ∀ t (ht : t < m), c₁.blocksFun ⟨t, by omega⟩ = c₂.blocksFun ⟨t, by omega⟩ := by
        intro t ht; have hget := congrArg (fun l ↦ l[t]?) hb
        dsimp only [unshiftOdd] at hget
        rw [List.getElem?_append_left (by simp [ht]), List.getElem?_append_left (by simp [ht]),
          List.getElem?_ofFn, List.getElem?_ofFn, dite_eq_left ht, dite_eq_left ht] at hget
        have hval := Option.some.inj hget; dsimp only at hval
        have := blocksFun_mirror_lower_bound hc₁.1 (by omega : t < c₁.length)
        have := blocksFun_mirror_lower_bound hc₂.1 (by omega : t < c₂.length); omega
      refine composition_eq_of_blocksFun hc₁.2 hc₂.2 fun j hj ↦ ?_
      by_cases hjm : j < m
      · exact hlt j hjm
      · by_cases hjeq : j = m
        · subst hjeq; have hget := congrArg (fun l ↦ l[j]?) hb; dsimp only [unshiftOdd] at hget
          rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp),
            List.length_ofFn, List.length_ofFn, Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_cons_zero] at hget
          have hval := Option.some.inj hget
          have hmid₁ := (isSuperdiagonal_iff.mp
            (isPalindromicSuperdiagonal_iff.mp hc₁.1).2) ⟨j, by omega⟩
          have hmid₂ := (isSuperdiagonal_iff.mp
            (isPalindromicSuperdiagonal_iff.mp hc₂.1).2) ⟨j, by omega⟩
          dsimp only at hmid₁ hmid₂; have := odd_blocks_parity hpal₁ hc₁.2 hmin hmid₁
          have := odd_blocks_parity hpal₂ hc₂.2 hmin hmid₂; omega
        · rw [blocksFun_mirror hpal₁ j (by omega), blocksFun_mirror hpal₂ j (by omega)]
          simp only [hc₁.2, hc₂.2, show 2 * m + 1 - 1 - j = 2 * m - j by omega]
          exact hlt (2 * m - j) (by omega)
    · intro d hd; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      obtain ⟨hmem_ps, hmem_len⟩ := shiftToOdd_mem hmin d hd
      have hlen_u : (unshiftOdd (shiftToOdd hmin d hd) hmem_ps hmem_len hmin).length = m + 1 := by
        simp [unshiftOdd, Composition.length]
      refine ⟨shiftToOdd hmin d hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_ps, hmem_len⟩,
        composition_eq_of_blocksFun hlen_u hd fun i hi ↦ ?_⟩
      by_cases him : i < m
      · have hval : (shiftToOdd hmin d hd).blocksFun ⟨i, by omega⟩ =
            d.blocksFun ⟨i, by omega⟩ + (2 * m - i) := blocksFun_eq_of_getElem? (by omega)
          (by dsimp only [shiftToOdd]; rw [List.getElem?_append_left (by simp [him]),
            List.getElem?_ofFn, dite_eq_left him])
        exact blocksFun_eq_of_getElem? (hlen_u.symm ▸ hi) (by
          dsimp only [unshiftOdd]; rw [List.getElem?_append_left (by simp [him]),
            List.getElem?_ofFn, dite_eq_left him]; dsimp only; rw [hval, Nat.add_sub_cancel])
      · obtain rfl : i = m := by omega
        have hval : (shiftToOdd hmin d hd).blocksFun ⟨i, by omega⟩ = (i + 1) +
            (n - (3 * i ^ 2 + 4 * i + 1)) % 2 + 2 * (d.blocksFun ⟨i, by omega⟩ - 1) :=
          blocksFun_eq_of_getElem? (by omega) (by dsimp only [shiftToOdd]; rw [
            List.getElem?_append_right (by simp), List.length_ofFn, Nat.sub_self,
            List.getElem?_cons_zero])
        have h1d := d.one_le_blocksFun ⟨i, by omega⟩
        have hmod : (n - (3 * i ^ 2 + 4 * i + 1)) % 2 < 2 := Nat.mod_lt _ (by decide)
        exact blocksFun_eq_of_getElem? (hlen_u.symm ▸ hi) (by
          dsimp only [unshiftOdd]; rw [List.getElem?_append_right (by simp),
            List.length_ofFn, Nat.sub_self, List.getElem?_cons_zero, hval]; congr 1; omega)
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, hbij,
    card_filter_length_eq_choose hpos (Nat.succ_pos m)]
  have heq_sub : N - 1 = (n + 2 * (m + 1) - 3 * (m + 1) ^ 2) / 2 + (m + 1) - 1 := by
    have hdiff : n - (3 * m ^ 2 + 4 * m + 1) = n + 2 * (m + 1) - 3 * (m + 1) ^ 2 := by
      zify [hmin, hn]; ring
    dsimp [N]; rw [hdiff]
  rw [Nat.succ_sub_one, show m.succ - 1 = m by omega, ← heq_sub]; rfl

/-- Explicit subset-binomial formula for `s(n, 2 * k - 1)` when `1 ≤ k`:
$s(n, 2k - 1) = \binom{\lfloor (n - 3k^2) / 2 \rfloor + 2k - 1}{k - 1}$. -/
theorem palindromicSuperdiagPartsCount_two_mul_sub_one {k : ℕ} (n : ℕ) (hk : 1 ≤ k) :
    palindromicSuperdiagPartsCount n (2 * k - 1) =
      subsetChoose (((n : ℤ) - 3 * (k : ℤ) ^ 2) / 2 + 2 * (k : ℤ) - 1) (k - 1) := by
  by_cases hlt : n + 2 * k < 3 * k ^ 2
  · rw [palindromicSuperdiagPartsCount_two_mul_sub_one_eq_zero_of_lt hk hlt, subsetChoose_of_lt]
    zify [hk] at hlt ⊢; omega
  · push Not at hlt; rw [palindromicSuperdiagPartsCount_two_mul_sub_one_eq_choose hk hlt]
    have hsub : 1 ≤ (n + 2 * k - 3 * k ^ 2) / 2 + k := by omega
    have hcast : ((n : ℤ) - 3 * (k : ℤ) ^ 2) / 2 + 2 * (k : ℤ) - 1 =
        (((n + 2 * k - 3 * k ^ 2) / 2 + k - 1 : ℕ) : ℤ) := by zify [hlt, hsub]; omega
    rw [hcast, subsetChoose_natCast]

/-- Specialization of the odd-part formula for `s(2 * n, 2 * k - 1)` when `1 ≤ k`. -/
theorem palindromicSuperdiagPartsCount_even_two_mul_sub_one {k : ℕ} (n : ℕ) (hk : 1 ≤ k) :
    palindromicSuperdiagPartsCount (2 * n) (2 * k - 1) =
      subsetChoose ((n : ℤ) - (3 * (k : ℤ) ^ 2 + 1) / 2 + 2 * (k : ℤ) - 1) (k - 1) := by
  rw [palindromicSuperdiagPartsCount_two_mul_sub_one (2 * n) hk]; congr 1; omega

/-- Specialization of the odd-part formula for `s(2 * n - 1, 2 * k - 1)` when `1 ≤ n` and
`1 ≤ k`. -/
theorem palindromicSuperdiagPartsCount_odd_two_mul_sub_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    palindromicSuperdiagPartsCount (2 * n - 1) (2 * k - 1) =
      subsetChoose ((n : ℤ) - 3 * (k : ℤ) ^ 2 / 2 + 2 * (k : ℤ) - 2) (k - 1) := by
  rw [palindromicSuperdiagPartsCount_two_mul_sub_one (2 * n - 1) hk]; congr 1; omega

end Papers.arxiv_2101_07733
