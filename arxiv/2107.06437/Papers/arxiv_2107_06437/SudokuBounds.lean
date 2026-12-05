module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Omar A. Garcia (Omar Aceval), Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor,
Caitlin Owens, and Yewen Sun, "Distance in Latin Squares", arXiv:2107.06437,
https://arxiv.org/abs/2107.06437. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06437.Defs

import Mathlib.Tactic.Abel

/-!
# Sudoku Latin Square Inner-Distance Upper Bounds

Symmetry of the maximum inner distance `sudokuMaxInnerDist a b` under parameter exchange and
combinatorial upper bounds on the inner distance of `(a, b)`-Sudoku Latin squares: the general
`(n - 3) / 2` bound for `a, b ≥ 3` and the improved `(n - 5) / 2` bound for odd `a, b ≥ 5`, from
Omar A. Garcia (Omar Aceval), Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor,
Caitlin Owens, and Yewen Sun, *Distance in Latin Squares* (`arXiv:2107.06437`,
`main.tex`, Section 4).

## Main declarations

* `sudokuMaxInnerDist_comm`: symmetry `sudokuMaxInnerDist a b = sudokuMaxInnerDist b a`.
* `innerDist_le_of_isSudoku`: upper bound `L.innerDist ≤ (n - 3) / 2` for `3 ≤ a` and `3 ≤ b`.
* `sudokuMaxInnerDist_le`: upper bound `sudokuMaxInnerDist a b ≤ (a * b - 3) / 2` for
  `3 ≤ a` and `3 ≤ b`.
* `innerDist_le_odd_odd_of_isSudoku`: upper bound `L.innerDist ≤ (n - 5) / 2` for odd
  `5 ≤ a` and `5 ≤ b`.
* `sudokuMaxInnerDist_odd_odd_le`: upper bound `sudokuMaxInnerDist a b ≤ (a * b - 5) / 2` for
  odd `5 ≤ a ≤ b`.

## Source correspondence

`main.tex`, Section 4:
* Lemma 4.1 (`lines 444–449`): `sudokuMaxInnerDist_comm`.
* Lemma 4.3 (`\label{theoretical upper bound}`, `lines 480–503`):
  `innerDist_le_of_isSudoku`, `sudokuMaxInnerDist_le`.
* Lemma 4.10 (`\label{odd by odd at least 5}`, `lines 719–764`):
  `innerDist_le_odd_odd_of_isSudoku`, `sudokuMaxInnerDist_odd_odd_le`.
-/

@[expose] public section

namespace Papers.arxiv_2107_06437

open LatinSquare

section Symmetry

private lemma exists_sudoku_transpose_cast {a b m n d : ℕ} (hmn : m = n)
    (h : ∃ L : LatinSquare (Fin m), IsSudoku a b L ∧ innerDist L = d) :
    ∃ L' : LatinSquare (Fin n), IsSudoku b a L' ∧ innerDist L' = d := by
  subst hmn
  rcases h with ⟨L, hL, hd⟩
  exact ⟨L.transpose, IsSudoku.transpose hL, (innerDist_transpose L).trans hd⟩

/-- The maximum inner distance of `(a, b)`-Sudoku Latin squares is symmetric in `a` and `b`. -/
theorem sudokuMaxInnerDist_comm (a b : ℕ) :
    sudokuMaxInnerDist a b = sudokuMaxInnerDist b a := by
  rw [sudokuMaxInnerDist_def, sudokuMaxInnerDist_def]
  congr 1; ext d
  exact ⟨exists_sudoku_transpose_cast (Nat.mul_comm a b),
    exists_sudoku_transpose_cast (Nat.mul_comm b a)⟩

end Symmetry

section GeneralUpperBound

private lemma isSudoku_block00_inj {n a b : ℕ} {L : LatinSquare (Fin n)}
    (hL : IsSudoku a b L) {i₁ j₁ i₂ j₂ : Fin n}
    (hi₁ : i₁.val < a) (hj₁ : j₁.val < b) (hi₂ : i₂.val < a) (hj₂ : j₂.val < b)
    (heq : L i₁ j₁ = L i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  rw [isSudoku_iff] at hL
  refine hL.2 i₁ j₁ i₂ j₂ ?_ ?_ heq <;> simp only [bandIndex_apply, stackIndex_apply]
  · rw [Nat.div_eq_of_lt hi₁, Nat.div_eq_of_lt hi₂]
  · rw [Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂]

private lemma gridAdj_of_fin_lt {m n : ℕ} (hmn : m ≤ n) {p q : Fin m × Fin m}
    (hpq : GridAdj p q) :
    GridAdj (⟨p.1.val, lt_of_lt_of_le p.1.isLt hmn⟩, ⟨p.2.val, lt_of_lt_of_le p.2.isLt hmn⟩)
      (⟨q.1.val, lt_of_lt_of_le q.1.isLt hmn⟩, ⟨q.2.val, lt_of_lt_of_le q.2.isLt hmn⟩) := by
  let f : Fin m → Fin n := fun x ↦ ⟨x.val, lt_of_lt_of_le x.isLt hmn⟩
  rcases hpq with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · exact Or.inl ⟨congrArg f h1, Or.inl h2⟩
  · exact Or.inl ⟨congrArg f h1, Or.inr h2⟩
  · exact Or.inr ⟨congrArg f h2, Or.inl h1⟩
  · exact Or.inr ⟨congrArg f h2, Or.inr h1⟩

/-- Every `(a, b)`-Sudoku Latin square of order `n` with `3 ≤ a` and `3 ≤ b` has inner distance
at most `(n - 3) / 2`. -/
theorem innerDist_le_of_isSudoku {n a b : ℕ} {L : LatinSquare (Fin n)}
    (ha : 3 ≤ a) (hb : 3 ≤ b) (hL : IsSudoku a b L) : innerDist L ≤ (n - 3) / 2 := by
  have hn : n = a * b := (isSudoku_iff.mp hL).1
  have hn9 : 9 ≤ n := hn ▸ Nat.mul_le_mul ha hb
  let c₀ : Fin n := ⟨0, by omega⟩
  let c₁ : Fin n := ⟨1, by omega⟩
  let c₂ : Fin n := ⟨2, by omega⟩
  let pts : Fin 4 → Fin n × Fin n
    | 0 => (c₀, c₁)
    | 1 => (c₁, c₀)
    | 2 => (c₁, c₂)
    | 3 => (c₂, c₁)
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [pts] at hij <;> try rfl
    all_goals exfalso; obtain ⟨h1, h2⟩ := Prod.mk.inj hij
    all_goals have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
    all_goals dsimp only [c₀, c₁, c₂] at hv1 hv2; omega
  have hpts_lt : ∀ k : Fin 4, (pts k).1.val < a ∧ (pts k).2.val < b := by
    intro k; fin_cases k <;> dsimp [pts, c₀, c₁, c₂] <;> constructor <;> omega
  have hpts_adj : ∀ k : Fin 4, GridAdj (c₁, c₁) (pts k) := by
    intro k; fin_cases k <;> dsimp [pts] <;> rw [gridAdj_iff, horizAdj_iff, vertAdj_iff]
    · exact Or.inr ⟨rfl, Or.inr rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
  let sym : Fin 4 → Fin n := fun k ↦ L (pts k).1 (pts k).2
  have hsym_inj : Function.Injective sym := fun i j hij ↦ hpts_inj (by
    have hpair := isSudoku_block00_inj hL (hpts_lt i).1 (hpts_lt i).2
      (hpts_lt j).1 (hpts_lt j).2 hij
    exact Prod.ext hpair.1 hpair.2)
  let s : Finset (Fin n) := Finset.univ.image sym
  have hscard : s.card = 4 := (Finset.card_image_of_injective _ hsym_inj).trans (Finset.card_fin 4)
  by_contra! hgt
  rcases Nat.even_or_odd n with heven | hodd
  · have hge : (n - 2) / 2 ≤ innerDist L := by obtain ⟨k, rfl⟩ := heven; omega
    have hsub : s ⊆ Finset.univ.filter fun v : Fin n ↦ (n - 2) / 2 ≤ adjDist (L c₁ c₁) v := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hge.trans (innerDist_le_of_gridAdj L (hpts_adj k))⟩
    have hle := (Finset.card_le_card hsub).trans
      (card_filter_adjDist_ge_half_sub_two_even heven (by omega) (L c₁ c₁))
    omega
  · have hge : (n - 1) / 2 ≤ innerDist L := by obtain ⟨k, rfl⟩ := hodd; omega
    have hsub : s ⊆ Finset.univ.filter fun v : Fin n ↦ adjDist (L c₁ c₁) v = (n - 1) / 2 := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
      have h1 : (n - 1) / 2 ≤ adjDist (L c₁ c₁) (sym k) :=
        hge.trans (innerDist_le_of_gridAdj L (hpts_adj k))
      have h2 : adjDist (L c₁ c₁) (sym k) ≤ n / 2 := adjDist_le_half _ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by obtain ⟨m, rfl⟩ := hodd; omega⟩
    have hle := (Finset.card_le_card hsub).trans
      (card_filter_adjDist_eq_le (L c₁ c₁) (d := (n - 1) / 2) (by omega))
    omega

/-- For `3 ≤ a` and `3 ≤ b`, the maximum inner distance `sudokuMaxInnerDist a b` is at most
`(a * b - 3) / 2`. -/
theorem sudokuMaxInnerDist_le {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) :
    sudokuMaxInnerDist a b ≤ (a * b - 3) / 2 := by
  obtain ⟨L, hL, heq⟩ :=
    exists_sudoku_innerDist_eq_sudokuMaxInnerDist (by omega : 0 < a) (by omega : 0 < b)
  rw [← heq]
  exact innerDist_le_of_isSudoku ha hb hL

end GeneralUpperBound

section OddOddAtLeastFive

private lemma fin_neg_ne_of_val_le {n : ℕ} [NeZero n] (hn7 : 7 ≤ n) {x y : Fin n}
    (hx : x.val ≤ 3) (hy : y.val ≤ 3) (hxy : 0 < x.val + y.val) : -x ≠ y := by
  intro h
  have hsum : x + y = 0 := by rw [← h, add_neg_cancel]
  have hv := congrArg Fin.val hsum
  rw [Fin.val_add, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_small_val_one {n : ℕ} [NeZero n] (hn7 : 7 ≤ n) : (1 : Fin n).val = 1 := by
  change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_small_val_two {n : ℕ} [NeZero n] (hn7 : 7 ≤ n) : (2 : Fin n).val = 2 := by
  change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_small_val_three {n : ℕ} [NeZero n] (hn7 : 7 ≤ n) : (3 : Fin n).val = 3 := by
  change 3 % n = 3; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_small_two_eq {n : ℕ} [NeZero n] (hn7 : 7 ≤ n) : (2 : Fin n) = 1 + 1 := by
  apply Fin.ext
  rw [fin_small_val_two hn7, Fin.val_add, fin_small_val_one hn7, Nat.mod_eq_of_lt (by omega)]

private lemma fin_small_three_eq {n : ℕ} [NeZero n] (hn7 : 7 ≤ n) : (3 : Fin n) = 1 + 1 + 1 := by
  apply Fin.ext
  rw [fin_small_val_three hn7, Fin.val_add, Fin.val_add, fin_small_val_one hn7,
    Nat.mod_eq_of_lt (by omega : 1 + 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < n)]

private lemma half_sub_one_lt {n : ℕ} (hn7 : 7 ≤ n) : (n - 1) / 2 < n := by omega

private lemma fin_half_sub_one_add_self {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn7 : 7 ≤ n) :
    (⟨(n - 1) / 2, half_sub_one_lt hn7⟩ : Fin n) + ⟨(n - 1) / 2, half_sub_one_lt hn7⟩ = -1 := by
  rw [eq_neg_iff_add_eq_zero]; apply Fin.ext
  rw [Fin.val_add, Fin.val_add, fin_small_val_one hn7, Fin.val_zero,
    Nat.mod_eq_of_lt (by omega : (n - 1) / 2 + (n - 1) / 2 < n),
    show (n - 1) / 2 + (n - 1) / 2 + 1 = n by obtain ⟨k, rfl⟩ := hn_odd; omega,
    Nat.mod_self]

private lemma adjDist_ge_half_sub_three_mem {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn7 : 7 ≤ n)
    {s v : Fin n} (h : (n - 3) / 2 ≤ adjDist s v) :
    let m : Fin n := ⟨(n - 1) / 2, half_sub_one_lt hn7⟩
    v = s + m ∨ v = s - m ∨ v = s + (m - 1) ∨ v = s - (m - 1) := by
  let m : Fin n := ⟨(n - 1) / 2, half_sub_one_lt hn7⟩
  have hlt3 : (n - 3) / 2 < n := by omega
  have hm1 : (⟨(n - 3) / 2, hlt3⟩ : Fin n) = m - 1 := by
    symm; rw [sub_eq_iff_eq_add]; apply Fin.ext
    rw [Fin.val_add, fin_small_val_one hn7]; dsimp only [m]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rcases adjDist_eq_or_eq_of_ge_odd hn_odd (by omega) h with heq | heq
  · rw [adjDist_eq_iff s v (by omega)] at heq
    rcases heq with hv | hv <;> [exact Or.inl hv; exact Or.inr (Or.inl hv)]
  · rw [adjDist_eq_iff s v (by omega)] at heq
    change v = s + ⟨(n - 3) / 2, hlt3⟩ ∨ v = s - ⟨(n - 3) / 2, hlt3⟩ at heq
    rw [hm1] at heq
    rcases heq with hv | hv <;> [exact Or.inr (Or.inr (Or.inl hv));
      exact Or.inr (Or.inr (Or.inr hv))]

private lemma nbrs_top {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn7 : 7 ≤ n) {v : Fin n}
    (h : (n - 3) / 2 ≤ adjDist (⟨(n - 1) / 2, half_sub_one_lt hn7⟩ - 1) v) :
    v = -3 ∨ v = -2 ∨ v = -1 ∨ v = 0 := by
  have hm2 := fin_half_sub_one_add_self hn_odd hn7
  have h2 := fin_small_two_eq hn7
  have h3 := fin_small_three_eq hn7
  set m : Fin n := ⟨(n - 1) / 2, half_sub_one_lt hn7⟩
  rcases adjDist_ge_half_sub_three_mem hn_odd hn7 h with hv | hv | hv | hv <;> rw [hv]
  · right; left
    rw [show m - 1 + m = m + m - 1 by abel, hm2, show (-1 : Fin n) - 1 = -(1 + 1) by abel, ← h2]
  · right; right; left; abel
  · left
    rw [show m - 1 + (m - 1) = m + m - (1 + 1) by abel, hm2,
      show (-1 : Fin n) - (1 + 1) = -(1 + 1 + 1) by abel, ← h3]
  · right; right; right; exact sub_self _

private lemma nbrs_bot {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn7 : 7 ≤ n) {v : Fin n}
    (h : (n - 3) / 2 ≤ adjDist (-(⟨(n - 1) / 2, half_sub_one_lt hn7⟩ - 1)) v) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  have hm2 := fin_half_sub_one_add_self hn_odd hn7
  have h2 := fin_small_two_eq hn7
  have h3 := fin_small_three_eq hn7
  set m : Fin n := ⟨(n - 1) / 2, half_sub_one_lt hn7⟩
  rcases adjDist_ge_half_sub_three_mem hn_odd hn7 h with hv | hv | hv | hv <;> rw [hv]
  · right; left; abel
  · right; right; left
    rw [show -(m - 1) - m = -(m + m) + 1 by abel, hm2, neg_neg, ← h2]
  · left; exact neg_add_cancel _
  · right; right; right
    rw [show -(m - 1) - (m - 1) = -(m + m) + (1 + 1) by abel, hm2, neg_neg,
      show (1 : Fin n) + (1 + 1) = 1 + 1 + 1 by abel, ← h3]

private lemma nbrs_left {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn7 : 7 ≤ n) {v : Fin n}
    (h : (n - 3) / 2 ≤ adjDist ⟨(n - 1) / 2, half_sub_one_lt hn7⟩ v) :
    v = -2 ∨ v = -1 ∨ v = 0 ∨ v = 1 := by
  have hm2 := fin_half_sub_one_add_self hn_odd hn7
  have h2 := fin_small_two_eq hn7
  set m : Fin n := ⟨(n - 1) / 2, half_sub_one_lt hn7⟩
  rcases adjDist_ge_half_sub_three_mem hn_odd hn7 h with hv | hv | hv | hv <;> rw [hv]
  · right; left; exact hm2
  · right; right; left; exact sub_self _
  · left
    rw [show m + (m - 1) = m + m - 1 by abel, hm2, show (-1 : Fin n) - 1 = -(1 + 1) by abel, ← h2]
  · right; right; right; exact sub_sub_cancel m 1

private lemma nbrs_right {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn7 : 7 ≤ n) {v : Fin n}
    (h : (n - 3) / 2 ≤ adjDist (-⟨(n - 1) / 2, half_sub_one_lt hn7⟩) v) :
    v = -1 ∨ v = 0 ∨ v = 1 ∨ v = 2 := by
  have hm2 := fin_half_sub_one_add_self hn_odd hn7
  have h2 := fin_small_two_eq hn7
  set m : Fin n := ⟨(n - 1) / 2, half_sub_one_lt hn7⟩
  rcases adjDist_ge_half_sub_three_mem hn_odd hn7 h with hv | hv | hv | hv <;> rw [hv]
  · right; left; exact neg_add_cancel _
  · right; right; left
    rw [show -m - m = -(m + m) by abel, hm2, neg_neg]
  · left; abel
  · right; right; right
    rw [show -m - (m - 1) = -(m + m) + 1 by abel, hm2, neg_neg, ← h2]

private lemma fin_neg_small_absurd {n : ℕ} [NeZero n] (hn7 : 7 ≤ n) {v : Fin n}
    (hneg : v = -3 ∨ v = -2 ∨ v = -1) (hpos : v = 1 ∨ v = 2 ∨ v = 3) : False := by
  have hx : (-v).val ≤ 3 := by
    rcases hneg with rfl | rfl | rfl <;> rw [neg_neg]
    · rw [fin_small_val_three hn7]
    · rw [fin_small_val_two hn7]; omega
    · rw [fin_small_val_one hn7]; omega
  have hy : v.val ≤ 3 := by
    rcases hpos with rfl | rfl | rfl
    · rw [fin_small_val_one hn7]; omega
    · rw [fin_small_val_two hn7]; omega
    · rw [fin_small_val_three hn7]
  have hypos : 0 < (-v).val + v.val := by
    rcases hpos with rfl | rfl | rfl
    · exact Nat.add_pos_right _ (by rw [fin_small_val_one hn7]; omega)
    · exact Nat.add_pos_right _ (by rw [fin_small_val_two hn7]; omega)
    · exact Nat.add_pos_right _ (by rw [fin_small_val_three hn7]; omega)
  exact fin_neg_ne_of_val_le hn7 hx hy hypos (neg_neg v)

private lemma nbrs_top_inter_bot {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn7 : 7 ≤ n) {v : Fin n}
    (ht : (n - 3) / 2 ≤ adjDist (⟨(n - 1) / 2, half_sub_one_lt hn7⟩ - 1) v)
    (hb : (n - 3) / 2 ≤ adjDist (-(⟨(n - 1) / 2, half_sub_one_lt hn7⟩ - 1)) v) : v = 0 := by
  by_contra hv0
  have h1 : v = -3 ∨ v = -2 ∨ v = -1 := by
    rcases nbrs_top hn_odd hn7 ht with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd h hv0
  have h2 : v = 1 ∨ v = 2 ∨ v = 3 := by
    rcases nbrs_bot hn_odd hn7 hb with h | h | h | h
    · exact absurd h hv0
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  exact fin_neg_small_absurd hn7 h1 h2

private lemma no_five_grid_canonical {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn7 : 7 ≤ n)
    (g : Fin 5 → Fin 5 → Fin n)
    (hg_inj : Function.Injective (fun p : Fin 5 × Fin 5 ↦ g p.1 p.2))
    (hg0 : g 2 2 = 0)
    (hg_adj : ∀ p q : Fin 5 × Fin 5, GridAdj p q → (n - 3) / 2 ≤ adjDist (g p.1 p.2) (g q.1 q.2))
    (hg12 : g 1 2 = ⟨(n - 1) / 2, half_sub_one_lt hn7⟩ - 1)
    (hg32 : g 3 2 = -(⟨(n - 1) / 2, half_sub_one_lt hn7⟩ - 1))
    (hg21 : g 2 1 = ⟨(n - 1) / 2, half_sub_one_lt hn7⟩)
    (hg23 : g 2 3 = -⟨(n - 1) / 2, half_sub_one_lt hn7⟩) : False := by
  have hcell : ∀ {p q : Fin 5 × Fin 5}, p ≠ q → g p.1 p.2 ≠ g q.1 q.2 :=
    fun hpq h ↦ hpq (hg_inj h)
  have h3n_1 : (-3 : Fin n) ≠ -1 := fun h ↦ by
    have hv := congrArg Fin.val (neg_inj.mp h)
    rw [fin_small_val_three hn7, fin_small_val_one hn7] at hv; omega
  have h3n_2 : (-3 : Fin n) ≠ -2 := fun h ↦ by
    have hv := congrArg Fin.val (neg_inj.mp h)
    rw [fin_small_val_three hn7, fin_small_val_two hn7] at hv; omega
  have h2n_1 : (-2 : Fin n) ≠ -1 := fun h ↦ by
    have hv := congrArg Fin.val (neg_inj.mp h)
    rw [fin_small_val_two hn7, fin_small_val_one hn7] at hv; omega
  have h12_eq : (1 : Fin n) ≠ 2 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [fin_small_val_one hn7, fin_small_val_two hn7] at hv; omega
  have h13_eq : (1 : Fin n) ≠ 3 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [fin_small_val_one hn7, fin_small_val_three hn7] at hv; omega
  have h23_eq : (2 : Fin n) ≠ 3 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [fin_small_val_two hn7, fin_small_val_three hn7] at hv; omega
  have hg13 : g 1 3 = -1 := by
    have ha := nbrs_top hn_odd hn7 (hg12 ▸ hg_adj (1, 2) (1, 3) (Or.inl ⟨rfl, Or.inl rfl⟩))
    have hb := nbrs_right hn_odd hn7 (hg23 ▸ hg_adj (2, 3) (1, 3) (Or.inr ⟨rfl, Or.inr rfl⟩))
    have h0 : g 1 3 ≠ 0 := hg0 ▸ hcell (p := (1, 3)) (q := (2, 2)) (by decide)
    rcases ha with h | h | h | h
    · exfalso; rcases hb with h' | h' | h' | h'
      · exact h3n_1 (h.symm.trans h')
      · exact h0 h'
      · exact fin_neg_small_absurd hn7 (Or.inl h) (Or.inl h')
      · exact fin_neg_small_absurd hn7 (Or.inl h) (Or.inr (Or.inl h'))
    · exfalso; rcases hb with h' | h' | h' | h'
      · exact h2n_1 (h.symm.trans h')
      · exact h0 h'
      · exact fin_neg_small_absurd hn7 (Or.inr (Or.inl h)) (Or.inl h')
      · exact fin_neg_small_absurd hn7 (Or.inr (Or.inl h)) (Or.inr (Or.inl h'))
    · exact h
    · exact absurd h h0
  have hg11 : g 1 1 = -2 := by
    have ha := nbrs_top hn_odd hn7 (hg12 ▸ hg_adj (1, 2) (1, 1) (Or.inl ⟨rfl, Or.inr rfl⟩))
    have hb := nbrs_left hn_odd hn7 (hg21 ▸ hg_adj (2, 1) (1, 1) (Or.inr ⟨rfl, Or.inr rfl⟩))
    have h0 : g 1 1 ≠ 0 := hg0 ▸ hcell (p := (1, 1)) (q := (2, 2)) (by decide)
    have h_1 : g 1 1 ≠ -1 := hg13 ▸ hcell (p := (1, 1)) (q := (1, 3)) (by decide)
    rcases ha with h | h | h | h
    · exfalso; rcases hb with h' | h' | h' | h'
      · exact h3n_2 (h.symm.trans h')
      · exact h3n_1 (h.symm.trans h')
      · exact h0 h'
      · exact fin_neg_small_absurd hn7 (Or.inl h) (Or.inl h')
    · exact h
    · exact absurd h h_1
    · exact absurd h h0
  have hg31 : g 3 1 = 1 := by
    have ha := nbrs_left hn_odd hn7 (hg21 ▸ hg_adj (2, 1) (3, 1) (Or.inr ⟨rfl, Or.inl rfl⟩))
    have hb := nbrs_bot hn_odd hn7 (hg32 ▸ hg_adj (3, 2) (3, 1) (Or.inl ⟨rfl, Or.inr rfl⟩))
    have h0 : g 3 1 ≠ 0 := hg0 ▸ hcell (p := (3, 1)) (q := (2, 2)) (by decide)
    rcases hb with h' | h' | h' | h'
    · exact absurd h' h0
    · exact h'
    · exfalso; rcases ha with h | h | h | h
      · exact fin_neg_small_absurd hn7 (Or.inr (Or.inl h)) (Or.inr (Or.inl h'))
      · exact fin_neg_small_absurd hn7 (Or.inr (Or.inr h)) (Or.inr (Or.inl h'))
      · exact h0 h
      · exact h12_eq (h.symm.trans h')
    · exfalso; rcases ha with h | h | h | h
      · exact fin_neg_small_absurd hn7 (Or.inr (Or.inl h)) (Or.inr (Or.inr h'))
      · exact fin_neg_small_absurd hn7 (Or.inr (Or.inr h)) (Or.inr (Or.inr h'))
      · exact h0 h
      · exact h13_eq (h.symm.trans h')
  have hg33 : g 3 3 = 2 := by
    have ha := nbrs_right hn_odd hn7 (hg23 ▸ hg_adj (2, 3) (3, 3) (Or.inr ⟨rfl, Or.inl rfl⟩))
    have hb := nbrs_bot hn_odd hn7 (hg32 ▸ hg_adj (3, 2) (3, 3) (Or.inl ⟨rfl, Or.inl rfl⟩))
    have h0 : g 3 3 ≠ 0 := hg0 ▸ hcell (p := (3, 3)) (q := (2, 2)) (by decide)
    have h1 : g 3 3 ≠ 1 := hg31 ▸ hcell (p := (3, 3)) (q := (3, 1)) (by decide)
    rcases hb with h' | h' | h' | h'
    · exact absurd h' h0
    · exact absurd h' h1
    · exact h'
    · exfalso; rcases ha with h | h | h | h
      · exact fin_neg_small_absurd hn7 (Or.inr (Or.inr h)) (Or.inr (Or.inr h'))
      · exact h0 h
      · exact h1 h
      · exact h23_eq (h.symm.trans h')
  have h24 := nbrs_right hn_odd hn7 (hg23 ▸ hg_adj (2, 3) (2, 4) (Or.inl ⟨rfl, Or.inl rfl⟩))
  rcases h24 with h | h | h | h
  · exact hcell (p := (2, 4)) (q := (1, 3)) (by decide) (h.trans hg13.symm)
  · exact hcell (p := (2, 4)) (q := (2, 2)) (by decide) (h.trans hg0.symm)
  · exact hcell (p := (2, 4)) (q := (3, 1)) (by decide) (h.trans hg31.symm)
  · exact hcell (p := (2, 4)) (q := (3, 3)) (by decide) (h.trans hg33.symm)

private lemma four_nbrs_eq_set {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn7 : 7 ≤ n)
    (g : Fin 5 → Fin 5 → Fin n)
    (hg_inj : Function.Injective (fun p : Fin 5 × Fin 5 ↦ g p.1 p.2))
    (hg0 : g 2 2 = 0)
    (hg_adj : ∀ p q : Fin 5 × Fin 5, GridAdj p q → (n - 3) / 2 ≤ adjDist (g p.1 p.2) (g q.1 q.2)) :
    ({g 1 2, g 2 1, g 3 2, g 2 3} : Finset (Fin n)) =
      {⟨(n - 1) / 2, half_sub_one_lt hn7⟩, -⟨(n - 1) / 2, half_sub_one_lt hn7⟩,
        ⟨(n - 1) / 2, half_sub_one_lt hn7⟩ - 1,
        -(⟨(n - 1) / 2, half_sub_one_lt hn7⟩ - 1)} := by
  let m : Fin n := ⟨(n - 1) / 2, half_sub_one_lt hn7⟩
  let pts : Fin 4 → Fin 5 × Fin 5
    | 0 => (1, 2)
    | 1 => (2, 1)
    | 2 => (3, 2)
    | 3 => (2, 3)
  have hpts_inj : Function.Injective pts := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp [pts] at hij <;>
      first | rfl | exact absurd hij (by decide)
  let sym : Fin 4 → Fin n := fun k ↦ g (pts k).1 (pts k).2
  have hsym_inj : Function.Injective sym := fun i j hij ↦ hpts_inj (hg_inj hij)
  have hset : ({g 1 2, g 2 1, g 3 2, g 2 3} : Finset (Fin n)) = Finset.univ.image sym := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, sym]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp [pts]
  have hcard : ({g 1 2, g 2 1, g 3 2, g 2 3} : Finset (Fin n)).card = 4 := by
    rw [hset, Finset.card_image_of_injective _ hsym_inj, Finset.card_fin]
  have hsub : ({g 1 2, g 2 1, g 3 2, g 2 3} : Finset (Fin n)) ⊆ {m, -m, m - 1, -(m - 1)} := by
    intro v hv
    have hge : (n - 3) / 2 ≤ adjDist 0 v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hg0 ▸ hg_adj (2, 2) (1, 2) (Or.inr ⟨rfl, Or.inr rfl⟩)
      · exact hg0 ▸ hg_adj (2, 2) (2, 1) (Or.inl ⟨rfl, Or.inr rfl⟩)
      · exact hg0 ▸ hg_adj (2, 2) (3, 2) (Or.inr ⟨rfl, Or.inl rfl⟩)
      · exact hg0 ▸ hg_adj (2, 2) (2, 3) (Or.inl ⟨rfl, Or.inl rfl⟩)
    rcases adjDist_ge_half_sub_three_mem hn_odd hn7 hge with h | h | h | h
    all_goals simp only [zero_add, zero_sub] at h; simp [h, m]
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [hcard]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_singleton _).le))))))

private lemma gridAdj_rev_snd {m : ℕ} {p q : Fin (m + 1) × Fin (m + 1)}
    (h : GridAdj p q) : GridAdj (p.1, Fin.rev p.2) (q.1, Fin.rev q.2) := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · exact Or.inl ⟨h1, Or.inr (by simp only [Fin.val_rev]; omega)⟩
  · exact Or.inl ⟨h1, Or.inl (by simp only [Fin.val_rev]; omega)⟩
  · exact Or.inr ⟨congrArg Fin.rev h2, Or.inl h1⟩
  · exact Or.inr ⟨congrArg Fin.rev h2, Or.inr h1⟩

private lemma gridAdj_rev_fst {m : ℕ} {p q : Fin (m + 1) × Fin (m + 1)}
    (h : GridAdj p q) : GridAdj (Fin.rev p.1, p.2) (Fin.rev q.1, q.2) :=
  (gridAdj_swap _ _).mp (gridAdj_rev_snd ((gridAdj_swap p q).mpr h))

private lemma no_five_grid_of_top {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn7 : 7 ≤ n)
    (g : Fin 5 → Fin 5 → Fin n)
    (hg_inj : Function.Injective (fun p : Fin 5 × Fin 5 ↦ g p.1 p.2))
    (hg0 : g 2 2 = 0)
    (hg_adj : ∀ p q : Fin 5 × Fin 5, GridAdj p q → (n - 3) / 2 ≤ adjDist (g p.1 p.2) (g q.1 q.2))
    (hg12 : g 1 2 = ⟨(n - 1) / 2, half_sub_one_lt hn7⟩ - 1) : False := by
  let m : Fin n := ⟨(n - 1) / 2, half_sub_one_lt hn7⟩
  have hm2 : m + m = -1 := fin_half_sub_one_add_self hn_odd hn7
  have h1ne0 : (1 : Fin n) ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [fin_small_val_one hn7, Fin.val_zero] at hv; omega
  have h0_val : (0 : Fin n).val = 0 := Fin.val_zero n
  have hm_ne_sub : m ≠ m - 1 := fun h ↦ h1ne0 (by
    rw [eq_comm, sub_eq_iff_eq_add, left_eq_add] at h; exact h)
  have hm_ne_neg : m ≠ -m := fun h ↦ by
    refine fin_neg_ne_of_val_le hn7 (x := 1) (y := 0)
      (by rw [fin_small_val_one hn7]; omega) (by rw [h0_val]; omega)
      (by rw [fin_small_val_one hn7, h0_val]; omega) ?_
    rw [← hm2]; nth_rw 2 [h]; exact add_neg_cancel m
  have hm_ne_neg_sub : m ≠ -(m - 1) := fun h ↦ by
    refine fin_neg_ne_of_val_le hn7 (x := 2) (y := 0)
      (by rw [fin_small_val_two hn7]; omega) (by rw [h0_val]; omega)
      (by rw [fin_small_val_two hn7, h0_val]; omega) ?_
    have h2eq : -(2 : Fin n) = m + (m - 1) := by
      rw [fin_small_two_eq hn7, show -(1 + 1 : Fin n) = -1 - 1 by abel, ← hm2]; abel
    rw [h2eq]; nth_rw 1 [h]; exact neg_add_cancel (m - 1)
  have hsub_ne_neg_sub : m - 1 ≠ -(m - 1) := fun h ↦ by
    refine fin_neg_ne_of_val_le hn7 (x := 3) (y := 0)
      (by rw [fin_small_val_three hn7]) (by rw [h0_val]; omega)
      (by rw [fin_small_val_three hn7, h0_val]; omega) ?_
    have h3eq : -(3 : Fin n) = (m - 1) + (m - 1) := by
      rw [fin_small_three_eq hn7, show -(1 + 1 + 1 : Fin n) = -1 - (1 + 1) by abel, ← hm2]; abel
    rw [h3eq]; nth_rw 2 [h]; exact add_neg_cancel _
  have hneg_ne_neg_sub : -m ≠ -(m - 1) := fun h ↦ h1ne0 (by
    rw [neg_inj, eq_comm, sub_eq_iff_eq_add, left_eq_add] at h; exact h)
  have hset := four_nbrs_eq_set hn_odd hn7 g hg_inj hg0 hg_adj
  have hmem_neg_sub : -(m - 1) ∈ ({g 1 2, g 2 1, g 3 2, g 2 3} : Finset (Fin n)) := by
    rw [hset]; simp [m]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_neg_sub
  have hg32 : g 3 2 = -(m - 1) := by
    rcases hmem_neg_sub with h | h | h | h
    · exact absurd (hg12.symm.trans h.symm) hsub_ne_neg_sub
    · exfalso
      have h11 := nbrs_top_inter_bot hn_odd hn7
        (hg12 ▸ hg_adj (1, 2) (1, 1) (Or.inl ⟨rfl, Or.inr rfl⟩))
        (h.symm ▸ hg_adj (2, 1) (1, 1) (Or.inr ⟨rfl, Or.inr rfl⟩))
      exact absurd (hg_inj (a₁ := (1, 1)) (a₂ := (2, 2)) (h11.trans hg0.symm)) (by decide)
    · exact h.symm
    · exfalso
      have h13 := nbrs_top_inter_bot hn_odd hn7
        (hg12 ▸ hg_adj (1, 2) (1, 3) (Or.inl ⟨rfl, Or.inl rfl⟩))
        (h.symm ▸ hg_adj (2, 3) (1, 3) (Or.inr ⟨rfl, Or.inr rfl⟩))
      exact absurd (hg_inj (a₁ := (1, 3)) (a₂ := (2, 2)) (h13.trans hg0.symm)) (by decide)
  have hmem_m : m ∈ ({g 1 2, g 2 1, g 3 2, g 2 3} : Finset (Fin n)) := by
    rw [hset]; simp [m]
  have hmem_nm : -m ∈ ({g 1 2, g 2 1, g 3 2, g 2 3} : Finset (Fin n)) := by
    rw [hset]; simp [m]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_m hmem_nm
  have hm_cases : g 2 1 = m ∨ g 2 3 = m := by
    rcases hmem_m with h | h | h | h
    · exact absurd (hg12.symm.trans h.symm) hm_ne_sub.symm
    · exact Or.inl h.symm
    · exact absurd (hg32.symm.trans h.symm) hm_ne_neg_sub.symm
    · exact Or.inr h.symm
  have hnm_cases : g 2 1 = -m ∨ g 2 3 = -m := by
    rcases hmem_nm with h | h | h | h
    · exact absurd (hg12.symm.trans h.symm) (fun heq ↦ hm_ne_neg_sub (by
        rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero]; exact heq))
    · exact Or.inl h.symm
    · exact absurd (hg32.symm.trans h.symm) hneg_ne_neg_sub.symm
    · exact Or.inr h.symm
  rcases hm_cases with h21 | h23
  · have h23 : g 2 3 = -m := by
      rcases hnm_cases with h | h
      · exact absurd (h21.symm.trans h) hm_ne_neg
      · exact h
    exact no_five_grid_canonical hn_odd hn7 g hg_inj hg0 hg_adj hg12 hg32 h21 h23
  · have h21 : g 2 1 = -m := by
      rcases hnm_cases with h | h
      · exact h
      · exact absurd (h23.symm.trans h) hm_ne_neg
    let g' : Fin 5 → Fin 5 → Fin n := fun r c ↦ g r (Fin.rev c)
    have hg'_inj : Function.Injective (fun p : Fin 5 × Fin 5 ↦ g' p.1 p.2) := by
      intro p q hpq
      have h := hg_inj (a₁ := (p.1, Fin.rev p.2)) (a₂ := (q.1, Fin.rev q.2)) hpq
      exact Prod.ext (Prod.mk.inj h).1 (Fin.rev_injective (Prod.mk.inj h).2)
    have hg'_adj : ∀ p q : Fin 5 × Fin 5, GridAdj p q →
        (n - 3) / 2 ≤ adjDist (g' p.1 p.2) (g' q.1 q.2) :=
      fun p q hpq ↦ hg_adj _ _ (gridAdj_rev_snd hpq)
    exact no_five_grid_canonical hn_odd hn7 g' hg'_inj hg0 hg'_adj hg12 hg32 h23 h21

private lemma no_five_grid {n : ℕ} [NeZero n] (hn_odd : Odd n) (hn7 : 7 ≤ n)
    (g : Fin 5 → Fin 5 → Fin n)
    (hg_inj : Function.Injective (fun p : Fin 5 × Fin 5 ↦ g p.1 p.2))
    (hg0 : g 2 2 = 0)
    (hg_adj : ∀ p q : Fin 5 × Fin 5, GridAdj p q → (n - 3) / 2 ≤ adjDist (g p.1 p.2) (g q.1 q.2)) :
    False := by
  let m : Fin n := ⟨(n - 1) / 2, half_sub_one_lt hn7⟩
  have hset := four_nbrs_eq_set hn_odd hn7 g hg_inj hg0 hg_adj
  have hmem : m - 1 ∈ ({g 1 2, g 2 1, g 3 2, g 2 3} : Finset (Fin n)) := by
    rw [hset]; simp [m]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact no_five_grid_of_top hn_odd hn7 g hg_inj hg0 hg_adj h.symm
  · let g' : Fin 5 → Fin 5 → Fin n := fun r c ↦ g c r
    have hg'_inj : Function.Injective (fun p : Fin 5 × Fin 5 ↦ g' p.1 p.2) := by
      intro p q hpq
      have h := hg_inj (a₁ := (p.2, p.1)) (a₂ := (q.2, q.1)) hpq
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    have hg'_adj : ∀ p q : Fin 5 × Fin 5, GridAdj p q →
        (n - 3) / 2 ≤ adjDist (g' p.1 p.2) (g' q.1 q.2) :=
      fun p q hpq ↦ hg_adj _ _ ((gridAdj_swap p q).mpr hpq)
    exact no_five_grid_of_top hn_odd hn7 g' hg'_inj hg0 hg'_adj h.symm
  · let g' : Fin 5 → Fin 5 → Fin n := fun r c ↦ g (Fin.rev r) c
    have hg'_inj : Function.Injective (fun p : Fin 5 × Fin 5 ↦ g' p.1 p.2) := by
      intro p q hpq
      have h := hg_inj (a₁ := (Fin.rev p.1, p.2)) (a₂ := (Fin.rev q.1, q.2)) hpq
      exact Prod.ext (Fin.rev_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
    have hg'_adj : ∀ p q : Fin 5 × Fin 5, GridAdj p q →
        (n - 3) / 2 ≤ adjDist (g' p.1 p.2) (g' q.1 q.2) :=
      fun p q hpq ↦ hg_adj _ _ (gridAdj_rev_fst hpq)
    exact no_five_grid_of_top hn_odd hn7 g' hg'_inj hg0 hg'_adj h.symm
  · let g' : Fin 5 → Fin 5 → Fin n := fun r c ↦ g c (Fin.rev r)
    have hg'_inj : Function.Injective (fun p : Fin 5 × Fin 5 ↦ g' p.1 p.2) := by
      intro p q hpq
      have h := hg_inj (a₁ := (p.2, Fin.rev p.1)) (a₂ := (q.2, Fin.rev q.1)) hpq
      exact Prod.ext (Fin.rev_injective (Prod.mk.inj h).2) (Prod.mk.inj h).1
    have hg'_adj : ∀ p q : Fin 5 × Fin 5, GridAdj p q →
        (n - 3) / 2 ≤ adjDist (g' p.1 p.2) (g' q.1 q.2) :=
      fun p q hpq ↦ hg_adj _ _ ((gridAdj_swap _ _).mpr (gridAdj_rev_fst hpq))
    exact no_five_grid_of_top hn_odd hn7 g' hg'_inj hg0 hg'_adj h.symm

/-- Every `(a, b)`-Sudoku Latin square of order `n` with odd `5 ≤ a` and odd `5 ≤ b` has inner
distance at most `(n - 5) / 2`. -/
theorem innerDist_le_odd_odd_of_isSudoku {n a b : ℕ} {L : LatinSquare (Fin n)}
    (ha : 5 ≤ a) (hb : 5 ≤ b) (hoa : Odd a) (hob : Odd b) (hL : IsSudoku a b L) :
    innerDist L ≤ (n - 5) / 2 := by
  have hn : n = a * b := (isSudoku_iff.mp hL).1
  have hn_odd : Odd n := hn ▸ hoa.mul hob
  have hn25 : 25 ≤ n := hn ▸ Nat.mul_le_mul ha hb
  have : NeZero n := ⟨by omega⟩
  by_contra! hgt
  have hge : (n - 3) / 2 ≤ innerDist L := by obtain ⟨k, rfl⟩ := hn_odd; omega
  let c2 : Fin n := ⟨2, by omega⟩
  let g : Fin 5 → Fin 5 → Fin n := fun r c ↦
    L ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ - L c2 c2
  have hg_inj : Function.Injective (fun p : Fin 5 × Fin 5 ↦ g p.1 p.2) := by
    intro p q hpq
    have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hq1 := q.1.isLt; have hq2 := q.2.isLt
    have hL_eq : L ⟨p.1.val, by omega⟩ ⟨p.2.val, by omega⟩ =
        L ⟨q.1.val, by omega⟩ ⟨q.2.val, by omega⟩ := sub_left_inj.mp hpq
    have hpair := isSudoku_block00_inj hL (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) (by dsimp only; omega) hL_eq
    exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val hpair.1))
      (Fin.ext (by simpa using congrArg Fin.val hpair.2))
  have hg0 : g 2 2 = 0 := sub_self _
  have hg_adj : ∀ p q : Fin 5 × Fin 5, GridAdj p q →
      (n - 3) / 2 ≤ adjDist (g p.1 p.2) (g q.1 q.2) := by
    intro p q hpq
    dsimp only [g]
    rw [sub_eq_add_neg, sub_eq_add_neg, adjDist_shift]
    exact hge.trans (innerDist_le_of_gridAdj L (gridAdj_of_fin_lt (by omega) hpq))
  exact no_five_grid hn_odd (by omega) g hg_inj hg0 hg_adj

/-- For odd `5 ≤ a ≤ b`, the maximum inner distance `sudokuMaxInnerDist a b` is at most
`(a * b - 5) / 2`. -/
theorem sudokuMaxInnerDist_odd_odd_le {a b : ℕ} (ha : 5 ≤ a) (hab : a ≤ b)
    (hoa : Odd a) (hob : Odd b) : sudokuMaxInnerDist a b ≤ (a * b - 5) / 2 := by
  have hb : 5 ≤ b := ha.trans hab
  obtain ⟨L, hL, heq⟩ :=
    exists_sudoku_innerDist_eq_sudokuMaxInnerDist (by omega : 0 < a) (by omega : 0 < b)
  rw [← heq]
  exact innerDist_le_odd_odd_of_isSudoku ha hb hoa hob hL

end OddOddAtLeastFive

end Papers.arxiv_2107_06437
