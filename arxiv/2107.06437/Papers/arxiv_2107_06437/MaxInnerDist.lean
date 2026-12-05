module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Omar A. Garcia (Omar Aceval), Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor,
Caitlin Owens, and Yewen Sun, "Distance in Latin Squares", arXiv:2107.06437,
https://arxiv.org/abs/2107.06437. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2107_06437.Algorithm

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Maximum Inner Distance of Latin Squares and Odd Extremal Classification

Formalization of the extremal inner distance `MiD(L_n)` of general Latin squares of order `n`,
isotopy among shift-by-`k` Latin squares, and the exact classification, enumeration (`4n`), and
isotopy of odd-order Latin squares achieving `MiD(L_n) = (n - 1) / 2` from Omar A. Garcia
(Omar Aceval), Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor, Caitlin Owens, and
Yewen Sun, *Distance in Latin Squares* (`arXiv:2107.06437`,
`main.tex`, `lines 190–208`, `253–263`, `323–381`).

## Main declarations

* `maxInnerDist_one`, `maxInnerDist_two`: small-order evaluations `MiD(L_1) = 0` and
  `MiD(L_2) = 1`.
* `innerDist_le_of_three_le`, `maxInnerDist_le`: general upper bound `innerDist L ≤ (n - 1) / 2`
  and `maxInnerDist n ≤ (n - 1) / 2` for `3 ≤ n`.
* `maxInnerDist_eq`: exact maximum inner distance `maxInnerDist n = (n - 1) / 2` for `3 ≤ n`.
* `isShiftBy_isotopic_circulant`, `isShiftBy_isotopic`: isotopy of every shift-by-`k` Latin square
  (`gcd(|k|, n) = 1`) to `circulantSquare n` and to any other shift-by-`k'` square.
* `odd_maxInnerDist_first_row`, `odd_maxInnerDist_first_col`: rigidity of the first row and first
  column of odd-order extremal Latin squares.
* `oddMaxInnerDistSquare`, `innerDist_oddMaxInnerDistSquare`,
  `eq_oddMaxInnerDistSquare_of_innerDist_eq`, `card_filter_innerDist_eq_half_sub_one`,
  `oddMaxInnerDistSquare_isCirculant_or_isBackCirculant`,
  `oddMaxInnerDistSquare_isotopic_circulant`: explicit `4n`-member family of odd extremal Latin
  squares, completeness via the `3 × 3` obstruction, exact count `4n`, and isotopy to
  `circulantSquare n`.

## Source correspondence

`main.tex`: Section 2 (`\label{MmD Section}`, `lines 190–381`),
Observation (`line 195`), Lemma 2.1, Theorem 2.5,
Lemma 2.6, Lemma 2.7, Theorem 2.8, and Figure 6.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_06437

open LatinSquare

/-! ### Small-Order Observation and General Upper Bound -/

section UpperBound

private lemma innerDist_fin_one (L : LatinSquare (Fin 1)) : innerDist L = 0 := by
  rw [innerDist_def, Nat.sInf_eq_zero]; right; ext d
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro p q hpq _; rcases hpq with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega

/-- The maximum inner distance of order-`1` Latin squares is `0` (there are no adjacent pairs). -/
theorem maxInnerDist_one : maxInnerDist 1 = 0 := by
  have hset : {d : ℕ | ∃ L : LatinSquare (Fin 1), innerDist L = d} = {0} := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨L, hL⟩ ↦ hL.symm.trans (innerDist_fin_one L),
      fun hd ↦ ⟨LatinSquare.add (Fin 1), (innerDist_fin_one _).trans hd.symm⟩⟩
  rw [maxInnerDist_def, hset, csSup_singleton]

private lemma innerDist_fin_two (L : LatinSquare (Fin 2)) : innerDist L = 1 :=
  le_antisymm (innerDist_le_half L) (one_le_innerDist L (by omega))

/-- Every order-`2` Latin square has inner distance `1`, so `maxInnerDist 2 = 1`. -/
theorem maxInnerDist_two : maxInnerDist 2 = 1 := by
  have hset : {d : ℕ | ∃ L : LatinSquare (Fin 2), innerDist L = d} = {1} := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨L, hL⟩ ↦ hL.symm.trans (innerDist_fin_two L),
      fun hd ↦ ⟨LatinSquare.add (Fin 2), (innerDist_fin_two _).trans hd.symm⟩⟩
  rw [maxInnerDist_def, hset, csSup_singleton]

/-- Any Latin square `L` of order `n ≥ 3` satisfies `innerDist L ≤ (n - 1) / 2`. -/
theorem innerDist_le_of_three_le {n : ℕ} (hn : 3 ≤ n) (L : LatinSquare (Fin n)) :
    innerDist L ≤ (n - 1) / 2 := by
  have : NeZero n := ⟨by omega⟩
  rcases Nat.even_or_odd n with heven | hodd
  · have h4 : 4 ≤ n := by obtain ⟨k, rfl⟩ := heven; omega
    let c₀ : Fin n := ⟨0, by omega⟩
    let c₁ : Fin n := ⟨1, by omega⟩
    let c₂ : Fin n := ⟨2, by omega⟩
    have hd01 : innerDist L ≤ adjDist (L 0 c₁) (L 0 c₀) := by
      rw [adjDist_comm]
      exact innerDist_le_of_gridAdj L (p := (0, c₀)) (q := (0, c₁)) (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hd12 : innerDist L ≤ adjDist (L 0 c₁) (L 0 c₂) :=
      innerDist_le_of_gridAdj L (p := (0, c₁)) (q := (0, c₂)) (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hle01 : adjDist (L 0 c₁) (L 0 c₀) ≤ n / 2 := adjDist_le_half _ _
    have hle12 : adjDist (L 0 c₁) (L 0 c₂) ≤ n / 2 := adjDist_le_half _ _
    have hne : L 0 c₀ ≠ L 0 c₂ := fun heq ↦ by
      have hc := congrArg Fin.val (L.row_injective 0 heq)
      dsimp [c₀, c₂] at hc; omega
    have hnotboth : ¬ (adjDist (L 0 c₁) (L 0 c₀) = n / 2 ∧ adjDist (L 0 c₁) (L 0 c₂) = n / 2) :=
      fun ⟨h1, h2⟩ ↦ hne (eq_of_adjDist_eq_half heven h1 h2)
    obtain ⟨k, rfl⟩ := heven; omega
  · have hhalf := innerDist_le_half L
    obtain ⟨k, rfl⟩ := hodd; omega

/-- The maximum inner distance of order-`n` Latin squares is at most `(n - 1) / 2` for `3 ≤ n`. -/
theorem maxInnerDist_le {n : ℕ} (hn : 3 ≤ n) : maxInnerDist n ≤ (n - 1) / 2 := by
  obtain ⟨L, hL⟩ := exists_latinSquare_innerDist_eq_maxInnerDist n (by omega)
  rw [← hL]; exact innerDist_le_of_three_le hn L

end UpperBound

/-! ### Exact Maximum Inner Distance for `3 ≤ n` -/

section MainResult

private lemma adjDist_zero_zmodToFin_natCast {n : ℕ} [NeZero n] {d : ℕ} (hd : d ≤ n / 2) :
    adjDist 0 (zmodToFin n ((d : ℕ) : ZMod n)) = d := by
  have hn : 0 < n := NeZero.pos n
  have hlt : d < n := by omega
  have hz : zmodToFin n ((d : ℕ) : ZMod n) = ⟨d, hlt⟩ := by
    apply (finToZMod n).injective; rw [finToZMod_zmodToFin, finToZMod_apply]
  rw [hz]; exact (adjDist_eq_iff (0 : Fin n) ⟨d, hlt⟩ hd).mpr (Or.inl (zero_add _).symm)

private lemma coprime_half_sub_one_of_odd {n : ℕ} (hn : Odd n) :
    Nat.Coprime n ((n - 1) / 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]; simpa using gcd_mul_sub_div_two (a := 1) (b := n) hn

private lemma exists_odd_maxInnerDist_witness {n : ℕ} [NeZero n] (hn : Odd n) (h3 : 3 ≤ n) :
    ∃ L : LatinSquare (Fin n), innerDist L = (n - 1) / 2 := by
  have hcop : Nat.Coprime (n : ℤ).natAbs (((n - 1) / 2 : ℕ) : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact coprime_half_sub_one_of_odd hn
  have hr1 : (1 : ℤ) ≤ ((n - 1) / 2 : ℕ) := by obtain ⟨k, rfl⟩ := hn; omega
  have hrn : (((n - 1) / 2 : ℕ) : ℤ) < n := by omega
  refine ⟨genAlgoSquare n ((n - 1) / 2 : ℕ) ((n - 1) / 2 : ℕ) n n hcop hcop, ?_⟩
  rw [innerDist_genAlgoSquare_eq (by omega) hr1 hrn hr1 hrn]
  have hgcd1 : ¬ 1 < Nat.gcd n (((n - 1) / 2 : ℕ) : ℤ).natAbs := by
    have hg : Nat.gcd n (((n - 1) / 2 : ℕ) : ℤ).natAbs = 1 := hcop.gcd_eq_one; omega
  simp only [hgcd1, ↓reduceIte, min_self, Int.cast_natCast]
  exact adjDist_zero_zmodToFin_natCast (by omega)

private lemma exists_even_maxInnerDist_witness {n : ℕ} [NeZero n] (hn : Even n) (h3 : 3 ≤ n) :
    ∃ L : LatinSquare (Fin n), innerDist L = (n - 1) / 2 := by
  have h4 : 4 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  have hcop : Nat.Coprime (1 : ℤ).natAbs (((n - 2) / 2 : ℕ) : ℤ).natAbs :=
    Nat.coprime_one_left _
  have hr1 : (1 : ℤ) ≤ ((n - 2) / 2 : ℕ) := by omega
  have hrn : (((n - 2) / 2 : ℕ) : ℤ) < n := by omega
  refine ⟨genAlgoSquare n ((n - 2) / 2 : ℕ) ((n - 2) / 2 : ℕ) 1 1 hcop hcop, ?_⟩
  rw [innerDist_genAlgoSquare_eq (by omega) hr1 hrn hr1 hrn, min_self]
  have hd0 : adjDist 0 (zmodToFin n ((((n - 2) / 2 : ℕ) : ℤ) : ZMod n)) = (n - 2) / 2 := by
    rw [Int.cast_natCast]; exact adjDist_zero_zmodToFin_natCast (by omega)
  have hd1 : adjDist 0 (zmodToFin n (((((n - 2) / 2 : ℕ) : ℤ) + 1 : ℤ) : ZMod n)) = n / 2 := by
    have heq : ((((n - 2) / 2 : ℕ) : ℤ) + 1 : ℤ) = ((n / 2 : ℕ) : ℤ) := by
      obtain ⟨k, rfl⟩ := hn; omega
    rw [heq, Int.cast_natCast]; exact adjDist_zero_zmodToFin_natCast le_rfl
  rw [hd0, hd1]; split_ifs <;> obtain ⟨k, rfl⟩ := hn <;> omega

/-- For every order `n ≥ 3`, the maximum inner distance of order-`n` Latin squares equals
`(n - 1) / 2`. -/
theorem maxInnerDist_eq {n : ℕ} (hn : 3 ≤ n) : maxInnerDist n = (n - 1) / 2 := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm (maxInnerDist_le hn)
  apply le_maxInnerDist_of_exists
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨L, hL⟩ := exists_even_maxInnerDist_witness heven hn; exact ⟨L, hL.ge⟩
  · obtain ⟨L, hL⟩ := exists_odd_maxInnerDist_witness hodd hn; exact ⟨L, hL.ge⟩

end MainResult

/-! ### Isotopy of Shift-by-`k` Latin Squares -/

section ShiftByIsotopy

open Fin.NatCast in
private lemma isShiftBy_iter {n : ℕ} [NeZero n] {L : LatinSquare (Fin n)} {k : ℤ}
    (hL : IsShiftBy L k) :
    ∀ (m : ℕ) (i j : Fin n),
      L (i + (m : Fin n)) (j + zmodToFin n ((m : ℤ) * k : ZMod n)) = L i j
  | 0, i, j => by simp
  | m + 1, i, j => by
    have hi : i + ((m + 1 : ℕ) : Fin n) = (i + (m : Fin n)) + 1 := by
      rw [Nat.cast_add, Nat.cast_one]; abel
    have hj : j + zmodToFin n (((m + 1 : ℕ) : ℤ) * k : ZMod n) =
        (j + zmodToFin n ((m : ℤ) * k : ZMod n)) + zmodToFin n (k : ZMod n) := by
      have hz : (((m + 1 : ℕ) : ℤ) * k : ZMod n) = ((m : ℤ) * k : ZMod n) + (k : ZMod n) := by
        push_cast; ring
      rw [hz, map_add, add_assoc]
    rw [hi, hj, isShiftBy_iff.mp hL, isShiftBy_iter hL m i j]

open Fin.NatCast in
private lemma isShiftBy_row_formula {n : ℕ} [NeZero n] {L : LatinSquare (Fin n)} {k : ℤ}
    (hL : IsShiftBy L k) (r c : Fin n) :
    L r c = L 0 (c - zmodToFin n ((r.val : ℤ) * k : ZMod n)) := by
  have h := isShiftBy_iter hL r.val 0 (c - zmodToFin n ((r.val : ℤ) * k : ZMod n))
  simpa [Fin.cast_val_eq_self, sub_add_cancel] using h

/-- Every shift-by-`k` Latin square of order `n` with `gcd(|k|, n) = 1` is isotopic to the
canonical circulant Latin square `circulantSquare n`. -/
theorem isShiftBy_isotopic_circulant {n : ℕ} [NeZero n] {L : LatinSquare (Fin n)} {k : ℤ}
    (hk : Nat.Coprime k.natAbs n) (hL : IsShiftBy L k) : L.Isotopic (circulantSquare n) := by
  have hbij : Function.Bijective (fun r : Fin n ↦ zmodToFin n ((r.val : ℤ) * k : ZMod n)) := by
    have hb := coprime_increment_bijective (n := n) 0 k hk
    convert hb using 2 with r; congr 1; push_cast; ring
  let σR : Equiv.Perm (Fin n) := Equiv.ofBijective _ hbij
  refine ⟨⟨σR, Equiv.refl (Fin n), (L.rowEquiv 0).symm, fun r c ↦ ?_⟩⟩
  simp only [Equiv.refl_apply, circulantSquare_apply]
  rw [isShiftBy_row_formula hL r c, ← L.rowEquiv_apply 0, Equiv.symm_apply_apply]
  simp only [σR, Equiv.ofBijective_apply]

/-- Any two shift-by-`k` Latin squares of the same order `n` (with increments coprime to `n`)
belong to the same isotopy class. -/
theorem isShiftBy_isotopic {n : ℕ} [NeZero n] {L₁ L₂ : LatinSquare (Fin n)} {k₁ k₂ : ℤ}
    (hk₁ : Nat.Coprime k₁.natAbs n) (hk₂ : Nat.Coprime k₂.natAbs n)
    (hL₁ : IsShiftBy L₁ k₁) (hL₂ : IsShiftBy L₂ k₂) : L₁.Isotopic L₂ :=
  (isShiftBy_isotopic_circulant hk₁ hL₁).trans (isShiftBy_isotopic_circulant hk₂ hL₂).symm

end ShiftByIsotopy

/-! ### First Row and First Column Rigidity for Odd Extremal Squares -/

section OddFirstRowCol

private lemma horiz_adjDist_eq_half_sub_one {n : ℕ} (hn : Odd n) {L : LatinSquare (Fin n)}
    (hL : innerDist L = (n - 1) / 2) (r : Fin n) {m : ℕ} (hm : m + 1 < n) :
    adjDist (L r ⟨m, by omega⟩) (L r ⟨m + 1, hm⟩) = (n - 1) / 2 := by
  have hge : (n - 1) / 2 ≤ adjDist (L r ⟨m, by omega⟩) (L r ⟨m + 1, hm⟩) :=
    hL ▸ innerDist_le_of_gridAdj L (p := (r, ⟨m, by omega⟩)) (q := (r, ⟨m + 1, hm⟩))
      (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hle := adjDist_le_half (L r ⟨m, by omega⟩) (L r ⟨m + 1, hm⟩)
  obtain ⟨k, rfl⟩ := hn; omega

private lemma vert_adjDist_eq_half_sub_one {n : ℕ} (hn : Odd n) {L : LatinSquare (Fin n)}
    (hL : innerDist L = (n - 1) / 2) {m : ℕ} (hm : m + 1 < n) (c : Fin n) :
    adjDist (L ⟨m, by omega⟩ c) (L ⟨m + 1, hm⟩ c) = (n - 1) / 2 := by
  have hge : (n - 1) / 2 ≤ adjDist (L ⟨m, by omega⟩ c) (L ⟨m + 1, hm⟩ c) :=
    hL ▸ innerDist_le_of_gridAdj L (p := (⟨m, by omega⟩, c)) (q := (⟨m + 1, hm⟩, c))
      (Or.inr ⟨rfl, Or.inl rfl⟩)
  have hle := adjDist_le_half (L ⟨m, by omega⟩ c) (L ⟨m + 1, hm⟩ c)
  obtain ⟨k, rfl⟩ := hn; omega

private lemma zmodToFin_mul_half_succ {n : ℕ} [NeZero n] (h3 : 3 ≤ n) (m : ℕ) :
    let μ : Fin n := ⟨(n - 1) / 2, by omega⟩
    zmodToFin n (((m + 1 : ℕ) : ℤ) * (μ.val : ℤ) : ZMod n) =
      zmodToFin n ((m : ℤ) * (μ.val : ℤ) : ZMod n) + μ := by
  intro μ; apply (finToZMod n).injective
  rw [map_add, finToZMod_zmodToFin, finToZMod_zmodToFin, finToZMod_apply]; push_cast; ring

private lemma odd_line_pos_step {n : ℕ} [NeZero n] (h3 : 3 ≤ n) {u : Fin n → Fin n}
    (hu_inj : Function.Injective u)
    (hu_step : ∀ (m : ℕ) (hm : m + 1 < n),
      adjDist (u ⟨m, by omega⟩) (u ⟨m + 1, hm⟩) = (n - 1) / 2)
    (h1 : u ⟨1, by omega⟩ = u 0 + ⟨(n - 1) / 2, by omega⟩) :
    let μ : Fin n := ⟨(n - 1) / 2, by omega⟩
    ∀ (m : ℕ) (hm : m < n),
      u ⟨m, hm⟩ = u 0 + zmodToFin n ((m : ℤ) * (μ.val : ℤ) : ZMod n) := by
  intro μ m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases m with _ | _ | m
    · simp
    · have hμ : zmodToFin n ((1 : ℤ) * (μ.val : ℤ) : ZMod n) = μ := by
        apply (finToZMod n).injective; rw [finToZMod_zmodToFin, finToZMod_apply]; push_cast; ring
      rw [Nat.cast_one, hμ]; exact h1
    · have hm0 : m < n := by omega
      have hm1 : m + 1 < n := by omega
      have ih0 := ih m (by omega) hm0
      have ih1 := ih (m + 1) (by omega) hm1
      have hsucc : u ⟨m + 1, hm1⟩ = u ⟨m, hm0⟩ + μ := by
        rw [ih1, ih0, zmodToFin_mul_half_succ h3 m, add_assoc]
      have hadj := hu_step (m + 1) hm
      rw [adjDist_eq_half_sub_one_iff] at hadj
      rcases hadj with hplus | hminus
      · rw [hplus, hsucc, ih0, zmodToFin_mul_half_succ h3 (m + 1),
          zmodToFin_mul_half_succ h3 m]; abel
      · exfalso
        have heq : u ⟨m + 2, hm⟩ = u ⟨m, hm0⟩ := by rw [hminus, hsucc]; abel
        have hidx := congrArg Fin.val (hu_inj heq); dsimp at hidx; omega

private lemma odd_line_neg_step {n : ℕ} [NeZero n] (h3 : 3 ≤ n) {u : Fin n → Fin n}
    (hu_inj : Function.Injective u)
    (hu_step : ∀ (m : ℕ) (hm : m + 1 < n),
      adjDist (u ⟨m, by omega⟩) (u ⟨m + 1, hm⟩) = (n - 1) / 2)
    (h1 : u ⟨1, by omega⟩ = u 0 - ⟨(n - 1) / 2, by omega⟩) :
    let μ : Fin n := ⟨(n - 1) / 2, by omega⟩
    ∀ (m : ℕ) (hm : m < n),
      u ⟨m, hm⟩ = u 0 - zmodToFin n ((m : ℤ) * (μ.val : ℤ) : ZMod n) := by
  intro μ m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases m with _ | _ | m
    · simp
    · have hμ : zmodToFin n ((1 : ℤ) * (μ.val : ℤ) : ZMod n) = μ := by
        apply (finToZMod n).injective; rw [finToZMod_zmodToFin, finToZMod_apply]; push_cast; ring
      rw [Nat.cast_one, hμ]; exact h1
    · have hm0 : m < n := by omega
      have hm1 : m + 1 < n := by omega
      have ih0 := ih m (by omega) hm0
      have ih1 := ih (m + 1) (by omega) hm1
      have hsucc : u ⟨m + 1, hm1⟩ = u ⟨m, hm0⟩ - μ := by
        rw [ih1, ih0, zmodToFin_mul_half_succ h3 m]; abel
      have hadj := hu_step (m + 1) hm
      rw [adjDist_eq_half_sub_one_iff] at hadj
      rcases hadj with hplus | hminus
      · exfalso
        have heq : u ⟨m + 2, hm⟩ = u ⟨m, hm0⟩ := by rw [hplus, hsucc]; abel
        have hidx := congrArg Fin.val (hu_inj heq); dsimp at hidx; omega
      · rw [hminus, hsucc, ih0, zmodToFin_mul_half_succ h3 (m + 1),
          zmodToFin_mul_half_succ h3 m]; abel

private lemma odd_maxInnerDist_line_cases {n : ℕ} [NeZero n] (h3 : 3 ≤ n) {u : Fin n → Fin n}
    (hu_inj : Function.Injective u)
    (hu_step : ∀ (m : ℕ) (hm : m + 1 < n),
      adjDist (u ⟨m, by omega⟩) (u ⟨m + 1, hm⟩) = (n - 1) / 2) :
    let μ : Fin n := ⟨(n - 1) / 2, by omega⟩
    (∀ j : Fin n, u j = u 0 + zmodToFin n ((j.val : ℤ) * (μ.val : ℤ) : ZMod n)) ∨
      (∀ j : Fin n, u j = u 0 - zmodToFin n ((j.val : ℤ) * (μ.val : ℤ) : ZMod n)) := by
  intro μ
  have h01 := hu_step 0 (by omega)
  rw [adjDist_eq_half_sub_one_iff] at h01
  rcases h01 with hpos | hneg
  · exact Or.inl fun j ↦ odd_line_pos_step h3 hu_inj hu_step hpos j.val j.isLt
  · exact Or.inr fun j ↦ odd_line_neg_step h3 hu_inj hu_step hneg j.val j.isLt

/-- In an odd-order Latin square `L` of order `n ≥ 3` achieving inner distance `(n - 1) / 2`, the
first row progresses along `j` either by `+(n - 1) / 2` or by `-(n - 1) / 2` modulo `n`. -/
theorem odd_maxInnerDist_first_row {n : ℕ} [NeZero n] (hn : Odd n) (h3 : 3 ≤ n)
    {L : LatinSquare (Fin n)} (hL : innerDist L = (n - 1) / 2) :
    let μ : Fin n := ⟨(n - 1) / 2, by omega⟩
    (∀ j : Fin n, L 0 j = L 0 0 + zmodToFin n ((j.val : ℤ) * (μ.val : ℤ) : ZMod n)) ∨
      (∀ j : Fin n, L 0 j = L 0 0 - zmodToFin n ((j.val : ℤ) * (μ.val : ℤ) : ZMod n)) :=
  odd_maxInnerDist_line_cases h3 (L.row_injective 0)
    fun _ hm ↦ horiz_adjDist_eq_half_sub_one hn hL 0 hm

/-- In an odd-order Latin square `L` of order `n ≥ 3` achieving inner distance `(n - 1) / 2`, the
first column progresses along `i` either by `+(n - 1) / 2` or by `-(n - 1) / 2` modulo `n`. -/
theorem odd_maxInnerDist_first_col {n : ℕ} [NeZero n] (hn : Odd n) (h3 : 3 ≤ n)
    {L : LatinSquare (Fin n)} (hL : innerDist L = (n - 1) / 2) :
    let μ : Fin n := ⟨(n - 1) / 2, by omega⟩
    (∀ i : Fin n, L i 0 = L 0 0 + zmodToFin n ((i.val : ℤ) * (μ.val : ℤ) : ZMod n)) ∨
      (∀ i : Fin n, L i 0 = L 0 0 - zmodToFin n ((i.val : ℤ) * (μ.val : ℤ) : ZMod n)) :=
  odd_maxInnerDist_line_cases h3 (L.col_injective 0)
    fun _ hm ↦ vert_adjDist_eq_half_sub_one hn hL hm 0

end OddFirstRowCol

/-! ### Classification, `4n` Count, and Isotopy of Odd Extremal Squares -/

section OddClassification

private def oddSignedStep (n : ℕ) [NeZero n] (s : Bool) (k : ℕ) : Fin n :=
  if s then zmodToFin n ((k : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
  else -zmodToFin n ((k : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)

private lemma oddSignedStep_zero (n : ℕ) [NeZero n] (s : Bool) : oddSignedStep n s 0 = 0 := by
  simp [oddSignedStep]

private lemma oddSignedStep_succ (n : ℕ) [NeZero n] (s : Bool) (k : ℕ) :
    oddSignedStep n s (k + 1) = oddSignedStep n s k + oddSignedStep n s 1 := by
  have hz : zmodToFin n (((k + 1 : ℕ) : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n) =
      zmodToFin n ((k : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n) +
        zmodToFin n ((1 : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n) := by
    rw [← map_add]; congr 1; push_cast; ring
  cases s
  · simp only [oddSignedStep, Bool.false_eq_true, ↓reduceIte]; rw [hz]; abel
  · rw [oddSignedStep, oddSignedStep, oddSignedStep]; simp only [↓reduceIte]; exact hz

private lemma oddSignedStep_one_eq_or {n : ℕ} [NeZero n] (h3 : 3 ≤ n) (s : Bool) :
    let μ : Fin n := ⟨(n - 1) / 2, by omega⟩
    oddSignedStep n s 1 = μ ∨ oddSignedStep n s 1 = -μ := by
  intro μ
  have hμ : zmodToFin n ((1 : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n) = μ := by
    apply (finToZMod n).injective; rw [finToZMod_zmodToFin, finToZMod_apply]; push_cast; ring
  cases s
  · right; rw [oddSignedStep]; simp only [Bool.false_eq_true, ↓reduceIte]; exact congrArg Neg.neg hμ
  · left; rw [oddSignedStep]; simp only [↓reduceIte]; exact hμ

/-- The `4n` canonical odd-order Latin squares achieving maximum inner distance `(n - 1) / 2`,
parameterized by top-left symbol `a : Fin n` and row/column step signs `sr, sc : Bool`. -/
def oddMaxInnerDistSquare (n : ℕ) [NeZero n] (hn : Odd n) (a : Fin n) (sr sc : Bool) :
    LatinSquare (Fin n) where
  toFun i j :=
    a + (if sr then zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
         else -zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) +
        (if sc then zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
         else -zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n))
  row_bijective i := by
    have hcop : Nat.Coprime (((n - 1) / 2 : ℕ) : ℤ).natAbs n := by
      rw [Int.natAbs_natCast, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
      simpa using gcd_mul_sub_div_two (a := 1) (b := n) hn
    have hb := coprime_increment_bijective (n := n) 0 (((n - 1) / 2 : ℕ) : ℤ) hcop
    have hb' : Function.Bijective
        (fun j : Fin n ↦ zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) := by
      convert hb using 2 with j; congr 1
      simp only [zero_add, Int.cast_mul, Int.cast_natCast, mul_comm]
    let rowOffset := a + if sr then zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
      else -zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
    cases sc
    · have hfn : (fun j : Fin n ↦
          rowOffset + if false then zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
          else -zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) =
          (Equiv.addLeft rowOffset) ∘ (Equiv.neg (Fin n)) ∘
            (fun j : Fin n ↦ zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) := by
        funext j; simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply]; rfl
      rw [hfn]
      exact (Equiv.addLeft rowOffset).bijective.comp ((Equiv.neg (Fin n)).bijective.comp hb')
    · have hfn : (fun j : Fin n ↦
          rowOffset + if true then zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
          else -zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) =
          (Equiv.addLeft rowOffset) ∘
            (fun j : Fin n ↦ zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) := by
        funext j; simp only [↓reduceIte, Function.comp_apply]; rfl
      rw [hfn]
      exact (Equiv.addLeft rowOffset).bijective.comp hb'
  col_bijective j := by
    have hcop : Nat.Coprime (((n - 1) / 2 : ℕ) : ℤ).natAbs n := by
      rw [Int.natAbs_natCast, Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
      simpa using gcd_mul_sub_div_two (a := 1) (b := n) hn
    have hb := coprime_increment_bijective (n := n) 0 (((n - 1) / 2 : ℕ) : ℤ) hcop
    have hb' : Function.Bijective
        (fun i : Fin n ↦ zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) := by
      convert hb using 2 with i; congr 1
      simp only [zero_add, Int.cast_mul, Int.cast_natCast, mul_comm]
    let colOffset := if sc then zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
      else -zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
    cases sr
    · have hfn : (fun i : Fin n ↦
          (a + if false then zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
               else -zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) + colOffset) =
          (Equiv.addRight colOffset) ∘ (Equiv.addLeft a) ∘ (Equiv.neg (Fin n)) ∘
            (fun i : Fin n ↦ zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) := by
        funext i; simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply]; rfl
      rw [hfn]
      exact (Equiv.addRight colOffset).bijective.comp
        ((Equiv.addLeft a).bijective.comp ((Equiv.neg (Fin n)).bijective.comp hb'))
    · have hfn : (fun i : Fin n ↦
          (a + if true then zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
               else -zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) + colOffset) =
          (Equiv.addRight colOffset) ∘ (Equiv.addLeft a) ∘
            (fun i : Fin n ↦ zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) := by
        funext i; simp only [↓reduceIte, Function.comp_apply]; rfl
      rw [hfn]
      exact (Equiv.addRight colOffset).bijective.comp ((Equiv.addLeft a).bijective.comp hb')

/-- Evaluating `oddMaxInnerDistSquare n hn a sr sc` at `(i, j)`. -/
@[simp, grind =] lemma oddMaxInnerDistSquare_apply (n : ℕ) [NeZero n] (hn : Odd n) (a : Fin n)
    (sr sc : Bool) (i j : Fin n) :
    oddMaxInnerDistSquare n hn a sr sc i j =
      a + (if sr then zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
           else -zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) +
          (if sc then zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)
           else -zmodToFin n ((j.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n)) := rfl

private lemma oddMaxInnerDistSquare_eq_signedStep (n : ℕ) [NeZero n] (hn : Odd n) (a : Fin n)
    (sr sc : Bool) (i j : Fin n) :
    oddMaxInnerDistSquare n hn a sr sc i j =
      a + oddSignedStep n sr i.val + oddSignedStep n sc j.val := by
  rw [oddMaxInnerDistSquare_apply, oddSignedStep, oddSignedStep]

/-- Every `oddMaxInnerDistSquare n hn a sr sc` achieves inner distance `(n - 1) / 2` for odd
`n ≥ 3`. -/
theorem innerDist_oddMaxInnerDistSquare {n : ℕ} [NeZero n] (hn : Odd n) (h3 : 3 ≤ n)
    (a : Fin n) (sr sc : Bool) :
    innerDist (oddMaxInnerDistSquare n hn a sr sc) = (n - 1) / 2 := by
  apply le_antisymm (innerDist_le_of_three_le h3 _)
  rw [le_innerDist_iff _ (by omega)]
  have hstep_adj : ∀ (x : Fin n) (s : Bool), adjDist x (x + oddSignedStep n s 1) = (n - 1) / 2 :=
    fun x s ↦ (adjDist_eq_half_sub_one_iff x (x + oddSignedStep n s 1)).mpr
      ((oddSignedStep_one_eq_or h3 s).imp
        (fun h ↦ by simp [h]) (fun h ↦ by simp [h, sub_eq_add_neg]))
  intro p q hpq
  rcases hpq with ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩
  · rw [oddMaxInnerDistSquare_eq_signedStep, oddMaxInnerDistSquare_eq_signedStep,
      hrow, ← hcol, oddSignedStep_succ, ← add_assoc]
    exact (hstep_adj _ sc).ge
  · rw [adjDist_comm, oddMaxInnerDistSquare_eq_signedStep, oddMaxInnerDistSquare_eq_signedStep,
      hrow, ← hcol, oddSignedStep_succ, ← add_assoc]
    exact (hstep_adj _ sc).ge
  · rw [oddMaxInnerDistSquare_eq_signedStep, oddMaxInnerDistSquare_eq_signedStep,
      hcol, ← hrow, oddSignedStep_succ,
      show a + (oddSignedStep n sr p.1.val + oddSignedStep n sr 1) + oddSignedStep n sc q.2.val =
        (a + oddSignedStep n sr p.1.val + oddSignedStep n sc q.2.val) +
          oddSignedStep n sr 1 by abel]
    exact (hstep_adj _ sr).ge
  · rw [adjDist_comm, oddMaxInnerDistSquare_eq_signedStep, oddMaxInnerDistSquare_eq_signedStep,
      hcol, ← hrow, oddSignedStep_succ,
      show a + (oddSignedStep n sr q.1.val + oddSignedStep n sr 1) + oddSignedStep n sc q.2.val =
        (a + oddSignedStep n sr q.1.val + oddSignedStep n sc q.2.val) +
          oddSignedStep n sr 1 by abel]
    exact (hstep_adj _ sr).ge

private lemma adjDist_two_step_neg_step {n : ℕ} [NeZero n] (hn : Odd n) (h3 : 3 ≤ n)
    (a : Fin n) (s : Bool) :
    adjDist (a + oddSignedStep n s 2) (a - oddSignedStep n s 1) = (n - 3) / 2 := by
  let δ := oddSignedStep n s 1
  have h2 : oddSignedStep n s 2 = δ + δ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, oddSignedStep_succ]
  rw [h2, show adjDist (a + (δ + δ)) (a - δ) = adjDist ((δ + δ + δ) + (a - δ)) (0 + (a - δ)) by
    congr 1 <;> abel, adjDist_shift, adjDist_comm]
  have h3_zmod : (3 * ((n - 1) / 2 : ℕ) : ZMod n) = (((n - 3) / 2 : ℕ) : ZMod n) := by
    norm_cast
    rw [ZMod.natCast_eq_natCast_iff']
    obtain ⟨k, rfl⟩ := hn
    have h1 : 3 * ((2 * k + 1 - 1) / 2) = 3 * k := by omega
    have h2' : (2 * k + 1 - 3) / 2 = k - 1 := by omega
    rw [h1, h2']
    cases k with
    | zero => omega
    | succ k =>
      have heq : 3 * (k + 1) = (2 * (k + 1) + 1) + k := by omega
      rw [heq, Nat.add_mod_left]; simp
  have h3_eq : δ + δ + δ =
      if s then zmodToFin n (((n - 3) / 2 : ℕ) : ZMod n)
      else -zmodToFin n (((n - 3) / 2 : ℕ) : ZMod n) := by
    apply (finToZMod n).injective
    cases s <;> simp only [δ, oddSignedStep, ↓reduceIte, Bool.false_eq_true, map_add, map_neg,
      finToZMod_zmodToFin, ← h3_zmod] <;> push_cast <;> ring
  rw [h3_eq]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← adjDist_neg, neg_zero, neg_neg]
    exact adjDist_zero_zmodToFin_natCast (by omega)
  · simp only [↓reduceIte]
    exact adjDist_zero_zmodToFin_natCast (by omega)

private lemma four_mul_mu_ne_zero {n : ℕ} [NeZero n] (hn : Odd n) (h3 : 3 ≤ n) :
    let μ : Fin n := ⟨(n - 1) / 2, by omega⟩
    μ + μ + μ + μ ≠ 0 := by
  intro μ heq
  have hz := congrArg (finToZMod n) heq
  simp only [μ, map_add, map_zero, finToZMod_apply] at hz
  have hz' : ((4 * ((n - 1) / 2) : ℕ) : ZMod n) = 0 := by
    calc ((4 * ((n - 1) / 2) : ℕ) : ZMod n)
        = (((n - 1) / 2 : ℕ) : ZMod n) + (((n - 1) / 2 : ℕ) : ZMod n) +
            (((n - 1) / 2 : ℕ) : ZMod n) + (((n - 1) / 2 : ℕ) : ZMod n) := by push_cast; ring
      _ = 0 := hz
  have hdvd : n ∣ 4 * ((n - 1) / 2) := (ZMod.natCast_eq_zero_iff _ n).mp hz'
  have hd4 : n ∣ 4 := (coprime_half_sub_one_of_odd hn).dvd_of_dvd_mul_right hdvd
  have hle : n ≤ 4 := Nat.le_of_dvd (by omega) hd4
  obtain ⟨k, rfl⟩ := hn
  rcases k with _ | _ | k
  · omega
  · norm_num at hd4
  · omega

private lemma odd_maxInnerDist_entry_one_one {n : ℕ} [NeZero n] (hn : Odd n) (h3 : 3 ≤ n)
    {L : LatinSquare (Fin n)} (hL : innerDist L = (n - 1) / 2) (sr sc : Bool)
    (hrow0 : ∀ j : Fin n, L 0 j = L 0 0 + oddSignedStep n sc j.val)
    (hcol0 : ∀ i : Fin n, L i 0 = L 0 0 + oddSignedStep n sr i.val) :
    L ⟨1, by omega⟩ ⟨1, by omega⟩ =
      L 0 0 + oddSignedStep n sr 1 + oddSignedStep n sc 1 := by
  let a := L 0 0
  let i₁ : Fin n := ⟨1, by omega⟩
  let c₁ : Fin n := ⟨1, by omega⟩
  let c₂ : Fin n := ⟨2, by omega⟩
  let δr := oddSignedStep n sr 1
  let δc := oddSignedStep n sc 1
  have hi₁0 : L i₁ 0 = a + δr := hcol0 i₁
  have h0c₁ : L 0 c₁ = a + δc := hrow0 c₁
  have hadj_left : adjDist (L i₁ 0) (L i₁ c₁) = (n - 1) / 2 :=
    horiz_adjDist_eq_half_sub_one hn hL i₁ (by dsimp [i₁]; omega)
  have hchoices_left : L i₁ c₁ = a + δr + δc ∨ L i₁ c₁ = a + δr - δc := by
    rw [adjDist_eq_half_sub_one_iff, hi₁0] at hadj_left
    rcases oddSignedStep_one_eq_or h3 sc with hc | hc
    · change δc = _ at hc; rw [hc]; exact hadj_left
    · change δc = _ at hc; rw [hc]
      rcases hadj_left with h | h
      · right; rw [h]; abel
      · left; rw [h]; abel
  rcases hchoices_left with hok | hbad
  · exact hok
  · exfalso
    by_cases hsrsc : sr = sc
    · subst hsrsc
      have hx : L i₁ c₁ = a := by dsimp [δr, δc] at hbad; rw [hbad]; abel
      have hadj12 : adjDist (L i₁ c₁) (L i₁ c₂) = (n - 1) / 2 :=
        horiz_adjDist_eq_half_sub_one hn hL i₁ (by dsimp [i₁]; omega)
      have hy_choices : L i₁ c₂ = a + δr ∨ L i₁ c₂ = a - δr := by
        rw [adjDist_eq_half_sub_one_iff, hx] at hadj12
        rcases oddSignedStep_one_eq_or h3 sr with hr | hr
        · change δr = _ at hr; rw [hr]; exact hadj12
        · change δr = _ at hr; rw [hr]
          rcases hadj12 with h | h
          · right; rw [h]; abel
          · left; rw [h]; abel
      rcases hy_choices with hy1 | hy2
      · have hcol_eq : c₂ = 0 := L.row_injective i₁ (hy1.trans hi₁0.symm)
        have hval := congrArg Fin.val hcol_eq; dsimp [c₂] at hval; omega
      · have hv12 : adjDist (L 0 c₂) (L i₁ c₂) = (n - 1) / 2 :=
          vert_adjDist_eq_half_sub_one hn hL (by dsimp [c₂]; omega) c₂
        rw [hrow0 c₂, hy2, adjDist_two_step_neg_step hn h3 a sr] at hv12
        obtain ⟨k, rfl⟩ := hn; omega
    · have hneg_step : δr = -δc := by
        dsimp [δr, δc]
        cases sr <;> cases sc
        · exact (hsrsc rfl).elim
        · rw [oddSignedStep, oddSignedStep]; simp
        · rw [oddSignedStep, oddSignedStep]; simp
        · exact (hsrsc rfl).elim
      have hx : L i₁ c₁ = a - δc - δc := by rw [hbad, hneg_step]; abel
      have hadj_top : adjDist (L 0 c₁) (L i₁ c₁) = (n - 1) / 2 :=
        vert_adjDist_eq_half_sub_one hn hL (by dsimp [c₁]; omega) c₁
      rw [adjDist_eq_half_sub_one_iff, h0c₁, hx] at hadj_top
      have h4 : δc + δc + δc + δc = 0 := by
        rcases oddSignedStep_one_eq_or h3 sc with hc | hc <;>
          rcases hadj_top with h | h
        · change δc = _ at hc; rw [hc] at h ⊢
          calc _ = (a + _ + _) - (a - _ - _) := by abel
            _ = 0 := sub_eq_zero.mpr h.symm
        · change δc = _ at hc; rw [hc] at h ⊢
          have h2 : (⟨(n - 1) / 2, by omega⟩ : Fin n) + ⟨(n - 1) / 2, by omega⟩ = 0 := by
            calc _ = (a + _ - _) - (a - _ - _) := by abel
              _ = 0 := sub_eq_zero.mpr h.symm
          calc (⟨(n - 1) / 2, by omega⟩ : Fin n) + ⟨(n - 1) / 2, by omega⟩ +
                ⟨(n - 1) / 2, by omega⟩ + ⟨(n - 1) / 2, by omega⟩
              = ((⟨(n - 1) / 2, by omega⟩ : Fin n) + ⟨(n - 1) / 2, by omega⟩) +
                  (⟨(n - 1) / 2, by omega⟩ + ⟨(n - 1) / 2, by omega⟩) := by abel
            _ = 0 := by rw [h2, add_zero]
        · change δc = _ at hc; rw [hc] at h ⊢
          have h2 : (⟨(n - 1) / 2, by omega⟩ : Fin n) + ⟨(n - 1) / 2, by omega⟩ = 0 := by
            calc _ = (a - -_ - -_) - (a + -_ + _) := by abel
              _ = 0 := sub_eq_zero.mpr h
          calc -(⟨(n - 1) / 2, by omega⟩ : Fin n) + -⟨(n - 1) / 2, by omega⟩ +
                -⟨(n - 1) / 2, by omega⟩ + -⟨(n - 1) / 2, by omega⟩
              = -(((⟨(n - 1) / 2, by omega⟩ : Fin n) + ⟨(n - 1) / 2, by omega⟩) +
                  (⟨(n - 1) / 2, by omega⟩ + ⟨(n - 1) / 2, by omega⟩)) := by abel
            _ = 0 := by rw [h2, add_zero, neg_zero]
        · change δc = _ at hc; rw [hc] at h ⊢
          calc _ = (a + -_ - _) - (a - -_ - -_) := by abel
            _ = 0 := sub_eq_zero.mpr h.symm
      rcases oddSignedStep_one_eq_or h3 sc with hc | hc
      · change δc = _ at hc; rw [hc] at h4; exact four_mul_mu_ne_zero hn h3 h4
      · change δc = _ at hc; rw [hc] at h4
        apply four_mul_mu_ne_zero hn h3; apply neg_injective; rw [neg_zero, ← h4]; abel

/-- Every odd-order Latin square `L` of order `n ≥ 3` with `innerDist L = (n - 1) / 2` belongs to
the `4n`-element family `oddMaxInnerDistSquare n hn a sr sc`. -/
theorem eq_oddMaxInnerDistSquare_of_innerDist_eq {n : ℕ} [NeZero n] (hn : Odd n) (h3 : 3 ≤ n)
    {L : LatinSquare (Fin n)} (hL : innerDist L = (n - 1) / 2) :
    ∃ (a : Fin n) (sr sc : Bool), L = oddMaxInnerDistSquare n hn a sr sc := by
  let a := L 0 0
  obtain ⟨sc, hrow0⟩ : ∃ sc : Bool, ∀ j : Fin n, L 0 j = a + oddSignedStep n sc j.val := by
    rcases odd_maxInnerDist_first_row hn h3 hL with hp | hm
    · exact ⟨true, fun j ↦ by
        simpa only [a, oddSignedStep, ↓reduceIte, Int.cast_natCast] using hp j⟩
    · exact ⟨false, fun j ↦ by
        simpa only [a, oddSignedStep, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast,
          ← sub_eq_add_neg] using hm j⟩
  obtain ⟨sr, hcol0⟩ : ∃ sr : Bool, ∀ i : Fin n, L i 0 = a + oddSignedStep n sr i.val := by
    rcases odd_maxInnerDist_first_col hn h3 hL with hp | hm
    · exact ⟨true, fun i ↦ by
        simpa only [a, oddSignedStep, ↓reduceIte, Int.cast_natCast] using hp i⟩
    · exact ⟨false, fun i ↦ by
        simpa only [a, oddSignedStep, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast,
          ← sub_eq_add_neg] using hm i⟩
  have h11 : L ⟨1, by omega⟩ ⟨1, by omega⟩ =
      a + oddSignedStep n sr 1 + oddSignedStep n sc 1 :=
    odd_maxInnerDist_entry_one_one hn h3 hL sr sc hrow0 hcol0
  have hμ : zmodToFin n (((n - 1) / 2 : ℕ) : ZMod n) = ⟨(n - 1) / 2, by omega⟩ := by
    apply (finToZMod n).injective; rw [finToZMod_zmodToFin, finToZMod_apply]
  have hstep1 : ∀ (m : ℕ) (hm : m + 1 < n),
      adjDist (L ⟨1, by omega⟩ ⟨m, by omega⟩) (L ⟨1, by omega⟩ ⟨m + 1, hm⟩) = (n - 1) / 2 :=
    fun _ hm ↦ horiz_adjDist_eq_half_sub_one hn hL ⟨1, by omega⟩ hm
  have hrow1 : ∀ j : Fin n, L ⟨1, by omega⟩ j =
      a + oddSignedStep n sr 1 + oddSignedStep n sc j.val := by
    cases sc
    · have h1' : L ⟨1, by omega⟩ ⟨1, by omega⟩ =
          L ⟨1, by omega⟩ 0 - ⟨(n - 1) / 2, by omega⟩ := by
        rw [h11, hcol0 ⟨1, by omega⟩]
        simp only [oddSignedStep, Bool.false_eq_true, ↓reduceIte, Nat.cast_one, Int.cast_one,
          one_mul, hμ]
        abel
      intro j
      have h := odd_line_neg_step h3 (L.row_injective ⟨1, by omega⟩) hstep1 h1' j.val j.isLt
      rw [h, hcol0 ⟨1, by omega⟩]
      simp only [oddSignedStep, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast,
        ← sub_eq_add_neg, add_sub_assoc]
    · have h1' : L ⟨1, by omega⟩ ⟨1, by omega⟩ =
          L ⟨1, by omega⟩ 0 + ⟨(n - 1) / 2, by omega⟩ := by
        rw [h11, hcol0 ⟨1, by omega⟩]
        simp only [oddSignedStep, ↓reduceIte, Nat.cast_one, Int.cast_one, one_mul, hμ]
      intro j
      have h := odd_line_pos_step h3 (L.row_injective ⟨1, by omega⟩) hstep1 h1' j.val j.isLt
      rw [h, hcol0 ⟨1, by omega⟩]
      simp only [oddSignedStep, ↓reduceIte, Int.cast_natCast, add_assoc]
  refine ⟨a, sr, sc, LatinSquare.ext fun i j ↦ ?_⟩
  rw [oddMaxInnerDistSquare_eq_signedStep]
  have hall : ∀ (m : ℕ) (hm : m < n),
      L ⟨m, hm⟩ j = a + oddSignedStep n sr m + oddSignedStep n sc j.val := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases m with _ | _ | m
      · simpa [oddSignedStep_zero] using hrow0 j
      · exact hrow1 j
      · have hm0 : m < n := by omega
        have hm1 : m + 1 < n := by omega
        have ih0 := ih m (by omega) hm0
        have ih1 := ih (m + 1) (by omega) hm1
        have hsucc : L ⟨m + 1, hm1⟩ j = L ⟨m, hm0⟩ j + oddSignedStep n sr 1 := by
          rw [ih1, ih0, oddSignedStep_succ]; abel
        have hadj := vert_adjDist_eq_half_sub_one hn hL hm j
        rw [adjDist_eq_half_sub_one_iff] at hadj
        have hstep_choices :
            L ⟨m + 2, hm⟩ j = L ⟨m + 1, hm1⟩ j + oddSignedStep n sr 1 ∨
              L ⟨m + 2, hm⟩ j = L ⟨m + 1, hm1⟩ j - oddSignedStep n sr 1 := by
          rcases oddSignedStep_one_eq_or h3 sr with hr | hr <;>
            rcases hadj with h | h
          · left; rw [h, hr]
          · right; rw [h, hr]
          · right; rw [h, hr]; abel
          · left; rw [h, hr]; abel
        rcases hstep_choices with hplus | hminus
        · rw [hplus, hsucc, ih0, oddSignedStep_succ n sr (m + 1), oddSignedStep_succ n sr m]; abel
        · exfalso
          have heq : L ⟨m + 2, hm⟩ j = L ⟨m, hm0⟩ j := by rw [hminus, hsucc]; abel
          have hidx := congrArg Fin.val (L.col_injective j heq); dsimp at hidx; omega
  exact hall i.val i.isLt

/-- Local `Fintype` instance on `LatinSquare (Fin n)` via subtype equivalence with
`{L : Fin n → Fin n → Fin n // IsLatinSquare L}`. -/
noncomputable local instance instFintypeLatinSquareFin (n : ℕ) :
    Fintype (LatinSquare (Fin n)) := by
  classical
  exact Fintype.ofEquiv {L : Fin n → Fin n → Fin n // IsLatinSquare L}
    { toFun := fun L ↦ ⟨L.1, L.2.1, L.2.2⟩
      invFun := fun L ↦ ⟨L.toFun, L.isLatinSquare⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- For odd `n ≥ 3`, there are exactly `4n` Latin squares of order `n` achieving inner distance
`(n - 1) / 2`. -/
theorem card_filter_innerDist_eq_half_sub_one {n : ℕ} [NeZero n] (hn : Odd n) (h3 : 3 ≤ n) :
    (Finset.univ.filter fun L : LatinSquare (Fin n) ↦ innerDist L = (n - 1) / 2).card =
      4 * n := by
  classical
  let φ : Fin n × Bool × Bool → LatinSquare (Fin n) :=
    fun p ↦ oddMaxInnerDistSquare n hn p.1 p.2.1 p.2.2
  have hinj : Function.Injective φ := by
    rintro ⟨a₁, sr₁, sc₁⟩ ⟨a₂, sr₂, sc₂⟩ h
    have h00 : φ (a₁, sr₁, sc₁) 0 0 = φ (a₂, sr₂, sc₂) 0 0 :=
      congrFun (congrFun (congrArg LatinSquare.toFun h) 0) 0
    simp only [φ, oddMaxInnerDistSquare_eq_signedStep, Fin.val_zero, oddSignedStep_zero,
      add_zero] at h00
    subst h00
    have hμ_ne : (⟨(n - 1) / 2, by omega⟩ : Fin n) ≠ -⟨(n - 1) / 2, by omega⟩ := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [Fin.val_neg] at hv
      split_ifs at hv with h0
      · rw [Fin.ext_iff, Fin.val_zero] at h0; dsimp at h0; obtain ⟨k, rfl⟩ := hn; omega
      · dsimp at hv; obtain ⟨k, rfl⟩ := hn; omega
    have hsr : sr₁ = sr₂ := by
      have h10 : φ (a₁, sr₁, sc₁) ⟨1, by omega⟩ 0 = φ (a₁, sr₂, sc₂) ⟨1, by omega⟩ 0 :=
        congrFun (congrFun (congrArg LatinSquare.toFun h) ⟨1, by omega⟩) 0
      simp only [φ, oddMaxInnerDistSquare_eq_signedStep, Fin.val_zero, oddSignedStep_zero,
        add_zero] at h10
      have hs := add_left_cancel h10
      rcases oddSignedStep_one_eq_or h3 sr₁ with h1 | h1 <;>
        rcases oddSignedStep_one_eq_or h3 sr₂ with h2 | h2
      · cases sr₁ <;> cases sr₂ <;> simp_all [oddSignedStep]
      · exfalso; exact hμ_ne (h1.symm.trans (hs.trans h2))
      · exfalso; exact hμ_ne (h2.symm.trans (hs.symm.trans h1))
      · cases sr₁ <;> cases sr₂ <;> simp_all [oddSignedStep]
    have hsc : sc₁ = sc₂ := by
      have h01 : φ (a₁, sr₁, sc₁) 0 ⟨1, by omega⟩ = φ (a₁, sr₂, sc₂) 0 ⟨1, by omega⟩ :=
        congrFun (congrFun (congrArg LatinSquare.toFun h) 0) ⟨1, by omega⟩
      simp only [φ, oddMaxInnerDistSquare_eq_signedStep, Fin.val_zero, oddSignedStep_zero,
        add_zero] at h01
      have hs := add_left_cancel h01
      rcases oddSignedStep_one_eq_or h3 sc₁ with h1 | h1 <;>
        rcases oddSignedStep_one_eq_or h3 sc₂ with h2 | h2
      · cases sc₁ <;> cases sc₂ <;> simp_all [oddSignedStep]
      · exfalso; exact hμ_ne (h1.symm.trans (hs.trans h2))
      · exfalso; exact hμ_ne (h2.symm.trans (hs.symm.trans h1))
      · cases sc₁ <;> cases sc₂ <;> simp_all [oddSignedStep]
    rw [hsr, hsc]
  have hfilter :
      (Finset.univ.filter fun L : LatinSquare (Fin n) ↦ innerDist L = (n - 1) / 2) =
        Finset.univ.image φ := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, φ]
    refine ⟨fun hL ↦ ?_, ?_⟩
    · obtain ⟨a, sr, sc, rfl⟩ := eq_oddMaxInnerDistSquare_of_innerDist_eq hn h3 hL
      exact ⟨(a, sr, sc), rfl⟩
    · rintro ⟨⟨a, sr, sc⟩, rfl⟩
      exact innerDist_oddMaxInnerDistSquare hn h3 a sr sc
  rw [hfilter, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

private lemma oddSignedStep_fin_add_one {n : ℕ} [NeZero n] (s : Bool) (i : Fin n) :
    oddSignedStep n s (i + 1).val = oddSignedStep n s i.val + oddSignedStep n s 1 := by
  have hi : (((i + 1 : Fin n).val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n) =
      ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n) +
        ((1 : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n) := by
    have hval : (((i + 1 : Fin n).val : ℕ) : ZMod n) = ((i.val : ℕ) : ZMod n) + 1 := by
      rw [← finToZMod_apply, ← finToZMod_apply, map_add, finToZMod_one]
    push_cast at hval ⊢; rw [hval]; ring
  have hz : zmodToFin n (((i + 1 : Fin n).val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n) =
      zmodToFin n ((i.val : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n) +
        zmodToFin n ((1 : ℤ) * ((n - 1) / 2 : ℕ) : ZMod n) := by
    rw [hi, map_add]
  cases s
  · simp only [oddSignedStep, Bool.false_eq_true, ↓reduceIte]; rw [hz]; abel
  · rw [oddSignedStep, oddSignedStep, oddSignedStep]; simp only [↓reduceIte]; exact hz

/-- Every `oddMaxInnerDistSquare n hn a sr sc` is either circulant (`sr ≠ sc`) or back-circulant
(`sr = sc`). -/
theorem oddMaxInnerDistSquare_isCirculant_or_isBackCirculant {n : ℕ} [NeZero n] (hn : Odd n)
    (a : Fin n) (sr sc : Bool) :
    IsCirculant (oddMaxInnerDistSquare n hn a sr sc) ∨
      IsBackCirculant (oddMaxInnerDistSquare n hn a sr sc) := by
  by_cases hsrsc : sr = sc
  · subst hsrsc; right; rw [isBackCirculant_iff]; intro i j
    simp only [oddMaxInnerDistSquare_eq_signedStep, oddSignedStep_fin_add_one]
    have hj : oddSignedStep n sr j.val =
        oddSignedStep n sr (j - 1).val + oddSignedStep n sr 1 := by
      have h := oddSignedStep_fin_add_one sr (j - 1); rwa [sub_add_cancel] at h
    rw [hj]; abel
  · left; rw [isCirculant_iff]; intro i j
    simp only [oddMaxInnerDistSquare_eq_signedStep, oddSignedStep_fin_add_one]
    have hneg : oddSignedStep n sr 1 + oddSignedStep n sc 1 = 0 := by
      cases sr <;> cases sc <;> simp_all [oddSignedStep]
    calc a + (oddSignedStep n sr i.val + oddSignedStep n sr 1) +
          (oddSignedStep n sc j.val + oddSignedStep n sc 1)
        = (a + oddSignedStep n sr i.val + oddSignedStep n sc j.val) +
            (oddSignedStep n sr 1 + oddSignedStep n sc 1) := by abel
      _ = a + oddSignedStep n sr i.val + oddSignedStep n sc j.val := by rw [hneg, add_zero]

/-- Every odd-order extremal Latin square `oddMaxInnerDistSquare n hn a sr sc` is isotopic to the
canonical circulant Latin square `circulantSquare n`. -/
theorem oddMaxInnerDistSquare_isotopic_circulant {n : ℕ} [NeZero n] (hn : Odd n)
    (a : Fin n) (sr sc : Bool) :
    (oddMaxInnerDistSquare n hn a sr sc).Isotopic (circulantSquare n) := by
  rcases oddMaxInnerDistSquare_isCirculant_or_isBackCirculant hn a sr sc with hcirc | hback
  · exact isShiftBy_isotopic_circulant (by simp) hcirc
  · exact isShiftBy_isotopic_circulant (by simp) hback

end OddClassification

end Papers.arxiv_2107_06437
