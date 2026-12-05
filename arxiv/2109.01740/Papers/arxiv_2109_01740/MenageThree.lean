module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly V. Kocharovsky, Vladimir V.
   Kocharovsky, Vladimir Yu. Martyanov, Sergey V. Tarasov, "Exact recursive calculation of
   circulant permanents: A band of different diagonals inside a uniform matrix",
   arXiv:2109.01740 (v1), https://arxiv.org/abs/2109.01740, DOI:
   https://doi.org/10.3390/e23111423. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01740.BandThree
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 3-Ménage Numbers and the Straight 3-Ménage Recurrence (Remark 3.5)

Formalization of Remark 3.5 of Kocharovsky, Kocharovsky, Martyanov, and Tarasov,
*Exact recursive calculation of circulant permanents: A band of different diagonals inside a
uniform matrix* (`arXiv:2109.01740v1`): the `3`-ménage numbers `U^3_n` (OEIS A000183), straight
`3`-ménage numbers `V^3_n` (OEIS A001887), reduced recurrence system at `c₀ = c₁ = c₂ = 0`,
repaired Eq. (``) with its `n = 7` counterexample, the 8th-order recurrence
`` (`11 ≤ n`), and the 4th-order inhomogeneous recurrence
`` (`7 ≤ n`).

## Main declarations

* `menageThree`, `straightMenageThree`, `menageThreeAuxF`: circular `3`-ménage numbers
  `U^3_n = C_n|_{c₀=c₁=c₂=0}`, straight `3`-ménage numbers `V^3_n = A_n|_{c₀=c₁=c₂=0}`, and the
  Fibonacci-Lucas auxiliary sequence `f_n = F_{n+1} + F_{n-1} + 2`.
* `menageThree_eq_card_threeDiscordant`, `straightMenageThree_eq_card_straightThreeDiscordant`:
  combinatorial characterization via `3`-discordant and straight `3`-discordant permutations.
* `menageThree_eq_b3_sub`, `straightMenageThree_system_rea`, `b3_zero_rec`, `a3Sum_zero_rec`,
  `b3Sum_zero_rec`, `c3ColOne_zero_rec`: reduced recurrence system (``..
  ``), with `-1` on `B_{(n-2)}` in `` and counterexample
  `b3Sum_zero_printed_seven_ne`.
* `straightMenageThree_rec`, `straightMenageThree_rec_ge_eight`,
  `straightMenageThree_rec_seven_ne`: 8th-order recurrence (``, `11 ≤ n`
  and down to `8 ≤ n`) and `n = 7` boundary disproof.
* `menageThree_rec_cleared`, `menageThree_rec`, `menageThree_rec_five_ne`,
  `menageThree_rec_six_ne`: 4th-order inhomogeneous recurrence (``, `7 ≤ n`)
  and boundary disproofs.

## Source correspondence

Corresponds to `main.tex`, Section 6, Remark 3.5 (lines 530–573):
* ``..``: `menageThree_eq_b3_sub`, `straightMenageThree_system_rea`,
  `b3_zero_rec`, `a3Sum_zero_rec`, `b3Sum_zero_rec`, `c3ColOne_zero_rec`.
* ``: `menageThree_rec_cleared`, `menageThree_rec`.
* ``: `straightMenageThree_rec`.

## Formalization Notes

* Eq. (``, line 549) prints `-2 B_{(n-2)}` where specialization of Eq.
  (``, line 431) at `c₀ = c₁ = c₂ = 0` gives `- B_{(n-2)}`. At `n = 7`,
  `B_{(7)} = 278` whereas the printed right-hand side evaluates to `272`
  (`b3Sum_zero_printed_seven_ne`, repaired in `b3Sum_zero_rec`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2109_01740

/-! ### 3-Ménage numbers and auxiliary sequences (Remark 3.5) -/

section MenageThreeDefs

/-- Circular `3`-ménage number `U^3_n = C_n|_{c₀ = c₁ = c₂ = 0}` (OEIS A000183, Remark 3.5). -/
@[expose] def menageThree (n : ℕ) : ℕ := C3 n 0 0 0

theorem menageThree_def (n : ℕ) : menageThree n = C3 n 0 0 0 := rfl

/-- Straight `3`-ménage number `V^3_n = A_n|_{c₀ = c₁ = c₂ = 0}` (OEIS A001887, Remark 3.5). -/
@[expose] def straightMenageThree (n : ℕ) : ℕ := A3 n 0 0 0

theorem straightMenageThree_def (n : ℕ) : straightMenageThree n = A3 n 0 0 0 := rfl

/-- Auxiliary Lucas-shifted sequence `f_n = F_{n+1} + F_{n-1} + 2` entering Eq.
(``), where `F_n = Nat.fib n`. -/
@[expose] def menageThreeAuxF (n : ℕ) : ℕ := Nat.fib (n + 1) + Nat.fib (n - 1) + 2

theorem menageThreeAuxF_def (n : ℕ) :
    menageThreeAuxF n = Nat.fib (n + 1) + Nat.fib (n - 1) + 2 := rfl

private lemma menageThree_cast {R : Type*} [CommSemiring R] (n : ℕ) :
    (menageThree n : R) = C3 n (0 : R) 0 0 := by
  rw [menageThree_def, C3_def, C3_def, perm_eq_sum_perm_row, perm_eq_sum_perm_row, Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp only [bandCirc_apply, bandRow_def]
  split_ifs with h
  · have hval : (σ p - p).1 = 0 ∨ (σ p - p).1 = 1 ∨ (σ p - p).1 = 2 := by omega
    rcases hval with h0 | h1 | h2
    · rw [show (⟨(σ p - p).1, h⟩ : Fin 3) = 0 from Fin.ext h0, diag3Tuple_def, diag3Tuple_def]
      simp
    · rw [show (⟨(σ p - p).1, h⟩ : Fin 3) = 1 from Fin.ext h1, diag3Tuple_def, diag3Tuple_def]
      simp
    · rw [show (⟨(σ p - p).1, h⟩ : Fin 3) = 2 from Fin.ext h2, diag3Tuple_def, diag3Tuple_def]
      simp
  · simp

private lemma straightMenageThree_cast {R : Type*} [CommSemiring R] (n : ℕ) :
    (straightMenageThree n : R) = A3 n (0 : R) 0 0 := by
  rw [straightMenageThree_def, A3_def, A3_def, perm_eq_sum_perm_row, perm_eq_sum_perm_row,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp only [matA_def, bandCirc_apply, bandRow_def]
  split_ifs with h1 h2
  · simp
  · have hval : (σ p - p).1 = 0 ∨ (σ p - p).1 = 1 ∨ (σ p - p).1 = 2 := by omega
    rcases hval with h0 | h1' | h2'
    · rw [show (⟨(σ p - p).1, h2⟩ : Fin 3) = 0 from Fin.ext h0, diag3Tuple_def, diag3Tuple_def]
      simp
    · rw [show (⟨(σ p - p).1, h2⟩ : Fin 3) = 1 from Fin.ext h1', diag3Tuple_def, diag3Tuple_def]
      simp
    · rw [show (⟨(σ p - p).1, h2⟩ : Fin 3) = 2 from Fin.ext h2', diag3Tuple_def, diag3Tuple_def]
      simp
  · simp

/-- Combinatorial interpretation of `U^3_n` (Remark 3.5): for `1 ≤ n` (`[NeZero n]`), `U^3_n`
counts `3`-discordant permutations `σ ∈ S_n` with `σ(j) ≠ j, j + 1, j + 2 (mod n)` for all `j`. -/
theorem menageThree_eq_card_threeDiscordant {n : ℕ} [NeZero n] :
    menageThree n =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∀ j : Fin n, σ j ≠ j ∧ σ j ≠ j + 1 ∧ σ j ≠ j + 2).card := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (NeZero.pos n)
  rw [menageThree_def, C3_def, perm_eq_sum_perm_row]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ p : Fin n, bandCirc (n := n) (diag3Tuple (0 : ℕ) 0 0) p (σ p)) =
        if ∀ j : Fin n, σ j ≠ j ∧ σ j ≠ j + 1 ∧ σ j ≠ j + 2 then 1 else 0 := by
    intro σ
    have hband : ∀ j : Fin n,
        bandCirc (n := n) (diag3Tuple (0 : ℕ) 0 0) j (σ j) =
          if 3 ≤ (σ j - j).1 then 1 else 0 := by
      intro j
      simp only [bandCirc_apply, bandRow_def]
      by_cases hlt : (σ j - j).1 < 3
      · rw [dite_eq_left hlt, ite_eq_right (not_le.2 hlt)]
        have hval : (σ j - j).1 = 0 ∨ (σ j - j).1 = 1 ∨ (σ j - j).1 = 2 := by omega
        rcases hval with h0 | h1 | h2
        · rw [show (⟨(σ j - j).1, hlt⟩ : Fin 3) = 0 from Fin.ext h0]; rfl
        · rw [show (⟨(σ j - j).1, hlt⟩ : Fin 3) = 1 from Fin.ext h1]; rfl
        · rw [show (⟨(σ j - j).1, hlt⟩ : Fin 3) = 2 from Fin.ext h2]; rfl
      · rw [dite_eq_right hlt, ite_eq_left (not_lt.1 hlt)]
    have hiff : (∀ j : Fin n, 3 ≤ (σ j - j).1) ↔
        (∀ j : Fin n, σ j ≠ j ∧ σ j ≠ j + 1 ∧ σ j ≠ j + 2) := by
      refine ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
      · have hj := h j
        have hlt : 3 < n := lt_of_le_of_lt hj (σ j - j).isLt
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have h0 : σ j ≠ j := fun heq ↦ by
          rw [heq, sub_self] at hj
          exact absurd hj (by simp)
        have h1 : σ j ≠ j + 1 := fun heq ↦ by
          rw [heq, add_sub_cancel_left] at hj
          have : (1 : Fin (m + 3)).1 = 1 := Fin.val_one' _
          omega
        have h2 : σ j ≠ j + 2 := fun heq ↦ by
          rw [heq, add_sub_cancel_left] at hj
          have : (2 : Fin (m + 3)).1 = 2 := by
            change 2 % (m + 3) = 2; exact Nat.mod_eq_of_lt (by omega)
          omega
        exact ⟨h0, h1, h2⟩
      · have hj := h j
        by_cases hlt3 : n ≤ 3
        · rcases show n = 1 ∨ n = 2 ∨ n = 3 by omega with rfl | rfl | rfl
          · exact absurd (Subsingleton.elim (σ j) j) hj.1
          · have hval : (σ j - j).1 = 0 ∨ (σ j - j).1 = 1 := by omega
            rcases hval with hv | hv
            · exact absurd (sub_eq_zero.1 (Fin.ext hv)) hj.1
            · have hsub : σ j - j = 1 := Fin.ext (by simpa using hv)
              exact absurd (by rw [← hsub]; abel : σ j = j + 1) hj.2.1
          · have hval : (σ j - j).1 = 0 ∨ (σ j - j).1 = 1 ∨ (σ j - j).1 = 2 := by omega
            rcases hval with hv | hv | hv
            · exact absurd (sub_eq_zero.1 (Fin.ext hv)) hj.1
            · have hsub : σ j - j = 1 := Fin.ext (by simpa using hv)
              exact absurd (by rw [← hsub]; abel : σ j = j + 1) hj.2.1
            · have hsub : σ j - j = 2 := Fin.ext (by simpa using hv)
              exact absurd (by rw [← hsub]; abel : σ j = j + 2) hj.2.2
        · have hge4 : 4 ≤ n := by omega
          by_contra hlt
          have hval : (σ j - j).1 = 0 ∨ (σ j - j).1 = 1 ∨ (σ j - j).1 = 2 := by omega
          rcases hval with hv | hv | hv
          · exact hj.1 (sub_eq_zero.1 (Fin.ext hv))
          · have hsub : σ j - j = 1 := by
              ext; rw [hv]; exact (Nat.mod_eq_of_lt (by omega)).symm
            exact hj.2.1 (by rw [← hsub]; abel)
          · have hsub : σ j - j = 2 := by
              ext; rw [hv]; change 2 = 2 % n; exact (Nat.mod_eq_of_lt (by omega)).symm
            exact hj.2.2 (by rw [← hsub]; abel)
    simp_rw [hband]
    by_cases hall : ∀ j : Fin n, 3 ≤ (σ j - j).1
    · rw [ite_eq_left (hiff.1 hall)]
      exact Finset.prod_eq_one fun j _ ↦ ite_eq_left (hall j)
    · rw [ite_eq_right (fun h ↦ hall (hiff.2 h))]
      push Not at hall
      rcases hall with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right (not_le.2 hj₀))
  simp_rw [hterm]
  rw [Finset.sum_boole, Nat.cast_id]

/-- Combinatorial interpretation of the straight `3`-ménage number `V^3_n` (Remark 3.5): for all
`n : ℕ`, `V^3_n` counts permutations `σ ∈ S_n` with `σ(j) ∉ {j, j + 1, j + 2}` (in `ℕ`, without
modular wrap-around). -/
theorem straightMenageThree_eq_card_straightThreeDiscordant (n : ℕ) :
    straightMenageThree n =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ∀ j : Fin n, (σ j).1 ≠ j.1 ∧ (σ j).1 ≠ j.1 + 1 ∧ (σ j).1 ≠ j.1 + 2).card := by
  rw [straightMenageThree_def, A3_def, perm_eq_sum_perm_row]
  have hmat : ∀ p q : Fin n,
      matA (n := n) (diag3Tuple (0 : ℕ) 0 0) p q =
        if q.1 ≠ p.1 ∧ q.1 ≠ p.1 + 1 ∧ q.1 ≠ p.1 + 2 then 1 else 0 := by
    intro p q
    have hp := p.isLt; have hq := q.isLt
    by_cases hlt : n - 3 + q.1 < p.1
    · rw [matA_apply_of_lt _ hlt, ite_eq_left (by omega)]
    · rw [matA_apply_of_le _ (not_lt.1 hlt), bandCirc_apply, bandRow_def]
      have : NeZero n := ⟨by omega⟩
      have hsub : (q - p).1 = if p.1 ≤ q.1 then q.1 - p.1 else n + q.1 - p.1 := by
        rw [Fin.val_sub]; split_ifs with h
        · rw [show n - p.1 + q.1 = (q.1 - p.1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      by_cases hlt3 : (q - p).1 < 3
      · have hnot : ¬ (q.1 ≠ p.1 ∧ q.1 ≠ p.1 + 1 ∧ q.1 ≠ p.1 + 2) := by
          rw [hsub] at hlt3; split_ifs at hlt3 <;> omega
        rw [dite_eq_left hlt3, ite_eq_right hnot]
        have hval : (q - p).1 = 0 ∨ (q - p).1 = 1 ∨ (q - p).1 = 2 := by omega
        rcases hval with h0 | h1 | h2
        · rw [show (⟨(q - p).1, hlt3⟩ : Fin 3) = 0 from Fin.ext h0]; rfl
        · rw [show (⟨(q - p).1, hlt3⟩ : Fin 3) = 1 from Fin.ext h1]; rfl
        · rw [show (⟨(q - p).1, hlt3⟩ : Fin 3) = 2 from Fin.ext h2]; rfl
      · have hcond : q.1 ≠ p.1 ∧ q.1 ≠ p.1 + 1 ∧ q.1 ≠ p.1 + 2 := by
          rw [hsub] at hlt3; split_ifs at hlt3 <;> omega
        rw [dite_eq_right hlt3, ite_eq_left hcond]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ p : Fin n, matA (n := n) (diag3Tuple (0 : ℕ) 0 0) p (σ p)) =
        if ∀ j : Fin n, (σ j).1 ≠ j.1 ∧ (σ j).1 ≠ j.1 + 1 ∧ (σ j).1 ≠ j.1 + 2 then 1 else 0 := by
    intro σ
    simp_rw [hmat]
    by_cases hall : ∀ j : Fin n, (σ j).1 ≠ j.1 ∧ (σ j).1 ≠ j.1 + 1 ∧ (σ j).1 ≠ j.1 + 2
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one fun j _ ↦ ite_eq_left (hall j)
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨j₀, hj₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right ?_)
      omega
  simp_rw [hterm]
  rw [Finset.sum_boole, Nat.cast_id]

end MenageThreeDefs

/-! ### Fast Laplace evaluator (`n ≤ 6`) and reduced Remark 3.5 recurrence system -/

section Remark35System

private def fastPerm : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, M =>
    ((List.finRange (n + 1)).map fun j ↦
      let a := M 0 j
      if a = 0 then 0 else a * fastPerm n (minor1 M 0 j)).sum

private lemma sum_univ_eq_list_sum_finRange :
    ∀ {n : ℕ} (f : Fin n → ℤ), (∑ j : Fin n, f j) = ((List.finRange n).map f).sum
  | 0, _ => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_succ, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
      sum_univ_eq_list_sum_finRange (fun j ↦ f j.succ)]
    rfl

private lemma perm_eq_fastPerm :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ), perm M = fastPerm n M
  | 0, M => perm_fin_zero M
  | n + 1, M => by
    rw [perm_succ_row_zero, fastPerm, sum_univ_eq_list_sum_finRange]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    dsimp only
    by_cases h : M 0 j = 0
    · simp [h]
    · rw [ite_eq_right h, perm_eq_fastPerm n (minor1 M 0 j)]

private def fastSumColOnes (f : (m : ℕ) → Matrix (Fin m) (Fin m) ℤ) (n : ℕ) : ℤ :=
  ((List.finRange (n - 1)).map fun l ↦ fastPerm (n - 1) (colOnes (f (n - 1)) l)).sum

private lemma sumColOnes_eq_fastSumColOnes (f : (m : ℕ) → Matrix (Fin m) (Fin m) ℤ) (n : ℕ) :
    sumColOnes f n = fastSumColOnes f n := by
  rw [sumColOnes_def, fastSumColOnes, sum_univ_eq_list_sum_finRange]
  congr 1
  refine List.map_congr_left fun l _ ↦ ?_
  exact perm_eq_fastPerm (n - 1) (colOnes (f (n - 1)) l)

private lemma a3_zero_three : A3 3 (0 : ℤ) 0 0 = 0 := by rw [A3_def, perm_eq_fastPerm]; decide
private lemma a3_zero_four : A3 4 (0 : ℤ) 0 0 = 1 := by rw [A3_def, perm_eq_fastPerm]; decide
private lemma a3_zero_five : A3 5 (0 : ℤ) 0 0 = 5 := by rw [A3_def, perm_eq_fastPerm]; decide
private lemma a3_zero_six : A3 6 (0 : ℤ) 0 0 = 33 := by rw [A3_def, perm_eq_fastPerm]; decide

private lemma b3_zero_three : B3 3 (0 : ℤ) 0 0 = 0 := by rw [B3_def, perm_eq_fastPerm]; decide
private lemma b3_zero_four : B3 4 (0 : ℤ) 0 0 = 1 := by rw [B3_def, perm_eq_fastPerm]; decide
private lemma b3_zero_five : B3 5 (0 : ℤ) 0 0 = 4 := by rw [B3_def, perm_eq_fastPerm]; decide
private lemma b3_zero_six : B3 6 (0 : ℤ) 0 0 = 29 := by rw [B3_def, perm_eq_fastPerm]; decide

private lemma b3Sum_zero_four : B3Sum 4 (0 : ℤ) 0 0 = 1 := by
  rw [B3Sum_def, sumColOnes_eq_fastSumColOnes]; decide
private lemma a3Sum_zero_five : A3Sum 5 (0 : ℤ) 0 0 = 8 := by
  rw [A3Sum_def, sumColOnes_eq_fastSumColOnes]; decide
private lemma a3Sum_zero_six : A3Sum 6 (0 : ℤ) 0 0 = 46 := by
  rw [A3Sum_def, sumColOnes_eq_fastSumColOnes]; decide

/-- Remark 3.5 (``): `U^3_n = B_n - 2 V^3_{n-1} + B_{n-2}` for `5 ≤ n`. -/
theorem menageThree_eq_b3_sub {n : ℕ} (hn : 5 ≤ n) :
    (menageThree n : ℤ) =
      B3 n (0 : ℤ) 0 0 - 2 * (straightMenageThree (n - 1) : ℤ) + B3 (n - 2) (0 : ℤ) 0 0 := by
  rw [menageThree_cast, straightMenageThree_cast, c3_formula_k3 hn (0 : ℤ) 0 0]
  ring

/-- Remark 3.5 (``): for `7 ≤ n`,
`V^3_n = A_{(n)} - C^{(1)}_{n-1} - V^3_{n-1} - A_{(n-2)} - 2 V^3_{n-2} - V^3_{n-3} + V^3_{n-4}`
at `c₀ = c₁ = c₂ = 0`. -/
theorem straightMenageThree_system_rea {n : ℕ} (hn : 7 ≤ n) :
    (straightMenageThree n : ℤ) =
      A3Sum n (0 : ℤ) 0 0 - C3ColOne (n - 2) (0 : ℤ) 0 0 -
        (straightMenageThree (n - 1) : ℤ) - A3Sum (n - 2) (0 : ℤ) 0 0 -
        2 * (straightMenageThree (n - 2) : ℤ) - (straightMenageThree (n - 3) : ℤ) +
        (straightMenageThree (n - 4) : ℤ) := by
  have h1 := rea_eq (by omega : 4 ≤ n) (0 : ℤ) 0 0
  have h2 := rea_colTwo_eq hn (0 : ℤ) 0 0
  simp only [straightMenageThree_cast]
  linear_combination h1 - h2

/-- Remark 3.5 (``): for `5 ≤ n`,
`B_n = B_{(n)} - 2 V^3_{n-1} - 2 V^3_{n-2} + B_{n-2}` at `c₀ = c₁ = c₂ = 0`. -/
theorem b3_zero_rec {n : ℕ} (hn : 5 ≤ n) :
    B3 n (0 : ℤ) 0 0 =
      B3Sum n (0 : ℤ) 0 0 - 2 * (straightMenageThree (n - 1) : ℤ) -
        2 * (straightMenageThree (n - 2) : ℤ) + B3 (n - 2) (0 : ℤ) 0 0 := by
  have h := reb_eq hn (0 : ℤ) 0 0
  simp only [straightMenageThree_cast]
  linear_combination h

/-- Remark 3.5 (``): for `7 ≤ n`,
`A_{(n)} = (n - 2) C^{(1)}_{n-1} + V^3_{n-1} + 2 A_{(n-1)} + B_{(n-1)} + A_{(n-2)} - 2 B_{(n-2)} -
V^3_{n-3}` at `c₀ = c₁ = c₂ = 0`. -/
theorem a3Sum_zero_rec {n : ℕ} (hn : 7 ≤ n) :
    A3Sum n (0 : ℤ) 0 0 =
      ((n - 2 : ℕ) : ℤ) * C3ColOne (n - 2) (0 : ℤ) 0 0 + (straightMenageThree (n - 1) : ℤ) +
        2 * A3Sum (n - 1) (0 : ℤ) 0 0 + B3Sum (n - 1) (0 : ℤ) 0 0 +
        A3Sum (n - 2) (0 : ℤ) 0 0 - 2 * B3Sum (n - 2) (0 : ℤ) 0 0 -
        (straightMenageThree (n - 3) : ℤ) := by
  have h1 := rea_sum_eq hn (0 : ℤ) 0 0
  have h2 := rea_colTwo_eq hn (0 : ℤ) 0 0
  have hcast : ((n - 2 : ℕ) : ℤ) = ((n - 3 : ℕ) : ℤ) + 1 := by omega
  simp only [straightMenageThree_cast]
  rw [hcast]
  linear_combination h1 + h2

/-- Repaired Remark 3.5 Eq. (``): for `6 ≤ n`,
`B_{(n)} = (n - 3) C^{(1)}_{n-1} + 2 V^3_{n-1} + 2 A_{(n-1)} - B_{(n-2)} - 2 V^3_{n-3}`
at `c₀ = c₁ = c₂ = 0` (the source prints `-2 B_{(n-2)}` instead of `- B_{(n-2)}`). -/
theorem b3Sum_zero_rec {n : ℕ} (hn : 6 ≤ n) :
    B3Sum n (0 : ℤ) 0 0 =
      ((n - 3 : ℕ) : ℤ) * C3ColOne (n - 2) (0 : ℤ) 0 0 +
        2 * (straightMenageThree (n - 1) : ℤ) + 2 * A3Sum (n - 1) (0 : ℤ) 0 0 -
        B3Sum (n - 2) (0 : ℤ) 0 0 - 2 * (straightMenageThree (n - 3) : ℤ) := by
  have h := reb_sum_eq hn (0 : ℤ) 0 0
  simp only [straightMenageThree_cast]
  linear_combination h

/-- Remark 3.5 (``): for `6 ≤ n`,
`C^{(1)}_n = (n - 3) C^{(1)}_{n-1} + B_{n-1} + 2 A_{(n-1)} - B_{(n-2)} - 2 V^3_{n-2} -
2 V^3_{n-3}` at `c₀ = c₁ = c₂ = 0`. -/
theorem c3ColOne_zero_rec {n : ℕ} (hn : 6 ≤ n) :
    C3ColOne (n - 1) (0 : ℤ) 0 0 =
      ((n - 3 : ℕ) : ℤ) * C3ColOne (n - 2) (0 : ℤ) 0 0 + B3 (n - 1) (0 : ℤ) 0 0 +
        2 * A3Sum (n - 1) (0 : ℤ) 0 0 - B3Sum (n - 2) (0 : ℤ) 0 0 -
        2 * (straightMenageThree (n - 2) : ℤ) - 2 * (straightMenageThree (n - 3) : ℤ) := by
  have h := rec_eq hn (0 : ℤ) 0 0
  simp only [straightMenageThree_cast]
  linear_combination h

private lemma b3Sum_zero_five : B3Sum 5 (0 : ℤ) 0 0 = 6 := by
  have h := b3_zero_rec (n := 5) (by decide)
  rw [b3_zero_five, b3_zero_three, straightMenageThree_cast, straightMenageThree_cast,
    a3_zero_four, a3_zero_three] at h
  linarith

private lemma b3Sum_zero_six : B3Sum 6 (0 : ℤ) 0 0 = 40 := by
  have h := b3_zero_rec (n := 6) (by decide)
  rw [b3_zero_six, b3_zero_four, straightMenageThree_cast, straightMenageThree_cast,
    a3_zero_five, a3_zero_four] at h
  linarith

private lemma cOne3_zero_five : C3ColOne 4 (0 : ℤ) 0 0 = 5 := by
  have h := c3ColOne_eq_b3 (n := 5) (by decide) (0 : ℤ) 0 0
  simpa [b3_zero_five, b3_zero_four, b3_zero_three] using h

private lemma cOne3_zero_six : C3ColOne 5 (0 : ℤ) 0 0 = 32 := by
  have h := c3ColOne_eq_b3 (n := 6) (by decide) (0 : ℤ) 0 0
  simpa [b3_zero_six, b3_zero_five, b3_zero_four] using h

private lemma b3Sum_zero_seven : B3Sum 7 (0 : ℤ) 0 0 = 278 := by
  have h := b3Sum_zero_rec (n := 7) (by decide)
  rw [cOne3_zero_six, straightMenageThree_cast, a3_zero_six, a3Sum_zero_six, b3Sum_zero_five,
    straightMenageThree_cast, a3_zero_four] at h
  norm_num at h; exact h

/-- Counterexample witness at `n = 7` for the typographical `-2 B_{(n-2)}` coefficient in Eq.
(``, line 549): `B_{(7)} = 278`, whereas the printed formula evaluates to
`272`. -/
theorem b3Sum_zero_printed_seven_ne :
    B3Sum 7 (0 : ℤ) 0 0 = 278 ∧
      ((7 - 3 : ℕ) : ℤ) * C3ColOne 5 (0 : ℤ) 0 0 +
        2 * (straightMenageThree 6 : ℤ) + 2 * A3Sum 6 (0 : ℤ) 0 0 -
        2 * B3Sum 5 (0 : ℤ) 0 0 - 2 * (straightMenageThree 4 : ℤ) = 272 := by
  refine ⟨b3Sum_zero_seven, ?_⟩
  rw [cOne3_zero_six, straightMenageThree_cast, a3_zero_six, a3Sum_zero_six, b3Sum_zero_five,
    straightMenageThree_cast, a3_zero_four]
  norm_num

end Remark35System

/-! ### Explicit small values and 8th-order recurrence for straight 3-ménage numbers -/

section StraightMenageThreeRec

private lemma a3Sum_zero_seven : A3Sum 7 (0 : ℤ) 0 0 = 320 := by
  have h := a3Sum_zero_rec (n := 7) (by decide)
  rw [cOne3_zero_six, straightMenageThree_cast, a3_zero_six, a3Sum_zero_six, b3Sum_zero_six,
    a3Sum_zero_five, b3Sum_zero_five, straightMenageThree_cast, a3_zero_four] at h
  norm_num at h; exact h

private lemma a3_zero_seven : A3 7 (0 : ℤ) 0 0 = 236 := by
  have h := straightMenageThree_system_rea (n := 7) (by decide)
  rw [straightMenageThree_cast, straightMenageThree_cast, straightMenageThree_cast,
    straightMenageThree_cast, straightMenageThree_cast, a3Sum_zero_seven, cOne3_zero_six,
    a3_zero_six, a3Sum_zero_five, a3_zero_five, a3_zero_four, a3_zero_three] at h
  norm_num at h; exact h

private lemma b3_zero_seven : B3 7 (0 : ℤ) 0 0 = 206 := by
  have h := b3_zero_rec (n := 7) (by decide)
  rw [b3Sum_zero_seven, straightMenageThree_cast, straightMenageThree_cast, a3_zero_six,
    a3_zero_five, b3_zero_five] at h
  norm_num at h; exact h

private lemma cOne3_zero_seven : C3ColOne 6 (0 : ℤ) 0 0 = 231 := by
  have h := c3ColOne_eq_b3 (n := 7) (by decide) (0 : ℤ) 0 0
  simpa [b3_zero_seven, b3_zero_six, b3_zero_five] using h

private lemma b3Sum_zero_eight : B3Sum 8 (0 : ℤ) 0 0 = 2217 := by
  have h := b3Sum_zero_rec (n := 8) (by decide)
  rw [cOne3_zero_seven, straightMenageThree_cast, a3_zero_seven, a3Sum_zero_seven,
    b3Sum_zero_six, straightMenageThree_cast, a3_zero_five] at h
  norm_num at h; exact h

private lemma a3Sum_zero_eight : A3Sum 8 (0 : ℤ) 0 0 = 2501 := by
  have h := a3Sum_zero_rec (n := 8) (by decide)
  rw [cOne3_zero_seven, straightMenageThree_cast, a3_zero_seven, a3Sum_zero_seven,
    b3Sum_zero_seven, a3Sum_zero_six, b3Sum_zero_six, straightMenageThree_cast, a3_zero_five] at h
  norm_num at h; exact h

private lemma a3_zero_eight : A3 8 (0 : ℤ) 0 0 = 1918 := by
  have h := straightMenageThree_system_rea (n := 8) (by decide)
  rw [straightMenageThree_cast, straightMenageThree_cast, straightMenageThree_cast,
    straightMenageThree_cast, straightMenageThree_cast, a3Sum_zero_eight, cOne3_zero_seven,
    a3_zero_seven, a3Sum_zero_six, a3_zero_six, a3_zero_five, a3_zero_four] at h
  norm_num at h; exact h

private lemma b3_zero_eight : B3 8 (0 : ℤ) 0 0 = 1708 := by
  have h := b3_zero_rec (n := 8) (by decide)
  rw [b3Sum_zero_eight, straightMenageThree_cast, straightMenageThree_cast, a3_zero_seven,
    a3_zero_six, b3_zero_six] at h
  norm_num at h; exact h

private lemma cOne3_zero_eight : C3ColOne 7 (0 : ℤ) 0 0 = 1885 := by
  have h := c3ColOne_eq_b3 (n := 8) (by decide) (0 : ℤ) 0 0
  simpa [b3_zero_eight, b3_zero_seven, b3_zero_six] using h

private lemma b3Sum_zero_nine : B3Sum 9 (0 : ℤ) 0 0 = 19804 := by
  have h := b3Sum_zero_rec (n := 9) (by decide)
  rw [cOne3_zero_eight, straightMenageThree_cast, a3_zero_eight, a3Sum_zero_eight,
    b3Sum_zero_seven, straightMenageThree_cast, a3_zero_six] at h
  norm_num at h; exact h

private lemma a3Sum_zero_nine : A3Sum 9 (0 : ℤ) 0 0 = 22063 := by
  have h := a3Sum_zero_rec (n := 9) (by decide)
  rw [cOne3_zero_eight, straightMenageThree_cast, a3_zero_eight, a3Sum_zero_eight,
    b3Sum_zero_eight, a3Sum_zero_seven, b3Sum_zero_seven, straightMenageThree_cast,
    a3_zero_six] at h
  norm_num at h; exact h

private lemma a3_zero_nine : A3 9 (0 : ℤ) 0 0 = 17440 := by
  have h := straightMenageThree_system_rea (n := 9) (by decide)
  rw [straightMenageThree_cast, straightMenageThree_cast, straightMenageThree_cast,
    straightMenageThree_cast, straightMenageThree_cast, a3Sum_zero_nine, cOne3_zero_eight,
    a3_zero_eight, a3Sum_zero_seven, a3_zero_seven, a3_zero_six, a3_zero_five] at h
  norm_num at h; exact h

private lemma b3_zero_nine : B3 9 (0 : ℤ) 0 0 = 15702 := by
  have h := b3_zero_rec (n := 9) (by decide)
  rw [b3Sum_zero_nine, straightMenageThree_cast, straightMenageThree_cast, a3_zero_eight,
    a3_zero_seven, b3_zero_seven] at h
  norm_num at h; exact h

private lemma cOne3_zero_nine : C3ColOne 8 (0 : ℤ) 0 0 = 17204 := by
  have h := c3ColOne_eq_b3 (n := 9) (by decide) (0 : ℤ) 0 0
  simpa [b3_zero_nine, b3_zero_eight, b3_zero_seven] using h

private lemma b3Sum_zero_ten : B3Sum 10 (0 : ℤ) 0 0 = 196745 := by
  have h := b3Sum_zero_rec (n := 10) (by decide)
  rw [cOne3_zero_nine, straightMenageThree_cast, a3_zero_nine, a3Sum_zero_nine, b3Sum_zero_eight,
    straightMenageThree_cast, a3_zero_seven] at h
  norm_num at h; exact h

private lemma a3Sum_zero_ten : A3Sum 10 (0 : ℤ) 0 0 = 216833 := by
  have h := a3Sum_zero_rec (n := 10) (by decide)
  rw [cOne3_zero_nine, straightMenageThree_cast, a3_zero_nine, a3Sum_zero_nine, b3Sum_zero_nine,
    a3Sum_zero_eight, b3Sum_zero_eight, straightMenageThree_cast, a3_zero_seven] at h
  norm_num at h; exact h

private lemma a3_zero_ten : A3 10 (0 : ℤ) 0 0 = 175649 := by
  have h := straightMenageThree_system_rea (n := 10) (by decide)
  rw [straightMenageThree_cast, straightMenageThree_cast, straightMenageThree_cast,
    straightMenageThree_cast, straightMenageThree_cast, a3Sum_zero_ten, cOne3_zero_nine,
    a3_zero_nine, a3Sum_zero_eight, a3_zero_eight, a3_zero_seven, a3_zero_six] at h
  norm_num at h; exact h

private lemma b3_zero_ten : B3 10 (0 : ℤ) 0 0 = 159737 := by
  have h := b3_zero_rec (n := 10) (by decide)
  rw [b3Sum_zero_ten, straightMenageThree_cast, straightMenageThree_cast, a3_zero_nine,
    a3_zero_eight, b3_zero_eight] at h
  norm_num at h; exact h

private lemma c3_zero_three : C3 3 (0 : ℤ) 0 0 = 0 := by rw [C3_def, perm_eq_fastPerm]; decide
private lemma c3_zero_four : C3 4 (0 : ℤ) 0 0 = 1 := by rw [C3_def, perm_eq_fastPerm]; decide
private lemma c3_zero_five : C3 5 (0 : ℤ) 0 0 = 2 := by
  have h := menageThree_eq_b3_sub (n := 5) (by decide)
  rw [menageThree_cast, b3_zero_five, straightMenageThree_cast, a3_zero_four, b3_zero_three] at h
  norm_num at h; exact h
private lemma c3_zero_six : C3 6 (0 : ℤ) 0 0 = 20 := by
  have h := menageThree_eq_b3_sub (n := 6) (by decide)
  rw [menageThree_cast, b3_zero_six, straightMenageThree_cast, a3_zero_five, b3_zero_four] at h
  norm_num at h; exact h
private lemma c3_zero_seven : C3 7 (0 : ℤ) 0 0 = 144 := by
  have h := menageThree_eq_b3_sub (n := 7) (by decide)
  rw [menageThree_cast, b3_zero_seven, straightMenageThree_cast, a3_zero_six, b3_zero_five] at h
  norm_num at h; exact h
private lemma c3_zero_eight : C3 8 (0 : ℤ) 0 0 = 1265 := by
  have h := menageThree_eq_b3_sub (n := 8) (by decide)
  rw [menageThree_cast, b3_zero_eight, straightMenageThree_cast, a3_zero_seven, b3_zero_six] at h
  norm_num at h; exact h
private lemma c3_zero_nine : C3 9 (0 : ℤ) 0 0 = 12072 := by
  have h := menageThree_eq_b3_sub (n := 9) (by decide)
  rw [menageThree_cast, b3_zero_nine, straightMenageThree_cast, a3_zero_eight,
    b3_zero_seven] at h
  norm_num at h; exact h
private lemma c3_zero_ten : C3 10 (0 : ℤ) 0 0 = 126565 := by
  have h := menageThree_eq_b3_sub (n := 10) (by decide)
  rw [menageThree_cast, b3_zero_ten, straightMenageThree_cast, a3_zero_nine,
    b3_zero_eight] at h
  norm_num at h; exact h

private lemma straight_of_int {n k : ℕ} (h : A3 n (0 : ℤ) 0 0 = (k : ℤ)) :
    straightMenageThree n = k := by
  rw [← straightMenageThree_cast (R := ℤ)] at h
  exact Int.ofNat.inj h

private lemma menage_of_int {n k : ℕ} (h : C3 n (0 : ℤ) 0 0 = (k : ℤ)) :
    menageThree n = k := by
  rw [← menageThree_cast (R := ℤ)] at h
  exact Int.ofNat.inj h

/-- `V^3_0 = 1`. -/ @[simp] theorem straightMenageThree_zero : straightMenageThree 0 = 1 := by
  rw [straightMenageThree_def, A3_def, perm_fin_zero]
/-- `V^3_1 = 0`. -/ @[simp] theorem straightMenageThree_one : straightMenageThree 1 = 0 := by
  rw [straightMenageThree_def, A3_def, perm_fin_one]; rfl
/-- `V^3_2 = 0`. -/ @[simp] theorem straightMenageThree_two : straightMenageThree 2 = 0 := by
  rw [straightMenageThree_def, A3_def, perm_fin_two]; decide
/-- `V^3_3 = 0`. -/ theorem straightMenageThree_three : straightMenageThree 3 = 0 :=
  straight_of_int a3_zero_three
/-- `V^3_4 = 1`. -/ theorem straightMenageThree_four : straightMenageThree 4 = 1 :=
  straight_of_int a3_zero_four
/-- `V^3_5 = 5`. -/ theorem straightMenageThree_five : straightMenageThree 5 = 5 :=
  straight_of_int a3_zero_five
/-- `V^3_6 = 33`. -/ theorem straightMenageThree_six : straightMenageThree 6 = 33 :=
  straight_of_int a3_zero_six
/-- `V^3_7 = 236`. -/ theorem straightMenageThree_seven : straightMenageThree 7 = 236 :=
  straight_of_int a3_zero_seven
/-- `V^3_8 = 1918`. -/ theorem straightMenageThree_eight : straightMenageThree 8 = 1918 :=
  straight_of_int a3_zero_eight
/-- `V^3_9 = 17440`. -/ theorem straightMenageThree_nine : straightMenageThree 9 = 17440 :=
  straight_of_int a3_zero_nine
/-- `V^3_{10} = 175649`. -/ theorem straightMenageThree_ten : straightMenageThree 10 = 175649 :=
  straight_of_int a3_zero_ten

/-- `U^3_0 = 1`. -/ @[simp] theorem menageThree_zero : menageThree 0 = 1 := by
  rw [menageThree_def, C3_def, perm_fin_zero]
/-- `U^3_1 = 0`. -/ @[simp] theorem menageThree_one : menageThree 1 = 0 := by
  rw [menageThree_def, C3_def, perm_fin_one]; rfl
/-- `U^3_2 = 0`. -/ @[simp] theorem menageThree_two : menageThree 2 = 0 := by
  rw [menageThree_def, C3_def, perm_fin_two]; decide
/-- `U^3_3 = 0`. -/ theorem menageThree_three : menageThree 3 = 0 := menage_of_int c3_zero_three
/-- `U^3_4 = 1`. -/ theorem menageThree_four : menageThree 4 = 1 := menage_of_int c3_zero_four
/-- `U^3_5 = 2`. -/ theorem menageThree_five : menageThree 5 = 2 := menage_of_int c3_zero_five
/-- `U^3_6 = 20`. -/ theorem menageThree_six : menageThree 6 = 20 := menage_of_int c3_zero_six
/-- `U^3_7 = 144`. -/ theorem menageThree_seven : menageThree 7 = 144 := menage_of_int c3_zero_seven
/-- `U^3_8 = 1265`. -/ theorem menageThree_eight : menageThree 8 = 1265 :=
  menage_of_int c3_zero_eight
/-- `U^3_9 = 12072`. -/ theorem menageThree_nine : menageThree 9 = 12072 :=
  menage_of_int c3_zero_nine
/-- `U^3_{10} = 126565`. -/ theorem menageThree_ten : menageThree 10 = 126565 :=
  menage_of_int c3_zero_ten

private def vSeq (m : ℕ) : ℤ := (straightMenageThree m : ℤ)
private def bSeq (m : ℕ) : ℤ := B3 m (0 : ℤ) 0 0
private def zSeq (m : ℕ) : ℤ :=
  bSeq m + bSeq (m - 1) - bSeq (m - 2) - vSeq m + vSeq (m - 2)

private lemma zSeq_step {m : ℕ} (hm : 7 ≤ m) : zSeq m = zSeq (m - 2) := by
  have ha := straightMenageThree_system_rea hm
  have has := a3Sum_zero_rec hm
  have hbs := b3Sum_zero_rec (by omega : 6 ≤ m)
  have hb0 := b3_zero_rec (by omega : 5 ≤ m - 1)
  have hb1 := b3_zero_rec (by omega : 5 ≤ m - 2)
  have hb2 := b3_zero_rec (by omega : 5 ≤ m)
  have hcast : ((m - 2 : ℕ) : ℤ) = ((m - 3 : ℕ) : ℤ) + 1 := by omega
  rw [show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega] at hb0
  rw [show m - 2 - 1 = m - 3 by omega, show m - 2 - 2 = m - 4 by omega] at hb1
  simp only [zSeq, bSeq, vSeq]
  rw [show m - 2 - 1 = m - 3 by omega, show m - 2 - 2 = m - 4 by omega]
  rw [hcast] at has
  linear_combination -ha - has + hbs + hb0 - hb1 + hb2

private lemma zSeq_five : zSeq 5 = 0 := by
  simp only [zSeq, bSeq, vSeq, straightMenageThree_cast]
  rw [b3_zero_five, b3_zero_four, b3_zero_three, a3_zero_five, a3_zero_three]
  norm_num

private lemma zSeq_six : zSeq 6 = 0 := by
  simp only [zSeq, bSeq, vSeq, straightMenageThree_cast]
  rw [b3_zero_six, b3_zero_five, b3_zero_four, a3_zero_six, a3_zero_four]
  norm_num

private lemma zSeq_add_five_eq_zero : ∀ k : ℕ, zSeq (k + 5) = 0
  | 0 => zSeq_five
  | 1 => zSeq_six
  | k + 2 => by
    have hz := zSeq_step (by omega : 7 ≤ k + 2 + 5)
    rw [show k + 2 + 5 - 2 = k + 5 by omega] at hz
    rw [hz]
    exact zSeq_add_five_eq_zero k

private lemma zSeq_eq_zero (m : ℕ) (hm : 5 ≤ m) : zSeq m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  exact zSeq_add_five_eq_zero k

private def pPoly (m : ℕ) : ℤ :=
  vSeq m - (m : ℤ) * vSeq (m - 1) - 2 * vSeq (m - 2) + (2 * (m : ℤ) - 9) * vSeq (m - 3) +
    vSeq (m - 4) - ((m : ℤ) - 5) * vSeq (m - 5) - 4 * vSeq (m - 6)

private lemma four_b_sub_three_b_eq {m : ℕ} (hm : 9 ≤ m) :
    4 * bSeq (m - 5) - 3 * bSeq (m - 6) = pPoly m := by
  have ha1 := straightMenageThree_system_rea (by omega : 7 ≤ m - 1)
  have hbs0 := b3Sum_zero_rec (by omega : 6 ≤ m)
  have hbs2 := b3Sum_zero_rec (by omega : 6 ≤ m - 2)
  have hb0 := b3_zero_rec (by omega : 5 ≤ m)
  have hb4 := b3_zero_rec (by omega : 5 ≤ m - 4)
  have hc0 := c3ColOne_eq_b3 (by omega : 5 ≤ m - 1) (0 : ℤ) 0 0
  have hc1 := c3ColOne_eq_b3 (by omega : 5 ≤ m - 2) (0 : ℤ) 0 0
  have hc2 := c3ColOne_eq_b3 (by omega : 5 ≤ m - 3) (0 : ℤ) 0 0
  have hz0 := zSeq_eq_zero m (by omega)
  have hz1 := zSeq_eq_zero (m - 1) (by omega)
  have hz2 := zSeq_eq_zero (m - 2) (by omega)
  have hz3 := zSeq_eq_zero (m - 3) (by omega)
  have hz4 := zSeq_eq_zero (m - 4) (by omega)
  rw [show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega,
    show m - 1 - 3 = m - 4 by omega, show m - 1 - 4 = m - 5 by omega] at ha1
  rw [show m - 2 - 1 = m - 3 by omega, show m - 2 - 2 = m - 4 by omega,
    show m - 2 - 3 = m - 5 by omega] at hbs2
  rw [show m - 2 - 1 = m - 3 by omega, show m - 2 - 2 = m - 4 by omega] at hc1
  rw [show m - 4 - 1 = m - 5 by omega, show m - 4 - 2 = m - 6 by omega] at hb4
  rw [show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega] at hc0
  rw [show m - 3 - 1 = m - 4 by omega, show m - 3 - 2 = m - 5 by omega] at hc2
  have hc3 : ((m - 3 : ℕ) : ℤ) = (m : ℤ) - 3 := by omega
  have hc5 : ((m - 5 : ℕ) : ℤ) = (m : ℤ) - 5 := by omega
  rw [hc3] at hbs0; rw [hc5] at hbs2
  simp only [zSeq, bSeq, vSeq] at hz0 hz1 hz2 hz3 hz4
  rw [show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega] at hz1
  rw [show m - 2 - 1 = m - 3 by omega, show m - 2 - 2 = m - 4 by omega] at hz2
  rw [show m - 3 - 1 = m - 4 by omega, show m - 3 - 2 = m - 5 by omega] at hz3
  rw [show m - 4 - 1 = m - 5 by omega, show m - 4 - 2 = m - 6 by omega] at hz4
  simp only [pPoly, bSeq, vSeq]
  linear_combination 2 * ha1 - hbs0 + hbs2 - hb0 + hb4 +
    (3 - (m : ℤ)) * hc0 - 2 * hc1 + ((m : ℤ) - 5) * hc2 +
    hz0 + (2 - (m : ℤ)) * hz1 - hz2 + ((m : ℤ) - 7) * hz3 + 2 * hz4

private lemma five_mul_bSeq_five {m : ℕ} (hm : 10 ≤ m) :
    5 * bSeq (m - 5) = 9 * (vSeq (m - 5) - vSeq (m - 7)) - 3 * pPoly (m - 1) - pPoly m := by
  have h0 := four_b_sub_three_b_eq (by omega : 9 ≤ m)
  have h1 := four_b_sub_three_b_eq (by omega : 9 ≤ m - 1)
  have hz := zSeq_eq_zero (m - 5) (by omega)
  rw [show m - 1 - 5 = m - 6 by omega, show m - 1 - 6 = m - 7 by omega] at h1
  simp only [zSeq] at hz
  rw [show m - 5 - 1 = m - 6 by omega, show m - 5 - 2 = m - 7 by omega] at hz
  linear_combination -h0 - 3 * h1 + 9 * hz

private lemma five_mul_bSeq_six {m : ℕ} (hm : 10 ≤ m) :
    5 * bSeq (m - 6) = 12 * (vSeq (m - 5) - vSeq (m - 7)) - 4 * pPoly (m - 1) - 3 * pPoly m := by
  have h0 := four_b_sub_three_b_eq (by omega : 9 ≤ m)
  have h1 := four_b_sub_three_b_eq (by omega : 9 ≤ m - 1)
  have hz := zSeq_eq_zero (m - 5) (by omega)
  rw [show m - 1 - 5 = m - 6 by omega, show m - 1 - 6 = m - 7 by omega] at h1
  simp only [zSeq] at hz
  rw [show m - 5 - 1 = m - 6 by omega, show m - 5 - 2 = m - 7 by omega] at hz
  linear_combination -3 * h0 - 4 * h1 + 12 * hz

/-- Remark 3.5 (``): 8th-order recurrence for the straight `3`-ménage
numbers `V^3_n` valid for `11 ≤ n`,
`V^3_n = (n - 1) V^3_{n-1} + (n + 2) V^3_{n-2} - (3n - 13) V^3_{n-3} - (2n - 8) V^3_{n-4} +
(3n - 15) V^3_{n-5} + (n - 4) V^3_{n-6} - (n - 7) V^3_{n-7} - V^3_{n-8}`. -/
theorem straightMenageThree_rec {n : ℕ} (hn : 11 ≤ n) :
    (straightMenageThree n : ℤ) =
      ((n : ℤ) - 1) * (straightMenageThree (n - 1) : ℤ) +
        ((n : ℤ) + 2) * (straightMenageThree (n - 2) : ℤ) -
        (3 * (n : ℤ) - 13) * (straightMenageThree (n - 3) : ℤ) -
        (2 * (n : ℤ) - 8) * (straightMenageThree (n - 4) : ℤ) +
        (3 * (n : ℤ) - 15) * (straightMenageThree (n - 5) : ℤ) +
        ((n : ℤ) - 4) * (straightMenageThree (n - 6) : ℤ) -
        ((n : ℤ) - 7) * (straightMenageThree (n - 7) : ℤ) -
        (straightMenageThree (n - 8) : ℤ) := by
  have hb6 := five_mul_bSeq_six (by omega : 10 ≤ n)
  have hb5 := five_mul_bSeq_five (by omega : 10 ≤ n - 1)
  rw [show n - 1 - 5 = n - 6 by omega, show n - 1 - 7 = n - 8 by omega,
    show n - 1 - 1 = n - 2 by omega] at hb5
  simp only [pPoly] at hb6 hb5
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
    show n - 1 - 3 = n - 4 by omega, show n - 1 - 4 = n - 5 by omega,
    show n - 1 - 5 = n - 6 by omega, show n - 1 - 6 = n - 7 by omega] at hb6 hb5
  rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega,
    show n - 2 - 3 = n - 5 by omega, show n - 2 - 4 = n - 6 by omega,
    show n - 2 - 5 = n - 7 by omega, show n - 2 - 6 = n - 8 by omega] at hb5
  have hc1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hc2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  rw [hc1] at hb6 hb5; rw [hc2] at hb5
  have h3 : 3 * (vSeq n - ((n : ℤ) - 1) * vSeq (n - 1) - ((n : ℤ) + 2) * vSeq (n - 2) +
      (3 * (n : ℤ) - 13) * vSeq (n - 3) + (2 * (n : ℤ) - 8) * vSeq (n - 4) -
      (3 * (n : ℤ) - 15) * vSeq (n - 5) - ((n : ℤ) - 4) * vSeq (n - 6) +
      ((n : ℤ) - 7) * vSeq (n - 7) + vSeq (n - 8)) = 0 := by
    linear_combination hb6 - hb5
  have h0 : vSeq n - ((n : ℤ) - 1) * vSeq (n - 1) - ((n : ℤ) + 2) * vSeq (n - 2) +
      (3 * (n : ℤ) - 13) * vSeq (n - 3) + (2 * (n : ℤ) - 8) * vSeq (n - 4) -
      (3 * (n : ℤ) - 15) * vSeq (n - 5) - ((n : ℤ) - 4) * vSeq (n - 6) +
      ((n : ℤ) - 7) * vSeq (n - 7) + vSeq (n - 8) = 0 := by omega
  simp only [vSeq] at h0
  linear_combination h0

/-- Extension of `` down to `8 ≤ n` (Remark 3.5 states `11 ≤ n`, and
direct evaluation verifies `n = 8, 9, 10` as well using `V^3_0 = 1`). -/
theorem straightMenageThree_rec_ge_eight {n : ℕ} (hn : 8 ≤ n) :
    (straightMenageThree n : ℤ) =
      ((n : ℤ) - 1) * (straightMenageThree (n - 1) : ℤ) +
        ((n : ℤ) + 2) * (straightMenageThree (n - 2) : ℤ) -
        (3 * (n : ℤ) - 13) * (straightMenageThree (n - 3) : ℤ) -
        (2 * (n : ℤ) - 8) * (straightMenageThree (n - 4) : ℤ) +
        (3 * (n : ℤ) - 15) * (straightMenageThree (n - 5) : ℤ) +
        ((n : ℤ) - 4) * (straightMenageThree (n - 6) : ℤ) -
        ((n : ℤ) - 7) * (straightMenageThree (n - 7) : ℤ) -
        (straightMenageThree (n - 8) : ℤ) := by
  rcases show n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega with rfl | rfl | rfl | hn11
  · rw [straightMenageThree_eight, straightMenageThree_seven, straightMenageThree_six,
      straightMenageThree_five, straightMenageThree_four, straightMenageThree_three,
      straightMenageThree_two, straightMenageThree_one, straightMenageThree_zero]
    norm_num
  · rw [straightMenageThree_nine, straightMenageThree_eight, straightMenageThree_seven,
      straightMenageThree_six, straightMenageThree_five, straightMenageThree_four,
      straightMenageThree_three, straightMenageThree_two, straightMenageThree_one]
    norm_num
  · rw [straightMenageThree_ten, straightMenageThree_nine, straightMenageThree_eight,
      straightMenageThree_seven, straightMenageThree_six, straightMenageThree_five,
      straightMenageThree_four, straightMenageThree_three, straightMenageThree_two]
    norm_num
  · exact straightMenageThree_rec hn11

/-- Boundary counterexample at `n = 7` showing the 8th-order recurrence does not hold below `8`:
`V^3_7 = 236` whereas the right-hand side (with `7 - 8 = 0` in `ℕ`) gives `234`. -/
theorem straightMenageThree_rec_seven_ne :
    (straightMenageThree 7 : ℤ) ≠
      ((7 : ℤ) - 1) * (straightMenageThree 6 : ℤ) + ((7 : ℤ) + 2) * (straightMenageThree 5 : ℤ) -
        (3 * (7 : ℤ) - 13) * (straightMenageThree 4 : ℤ) -
        (2 * (7 : ℤ) - 8) * (straightMenageThree 3 : ℤ) +
        (3 * (7 : ℤ) - 15) * (straightMenageThree 2 : ℤ) +
        ((7 : ℤ) - 4) * (straightMenageThree 1 : ℤ) -
        ((7 : ℤ) - 7) * (straightMenageThree 0 : ℤ) - (straightMenageThree 0 : ℤ) := by
  rw [straightMenageThree_seven, straightMenageThree_six, straightMenageThree_five,
    straightMenageThree_four, straightMenageThree_three, straightMenageThree_two,
    straightMenageThree_one, straightMenageThree_zero]
  decide

end StraightMenageThreeRec

/-! ### 4th-order inhomogeneous recurrence for circular 3-ménage numbers (``) -/

section CircularMenageThreeRec

private def k6Seq (m : ℕ) : ℤ :=
  vSeq m - ((m : ℤ) + 1) * vSeq (m - 1) + ((m : ℤ) - 3) * vSeq (m - 2) +
    (2 * (m : ℤ) - 6) * vSeq (m - 3) - (3 * (m : ℤ) - 13) * vSeq (m - 4) +
    ((m : ℤ) - 7) * vSeq (m - 5) + vSeq (m - 6)

private lemma k6Seq_rec {m : ℕ} (hm : 11 ≤ m) :
    k6Seq m + 2 * k6Seq (m - 1) + k6Seq (m - 2) = 0 := by
  have hv := straightMenageThree_rec hm
  simp only [k6Seq, vSeq]
  rw [show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega,
    show m - 1 - 3 = m - 4 by omega, show m - 1 - 4 = m - 5 by omega,
    show m - 1 - 5 = m - 6 by omega, show m - 1 - 6 = m - 7 by omega,
    show m - 2 - 1 = m - 3 by omega, show m - 2 - 2 = m - 4 by omega,
    show m - 2 - 3 = m - 5 by omega, show m - 2 - 4 = m - 6 by omega,
    show m - 2 - 5 = m - 7 by omega, show m - 2 - 6 = m - 8 by omega]
  rw [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega,
    show ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 by omega]
  linear_combination hv

private lemma k6Seq_nine : k6Seq 9 = (-1 : ℤ) ^ 10 * (2 * 9 - 14) := by
  dsimp only [k6Seq, vSeq]
  rw [show 9 - 1 = 8 from rfl, show 9 - 2 = 7 from rfl, show 9 - 3 = 6 from rfl,
    show 9 - 4 = 5 from rfl, show 9 - 5 = 4 from rfl, show 9 - 6 = 3 from rfl,
    straightMenageThree_nine, straightMenageThree_eight, straightMenageThree_seven,
    straightMenageThree_six, straightMenageThree_five, straightMenageThree_four,
    straightMenageThree_three]
  norm_num

private lemma k6Seq_ten : k6Seq 10 = (-1 : ℤ) ^ 11 * (2 * 10 - 14) := by
  dsimp only [k6Seq, vSeq]
  rw [show 10 - 1 = 9 from rfl, show 10 - 2 = 8 from rfl, show 10 - 3 = 7 from rfl,
    show 10 - 4 = 6 from rfl, show 10 - 5 = 5 from rfl, show 10 - 6 = 4 from rfl,
    straightMenageThree_ten, straightMenageThree_nine, straightMenageThree_eight,
    straightMenageThree_seven, straightMenageThree_six, straightMenageThree_five,
    straightMenageThree_four]
  norm_num

private lemma k6Seq_add_nine_eq :
    ∀ k : ℕ, k6Seq (k + 9) = (-1 : ℤ) ^ (k + 10) * (2 * ((k + 9 : ℕ) : ℤ) - 14)
  | 0 => by simpa using k6Seq_nine
  | 1 => by simpa using k6Seq_ten
  | k + 2 => by
    have hrec := k6Seq_rec (by omega : 11 ≤ k + 11)
    have ih1 := k6Seq_add_nine_eq (k + 1)
    have ih2 := k6Seq_add_nine_eq k
    rw [show k + 11 - 1 = k + 1 + 9 by omega, show k + 11 - 2 = k + 9 by omega] at hrec
    rw [show k + 2 + 9 = k + 11 by omega]
    rw [ih1, ih2] at hrec
    have hp1 : (-1 : ℤ) ^ (k + 1 + 10) = -(-1 : ℤ) ^ (k + 12) := by ring
    have hp2 : (-1 : ℤ) ^ (k + 10) = (-1 : ℤ) ^ (k + 12) := by ring
    rw [hp1, hp2] at hrec
    rw [show k + 1 + 9 = k + 10 by omega] at hrec
    push_cast at hrec ⊢
    linear_combination hrec

private lemma k6Seq_eq (m : ℕ) (hm : 9 ≤ m) :
    k6Seq m = (-1 : ℤ) ^ (m + 1) * (2 * (m : ℤ) - 14) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
  rw [show k + 9 + 1 = k + 10 by omega]
  exact k6Seq_add_nine_eq k

private lemma menageThree_via_vSeq {n : ℕ} (hn : 7 ≤ n) :
    (menageThree n : ℤ) =
      -vSeq (n + 1) + ((n : ℤ) + 2) * vSeq n - (3 * (n : ℤ) - 8) * vSeq (n - 2) +
        (2 * (n : ℤ) - 7) * vSeq (n - 3) + 2 * vSeq (n - 4) +
        2 * (-1 : ℤ) ^ n * ((n : ℤ) - 5) := by
  have hu := menageThree_eq_b3_sub (by omega : 5 ≤ n)
  have hb0 := five_mul_bSeq_five (by omega : 10 ≤ n + 5)
  have hb2 := five_mul_bSeq_five (by omega : 10 ≤ n + 3)
  have hk5 := k6Seq_eq (n + 5) (by omega)
  have hk4 := k6Seq_eq (n + 4) (by omega)
  have hk3 := k6Seq_eq (n + 3) (by omega)
  have hk2 := k6Seq_eq (n + 2) (by omega)
  rw [Nat.add_sub_cancel, show n + 5 - 7 = n - 2 by omega, show n + 5 - 1 = n + 4 by omega] at hb0
  rw [show n + 3 - 5 = n - 2 by omega, show n + 3 - 7 = n - 4 by omega,
    show n + 3 - 1 = n + 2 by omega] at hb2
  simp only [pPoly] at hb0 hb2
  simp only [k6Seq] at hk5 hk4 hk3 hk2
  have hs6 : (-1 : ℤ) ^ (n + 5 + 1) = (-1 : ℤ) ^ n := by ring
  have hs5 : (-1 : ℤ) ^ (n + 4 + 1) = -(-1 : ℤ) ^ n := by ring
  have hs4 : (-1 : ℤ) ^ (n + 3 + 1) = (-1 : ℤ) ^ n := by ring
  have hs3 : (-1 : ℤ) ^ (n + 2 + 1) = -(-1 : ℤ) ^ n := by ring
  rw [hs6] at hk5; rw [hs5] at hk4; rw [hs4] at hk3; rw [hs3] at hk2
  simp only [bSeq, vSeq] at hu hb0 hb2 hk5 hk4 hk3 hk2
  rw [show n + 5 - 2 = n + 3 by omega, show n + 5 - 3 = n + 2 by omega,
    show n + 5 - 4 = n + 1 by omega, show n + 5 - 5 = n by omega,
    show n + 5 - 6 = n - 1 by omega] at hb0 hk5
  rw [show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
    show n + 4 - 3 = n + 1 by omega, show n + 4 - 4 = n by omega,
    show n + 4 - 5 = n - 1 by omega, show n + 4 - 6 = n - 2 by omega] at hb0 hk4
  rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 3 = n by omega, show n + 3 - 4 = n - 1 by omega,
    show n + 3 - 5 = n - 2 by omega, show n + 3 - 6 = n - 3 by omega] at hb2 hk3
  rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
    show n + 2 - 3 = n - 1 by omega, show n + 2 - 4 = n - 2 by omega,
    show n + 2 - 5 = n - 3 by omega, show n + 2 - 6 = n - 4 by omega] at hb2 hk2
  push_cast at hb0 hb2 hk5 hk4 hk3 hk2
  have h5u : 5 * (menageThree n : ℤ) =
      5 * (-vSeq (n + 1) + ((n : ℤ) + 2) * vSeq n - (3 * (n : ℤ) - 8) * vSeq (n - 2) +
        (2 * (n : ℤ) - 7) * vSeq (n - 3) + 2 * vSeq (n - 4) +
        2 * (-1 : ℤ) ^ n * ((n : ℤ) - 5)) := by
    simp only [vSeq]
    linear_combination 5 * hu + hb0 + hb2 - hk5 - 4 * hk4 - 5 * hk3 - 7 * hk2
  omega

private def lucas (m : ℕ) : ℤ := (Nat.fib (m + 1) : ℤ) + (Nat.fib (m - 1) : ℤ)

private lemma lucas_rec {m : ℕ} (hm : 3 ≤ m) : lucas m = lucas (m - 1) + lucas (m - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  simp only [lucas, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
    show k + 3 + 1 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega,
    show k + 1 + 1 = k + 2 by omega]
  have hf2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have hf3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have hf4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  omega

private def s0Seq (m : ℕ) : ℤ :=
  3 * (m : ℤ) * vSeq m - ((m : ℤ) - 1) * (3 * (m : ℤ) + 10) * vSeq (m - 1) +
    (7 * (m : ℤ) ^ 2 - 12 * (m : ℤ) - 20) * vSeq (m - 2) +
    (-5 * (m : ℤ) ^ 2 + 24 * (m : ℤ) - 15) * vSeq (m - 3) +
    ((m : ℤ) ^ 2 - 13 * (m : ℤ) + 20) * vSeq (m - 4) + ((m : ℤ) - 5) * vSeq (m - 5) -
    8 * (m : ℤ) * ((m : ℤ) - 3) * (-1 : ℤ) ^ m + 5 * (-1 : ℤ) ^ m * lucas m

private lemma s0Seq_step {m : ℕ} (hm : 10 ≤ m) : s0Seq m + s0Seq (m - 1) - s0Seq (m - 2) = 0 := by
  have hk0 := k6Seq_eq m (by omega)
  have hk1 := k6Seq_eq (m - 1) (by omega)
  have hl := lucas_rec (by omega : 3 ≤ m)
  simp only [s0Seq]
  simp only [k6Seq] at hk0 hk1
  rw [show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega,
    show m - 1 - 3 = m - 4 by omega, show m - 1 - 4 = m - 5 by omega,
    show m - 1 - 5 = m - 6 by omega, show m - 1 - 6 = m - 7 by omega] at hk1
  rw [show m - 2 - 1 = m - 3 by omega, show m - 2 - 2 = m - 4 by omega,
    show m - 2 - 3 = m - 5 by omega, show m - 2 - 4 = m - 6 by omega,
    show m - 2 - 5 = m - 7 by omega]
  have hs0 : (-1 : ℤ) ^ (m + 1) = -(-1 : ℤ) ^ m := by ring
  have hs1 : (-1 : ℤ) ^ (m - 1 + 1) = (-1 : ℤ) ^ m := by rw [show m - 1 + 1 = m by omega]
  have hs1' : (-1 : ℤ) ^ (m - 1) = -(-1 : ℤ) ^ m := by
    have : m = (m - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]; ring
  have hs2' : (-1 : ℤ) ^ (m - 2) = (-1 : ℤ) ^ m := by
    have : m = (m - 2) + 2 := by omega
    conv_rhs => rw [this, pow_add]; ring
  rw [hs0] at hk0; rw [hs1] at hk1; rw [hs1', hs2']
  have hc1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hc2 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by omega
  rw [hc1] at hk1; rw [hc1, hc2]
  linear_combination 3 * (m : ℤ) * hk0 + (7 - (m : ℤ)) * hk1 + 5 * (-1 : ℤ) ^ m * hl

private lemma fib_eval_small :
    Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 ∧ Nat.fib 6 = 8 := by
  have h2 : Nat.fib 2 = 1 := by simp [Nat.fib_add_two]
  have h3 : Nat.fib 3 = 2 := by simp [Nat.fib_add_two]
  have h4 : Nat.fib 4 = 3 := by simp [Nat.fib_add_two]
  have h5 : Nat.fib 5 = 5 := by simp [Nat.fib_add_two]
  have h6 : Nat.fib 6 = 8 := by simp [Nat.fib_add_two]
  exact ⟨h2, h3, h4, h5, h6⟩

private lemma fib_eval_up_to_ten :
    Nat.fib 7 = 13 ∧ Nat.fib 8 = 21 ∧ Nat.fib 9 = 34 ∧ Nat.fib 10 = 55 := by
  have h5 := fib_eval_small.2.2.2.1
  have h6 := fib_eval_small.2.2.2.2
  have h7 : Nat.fib 7 = 13 := by
    rw [show (7 : ℕ) = 5 + 2 from rfl, Nat.fib_add_two, h5, h6]
  have h8 : Nat.fib 8 = 21 := by
    rw [show (8 : ℕ) = 6 + 2 from rfl, Nat.fib_add_two, h6, h7]
  have h9 : Nat.fib 9 = 34 := by
    rw [show (9 : ℕ) = 7 + 2 from rfl, Nat.fib_add_two, h7, h8]
  have h10 : Nat.fib 10 = 55 := by
    rw [show (10 : ℕ) = 8 + 2 from rfl, Nat.fib_add_two, h8, h9]
  exact ⟨h7, h8, h9, h10⟩

private lemma s0Seq_eight : s0Seq 8 = 0 := by
  dsimp only [s0Seq, vSeq, lucas]
  rw [show 8 - 1 = 7 from rfl, show 8 - 2 = 6 from rfl, show 8 - 3 = 5 from rfl,
    show 8 - 4 = 4 from rfl, show 8 - 5 = 3 from rfl, show 8 + 1 = 9 from rfl,
    straightMenageThree_eight, straightMenageThree_seven, straightMenageThree_six,
    straightMenageThree_five, straightMenageThree_four, straightMenageThree_three,
    fib_eval_up_to_ten.1, fib_eval_up_to_ten.2.2.1]
  norm_num

private lemma s0Seq_nine : s0Seq 9 = 0 := by
  dsimp only [s0Seq, vSeq, lucas]
  rw [show 9 - 1 = 8 from rfl, show 9 - 2 = 7 from rfl, show 9 - 3 = 6 from rfl,
    show 9 - 4 = 5 from rfl, show 9 - 5 = 4 from rfl, show 9 + 1 = 10 from rfl,
    straightMenageThree_nine, straightMenageThree_eight, straightMenageThree_seven,
    straightMenageThree_six, straightMenageThree_five, straightMenageThree_four,
    fib_eval_up_to_ten.2.1, fib_eval_up_to_ten.2.2.2]
  norm_num

private lemma s0Seq_add_eight_eq_zero : ∀ k : ℕ, s0Seq (k + 8) = 0
  | 0 => s0Seq_eight
  | 1 => s0Seq_nine
  | k + 2 => by
    have hstep := s0Seq_step (by omega : 10 ≤ k + 10)
    have ih1 := s0Seq_add_eight_eq_zero (k + 1)
    have ih2 := s0Seq_add_eight_eq_zero k
    rw [show k + 10 - 1 = k + 1 + 8 by omega, show k + 10 - 2 = k + 8 by omega] at hstep
    rw [show k + 2 + 8 = k + 10 by omega]
    linarith

private lemma s0Seq_eq_zero (m : ℕ) (hm : 8 ≤ m) : s0Seq m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 8 := ⟨m - 8, by omega⟩
  exact s0Seq_add_eight_eq_zero k

/-- Cleared-denominator integer form of Eq. (``, Remark 3.5) for `7 ≤ n`. -/
theorem menageThree_rec_cleared {n : ℕ} (hn : 7 ≤ n) :
    ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) * ((n - 4 : ℕ) : ℤ) *
        (menageThree n : ℤ) =
      ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) * ((n - 4 : ℕ) : ℤ) *
          ((-1 : ℤ) ^ n * (4 * (n : ℤ) + (menageThreeAuxF n : ℤ))) +
        (n : ℤ) * ((n - 2 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) * ((n - 4 : ℕ) : ℤ) *
          (((n + 1 : ℕ) : ℤ) * (menageThree (n - 1) : ℤ) +
            2 * (-1 : ℤ) ^ n * (menageThreeAuxF (n - 1) : ℤ)) -
        2 * (n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) * ((n - 4 : ℕ) : ℤ) *
          (((n - 3 : ℕ) : ℤ) * (menageThree (n - 2) : ℤ) +
            (-1 : ℤ) ^ n * (menageThreeAuxF (n - 2) : ℤ)) +
        (n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * ((n - 4 : ℕ) : ℤ) *
          (((n - 5 : ℕ) : ℤ) * (menageThree (n - 3) : ℤ) -
            2 * (-1 : ℤ) ^ n * (menageThreeAuxF (n - 3) : ℤ)) +
        (n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * ((n - 3 : ℕ) : ℤ) *
          ((menageThree (n - 4) : ℤ) - (-1 : ℤ) ^ n * (menageThreeAuxF (n - 4) : ℤ)) := by
  have fib_small := fib_eval_small
  rcases show n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 11 ≤ n by omega with
    rfl | rfl | rfl | rfl | hn11
  · dsimp only [menageThreeAuxF]
    rw [menageThree_seven, menageThree_six, menageThree_five, menageThree_four,
      menageThree_three, fib_eval_up_to_ten.2.1, fib_eval_up_to_ten.1,
      fib_small.2.2.2.2, fib_small.2.2.2.1, fib_small.2.2.1, fib_small.2.1, fib_small.1]
    norm_num [Nat.fib]
  · dsimp only [menageThreeAuxF]
    rw [menageThree_eight, menageThree_seven, menageThree_six, menageThree_five,
      menageThree_four, fib_eval_up_to_ten.2.2.1, fib_eval_up_to_ten.2.1,
      fib_eval_up_to_ten.1, fib_small.2.2.2.2, fib_small.2.2.2.1, fib_small.2.2.1, fib_small.2.1]
    norm_num
  · dsimp only [menageThreeAuxF]
    rw [menageThree_nine, menageThree_eight, menageThree_seven, menageThree_six,
      menageThree_five, fib_eval_up_to_ten.2.2.2, fib_eval_up_to_ten.2.2.1,
      fib_eval_up_to_ten.2.1, fib_eval_up_to_ten.1, fib_small.2.2.2.2, fib_small.2.2.2.1,
      fib_small.2.2.1]
    norm_num
  · dsimp only [menageThreeAuxF]
    have h11 : Nat.fib 11 = 89 := by
      have : Nat.fib 11 = Nat.fib 9 + Nat.fib 10 := Nat.fib_add_two
      rw [fib_eval_up_to_ten.2.2.1, fib_eval_up_to_ten.2.2.2] at this; exact this
    rw [menageThree_ten, menageThree_nine, menageThree_eight, menageThree_seven,
      menageThree_six, h11, fib_eval_up_to_ten.2.2.2, fib_eval_up_to_ten.2.2.1,
      fib_eval_up_to_ten.2.1, fib_eval_up_to_ten.1, fib_small.2.2.2.2, fib_small.2.2.2.1]
    norm_num
  · have hu0 := menageThree_via_vSeq (by omega : 7 ≤ n)
    have hu1 := menageThree_via_vSeq (by omega : 7 ≤ n - 1)
    have hu2 := menageThree_via_vSeq (by omega : 7 ≤ n - 2)
    have hu3 := menageThree_via_vSeq (by omega : 7 ≤ n - 3)
    have hu4 := menageThree_via_vSeq (by omega : 7 ≤ n - 4)
    have hk1 := k6Seq_eq (n + 1) (by omega)
    have hk0 := k6Seq_eq n (by omega)
    have hkm1 := k6Seq_eq (n - 1) (by omega)
    have hkm2 := k6Seq_eq (n - 2) (by omega)
    have hs0 := s0Seq_eq_zero n (by omega)
    have hs1 := s0Seq_eq_zero (n - 1) (by omega)
    have hl0 := lucas_rec (by omega : 3 ≤ n)
    have hl1 := lucas_rec (by omega : 3 ≤ n - 1)
    have hl2 := lucas_rec (by omega : 3 ≤ n - 2)
    have hf : ∀ m, (menageThreeAuxF m : ℤ) = lucas m + 2 := fun m ↦ by
      simp [menageThreeAuxF_def, lucas, add_assoc]
    rw [hf n, hf (n - 1), hf (n - 2), hf (n - 3), hf (n - 4)]
    have hi1 : n - 1 + 1 = n := by omega
    have hi2 : n - 2 + 1 = n - 1 := by omega
    have hi3 : n - 3 + 1 = n - 2 := by omega
    have hi4 : n - 4 + 1 = n - 3 := by omega
    rw [hi1] at hu1; rw [hi2] at hu2; rw [hi3] at hu3; rw [hi4] at hu4
    rw [show n - 1 - 2 = n - 3 by omega, show n - 1 - 3 = n - 4 by omega,
      show n - 1 - 4 = n - 5 by omega] at hu1
    rw [show n - 2 - 2 = n - 4 by omega, show n - 2 - 3 = n - 5 by omega,
      show n - 2 - 4 = n - 6 by omega] at hu2
    rw [show n - 3 - 2 = n - 5 by omega, show n - 3 - 3 = n - 6 by omega,
      show n - 3 - 4 = n - 7 by omega] at hu3
    rw [show n - 4 - 2 = n - 6 by omega, show n - 4 - 3 = n - 7 by omega,
      show n - 4 - 4 = n - 8 by omega] at hu4
    rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega] at hl1
    rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega] at hl2
    simp only [k6Seq, s0Seq] at hk1 hk0 hkm1 hkm2 hs0 hs1
    rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega,
      show n + 1 - 3 = n - 2 by omega, show n + 1 - 4 = n - 3 by omega,
      show n + 1 - 5 = n - 4 by omega, show n + 1 - 6 = n - 5 by omega] at hk1
    rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
      show n - 1 - 3 = n - 4 by omega, show n - 1 - 4 = n - 5 by omega,
      show n - 1 - 5 = n - 6 by omega, show n - 1 - 6 = n - 7 by omega] at hkm1
    rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
      show n - 1 - 3 = n - 4 by omega, show n - 1 - 4 = n - 5 by omega,
      show n - 1 - 5 = n - 6 by omega] at hs1
    rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega,
      show n - 2 - 3 = n - 5 by omega, show n - 2 - 4 = n - 6 by omega,
      show n - 2 - 5 = n - 7 by omega, show n - 2 - 6 = n - 8 by omega] at hkm2
    have hpm1 : (-1 : ℤ) ^ (n - 1) = -(-1 : ℤ) ^ n := by
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]; ring
    have hpm2 : (-1 : ℤ) ^ (n - 2) = (-1 : ℤ) ^ n := by
      have : n = (n - 2) + 2 := by omega
      conv_rhs => rw [this, pow_add]; ring
    have hpm3 : (-1 : ℤ) ^ (n - 3) = -(-1 : ℤ) ^ n := by
      have : n = (n - 3) + 3 := by omega
      conv_rhs => rw [this, pow_add]; ring
    have hpm4 : (-1 : ℤ) ^ (n - 4) = (-1 : ℤ) ^ n := by
      have : n = (n - 4) + 4 := by omega
      conv_rhs => rw [this, pow_add]; ring
    have hkp1 : (-1 : ℤ) ^ (n + 1 + 1) = (-1 : ℤ) ^ n := by ring
    have hkp0 : (-1 : ℤ) ^ (n + 1) = -(-1 : ℤ) ^ n := by ring
    have hkpm1 : (-1 : ℤ) ^ (n - 1 + 1) = (-1 : ℤ) ^ n := by rw [hi1]
    have hkpm2 : (-1 : ℤ) ^ (n - 2 + 1) = -(-1 : ℤ) ^ n := by rw [hi2, hpm1]
    rw [hpm1] at hu1 hs1; rw [hpm2] at hu2; rw [hpm3] at hu3; rw [hpm4] at hu4
    rw [hkp1] at hk1; rw [hkp0] at hk0; rw [hkpm1] at hkm1; rw [hkpm2] at hkm2
    have hc1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hc2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
    have hc3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
    have hc4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
    have hc5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
    have hcp1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
    rw [hc1] at hu1 hkm1 hs1 ⊢
    rw [hc2] at hu2 hkm2 ⊢
    rw [hc3] at hu3 ⊢
    rw [hc4] at hu4 ⊢
    rw [hc5]
    rw [hcp1] at hk1 ⊢
    set N : ℤ := (n : ℤ)
    set s : ℤ := (-1 : ℤ) ^ n
    have h5 : 5 * (
        (N - 1) * (N - 2) * (N - 3) * (N - 4) * (menageThree n : ℤ) -
        ((N - 1) * (N - 2) * (N - 3) * (N - 4) * (s * (4 * N + (lucas n + 2))) +
          N * (N - 2) * (N - 3) * (N - 4) * ((N + 1) * (menageThree (n - 1) : ℤ) +
            2 * s * (lucas (n - 1) + 2)) -
          2 * N * (N - 1) * (N - 3) * (N - 4) * ((N - 3) * (menageThree (n - 2) : ℤ) +
            s * (lucas (n - 2) + 2)) +
          N * (N - 1) * (N - 2) * (N - 4) * ((N - 5) * (menageThree (n - 3) : ℤ) -
            2 * s * (lucas (n - 3) + 2)) +
          N * (N - 1) * (N - 2) * (N - 3) * ((menageThree (n - 4) : ℤ) -
            s * (lucas (n - 4) + 2)))) = 0 := by
      linear_combination
        5 * (N - 1) * (N - 2) * (N - 3) * (N - 4) * hu0 -
        5 * N * (N - 2) * (N - 3) * (N - 4) * (N + 1) * hu1 +
        10 * N * (N - 1) * (N - 3) * (N - 4) * (N - 3) * hu2 -
        5 * N * (N - 1) * (N - 2) * (N - 4) * (N - 5) * hu3 -
        5 * N * (N - 1) * (N - 2) * (N - 3) * hu4 +
        (N - 1) * (N ^ 3 - 3 * N ^ 2 - 6 * N + 24) * hs0 +
        N * (3 * N ^ 3 - 24 * N ^ 2 + 67 * N - 58) * hs1 -
        5 * (N - 4) * (N - 3) * (N - 2) * (N - 1) * hk1 +
        2 * N * (N ^ 4 - 14 * N ^ 3 + 47 * N ^ 2 - 40 * N - 24) * hk0 -
        5 * N * (N - 2) * (N - 1) * (2 * N ^ 2 - 15 * N + 31) * hkm1 -
        10 * N * (N - 3) * (N - 2) * (N - 1) * hkm2 -
        10 * N * s * (N - 1) * (N ^ 2 - 6 * N + 10) * hl0 -
        5 * N * s * (N - 5) * (N - 2) * (N - 1) * hl1 -
        5 * N * s * (N - 3) * (N - 2) * (N - 1) * hl2
    omega

/-- Remark 3.5 (``): 4th-order inhomogeneous recurrence for the circular
`3`-ménage numbers `U^3_n` over any characteristic-zero field `K` for `7 ≤ n`. -/
theorem menageThree_rec {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 7 ≤ n) :
    (menageThree n : K) =
      (-1 : K) ^ n * (4 * (n : K) + (menageThreeAuxF n : K)) +
        ((n : K) / ((n : K) - 1)) *
          (((n : K) + 1) * (menageThree (n - 1) : K) +
            2 * (-1 : K) ^ n * (menageThreeAuxF (n - 1) : K)) -
        (2 * (n : K) / ((n : K) - 2)) *
          (((n : K) - 3) * (menageThree (n - 2) : K) +
            (-1 : K) ^ n * (menageThreeAuxF (n - 2) : K)) +
        ((n : K) / ((n : K) - 3)) *
          (((n : K) - 5) * (menageThree (n - 3) : K) -
            2 * (-1 : K) ^ n * (menageThreeAuxF (n - 3) : K)) +
        ((n : K) / ((n : K) - 4)) *
          ((menageThree (n - 4) : K) - (-1 : K) ^ n * (menageThreeAuxF (n - 4) : K)) := by
  have hc1 : ((n - 1 : ℕ) : K) = (n : K) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hc2 : ((n - 2 : ℕ) : K) = (n : K) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc3 : ((n - 3 : ℕ) : K) = (n : K) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc4 : ((n - 4 : ℕ) : K) = (n : K) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hc5 : ((n - 5 : ℕ) : K) = (n : K) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hd1 : ((n : K) - 1) ≠ 0 := by rw [← hc1]; exact Nat.cast_ne_zero.2 (by omega)
  have hd2 : ((n : K) - 2) ≠ 0 := by rw [← hc2]; exact Nat.cast_ne_zero.2 (by omega)
  have hd3 : ((n : K) - 3) ≠ 0 := by rw [← hc3]; exact Nat.cast_ne_zero.2 (by omega)
  have hd4 : ((n : K) - 4) ≠ 0 := by rw [← hc4]; exact Nat.cast_ne_zero.2 (by omega)
  have hz := congrArg (Int.cast (R := K)) (menageThree_rec_cleared hn)
  push_cast at hz
  rw [hc1, hc2, hc3, hc4, hc5] at hz
  field_simp [hd1, hd2, hd3, hd4]
  linear_combination hz

/-- Boundary counterexample at `n = 5` showing `` requires `7 ≤ n`:
`U^3_5 = 2` whereas the rational recurrence formula yields `12`. -/
theorem menageThree_rec_five_ne :
    (menageThree 5 : ℚ) ≠
      (-1 : ℚ) ^ 5 * (4 * 5 + (menageThreeAuxF 5 : ℚ)) +
        ((5 : ℚ) / (5 - 1)) *
          ((5 + 1) * (menageThree 4 : ℚ) + 2 * (-1 : ℚ) ^ 5 * (menageThreeAuxF 4 : ℚ)) -
        (2 * 5 / (5 - 2)) *
          ((5 - 3) * (menageThree 3 : ℚ) + (-1 : ℚ) ^ 5 * (menageThreeAuxF 3 : ℚ)) +
        ((5 : ℚ) / (5 - 3)) *
          ((5 - 5) * (menageThree 2 : ℚ) - 2 * (-1 : ℚ) ^ 5 * (menageThreeAuxF 2 : ℚ)) +
        ((5 : ℚ) / (5 - 4)) *
          ((menageThree 1 : ℚ) - (-1 : ℚ) ^ 5 * (menageThreeAuxF 1 : ℚ)) := by
  dsimp only [menageThreeAuxF]
  have fib_small := fib_eval_small
  rw [menageThree_five, menageThree_four, menageThree_three, menageThree_two,
    menageThree_one, fib_small.2.2.2.2, fib_small.2.2.2.1, fib_small.2.2.1, fib_small.2.1,
    fib_small.1]
  norm_num [Nat.fib]

/-- Boundary counterexample at `n = 6` showing `` requires `7 ≤ n`:
`U^3_6 = 20` whereas the rational recurrence formula yields `17`. -/
theorem menageThree_rec_six_ne :
    (menageThree 6 : ℚ) ≠
      (-1 : ℚ) ^ 6 * (4 * 6 + (menageThreeAuxF 6 : ℚ)) +
        ((6 : ℚ) / (6 - 1)) *
          ((6 + 1) * (menageThree 5 : ℚ) + 2 * (-1 : ℚ) ^ 6 * (menageThreeAuxF 5 : ℚ)) -
        (2 * 6 / (6 - 2)) *
          ((6 - 3) * (menageThree 4 : ℚ) + (-1 : ℚ) ^ 6 * (menageThreeAuxF 4 : ℚ)) +
        ((6 : ℚ) / (6 - 3)) *
          ((6 - 5) * (menageThree 3 : ℚ) - 2 * (-1 : ℚ) ^ 6 * (menageThreeAuxF 3 : ℚ)) +
        ((6 : ℚ) / (6 - 4)) *
          ((menageThree 2 : ℚ) - (-1 : ℚ) ^ 6 * (menageThreeAuxF 2 : ℚ)) := by
  dsimp only [menageThreeAuxF]
  have fib_small := fib_eval_small
  rw [menageThree_six, menageThree_five, menageThree_four, menageThree_three,
    menageThree_two, fib_eval_up_to_ten.1, fib_small.2.2.2.2, fib_small.2.2.2.1,
    fib_small.2.2.1, fib_small.2.1, fib_small.1]
  norm_num [Nat.fib]

end CircularMenageThreeRec

end Papers.arxiv_2109_01740
