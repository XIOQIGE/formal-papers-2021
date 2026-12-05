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
public import PaperLib.Combinatorics.Words.SquareCentre
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Order.Bounds.Defs

import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap
import PaperLib.Computability.AutomaticSequence.UniformMorphism
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Minimum Square Centres, Overlap Lemma, and Even Thue–Morse Factors (`arXiv:2108.04572`)

Formalization (under standard Lean axioms) of Section 2 of Tero Harju,
*"A Note on Squares in Binary Words"* (`arXiv:2108.04572`, `Overlap2021.tex:126–245`).

## Main declarations

- `unbordered_square_frames_count`, `existsUnique_unbordered_square_at`: bijection between
  unbordered square frames and `squareCentres`.
- `unary_squareCentreCount`, `isGreatest_squareCentreCount`: trivial unary maximum
  `M(0^n) = n - 1`.
- `harju_karki_nonvacuity`, `one_le_squareCentreCount_of_length_four`,
  `exists_length_four_squareCentreCount_eq_one`, `not_harju_karki_at_four`,
  `length_le_two_mul_squareCentreCount_add_four`, `harju_karki_lower_bound`,
  `harju_karki_attainment`, `harju_karki_theorem4_repaired`: `n = 4` counterexample, sharp
  lower bound `M(w) ≥ (|w| + 1) / 2 - 2`, and attainment for all `n = 3` and `n ≥ 5`.
- `lemma_squares_counterexample_gt`, `isOverlapFree_append_stripSuffix`,
  `isOverlapFree_append_self_of_lcs_nil`: overlap-extension lemma for `|x| ≤ |w|`, its `s = ε`
  corollary, and the `|x| > |w|` counterexample.
- `pansiot_unbordered_squares_thueMorse`, `not_consec_squareCentres_thueMorse_slice`,
  `lemma_TM_even`: Pansiot's unbordered squares, no consecutive centres in Thue–Morse factors,
  and `M(w) = n / 2 - 1` for even-length even-start factors.

## Source correspondence

- `Overlap2021.tex:133–138`: unbordered square frames vs. `M(w)`.
- `Overlap2021.tex:143–148`, `150–151`: Harju–Kärki Theorem 4 and unary maximum `M(0^n) = n - 1`.
- `Overlap2021.tex:162–230`: Lemma `\ref{squares}`, Figure `\ref{Fig:1}`, and `s = ε` corollary.
- `Overlap2021.tex:232–244`: Pansiot's squares, non-consecutive centres, and Lemma `\ref{TM:even}`.

## Formalization Notes

- `Overlap2021.tex:143–148` (Harju–Kärki Theorem 4): stated for `n ≥ 3`, but fails at `n = 4`
  (where `M(w) ≥ 1 > (4 + 1) / 2 - 2 = 0`); repaired to `n = 3 ∨ 5 ≤ n`.
- `Overlap2021.tex:162–166` (Lemma `\ref{squares}`): requires `|x| ≤ |w|`; fails for `|x| > |w|`
  (witnessed by `x = 0010`, `w = 01`).
-/

public section

namespace Papers.arxiv_2108_04572

open List

/-! ### Unbordered square frames and trivial unary maximum (`Overlap2021.tex:133–138, 150–151`) -/

/-- The number of unbordered square frames `(p, v)` in `w` equals `w.squareCentreCount`. -/
theorem unbordered_square_frames_count (w : List Bool) :
    w.unborderedSquareFrames.card = w.squareCentreCount :=
  List.card_unborderedSquareFrames_eq_squareCentreCount w

/-- Every square centre `p` of `w` admits a unique unbordered square frame `v` centred at `p`. -/
theorem existsUnique_unbordered_square_at {w : List Bool} {p : ℕ}
    (hp : List.IsSquareCentre p w) :
    ∃! v : List Bool, List.IsBifixFree v ∧ List.IsSquareAt v p w :=
  List.existsUnique_isBifixFree_isSquareAt hp

/-- Every unary word `replicate n a` has square-centre count `n - 1`. -/
theorem unary_squareCentreCount (a : Bool) (n : ℕ) :
    (List.replicate n a).squareCentreCount = n - 1 :=
  List.squareCentreCount_replicate a n

/-- Among binary words of length `n`, the maximum square-centre count is `n - 1`. -/
theorem isGreatest_squareCentreCount (n : ℕ) :
    IsGreatest {m | ∃ w : List Bool, w.length = n ∧ w.squareCentreCount = m} (n - 1) := by
  refine ⟨⟨List.replicate n false, List.length_replicate, unary_squareCentreCount false n⟩, ?_⟩
  rintro m ⟨w, rfl, rfl⟩
  exact List.squareCentreCount_le_length_sub_one w

/-! ### Harju–Kärki Theorem 4: non-vacuity, `n = 4` counterexample, and sharp lower bound -/

/-- Non-vacuity witnesses for the repaired Harju–Kärki theorem at `n = 3` and `n = 5`. -/
theorem harju_karki_nonvacuity :
    (List.infPrefix TauCeti.thueMorse 5).length = 5 ∧
      (List.infPrefix TauCeti.thueMorse 5).squareCentreCount = 1 ∧
      ([false, true, false] : List Bool).length = 3 ∧
      ([false, true, false] : List Bool).squareCentreCount = 0 := by
  refine ⟨List.length_infPrefix _ 5, ?_, rfl, ?_⟩
  · have h5 : List.infPrefix TauCeti.thueMorse 5 = [false, true, true, false, true] := by
      rw [show (5 : ℕ) = min 5 16 by decide, ← List.infPrefix_take,
        PaperLib.ThueMorse.infPrefix_thueMorse_sixteen]
      rfl
    rw [h5, List.squareCentreCount_eq_card_filter_exists_len]; decide
  · rw [List.squareCentreCount_eq_card_filter_exists_len]; decide

private lemma four_bits_one_le_squareCentreCount :
    ∀ a₀ a₁ a₂ a₃ : Bool, 1 ≤ ([a₀, a₁, a₂, a₃] : List Bool).squareCentreCount := by
  intro a₀ a₁ a₂ a₃
  rw [List.squareCentreCount_eq_card_filter_exists_len]
  revert a₀ a₁ a₂ a₃; decide

/-- Every binary word of length `4` has at least one square centre. -/
theorem one_le_squareCentreCount_of_length_four :
    ∀ w : List Bool, w.length = 4 → 1 ≤ w.squareCentreCount := by
  rintro (_ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩⟩) hw <;> simp at hw
  exact four_bits_one_le_squareCentreCount a₀ a₁ a₂ a₃

/-- The binary word `0100` of length `4` has exactly `1` square centre. -/
theorem exists_length_four_squareCentreCount_eq_one :
    ∃ w : List Bool, w.length = 4 ∧ w.squareCentreCount = 1 :=
  ⟨[false, true, false, false], rfl, by
    rw [List.squareCentreCount_eq_card_filter_exists_len]; decide⟩

/-- No binary word of length `4` attains `(4 + 1) / 2 - 2 = 0` square centres. -/
theorem not_harju_karki_at_four :
    ¬ ∃ w : List Bool, w.length = 4 ∧ w.squareCentreCount = (4 + 1) / 2 - 2 := by
  rintro ⟨w, hw, h0⟩
  have h1 := one_le_squareCentreCount_of_length_four w hw
  omega

private lemma len4_left_has_centre : ∀ a₀ a₁ a₂ a₃ : Bool,
    let s := [a₀, a₁, a₂, a₃]
    List.IsSquareCentre 1 s ∨ List.IsSquareCentre 2 s ∨ List.IsSquareCentre 3 s := by decide

private lemma len5_not_two_three_imp_four : ∀ a₀ a₁ a₂ a₃ a₄ : Bool,
    let s := [a₀, a₁, a₂, a₃, a₄]
    ¬ List.IsSquareCentre 2 s → ¬ List.IsSquareCentre 3 s → List.IsSquareCentre 4 s := by decide

private lemma len6_not_two_three_imp_five : ∀ a₀ a₁ a₂ a₃ a₄ a₅ : Bool,
    let s := [a₀, a₁, a₂, a₃, a₄, a₅]
    ¬ List.IsSquareCentre 2 s → ¬ List.IsSquareCentre 3 s → List.IsSquareCentre 5 s := by decide

private lemma slice_take_drop_lift {w : List Bool} {a b q : ℕ} (ha : a ≤ b) (hb : b ≤ w.length)
    (hq : List.IsSquareCentre q ((w.take b).drop a)) : List.IsSquareCentre (a + q) w := by
  have hlen : (w.take a).length = a := by simp [List.length_take]; omega
  have h1 : w.take a ++ (w.take b).drop a = w.take b := by
    rw [show w.take a = (w.take b).take a by rw [List.take_take, Nat.min_eq_left ha]]
    exact List.take_append_drop a (w.take b)
  have hsplit : w.take a ++ (w.take b).drop a ++ w.drop b = w := by rw [h1, List.take_append_drop]
  rw [← hsplit, List.append_assoc]
  simpa only [hlen] using (hq.append_right (w.drop b)).append_left (w.take a)

private lemma take_drop_five {w : List Bool} {a : ℕ} (ha : a + 5 ≤ w.length) :
    (w.take (a + 5)).drop a =
      [w[a]'(by omega), w[a + 1]'(by omega), w[a + 2]'(by omega),
       w[a + 3]'(by omega), w[a + 4]'(by omega)] := by
  refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
  simp only [List.length_drop, List.length_take] at hj
  rw [List.getElem_drop, List.getElem_take]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rfl

private lemma take_drop_six {w : List Bool} {a : ℕ} (ha : a + 6 ≤ w.length) :
    (w.take (a + 6)).drop a =
      [w[a]'(by omega), w[a + 1]'(by omega), w[a + 2]'(by omega),
       w[a + 3]'(by omega), w[a + 4]'(by omega), w[a + 5]'(by omega)] := by
  refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
  simp only [List.length_drop, List.length_take] at hj
  rw [List.getElem_drop, List.getElem_take]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma isSquareCentre_of_slice4 {w : List Bool} (hw : 4 ≤ w.length) :
    List.IsSquareCentre 1 w ∨ List.IsSquareCentre 2 w ∨ List.IsSquareCentre 3 w := by
  have ht : w.take 4 =
      [w[0]'(by omega), w[1]'(by omega), w[2]'(by omega), w[3]'(by omega)] := by
    refine List.ext_getElem (by simp [List.length_take]; omega) fun j hj _ ↦ ?_
    simp only [List.length_take] at hj; rw [List.getElem_take]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hs := len4_left_has_centre (w[0]'(by omega)) (w[1]'(by omega)) (w[2]'(by omega))
    (w[3]'(by omega))
  rw [← ht] at hs
  have hsplit : w.take 4 ++ w.drop 4 = w := List.take_append_drop 4 w
  rcases hs with h1 | h2 | h3
  · left; rw [← hsplit]; exact h1.append_right _
  · right; left; rw [← hsplit]; exact h2.append_right _
  · right; right; rw [← hsplit]; exact h3.append_right _

private lemma isSquareCentre_add_two_of_len5 {w : List Bool} {p : ℕ}
    (hp2 : 2 ≤ p) (hpw : p + 3 ≤ w.length)
    (hp : ¬ List.IsSquareCentre p w) (hp1 : ¬ List.IsSquareCentre (p + 1) w) :
    List.IsSquareCentre (p + 2) w := by
  have hs_eq := take_drop_five (w := w) (a := p - 2) (by omega)
  have lift := fun q hq ↦ slice_take_drop_lift (w := w) (a := p - 2) (b := p - 2 + 5) (q := q)
    (by omega) (by omega) hq
  have hns2 : ¬ List.IsSquareCentre 2 ((w.take (p - 2 + 5)).drop (p - 2)) :=
    fun h ↦ hp (by simpa [show p - 2 + 2 = p by omega] using lift 2 h)
  have hns3 : ¬ List.IsSquareCentre 3 ((w.take (p - 2 + 5)).drop (p - 2)) :=
    fun h ↦ hp1 (by simpa [show p - 2 + 3 = p + 1 by omega] using lift 3 h)
  rw [hs_eq] at hns2 hns3
  have hs4 := len5_not_two_three_imp_four _ _ _ _ _ hns2 hns3
  rw [← hs_eq] at hs4
  simpa [show p - 2 + 4 = p + 2 by omega] using lift 4 hs4

private lemma isSquareCentre_add_three_of_len6 {w : List Bool} {p : ℕ}
    (hp2 : 2 ≤ p) (hpw : p + 4 ≤ w.length)
    (hp : ¬ List.IsSquareCentre p w) (hp1 : ¬ List.IsSquareCentre (p + 1) w) :
    List.IsSquareCentre (p + 3) w := by
  have hs_eq := take_drop_six (w := w) (a := p - 2) (by omega)
  have lift := fun q hq ↦ slice_take_drop_lift (w := w) (a := p - 2) (b := p - 2 + 6) (q := q)
    (by omega) (by omega) hq
  have hns2 : ¬ List.IsSquareCentre 2 ((w.take (p - 2 + 6)).drop (p - 2)) :=
    fun h ↦ hp (by simpa [show p - 2 + 2 = p by omega] using lift 2 h)
  have hns3 : ¬ List.IsSquareCentre 3 ((w.take (p - 2 + 6)).drop (p - 2)) :=
    fun h ↦ hp1 (by simpa [show p - 2 + 3 = p + 1 by omega] using lift 3 h)
  rw [hs_eq] at hns2 hns3
  have hs5 := len6_not_two_three_imp_five _ _ _ _ _ _ hns2 hns3
  rw [← hs_eq] at hs5
  simpa [show p - 2 + 5 = p + 3 by omega] using lift 5 hs5

private def stepDiff (w : List Bool) (p : ℕ) : ℤ :=
  if List.IsSquareCentre p w then -1 else 1

private def prefDiffSum (w : List Bool) (k : ℕ) : ℤ :=
  ∑ p ∈ Finset.Ico 1 k, stepDiff w p

private lemma prefDiffSum_succ {w : List Bool} {k : ℕ} (hk : 1 ≤ k) :
    prefDiffSum w (k + 1) = prefDiffSum w k + stepDiff w k := by
  have hico : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [prefDiffSum, hico, Finset.sum_insert (by simp), add_comm]; rfl

private lemma prefDiffSum_four_le_one {w : List Bool} (hw : 4 ≤ w.length) :
    prefDiffSum w 4 ≤ 1 := by
  have hsum : prefDiffSum w 4 = stepDiff w 1 + stepDiff w 2 + stepDiff w 3 := by
    simp only [prefDiffSum, show (Finset.Ico 1 4 : Finset ℕ) = {1, 2, 3} by decide]
    simp [Finset.sum_insert, add_assoc]
  rw [hsum]
  rcases isSquareCentre_of_slice4 hw with h | h | h <;> simp only [stepDiff, h] <;> split_ifs <;>
    omega

private lemma prefDiffSum_invariant (w : List Bool) :
    ∀ k, 4 ≤ k → k ≤ w.length →
      prefDiffSum w k ≤ 2 ∨
        (6 ≤ k ∧ ¬ List.IsSquareCentre (k - 2) w ∧ ¬ List.IsSquareCentre (k - 1) w ∧
          prefDiffSum w k = 3)
  | k, hk4, hkw => by
    rcases (by omega : k = 4 ∨ 5 ≤ k) with rfl | hk5
    · exact Or.inl ((prefDiffSum_four_le_one hkw).trans (by omega))
    · have ih_prev := prefDiffSum_invariant w (k - 1) (by omega) (by omega)
      have hstep : prefDiffSum w k = prefDiffSum w (k - 1) + stepDiff w (k - 1) := by
        rw [← prefDiffSum_succ (by omega), show k - 1 + 1 = k by omega]
      rcases ih_prev with hk1_le2 | ⟨hk1_6, hnc3, hnc2, hk1_eq3⟩
      · by_cases hc : List.IsSquareCentre (k - 1) w
        · have hd : stepDiff w (k - 1) = -1 := by
            simp only [stepDiff]; exact ite_eq_left_iff.mpr fun h ↦ absurd hc h
          exact Or.inl (by omega)
        · have hd : stepDiff w (k - 1) = 1 := by
            simp only [stepDiff]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hc
          by_cases hle1 : prefDiffSum w (k - 1) ≤ 1
          · exact Or.inl (by omega)
          · have h6 : 6 ≤ k := by
              by_contra hlt5
              have hk5_eq : k = 5 := by omega
              subst hk5_eq; simp only [Nat.reduceSub] at hle1
              have h4 := prefDiffSum_four_le_one (w := w) (by omega); omega
            by_cases hc2 : List.IsSquareCentre (k - 2) w
            · exfalso
              have hd2 : stepDiff w (k - 2) = -1 := by
                simp only [stepDiff]; exact ite_eq_left_iff.mpr fun h ↦ absurd hc2 h
              have hstep2 : prefDiffSum w (k - 1) =
                  prefDiffSum w (k - 2) + stepDiff w (k - 2) := by
                rw [← prefDiffSum_succ (by omega), show k - 2 + 1 = k - 1 by omega]
              rcases prefDiffSum_invariant w (k - 2) (by omega) (by omega) with
                hle | ⟨hk2_6, hnc4, hnc3', _⟩
              · omega
              · have hc_yes := isSquareCentre_add_three_of_len6 (w := w) (p := k - 4)
                  (by omega) (by omega) (by rwa [show k - 4 = k - 2 - 2 by omega])
                  (by rwa [show k - 4 + 1 = k - 2 - 1 by omega])
                exact hc (by rwa [show k - 4 + 3 = k - 1 by omega] at hc_yes)
            · exact Or.inr ⟨h6, hc2, hc, by omega⟩
      · have hc_yes := isSquareCentre_add_two_of_len5 (w := w) (p := k - 3)
          (by omega) (by omega) (by rwa [show k - 3 = k - 1 - 2 by omega])
          (by rwa [show k - 3 + 1 = k - 1 - 1 by omega])
        have hc' : List.IsSquareCentre (k - 1) w := by
          rwa [show k - 3 + 2 = k - 1 by omega] at hc_yes
        have hd : stepDiff w (k - 1) = -1 := by
          simp only [stepDiff]; exact ite_eq_left_iff.mpr fun h ↦ absurd hc' h
        exact Or.inl (by omega)
termination_by k => k

private lemma prefDiffSum_length_eq {w : List Bool} (hw : 1 ≤ w.length) :
    prefDiffSum w w.length = (w.length : ℤ) - 1 - 2 * (w.squareCentreCount : ℤ) := by
  have hsub : w.squareCentres ⊆ Finset.Ico 1 w.length := List.squareCentres_subset_Ico w
  have h1 : ∑ p ∈ w.squareCentres, stepDiff w p = - (w.squareCentreCount : ℤ) := by
    have hc : ∀ p ∈ w.squareCentres, stepDiff w p = -1 := fun p hp ↦ by
      simp only [stepDiff]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (List.mem_squareCentres.mp hp) h
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_neg_one,
      ← List.squareCentreCount_def]
  have h2 : ∑ p ∈ Finset.Ico 1 w.length \ w.squareCentres, stepDiff w p =
      ((w.length : ℤ) - 1) - (w.squareCentreCount : ℤ) := by
    have hc : ∀ p ∈ Finset.Ico 1 w.length \ w.squareCentres, stepDiff w p = 1 := fun p hp ↦ by
      simp only [stepDiff]
      exact ite_eq_right_iff.mpr fun h ↦
        absurd h (List.mem_squareCentres.not.mp (Finset.mem_sdiff.mp hp).2)
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_sdiff_of_subset hsub, Nat.card_Ico, ← List.squareCentreCount_def,
      Nat.cast_sub (List.squareCentreCount_le_length_sub_one w), Nat.cast_sub hw]
    simp
  rw [prefDiffSum, ← Finset.sum_sdiff hsub (f := fun p ↦ stepDiff w p), h1, h2]
  omega

/-- Every binary word `w` of length `≥ 5` satisfies `|w| ≤ 2 * M(w) + 4`. -/
theorem length_le_two_mul_squareCentreCount_add_four {w : List Bool} (hw : 5 ≤ w.length) :
    w.length ≤ 2 * w.squareCentreCount + 4 := by
  have hle3 : prefDiffSum w w.length ≤ 3 := by
    rcases prefDiffSum_invariant w w.length (by omega) le_rfl with h | ⟨_, _, _, h⟩ <;> omega
  rw [prefDiffSum_length_eq (by omega)] at hle3
  omega

/-- Every binary word of length `3` or `≥ 5` has at least `(w.length + 1) / 2 - 2` square
centres. -/
theorem harju_karki_lower_bound {w : List Bool} (hw : w.length = 3 ∨ 5 ≤ w.length) :
    (w.length + 1) / 2 - 2 ≤ w.squareCentreCount := by
  rcases hw with h3 | h5
  · rw [h3]; omega
  · have h := length_le_two_mul_squareCentreCount_add_four h5; omega

private lemma squareCentreCount_eq_sub_one_of_odd_centres {w : List Bool} {m : ℕ}
    (hiff : ∀ p, List.IsSquareCentre p w ↔ ∃ j, 1 ≤ j ∧ j < m ∧ p = 2 * j + 1) :
    w.squareCentreCount = m - 1 := by
  have heq : w.squareCentres = (Finset.Ico 1 m).image (fun j ↦ 2 * j + 1) := by
    ext p
    simp only [List.mem_squareCentres, Finset.mem_image, Finset.mem_Ico, hiff]
    exact ⟨fun ⟨j, h1, h2, hp⟩ ↦ ⟨j, ⟨h1, h2⟩, hp.symm⟩,
      fun ⟨j, ⟨h1, h2⟩, hp⟩ ↦ ⟨j, h1, h2, hp.symm⟩⟩
  rw [List.squareCentreCount_def, heq,
    Finset.card_image_of_injective _ (fun a b h ↦ by omega), Nat.card_Ico]

private lemma not_isSquareCentre_one_of_ne {w : List Bool} (hw : 2 ≤ w.length)
    (h : w[0] ≠ w[1]) : ¬ List.IsSquareCentre 1 w := by
  intro hp
  rcases List.isSquareCentre_iff.mp hp with ⟨u, hu⟩
  rcases List.isSquareAt_iff_forall_getElem.mp hu with ⟨_, hu_p, _, hu_get⟩
  have hu_pos := hu.length_pos
  have hu1 : u.length = 1 := by omega
  have h0 := hu_get 0 (by omega) (by omega) (by omega)
  simp only [hu1, Nat.sub_self, Nat.add_zero] at h0
  exact h (h0.1.trans h0.2.symm)

private lemma not_isSquareCentre_sub_one_of_ne {w : List Bool} (hw : 2 ≤ w.length)
    (h : w[w.length - 2]'(by omega) ≠ w[w.length - 1]'(by omega)) :
    ¬ List.IsSquareCentre (w.length - 1) w := by
  intro hp
  rcases List.isSquareCentre_iff.mp hp with ⟨u, hu⟩
  rcases List.isSquareAt_iff_forall_getElem.mp hu with ⟨_, _, hu_end, hu_get⟩
  have hu_pos := hu.length_pos
  have hu1 : u.length = 1 := by omega
  have h0 := hu_get 0 (by omega) (by omega) (by omega)
  simp only [hu1, Nat.add_zero] at h0
  exact h (h0.1.trans h0.2.symm)

private lemma odd_cons_infPrefix_squareCentreCount {k : ℕ} (hk : 2 ≤ k) :
    (true :: List.infPrefix TauCeti.thueMorse (2 * k)).squareCentreCount = k - 1 := by
  set w := true :: List.infPrefix TauCeti.thueMorse (2 * k)
  have hw_len : w.length = 2 * k + 1 := by simp [w, List.length_infPrefix]
  have hw_get : ∀ {t : ℕ} (ht : t < 2 * k), w[t + 1]'(by omega) = TauCeti.thueMorse t := by
    intro t ht; simp only [w, List.getElem_cons_succ]
    exact List.getElem_infPrefix TauCeti.thueMorse (2 * k) t (by rw [List.length_infPrefix]; omega)
  refine squareCentreCount_eq_sub_one_of_odd_centres fun p ↦ ⟨?_, ?_⟩
  · intro hp
    have hp1 := hp.one_le; have hplt := hp.lt_length; rw [hw_len] at hplt
    rcases Nat.even_or_odd p with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exfalso
      rcases List.isSquareCentre_iff.mp hp with ⟨u, hu⟩
      rcases List.isSquareAt_iff_forall_getElem.mp hu with ⟨_, hu_p, hu_end, hu_get⟩
      have hu_pos := hu.length_pos; rw [hw_len] at hu_end
      rcases Nat.lt_or_eq_of_le hu_p with hu_lt | hu_eq
      · have hsub : List.IsSquareAt u (j + j - 1) (List.infPrefix TauCeti.thueMorse (2 * k)) := by
          refine List.isSquareAt_iff_forall_getElem.mpr ⟨hu.ne_nil, by omega, by
            rw [List.length_infPrefix]; omega, fun t ht _ _ ↦ ?_⟩
          have g := hu_get t ht (by omega) (by omega)
          have h1 : w[j + j - u.length + t]'(by omega) =
              w[(j + j - 1 - u.length + t) + 1]'(by omega) := by congr 1; omega
          have h2 : w[j + j + t]'(by omega) = w[(j + j - 1 + t) + 1]'(by omega) := by
            congr 1; omega
          rw [h1, h2, hw_get (by omega), hw_get (by omega)] at g
          simpa only [List.getElem_infPrefix] using g
        have heven : Even (j + j - 1) := by
          rw [← List.infSlice_zero_left, show (0 : ℕ) = 2 * 0 by rfl] at hsub
          exact List.even_of_isSquareCentre_infSlice_thueMorse_even (i := 0) (n := 2 * k)
            ⟨k, by omega⟩ (List.isSquareCentre_iff.mpr ⟨u, hsub⟩)
        rcases heven with ⟨r, hr⟩; omega
      · have hsq : ∀ t < j, TauCeti.thueMorse t = TauCeti.thueMorse (j + t) := by
          intro t ht
          have g := hu_get (2 * t + 1) (by omega) (by omega) (by omega)
          have h1 : w[j + j - u.length + (2 * t + 1)]'(by omega) = w[2 * t + 1]'(by omega) := by
            congr 1; omega
          have h2 : w[j + j + (2 * t + 1)]'(by omega) = w[2 * (j + t) + 1]'(by omega) := by
            congr 1; omega
          rw [h1, h2, hw_get (by omega), hw_get (by omega),
            TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul] at g
          exact g.1.trans g.2.symm
        have heq : List.infPrefix TauCeti.thueMorse j ++ List.infPrefix TauCeti.thueMorse j =
            List.infPrefix TauCeti.thueMorse (2 * j) := by
          refine List.ext_getElem (by simp [List.length_infPrefix]; omega) fun r hr1 hr2 ↦ ?_
          simp only [List.length_append, List.length_infPrefix] at hr1 hr2
          rcases Nat.lt_or_ge r j with hrj | hrj
          · rw [List.getElem_append_left (by simp [List.length_infPrefix]; omega),
              List.getElem_infPrefix, List.getElem_infPrefix]
          · rw [List.getElem_append_right (by simp [List.length_infPrefix]; omega),
              List.getElem_infPrefix, List.getElem_infPrefix]
            simp only [List.length_infPrefix]
            rw [hsq (r - j) (by omega), show j + (r - j) = r by omega]
        exact List.not_square_prefix_infPrefix_thueMorse
          (u := List.infPrefix TauCeti.thueMorse j)
          (fun h ↦ by have := congr_arg List.length h; simp [List.length_infPrefix] at this; omega)
          (2 * j) ⟨[], by rw [List.append_nil, heq]⟩
    · rcases (by omega : j = 0 ∨ 1 ≤ j) with rfl | hj1
      · refine absurd hp (not_isSquareCentre_one_of_ne (by omega) ?_)
        change true ≠ (List.infPrefix TauCeti.thueMorse (2 * k))[0]'(by
          rw [List.length_infPrefix]; omega)
        rw [List.getElem_infPrefix, TauCeti.thueMorse_zero]; decide
      · exact ⟨j, hj1, by omega, rfl⟩
  · rintro ⟨j, hj1, hjk, rfl⟩
    have hc : List.IsSquareCentre (2 * j) (List.infPrefix TauCeti.thueMorse (2 * k)) := by
      rw [← List.infSlice_zero_left, show (0 : ℕ) = 2 * 0 by rfl,
        List.isSquareCentre_infSlice_thueMorse_even ⟨k, by omega⟩]
      exact ⟨⟨j, by omega⟩, by omega, by omega⟩
    simpa only [List.singleton_append, List.length_cons, List.length_nil, Nat.zero_add,
      show 1 + 2 * j = 2 * j + 1 by omega] using hc.append_left [true]

private lemma infSlice_odd_squareCentreCount {i m : ℕ} (hm : 1 ≤ m)
    (h0 : TauCeti.thueMorse (2 * i + 1) ≠ TauCeti.thueMorse (2 * i + 2))
    (h1 : TauCeti.thueMorse (2 * i + 1 + 2 * m) ≠ TauCeti.thueMorse (2 * i + 2 + 2 * m)) :
    (List.infSlice TauCeti.thueMorse (2 * i + 1) (2 * m + 2)).squareCentreCount = m - 1 := by
  set w := List.infSlice TauCeti.thueMorse (2 * i + 1) (2 * m + 2)
  have hw_len : w.length = 2 * m + 2 := List.length_infSlice _ _ _
  have hw_split : w = [TauCeti.thueMorse (2 * i + 1)] ++
      List.infSlice TauCeti.thueMorse (2 * (i + 1)) (2 * m + 1) := by
    have ha := List.infSlice_add TauCeti.thueMorse (2 * i + 1) 1 (2 * m + 1)
    rwa [show 1 + (2 * m + 1) = 2 * m + 2 by omega,
      show 2 * i + 1 + 1 = 2 * (i + 1) by omega, List.infSlice_one] at ha
  refine squareCentreCount_eq_sub_one_of_odd_centres fun p ↦ ⟨?_, ?_⟩
  · intro hp
    have hp1 := hp.one_le; have hplt := hp.lt_length; rw [hw_len] at hplt
    rcases Nat.even_or_odd p with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exfalso
      rcases List.isSquareCentre_iff.mp hp with ⟨u, hu⟩
      rcases List.isSquareAt_iff_forall_getElem.mp hu with ⟨_, hu_p, hu_end, hu_get⟩
      have hu_pos := hu.length_pos; rw [hw_len] at hu_end
      rcases Nat.lt_or_eq_of_le hu_p with hu_lt | hu_eq
      · have hsub : List.IsSquareAt u (j + j - 1)
            (List.infSlice TauCeti.thueMorse (2 * (i + 1)) (2 * m + 1)) := by
          refine List.isSquareAt_iff_forall_getElem.mpr ⟨hu.ne_nil, by omega, by
            rw [List.length_infSlice]; omega, fun t ht _ _ ↦ ?_⟩
          have g := hu_get t ht (by omega) (by omega)
          simp only [w, List.getElem_infSlice] at g
          rw [List.getElem_infSlice, List.getElem_infSlice]
          exact ⟨(by congr 1; omega : TauCeti.thueMorse (2 * (i + 1) + (j + j - 1 - u.length + t)) =
            TauCeti.thueMorse (2 * i + 1 + (j + j - u.length + t))).trans g.1,
            (by congr 1; omega : TauCeti.thueMorse (2 * (i + 1) + (j + j - 1 + t)) =
            TauCeti.thueMorse (2 * i + 1 + (j + j + t))).trans g.2⟩
        have hbig : List.IsSquareAt u (j + j - 1)
            (List.infSlice TauCeti.thueMorse (2 * (i + 1)) (2 * m + 2)) := by
          have ha := List.infSlice_add TauCeti.thueMorse (2 * (i + 1)) (2 * m + 1) 1
          rw [show (2 * m + 1) + 1 = 2 * m + 2 by omega] at ha
          rw [ha]; exact hsub.append_right _
        rcases List.even_of_isSquareCentre_infSlice_thueMorse_even (i := i + 1)
          (n := 2 * m + 2) ⟨m + 1, by omega⟩ (List.isSquareCentre_iff.mpr ⟨u, hbig⟩) with ⟨r, hr⟩
        omega
      · have hslice_eq : List.infSlice TauCeti.thueMorse (2 * i + 1) (u ++ u).length = u ++ u := by
          refine List.ext_getElem (by simp [List.length_infSlice]) fun t ht _ ↦ ?_
          rw [List.getElem_infSlice]; simp only [List.length_infSlice, List.length_append] at ht
          rcases Nat.lt_or_ge t u.length with htu | htu
          · have g := hu_get t htu (by omega) (by omega)
            simp only [w, List.getElem_infSlice] at g; rw [List.getElem_append_left htu]
            exact (by congr 1; omega : TauCeti.thueMorse (2 * i + 1 + t) =
              TauCeti.thueMorse (2 * i + 1 + (j + j - u.length + t))).trans g.1
          · have g := hu_get (t - u.length) (by omega) (by omega) (by omega)
            simp only [w, List.getElem_infSlice] at g; rw [List.getElem_append_right htu]
            exact (by congr 1; omega : TauCeti.thueMorse (2 * i + 1 + t) =
              TauCeti.thueMorse (2 * i + 1 + (j + j + (t - u.length)))).trans g.2
        exact List.not_even_isSquare_odd_pos_thueMorse hu.ne_nil ⟨j, by omega⟩ ⟨i, rfl⟩ hslice_eq
    · rcases (by omega : j = 0 ∨ (1 ≤ j ∧ j < m) ∨ j = m) with rfl | ⟨hj1, hjm⟩ | hjm
      · exact absurd hp (not_isSquareCentre_one_of_ne (by omega) (by
          simpa only [w, List.getElem_infSlice, Nat.add_zero] using h0))
      · exact ⟨j, hj1, hjm, rfl⟩
      · have hne : w[w.length - 2]'(by omega) ≠ w[w.length - 1]'(by omega) := by
          rw [List.getElem_infSlice, List.getElem_infSlice, hw_len]
          exact fun heq ↦ h1 (heq.trans (by congr 1; omega))
        exact absurd (by simpa only [hw_len, show 2 * m + 2 - 1 = 2 * j + 1 by omega] using hp)
          (not_isSquareCentre_sub_one_of_ne (by omega) hne)
  · rintro ⟨j, hj1, hjm, rfl⟩
    have hc : List.IsSquareCentre (2 * j)
        (List.infSlice TauCeti.thueMorse (2 * (i + 1)) (2 * m)) := by
      rw [List.isSquareCentre_infSlice_thueMorse_even ⟨m, by omega⟩]
      exact ⟨⟨j, by omega⟩, by omega, by omega⟩
    have ha := List.infSlice_add TauCeti.thueMorse (2 * (i + 1)) (2 * m) 1
    rw [hw_split]
    simpa only [List.length_cons, List.length_nil, Nat.zero_add,
      show 1 + 2 * j = 2 * j + 1 by omega] using
      (by rw [ha]; exact hc.append_right _ : List.IsSquareCentre (2 * j) _).append_left
        [TauCeti.thueMorse (2 * i + 1)]

private lemma eight_mul_add_two_attainment {q : ℕ} (hq : 1 ≤ q) :
    ∃ w : List Bool, w.length = 8 * q + 2 ∧ w.squareCentreCount = 4 * q - 1 := by
  refine ⟨List.infSlice TauCeti.thueMorse 3 (8 * q + 2), List.length_infSlice _ _ _, ?_⟩
  have h0 : TauCeti.thueMorse (2 * 1 + 1) ≠ TauCeti.thueMorse (2 * 1 + 2) := by
    rw [TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_one,
      show 2 * 1 + 2 = 2 * (2 * 1) by rfl, TauCeti.thueMorse_two_mul,
      TauCeti.thueMorse_two_mul, TauCeti.thueMorse_one]; decide
  have h1 : TauCeti.thueMorse (2 * 1 + 1 + 2 * (4 * q)) ≠
      TauCeti.thueMorse (2 * 1 + 2 + 2 * (4 * q)) := by
    have hL : TauCeti.thueMorse (2 * 1 + 1 + 2 * (4 * q)) = TauCeti.thueMorse (2 * q) := by
      rw [show 2 * 1 + 1 + 2 * (4 * q) = 2 * (4 * q + 1) + 1 by omega,
        TauCeti.thueMorse_two_mul_add_one, show 4 * q + 1 = 2 * (2 * q) + 1 by omega,
        TauCeti.thueMorse_two_mul_add_one, Bool.not_not]
    have hR : TauCeti.thueMorse (2 * 1 + 2 + 2 * (4 * q)) = TauCeti.thueMorse (2 * q + 1) := by
      rw [show 2 * 1 + 2 + 2 * (4 * q) = 2 * (4 * q + 2) by omega, TauCeti.thueMorse_two_mul,
        show 4 * q + 2 = 2 * (2 * q + 1) by omega, TauCeti.thueMorse_two_mul]
    rw [hL, hR]
    exact PaperLib.ThueMorse.thueMorse_ne_succ_of_even ⟨q, by omega⟩
  simpa only [show 2 * 1 + 1 = 3 by omega, show 2 * (4 * q) + 2 = 8 * q + 2 by omega] using
    infSlice_odd_squareCentreCount (i := 1) (m := 4 * q) (by omega) h0 h1

private lemma eight_mul_add_six_attainment (q : ℕ) :
    ∃ w : List Bool, w.length = 8 * q + 6 ∧ w.squareCentreCount = 4 * q + 1 := by
  set t := 2 * q + 1
  have hqt : q + 1 ≤ 2 ^ t := by
    have h1 : q < 2 ^ q := Nat.lt_two_pow_self
    have h2 : 2 ^ q ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set b := 2 ^ t - 1 - q; set i := 4 * b + 1
  refine ⟨List.infSlice TauCeti.thueMorse (2 * i + 1) (8 * q + 6),
    List.length_infSlice _ _ _, ?_⟩
  have h0 : TauCeti.thueMorse (2 * i + 1) ≠ TauCeti.thueMorse (2 * i + 2) := by
    have hL : TauCeti.thueMorse (2 * i + 1) = TauCeti.thueMorse (2 * b) := by
      rw [TauCeti.thueMorse_two_mul_add_one, show i = 2 * (2 * b) + 1 by omega,
        TauCeti.thueMorse_two_mul_add_one, Bool.not_not]
    have hR : TauCeti.thueMorse (2 * i + 2) = TauCeti.thueMorse (2 * b + 1) := by
      rw [show 2 * i + 2 = 2 * (i + 1) by omega, TauCeti.thueMorse_two_mul,
        show i + 1 = 2 * (2 * b + 1) by omega, TauCeti.thueMorse_two_mul]
    rw [hL, hR]
    exact PaperLib.ThueMorse.thueMorse_ne_succ_of_even ⟨b, by omega⟩
  have h1 : TauCeti.thueMorse (2 * i + 1 + 2 * (4 * q + 2)) ≠
      TauCeti.thueMorse (2 * i + 2 + 2 * (4 * q + 2)) := by
    have hpow : 4 * 2 ^ t = 2 ^ (t + 2) := by rw [pow_add]; ring
    have him : i + (4 * q + 2) = 2 ^ (t + 2) - 1 := by omega
    have hpow_pos : 1 ≤ 2 ^ (t + 2) := Nat.one_le_pow _ _ (by decide)
    have hL : TauCeti.thueMorse (2 * i + 1 + 2 * (4 * q + 2)) = false := by
      rw [show 2 * i + 1 + 2 * (4 * q + 2) = 2 * (i + (4 * q + 2)) + 1 by omega,
        TauCeti.thueMorse_two_mul_add_one, him, PaperLib.ThueMorse.thueMorse_two_pow_sub_one,
        show (t + 2) % 2 = 1 by omega]
      decide
    have hR : TauCeti.thueMorse (2 * i + 2 + 2 * (4 * q + 2)) = true := by
      rw [show 2 * i + 2 + 2 * (4 * q + 2) = 2 * (i + (4 * q + 2) + 1) by omega,
        TauCeti.thueMorse_two_mul, him, Nat.sub_add_cancel hpow_pos, TauCeti.thueMorse_two_pow]
    rw [hL, hR]; decide
  simpa only [show 2 * (4 * q + 2) + 2 = 8 * q + 6 by omega,
    show 4 * q + 2 - 1 = 4 * q + 1 by omega] using
    infSlice_odd_squareCentreCount (i := i) (m := 4 * q + 2) (by omega) h0 h1

private lemma thueMorse_lt_sixteen {k : ℕ} (hk : k < 16) :
    TauCeti.thueMorse k =
      ([false, true, true, false, true, false, false, true,
        true, false, false, true, false, true, true, false] : List Bool)[k]'(by simpa) := by
  have h1 := List.getElem?_infPrefix TauCeti.thueMorse 16 k
  rw [PaperLib.ThueMorse.infPrefix_thueMorse_sixteen, ite_eq_left_iff.mpr (by omega),
    List.getElem?_eq_getElem (by simpa)] at h1
  exact (Option.some.inj h1).symm

private lemma infSlice_append_self_of_eq {a r : ℕ}
    (h : ∀ t < r, TauCeti.thueMorse (a + t) = TauCeti.thueMorse (a + r + t)) :
    List.infSlice TauCeti.thueMorse a
      (List.infSlice TauCeti.thueMorse a r ++ List.infSlice TauCeti.thueMorse a r).length =
      List.infSlice TauCeti.thueMorse a r ++ List.infSlice TauCeti.thueMorse a r := by
  set u := List.infSlice TauCeti.thueMorse a r
  have hu_len : u.length = r := List.length_infSlice _ _ _
  refine List.ext_getElem (by simp [List.length_infSlice]) fun t ht _ ↦ ?_
  rw [List.getElem_infSlice]; simp only [List.length_infSlice, List.length_append, hu_len] at ht
  rcases Nat.lt_or_ge t r with htr | htr
  · rw [List.getElem_append_left (by omega), List.getElem_infSlice]
  · rw [List.getElem_append_right (by rw [hu_len]; omega), List.getElem_infSlice,
      h (t - u.length) (by omega)]; congr 1; omega

private lemma no_square_prefix_infSlice_three {r : ℕ} (hr : 1 ≤ r) :
    ¬ ∀ t < r, TauCeti.thueMorse (3 + t) = TauCeti.thueMorse (3 + r + t) := by
  intro hsq
  set u := List.infSlice TauCeti.thueMorse 3 r
  have hu_len : u.length = r := List.length_infSlice _ _ _
  have hu_ne : u ≠ [] := fun h ↦ by rw [h] at hu_len; simp at hu_len; omega
  have hslice := infSlice_append_self_of_eq hsq
  rcases Nat.even_or_odd r with heven | hodd
  · exact List.not_even_isSquare_odd_pos_thueMorse hu_ne (by simpa [hu_len] using heven)
      ⟨1, rfl⟩ hslice
  · have hfac : List.IsFactorOfInf (u ++ u) TauCeti.thueMorse :=
      List.isFactorOfInf_iff.mpr ⟨3, hslice⟩
    rcases List.eq_one_or_three_of_isSquare_odd_isFactorOfInf_thueMorse hu_ne
        (by simpa [hu_len] using hodd) hfac with h1 | h3
    · rw [hu_len] at h1; subst h1
      have h0 := hsq 0 (by omega)
      rw [thueMorse_lt_sixteen (by decide), thueMorse_lt_sixteen (by decide)] at h0
      revert h0; decide
    · rw [hu_len] at h3; subst h3
      have h2 := hsq 2 (by omega)
      rw [thueMorse_lt_sixteen (by decide), thueMorse_lt_sixteen (by decide)] at h2
      revert h2; decide

private lemma no_square_prefix_infSlice_six {r : ℕ} (hr : 1 ≤ r) :
    ¬ ∀ t < r, TauCeti.thueMorse (6 + t) = TauCeti.thueMorse (6 + r + t) := by
  intro hsq
  rcases Nat.even_or_odd r with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · refine no_square_prefix_infSlice_three (r := d) (by omega) fun t ht ↦ ?_
    have h := hsq (2 * t) (by omega)
    rw [show 6 + 2 * t = 2 * (3 + t) by omega,
      show 6 + (d + d) + 2 * t = 2 * (3 + d + t) by omega,
      TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul] at h
    exact h
  · set u := List.infSlice TauCeti.thueMorse 6 (2 * d + 1)
    have hu_len : u.length = 2 * d + 1 := List.length_infSlice _ _ _
    have hu_ne : u ≠ [] := fun h ↦ by rw [h] at hu_len; simp at hu_len
    have hfac : List.IsFactorOfInf (u ++ u) TauCeti.thueMorse :=
      List.isFactorOfInf_iff.mpr ⟨6, infSlice_append_self_of_eq hsq⟩
    rcases List.eq_one_or_three_of_isSquare_odd_isFactorOfInf_thueMorse hu_ne
        (by rw [hu_len]; exact ⟨d, rfl⟩) hfac with h1 | h3
    · rw [hu_len] at h1; have h0 := hsq 0 (by omega); rw [h1] at h0
      rw [thueMorse_lt_sixteen (by decide), thueMorse_lt_sixteen (by decide)] at h0
      revert h0; decide
    · rw [hu_len] at h3; have h1 := hsq 1 (by omega); rw [h3] at h1
      rw [thueMorse_lt_sixteen (by decide), thueMorse_lt_sixteen (by decide)] at h1
      revert h1; decide

private lemma isOverlapFree_cons_of_no_square_prefix {a : Bool} {s : List Bool}
    (hs : List.IsOverlapFree s)
    (hnp : ∀ (r : ℕ), 1 ≤ r → ∀ (h2r : 2 * r ≤ s.length),
      ¬ ∀ (t : ℕ) (ht : t < r), s[t]'(by omega) = s[r + t]'(by omega)) :
    List.IsOverlapFree (a :: s) := by
  rw [List.isOverlapFree_iff_forall_singleton]
  rintro b z ⟨l, r, hEq⟩
  rcases l with _ | ⟨c, l'⟩
  · simp only [List.nil_append, List.cons_append, List.append_assoc] at hEq
    injection hEq with _ htail
    rcases (⟨r, by simpa [List.append_assoc] using htail⟩ :
        (z ++ [b]) ++ (z ++ [b]) <+: s) with ⟨t', ht'⟩
    have h2u : 2 * (z ++ [b]).length ≤ s.length := by
      have hl := congr_arg List.length ht'
      simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega
    refine hnp (z ++ [b]).length (by simp) h2u fun i hi ↦ ?_
    have hlen : ((z ++ [b]) ++ (z ++ [b])).length =
        (z ++ [b]).length + (z ++ [b]).length := List.length_append
    have hi1 : i < ((z ++ [b]) ++ (z ++ [b])).length := by omega
    have hi2 : (z ++ [b]).length + i < ((z ++ [b]) ++ (z ++ [b])).length := by omega
    have h1 : s[i]'(by omega) = (z ++ [b])[i]'hi := by
      simp only [← ht']; rw [List.getElem_append_left hi1, List.getElem_append_left hi]
    have h2 : s[(z ++ [b]).length + i]'(by omega) = (z ++ [b])[i]'hi := by
      simp only [← ht']; rw [List.getElem_append_left hi2, List.getElem_append_right (by omega)]
      simp
    exact h1.trans h2.symm
  · rw [List.isOverlapFree_iff_forall_singleton] at hs
    refine hs b z ⟨l', r, ?_⟩
    simp only [List.cons_append] at hEq; injection hEq

private lemma getElem_expandWord_thueMorseMorphism_two_mul (w : List Bool) (k : ℕ)
    (hk : 2 * k < (TauCeti.thueMorseMorphism.expandWord w).length) :
    (TauCeti.thueMorseMorphism.expandWord w)[2 * k] =
      w[k]'(by rw [TauCeti.UniformMorphism.length_expandWord] at hk; omega) := by
  rw [TauCeti.UniformMorphism.getElem_expandWord]
  have hd : (2 * k) / 2 = k := Nat.mul_div_right k (by decide)
  have hm : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
  have hidx : (⟨(2 * k) % 2, TauCeti.UniformMorphism.mod_lt_of_lt_length_expandWord hk⟩ :
      Fin 2) = 0 := Fin.ext hm
  simp only [hd, hidx, TauCeti.thueMorseMorphism_block_zero]

private lemma getElem_expandWord_thueMorseMorphism_two_mul_add_one (w : List Bool) (k : ℕ)
    (hk : 2 * k + 1 < (TauCeti.thueMorseMorphism.expandWord w).length) :
    (TauCeti.thueMorseMorphism.expandWord w)[2 * k + 1] =
      !(w[k]'(by rw [TauCeti.UniformMorphism.length_expandWord] at hk; omega)) := by
  rw [TauCeti.UniformMorphism.getElem_expandWord]
  have hd : (2 * k + 1) / 2 = k := by omega
  have hm : (2 * k + 1) % 2 = 1 := by omega
  have hidx : (⟨(2 * k + 1) % 2, TauCeti.UniformMorphism.mod_lt_of_lt_length_expandWord hk⟩ :
      Fin 2) = 1 := Fin.ext hm
  simp only [hd, hidx, TauCeti.thueMorseMorphism_block_one]

private def borderedWord (v : List Bool) (hv : 2 ≤ v.length) : List Bool :=
  (!v[0]'(by omega)) ::
    (TauCeti.thueMorseMorphism.expandWord v ++ [v[v.length - 1]'(by omega)])

private lemma borderedWord_length (v : List Bool) (hv : 2 ≤ v.length) :
    (borderedWord v hv).length = 2 * v.length + 2 := by
  simp only [borderedWord, List.length_cons, List.length_nil, List.length_append,
    TauCeti.UniformMorphism.length_expandWord]

private lemma borderedWord_get_zero {v : List Bool} (hv : 2 ≤ v.length) {k : ℕ} (hk : k = 0) :
    (borderedWord v hv)[k]'(by rw [borderedWord_length]; omega) = !v[0]'(by omega) := by
  subst hk; rfl

private lemma borderedWord_get_succ {v : List Bool} (hv : 2 ≤ v.length) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * v.length) :
    (borderedWord v hv)[k]'(by rw [borderedWord_length]; omega) =
      (TauCeti.thueMorseMorphism.expandWord v)[k - 1]'(by
        rw [TauCeti.UniformMorphism.length_expandWord]; omega) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  simp only [borderedWord, List.getElem_cons_succ, Nat.add_sub_cancel]
  exact List.getElem_append_left (by rw [TauCeti.UniformMorphism.length_expandWord]; omega)

private lemma borderedWord_get_odd {v : List Bool} (hv : 2 ≤ v.length) {k : ℕ}
    (hk : k < 2 * v.length + 1) (hodd : k % 2 = 1) :
    (borderedWord v hv)[k]'(by rw [borderedWord_length]; omega) = v[k / 2]'(by omega) := by
  refine (borderedWord_get_succ hv (by omega) (by omega)).trans ?_
  exact (by congr 1; omega : (TauCeti.thueMorseMorphism.expandWord v)[k - 1]'(by
      rw [TauCeti.UniformMorphism.length_expandWord]; omega) =
    (TauCeti.thueMorseMorphism.expandWord v)[2 * (k / 2)]'(by
      rw [TauCeti.UniformMorphism.length_expandWord]; omega)).trans
    (getElem_expandWord_thueMorseMorphism_two_mul v (k / 2)
      (by rw [TauCeti.UniformMorphism.length_expandWord]; omega))

private lemma borderedWord_get_even {v : List Bool} (hv : 2 ≤ v.length) {k : ℕ}
    (hk1 : 2 ≤ k) (hk : k < 2 * v.length + 1) (heven : k % 2 = 0) :
    (borderedWord v hv)[k]'(by rw [borderedWord_length]; omega) = !v[k / 2 - 1]'(by omega) := by
  refine (borderedWord_get_succ hv (by omega) (by omega)).trans ?_
  exact (by congr 1; omega : (TauCeti.thueMorseMorphism.expandWord v)[k - 1]'(by
      rw [TauCeti.UniformMorphism.length_expandWord]; omega) =
    (TauCeti.thueMorseMorphism.expandWord v)[2 * (k / 2 - 1) + 1]'(by
      rw [TauCeti.UniformMorphism.length_expandWord]; omega)).trans
    (getElem_expandWord_thueMorseMorphism_two_mul_add_one v (k / 2 - 1)
      (by rw [TauCeti.UniformMorphism.length_expandWord]; omega))

private lemma borderedWord_get_last {v : List Bool} (hv : 2 ≤ v.length) {k : ℕ}
    (hk : k = 2 * v.length + 1) :
    (borderedWord v hv)[k]'(by rw [borderedWord_length]; omega) = v[v.length - 1]'(by omega) := by
  subst hk; simp only [borderedWord, List.getElem_cons_succ]
  rw [List.getElem_append_right (by rw [TauCeti.UniformMorphism.length_expandWord])]
  simp only [TauCeti.UniformMorphism.length_expandWord, Nat.sub_self, List.getElem_singleton]

private lemma borderedWord_odd_iff {v : List Bool} (hv : 2 ≤ v.length) (j : ℕ) :
    List.IsSquareCentre (2 * j + 1) (borderedWord v hv) ↔ 1 ≤ j ∧ j < v.length := by
  set w := borderedWord v hv
  have hw_len : w.length = 2 * v.length + 2 := borderedWord_length v hv
  constructor
  · intro hp
    have hplt := hp.lt_length; rw [hw_len] at hplt
    rcases (by omega : j = 0 ∨ (1 ≤ j ∧ j < v.length) ∨ j = v.length) with rfl | hj | rfl
    · refine absurd hp (not_isSquareCentre_one_of_ne (w := w) (by omega) ?_)
      rw [borderedWord_get_zero hv rfl, borderedWord_get_odd hv (by omega) (by omega)]
      cases v[0]'(by omega) <;> decide
    · exact hj
    · have hne : w[w.length - 2]'(by omega) ≠ w[w.length - 1]'(by omega) := by
        rw [borderedWord_get_even hv (by omega) (by omega) (by omega),
          borderedWord_get_last hv (by omega)]
        simp only [hw_len, show (2 * v.length + 2 - 2) / 2 - 1 = v.length - 1 by omega]
        cases v[v.length - 1]'(by omega) <;> decide
      exact absurd (by simpa [hw_len] using hp) (not_isSquareCentre_sub_one_of_ne (by omega) hne)
  · rintro ⟨hj1, hjv⟩
    have hc := List.isSquareCentre_two_mul_expandWord_thueMorseMorphism hj1 hjv
    have hR := (hc.append_right [v[v.length - 1]'(by omega)]).append_left [!v[0]'(by omega)]
    simpa [w, borderedWord, List.singleton_append, show 1 + 2 * j = 2 * j + 1 by omega] using hR

private lemma borderedWord_even_cases {v u : List Bool} (hv2 : 2 ≤ v.length)
    (hv : List.IsOverlapFree v)
    (hne : v[v.length - 2]'(by omega) ≠ v[v.length - 1]'(by omega)) {j : ℕ}
    (hu : List.IsSquareAt u (2 * j) (borderedWord v hv2)) :
    (∃ (_h2j : 2 * j ≤ v.length), 1 ≤ j ∧
      ∀ (r : ℕ) (hr : r < j), v[r]'(by omega) = v[j + r]'(by omega)) ∨
    (∃ (_heq : 2 * j = v.length + 1), 2 ≤ j ∧
      v[j - 2]'(by omega) = v[j - 1]'(by omega) ∧
      v[j - 1]'(by omega) = v[j]'(by omega)) ∨
    (let s := v.length + 1 - j
     ∃ (_hs2 : 2 ≤ s) (_h2s : 2 * s ≤ v.length),
       v[v.length - s]'(by omega) = v[v.length - 1]'(by omega) ∧
       ∀ (r : ℕ) (hr : r < s),
         v[v.length - 2 * s + r]'(by omega) = v[v.length - s + r]'(by omega)) := by
  set w := borderedWord v hv2
  have hw_len : w.length = 2 * v.length + 2 := borderedWord_length v hv2
  rcases List.isSquareAt_iff_forall_getElem.mp hu with ⟨hu_ne, hu_p, hu_end, hu_get⟩
  have hu_pos := hu.length_pos; rw [hw_len] at hu_end
  have hj1 : 1 ≤ j := by omega
  have hmatch (t : ℕ) (ht : t < u.length) :
      w[2 * j - u.length + t]'(by omega) = w[2 * j + t]'(by omega) :=
    let g := hu_get t ht (by omega) (by omega); g.1.trans g.2.symm
  have hnot_mid : ¬ (1 ≤ 2 * j - u.length ∧ 2 * j + u.length ≤ 2 * v.length + 1) := by
    rintro ⟨hL_bd, hR_bd⟩
    have hsub : List.IsSquareAt u (2 * j - 1) (TauCeti.thueMorseMorphism.expandWord v) := by
      refine List.isSquareAt_iff_forall_getElem.mpr ⟨hu_ne, by omega, by
        rw [TauCeti.UniformMorphism.length_expandWord]; omega, fun t ht _ _ ↦ ?_⟩
      have g := hu_get t ht (by omega) (by omega)
      rw [borderedWord_get_succ hv2 (by omega) (by omega),
        borderedWord_get_succ hv2 (by omega) (by omega)] at g
      exact ⟨(by congr 1; omega :
          (TauCeti.thueMorseMorphism.expandWord v)[2 * j - 1 - u.length + t]'(by
            rw [TauCeti.UniformMorphism.length_expandWord]; omega) =
          (TauCeti.thueMorseMorphism.expandWord v)[2 * j - u.length + t - 1]'(by
            rw [TauCeti.UniformMorphism.length_expandWord]; omega)).trans g.1,
        (by congr 1; omega :
          (TauCeti.thueMorseMorphism.expandWord v)[2 * j - 1 + t]'(by
            rw [TauCeti.UniformMorphism.length_expandWord]; omega) =
          (TauCeti.thueMorseMorphism.expandWord v)[2 * j + t - 1]'(by
            rw [TauCeti.UniformMorphism.length_expandWord]; omega)).trans g.2⟩
    rcases List.even_of_isSquareCentre_expandWord_thueMorseMorphism hv
      (List.isSquareCentre_iff.mpr ⟨u, hsub⟩) with ⟨r, hr⟩
    omega
  by_cases hu_eq : u.length = 2 * j
  · rcases (by omega : 2 * j ≤ v.length ∨ 2 * j = v.length + 1) with hle | heq
    · refine Or.inl ⟨hle, hj1, fun r hr ↦ ?_⟩
      have g := hmatch (2 * r + 1) (by omega)
      rw [borderedWord_get_odd hv2 (by omega) (by omega),
        borderedWord_get_odd hv2 (by omega) (by omega)] at g
      simpa only [show (2 * j - u.length + (2 * r + 1)) / 2 = r by omega,
        show (2 * j + (2 * r + 1)) / 2 = j + r by omega] using g
    · refine Or.inr (Or.inl ⟨heq, by omega, ?_, ?_⟩)
      · have g2 := hmatch (2 * j - 2) (by omega)
        rw [borderedWord_get_even hv2 (by omega) (by omega) (by omega),
          borderedWord_get_even hv2 (by omega) (by omega) (by omega)] at g2
        have g1 := hmatch (2 * j - 1) (by omega)
        rw [borderedWord_get_odd hv2 (by omega) (by omega),
          borderedWord_get_last hv2 (by omega)] at g1
        have h2' := Bool.not_inj g2
        have a1 : v[j - 2]'(by omega) = v[2 * j - 2]'(by omega) := by
          simpa only [show (2 * j - u.length + (2 * j - 2)) / 2 - 1 = j - 2 by omega,
            show (2 * j + (2 * j - 2)) / 2 - 1 = 2 * j - 2 by omega] using h2'
        have a2 : v[j - 1]'(by omega) = v[v.length - 1]'(by omega) := by
          simpa only [show (2 * j - u.length + (2 * j - 1)) / 2 = j - 1 by omega] using g1
        exact a1.trans (by convert a2.symm using 2; omega)
      · have g0 := hmatch 0 (by omega)
        rw [borderedWord_get_zero hv2 (by omega),
          borderedWord_get_even hv2 (by omega) (by omega) (by omega)] at g0
        have g1 := hmatch 1 (by omega)
        rw [borderedWord_get_odd hv2 (by omega) (by omega),
          borderedWord_get_odd hv2 (by omega) (by omega)] at g1
        have a0 : v[0]'(by omega) = v[j - 1]'(by omega) := by
          simpa only [show (2 * j + 0) / 2 - 1 = j - 1 by omega] using Bool.not_inj g0
        have a1 : v[0]'(by omega) = v[j]'(by omega) := by
          simpa only [show (2 * j - u.length + 1) / 2 = 0 by omega,
            show (2 * j + 1) / 2 = j by omega] using g1
        exact a0.symm.trans a1
  · right; right
    set s := v.length + 1 - j
    have h2s : 2 * s ≤ v.length := by omega
    have hs2 : 2 ≤ s := by
      by_contra hs_lt
      have g0 := hmatch 0 (by omega)
      rw [borderedWord_get_even hv2 (by omega) (by omega) (by omega),
        borderedWord_get_even hv2 (by omega) (by omega) (by omega)] at g0
      exact hne (by simpa only [show (2 * j - u.length + 0) / 2 - 1 = v.length - 2 by omega,
        show (2 * j + 0) / 2 - 1 = v.length - 1 by omega] using Bool.not_inj g0)
    refine ⟨hs2, h2s, ?_, fun r hr ↦ ?_⟩
    · have gl := hmatch (2 * s - 1) (by omega)
      rw [borderedWord_get_odd hv2 (by omega) (by omega),
        borderedWord_get_last hv2 (by omega)] at gl
      simpa only [show (2 * j - u.length + (2 * s - 1)) / 2 = v.length - s by omega] using gl
    · have gr := hmatch (2 * r) (by omega)
      rw [borderedWord_get_even hv2 (by omega) (by omega) (by omega),
        borderedWord_get_even hv2 (by omega) (by omega) (by omega)] at gr
      simpa only [show (2 * j - u.length + 2 * r) / 2 - 1 = v.length - 2 * s + r by omega,
        show (2 * j + 2 * r) / 2 - 1 = v.length - s + r by omega] using Bool.not_inj gr

private lemma no_suffix_square_thueMorse_four_mul {c s : ℕ} (hs2 : 2 ≤ s) (h2s : 2 * s ≤ 4 * c - 2)
    (hend : TauCeti.thueMorse (4 * c + 2 - s) = TauCeti.thueMorse (4 * c + 1))
    (hsuf : ∀ r < s, TauCeti.thueMorse (4 * c + 2 - 2 * s + r) =
      TauCeti.thueMorse (4 * c + 2 - s + r)) : False := by
  have h_pen : TauCeti.thueMorse (4 * c + 1 - s) = TauCeti.thueMorse (4 * c + 1) := by
    have := hsuf (s - 1) (by omega)
    rwa [show 4 * c + 2 - 2 * s + (s - 1) = 4 * c + 1 - s by omega,
      show 4 * c + 2 - s + (s - 1) = 4 * c + 1 by omega] at this
  rcases Nat.even_or_odd s with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · have hc2 : 2 ≤ c := by omega
    have hd_sq : ∀ t < d,
        TauCeti.thueMorse (2 * c + 1 - 2 * d + t) = TauCeti.thueMorse (2 * c + 1 - d + t) := by
      intro t ht; have h := hsuf (2 * t) (by omega)
      rwa [show 4 * c + 2 - 2 * (d + d) + 2 * t = 2 * (2 * c + 1 - 2 * d + t) by omega,
        show 4 * c + 2 - (d + d) + 2 * t = 2 * (2 * c + 1 - d + t) by omega,
        TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul] at h
    have hd_last : TauCeti.thueMorse (2 * c + 1 - d) = !TauCeti.thueMorse (2 * c) := by
      rwa [show 4 * c + 2 - (d + d) = 2 * (2 * c + 1 - d) by omega,
        show 4 * c + 1 = 2 * (2 * c) + 1 by omega,
        TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul_add_one] at hend
    have hd_pen : TauCeti.thueMorse (2 * c - d) = TauCeti.thueMorse (2 * c) := by
      rw [show 4 * c + 1 - (d + d) = 2 * (2 * c - d) + 1 by omega,
        show 4 * c + 1 = 2 * (2 * c) + 1 by omega,
        TauCeti.thueMorse_two_mul_add_one, TauCeti.thueMorse_two_mul_add_one] at h_pen
      exact Bool.not_inj h_pen
    set z := List.infSlice TauCeti.thueMorse (2 * c + 1 - 2 * d) d
    have hz_len : z.length = d := List.length_infSlice _ _ _
    have hz_ne : z ≠ [] := fun h ↦ by rw [h] at hz_len; simp at hz_len; omega
    have hz_sq := infSlice_append_self_of_eq (a := 2 * c + 1 - 2 * d) (r := d) fun t ht ↦ by
      simpa [show 2 * c + 1 - 2 * d + d + t = 2 * c + 1 - d + t by omega] using hd_sq t ht
    rcases Nat.even_or_odd d with hd_even | hd_odd
    · exact List.not_even_isSquare_odd_pos_thueMorse hz_ne (by simpa [hz_len] using hd_even)
        ⟨c - d, by omega⟩ hz_sq
    · rcases List.eq_one_or_three_of_isSquare_odd_isFactorOfInf_thueMorse hz_ne
          (by simpa [hz_len] using hd_odd) (List.isFactorOfInf_iff.mpr ⟨2 * c + 1 - 2 * d, hz_sq⟩)
          with hd1_eq | hd3_eq
      · have hd_eq : d = 1 := by omega
        subst hd_eq; simp only [Nat.add_sub_cancel] at hd_last
        cases h : TauCeti.thueMorse (2 * c) <;> simp [h] at hd_last
      · have hd_eq : d = 3 := by omega
        subst hd_eq
        have h_t1 := hd_sq 1 (by omega)
        rw [show 2 * c + 1 - 2 * 3 + 1 = 2 * c - 4 by omega,
          show 2 * c + 1 - 3 + 1 = 2 * c - 1 by omega] at h_t1
        have h_ev1 : TauCeti.thueMorse (2 * c - 4) ≠ TauCeti.thueMorse (2 * c - 3) := by
          simpa [show 2 * c - 4 + 1 = 2 * c - 3 by omega] using
            PaperLib.ThueMorse.thueMorse_ne_succ_of_even (y := 2 * c - 4) ⟨c - 2, by omega⟩
        have h_ev2 : TauCeti.thueMorse (2 * c - 2) ≠ TauCeti.thueMorse (2 * c - 1) := by
          simpa [show 2 * c - 2 + 1 = 2 * c - 1 by omega] using
            PaperLib.ThueMorse.thueMorse_ne_succ_of_even (y := 2 * c - 2) ⟨c - 1, by omega⟩
        rw [show 2 * c + 1 - 3 = 2 * c - 2 by omega] at hd_last
        rw [h_t1, hd_pen] at h_ev1; rw [hd_last] at h_ev2
        cases hc0 : TauCeti.thueMorse (2 * c) <;>
          cases hc1 : TauCeti.thueMorse (2 * c - 1) <;> simp_all
  · refine PaperLib.ThueMorse.thueMorse_ne_succ_of_even (y := 4 * c - 2 * d)
      ⟨2 * c - d, by omega⟩ ?_
    have h_pen' : TauCeti.thueMorse (4 * c - 2 * d) = TauCeti.thueMorse (4 * c + 1) := by
      rwa [show 4 * c + 1 - (2 * d + 1) = 4 * c - 2 * d by omega] at h_pen
    simpa only [show 4 * c - 2 * d + 1 = 4 * c + 2 - (2 * d + 1) by omega] using
      h_pen'.trans hend.symm

private lemma borderedWord_thueMorse_squareCentreCount {v : List Bool} {c : ℕ}
    (hv2 : 2 ≤ v.length) (hv_odd : Odd v.length) (hv_le : v.length ≤ 4 * c - 1) (hc1 : 1 ≤ c)
    (hv_of : List.IsOverlapFree v)
    (hne : v[v.length - 2]'(by omega) ≠ v[v.length - 1]'(by omega))
    (hv_pos : ∀ {k : ℕ} (_hk1 : 1 ≤ k) (hk2 : k < v.length),
      v[k]'hk2 = TauCeti.thueMorse (4 * c + 2 - (v.length - k)))
    (hno_pref : ∀ {j : ℕ} (_hj1 : 1 ≤ j) (h2j : 2 * j ≤ v.length),
      ¬ ∀ (r : ℕ) (hr : r < j), v[r]'(by omega) = v[j + r]'(by omega))
    (hno_mid : ∀ {j : ℕ} (heq : 2 * j = v.length + 1) (_hj2 : 2 ≤ j),
      ¬ (v[j - 2]'(by omega) = v[j - 1]'(by omega) ∧
         v[j - 1]'(by omega) = v[j]'(by omega))) :
    (borderedWord v hv2).squareCentreCount = v.length - 1 := by
  refine squareCentreCount_eq_sub_one_of_odd_centres fun p ↦ ⟨?_, ?_⟩
  · intro hp
    rcases Nat.even_or_odd p with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exfalso
      rcases List.isSquareCentre_iff.mp hp with ⟨u, hu⟩
      rcases borderedWord_even_cases hv2 hv_of hne (by simpa [two_mul] using hu) with
        ⟨h2j, hj1, hpref⟩ | ⟨heq, hj2, h1, h2⟩ | ⟨hs2, h2s, hend, hsuf⟩
      · exact hno_pref hj1 h2j hpref
      · exact hno_mid heq hj2 ⟨h1, h2⟩
      · rcases hv_odd with ⟨m, hm⟩
        refine no_suffix_square_thueMorse_four_mul (c := c) hs2 (by omega) ?_ fun r hr ↦ ?_
        · rw [hv_pos (by omega) (by omega), hv_pos (by omega) (by omega)] at hend
          simpa only [show 4 * c + 2 - (v.length - (v.length - (v.length + 1 - j))) =
              4 * c + 2 - (v.length + 1 - j) by omega,
            show 4 * c + 2 - (v.length - (v.length - 1)) = 4 * c + 1 by omega] using hend
        · have h := hsuf r hr
          rw [hv_pos (by omega) (by omega), hv_pos (by omega) (by omega)] at h
          simpa only [show 4 * c + 2 - (v.length - (v.length - 2 * (v.length + 1 - j) + r)) =
              4 * c + 2 - 2 * (v.length + 1 - j) + r by omega,
            show 4 * c + 2 - (v.length - (v.length - (v.length + 1 - j) + r)) =
              4 * c + 2 - (v.length + 1 - j) + r by omega] using h
    · rw [borderedWord_odd_iff hv2] at hp; exact ⟨j, hp.1, hp.2, rfl⟩
  · rintro ⟨j, hj1, hjv, rfl⟩; rw [borderedWord_odd_iff hv2]; exact ⟨hj1, hjv⟩

private lemma eight_mul_attainment {q : ℕ} (hq : 1 ≤ q) :
    ∃ w : List Bool, w.length = 8 * q ∧ w.squareCentreCount = 4 * q - 2 := by
  set v := List.infSlice TauCeti.thueMorse 3 (4 * q - 1)
  have hv_len : v.length = 4 * q - 1 := List.length_infSlice _ _ _
  have hv2 : 2 ≤ v.length := by omega
  have hv_get : ∀ {t : ℕ} (ht : t < v.length), v[t]'ht = TauCeti.thueMorse (3 + t) :=
    fun {t} ht ↦ List.getElem_infSlice TauCeti.thueMorse 3 (4 * q - 1) t ht
  have hne : v[v.length - 2]'(by omega) ≠ v[v.length - 1]'(by omega) := by
    rw [hv_get (by omega), hv_get (by omega), show 3 + (v.length - 2) = 4 * q by omega,
      show 3 + (v.length - 1) = 4 * q + 1 by omega]
    exact PaperLib.ThueMorse.thueMorse_ne_succ_of_even ⟨2 * q, by omega⟩
  refine ⟨borderedWord v hv2, by rw [borderedWord_length, hv_len]; omega, ?_⟩
  have hcnt := borderedWord_thueMorse_squareCentreCount hv2 ⟨2 * q - 1, by omega⟩ (c := q)
    (by omega) hq (List.isOverlapFree_infSlice_thueMorse _ _) hne
    (fun {k} _ hk ↦ by rw [hv_get hk]; congr 1; omega)
    (fun {j} hj1 h2j hpref ↦ no_square_prefix_infSlice_three hj1 fun r hr ↦ by
      have h := hpref r hr; rw [hv_get (by omega), hv_get (by omega)] at h
      simpa only [show 3 + (j + r) = 3 + j + r by omega] using h)
    (fun {j} heq hj2 ⟨h1, h2⟩ ↦ by
      rw [hv_get (by omega), hv_get (by omega)] at h1 h2
      exact PaperLib.ThueMorse.not_thueMorse_three_consec (3 + (j - 2))
        ⟨by simpa only [show 3 + (j - 1) = 3 + (j - 2) + 1 by omega] using h1,
         by simpa only [show 3 + (j - 1) = 3 + (j - 2) + 1 by omega,
           show 3 + j = 3 + (j - 2) + 2 by omega] using h2⟩)
  omega

private lemma eight_mul_add_four_attainment {q : ℕ} (hq : 1 ≤ q) :
    ∃ w : List Bool, w.length = 8 * q + 4 ∧ w.squareCentreCount = 4 * q := by
  set v := true :: List.infSlice TauCeti.thueMorse 6 (4 * q)
  have hv_len : v.length = 4 * q + 1 := by simp [v, List.length_infSlice]
  have hv2 : 2 ≤ v.length := by omega
  have hv_of : List.IsOverlapFree v := isOverlapFree_cons_of_no_square_prefix
    (List.isOverlapFree_infSlice_thueMorse _ _) fun r hr1 h2r hsq ↦ by
      rw [List.length_infSlice] at h2r
      refine no_square_prefix_infSlice_six hr1 fun t ht ↦ ?_
      have h := hsq t ht; rw [List.getElem_infSlice, List.getElem_infSlice] at h
      simpa only [show 6 + (r + t) = 6 + r + t by omega] using h
  have hv_pos : ∀ {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < v.length),
      v[i]'hi2 = TauCeti.thueMorse (i + 5) := by
    intro i hi1 hi2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    simp only [v, List.getElem_cons_succ, List.getElem_infSlice]; congr 1; omega
  have hne : v[v.length - 2]'(by omega) ≠ v[v.length - 1]'(by omega) := by
    rw [hv_pos (by omega) (by omega), hv_pos (by omega) (by omega),
      show v.length - 2 + 5 = 4 * q + 4 by omega, show v.length - 1 + 5 = 4 * q + 5 by omega]
    exact PaperLib.ThueMorse.thueMorse_ne_succ_of_even ⟨2 * q + 2, by omega⟩
  refine ⟨borderedWord v hv2, by rw [borderedWord_length, hv_len]; omega, ?_⟩
  have hcnt := borderedWord_thueMorse_squareCentreCount hv2 ⟨2 * q, by omega⟩ (c := q + 1)
    (by omega) (by omega) hv_of hne (fun {k} hk1 hk2 ↦ by rw [hv_pos hk1 hk2]; congr 1; omega)
    (fun {j} hj1 h2j hpref ↦ by
      rcases Nat.even_or_odd j with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · refine no_square_prefix_infSlice_three (r := d) (by omega) fun t ht ↦ ?_
        have h := hpref (2 * t + 1) (by omega)
        rw [hv_pos (by omega) (by omega), hv_pos (by omega) (by omega),
          show 2 * t + 1 + 5 = 2 * (3 + t) by omega,
          show d + d + (2 * t + 1) + 5 = 2 * (3 + d + t) by omega,
          TauCeti.thueMorse_two_mul, TauCeti.thueMorse_two_mul] at h
        exact h
      · rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with rfl | rfl | hd2
        · have h := hpref 0 (by omega)
          simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h
          rw [hv_pos (i := 1) (by omega) (by omega)] at h
          change true = TauCeti.thueMorse 6 at h
          rw [thueMorse_lt_sixteen (by decide)] at h; revert h; decide
        · have h := hpref 2 (by omega)
          rw [hv_pos (by omega) (by omega), hv_pos (by omega) (by omega),
            thueMorse_lt_sixteen (by decide), thueMorse_lt_sixteen (by decide)] at h
          revert h; decide
        · have h2 := hpref 2 (by omega); have h3 := hpref 3 (by omega)
          rw [hv_pos (by omega) (by omega), hv_pos (by omega) (by omega),
            thueMorse_lt_sixteen (by decide), show 2 * d + 1 + 2 + 5 = 2 * (d + 4) by omega,
            TauCeti.thueMorse_two_mul] at h2
          rw [hv_pos (by omega) (by omega), hv_pos (by omega) (by omega),
            thueMorse_lt_sixteen (by decide), show 2 * d + 1 + 3 + 5 = 2 * (d + 4) + 1 by omega,
            TauCeti.thueMorse_two_mul_add_one] at h3
          rw [← h2] at h3; revert h3; decide)
    (fun {j} heq hj2 ⟨h1, h2⟩ ↦ by
      have hj3 : 3 ≤ j := by omega
      rw [hv_pos (by omega) (by omega), hv_pos (by omega) (by omega)] at h1
      rw [hv_pos (by omega) (by omega), hv_pos (by omega) (by omega)] at h2
      exact PaperLib.ThueMorse.not_thueMorse_three_consec (j - 2 + 5)
        ⟨by simpa only [show j - 1 + 5 = j - 2 + 5 + 1 by omega] using h1,
         by simpa only [show j - 1 + 5 = j - 2 + 5 + 1 by omega,
           show j + 5 = j - 2 + 5 + 2 by omega] using h2⟩)
  omega

/-- Exact attainment of `(n + 1) / 2 - 2` for every length `n = 3` or `n ≥ 5`. -/
theorem harju_karki_attainment {n : ℕ} (hn : n = 3 ∨ 5 ≤ n) :
    ∃ w : List Bool, w.length = n ∧ w.squareCentreCount = (n + 1) / 2 - 2 := by
  rcases hn with rfl | hn5
  · exact ⟨[false, true, false], rfl, by
      rw [List.squareCentreCount_eq_card_filter_exists_len]; decide⟩
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk3 : 3 ≤ k := by omega
      rcases (by omega : (k + k) % 8 = 0 ∨ (k + k) % 8 = 2 ∨
          (k + k) % 8 = 4 ∨ (k + k) % 8 = 6) with hm | hm | hm | hm
      · rcases eight_mul_attainment (q := k / 4) (by omega) with ⟨w, hwl, hwc⟩
        exact ⟨w, by omega, by omega⟩
      · rcases eight_mul_add_two_attainment (q := (k - 1) / 4) (by omega) with ⟨w, hwl, hwc⟩
        exact ⟨w, by omega, by omega⟩
      · rcases eight_mul_add_four_attainment (q := (k - 2) / 4) (by omega) with ⟨w, hwl, hwc⟩
        exact ⟨w, by omega, by omega⟩
      · rcases eight_mul_add_six_attainment ((k - 3) / 4) with ⟨w, hwl, hwc⟩
        exact ⟨w, by omega, by omega⟩
    · refine ⟨true :: List.infPrefix TauCeti.thueMorse (2 * k), by simp [List.length_infPrefix],
        ?_⟩
      rw [odd_cons_infPrefix_squareCentreCount (by omega)]; omega

/-- Minimum square-centre count `(n + 1) / 2 - 2` over binary words of length `n = 3` or `n ≥ 5`. -/
theorem harju_karki_theorem4_repaired {n : ℕ} (hn : n = 3 ∨ 5 ≤ n) :
    IsLeast {m | ∃ w : List Bool, w.length = n ∧ w.squareCentreCount = m} ((n + 1) / 2 - 2) := by
  refine ⟨?_, ?_⟩
  · rcases harju_karki_attainment hn with ⟨w, hwl, hwc⟩; exact ⟨w, hwl, hwc⟩
  · rintro m ⟨w, rfl, rfl⟩; exact harju_karki_lower_bound hn

/-! ### Overlap-extension Lemma (`Overlap2021.tex:162–230`) -/

/-- Counterexample when `|x| > |w|`: overlap-free `x ++ w` and `w ++ w` do not imply
overlap-freeness of `x ++ w ++ stripSuffix w (longestCommonSuffix x w)`. -/
theorem lemma_squares_counterexample_gt :
    ∃ x w : List Bool,
      w.length < x.length ∧
        List.IsOverlapFree (x ++ w) ∧
        List.IsOverlapFree (w ++ w) ∧
        List.longestCommonSuffix x w = [] ∧
        ¬ List.IsOverlapFree (x ++ w ++ List.stripSuffix w (List.longestCommonSuffix x w)) :=
  ⟨[false, false, true, false], [false, true], by decide, by decide, by decide, by decide,
    by decide⟩

/-- If `|x| ≤ |w|` and both `x ++ w` and `w ++ w` are overlap-free, then
`x ++ w ++ stripSuffix w (longestCommonSuffix x w)` is overlap-free. -/
theorem isOverlapFree_append_stripSuffix {x w : List Bool} (hxw : x.length ≤ w.length)
    (h1 : List.IsOverlapFree (x ++ w)) (h2 : List.IsOverlapFree (w ++ w)) :
    List.IsOverlapFree (x ++ w ++ List.stripSuffix w (List.longestCommonSuffix x w)) :=
  List.isOverlapFree_append_stripSuffix_longestCommonSuffix hxw h1 h2

/-- If `|x| ≤ |w|`, `longestCommonSuffix x w = []`, and both `x ++ w` and `w ++ w` are
overlap-free, then `x ++ w ++ w` is overlap-free. -/
theorem isOverlapFree_append_self_of_lcs_nil {x w : List Bool} (hxw : x.length ≤ w.length)
    (hs : List.longestCommonSuffix x w = []) (h1 : List.IsOverlapFree (x ++ w))
    (h2 : List.IsOverlapFree (w ++ w)) :
    List.IsOverlapFree (x ++ w ++ w) :=
  List.isOverlapFree_append_self_of_longestCommonSuffix_eq_nil hxw hs h1 h2

/-! ### Pansiot's theorem, no consecutive centres, and `lemma_TM_even` -/

/-- Pansiot's characterization: nonempty unbordered squares in `TauCeti.thueMorse` are
precisely `uu` for `u ∈ {0, 1, 01, 10}`. -/
theorem pansiot_unbordered_squares_thueMorse {u : List Bool} :
    (u ≠ [] ∧ List.IsBifixFree u ∧ List.IsFactorOfInf (u ++ u) TauCeti.thueMorse) ↔
      u = [false] ∨ u = [true] ∨ u = [false, true] ∨ u = [true, false] :=
  List.isBifixFree_isSquare_isFactorOfInf_thueMorse_iff

/-- No factor of `TauCeti.thueMorse` has two consecutive square centres. -/
theorem not_consec_squareCentres_thueMorse_slice (i n p : ℕ) :
    ¬ (List.IsSquareCentre p (List.infSlice TauCeti.thueMorse i n) ∧
      List.IsSquareCentre (p + 1) (List.infSlice TauCeti.thueMorse i n)) := by
  set w := List.infSlice TauCeti.thueMorse i n
  rintro ⟨hp, hp1⟩
  rcases List.exists_isBifixFree_isSquareAt_of_isSquareCentre hp with ⟨u, hu_bf, hu_sq⟩
  rcases List.exists_isBifixFree_isSquareAt_of_isSquareCentre hp1 with ⟨v, hv_bf, hv_sq⟩
  have hu_mem := List.mem_unbordered_thueMorse_of_isSquareAt_infSlice hu_bf hu_sq
  have hv_mem := List.mem_unbordered_thueMorse_of_isSquareAt_infSlice hv_bf hv_sq
  rcases List.isSquareAt_iff_forall_getElem.mp hu_sq with ⟨_, hu_p, hu_end, hu_get⟩
  rcases List.isSquareAt_iff_forall_getElem.mp hv_sq with ⟨_, hv_p, hv_end, hv_get⟩
  have hm_u {t : ℕ} (ht : t < u.length) :
      TauCeti.thueMorse (i + (p - u.length + t)) = u[t]'ht ∧
      TauCeti.thueMorse (i + (p + t)) = u[t]'ht := by
    have g := hu_get t ht (by omega) (by omega)
    simpa only [w, List.getElem_infSlice] using g
  have hm_v {t : ℕ} (ht : t < v.length) :
      TauCeti.thueMorse (i + (p + 1 - v.length + t)) = v[t]'ht ∧
      TauCeti.thueMorse (i + (p + 1 + t)) = v[t]'ht := by
    have g := hv_get t ht (by omega) (by omega)
    simpa only [w, List.getElem_infSlice] using g
  have hu_len12 : u.length = 1 ∨ u.length = 2 := by
    rcases hu_mem with rfl | rfl | rfl | rfl <;> simp
  have hv_len12 : v.length = 1 ∨ v.length = 2 := by
    rcases hv_mem with rfl | rfl | rfl | rfl <;> simp
  have hu_ne (hu2 : u.length = 2) : u[0]'(by omega) ≠ u[1]'(by omega) := by
    rcases hu_mem with rfl | rfl | rfl | rfl
    · simp at hu2
    · simp at hu2
    · exact Bool.false_ne_true
    · exact Bool.false_ne_true.symm
  have hv_ne (hv2 : v.length = 2) : v[0]'(by omega) ≠ v[1]'(by omega) := by
    rcases hv_mem with rfl | rfl | rfl | rfl
    · simp at hv2
    · simp at hv2
    · exact Bool.false_ne_true
    · exact Bool.false_ne_true.symm
  rcases hu_len12 with hu1 | hu2 <;> rcases hv_len12 with hv1 | hv2
  · have ha := hm_u (t := 0) (by omega); have hb := hm_v (t := 0) (by omega)
    simp only [hu1, hv1, Nat.add_zero] at ha hb
    exact PaperLib.ThueMorse.not_thueMorse_three_consec (i + (p - 1))
      ⟨(ha.1.trans ha.2.symm).trans (by congr 1; omega),
       ((by congr 1; omega : TauCeti.thueMorse (i + (p - 1) + 1) =
         TauCeti.thueMorse (i + p)).trans (hb.1.trans hb.2.symm)).trans (by congr 1; omega)⟩
  · have ha := hm_u (t := 0) (by omega)
    have hb0 := hm_v (t := 0) (by omega); have hb1 := hm_v (t := 1) (by omega)
    simp only [hu1, hv2, Nat.add_zero] at ha hb0 hb1
    have mid : TauCeti.thueMorse (i + (p + 1 - 2)) = TauCeti.thueMorse (i + (p + 1 - 2 + 1)) :=
      (ha.1.trans ha.2.symm).trans (by congr 1; omega)
    exact hv_ne hv2 (hb0.1.symm.trans (mid.trans hb1.1))
  · have ha0 := hm_u (t := 0) (by omega); have ha1 := hm_u (t := 1) (by omega)
    have hb := hm_v (t := 0) (by omega)
    simp only [hu2, hv1, Nat.add_zero] at ha0 ha1 hb
    have mid : TauCeti.thueMorse (i + p) = TauCeti.thueMorse (i + (p + 1)) := by
      simpa only [show p + 1 - 1 = p by omega] using hb.1.trans hb.2.symm
    exact hu_ne hu2 (ha0.2.symm.trans (mid.trans ha1.2))
  · have ha0 := hm_u (t := 0) (by omega); have ha1 := hm_u (t := 1) (by omega)
    have hb1 := hm_v (t := 1) (by omega)
    simp only [hu2, hv2, Nat.add_zero] at ha0 ha1 hb1
    refine PaperLib.ThueMorse.not_thueMorse_alt_five (i + (p - 2)) ⟨?_, ?_, ?_⟩
    · exact (ha0.1.trans ha0.2.symm).trans (by congr 1; omega)
    · exact (ha1.1.trans ha1.2.symm).trans (by congr 1; omega)
    · exact ((by congr 1; omega : TauCeti.thueMorse (i + (p - 2) + 2) =
        TauCeti.thueMorse (i + (p + 1 - 2 + 1))).trans (hb1.1.trans hb1.2.symm)).trans
        (by congr 1; omega)

/-- Every factor of `TauCeti.thueMorse` of even length `n` starting at an even index has all
square centres at even positions and square-centre count `n / 2 - 1`. -/
theorem lemma_TM_even {i n : ℕ} (hn : Even n) :
    (∀ p, List.IsSquareCentre p (List.infSlice TauCeti.thueMorse (2 * i) n) → Even p) ∧
      (List.infSlice TauCeti.thueMorse (2 * i) n).squareCentreCount = n / 2 - 1 :=
  ⟨fun _ hp ↦ List.even_of_isSquareCentre_infSlice_thueMorse_even hn hp,
    List.squareCentreCount_infSlice_thueMorse_even i hn⟩

end Papers.arxiv_2108_04572
