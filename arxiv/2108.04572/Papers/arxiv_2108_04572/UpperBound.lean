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
public import Papers.arxiv_2108_04572.Defs

import PaperLib.Combinatorics.Words.RunLength
import Mathlib.Tactic.FinCases

/-!
# Upper Bound on Square Centres in Overlap-Free Binary Words (`arXiv:2108.04572`)

This module formalizes Harju's upper bound `M(w) ≤ ⌈|w| / 2⌉ + 1`, equivalently
`2 * M(w) ≤ |w| + 3`, for all overlap-free binary words `w : List Bool` (`Overlap2021.tex:253–373`),
together with Claims 1 and 2, the symmetric Case (B), the even-length strengthening
`2 * M(w) ≤ |w| + 2`, and the Case-1 counterexample to the literal remark at
`Overlap2021.tex:371–373`.

## Main declarations

- `Papers.arxiv_2108_04572.claim1_consec_square_suffix`: Claim 1 (`Overlap2021.tex:299–300`).
- `Papers.arxiv_2108_04572.claim2_consec_square_eq`: Claim 2 (`Overlap2021.tex:320–321`).
- `Papers.arxiv_2108_04572.caseB_consec_square_eq`: Case (B) symmetric structural theorem
  (`Overlap2021.tex:353–354`).
- `Papers.arxiv_2108_04572.two_mul_squareCentreCount_le_add_three` and
  `Papers.arxiv_2108_04572.upper_bound_squareCentreCount`: Theorem `\ref{upper}`
  (`Overlap2021.tex:260–265`).
- `Papers.arxiv_2108_04572.two_mul_squareCentreCount_le_add_two_of_even`: even-length sharpening
  `2 * M(w) ≤ |w| + 2`.
- `Papers.arxiv_2108_04572.odd_length_of_two_mul_squareCentreCount_eq_add_three`: odd-length
  necessity for `2 * M(w) = |w| + 3`.
- `Papers.arxiv_2108_04572.exists_even_overlapFree_squareCentreCount_eq_ceil_add_one`: Case-1
  counterexample showing `M(w) = ⌈|w| / 2⌉ + 1` occurs at even length `8`.
-/

public section

namespace Papers.arxiv_2108_04572

open List

/-! ### Finite checks for short words (`|w| ≤ 9`) and boundary prefixes -/

private lemma len3_prefix_isPrefixSpecial :
    ∀ a₀ a₁ a₂ c : Bool,
      let u := [a₀, a₁, a₂]
      IsBifixFree u → IsOverlapFree (u ++ u ++ [c]) → IsPrefixSpecial (u ++ u) := by
  decide

private lemma len4_prefix_not_isSquareCentre :
    ∀ a₀ a₁ a₂ a₃ c : Bool,
      let u := [a₀, a₁, a₂, a₃]
      let w := u ++ u ++ [c]
      IsBifixFree u → IsOverlapFree w → ¬ IsSquareCentre 5 w := by
  decide

private lemma len5_double_not_isSquareCentre :
    ∀ a₀ a₁ a₂ a₃ a₄ : Bool,
      let v := [a₀, a₁, a₂, a₃, a₄]
      IsBifixFree v → IsOverlapFree (v ++ v) → ¬ IsSquareCentre 4 (v ++ v) := by
  decide

private lemma len4_double_not_isSquareCentre_three :
    ∀ a₀ a₁ a₂ a₃ c : Bool,
      let v := [a₀, a₁, a₂, a₃]
      let w := v ++ v ++ [c]
      IsBifixFree v → IsOverlapFree w → ¬ IsSquareCentre 3 w := by
  decide

/-! ### Basic list, square-centre, and special-word helpers -/

private lemma eq_append_singleton_of_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ l' : List α, ∃ a : α, l = l' ++ [a] := by
  rcases exists_cons_of_ne_nil (reverse_ne_nil_iff.mpr hl) with ⟨a, r, hr⟩
  refine ⟨r.reverse, a, ?_⟩
  have hrev := congrArg List.reverse hr
  simpa only [reverse_reverse, reverse_cons] using hrev

private lemma isSquareAt_take {α : Type*} {u w : List α} {p k : ℕ}
    (h : IsSquareAt u p w) (hk : p + u.length ≤ k) : IsSquareAt u p (w.take k) := by
  rcases isSquareAt_iff.mp h with ⟨hu, x, y, hlen, rfl⟩
  refine isSquareAt_iff.mpr ⟨hu, x, y.take (k - (p + u.length)), hlen, ?_⟩
  have hsub : (x ++ u ++ u).length ≤ k := by simp only [length_append] at hlen ⊢; omega
  rw [show x ++ u ++ u ++ y = (x ++ u ++ u) ++ y from by simp only [append_assoc],
    take_append, take_of_length_le hsub]
  simp only [length_append] at hlen ⊢
  rw [← hlen]

private lemma not_isPrefixSpecial_of_ne_nil_append_infix {s l w : List Bool}
    (hw : IsOverlapFree w) (hl : l ≠ []) (hinf : (l ++ s) <:+: w) : ¬ IsPrefixSpecial s := by
  intro hs
  rcases eq_append_singleton_of_ne_nil hl with ⟨l', c, rfl⟩
  have hcs : c :: s <:+: l' ++ [c] ++ s :=
    ⟨l', [], by simp only [append_nil, singleton_append, append_assoc]⟩
  exact not_isOverlapFree_cons_of_isPrefixSpecial hs c (hw.of_infix (hcs.trans hinf))

private lemma not_isSuffixSpecial_of_append_ne_nil_infix {s r w : List Bool}
    (hw : IsOverlapFree w) (hr : r ≠ []) (hinf : (s ++ r) <:+: w) : ¬ IsSuffixSpecial s := by
  intro hs
  rcases exists_cons_of_ne_nil hr with ⟨c, r', rfl⟩
  have hsc : s ++ [c] <:+: s ++ c :: r' :=
    ⟨[], r', by simp only [nil_append, append_assoc, singleton_append]⟩
  exact not_isOverlapFree_append_singleton_of_isSuffixSpecial hs c (hw.of_infix (hsc.trans hinf))

private lemma isPrefixSpecial_bool_pair (a : Bool) : IsPrefixSpecial [a, a, !a, a, a, !a] := by
  cases a <;> decide

private lemma isSuffixSpecial_bool_pair (a : Bool) : IsSuffixSpecial [a, !a, !a, a, !a, !a] := by
  cases a <;> decide

private lemma isPrefixSpecial_reverse_take_six_iff {w : List Bool} :
    IsPrefixSpecial (w.reverse.take 6) ↔ IsSuffixSpecial (w.drop (w.length - 6)) := by
  rw [← isSuffixSpecial_reverse_iff]
  have hrev : (w.reverse.take 6).reverse = w.drop (w.length - 6) := by
    rw [reverse_take, length_reverse, reverse_reverse]
  rw [hrev]

private lemma isSuffixSpecial_reverse_drop_six_iff {w : List Bool} :
    IsSuffixSpecial (w.reverse.drop (w.reverse.length - 6)) ↔ IsPrefixSpecial (w.take 6) := by
  have hrev := isPrefixSpecial_reverse_take_six_iff (w := w.reverse)
  simpa only [reverse_reverse, length_reverse] using hrev.symm

private lemma bool_eq_or_eq_not (a b : Bool) : b = a ∨ b = !a := by
  cases a <;> cases b <;> decide

private lemma isBifixFree_reverse {α : Type*} {v : List α} (hv : IsBifixFree v) :
    IsBifixFree v.reverse := by
  intro b hb
  refine hv b.reverse (isProperBifix_iff.mpr
    ⟨reverse_ne_nil_iff.mpr hb.ne_nil, by simpa using hb.length_lt, ?_, ?_⟩)
  · exact reverse_suffix.mp (by simpa only [reverse_reverse] using hb.isSuffix)
  · exact reverse_prefix.mp (by simpa only [reverse_reverse] using hb.isPrefix)

private lemma prefix_square_of_isSquareAt_eq {α : Type*} {u w : List α} {p : ℕ}
    (hp : p = u.length) (h : IsSquareAt u p w) : ∃ y : List α, w = u ++ u ++ y := by
  rcases isSquareAt_iff.mp h with ⟨_, x, y, hlen, rfl⟩
  have hx : x = [] := eq_nil_of_length_eq_zero (by simp only [length_append] at hlen; omega)
  subst hx
  exact ⟨y, by simp⟩

private lemma card_pair_le {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α).card ≤ 2 :=
  (Finset.card_insert_le a {b}).trans (by simp)

private lemma card_triple_le {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α).card ≤ 3 :=
  (Finset.card_insert_le a {b, c}).trans (Nat.succ_le_succ (card_pair_le b c))

private lemma not_isPrefixSpecial_take_six_of_prefix_double {w u y : List Bool}
    (hw : IsOverlapFree w) (hu6 : 6 ≤ u.length) (hw_eq : w = u ++ u ++ y) :
    ¬ IsPrefixSpecial (w.take 6) := by
  subst hw_eq
  have hu_ne : u ≠ [] := by rintro rfl; simp at hu6
  rw [append_assoc, take_append_of_le_length hu6]
  refine not_isPrefixSpecial_of_ne_nil_append_infix hw hu_ne ⟨[], u.drop 6 ++ y, ?_⟩
  calc [] ++ (u ++ u.take 6) ++ (u.drop 6 ++ y)
      = u ++ (u.take 6 ++ u.drop 6) ++ y := by simp only [nil_append, append_assoc]
    _ = u ++ u ++ y := by rw [take_append_drop]

private lemma not_isSuffixSpecial_drop_six_of_suffix_double {w pref u : List Bool}
    (hw : IsOverlapFree w) (hu6 : 6 ≤ u.length) (hw_eq : w = pref ++ u ++ u) :
    ¬ IsSuffixSpecial (w.drop (w.length - 6)) := by
  rw [← isPrefixSpecial_reverse_take_six_iff]
  refine not_isPrefixSpecial_take_six_of_prefix_double (u := u.reverse) (y := pref.reverse)
    hw.reverse (by simpa) ?_
  have h := congrArg List.reverse hw_eq
  simpa only [reverse_append, append_assoc] using h

/-! ### Consecutive unbordered squares: Claim 1, Claim 2, and Case (B) -/

private lemma ne_of_isBifixFree_pair {a b : Bool} (h : IsBifixFree [a, b]) : a ≠ b := by
  intro hab
  rw [hab] at h
  exact h [b] (isProperBifix_iff.mpr ⟨cons_ne_nil b [], by simp, ⟨[b], rfl⟩, ⟨[b], rfl⟩⟩)

private lemma slice_take_drop_eq_three {w : List Bool} {i : ℕ} (hi : i + 3 ≤ w.length) :
    (w.take (i + 3)).drop i =
      [w[i]'(by omega), w[i + 1]'(by omega), w[i + 2]'(by omega)] := by
  refine ext_getElem (by simp [length_drop, length_take]; omega) fun j hj1 hj2 ↦ ?_
  simp only [length_cons, length_nil] at hj2
  rw [getElem_drop, getElem_take]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rfl

private lemma slice_take_drop_eq_five {w : List Bool} {i : ℕ} (hi : i + 5 ≤ w.length) :
    (w.take (i + 5)).drop i =
      [w[i]'(by omega), w[i + 1]'(by omega), w[i + 2]'(by omega),
        w[i + 3]'(by omega), w[i + 4]'(by omega)] := by
  refine ext_getElem (by simp [length_drop, length_take]; omega) fun j hj1 hj2 ↦ ?_
  simp only [length_cons, length_nil] at hj2
  rw [getElem_drop, getElem_take]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
    rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma three_le_length_of_consec_squares {w u v : List Bool} {p : ℕ}
    (hw : IsOverlapFree w) (hu_bf : IsBifixFree u) (hu_sq : IsSquareAt u p w)
    (hv_sq : IsSquareAt v (p + 1) w) (huv : v.length ≤ u.length) :
    3 ≤ u.length := by
  by_contra hlt
  have hu_pos := hu_sq.length_pos
  have hv_pos := hv_sq.length_pos
  have h12 : u.length = 1 ∨ u.length = 2 := by omega
  rcases isSquareAt_iff_forall_getElem.mp hu_sq with ⟨_, hu_p, hu_end, hu_get⟩
  rcases isSquareAt_iff_forall_getElem.mp hv_sq with ⟨_, hv_p, hv_end, hv_get⟩
  rcases h12 with h1 | h2
  · have hv1 : v.length = 1 := by omega
    have hu0 := hu_get 0 (by omega) (by omega) (by omega)
    have hv0 := hv_get 0 (by omega) (by omega) (by omega)
    have h0 : w[p - 1]'(by omega) = u[0]'(by omega) := by
      simpa only [h1, Nat.add_zero] using hu0.1
    have h1w : w[p]'(by omega) = u[0]'(by omega) := by
      simpa only [Nat.add_zero] using hu0.2
    have h2w : w[p + 1]'(by omega) = u[0]'(by omega) := by
      have hvL : w[p]'(by omega) = v[0]'(by omega) := by
        simpa only [hv1, Nat.add_sub_cancel, Nat.add_zero] using hv0.1
      have hvR : w[p + 1]'(by omega) = v[0]'(by omega) := by
        simpa only [Nat.add_zero] using hv0.2
      exact hvR.trans (hvL.symm.trans h1w)
    have hslice : (w.take (p + 2)).drop (p - 1) =
        [u[0]'(by omega), u[0]'(by omega), u[0]'(by omega)] := by
      have hsub : p - 1 + 3 = p + 2 := by omega
      rw [← hsub, slice_take_drop_eq_three (by omega)]
      simp only [h0, show p - 1 + 1 = p by omega, show p - 1 + 2 = p + 1 by omega, h1w, h2w]
    have hinf : [u[0]'(by omega), u[0]'(by omega), u[0]'(by omega)] <:+: w := by
      rw [← hslice]
      exact (drop_suffix _ _).isInfix.trans (take_prefix _ _).isInfix
    exact not_isOverlapFree_triple_self _ (hw.of_infix hinf)
  · have hu_eq : u = [u[0]'(by omega), u[1]'(by omega)] := by
      refine ext_getElem (by omega) fun j hj _ ↦ ?_
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
    have hne : u[0]'(by omega) ≠ u[1]'(by omega) := by
      apply ne_of_isBifixFree_pair
      rwa [← hu_eq]
    have hu0 := hu_get 0 (by omega) (by omega) (by omega)
    have hu1 := hu_get 1 (by omega) (by omega) (by omega)
    have hpm2 : w[p - 2]'(by omega) = u[0]'(by omega) := by
      simpa only [h2, Nat.add_zero] using hu0.1
    have hpm1 : w[p - 1]'(by omega) = u[1]'(by omega) := by
      simpa only [h2, show p - 2 + 1 = p - 1 by omega] using hu1.1
    have hp0 : w[p]'(by omega) = u[0]'(by omega) := by
      simpa only [Nat.add_zero] using hu0.2
    have hp1 : w[p + 1]'(by omega) = u[1]'(by omega) := hu1.2
    rcases (by omega : v.length = 1 ∨ v.length = 2) with hv1 | hv2
    · have hv0 := hv_get 0 (by omega) (by omega) (by omega)
      have hvL : w[p]'(by omega) = v[0]'(by omega) := by
        simpa only [hv1, Nat.add_sub_cancel, Nat.add_zero] using hv0.1
      have hvR : w[p + 1]'(by omega) = v[0]'(by omega) := by
        simpa only [Nat.add_zero] using hv0.2
      exact hne (hp0.symm.trans (hvL.trans (hvR.symm.trans hp1)))
    · have hv0 := hv_get 0 (by omega) (by omega) (by omega)
      have hv1 := hv_get 1 (by omega) (by omega) (by omega)
      have hvL0 : w[p - 1]'(by omega) = v[0]'(by omega) := by
        simpa only [hv2, show p + 1 - 2 = p - 1 by omega, Nat.add_zero] using hv0.1
      have hvL1 : w[p]'(by omega) = v[1]'(by omega) := by
        simpa only [hv2, show p + 1 - 2 + 1 = p by omega] using hv1.1
      have hvR1 : w[p + 2]'(by omega) = v[1]'(by omega) := by
        simpa only [show p + 1 + 1 = p + 2 by omega] using hv1.2
      have hp2 : w[p + 2]'(by omega) = u[0]'(by omega) := hvR1.trans (hvL1.symm.trans hp0)
      have hslice : (w.take (p + 3)).drop (p - 2) =
          [u[0]'(by omega)] ++ [u[1]'(by omega)] ++ [u[0]'(by omega)] ++
            [u[1]'(by omega)] ++ [u[0]'(by omega)] := by
        have hsub : p - 2 + 5 = p + 3 := by omega
        rw [← hsub, slice_take_drop_eq_five (by omega)]
        simp only [hpm2, show p - 2 + 1 = p - 1 by omega, hpm1,
          show p - 2 + 2 = p by omega, hp0,
          show p - 2 + 3 = p + 1 by omega, hp1,
          show p - 2 + 4 = p + 2 by omega, hp2, cons_append, nil_append]
      have hinf : ([u[0]'(by omega)] ++ [u[1]'(by omega)] ++ [u[0]'(by omega)] ++
          [u[1]'(by omega)] ++ [u[0]'(by omega)]) <:+: w := by
        rw [← hslice]
        exact (drop_suffix _ _).isInfix.trans (take_prefix _ _).isInfix
      exact isOverlapFree_iff.mp hw [u[0]'(by omega)] [u[1]'(by omega)] (cons_ne_nil _ _) hinf

private lemma six_le_length_of_consec_form {a : Bool} {u : List Bool}
    (h : u = [a, !a, a, a, !a, !a] ∨
      ∃ z : List Bool, u = [a, !a, a, a, !a] ++ z ++ [a, !a, !a]) : 6 ≤ u.length := by
  rcases h with rfl | ⟨z, rfl⟩ <;> simp

private lemma isPrefixSpecial_double_of_bifix_three {v : List Bool} {c : Bool}
    (hv3 : v.length = 3) (hv_bf : IsBifixFree v) (hof : IsOverlapFree (v ++ v ++ [c])) :
    IsPrefixSpecial (v ++ v) := by
  have hv_eq : v = [v[0]'(by omega), v[1]'(by omega), v[2]'(by omega)] := by
    refine ext_getElem (by omega) fun j hj _ ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> rfl
  rw [hv_eq] at hv_bf hof ⊢
  exact len3_prefix_isPrefixSpecial _ _ _ c hv_bf hof

private lemma consec_square_eq_of_decomp {w x u y v : List Bool} {p : ℕ}
    (hw : IsOverlapFree w) (hu_bf : IsBifixFree u) (hv_sq : IsSquareAt v (p + 1) w)
    (huv : v.length ≤ u.length) (hx_ne : x ≠ []) (hp_eq : p = (x ++ u).length)
    (hw_eq : w = x ++ u ++ u ++ y) :
    ∃ a : Bool,
      (u = [a, !a, a, a, !a, !a] ∨
        ∃ z : List Bool, u = [a, !a, a, a, !a] ++ z ++ [a, !a, !a]) ∧
      w = [a] ++ u ++ u ∧ p = u.length + 1 := by
  subst hw_eq
  have hu_ne : u ≠ [] := by
    intro h
    rw [h, length_nil] at huv
    have h1 := hv_sq.length_pos
    omega
  have hu_sq : IsSquareAt u p (x ++ u ++ u ++ y) :=
    isSquareAt_iff.mpr ⟨hu_ne, x, y, hp_eq.symm, rfl⟩
  have hu3 : 3 ≤ u.length := three_le_length_of_consec_squares hw hu_bf hu_sq hv_sq huv
  rcases exists_cons_of_ne_nil hu_ne with ⟨a, u₁, hu1_eq⟩
  have hu1_ne : u₁ ≠ [] := by
    intro h
    rw [hu1_eq, h, length_singleton] at hu3
    omega
  rcases eq_append_singleton_of_ne_nil hu1_ne with ⟨u₂, b', hu2_eq⟩
  have hu2_ne : u₂ ≠ [] := by
    intro h
    rw [hu1_eq, hu2_eq, h, nil_append, length_cons, length_singleton] at hu3
    omega
  have hb'_ne : b' ≠ a := by
    intro hba
    refine hu_bf [a] (isProperBifix_iff.mpr
      ⟨cons_ne_nil a [], by rw [hu1_eq, hu2_eq]; simp, ?_, ?_⟩)
    · exact ⟨u₂ ++ [b'], by rw [hu1_eq, hu2_eq]; simp⟩
    · exact ⟨a :: u₂, by rw [hu1_eq, hu2_eq, hba]; simp⟩
  have hb' : b' = !a := by cases a <;> cases b' <;> simp_all
  subst b'
  have hu_abc : u = [a] ++ u₂ ++ [!a] := by
    rw [hu1_eq, hu2_eq]; simp only [cons_append, nil_append]
  rcases eq_append_singleton_of_ne_nil hx_ne with ⟨x', d, rfl⟩
  have hd_eq : d = a := by
    rcases bool_eq_or_eq_not a d with hda | hda
    · exact hda
    · exact absurd ⟨x', y, by rw [hda, hu_abc]; simp only [append_assoc]⟩
        (isOverlapFree_iff.mp hw [!a] ([a] ++ u₂) (cons_ne_nil _ _))
  subst d
  rcases exists_cons_of_ne_nil hu2_ne with ⟨e, u₃, rfl⟩
  have he_eq : e = !a := by
    rcases bool_eq_or_eq_not a e with hea | hea
    · exfalso
      exact not_isOverlapFree_triple_self a (hw.of_infix ⟨x', u₃ ++ [!a] ++ u ++ y,
        by rw [hu_abc, hea]; simp only [cons_append, nil_append, append_assoc]⟩)
    · exact hea
  subst e
  have hu_ab : u = [a, !a] ++ u₃ ++ [!a] := by
    rw [hu_abc]; simp only [cons_append, nil_append]
  have hu3_ne : u₃ ≠ [] := by
    rintro rfl
    rw [append_nil] at hu_ab
    have hss : IsSuffixSpecial (u ++ u) := by rw [hu_ab]; cases a <;> decide
    have hy_nil : y = [] := by
      by_contra hy_ne
      rcases exists_cons_of_ne_nil hy_ne with ⟨k, y', hy'⟩
      exact not_isOverlapFree_append_singleton_of_isSuffixSpecial hss k
        (hw.of_infix ⟨x' ++ [a], y', by rw [hy']; simp only [append_assoc]; rfl⟩)
    subst hy_nil
    have hsplit : (x' ++ [a]) ++ u ++ u ++ [] = (x' ++ [a] ++ u ++ [a]) ++ [!a, !a] := by
      rw [hu_ab]; simp only [append_nil, append_assoc, cons_append, nil_append]
    have hlen1 : (x' ++ [a] ++ u ++ [a]).length = p + 1 := by
      rw [hp_eq]; simp only [length_append, length_cons, length_nil]
    have hv_suff : v <:+ x' ++ [a] ++ u ++ [a] := by
      have htake : ((x' ++ [a]) ++ u ++ u ++ []).take (p + 1) = x' ++ [a] ++ u ++ [a] := by
        rw [hsplit, ← hlen1, take_left]
      exact htake ▸ hv_sq.isSuffix_take
    have hv_pref : v <+: [!a, !a] := by
      have hdrop : ((x' ++ [a]) ++ u ++ u ++ []).drop (p + 1) = [!a, !a] := by
        rw [hsplit, ← hlen1, drop_left]
      exact hdrop ▸ hv_sq.isPrefix_drop
    rcases eq_append_singleton_of_ne_nil hv_sq.ne_nil with ⟨v', v_last, hv_eq⟩
    rw [hv_eq] at hv_suff hv_pref
    have hlast_a : v_last = a := by
      rcases hv_suff with ⟨l, hl⟩
      rw [← append_assoc] at hl
      have hgl := congrArg List.getLast? hl
      simp only [getLast?_append_of_ne_nil _ (cons_ne_nil _ _), getLast?_singleton] at hgl
      exact Option.some.inj hgl
    have hlast_na : v_last = !a := by
      rcases hv_pref with ⟨r, hr⟩
      have hmem : v_last ∈ [!a, !a] := hr ▸ mem_append_left r (by simp)
      simpa using hmem
    exact (Bool.not_eq_self a).mp (hlast_na.symm.trans hlast_a)
  rcases eq_append_singleton_of_ne_nil hu3_ne with ⟨u₄, f, rfl⟩
  have hf_eq : f = !a := by
    rcases bool_eq_or_eq_not a f with hfa | hfa
    · exact absurd (isProperBifix_iff.mpr ⟨cons_ne_nil _ _, by rw [hu_ab]; simp,
        ⟨u₄ ++ [f, !a], by rw [hu_ab, hfa]; simp only [cons_append, nil_append, append_assoc]⟩,
        ⟨[a, !a] ++ u₄, by rw [hu_ab, hfa]; simp only [cons_append, nil_append, append_assoc]⟩⟩)
        (hu_bf [a, !a])
    · exact hfa
  subst f
  have hu4_ne : u₄ ≠ [] := by
    rintro rfl
    exact not_isOverlapFree_triple_self (!a) (hw.of_infix
      ⟨x' ++ [a, a], u ++ y, by rw [hu_ab]; simp only [nil_append, cons_append, append_assoc]⟩)
  rcases eq_append_singleton_of_ne_nil hu4_ne with ⟨u₅, g, rfl⟩
  have hg_eq : g = a := by
    rcases bool_eq_or_eq_not a g with hga | hga
    · exact hga
    · exfalso
      exact not_isOverlapFree_triple_self (!a) (hw.of_infix ⟨x' ++ [a, a, !a] ++ u₅, u ++ y,
        by rw [hu_ab, hga]; simp only [cons_append, nil_append, append_assoc]⟩)
  subst g
  have hu_mid : u = [a, !a] ++ u₅ ++ [a, !a, !a] := by
    rw [hu_ab]; simp only [cons_append, nil_append, append_assoc]
  have hy_nil : y = [] := by
    by_contra hy_ne
    rcases exists_cons_of_ne_nil hy_ne with ⟨h, y', hy'⟩
    rcases bool_eq_or_eq_not a h with hha | hha
    · exact isOverlapFree_iff.mp hw [a] ([!a] ++ u₅ ++ [a, !a, !a]) (cons_ne_nil _ _)
        ⟨x' ++ [a], y', by rw [hy', hha, hu_mid]; simp only [cons_append, nil_append, append_assoc]⟩
    · exact not_isOverlapFree_triple_self (!a) (hw.of_infix
        ⟨x' ++ [a] ++ u ++ ([a, !a] ++ u₅ ++ [a]), y',
          by rw [hy', hha, hu_mid]; simp only [cons_append, nil_append, append_assoc]⟩)
  subst y
  have hu5_ne : u₅ ≠ [] := by
    rintro rfl
    exact isOverlapFree_iff.mp hw [!a] [a] (cons_ne_nil _ _) ⟨x' ++ [a, a, !a, a, !a], [!a],
      by rw [hu_mid]; simp only [nil_append, cons_append, append_assoc]⟩
  rcases exists_cons_of_ne_nil hu5_ne with ⟨c, u₆, rfl⟩
  have hc_eq : c = a := by
    rcases bool_eq_or_eq_not a c with hca | hca
    · exact hca
    · exact absurd (isProperBifix_iff.mpr ⟨cons_ne_nil _ _, by rw [hu_mid]; simp,
        ⟨u₆ ++ [a, !a, !a], by rw [hu_mid, hca]; simp only [cons_append, nil_append]⟩,
        ⟨[a, !a, !a] ++ u₆, by rw [hu_mid, hca]; simp only [cons_append, nil_append]⟩⟩)
        (hu_bf [a, !a, !a])
  subst c
  have hu_case : u = [a, !a, a, a, !a, !a] ∨
      ∃ z : List Bool, u = [a, !a, a, a, !a] ++ z ++ [a, !a, !a] := by
    rcases u₆ with _ | ⟨d, u₇⟩
    · left; rw [hu_mid]; simp only [cons_append, nil_append]
    · rcases bool_eq_or_eq_not a d with hda | hda
      · rcases u₇ with _ | ⟨e, z⟩
        · exfalso
          exact not_isOverlapFree_triple_self a (hw.of_infix ⟨x' ++ [a, a, !a], [!a, !a] ++ u,
            by rw [hu_mid, hda]; simp only [cons_append, nil_append, append_assoc]⟩)
        · rcases bool_eq_or_eq_not a e with hea | hea
          · exfalso
            exact not_isOverlapFree_triple_self a
              (hw.of_infix ⟨x' ++ [a, a, !a], z ++ [a, !a, !a] ++ u,
                by rw [hu_mid, hda, hea]; simp only [cons_append, nil_append, append_assoc]⟩)
          · right; exact ⟨z, by rw [hu_mid, hda, hea]; simp only [cons_append, nil_append]⟩
      · exact absurd ⟨x' ++ [a] ++ ([a, !a, a, !a] ++ u₇ ++ [a, !a]), u₇ ++ [a, !a, !a],
          by rw [hu_mid, hda]; simp only [cons_append, nil_append, append_assoc]⟩
          (isOverlapFree_iff.mp hw [!a] [a] (cons_ne_nil _ _))
  have hx'_nil : x' = [] := by
    by_contra hx'_ne
    rcases eq_append_singleton_of_ne_nil hx'_ne with ⟨x'', k, rfl⟩
    have hps : IsPrefixSpecial [a, a, !a, a, a, !a] := isPrefixSpecial_bool_pair a
    have hinf_k : k :: [a, a, !a, a, a, !a] <:+: (x'' ++ [k] ++ [a]) ++ u ++ u ++ [] := by
      rcases hu_case with hu0 | ⟨z, huz⟩
      · exact ⟨x'', [!a] ++ u,
          by rw [hu0]; simp only [cons_append, nil_append, append_assoc, append_nil]⟩
      · exact ⟨x'', z ++ [a, !a, !a] ++ u,
          by rw [huz]; simp only [cons_append, nil_append, append_assoc, append_nil]⟩
    exact not_isOverlapFree_cons_of_isPrefixSpecial hps k (hw.of_infix hinf_k)
  subst x'
  refine ⟨a, hu_case, by simp, ?_⟩
  simpa [Nat.add_comm] using hp_eq

/-- If `w` is overlap-free, `u` is an unbordered square at `p`, `v` is a square at `p + 1` with
`v.length ≤ u.length`, and `u ++ u` is not a prefix of `w`, then `u ++ u` is a suffix of `w`. -/
theorem claim1_consec_square_suffix {w u v : List Bool} {p : ℕ}
    (hw : IsOverlapFree w) (hu_bf : IsBifixFree u) (hu_sq : IsSquareAt u p w)
    (hv_sq : IsSquareAt v (p + 1) w) (huv : v.length ≤ u.length)
    (hnot : ¬ (u ++ u) <+: w) : (u ++ u) <:+ w := by
  rcases isSquareAt_iff.mp hu_sq with ⟨_, x, y, hp_eq, hw_eq⟩
  have hx_ne : x ≠ [] := by
    rintro rfl
    exact hnot ⟨y, by simpa [append_assoc] using hw_eq.symm⟩
  obtain ⟨a, _, hw_form, _⟩ :=
    consec_square_eq_of_decomp hw hu_bf hv_sq huv hx_ne hp_eq.symm hw_eq
  exact ⟨[a], by simpa [append_assoc] using hw_form.symm⟩

/-- If `w` is overlap-free, `u` is an unbordered square at `p`, `v` is a square at `p + 1` with
`v.length ≤ u.length`, and `u ++ u` is not a prefix of `w`, then `w = [a] ++ u ++ u` where `u`
is `[a, !a, a, a, !a, !a]` or `[a, !a, a, a, !a] ++ z ++ [a, !a, !a]`. -/
theorem claim2_consec_square_eq {w u v : List Bool} {p : ℕ}
    (hw : IsOverlapFree w) (hu_bf : IsBifixFree u) (hu_sq : IsSquareAt u p w)
    (hv_sq : IsSquareAt v (p + 1) w) (huv : v.length ≤ u.length)
    (hnot : ¬ (u ++ u) <+: w) :
    ∃ a : Bool,
      (u = [a, !a, a, a, !a, !a] ∨
        ∃ z : List Bool, u = [a, !a, a, a, !a] ++ z ++ [a, !a, !a]) ∧
      w = [a] ++ u ++ u := by
  rcases isSquareAt_iff.mp hu_sq with ⟨_, x, y, hp_eq, hw_eq⟩
  have hx_ne : x ≠ [] := by
    rintro rfl
    exact hnot ⟨y, by simpa [append_assoc] using hw_eq.symm⟩
  obtain ⟨a, hu_form, hw_form, _⟩ :=
    consec_square_eq_of_decomp hw hu_bf hv_sq huv hx_ne hp_eq.symm hw_eq
  exact ⟨a, hu_form, hw_form⟩

/-- If `w` is overlap-free, `u` is a square at `p`, `v` is an unbordered square at `p + 1` with
`u.length < v.length`, and `v ++ v` is not a suffix of `w`, then `w = v ++ v ++ [a]` where `v` is
`[!a, !a, a, a, !a, a]` or `[!a, !a, a] ++ z ++ [!a, a, a, !a, a]`. -/
theorem caseB_consec_square_eq {w u v : List Bool} {p : ℕ}
    (hw : IsOverlapFree w) (hu_sq : IsSquareAt u p w)
    (hv_bf : IsBifixFree v) (hv_sq : IsSquareAt v (p + 1) w)
    (huv : u.length < v.length) (hnot : ¬ (v ++ v) <:+ w) :
    ∃ a : Bool,
      (v = [!a, !a, a, a, !a, a] ∨
        ∃ z : List Bool, v = [!a, !a, a] ++ z ++ [!a, a, a, !a, a]) ∧
      w = v ++ v ++ [a] := by
  have hv_rev_sq : IsSquareAt v.reverse (w.length - (p + 1)) w.reverse :=
    isSquareAt_reverse_iff.mpr hv_sq
  have hu_rev_sq : IsSquareAt u.reverse (w.length - (p + 1) + 1) w.reverse := by
    have hlt : p + 1 < w.length := hv_sq.pos_lt_length
    have hsub : w.length - (p + 1) + 1 = w.length - p := by omega
    rw [hsub]
    exact isSquareAt_reverse_iff.mpr hu_sq
  have hnot_rev : ¬ (v.reverse ++ v.reverse) <+: w.reverse := by
    intro hpref
    exact hnot (reverse_prefix.mp (by simpa only [reverse_append, reverse_reverse] using hpref))
  rcases isSquareAt_iff.mp hv_rev_sq with ⟨_, x', y', hp'_eq, hw'_eq⟩
  have hx'_ne : x' ≠ [] := by
    rintro rfl
    exact hnot_rev ⟨y', by simpa [append_assoc] using hw'_eq.symm⟩
  obtain ⟨a, hv_form, hw_rev_eq, _⟩ :=
    consec_square_eq_of_decomp hw.reverse (isBifixFree_reverse hv_bf) hu_rev_sq
      (by simp only [length_reverse]; omega) hx'_ne hp'_eq.symm hw'_eq
  refine ⟨a, ?_, ?_⟩
  · rcases hv_form with h1 | ⟨z, hz⟩
    · left
      have := congrArg List.reverse h1
      simpa only [reverse_reverse, reverse_cons, reverse_nil, nil_append,
        append_assoc, cons_append] using this
    · right
      refine ⟨z.reverse, ?_⟩
      have := congrArg List.reverse hz
      simpa only [reverse_reverse, reverse_append, reverse_cons, reverse_nil,
        nil_append, append_assoc, cons_append] using this
  · have := congrArg List.reverse hw_rev_eq
    simpa only [reverse_reverse, reverse_append, reverse_cons, reverse_nil,
      nil_append, append_assoc] using this

/-! ### Upper bound on consecutive pairs of square centres (`Overlap2021.tex:260–369`) -/

private lemma prefix_square_eq_or_append_singleton {w u y : List Bool}
    (hw : IsOverlapFree w) (hu_bf : IsBifixFree u) (hu4 : 4 ≤ u.length)
    (hw_eq : w = u ++ u ++ y) :
    w = u ++ u ∨
      ∃ b : Bool, w = u ++ u ++ [b] ∧ 6 ≤ u.length ∧ IsSuffixSpecial (w.drop (w.length - 6)) := by
  subst hw_eq
  rcases y with _ | ⟨d, y'⟩
  · left; simp
  · right
    have hu_ne : u ≠ [] := by rintro rfl; simp at hu4
    rcases exists_cons_of_ne_nil hu_ne with ⟨a, u₁, hu1_eq⟩
    have hu1_ne : u₁ ≠ [] := by intro h; rw [hu1_eq, h] at hu4; simp at hu4
    rcases eq_append_singleton_of_ne_nil hu1_ne with ⟨u₂, b, hu2_eq⟩
    have hu2_len : 2 ≤ u₂.length := by rw [hu1_eq, hu2_eq] at hu4; simp at hu4; omega
    have hb_ne : b ≠ a := by
      intro hba
      refine hu_bf [a] (isProperBifix_iff.mpr
        ⟨cons_ne_nil a [], by rw [hu1_eq, hu2_eq]; simp, ?_, ?_⟩)
      · exact ⟨u₂ ++ [b], by rw [hu1_eq, hu2_eq]; simp⟩
      · exact ⟨a :: u₂, by rw [hu1_eq, hu2_eq, hba]; simp⟩
    have hb_eq : b = !a := by cases a <;> cases b <;> simp_all
    subst b
    have hu_ab : u = [a] ++ u₂ ++ [!a] := by
      rw [hu1_eq, hu2_eq]; simp only [cons_append, nil_append]
    have hd_eq : d = !a := by
      rcases bool_eq_or_eq_not a d with hda | hda
      · exact absurd ⟨[], y', by rw [hda, hu_ab]; simp only [nil_append, append_assoc, cons_append]⟩
          (isOverlapFree_iff.mp hw [a] (u₂ ++ [!a]) (cons_ne_nil _ _))
      · exact hda
    subst d
    have hu2_ne : u₂ ≠ [] := by intro h; rw [h] at hu2_len; simp at hu2_len
    rcases eq_append_singleton_of_ne_nil hu2_ne with ⟨u₃, e, rfl⟩
    have he_eq : e = a := by
      rcases bool_eq_or_eq_not a e with hea | hea
      · exact hea
      · exact absurd (hw.of_infix ⟨u ++ ([a] ++ u₃), y',
          by rw [hu_ab, hea]; simp only [append_assoc, cons_append, nil_append]⟩)
          (not_isOverlapFree_triple_self (!a))
    subst e
    have hu3_ne : u₃ ≠ [] := by intro h; rw [h] at hu2_len; simp at hu2_len
    rcases exists_cons_of_ne_nil hu3_ne with ⟨f, u₄, rfl⟩
    have hf_eq : f = a := by
      rcases bool_eq_or_eq_not a f with hfa | hfa
      · exact hfa
      · exact absurd (isProperBifix_iff.mpr ⟨cons_ne_nil _ _, by rw [hu_ab]; simp,
          ⟨u₄ ++ [a, !a], by rw [hu_ab, hfa]; simp only [cons_append, nil_append, append_assoc]⟩,
          ⟨[a, !a] ++ u₄, by rw [hu_ab, hfa]; simp only [cons_append, nil_append, append_assoc]⟩⟩)
          (hu_bf [a, !a])
    subst f
    have hu4_ne : u₄ ≠ [] := by
      rintro rfl
      exact not_isOverlapFree_triple_self a (hw.of_infix
        ⟨[], [!a] ++ u ++ (!a) :: y', by rw [hu_ab]; simp only [nil_append, cons_append]⟩)
    rcases exists_cons_of_ne_nil hu4_ne with ⟨c, u₅, rfl⟩
    have hc_eq : c = !a := by
      rcases bool_eq_or_eq_not a c with hca | hca
      · exact absurd (hw.of_infix ⟨[], u₅ ++ [a, !a] ++ u ++ (!a) :: y',
          by rw [hu_ab, hca]; simp only [nil_append, cons_append, append_assoc]⟩)
          (not_isOverlapFree_triple_self a)
      · exact hca
    subst c
    have hu_aaba : u = [a, a, !a] ++ u₅ ++ [a, !a] := by
      rw [hu_ab]; simp only [cons_append, nil_append, append_assoc]
    have hu5_ne : u₅ ≠ [] := by
      rintro rfl
      exact isOverlapFree_iff.mp hw [a] [!a] (cons_ne_nil _ _)
        ⟨[a], [a, !a, a, !a] ++ (!a) :: y', by rw [hu_aaba]; simp only [nil_append, cons_append]⟩
    rcases eq_append_singleton_of_ne_nil hu5_ne with ⟨u₆, g, rfl⟩
    have hg_eq : g = !a := by
      rcases bool_eq_or_eq_not a g with hga | hga
      · exact absurd (isProperBifix_iff.mpr ⟨cons_ne_nil _ _, by rw [hu_aaba]; simp,
          ⟨u₆ ++ [g, a, !a],
            by rw [hu_aaba, hga]; simp only [cons_append, nil_append, append_assoc]⟩,
          ⟨[a, a, !a] ++ u₆,
            by rw [hu_aaba, hga]; simp only [cons_append, nil_append, append_assoc]⟩⟩)
          (hu_bf [a, a, !a])
      · exact hga
    subst g
    have hu_mid : u = [a, a, !a] ++ u₆ ++ [!a, a, !a] := by
      rw [hu_aaba]; simp only [cons_append, nil_append, append_assoc]
    have hsuff_spec : ∃ pref : List Bool, u ++ [!a] = pref ++ [a, !a, !a, a, !a, !a] := by
      rcases eq_or_ne u₆ [] with rfl | hu6_ne
      · exact ⟨[a], by rw [hu_mid]; simp only [nil_append, cons_append]⟩
      · rcases eq_append_singleton_of_ne_nil hu6_ne with ⟨u₇, h, rfl⟩
        have hh_eq : h = !a := by
          rcases bool_eq_or_eq_not a h with hha | hha
          · exact absurd ⟨[a, a, !a] ++ u₇, [a, !a] ++ (u₇ ++ [a, !a, a, !a]) ++ (!a) :: y',
              by rw [hu_mid, hha]; simp only [cons_append, nil_append, append_assoc]⟩
              (isOverlapFree_iff.mp hw [a] [!a] (cons_ne_nil _ _))
          · exact hha
        subst h
        have hu7_ne : u₇ ≠ [] := by
          rintro rfl
          exact not_isOverlapFree_triple_self (!a) (hw.of_infix ⟨[a, a], [a, !a] ++ u ++ (!a) :: y',
            by rw [hu_mid]; simp only [nil_append, cons_append]⟩)
        rcases eq_append_singleton_of_ne_nil hu7_ne with ⟨u₈, k, rfl⟩
        have hk_eq : k = a := by
          rcases bool_eq_or_eq_not a k with hka | hka
          · exact hka
          · exact absurd (hw.of_infix ⟨[a, a, !a] ++ u₈, [a, !a] ++ u ++ (!a) :: y',
              by rw [hu_mid, hka]; simp only [cons_append, nil_append, append_assoc]⟩)
              (not_isOverlapFree_triple_self (!a))
        subst k
        exact ⟨[a, a, !a] ++ u₈, by rw [hu_mid]; simp only [cons_append, nil_append, append_assoc]⟩
    rcases hsuff_spec with ⟨pref, hpref⟩
    have hss : IsSuffixSpecial [a, !a, !a, a, !a, !a] := isSuffixSpecial_bool_pair a
    have hy'_nil : y' = [] := by
      by_contra hy'_ne
      have hinf : ([a, !a, !a, a, !a, !a] ++ y') <:+: u ++ u ++ (!a) :: y' := by
        refine ⟨u ++ pref, [], ?_⟩
        have h1 : u ++ pref ++ [a, !a, !a, a, !a, !a] = u ++ (u ++ [!a]) := by
          rw [append_assoc, ← hpref]
        rw [append_assoc, append_nil]
        calc u ++ pref ++ ([a, !a, !a, a, !a, !a] ++ y')
            = (u ++ pref ++ [a, !a, !a, a, !a, !a]) ++ y' := by simp only [append_assoc]
          _ = (u ++ (u ++ [!a])) ++ y' := by rw [h1]
          _ = u ++ u ++ (!a) :: y' := by simp only [append_assoc, singleton_append]
      exact not_isSuffixSpecial_of_append_ne_nil_infix hw hy'_ne hinf hss
    subst hy'_nil
    refine ⟨!a, by simp, by rw [hu_mid]; simp, ?_⟩
    have hfull : u ++ u ++ [!a] = (u ++ pref) ++ [a, !a, !a, a, !a, !a] := by
      rw [append_assoc, hpref, ← append_assoc]
    rw [hfull]
    have hlen6 : [a, !a, !a, a, !a, !a].length = 6 := rfl
    rw [length_append, hlen6, Nat.add_sub_cancel, drop_left]
    exact hss

private lemma consec_reverse_iff {w : List Bool} {p : ℕ} (hp : p + 1 < w.length) :
    (IsSquareCentre p w ∧ IsSquareCentre (p + 1) w) ↔
      (IsSquareCentre (w.length - (p + 1)) w.reverse ∧
        IsSquareCentre (w.length - (p + 1) + 1) w.reverse) := by
  have hsub : w.length - (p + 1) + 1 = w.length - p := by omega
  rw [hsub, isSquareCentre_sub_reverse_iff, isSquareCentre_sub_reverse_iff, and_comm]

private lemma not_consec_one {w : List Bool} (hw : IsOverlapFree w) :
    ¬ (IsSquareCentre 1 w ∧ IsSquareCentre 2 w) := by
  rintro ⟨h1, h2⟩
  rcases isSquareCentre_iff_exists_offset.mp h1 with ⟨k1, hk1_lo, hk1_hi, hk1_end, hk1⟩
  have hk1_eq : k1 = 1 := by omega
  subst hk1_eq
  have hw01 : w[0]'(by omega) = w[1]'(by omega) := by
    simpa using hk1 0 (by omega) (by omega) (by omega)
  rcases isSquareCentre_iff_exists_offset.mp h2 with ⟨k2, hk2_lo, hk2_hi, hk2_end, hk2⟩
  have hw02 : w[0]'(by omega) = w[2]'(by omega) := by
    rcases (by omega : k2 = 1 ∨ k2 = 2) with rfl | rfl
    · have hw12 : w[1]'(by omega) = w[2]'(by omega) := by
        simpa using hk2 0 (by omega) (by omega) (by omega)
      exact hw01.trans hw12
    · simpa using hk2 0 (by omega) (by omega) (by omega)
  have hslice : (w.take 3).drop 0 = [w[0]'(by omega), w[0]'(by omega), w[0]'(by omega)] := by
    rw [slice_take_drop_eq_three (by omega)]
    simp only [Nat.zero_add, ← hw01, ← hw02]
  have hinf : [w[0]'(by omega), w[0]'(by omega), w[0]'(by omega)] <:+: w := by
    rw [← hslice, drop_zero]; exact (take_prefix 3 w).isInfix
  exact not_isOverlapFree_triple_self _ (hw.of_infix hinf)

private lemma not_consec_two_of_seven_le {w : List Bool} (hw : IsOverlapFree w)
    (hw7 : 7 ≤ w.length) : ¬ (IsSquareCentre 2 w ∧ IsSquareCentre 3 w) := by
  rintro ⟨h2, h3⟩
  obtain ⟨u, ⟨hu_bf, hu_sq⟩, _⟩ := existsUnique_isBifixFree_isSquareAt h2
  obtain ⟨v, ⟨hv_bf, hv_sq⟩, _⟩ := existsUnique_isBifixFree_isSquareAt h3
  have hu_pos := hu_sq.length_pos
  have hu_le : u.length ≤ 2 := hu_sq.length_le_pos
  have hv_pos := hv_sq.length_pos
  have hv_le : v.length ≤ 3 := hv_sq.length_le_pos
  by_cases huv : v.length ≤ u.length
  · have hu3 := three_le_length_of_consec_squares hw hu_bf hu_sq hv_sq huv
    omega
  · rcases (by omega : v.length = 2 ∨ v.length = 3) with hv2 | hv3
    · have hu1 : u.length = 1 := by omega
      rcases isSquareAt_iff_forall_getElem.mp hu_sq with ⟨_, _, _, hu_get⟩
      rcases isSquareAt_iff_forall_getElem.mp hv_sq with ⟨_, _, _, hv_get⟩
      have hu0 := hu_get 0 (by omega) (by omega) (by omega)
      have hv0 := hv_get 0 (by omega) (by omega) (by omega)
      have hv1 := hv_get 1 (by omega) (by omega) (by omega)
      have hw12 : w[1]'(by omega) = w[2]'(by omega) := by
        have ha : w[1]'(by omega) = u[0]'(by omega) := by
          simpa only [hu1, show 2 - 1 + 0 = 1 by rfl] using hu0.1
        have hb : w[2]'(by omega) = u[0]'(by omega) := by
          simpa only [Nat.add_zero] using hu0.2
        exact ha.trans hb.symm
      have hv01 : v[0]'(by omega) = v[1]'(by omega) := by
        have ha : w[1]'(by omega) = v[0]'(by omega) := by
          simpa only [hv2, show 3 - 2 + 0 = 1 by rfl] using hv0.1
        have hb : w[2]'(by omega) = v[1]'(by omega) := by
          simpa only [hv2, show 3 - 2 + 1 = 2 by rfl] using hv1.1
        exact ha.symm.trans (hw12.trans hb)
      have hv_eq : v = [v[0]'(by omega), v[1]'(by omega)] := by
        refine ext_getElem (by omega) fun j hj _ ↦ ?_
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
      rw [hv_eq] at hv_bf
      exact ne_of_isBifixFree_pair hv_bf hv01
    · rcases prefix_square_of_isSquareAt_eq (by omega) hv_sq with ⟨y, rfl⟩
      have hy_ne : y ≠ [] := by
        intro hy; rw [hy, append_nil, length_append, hv3] at hw7; omega
      rcases exists_cons_of_ne_nil hy_ne with ⟨c, y', rfl⟩
      have h7_pref : (v ++ v ++ [c]) <+: (v ++ v ++ c :: y') :=
        ⟨y', by simp only [append_assoc, singleton_append]⟩
      have hps : IsPrefixSpecial (v ++ v) :=
        isPrefixSpecial_double_of_bifix_three hv3 hv_bf (hw.of_prefix h7_pref)
      have hu_take6 : IsSquareAt u 2 ((v ++ v ++ c :: y').take 6) :=
        isSquareAt_take hu_sq (by omega)
      have htake6 : (v ++ v ++ c :: y').take 6 = v ++ v := by
        have hlen6 : (v ++ v).length = 6 := by simp [length_append, hv3]
        rw [← hlen6, take_left]
      rw [htake6] at hu_take6
      have hmem : 2 ∈ (v ++ v).squareCentres :=
        mem_squareCentres.mpr (isSquareCentre_iff.mpr ⟨u, hu_take6⟩)
      rw [hps.squareCentres_eq] at hmem
      simp at hmem

private lemma not_isSquareAt_three_of_len4 {v u : List Bool} {c : Bool}
    (hv4 : v.length = 4) (hv_bf : IsBifixFree v) (hof : IsOverlapFree (v ++ v ++ [c])) :
    ¬ IsSquareAt u 3 (v ++ v ++ [c]) := by
  have hv_eq : v = [v[0]'(by omega), v[1]'(by omega),
      v[2]'(by omega), v[3]'(by omega)] := by
    refine ext_getElem (by omega) fun j hj _ ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [hv_eq] at hv_bf hof ⊢
  intro hu
  exact len4_double_not_isSquareCentre_three _ _ _ _ c hv_bf hof
    (isSquareCentre_iff.mpr ⟨u, hu⟩)

private lemma not_isSquareAt_five_of_len4 {u v : List Bool} {c : Bool}
    (hu4 : u.length = 4) (hu_bf : IsBifixFree u) (hof : IsOverlapFree (u ++ u ++ [c])) :
    ¬ IsSquareAt v 5 (u ++ u ++ [c]) := by
  have hu_eq : u = [u[0]'(by omega), u[1]'(by omega),
      u[2]'(by omega), u[3]'(by omega)] := by
    refine ext_getElem (by omega) fun j hj _ ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [hu_eq] at hu_bf hof ⊢
  intro hv
  exact len4_prefix_not_isSquareCentre _ _ _ _ c hu_bf hof
    (isSquareCentre_iff.mpr ⟨v, hv⟩)

private lemma not_isSquareAt_four_of_len5 {v u : List Bool}
    (hv5 : v.length = 5) (hv_bf : IsBifixFree v) (hof : IsOverlapFree (v ++ v)) :
    ¬ IsSquareAt u 4 (v ++ v) := by
  have hv_eq : v = [v[0]'(by omega), v[1]'(by omega), v[2]'(by omega),
      v[3]'(by omega), v[4]'(by omega)] := by
    refine ext_getElem (by omega) fun j hj _ ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hv_eq] at hv_bf hof ⊢
  intro hu
  exact len5_double_not_isSquareCentre _ _ _ _ _ hv_bf hof
    (isSquareCentre_iff.mpr ⟨u, hu⟩)

private lemma six_le_length_of_lt_consec {w u v : List Bool} {q : ℕ}
    (hw : IsOverlapFree w) (hv_bf : IsBifixFree v) (hu_sq : IsSquareAt u q w)
    (hv_sq : IsSquareAt v (q + 1) w) (huv : u.length < v.length)
    (hqv : v.length < w.length - (q + 1)) : 6 ≤ v.length := by
  have hv_rev_sq : IsSquareAt v.reverse (w.length - (q + 1)) w.reverse :=
    isSquareAt_reverse_iff.mpr hv_sq
  have hu_rev_sq : IsSquareAt u.reverse (w.length - (q + 1) + 1) w.reverse := by
    have hlt := hv_sq.pos_lt_length
    rw [show w.length - (q + 1) + 1 = w.length - q by omega]
    exact isSquareAt_reverse_iff.mpr hu_sq
  rcases isSquareAt_iff.mp hv_rev_sq with ⟨_, x', y', hp'_eq, hw'_eq⟩
  have hx'_ne : x' ≠ [] := by
    rintro rfl
    simp only [nil_append, length_reverse] at hp'_eq
    omega
  obtain ⟨a, hv_form, _, _⟩ := consec_square_eq_of_decomp hw.reverse
    (isBifixFree_reverse hv_bf) hu_rev_sq (by simp only [length_reverse]; omega)
    hx'_ne hp'_eq.symm hw'_eq
  have hv6 := six_le_length_of_consec_form hv_form
  rwa [length_reverse] at hv6

private lemma prefix_consec_eq_three {w : List Bool} (hw : IsOverlapFree w) (hw10 : 10 ≤ w.length)
    {q : ℕ} (hq : q ∈ Finset.Ico 1 5) (hc : IsSquareCentre q w ∧ IsSquareCentre (q + 1) w) :
    q = 3 ∧ IsPrefixSpecial (w.take 6) := by
  rcases (by rw [Finset.mem_Ico] at hq; omega : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with
    rfl | rfl | rfl | rfl
  · exact absurd hc (not_consec_one hw)
  · exact absurd hc (not_consec_two_of_seven_le hw (by omega))
  · refine ⟨rfl, ?_⟩
    obtain ⟨u, ⟨hu_bf, hu_sq⟩, _⟩ := existsUnique_isBifixFree_isSquareAt hc.1
    obtain ⟨v, ⟨hv_bf, hv_sq⟩, _⟩ := existsUnique_isBifixFree_isSquareAt hc.2
    have hu_le : u.length ≤ 3 := hu_sq.length_le_pos
    have hv_le : v.length ≤ 4 := hv_sq.length_le_pos
    by_cases huv : v.length ≤ u.length
    · have hu3 : u.length = 3 := by
        have := three_le_length_of_consec_squares hw hu_bf hu_sq hv_sq huv; omega
      rcases prefix_square_of_isSquareAt_eq hu3.symm hu_sq with ⟨y, rfl⟩
      have hy_ne : y ≠ [] := by intro hy; rw [hy, append_nil, length_append, hu3] at hw10; omega
      rcases exists_cons_of_ne_nil hy_ne with ⟨c, y', rfl⟩
      have hps : IsPrefixSpecial (u ++ u) :=
        isPrefixSpecial_double_of_bifix_three (c := c) hu3 hu_bf
          (hw.of_prefix ⟨y', by simp only [append_assoc, singleton_append]⟩)
      have htake6 : (u ++ u ++ c :: y').take 6 = u ++ u := by
        have hlen6 : (u ++ u).length = 6 := by simp [length_append, hu3]
        rw [← hlen6, take_left]
      rwa [htake6]
    · exfalso
      by_cases hv4 : v.length = 4
      · rcases prefix_square_of_isSquareAt_eq hv4.symm hv_sq with ⟨y, rfl⟩
        have hy_ne : y ≠ [] := by intro hy; rw [hy, append_nil, length_append, hv4] at hw10; omega
        rcases exists_cons_of_ne_nil hy_ne with ⟨c, y', rfl⟩
        have htake9 : (v ++ v ++ c :: y').take 9 = v ++ v ++ [c] := by
          have hlen9 : (v ++ v ++ [c]).length = 9 := by simp [length_append, hv4]
          rw [show v ++ v ++ c :: y' = (v ++ v ++ [c]) ++ y' from by simp [append_assoc],
            ← hlen9, take_left]
        exact not_isSquareAt_three_of_len4 hv4 hv_bf
          (hw.of_prefix ⟨y', by simp only [append_assoc, singleton_append]⟩)
          (htake9 ▸ isSquareAt_take hu_sq (by omega))
      · have hv6 := six_le_length_of_lt_consec hw hv_bf hu_sq hv_sq (by omega) (by omega)
        omega
  · exfalso
    obtain ⟨u, ⟨hu_bf, hu_sq⟩, _⟩ := existsUnique_isBifixFree_isSquareAt hc.1
    obtain ⟨v, ⟨hv_bf, hv_sq⟩, _⟩ := existsUnique_isBifixFree_isSquareAt hc.2
    have hu_le : u.length ≤ 4 := hu_sq.length_le_pos
    have hv_le : v.length ≤ 5 := hv_sq.length_le_pos
    by_cases huv : v.length ≤ u.length
    · have hu3 := three_le_length_of_consec_squares hw hu_bf hu_sq hv_sq huv
      by_cases hu4 : u.length = 4
      · rcases prefix_square_of_isSquareAt_eq hu4.symm hu_sq with ⟨y, rfl⟩
        have hy_ne : y ≠ [] := by intro hy; rw [hy, append_nil, length_append, hu4] at hw10; omega
        rcases exists_cons_of_ne_nil hy_ne with ⟨c, y', rfl⟩
        have htake9 : (u ++ u ++ c :: y').take 9 = u ++ u ++ [c] := by
          have hlen9 : (u ++ u ++ [c]).length = 9 := by simp [length_append, hu4]
          rw [show u ++ u ++ c :: y' = (u ++ u ++ [c]) ++ y' from by simp [append_assoc],
            ← hlen9, take_left]
        exact not_isSquareAt_five_of_len4 hu4 hu_bf
          (hw.of_prefix ⟨y', by simp only [append_assoc, singleton_append]⟩)
          (htake9 ▸ isSquareAt_take hv_sq (by omega))
      · rcases isSquareAt_iff.mp hu_sq with ⟨_, x, y, hp_eq, hw_eq⟩
        have hx_ne : x ≠ [] := by rintro rfl; simp only [nil_append] at hp_eq; omega
        obtain ⟨a, hu_form, _, _⟩ :=
          consec_square_eq_of_decomp hw hu_bf hv_sq huv hx_ne hp_eq.symm hw_eq
        have hu6 := six_le_length_of_consec_form hu_form
        omega
    · by_cases hv5 : v.length = 5
      · rcases prefix_square_of_isSquareAt_eq hv5.symm hv_sq with ⟨y, rfl⟩
        have htake10 : (v ++ v ++ y).take 10 = v ++ v := by
          have hlen10 : (v ++ v).length = 10 := by simp [length_append, hv5]
          rw [← hlen10, take_left]
        exact not_isSquareAt_four_of_len5 hv5 hv_bf (hw.of_prefix ⟨y, rfl⟩)
          (htake10 ▸ isSquareAt_take hu_sq (by omega))
      · have hv6 := six_le_length_of_lt_consec hw hv_bf hu_sq hv_sq (by omega) (by omega)
        omega

private lemma suffix_consec_eq_len_sub_four {w : List Bool} (hw : IsOverlapFree w)
    (hw10 : 10 ≤ w.length) {q : ℕ} (hq : q ∈ Finset.Ico (w.length - 5) (w.length - 1))
    (hc : IsSquareCentre q w ∧ IsSquareCentre (q + 1) w) :
    q = w.length - 4 ∧ IsSuffixSpecial (w.drop (w.length - 6)) := by
  rw [Finset.mem_Ico] at hq
  have hrev_c := (consec_reverse_iff (by omega)).mp hc
  have hrev_q : w.length - (q + 1) ∈ Finset.Ico 1 5 := by rw [Finset.mem_Ico]; omega
  obtain ⟨hq', hps⟩ := prefix_consec_eq_three hw.reverse (by simpa) hrev_q hrev_c
  rw [isPrefixSpecial_reverse_take_six_iff] at hps
  exact ⟨by omega, hps⟩

private lemma interior_consec_spec_le {w u v : List Bool} {q : ℕ}
    (hw : IsOverlapFree w) (hq_lo : 5 ≤ q)
    (hu_bf : IsBifixFree u) (hu_sq : IsSquareAt u q w) (hv_sq : IsSquareAt v (q + 1) w)
    (huv : v.length ≤ u.length) :
    (Even w.length ∧ ¬ IsPrefixSpecial (w.take 6) ∧
      ¬ IsSuffixSpecial (w.drop (w.length - 6)) ∧ q = w.length / 2) ∨
    (Odd w.length ∧ IsPrefixSpecial (w.take 6) ∧
      ¬ IsSuffixSpecial (w.drop (w.length - 6)) ∧ q = (w.length - 1) / 2 + 1) ∨
    (Odd w.length ∧ IsSuffixSpecial (w.drop (w.length - 6)) ∧
      ¬ IsPrefixSpecial (w.take 6) ∧ q = (w.length - 1) / 2) := by
  rcases isSquareAt_iff.mp hu_sq with ⟨hu_ne, x, y, hp_eq, hw_eq⟩
  by_cases hx : x = []
  · subst hx
    have hq_eq : u.length = q := by simpa using hp_eq
    have hw_pref : w = u ++ u ++ y := by simpa using hw_eq
    rcases prefix_square_eq_or_append_singleton hw hu_bf (by omega) hw_pref with
      hw_eq2 | ⟨b, hw_b, hu6, hss⟩
    · have hu6 : 6 ≤ u.length := by
        by_contra hlt
        have hu5 : u.length = 5 := by omega
        have hv_rev : IsSquareAt v.reverse (w.length - (q + 1)) w.reverse :=
          isSquareAt_reverse_iff.mpr hv_sq
        have hlen_w : w.length = 10 := by rw [hw_eq2, length_append, hu5]
        have hsub : w.length - (q + 1) = 4 := by omega
        rw [hsub, hw_eq2, reverse_append] at hv_rev
        have hof_rev : IsOverlapFree (u.reverse ++ u.reverse) := by
          rw [← reverse_append, ← hw_eq2]; exact hw.reverse
        exact not_isSquareAt_four_of_len5 (by simp [hu5]) (isBifixFree_reverse hu_bf)
          hof_rev hv_rev
      left
      have hlen : w.length = 2 * u.length := by rw [hw_eq2, length_append]; omega
      refine ⟨⟨u.length, by omega⟩, ?_, ?_, by omega⟩
      · exact not_isPrefixSpecial_take_six_of_prefix_double (y := []) hw hu6
          (by rw [hw_eq2, append_nil])
      · exact not_isSuffixSpecial_drop_six_of_suffix_double (pref := []) hw hu6
          (by rw [hw_eq2]; rfl)
    · right; right
      have hlen : w.length = 2 * u.length + 1 := by rw [hw_b, length_append]; simp; omega
      refine ⟨⟨u.length, by omega⟩, hss, ?_, by omega⟩
      exact not_isPrefixSpecial_take_six_of_prefix_double hw hu6 hw_b
  · obtain ⟨a, hu_form, hw_form, hq_eq⟩ :=
      consec_square_eq_of_decomp hw hu_bf hv_sq huv hx hp_eq.symm hw_eq
    have hu6 := six_le_length_of_consec_form hu_form
    right; left
    have hlen : w.length = 2 * u.length + 1 := by rw [hw_form, length_append]; simp; omega
    have hps : IsPrefixSpecial (w.take 6) := by
      have htake : ([a] ++ u ++ u).take 6 = [a, a, !a, a, a, !a] := by
        rcases hu_form with rfl | ⟨z, rfl⟩
        · rfl
        · simp only [cons_append, nil_append, append_assoc]
          rfl
      rw [hw_form, htake]
      exact isPrefixSpecial_bool_pair a
    refine ⟨⟨u.length, by omega⟩, hps, ?_, by omega⟩
    exact not_isSuffixSpecial_drop_six_of_suffix_double hw hu6 hw_form

private lemma interior_consec_spec {w : List Bool} (hw : IsOverlapFree w)
    {q : ℕ} (hq : q ∈ Finset.Ico 5 (w.length - 5))
    (hc : IsSquareCentre q w ∧ IsSquareCentre (q + 1) w) :
    (Even w.length ∧ ¬ IsPrefixSpecial (w.take 6) ∧
      ¬ IsSuffixSpecial (w.drop (w.length - 6)) ∧
      (q = w.length / 2 - 1 ∨ q = w.length / 2)) ∨
    (Odd w.length ∧ IsPrefixSpecial (w.take 6) ∧
      ¬ IsSuffixSpecial (w.drop (w.length - 6)) ∧
      (q = (w.length - 1) / 2 ∨ q = (w.length - 1) / 2 + 1)) ∨
    (Odd w.length ∧ IsSuffixSpecial (w.drop (w.length - 6)) ∧
      ¬ IsPrefixSpecial (w.take 6) ∧
      (q = (w.length - 1) / 2 - 1 ∨ q = (w.length - 1) / 2)) := by
  rw [Finset.mem_Ico] at hq
  obtain ⟨u, ⟨hu_bf, hu_sq⟩, _⟩ := existsUnique_isBifixFree_isSquareAt hc.1
  obtain ⟨v, ⟨hv_bf, hv_sq⟩, _⟩ := existsUnique_isBifixFree_isSquareAt hc.2
  by_cases huv : v.length ≤ u.length
  · rcases interior_consec_spec_le hw hq.1 hu_bf hu_sq hv_sq huv with
      ⟨he, hnp, hns, hq0⟩ | ⟨ho, hp, hns, hq0⟩ | ⟨ho, hs, hnp, hq0⟩
    · left; exact ⟨he, hnp, hns, Or.inr hq0⟩
    · right; left; exact ⟨ho, hp, hns, Or.inr hq0⟩
    · right; right; exact ⟨ho, hs, hnp, Or.inr hq0⟩
  · have hv_rev_sq : IsSquareAt v.reverse (w.length - (q + 1)) w.reverse :=
      isSquareAt_reverse_iff.mpr hv_sq
    have hu_rev_sq : IsSquareAt u.reverse (w.length - (q + 1) + 1) w.reverse := by
      rw [show w.length - (q + 1) + 1 = w.length - q by omega]
      exact isSquareAt_reverse_iff.mpr hu_sq
    rcases interior_consec_spec_le hw.reverse (by omega)
        (isBifixFree_reverse hv_bf) hv_rev_sq hu_rev_sq
        (by simp only [length_reverse]; omega) with
      ⟨he, hnp, hns, hq0⟩ | ⟨ho, hp, hns, hq0⟩ | ⟨ho, hs, hnp, hq0⟩
    · rw [isPrefixSpecial_reverse_take_six_iff] at hnp
      rw [isSuffixSpecial_reverse_drop_six_iff] at hns
      rw [length_reverse] at he hq0
      rcases he with ⟨k, hk⟩
      left; exact ⟨⟨k, hk⟩, hns, hnp, Or.inl (by omega)⟩
    · rw [isPrefixSpecial_reverse_take_six_iff] at hp
      rw [isSuffixSpecial_reverse_drop_six_iff] at hns
      rw [length_reverse] at ho hq0
      rcases ho with ⟨k, hk⟩
      right; right; exact ⟨⟨k, hk⟩, hp, hns, Or.inl (by omega)⟩
    · rw [isSuffixSpecial_reverse_drop_six_iff] at hs
      rw [isPrefixSpecial_reverse_take_six_iff] at hnp
      rw [length_reverse] at ho hq0
      rcases ho with ⟨k, hk⟩
      right; left; exact ⟨⟨k, hk⟩, hs, hnp, Or.inl (by omega)⟩

private lemma consecSet_card_le {w : List Bool} (hw : IsOverlapFree w) (hw2 : 2 ≤ w.length) :
    ((Finset.Ico 1 (w.length - 1)).filter
      fun p ↦ IsSquareCentre p w ∧ IsSquareCentre (p + 1) w).card ≤
      if Even w.length then 2 else 3 := by
  let C := (Finset.Ico 1 (w.length - 1)).filter
    fun p ↦ IsSquareCentre p w ∧ IsSquareCentre (p + 1) w
  change C.card ≤ _
  have not_sub2 : ¬ (IsSquareCentre (w.length - 2) w ∧ IsSquareCentre (w.length - 1) w) := by
    intro h
    rw [show w.length - 1 = w.length - 2 + 1 by omega] at h
    have hrev := (consec_reverse_iff (w := w) (p := w.length - 2) (by omega)).mp h
    rw [show w.length - (w.length - 2 + 1) = 1 by omega] at hrev
    exact not_consec_one hw.reverse hrev
  have not_sub3 : 7 ≤ w.length →
      ¬ (IsSquareCentre (w.length - 3) w ∧ IsSquareCentre (w.length - 2) w) := by
    intro hw7 h
    rw [show w.length - 2 = w.length - 3 + 1 by omega] at h
    have hrev := (consec_reverse_iff (w := w) (p := w.length - 3) (by omega)).mp h
    rw [show w.length - (w.length - 3 + 1) = 2 by omega] at hrev
    exact not_consec_two_of_seven_le hw.reverse (by simpa) hrev
  by_cases hw10 : 10 ≤ w.length
  · have hmem : ∀ q ∈ C, (q = 3 ∧ IsPrefixSpecial (w.take 6)) ∨
        (q = w.length - 4 ∧ IsSuffixSpecial (w.drop (w.length - 6))) ∨
        (Even w.length ∧ ¬ IsPrefixSpecial (w.take 6) ∧
          ¬ IsSuffixSpecial (w.drop (w.length - 6)) ∧
          (q = w.length / 2 - 1 ∨ q = w.length / 2)) ∨
        (Odd w.length ∧ IsPrefixSpecial (w.take 6) ∧
          ¬ IsSuffixSpecial (w.drop (w.length - 6)) ∧
          (q = (w.length - 1) / 2 ∨ q = (w.length - 1) / 2 + 1)) ∨
        (Odd w.length ∧ IsSuffixSpecial (w.drop (w.length - 6)) ∧
          ¬ IsPrefixSpecial (w.take 6) ∧
          (q = (w.length - 1) / 2 - 1 ∨ q = (w.length - 1) / 2)) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_mem, hc⟩
      rw [Finset.mem_Ico] at hq_mem
      by_cases hq1 : q < 5
      · exact Or.inl (prefix_consec_eq_three hw hw10 (Finset.mem_Ico.mpr ⟨hq_mem.1, hq1⟩) hc)
      · by_cases hq2 : q < w.length - 5
        · exact Or.inr (Or.inr
            (interior_consec_spec hw (Finset.mem_Ico.mpr ⟨by omega, hq2⟩) hc))
        · exact Or.inr (Or.inl (suffix_consec_eq_len_sub_four hw hw10
            (Finset.mem_Ico.mpr ⟨by omega, hq_mem.2⟩) hc))
    split_ifs with hE
    · by_cases hPS : IsPrefixSpecial (w.take 6) ∨ IsSuffixSpecial (w.drop (w.length - 6))
      · refine (Finset.card_le_card fun q hq ↦ ?_).trans (card_pair_le 3 (w.length - 4))
        rcases hmem q hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, hnp, hns, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩
        · simp
        · simp
        · rcases hPS with hP | hS <;> [exact absurd hP hnp; exact absurd hS hns]
        · exact absurd ho (Nat.not_odd_iff_even.mpr hE)
        · exact absurd ho (Nat.not_odd_iff_even.mpr hE)
      · refine (Finset.card_le_card fun q hq ↦ ?_).trans
          (card_pair_le (w.length / 2 - 1) (w.length / 2))
        rcases hmem q hq with ⟨_, hP⟩ | ⟨_, hS⟩ | ⟨_, _, _, hq_or⟩ | ⟨ho, _⟩ | ⟨ho, _⟩
        · exact absurd (Or.inl hP) hPS
        · exact absurd (Or.inr hS) hPS
        · rcases hq_or with rfl | rfl <;> simp
        · exact absurd ho (Nat.not_odd_iff_even.mpr hE)
        · exact absurd ho (Nat.not_odd_iff_even.mpr hE)
    · by_cases hP : IsPrefixSpecial (w.take 6)
      · by_cases hS : IsSuffixSpecial (w.drop (w.length - 6))
        · refine (Finset.card_le_card fun q hq ↦ ?_).trans
            ((card_pair_le 3 (w.length - 4)).trans (by omega))
          rcases hmem q hq with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨he, _⟩ | ⟨_, _, hns, _⟩ | ⟨_, _, hnp, _⟩
          · simp
          · simp
          · exact absurd he hE
          · exact absurd hS hns
          · exact absurd hP hnp
        · refine (Finset.card_le_card fun q hq ↦ ?_).trans
            (card_triple_le 3 ((w.length - 1) / 2) ((w.length - 1) / 2 + 1))
          rcases hmem q hq with ⟨rfl, _⟩ | ⟨_, hs⟩ | ⟨he, _⟩ | ⟨_, _, _, hq_or⟩ | ⟨_, hs, _⟩
          · simp
          · exact absurd hs hS
          · exact absurd he hE
          · rcases hq_or with rfl | rfl <;> simp
          · exact absurd hs hS
      · by_cases hS : IsSuffixSpecial (w.drop (w.length - 6))
        · refine (Finset.card_le_card fun q hq ↦ ?_).trans
            (card_triple_le ((w.length - 1) / 2 - 1) ((w.length - 1) / 2) (w.length - 4))
          rcases hmem q hq with ⟨_, hp⟩ | ⟨rfl, _⟩ | ⟨he, _⟩ | ⟨_, hp, _⟩ | ⟨_, _, _, hq_or⟩
          · exact absurd hp hP
          · simp
          · exact absurd he hE
          · exact absurd hp hP
          · rcases hq_or with rfl | rfl <;> simp
        · have hsub : C = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro q hq
            rcases hmem q hq with ⟨_, hp⟩ | ⟨_, hs⟩ | ⟨he, _⟩ | ⟨_, hp, _⟩ | ⟨_, hs, _⟩
            · exact hP hp
            · exact hS hs
            · exact hE he
            · exact hP hp
            · exact hS hs
          simp [hsub]
  · have hbounds : ∀ q ∈ C, 2 ≤ q ∧ q + 3 ≤ w.length ∧
        (7 ≤ w.length → 3 ≤ q ∧ q + 4 ≤ w.length) := by
      intro q hq
      simp only [C, Finset.mem_filter, Finset.mem_Ico] at hq
      rcases hq with ⟨hq_mem, hc⟩
      have h2 : 2 ≤ q := by
        by_contra h
        rw [show q = 1 by omega] at hc
        exact not_consec_one hw hc
      have h3 : q + 3 ≤ w.length := by
        by_contra h
        have hq_eq : q = w.length - 2 := by omega
        rw [hq_eq, show w.length - 2 + 1 = w.length - 1 by omega] at hc
        exact not_sub2 hc
      refine ⟨h2, h3, fun hw7 ↦ ⟨?_, ?_⟩⟩
      · by_contra h
        rw [show q = 2 by omega] at hc
        exact not_consec_two_of_seven_le hw hw7 hc
      · by_contra h
        have hq_eq : q = w.length - 3 := by omega
        rw [hq_eq, show w.length - 3 + 1 = w.length - 2 by omega] at hc
        exact not_sub3 hw7 hc
    split_ifs with hE
    · have hsub : C ⊆ {w.length / 2 - 1, w.length / 2} := by
        intro q hq
        obtain ⟨hlo, hhi, h7⟩ := hbounds q hq
        rcases hE with ⟨k, hk⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hw7 : 7 ≤ w.length
        · obtain ⟨_, _⟩ := h7 hw7; omega
        · omega
      exact (Finset.card_le_card hsub).trans (card_pair_le _ _)
    · have hsub : C ⊆ {(w.length - 1) / 2 - 1, (w.length - 1) / 2, (w.length - 1) / 2 + 1} := by
        intro q hq
        obtain ⟨hlo, hhi, h7⟩ := hbounds q hq
        rcases Nat.not_even_iff_odd.mp hE with ⟨k, hk⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hw7 : 7 ≤ w.length
        · obtain ⟨_, _⟩ := h7 hw7; omega
        · omega
      exact (Finset.card_le_card hsub).trans (card_triple_le _ _ _)

/-- For every overlap-free binary word `w` of even length,
`2 * w.squareCentreCount ≤ w.length + 2`. -/
theorem two_mul_squareCentreCount_le_add_two_of_even {w : List Bool}
    (hw : IsOverlapFree w) (heven : Even w.length) :
    2 * w.squareCentreCount ≤ w.length + 2 := by
  by_cases hw2 : 2 ≤ w.length
  · have h1 := two_mul_squareCentreCount_le_add_consec hw2
    have h2 := consecSet_card_le hw hw2
    split_ifs at h2
    omega
  · have hle := squareCentreCount_le_length_sub_one w
    omega

/-- For every overlap-free binary word `w`, `2 * w.squareCentreCount ≤ w.length + 3`. -/
theorem two_mul_squareCentreCount_le_add_three {w : List Bool} (hw : IsOverlapFree w) :
    2 * w.squareCentreCount ≤ w.length + 3 := by
  by_cases hw2 : 2 ≤ w.length
  · have h1 := two_mul_squareCentreCount_le_add_consec hw2
    have h2 := consecSet_card_le hw hw2
    split_ifs at h2 <;> omega
  · have hle := squareCentreCount_le_length_sub_one w
    omega

/-- For every overlap-free binary word `w`, `w.squareCentreCount ≤ (w.length + 1) / 2 + 1`. -/
theorem upper_bound_squareCentreCount {w : List Bool} (hw : IsOverlapFree w) :
    w.squareCentreCount ≤ (w.length + 1) / 2 + 1 := by
  have h := two_mul_squareCentreCount_le_add_three hw
  omega

/-- Every overlap-free binary word satisfying `2 * w.squareCentreCount = w.length + 3` has odd
length. -/
theorem odd_length_of_two_mul_squareCentreCount_eq_add_three {w : List Bool}
    (hw : IsOverlapFree w) (heq : 2 * w.squareCentreCount = w.length + 3) :
    Odd w.length := by
  refine Nat.not_even_iff_odd.mp fun heven ↦ ?_
  have h2 := two_mul_squareCentreCount_le_add_two_of_even hw heven
  omega

/-- Witness `00110011` of even length `8` showing that an overlap-free binary word can attain
`w.squareCentreCount = (w.length + 1) / 2 + 1 = 5`. -/
theorem exists_even_overlapFree_squareCentreCount_eq_ceil_add_one :
    ∃ w : List Bool,
      IsOverlapFree w ∧ Even w.length ∧ w.squareCentreCount = (w.length + 1) / 2 + 1 := by
  refine ⟨[false, false, true, true, false, false, true, true], by decide, by decide, ?_⟩
  rw [squareCentreCount_eq_card_filter_exists_len]
  decide

end Papers.arxiv_2108_04572
