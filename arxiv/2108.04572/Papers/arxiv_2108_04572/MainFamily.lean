module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tero Harju, "A Note on Squares in Binary
   Words", arXiv:2108.04572, https://arxiv.org/abs/2108.04572. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.OverlapSuffix
public import PaperLib.Combinatorics.Words.SquareCentre
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2108_04572.Defs

import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap
import PaperLib.Combinatorics.Words.Bifix
import Papers.arxiv_2108_04572.MinCentres
import Papers.arxiv_2108_04572.UpperBound

/-!
# Extremal Overlap-Free Family Attaining `2 * M(w) = |w| + 3` (`arXiv:2108.04572`)

Formalization (under standard Lean axioms) of Theorem `\ref{main}` and its constructive proof
via Thue–Morse factors in Tero Harju, *"A Note on Squares in Binary Words"* (`arXiv:2108.04572`,
`Overlap2021.tex:376–445`).

## Main declarations

- `suffix_true_false_alphaWord`, `suffix_false_alphaWord`, `suffix_zero_one_one_alphaWord_dropLast`,
  `expandWord_thueMorseMorphism_alphaWord_append`: suffix structure of `alphaWord n` and the
  conjugate shift `1001 ++ μ(α_n) = α_{n+1} ++ 1001`.
- `isOverlapFree_alphaWord_append_self`, `isOverlapFree_false_cons_alphaWord_append_dropLast`,
  `isOverlapFree_wStar`: inductive proof that `α_n ++ α_n` is overlap-free and deduction that
  `0 ++ α_n ++ ᾱ_n` and `wStar n` are overlap-free for every `n ≥ 1`.
- `wStar_eq_cons_double`, `squareCentreCount_wStar`, `two_mul_squareCentreCount_wStar`,
  `exists_ge_length_isOverlapFree_two_mul_squareCentreCount_eq`,
  `infinite_overlapFree_max_squareCentreCount`: exact square-centre count `3 * 2 ^ n + 2` for
  `wStar n` and infinitude of overlap-free binary words attaining `2 * M(w) = |w| + 3`.

## Source correspondence

- `Overlap2021.tex:385–396`: suffix and morphism-shift identities for `α_n` (`alphaWord n`).
- `Overlap2021.tex:398–428`: inductive overlap-freeness of `α_n α_n`, `0 α_n ᾱ_n`, and `w_n`.
- `Overlap2021.tex:376–381, 430–445`: exact square-centre count `M(w_n) = |α_n| + 2` and
  Theorem `\ref{main}`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2108_04572

open List

/-! ### Structural identities for `alphaWord n` -/

private lemma thueMorse_lt_sixteen {k : ℕ} (hk : k < 16) :
    TauCeti.thueMorse k =
      ([false, true, true, false, true, false, false, true,
        true, false, false, true, false, true, true, false] : List Bool)[k]'(by simpa) := by
  have h1 := getElem?_infPrefix TauCeti.thueMorse 16 k
  rw [PaperLib.ThueMorse.infPrefix_thueMorse_sixteen, ite_eq_left_iff.mpr (by omega),
    getElem?_eq_getElem (by simpa)] at h1
  exact (Option.some.inj h1).symm

private lemma infSlice_thueMorse_zero_four :
    infSlice TauCeti.thueMorse 0 4 = [false, true, true, false] := by
  rw [infSlice_zero_left, show (4 : ℕ) = min 4 16 by decide, ← infPrefix_take,
    PaperLib.ThueMorse.infPrefix_thueMorse_sixteen]
  rfl

private lemma infSlice_thueMorse_four_four :
    infSlice TauCeti.thueMorse 4 4 = [true, false, false, true] := by
  have hd := infPrefix_drop TauCeti.thueMorse 16 4
  have ht := congrArg (fun l ↦ l.take 4) hd
  rw [PaperLib.ThueMorse.infPrefix_thueMorse_sixteen, infSlice_take] at ht
  simpa using ht.symm

private lemma suffix_zero_one_one_zero_alphaWord {n : ℕ} (hn : 1 ≤ n) :
    [false, true, true, false] <:+ alphaWord n := by
  rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
  · rw [alphaWord_one]
    exact ⟨[true, false], rfl⟩
  · have hpow : 4 ≤ 2 ^ n := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn2
      simpa using this
    have hlen : 4 ≤ 3 * 2 ^ n := by omega
    have hsplit : alphaWord n =
        infSlice TauCeti.thueMorse 4 (3 * 2 ^ n - 4) ++
          infSlice TauCeti.thueMorse (3 * 2 ^ n) 4 := by
      rw [alphaWord_def]
      conv_lhs => rw [show 3 * 2 ^ n = (3 * 2 ^ n - 4) + 4 by omega]
      rw [infSlice_add, show 4 + (3 * 2 ^ n - 4) = 3 * 2 ^ n by omega]
    have ht : infSlice TauCeti.thueMorse (3 * 2 ^ n) 4 = [false, true, true, false] := by
      rw [← infSlice_thueMorse_zero_four]
      refine ext_getElem (by simp [length_infSlice]) fun r hr _ ↦ ?_
      simp only [length_infSlice] at hr
      rw [getElem_infSlice, getElem_infSlice, Nat.zero_add,
        PaperLib.ThueMorse.thueMorse_mul_two_pow_add (by omega)]
      have h3 : TauCeti.thueMorse 3 = false := by
        rw [thueMorse_lt_sixteen (by decide)]
        rfl
      rw [h3, Bool.false_xor]
    rw [hsplit, ht]
    exact ⟨infSlice TauCeti.thueMorse 4 (3 * 2 ^ n - 4), rfl⟩

/-- For every `n ≥ 1`, `[true, false]` is a suffix of `alphaWord n`. -/
theorem suffix_true_false_alphaWord {n : ℕ} (hn : 1 ≤ n) :
    [true, false] <:+ alphaWord n :=
  IsSuffix.trans ⟨[false, true], rfl⟩ (suffix_zero_one_one_zero_alphaWord hn)

/-- For every `n ≥ 1`, `[false]` is a suffix of `alphaWord n`. -/
theorem suffix_false_alphaWord {n : ℕ} (hn : 1 ≤ n) :
    [false] <:+ alphaWord n :=
  IsSuffix.trans ⟨[false, true, true], rfl⟩ (suffix_zero_one_one_zero_alphaWord hn)

/-- For every `n ≥ 1`, `[false, true, true]` is a suffix of `(alphaWord n).dropLast`. -/
theorem suffix_zero_one_one_alphaWord_dropLast {n : ℕ} (hn : 1 ≤ n) :
    [false, true, true] <:+ (alphaWord n).dropLast := by
  rcases suffix_zero_one_one_zero_alphaWord hn with ⟨l, hl⟩
  refine ⟨l, ?_⟩
  have hdl := congrArg List.dropLast hl
  simpa only [show l ++ [false, true, true, false] = (l ++ [false, true, true]) ++ [false] by
    simp only [append_assoc, cons_append, nil_append], dropLast_concat] using hdl

/-- For every `n ≥ 1`, prepending `1001` to the Thue–Morse image of `alphaWord n` equals
`alphaWord (n + 1)` followed by `1001`. -/
theorem expandWord_thueMorseMorphism_alphaWord_append {n : ℕ} (hn : 1 ≤ n) :
    [true, false, false, true] ++ TauCeti.thueMorseMorphism.expandWord (alphaWord n) =
      alphaWord (n + 1) ++ [true, false, false, true] := by
  have hm : TauCeti.thueMorseMorphism.expandWord (alphaWord n) =
      infSlice TauCeti.thueMorse 8 (3 * 2 ^ (n + 1)) := by
    rw [alphaWord_def, expandWord_thueMorseMorphism_infSlice_thueMorse]
    congr 1
    rw [pow_succ]
    ring
  have hlhs : [true, false, false, true] ++
      TauCeti.thueMorseMorphism.expandWord (alphaWord n) =
      infSlice TauCeti.thueMorse 4 (4 + 3 * 2 ^ (n + 1)) := by
    rw [hm, ← infSlice_thueMorse_four_four, ← infSlice_add]
  have hrhs_tail :
      infSlice TauCeti.thueMorse (4 + 3 * 2 ^ (n + 1)) 4 = [true, false, false, true] := by
    rw [← infSlice_thueMorse_four_four]
    refine ext_getElem (by simp [length_infSlice]) fun r hr _ ↦ ?_
    simp only [length_infSlice] at hr
    rw [getElem_infSlice, getElem_infSlice]
    rcases (by omega : n = 1 ∨ 2 ≤ n) with rfl | hn2
    · rw [show 4 + 3 * 2 ^ (1 + 1) + r = 2 ^ 4 + r by omega,
        TauCeti.thueMorse_two_pow_add (by omega)]
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;>
        · rw [thueMorse_lt_sixteen (by decide), thueMorse_lt_sixteen (by decide)]; decide
    · have hpow : 8 ≤ 2 ^ (n + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ n + 1)
        simpa using this
      rw [show 4 + 3 * 2 ^ (n + 1) + r = 3 * 2 ^ (n + 1) + (4 + r) by omega,
        PaperLib.ThueMorse.thueMorse_mul_two_pow_add (by omega)]
      have h3 : TauCeti.thueMorse 3 = false := by
        rw [thueMorse_lt_sixteen (by decide)]
        rfl
      rw [h3, Bool.false_xor]
  rw [hlhs, show (4 : ℕ) + 3 * 2 ^ (n + 1) = 3 * 2 ^ (n + 1) + 4 by omega, infSlice_add,
    ← alphaWord_def, show (4 : ℕ) + 3 * 2 ^ (n + 1) = 4 + 3 * 2 ^ (n + 1) from rfl, hrhs_tail]

/-! ### Inductive overlap-freeness of `alphaWord n ++ alphaWord n` and `wStar n` -/

/-- For every `n ≥ 1`, `alphaWord n ++ alphaWord n` is overlap-free. -/
theorem isOverlapFree_alphaWord_append_self {n : ℕ} (hn : 1 ≤ n) :
    IsOverlapFree (alphaWord n ++ alphaWord n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [alphaWord_one]
    decide
  | succ k hk ih =>
    let x : List Bool := [true, false, false, true]
    let w : List Bool := TauCeti.thueMorseMorphism.expandWord (alphaWord k)
    have hx_suf : x <:+ w := by
      rcases suffix_true_false_alphaWord hk with ⟨u, hu⟩
      refine ⟨TauCeti.thueMorseMorphism.expandWord u, ?_⟩
      change TauCeti.thueMorseMorphism.expandWord u ++ x =
        TauCeti.thueMorseMorphism.expandWord (alphaWord k)
      have hx_exp : TauCeti.thueMorseMorphism.expandWord [true, false] = x := by
        rw [TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_singleton,
          TauCeti.UniformMorphism.wordBlock_def, TauCeti.UniformMorphism.wordBlock_def,
          finRange_succ, finRange_succ, finRange_zero]
        simp [x, TauCeti.thueMorseMorphism_block_zero, TauCeti.thueMorseMorphism_block_one]
      rw [← hu, TauCeti.UniformMorphism.expandWord_append, hx_exp]
    have hlcs : longestCommonSuffix x w = x :=
      (longestCommonSuffix_isSuffix_left x w).eq_of_length_le
        (length_le_length_longestCommonSuffix_of_isSuffix ⟨[], rfl⟩ hx_suf)
    have hxw_len : x.length ≤ w.length := by
      have hpow : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
        simpa using this
      simp only [x, w, length_cons, length_nil, TauCeti.UniformMorphism.length_expandWord,
        length_alphaWord]
      omega
    have h1 : IsOverlapFree (x ++ w) := by
      have hxm : x ++ w = infSlice TauCeti.thueMorse 4 (4 + 3 * 2 ^ (k + 1)) := by
        dsimp only [x, w]
        rw [← infSlice_thueMorse_four_four, alphaWord_def,
          expandWord_thueMorseMorphism_infSlice_thueMorse, show 2 * 4 = 8 by decide,
          show 2 * (3 * 2 ^ k) = 3 * 2 ^ (k + 1) by rw [pow_succ]; ring, ← infSlice_add]
      rw [hxm]
      exact isOverlapFree_infSlice_thueMorse _ _
    have h2 : IsOverlapFree (w ++ w) := by
      dsimp only [w]
      rw [← TauCeti.UniformMorphism.expandWord_append,
        isOverlapFree_expandWord_thueMorseMorphism_iff]
      exact ih
    have hres := isOverlapFree_append_stripSuffix hxw_len h1 h2
    rw [hlcs] at hres
    have h_app : x ++ w = alphaWord (k + 1) ++ x :=
      expandWord_thueMorseMorphism_alphaWord_append hk
    have h_strip : stripSuffix w x ++ x = w := stripSuffix_append_of_isSuffix hx_suf
    have hxstrip : x ++ stripSuffix w x = alphaWord (k + 1) :=
      append_cancel_right (by rw [append_assoc, h_strip, h_app])
    have hcat : x ++ w ++ stripSuffix w x = alphaWord (k + 1) ++ alphaWord (k + 1) := by
      rw [h_app, append_assoc, hxstrip]
    rwa [hcat] at hres

/-- For every `n ≥ 1`, `[false] ++ alphaWord n ++ (alphaWord n).dropLast` is overlap-free. -/
theorem isOverlapFree_false_cons_alphaWord_append_dropLast {n : ℕ} (hn : 1 ≤ n) :
    IsOverlapFree ([false] ++ alphaWord n ++ (alphaWord n).dropLast) := by
  let x : List Bool := [false]
  let w : List Bool := alphaWord n
  have hx_suf : x <:+ w := suffix_false_alphaWord hn
  have hlcs : longestCommonSuffix x w = x :=
    (longestCommonSuffix_isSuffix_left x w).eq_of_length_le
      (length_le_length_longestCommonSuffix_of_isSuffix ⟨[], rfl⟩ hx_suf)
  have hstrip : stripSuffix w x = w.dropLast := by
    rw [stripSuffix_def, dropLast_eq_take]
    rfl
  have hxw_len : x.length ≤ w.length := by
    have := Nat.one_le_pow n 2 (by decide)
    simp only [x, w, length_singleton, length_alphaWord]
    omega
  have h1 : IsOverlapFree (x ++ w) := by
    have hx_slice : x = infSlice TauCeti.thueMorse 3 1 := by
      rw [infSlice_one, thueMorse_lt_sixteen (by decide)]
      rfl
    have hxw_eq : x ++ w = infSlice TauCeti.thueMorse 3 (1 + 3 * 2 ^ n) := by
      dsimp only [w]
      rw [hx_slice, alphaWord_def]
      exact (infSlice_add TauCeti.thueMorse 3 1 (3 * 2 ^ n)).symm
    rw [hxw_eq]
    exact isOverlapFree_infSlice_thueMorse _ _
  have hres := isOverlapFree_append_stripSuffix hxw_len h1
    (isOverlapFree_alphaWord_append_self hn)
  rw [hlcs, hstrip] at hres
  exact hres

/-- For every `n ≥ 1`, `wStar n` is overlap-free. -/
theorem isOverlapFree_wStar {n : ℕ} (hn : 1 ≤ n) : IsOverlapFree (wStar n) := by
  let v : List Bool := [false] ++ alphaWord n ++ (alphaWord n).dropLast
  have hv : IsOverlapFree v := isOverlapFree_false_cons_alphaWord_append_dropLast hn
  have hw_eq : wStar n = false :: v := by
    rw [wStar_def]
    simp [v]
  let p8 : List Bool := [false, false, true, false, false, true, true, false]
  have hp8 : p8 <+: wStar n := by
    rcases alphaWord_one_isPrefix hn with ⟨r, hr⟩
    refine ⟨r ++ (alphaWord n).dropLast, ?_⟩
    rw [wStar_def, ← hr, alphaWord_one]
    simp [p8]
  rw [isOverlapFree_iff_forall_singleton]
  rintro a z ⟨l, r, hEq⟩
  rcases l with _ | ⟨c, l'⟩
  · have ha : a = false := by
      have h0 := congrArg (fun u ↦ u[0]?) hEq
      simp only [nil_append, append_assoc, cons_append, getElem?_cons_zero] at h0
      rw [hw_eq] at h0
      simpa using h0
    subst ha
    have ho_eq : [false] ++ z ++ [false] ++ z ++ [false] ++ r = p8 ++ (Classical.choose hp8) := by
      simpa only [nil_append, append_assoc] using hEq.trans (Classical.choose_spec hp8).symm
    rcases (by omega : z.length = 0 ∨ z.length = 1 ∨ z.length = 2 ∨
        z.length = 3 ∨ z.length = 4 ∨ 5 ≤ z.length) with
      hz0 | hz1 | hz2 | hz3 | hz4 | hz5
    · rcases eq_nil_of_length_eq_zero hz0 with rfl
      have h2 := congrArg (fun u ↦ u[2]?) ho_eq
      simp [p8] at h2
    · rcases z with _ | ⟨z0, _ | _⟩ <;> simp at hz1
      have h2 := congrArg (fun u ↦ u[2]?) ho_eq
      simp [p8] at h2
    · rcases z with _ | ⟨z0, _ | ⟨z1, _ | _⟩⟩ <;> simp at hz2
      have h6 := congrArg (fun u ↦ u[6]?) ho_eq
      simp [p8] at h6
    · rcases z with _ | ⟨z0, _ | ⟨z1, _ | ⟨z2, _ | _⟩⟩⟩ <;> simp at hz3
      have h1 : some z0 = some false := congrArg (fun u ↦ u[1]?) ho_eq
      have h5 : some z0 = some true := congrArg (fun u ↦ u[5]?) ho_eq
      have hcon := h1.symm.trans h5
      cases hcon
    · rcases z with _ | ⟨z0, _ | ⟨z1, _ | ⟨z2, _ | ⟨z3, _ | _⟩⟩⟩⟩ <;> simp at hz4
      have h5 := congrArg (fun u ↦ u[5]?) ho_eq
      simp [p8] at h5
    · let s : List Bool := [false, false, true, false, false, true]
      have hs_pref_z : s <+: false :: z := by
        have hs_w : (wStar n).take 6 = s := by
          rcases prefix_zero_zero_one_zero_zero_one_wStar hn with ⟨t, ht⟩
          rw [← ht]
          simpa only [show (6 : ℕ) = s.length by rfl] using take_left
        have hfz_w : (false :: z) <+: wStar n :=
          ⟨[false] ++ z ++ [false] ++ r, by
            simpa only [nil_append, singleton_append, cons_append, append_assoc] using hEq⟩
        rcases hfz_w with ⟨t, ht⟩
        have htake : (false :: z).take 6 = s := by
          rw [← hs_w, ← ht, take_append_of_le_length (by simp; omega)]
        rw [← htake]
        exact take_prefix 6 (false :: z)
      rcases hs_pref_z with ⟨t, ht⟩
      have hv_eq : z ++ s ++ (t ++ [false] ++ r) = v := by
        have hcons : false :: (z ++ [false] ++ z ++ [false] ++ r) = false :: v := by
          simpa only [nil_append, hw_eq, append_assoc, singleton_append, cons_append] using hEq
        injection hcons with _ htail
        calc z ++ s ++ (t ++ [false] ++ r)
            = z ++ (s ++ t) ++ [false] ++ r := by simp only [append_assoc]
          _ = z ++ (false :: z) ++ [false] ++ r := by rw [ht]
          _ = z ++ [false] ++ z ++ [false] ++ r := by simp only [append_assoc, singleton_append]
          _ = v := htail
      have hs_pref_v : s <+: v :=
        isPrefix_of_isPrefixSpecial_of_infix hv isPrefixSpecial_witness
          ⟨z, t ++ [false] ++ r, hv_eq⟩
      have hv_pref2 : [false, true] <+: v := by
        rcases prefix_one_zero_zero_one_alphaWord hn with ⟨u, hu⟩
        refine ⟨[false, false, true] ++ u ++ (alphaWord n).dropLast, ?_⟩
        simp only [v, ← hu, cons_append, nil_append, append_assoc]
      rcases hs_pref_v with ⟨u1, hu1⟩
      rcases hv_pref2 with ⟨u2, hu2⟩
      have h1 := congrArg (fun u ↦ u[1]?) (hu1.trans hu2.symm)
      simp [s] at h1
  · rw [hw_eq] at hEq
    simp only [cons_append, append_assoc] at hEq
    injection hEq with _ htail
    rw [isOverlapFree_iff_forall_singleton] at hv
    exact hv a z ⟨l', r, by
      simpa only [singleton_append, cons_append, append_assoc] using htail⟩

/-! ### Exact square-centre count and main infinitude theorem -/

/-- For every `n ≥ 1`, `wStar n` factors as `0 ++ (0 ++ ᾱ_n) ++ (0 ++ ᾱ_n)`. -/
theorem wStar_eq_cons_double {n : ℕ} (hn : 1 ≤ n) :
    wStar n =
      [false] ++ ([false] ++ (alphaWord n).dropLast) ++ ([false] ++ (alphaWord n).dropLast) := by
  rcases suffix_false_alphaWord hn with ⟨u, hu⟩
  calc wStar n
      = [false, false] ++ (u ++ [false]) ++ (u ++ [false]).dropLast := by
        rw [wStar_def, hu]
    _ = [false] ++ ([false] ++ (alphaWord n).dropLast) ++ ([false] ++ (alphaWord n).dropLast) := by
        have hdl : u = (alphaWord n).dropLast := by
          have := congrArg List.dropLast hu
          simpa only [dropLast_concat] using this
        rw [dropLast_concat, ← hdl]
        simp only [cons_append, nil_append, append_assoc]

private lemma isSquareCentre_one_wStar {n : ℕ} (hn : 1 ≤ n) :
    IsSquareCentre 1 (wStar n) := by
  rcases prefix_zero_zero_one_zero_zero_one_wStar hn with ⟨r, hr⟩
  refine isSquareCentre_iff.mpr ⟨[false], isSquareAt_iff.mpr ⟨by simp, [],
    [true, false, false, true] ++ r, rfl, ?_⟩⟩
  rw [← hr]
  simp

private lemma isSquareCentre_three_wStar {n : ℕ} (hn : 1 ≤ n) :
    IsSquareCentre 3 (wStar n) := by
  rcases prefix_zero_zero_one_zero_zero_one_wStar hn with ⟨r, hr⟩
  refine isSquareCentre_iff.mpr ⟨[false, false, true], isSquareAt_iff.mpr ⟨by simp, [], r, rfl,
    ?_⟩⟩
  rw [← hr]
  simp

private lemma isSquareCentre_mid_wStar {n : ℕ} (hn : 1 ≤ n) :
    IsSquareCentre (3 * 2 ^ n + 1) (wStar n) := by
  let u : List Bool := [false] ++ (alphaWord n).dropLast
  have hpos : 1 ≤ 3 * 2 ^ n := by
    have := Nat.one_le_pow n 2 (by decide)
    omega
  have hu_len : u.length = 3 * 2 ^ n := by
    simp only [u, length_cons, singleton_append, length_dropLast, length_alphaWord]
    omega
  have hu_ne : u ≠ [] := by simp [u]
  refine isSquareCentre_iff.mpr ⟨u, isSquareAt_iff.mpr ⟨hu_ne, [false], [], ?_, ?_⟩⟩
  · simp [hu_len, add_comm]
  · simp only [u, append_nil]
    exact wStar_eq_cons_double hn

private lemma isSquareCentre_two_mul_wStar {n j : ℕ} (hn : 1 ≤ n) (hj2 : 2 ≤ j)
    (hj_le : j ≤ 3 * 2 ^ n) : IsSquareCentre (2 * j) (wStar n) := by
  let h : ℕ := 3 * 2 ^ (n - 1)
  have h3pow : 3 * 2 ^ n = 2 * h := by
    rw [show n = (n - 1) + 1 by omega, pow_succ]
    dsimp only [h]
    ring
  have hh3 : 3 ≤ h := by
    have := Nat.one_le_pow (n - 1) 2 (by decide)
    dsimp only [h]
    omega
  rcases (by omega : j ≤ h ∨ j = h + 1 ∨ (h + 2 ≤ j ∧ j ≤ 2 * h - 1) ∨ j = 2 * h) with
    hj_lo | rfl | ⟨hj_mid1, hj_mid2⟩ | rfl
  · have hcent : IsSquareCentre (2 * (j - 1)) (alphaWord n) := by
      rw [alphaWord_def, show (4 : ℕ) = 2 * 2 by rfl,
        isSquareCentre_infSlice_thueMorse_even ⟨h, by omega⟩]
      exact ⟨⟨j - 1, by omega⟩, by omega, by omega⟩
    have hw : wStar n = [false, false] ++ alphaWord n ++ (alphaWord n).dropLast := wStar_def n
    rw [hw, append_assoc]
    simpa only [length_cons, length_nil, show 2 + 2 * (j - 1) = 2 * j by omega] using
      (hcent.append_right (alphaWord n).dropLast).append_left [false, false]
  · rcases suffix_true_false_alphaWord hn with ⟨l, hl⟩
    rcases prefix_one_zero_zero_one_alphaWord hn with ⟨r, hr⟩
    have hdrop_pref : [true, false] <+: (alphaWord n).dropLast := by
      have htake2 : (alphaWord n).dropLast.take 2 = [true, false] := by
        rw [dropLast_eq_take, take_take,
          Nat.min_eq_left (by rw [length_alphaWord]; omega), ← hr]
        rfl
      rw [← htake2]
      exact take_prefix 2 _
    rcases hdrop_pref with ⟨t, ht⟩
    have hlen_l : l.length + 2 = 3 * 2 ^ n := by
      have := congrArg List.length hl
      simp only [length_append, length_cons, length_nil, length_alphaWord] at this
      exact this
    refine isSquareCentre_iff.mpr ⟨[true, false], isSquareAt_iff.mpr ⟨by simp,
      [false, false] ++ l, t, ?_, ?_⟩⟩
    · simp only [length_append, length_cons, length_nil]
      omega
    · rw [wStar_def, ← ht, ← hl]
      simp only [append_assoc]
  · let m : ℕ := 3 * 2 ^ n - 2
    have hm_even : Even m := ⟨h - 1, by omega⟩
    have hdrop_eq : (alphaWord n).dropLast =
        infSlice TauCeti.thueMorse 4 m ++ [TauCeti.thueMorse (4 + m)] := by
      have h1 : alphaWord n = infSlice TauCeti.thueMorse 4 (m + 1) ++
          [TauCeti.thueMorse (4 + (m + 1))] := by
        rw [alphaWord_def, show 3 * 2 ^ n = (m + 1) + 1 by omega, infSlice_succ]
      have hdl := congrArg List.dropLast h1
      rw [dropLast_concat, infSlice_succ] at hdl
      exact hdl
    let t : ℕ := j - (h + 1)
    have hcent : IsSquareCentre (2 * t) (infSlice TauCeti.thueMorse 4 m) := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, isSquareCentre_infSlice_thueMorse_even hm_even]
      exact ⟨⟨t, by omega⟩, by omega, by omega⟩
    have hlift := (hcent.append_right [TauCeti.thueMorse (4 + m)]).append_left
      ([false, false] ++ alphaWord n)
    rw [← hdrop_eq, ← wStar_def] at hlift
    simpa only [length_append, length_cons, length_nil, length_alphaWord,
      show 2 + 3 * 2 ^ n + 2 * t = 2 * j by omega] using hlift
  · have hsuf : [true, true] <:+ (alphaWord n).dropLast :=
      IsSuffix.trans ⟨[false], rfl⟩ (suffix_zero_one_one_alphaWord_dropLast hn)
    rcases hsuf with ⟨l, hl⟩
    have hlen_l : ([false, false] ++ alphaWord n ++ l).length = 6 * 2 ^ n - 1 := by
      have hdl := congrArg List.length hl
      simp only [length_append, length_cons, length_nil, length_dropLast, length_alphaWord] at hdl
      simp only [length_append, length_cons, length_nil, length_alphaWord]
      omega
    refine isSquareCentre_iff.mpr ⟨[true], isSquareAt_iff.mpr ⟨by simp,
      [false, false] ++ alphaWord n ++ l, [], ?_, ?_⟩⟩
    · rw [length_append, hlen_l]
      simp only [length_singleton]
      omega
    · rw [wStar_def, ← hl]
      simp only [append_assoc, cons_append, nil_append, append_nil]

/-- For every `n ≥ 1`, `wStar n` has exactly `3 * 2 ^ n + 2` square centres. -/
theorem squareCentreCount_wStar {n : ℕ} (hn : 1 ≤ n) :
    (wStar n).squareCentreCount = 3 * 2 ^ n + 2 := by
  let O : Finset ℕ := {1, 3, 3 * 2 ^ n + 1}
  let E : Finset ℕ := (Finset.Ico 2 (3 * 2 ^ n + 1)).image (fun j ↦ 2 * j)
  have hpow : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn
    simpa using this
  have hO_sub : O ⊆ (wStar n).squareCentres := by
    intro p hp
    rw [mem_squareCentres]
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact isSquareCentre_one_wStar hn
    · exact isSquareCentre_three_wStar hn
    · exact isSquareCentre_mid_wStar hn
  have hE_sub : E ⊆ (wStar n).squareCentres := by
    intro p hp
    rw [mem_squareCentres]
    simp only [E, Finset.mem_image, Finset.mem_Ico] at hp
    rcases hp with ⟨j, ⟨hj2, hj_lt⟩, rfl⟩
    exact isSquareCentre_two_mul_wStar hn hj2 (by omega)
  have hdisj : Disjoint O E := by
    rw [Finset.disjoint_left]
    intro p hpO hpE
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at hpO
    simp only [E, Finset.mem_image, Finset.mem_Ico] at hpE
    rcases hpE with ⟨j, _, rfl⟩
    have hpow_even : ∃ m : ℕ, 3 * 2 ^ n = 2 * m := by
      refine ⟨3 * 2 ^ (n - 1), ?_⟩
      calc 3 * 2 ^ n
          = 3 * 2 ^ ((n - 1) + 1) := by congr 2; omega
        _ = 2 * (3 * 2 ^ (n - 1)) := by rw [pow_succ]; ring
    rcases hpow_even with ⟨m, hm⟩
    rcases hpO with h1 | h3 | hm1 <;> omega
  have hO_card : O.card = 3 := by
    have h1 : (1 : ℕ) ∉ ({3, 3 * 2 ^ n + 1} : Finset ℕ) := by simp
    have h2 : (3 : ℕ) ∉ ({3 * 2 ^ n + 1} : Finset ℕ) := by simp; omega
    simp only [O, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_singleton]
  have hE_card : E.card = 3 * 2 ^ n - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by omega), Nat.card_Ico]
    omega
  have hlb : 3 * 2 ^ n + 2 ≤ (wStar n).squareCentreCount := by
    have hsub : O ∪ E ⊆ (wStar n).squareCentres := Finset.union_subset hO_sub hE_sub
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hO_card, hE_card, ← squareCentreCount_def] at hcard
    omega
  have hub := two_mul_squareCentreCount_le_add_three (isOverlapFree_wStar hn)
  rw [length_wStar] at hub
  omega

/-- For every `n ≥ 1`, `wStar n` attains `2 * (wStar n).squareCentreCount = (wStar n).length + 3`.
-/
theorem two_mul_squareCentreCount_wStar {n : ℕ} (hn : 1 ≤ n) :
    2 * (wStar n).squareCentreCount = (wStar n).length + 3 := by
  rw [squareCentreCount_wStar hn, length_wStar]
  ring

/-- For every length bound `N`, there exists an overlap-free binary word `w` of length at least
`N` attaining `2 * w.squareCentreCount = w.length + 3` and
`w.squareCentreCount = (w.length + 1) / 2 + 1`. -/
theorem exists_ge_length_isOverlapFree_two_mul_squareCentreCount_eq (N : ℕ) :
    ∃ w : List Bool,
      N ≤ w.length ∧
        IsOverlapFree w ∧
        2 * w.squareCentreCount = w.length + 3 ∧
        w.squareCentreCount = (w.length + 1) / 2 + 1 := by
  have hn : 1 ≤ N + 1 := Nat.succ_pos N
  have hlt : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
  have h2 := two_mul_squareCentreCount_wStar hn
  refine ⟨wStar (N + 1), ?_, isOverlapFree_wStar hn, h2, by omega⟩
  rw [length_wStar]
  omega

/-- There are infinitely many overlap-free binary words `w` attaining the maximum square-centre
bound `2 * w.squareCentreCount = w.length + 3` (equivalently
`w.squareCentreCount = (w.length + 1) / 2 + 1`). -/
theorem infinite_overlapFree_max_squareCentreCount :
    {w : List Bool |
      IsOverlapFree w ∧
        2 * w.squareCentreCount = w.length + 3 ∧
        w.squareCentreCount = (w.length + 1) / 2 + 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ wStar (n + 1)) ?_ ?_
  · intro m n hmn
    have hlen := congrArg List.length hmn
    rw [length_wStar, length_wStar] at hlen
    have hpow : 2 ^ (m + 1) = 2 ^ (n + 1) := by omega
    have hinc := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    omega
  · intro n
    have hn : 1 ≤ n + 1 := Nat.succ_pos n
    have h2 := two_mul_squareCentreCount_wStar hn
    exact ⟨isOverlapFree_wStar hn, h2, by omega⟩

end Papers.arxiv_2108_04572
