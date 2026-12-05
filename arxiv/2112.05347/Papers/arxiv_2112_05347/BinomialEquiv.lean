module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Tao Lü, Jin Chen, Zhi-Xiong Wen,
   and Wen Wu, "On the 2-binomial complexity of the generalized Thue-Morse words",
   arXiv:2112.05347, https://arxiv.org/abs/2112.05347
   (DOI: https://doi.org/10.1016/j.tcs.2023.114342).
   Original paper copyright (c) 2021-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2112_05347.PairFormulas

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of $2$-Binomial Equivalence of Bordered Factors of $\mathbf{t}_m$

This module proves Propositions 4–7 of Section 3.2 and Theorem 2: for two factors
$u = \alpha \sigma_m(u') \beta$ and $v = \alpha' \sigma_m(v') \beta'$ of the generalized
Thue–Morse word $\mathbf{t}_m$ with $(\alpha, \beta), (\alpha', \beta') \in
\mathcal{S} \times \mathcal{P}$ and $\min\{|u'|, |v'|\} \ge 3$,
\[
  u \sim_2 v \iff \alpha = \alpha' \wedge \beta = \beta' \wedge u' \sim_1 v'.
\]

## Main declarations

- `Papers.arxiv_2112_05347.not_bordered_binomialEquiv_two_sigmaExpand`: Proposition 4.
- `Papers.arxiv_2112_05347.not_sigmaExpand_append_binomialEquiv_two`: Proposition 5.
- `Papers.arxiv_2112_05347.not_prepend_sigmaExpand_binomialEquiv_two`: Proposition 6.
- `Papers.arxiv_2112_05347.not_bordered_binomialEquiv_two_succ`: Proposition 7.
- `Papers.arxiv_2112_05347.bordered_binomialEquiv_two_iff`: Theorem 2.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.05347v1`):
- §3.2 Proposition 4 (lines 506–521): `not_bordered_binomialEquiv_two_sigmaExpand`.
- §3.2 Proposition 5 (lines 523–536): `not_sigmaExpand_append_binomialEquiv_two`.
- §3.2 Proposition 6 (lines 538–549): `not_prepend_sigmaExpand_binomialEquiv_two`.
- §3.2 Proposition 7 (lines 552–574): `not_bordered_binomialEquiv_two_succ`.
- §1 & §3.2 Theorem 2 (lines 146–148, 385–396): `bordered_binomialEquiv_two_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2112_05347

section PropositionsPartTwo

variable {m : ℕ}

/-- For $(\alpha, \beta) \in \mathcal{S} \times \mathcal{P}$ with $\alpha, \beta \ne \varepsilon$
and any $u \in \mathcal{F}_{\mathbf{t}_m}(n)$, $v \in \mathcal{F}_{\mathbf{t}_m}(n + 1)$ ($m \ge 2$,
$n \ge 3$), $\alpha \sigma_m(u) \beta \not\sim_2 \sigma_m(v)$. -/
theorem not_bordered_binomialEquiv_two_sigmaExpand [NeZero m] (hm : 2 ≤ m) {n : ℕ} (hn : 3 ≤ n)
    {α β u v : List (ZMod m)}
    (hα : α ∈ properSuffixSet m) (hβ : β ∈ properPrefixSet m)
    (hα_ne : α ≠ []) (hβ_ne : β ≠ [])
    (hu : u ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n)
    (hv : v ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (n + 1)) :
    ¬ List.BinomialEquiv 2 (α ++ sigmaExpand m u ++ β) (sigmaExpand m v) := by
  have hulen : u.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu
  have hvlen : v.length = n + 1 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hv
  have hv_ne : v ≠ [] := fun h ↦ by simp [h] at hvlen
  let v' := v.dropLast
  let c := v.getLast hv_ne
  have hv_eq : v = v' ++ [c] := (List.dropLast_append_getLast hv_ne).symm
  have hv'len : v'.length = u.length := by
    have := congrArg List.length hv_eq
    simp only [List.length_append, List.length_singleton] at this
    omega
  intro h2
  have h1_ab : List.BinomialEquiv 1 (α ++ β) (sigmaWord m c) := by
    rw [List.binomialEquiv_one_iff_count_eq]
    intro x
    have hx := h2.count_eq (by omega) x
    rw [hv_eq, sigmaExpand_append, sigmaExpand_singleton] at hx
    simp only [List.count_append, count_sigmaExpand, count_sigmaWord, hv'len] at hx ⊢
    omega
  obtain ⟨⟨a, ha⟩, hα_lt⟩ := hα
  obtain ⟨⟨b, hb⟩, hβ_lt⟩ := hβ
  have hα_arc := eq_cyclicArc_of_suffix_sigmaWord ha
  have hβ_arc := eq_cyclicArc_of_prefix_sigmaWord hb
  have hlen_ab : α.length + β.length = m := by
    have := h1_ab.length_eq le_rfl
    simpa [List.length_append, length_sigmaWord] using this
  have hα_pos : 0 < α.length := List.length_pos_of_ne_nil hα_ne
  have hβ_pos : 0 < β.length := List.length_pos_of_ne_nil hβ_ne
  by_cases hab : a = b
  · let d : ZMod m := a - 1
    let e : ZMod m := a
    have hed : e ≠ d := ne_sub_one hm a
    have hαe0 : α.count e = 0 := by
      rw [hα_arc, count_cyclicArc _ e hα_lt.le]
      have hsub : e - (a - (α.length : ZMod m)) = (α.length : ZMod m) := by dsimp [e]; ring
      rw [hsub, ZMod.val_natCast_of_lt hα_lt, ite_eq_right (lt_irrefl _)]
    have hβd0 : β.count d = 0 := by
      rw [hβ_arc, ← hab, count_cyclicArc _ d hβ_lt.le]
      have hsub : d - a = ((m - 1 : ℕ) : ZMod m) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self, Nat.cast_one]; simp [d]
      rw [hsub, ZMod.val_natCast_of_lt (by omega), ite_eq_right (by omega)]
    have hab_ed0 : List.wordBinom (α ++ β) [e, d] = 0 := by
      rw [List.wordBinom_pair_append, hαe0, zero_mul, add_zero]
      have h1' : List.wordBinom α [e, d] = 0 := by
        have := List.wordBinom_pair_add_swap α hed; rw [hαe0, zero_mul] at this; omega
      have h2' : List.wordBinom β [e, d] = 0 := by
        have := List.wordBinom_pair_add_swap β hed; rw [hβd0, mul_zero] at this; omega
      omega
    have hLHS : List.wordBinom (α ++ sigmaExpand m u ++ β) [e, d] =
        u.length.choose 2 + u.count e := by
      rw [wordBinom_pair_bordered_of_ne α u β hed, hab_ed0, hαe0, hβd0,
        cyclicIoc_sub_one hm a, Finset.sum_singleton]
      ring
    have hRHS : List.wordBinom (sigmaExpand m v) [e, d] =
        v.length.choose 2 + v.count e := by
      rw [wordBinom_pair_sigmaExpand v hed, cyclicIoc_sub_one hm a, Finset.sum_singleton]
    have hpair := (List.binomialEquiv_two_iff.mp h2).2 e d
    rw [hLHS, hRHS, hvlen, ← hulen, Nat.choose_succ_succ, show Nat.succ 1 = 2 from rfl,
      Nat.choose_one_right] at hpair
    have hu_lt := count_lt_length_of_mem_language hm hn hu e
    omega
  · exfalso
    apply hab
    have hcomp : List.BinomialEquiv 1 β (cyclicArc m a β.length) := by
      rw [List.binomialEquiv_one_iff_count_eq]
      intro x
      have hx := h1_ab.count_eq le_rfl x
      rw [List.count_append, count_sigmaWord, hα_arc, count_cyclicArc _ x hα_lt.le] at hx
      rw [count_cyclicArc a x hβ_lt.le]
      have hcompl :
          (x - (a - (α.length : ZMod m))).val < α.length ↔ ¬ ((x - a).val < β.length) := by
        have h1' : x - (a - (α.length : ZMod m)) = (x - a) + (α.length : ZMod m) := by ring
        rw [h1']
        by_cases hlt : (x - a).val < β.length
        · have hsum_lt : (x - a).val + α.length < m := by omega
          have hval : ((x - a) + (α.length : ZMod m)).val = (x - a).val + α.length := by
            have heq :
                (x - a) + (α.length : ZMod m) = (((x - a).val + α.length : ℕ) : ZMod m) := by
              rw [Nat.cast_add, ZMod.natCast_zmod_val]
            rw [heq, ZMod.val_natCast_of_lt hsum_lt]
          rw [hval]; omega
        · have hge : β.length ≤ (x - a).val := Nat.le_of_not_lt hlt
          have hltm : (x - a).val < m := ZMod.val_lt _
          have hval : ((x - a) + (α.length : ZMod m)).val = (x - a).val - β.length := by
            have heq :
                (x - a) + (α.length : ZMod m) = (((x - a).val - β.length : ℕ) : ZMod m) := by
              rw [Nat.cast_sub hge, ZMod.natCast_zmod_val]
              have hcast : ((α.length + β.length : ℕ) : ZMod m) = 0 := by
                rw [hlen_ab, ZMod.natCast_self]
              rw [Nat.cast_add] at hcast
              have : (α.length : ZMod m) = - (β.length : ZMod m) :=
                eq_neg_of_add_eq_zero_left hcast
              rw [this]; ring
            rw [heq, ZMod.val_natCast_of_lt (by omega)]
          rw [hval]; omega
      by_cases h : (x - a).val < β.length
      · rw [ite_eq_left h]
        rw [ite_eq_right (mt hcompl.mp (not_not.mpr h))] at hx
        omega
      · rw [ite_eq_right h]
        rw [ite_eq_left (hcompl.mpr h)] at hx
        omega
    have hβ_eq : β = cyclicArc m a β.length :=
      (eq_of_binomialEquiv_one_of_infix_sigmaWord hb.isInfix
        (cyclicArc_isPrefix_sigmaWord a hβ_lt.le).isInfix hβ_lt (by simpa using hβ_lt)).mp hcomp
    have h0 := congrArg (·[0]?) (hβ_arc.symm.trans hβ_eq)
    rw [List.getElem?_eq_getElem (by simpa using hβ_pos),
      List.getElem?_eq_getElem (by simpa using hβ_pos),
      Option.some.injEq, getElem_cyclicArc, getElem_cyclicArc,
      Nat.cast_zero, add_zero, add_zero] at h0
    exact h0.symm

/-- For nonempty $\beta, \beta' \in \mathcal{P}$ and nonempty $\alpha' \in \mathcal{S}$, and any
$u \in \mathcal{F}_{\mathbf{t}_m}(n + 1)$, $v \in \mathcal{F}_{\mathbf{t}_m}(n)$ ($m \ge 2$,
$n \ge 3$), $\sigma_m(u) \beta \not\sim_2 \alpha' \sigma_m(v) \beta'$. -/
theorem not_sigmaExpand_append_binomialEquiv_two [NeZero m] (hm : 2 ≤ m) {n : ℕ} (hn : 3 ≤ n)
    {β α' β' u v : List (ZMod m)}
    (hβ : β ∈ properPrefixSet m) (hα' : α' ∈ properSuffixSet m) (hβ' : β' ∈ properPrefixSet m)
    (hβ_ne : β ≠ []) (hα'_ne : α' ≠ []) (hβ'_ne : β' ≠ [])
    (hu : u ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (n + 1))
    (hv : v ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n) :
    ¬ List.BinomialEquiv 2 (sigmaExpand m u ++ β) (α' ++ sigmaExpand m v ++ β') := by
  have hulen : u.length = n + 1 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu
  have hvlen : v.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hv
  have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hulen
  let a := u.head hu_ne
  let u' := u.tail
  have hu_eq : u = a :: u' := (List.cons_head_tail hu_ne).symm
  have hu'len : u'.length = n := by
    have := congrArg List.length hu_eq; simp only [List.length_cons] at this; omega
  have hu'_mem : u' ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n := by
    obtain ⟨i, hi⟩ := hu
    refine ⟨i + 1, ?_⟩
    have hdrop := congrArg (List.drop 1) hi
    rw [InfiniteWord.infSlice_drop, Nat.add_sub_cancel, hu_eq,
      List.drop_succ_cons, List.drop_zero] at hdrop
    exact hdrop
  intro h2
  have h1_ab : List.BinomialEquiv 1 (sigmaWord m a ++ β) (α' ++ β') := by
    rw [List.binomialEquiv_one_iff_count_eq]
    intro x
    have hx := h2.count_eq (by omega) x
    rw [hu_eq, sigmaExpand_cons, List.append_assoc] at hx
    simp only [List.count_append, count_sigmaExpand, count_sigmaWord, hu'len, hvlen] at hx ⊢
    omega
  obtain ⟨⟨b, hb⟩, hβ_lt⟩ := hβ
  obtain ⟨⟨a', ha'⟩, hα'_lt⟩ := hα'
  obtain ⟨⟨b', hb'⟩, hβ'_lt⟩ := hβ'
  have hβ_arc := eq_cyclicArc_of_prefix_sigmaWord hb
  have hβ'_arc := eq_cyclicArc_of_prefix_sigmaWord hb'
  have hα'_le : ∀ x, α'.count x ≤ 1 := count_le_one_of_infix_sigmaWord ha'.isInfix
  have hβ'_le : ∀ x, β'.count x ≤ 1 := count_le_one_of_infix_sigmaWord hb'.isInfix
  have hcnt_eq : ∀ x, 1 + β.count x = α'.count x + β'.count x := fun x ↦ by
    have := h1_ab.count_eq le_rfl x
    simpa [List.count_append, count_sigmaWord] using this
  have hα'_pos : 0 < α'.length := List.length_pos_of_ne_nil hα'_ne
  have hβ'_pos : 0 < β'.length := List.length_pos_of_ne_nil hβ'_ne
  have hβ_pos : 0 < β.length := List.length_pos_of_ne_nil hβ_ne
  have hβ'_gt : β.length < β'.length := by
    have hlen_eq := h1_ab.length_eq le_rfl
    simp only [List.length_append, length_sigmaWord] at hlen_eq
    have : α'.length < m := hα'_lt
    omega
  have hrew : sigmaExpand m u ++ β = sigmaWord m a ++ sigmaExpand m u' ++ β := by
    rw [hu_eq, sigmaExpand_cons, List.append_assoc]
  by_cases hbb' : b = b'
  · let c : ZMod m := b + ((β.length - 1 : ℕ) : ZMod m)
    let d : ZMod m := c + 1
    have hcd : c ≠ d := ne_add_one hm c
    have hd_eq : d = b + (β.length : ZMod m) := by
      have hcast : (β.length : ZMod m) = ((β.length - 1 : ℕ) : ZMod m) + 1 := by
        rw [Nat.cast_sub hβ_pos, Nat.cast_one]; ring
      simp only [d, c, hcast]; ring
    have hβc1 : β.count c = 1 := by
      rw [hβ_arc, count_cyclicArc b c hβ_lt.le, ite_eq_left]
      have : c - b = ((β.length - 1 : ℕ) : ZMod m) := by simp [c]
      rw [this, ZMod.val_natCast_of_lt (by omega)]; omega
    have hβd0 : β.count d = 0 := by
      rw [hβ_arc, count_cyclicArc b d hβ_lt.le, ite_eq_right]
      have : d - b = (β.length : ZMod m) := by rw [hd_eq]; ring
      rw [this, ZMod.val_natCast_of_lt hβ_lt]; exact lt_irrefl _
    have hβ'd1 : β'.count d = 1 := by
      rw [hβ'_arc, ← hbb', count_cyclicArc b d hβ'_lt.le, ite_eq_left]
      have : d - b = (β.length : ZMod m) := by rw [hd_eq]; ring
      rw [this, ZMod.val_natCast_of_lt hβ_lt]; exact hβ'_gt
    have hα'c1 : α'.count c = 1 := by
      have hc := hcnt_eq c; have h1' := hα'_le c; have h2' := hβ'_le c; omega
    have hα'd0 : α'.count d = 0 := by have := hcnt_eq d; omega
    have hβ'cd1 : List.wordBinom β' [c, d] = 1 := by
      rw [hβ'_arc, ← hbb', wordBinom_pair_cyclicArc b hβ'_lt.le hcd, ite_eq_left]
      have h1' : c - b = ((β.length - 1 : ℕ) : ZMod m) := by simp [c]
      have h2' : d - b = (β.length : ZMod m) := by rw [hd_eq]; ring
      rw [h1', h2', ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hβ_lt]
      omega
    have hwb1 : List.wordBinom (sigmaWord m a ++ β) [c, d] ≤ 1 := by
      rw [List.wordBinom_pair_append, hβd0, mul_zero, add_zero]
      have hβcd0 : List.wordBinom β [c, d] = 0 := by
        have := List.wordBinom_pair_add_swap β hcd; rw [hβd0, mul_zero] at this; omega
      have hsig_le : List.wordBinom (sigmaWord m a) [c, d] ≤ 1 := by
        rw [wordBinom_pair_sigmaWord a hcd]; split_ifs <;> omega
      omega
    have hwb2 : 2 ≤ List.wordBinom (α' ++ β') [c, d] := by
      rw [List.wordBinom_pair_append, hα'c1, hβ'd1, hβ'cd1]; omega
    have hstrict := wordBinom_bordered_gt_of_step (α := α') (β := β') (α' := sigmaWord m a)
      (β' := β) (u := v) (u' := u') (hvlen.trans hu'len.symm) hcd (by omega)
      (by rw [count_sigmaWord, hα'c1, hβ'd1, hβd0])
    have hpair := (List.binomialEquiv_two_iff.mp h2).2 c d
    rw [hrew] at hpair
    omega
  · let e : ZMod m := b - 1
    have heb : e ≠ b := (ne_sub_one hm b).symm
    have hβb1 : β.count b = 1 := by
      rw [hβ_arc, count_cyclicArc b b hβ_lt.le, sub_self, ZMod.val_zero, ite_eq_left hβ_pos]
    have hα'b1 : α'.count b = 1 := by
      have := hcnt_eq b; have := hα'_le b; have := hβ'_le b; omega
    have hβ'b1 : β'.count b = 1 := by have := hcnt_eq b; have := hα'_le b; omega
    have hbb'_pos : 0 < (b - b').val := Nat.pos_of_ne_zero fun h0 ↦
      hbb' (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (b - b'), h0, Nat.cast_zero]))
    have hbb'_lt : (b - b').val < β'.length := by
      rw [hβ'_arc, count_cyclicArc b' b hβ'_lt.le] at hβ'b1
      by_contra h
      rw [ite_eq_right h] at hβ'b1
      omega
    have heb'_val : (e - b').val = (b - b').val - 1 := by
      have h1' : e - b' = (((b - b').val - 1 : ℕ) : ZMod m) := by
        rw [Nat.cast_sub hbb'_pos, ZMod.natCast_zmod_val, Nat.cast_one]; simp only [e]; ring
      rw [h1', ZMod.val_natCast_of_lt (by have := ZMod.val_lt (b - b'); omega)]
    have hβ'e1 : β'.count e = 1 := by
      rw [hβ'_arc, count_cyclicArc b' e hβ'_lt.le, heb'_val, ite_eq_left (by omega)]
    have hβe0 : β.count e = 0 := by
      rw [hβ_arc, count_cyclicArc b e hβ_lt.le, ite_eq_right]
      have h1' : e - b = ((m - 1 : ℕ) : ZMod m) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self, Nat.cast_one]; simp only [e]; ring
      rw [h1', ZMod.val_natCast_of_lt (by omega)]; omega
    have hα'e0 : α'.count e = 0 := by have := hcnt_eq e; omega
    have hwb1 : 1 ≤ List.wordBinom (sigmaWord m a ++ β) [e, b] := by
      rw [List.wordBinom_pair_append, count_sigmaWord, hβb1]; omega
    have hwb2 : List.wordBinom (α' ++ β') [e, b] ≤ 1 := by
      rw [List.wordBinom_pair_append, hα'e0, zero_mul, add_zero]
      have hα'eb0 : List.wordBinom α' [e, b] = 0 := by
        have := List.wordBinom_pair_add_swap α' heb; rw [hα'e0, zero_mul] at this; omega
      have hβ'eb_le : List.wordBinom β' [e, b] ≤ 1 := by
        have := List.wordBinom_pair_add_swap β' heb; rw [hβ'e1, hβ'b1] at this; omega
      omega
    have hpair := (List.binomialEquiv_two_iff.mp h2).2 e b
    rw [hrew, wordBinom_pair_bordered_of_ne (sigmaWord m a) u' β heb,
      wordBinom_pair_bordered_of_ne α' v β' heb, count_sigmaWord, hβb1, hα'e0, hβ'b1,
      hu'len, hvlen] at hpair
    have hsum_v : ∑ x ∈ cyclicIoc m b e, v.count x ≤ n := by
      simpa [hvlen] using sum_count_le_length v (cyclicIoc m b e)
    have hsum_u' : 0 < ∑ x ∈ cyclicIoc m b e, u'.count x := by
      rw [cyclicIoc_self_sub_one hm b]
      have htot := sum_count_univ u'
      have hadd := Finset.add_sum_erase Finset.univ (fun x ↦ u'.count x) (Finset.mem_univ b)
      have hlt := count_lt_length_of_mem_language hm hn hu'_mem b
      omega
    omega

/-- For nonempty $\alpha, \alpha' \in \mathcal{S}$ and nonempty $\beta' \in \mathcal{P}$, and any
$u \in \mathcal{F}_{\mathbf{t}_m}(n + 1)$, $v \in \mathcal{F}_{\mathbf{t}_m}(n)$ ($m \ge 2$,
$n \ge 3$), $\alpha \sigma_m(u) \not\sim_2 \alpha' \sigma_m(v) \beta'$. -/
theorem not_prepend_sigmaExpand_binomialEquiv_two [NeZero m] (hm : 2 ≤ m) {n : ℕ} (hn : 3 ≤ n)
    {α α' β' u v : List (ZMod m)}
    (hα : α ∈ properSuffixSet m) (hα' : α' ∈ properSuffixSet m) (hβ' : β' ∈ properPrefixSet m)
    (hα_ne : α ≠ []) (hα'_ne : α' ≠ []) (hβ'_ne : β' ≠ [])
    (hu : u ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (n + 1))
    (hv : v ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n) :
    ¬ List.BinomialEquiv 2 (α ++ sigmaExpand m u) (α' ++ sigmaExpand m v ++ β') := by
  have hulen : u.length = n + 1 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu
  have hvlen : v.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hv
  have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hulen
  let u' := u.dropLast
  let b := u.getLast hu_ne
  have hu_eq : u = u' ++ [b] := (List.dropLast_append_getLast hu_ne).symm
  have hu'len : u'.length = n := by
    have := congrArg List.length hu_eq
    simp only [List.length_append, List.length_singleton] at this; omega
  have hu'_mem : u' ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n := by
    obtain ⟨i, hi⟩ := hu
    refine ⟨i, ?_⟩
    have htake := congrArg (List.take n) hi
    rw [InfiniteWord.infSlice_take, Nat.min_eq_left (by omega : n ≤ n + 1), hu_eq,
      ← hu'len, List.take_left] at htake
    rwa [← hu'len]
  intro h2
  have h1_ab : List.BinomialEquiv 1 (α ++ sigmaWord m b) (α' ++ β') := by
    rw [List.binomialEquiv_one_iff_count_eq]
    intro x
    have hx := h2.count_eq (by omega) x
    rw [hu_eq, sigmaExpand_append, sigmaExpand_singleton] at hx
    simp only [List.count_append, count_sigmaExpand, count_sigmaWord, hu'len, hvlen] at hx ⊢
    omega
  obtain ⟨⟨a, ha⟩, hα_lt⟩ := hα
  obtain ⟨⟨a', ha'⟩, hα'_lt⟩ := hα'
  obtain ⟨⟨b', hb'⟩, hβ'_lt⟩ := hβ'
  have hα_arc := eq_cyclicArc_of_suffix_sigmaWord ha
  have hα'_arc := eq_cyclicArc_of_suffix_sigmaWord ha'
  have hα'_le : ∀ x, α'.count x ≤ 1 := count_le_one_of_infix_sigmaWord ha'.isInfix
  have hβ'_le : ∀ x, β'.count x ≤ 1 := count_le_one_of_infix_sigmaWord hb'.isInfix
  have hcnt_eq : ∀ x, α.count x + 1 = α'.count x + β'.count x := fun x ↦ by
    have := h1_ab.count_eq le_rfl x
    simpa [List.count_append, count_sigmaWord] using this
  have hα_pos : 0 < α.length := List.length_pos_of_ne_nil hα_ne
  have hα'_pos : 0 < α'.length := List.length_pos_of_ne_nil hα'_ne
  have hβ'_pos : 0 < β'.length := List.length_pos_of_ne_nil hβ'_ne
  have hα'_gt : α.length < α'.length := by
    have hlen_eq := h1_ab.length_eq le_rfl
    simp only [List.length_append, length_sigmaWord] at hlen_eq
    have : β'.length < m := hβ'_lt
    omega
  have hrew : α ++ sigmaExpand m u = α ++ sigmaExpand m u' ++ sigmaWord m b := by
    rw [hu_eq, sigmaExpand_append, sigmaExpand_singleton, List.append_assoc]
  let c : ZMod m := a - (α.length : ZMod m)
  let c' : ZMod m := a' - (α'.length : ZMod m)
  by_cases hcc' : c = c'
  · let d : ZMod m := a - 1
    let e : ZMod m := a
    have hde : d ≠ e := (ne_sub_one hm a).symm
    have hαd1 : α.count d = 1 := by
      rw [hα_arc, count_cyclicArc _ d hα_lt.le, ite_eq_left]
      have h1' : d - c = ((α.length - 1 : ℕ) : ZMod m) := by
        simp only [d, c]
        rw [Nat.cast_sub hα_pos, Nat.cast_one]; ring
      rw [h1', ZMod.val_natCast_of_lt (by omega)]; omega
    have hαe0 : α.count e = 0 := by
      rw [hα_arc, count_cyclicArc _ e hα_lt.le, ite_eq_right]
      have h1' : e - c = (α.length : ZMod m) := by simp only [e, c]; ring
      rw [h1', ZMod.val_natCast_of_lt hα_lt]; exact lt_irrefl _
    have hα'e1 : α'.count e = 1 := by
      rw [hα'_arc, show a' - (α'.length : ZMod m) = c from hcc'.symm,
        count_cyclicArc c e hα'_lt.le, ite_eq_left]
      have h1' : e - c = (α.length : ZMod m) := by simp only [e, c]; ring
      rw [h1', ZMod.val_natCast_of_lt hα_lt]; exact hα'_gt
    have hα'd1 : α'.count d = 1 := by
      have := hcnt_eq d; have := hα'_le d; have := hβ'_le d; omega
    have hβ'e0 : β'.count e = 0 := by have := hcnt_eq e; omega
    have hwb1 : 1 ≤ List.wordBinom (α ++ sigmaWord m b) [d, e] := by
      rw [List.wordBinom_pair_append, hαd1, count_sigmaWord]; omega
    have hwb2 : List.wordBinom (α' ++ β') [d, e] ≤ 1 := by
      rw [List.wordBinom_pair_append, hβ'e0, mul_zero, add_zero]
      have hβ'de0 : List.wordBinom β' [d, e] = 0 := by
        have := List.wordBinom_pair_add_swap β' hde; rw [hβ'e0, mul_zero] at this; omega
      have hα'de_le : List.wordBinom α' [d, e] ≤ 1 := by
        have := List.wordBinom_pair_add_swap α' hde; rw [hα'd1, hα'e1] at this; omega
      omega
    have hpair := (List.binomialEquiv_two_iff.mp h2).2 d e
    rw [hrew, wordBinom_pair_bordered_of_ne α u' (sigmaWord m b) hde,
      wordBinom_pair_bordered_of_ne α' v β' hde, hαd1, count_sigmaWord, hα'd1, hβ'e0,
      hu'len, hvlen] at hpair
    have hsum_v : ∑ x ∈ cyclicIoc m e d, v.count x ≤ n := by
      simpa [hvlen] using sum_count_le_length v (cyclicIoc m e d)
    have hsum_u' : 0 < ∑ x ∈ cyclicIoc m e d, u'.count x := by
      rw [cyclicIoc_self_sub_one hm a]
      have htot := sum_count_univ u'
      have hadd := Finset.add_sum_erase Finset.univ (fun x ↦ u'.count x) (Finset.mem_univ a)
      have hlt := count_lt_length_of_mem_language hm hn hu'_mem a
      omega
    omega
  · let e : ZMod m := c - 1
    have hec : e ≠ c := (ne_sub_one hm c).symm
    have hαc1 : α.count c = 1 := by
      rw [hα_arc, count_cyclicArc _ c hα_lt.le, sub_self, ZMod.val_zero, ite_eq_left hα_pos]
    have hα'c1 : α'.count c = 1 := by
      have := hcnt_eq c; have := hα'_le c; have := hβ'_le c; omega
    have hβ'c1 : β'.count c = 1 := by have := hcnt_eq c; have := hα'_le c; omega
    have hcc'_pos : 0 < (c - c').val := Nat.pos_of_ne_zero fun h0 ↦
      hcc' (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (c - c'), h0, Nat.cast_zero]))
    have hcc'_lt : (c - c').val < α'.length := by
      rw [hα'_arc, count_cyclicArc c' c hα'_lt.le] at hα'c1
      by_contra h
      rw [ite_eq_right h] at hα'c1
      omega
    have hec'_val : (e - c').val = (c - c').val - 1 := by
      have h1' : e - c' = (((c - c').val - 1 : ℕ) : ZMod m) := by
        rw [Nat.cast_sub hcc'_pos, ZMod.natCast_zmod_val, Nat.cast_one]; simp only [e]; ring
      rw [h1', ZMod.val_natCast_of_lt (by have := ZMod.val_lt (c - c'); omega)]
    have hα'e1 : α'.count e = 1 := by
      rw [hα'_arc, count_cyclicArc c' e hα'_lt.le, hec'_val, ite_eq_left (by omega)]
    have hαe0 : α.count e = 0 := by
      rw [hα_arc, count_cyclicArc c e hα_lt.le, ite_eq_right]
      have h1' : e - c = ((m - 1 : ℕ) : ZMod m) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self, Nat.cast_one]; simp only [e]; ring
      rw [h1', ZMod.val_natCast_of_lt (by omega)]; omega
    have hα'ec1 : List.wordBinom α' [e, c] = 1 := by
      rw [hα'_arc, wordBinom_pair_cyclicArc c' hα'_lt.le hec, hec'_val, ite_eq_left (by omega)]
    have hwb1 : List.wordBinom (α ++ sigmaWord m b) [e, c] ≤ 1 := by
      rw [List.wordBinom_pair_append, hαe0, zero_mul, add_zero]
      have hαec0 : List.wordBinom α [e, c] = 0 := by
        have := List.wordBinom_pair_add_swap α hec; rw [hαe0, zero_mul] at this; omega
      have hsig_le : List.wordBinom (sigmaWord m b) [e, c] ≤ 1 := by
        rw [wordBinom_pair_sigmaWord b hec]; split_ifs <;> omega
      omega
    have hwb2 : 2 ≤ List.wordBinom (α' ++ β') [e, c] := by
      rw [List.wordBinom_pair_append, hα'ec1, hα'e1, hβ'c1]; omega
    have hstrict := wordBinom_bordered_gt_of_step (α := α') (β := β') (α' := α)
      (β' := sigmaWord m b) (u := v) (u' := u') (hvlen.trans hu'len.symm) hec (by omega)
      (by rw [hα'e1, hβ'c1, hαe0, count_sigmaWord])
    have hpair := (List.binomialEquiv_two_iff.mp h2).2 e c
    rw [hrew] at hpair
    omega

/-- For nonempty $(\alpha, \beta), (\alpha', \beta') \in \mathcal{S} \times \mathcal{P}$ and any
$u \in \mathcal{F}_{\mathbf{t}_m}(n + 1)$, $v \in \mathcal{F}_{\mathbf{t}_m}(n)$ ($m \ge 2$,
$n \ge 3$), $\alpha \sigma_m(u) \beta \not\sim_2 \alpha' \sigma_m(v) \beta'$. -/
theorem not_bordered_binomialEquiv_two_succ [NeZero m] (hm : 2 ≤ m) {n : ℕ} (hn : 3 ≤ n)
    {α β α' β' u v : List (ZMod m)}
    (hα : α ∈ properSuffixSet m) (hβ : β ∈ properPrefixSet m)
    (hα' : α' ∈ properSuffixSet m) (hβ' : β' ∈ properPrefixSet m)
    (hα_ne : α ≠ []) (hβ_ne : β ≠ []) (hα'_ne : α' ≠ []) (hβ'_ne : β' ≠ [])
    (hu : u ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (n + 1))
    (hv : v ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n) :
    ¬ List.BinomialEquiv 2 (α ++ sigmaExpand m u ++ β) (α' ++ sigmaExpand m v ++ β') := by
  have hulen : u.length = n + 1 := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu
  have hvlen : v.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hv
  have hα'_pos : 0 < α'.length := List.length_pos_of_ne_nil hα'_ne
  have hβ'_pos : 0 < β'.length := List.length_pos_of_ne_nil hβ'_ne
  intro h2
  have hcnt_eq : ∀ x, α.count x + β.count x + 1 = α'.count x + β'.count x := fun x ↦ by
    have hx := h2.count_eq (by omega) x
    simp only [List.count_append, count_sigmaExpand, hulen, hvlen] at hx
    omega
  obtain ⟨⟨a, ha⟩, hα_lt⟩ := hα
  obtain ⟨⟨b, hb⟩, hβ_lt⟩ := hβ
  obtain ⟨⟨a', ha'⟩, hα'_lt⟩ := hα'
  obtain ⟨⟨b', hb'⟩, hβ'_lt⟩ := hβ'
  have hα_le : ∀ x, α.count x ≤ 1 := count_le_one_of_infix_sigmaWord ha.isInfix
  have hβ_le : ∀ x, β.count x ≤ 1 := count_le_one_of_infix_sigmaWord hb.isInfix
  have hα'_le : ∀ x, α'.count x ≤ 1 := count_le_one_of_infix_sigmaWord ha'.isInfix
  have hβ'_le : ∀ x, β'.count x ≤ 1 := count_le_one_of_infix_sigmaWord hb'.isInfix
  have hdisj : ∀ x, α.count x + β.count x ≤ 1 := fun x ↦ by
    have := hcnt_eq x; have := hα'_le x; have := hβ'_le x; omega
  let d := α.head hα_ne
  let e := β.head hβ_ne
  have hαd1 : α.count d = 1 := by
    have h1 : 0 < α.count d := List.count_pos_iff.mpr (List.head_mem hα_ne)
    have h2' := hα_le d
    omega
  have hβe1 : β.count e = 1 := by
    have h1 : 0 < β.count e := List.count_pos_iff.mpr (List.head_mem hβ_ne)
    have h2' := hβ_le e
    omega
  have hde : d ≠ e := by
    intro hdeq
    have h1' := hdisj e
    rw [hdeq] at hαd1
    omega
  have hα'd1 : α'.count d = 1 := by have := hcnt_eq d; have := hα'_le d; have := hβ'_le d; omega
  have hβ'd1 : β'.count d = 1 := by have := hcnt_eq d; have := hα'_le d; have := hβ'_le d; omega
  have hα'e1 : α'.count e = 1 := by have := hcnt_eq e; have := hα'_le e; have := hβ'_le e; omega
  have hβ'e1 : β'.count e = 1 := by have := hcnt_eq e; have := hα'_le e; have := hβ'_le e; omega
  have hwb_de_ge : 1 ≤ List.wordBinom (α ++ β) [d, e] := by
    rw [List.wordBinom_pair_append, hαd1, hβe1]; omega
  have hwb'_le : ∀ x y, x ≠ y → List.wordBinom (α' ++ β') [x, y] ≤ 3 := by
    intro x y hxy
    rw [List.wordBinom_pair_append]
    have h1' : List.wordBinom α' [x, y] ≤ 1 := by
      have := List.wordBinom_pair_add_swap α' hxy
      have := Nat.mul_le_mul (hα'_le x) (hα'_le y); omega
    have h2' : List.wordBinom β' [x, y] ≤ 1 := by
      have := List.wordBinom_pair_add_swap β' hxy
      have := Nat.mul_le_mul (hβ'_le x) (hβ'_le y); omega
    have h3' := Nat.mul_le_mul (hα'_le x) (hβ'_le y)
    omega
  by_cases hlt3 : List.wordBinom (α' ++ β') [d, e] < 3
  · have hpair := (List.binomialEquiv_two_iff.mp h2).2 d e
    rw [wordBinom_pair_bordered_of_ne α u β hde, wordBinom_pair_bordered_of_ne α' v β' hde,
      hulen, hvlen, hαd1, hβe1, hα'd1, hβ'e1, Nat.choose_succ_succ,
      show Nat.succ 1 = 2 from rfl, Nat.choose_one_right] at hpair
    have hsum_v : ∑ x ∈ cyclicIoc m e d, v.count x ≤ n := by
      simpa [hvlen] using sum_count_le_length v (cyclicIoc m e d)
    omega
  · have heq3 : List.wordBinom (α' ++ β') [d, e] = 3 := by have := hwb'_le d e hde; omega
    have hexp' : List.wordBinom (α' ++ β') [d, e] =
        List.wordBinom α' [d, e] + α'.count d * β'.count e + List.wordBinom β' [d, e] :=
      List.wordBinom_pair_append α' β' d e
    have hα'de1 : List.wordBinom α' [d, e] = 1 := by
      have h1' : List.wordBinom α' [d, e] ≤ 1 := by
        have := List.wordBinom_pair_add_swap α' hde
        have := Nat.mul_le_mul (hα'_le d) (hα'_le e); omega
      have h2' : List.wordBinom β' [d, e] ≤ 1 := by
        have := List.wordBinom_pair_add_swap β' hde
        have := Nat.mul_le_mul (hβ'_le d) (hβ'_le e); omega
      rw [hα'd1, hβ'e1, mul_one] at hexp'; omega
    have hβ'de1 : List.wordBinom β' [d, e] = 1 := by
      have h1' : List.wordBinom α' [d, e] ≤ 1 := by
        have := List.wordBinom_pair_add_swap α' hde
        have := Nat.mul_le_mul (hα'_le d) (hα'_le e); omega
      have h2' : List.wordBinom β' [d, e] ≤ 1 := by
        have := List.wordBinom_pair_add_swap β' hde
        have := Nat.mul_le_mul (hβ'_le d) (hβ'_le e); omega
      rw [hα'd1, hβ'e1, mul_one] at hexp'; omega
    have hab_cov : ∀ x ∈ cyclicIcc m d e, α.count x + β.count x = 1 := by
      intro x hx
      have h1' := count_eq_one_of_mem_cyclicIcc ha'.isInfix hde hα'de1 hx
      have h2' := count_eq_one_of_mem_cyclicIcc hb'.isInfix hde hβ'de1 hx
      have := hcnt_eq x; omega
    let y : ZMod m := a - 1
    let z : ZMod m := a
    have hyz : y ≠ z := (ne_sub_one hm a).symm
    have hα_arc := eq_cyclicArc_of_suffix_sigmaWord ha
    have hαy1 : α.count y = 1 := by
      rw [hα_arc, count_cyclicArc _ y hα_lt.le, ite_eq_left]
      have hα_pos : 0 < α.length := List.length_pos_of_ne_nil hα_ne
      have h1' : y - (a - (α.length : ZMod m)) = ((α.length - 1 : ℕ) : ZMod m) := by
        rw [Nat.cast_sub hα_pos, Nat.cast_one]; simp only [y]; ring
      rw [h1', ZMod.val_natCast_of_lt (by omega)]; omega
    have hαz0 : α.count z = 0 := by
      rw [hα_arc, count_cyclicArc _ z hα_lt.le, ite_eq_right]
      have h1' : z - (a - (α.length : ZMod m)) = (α.length : ZMod m) := by simp only [z]; ring
      rw [h1', ZMod.val_natCast_of_lt hα_lt]; exact lt_irrefl _
    have hz_mem : z ∈ cyclicIcc m d e := by
      rw [mem_cyclicIcc_iff]
      let s := a - (α.length : ZMod m)
      have hds_lt : (d - s).val < α.length := by
        rw [hα_arc, count_cyclicArc s d hα_lt.le] at hαd1
        by_contra h
        rw [ite_eq_right h] at hαd1
        omega
      have hes_ge : α.length ≤ (e - s).val := by
        have hαe0 : α.count e = 0 := by have := hdisj e; omega
        rw [hα_arc, count_cyclicArc s e hα_lt.le] at hαe0
        by_contra h
        have hlt : (e - s).val < α.length := Nat.lt_of_not_ge h
        rw [ite_eq_left hlt] at hαe0
        omega
      have hzd : (z - d).val = α.length - (d - s).val := by
        have h1' : z - d = ((α.length - (d - s).val : ℕ) : ZMod m) := by
          rw [Nat.cast_sub hds_lt.le, ZMod.natCast_zmod_val]; simp only [z, s]; ring
        rw [h1', ZMod.val_natCast_of_lt (by omega)]
      have hed : (e - d).val = (e - s).val - (d - s).val := by
        have h1' : e - d = (((e - s).val - (d - s).val : ℕ) : ZMod m) := by
          rw [Nat.cast_sub (by omega : (d - s).val ≤ (e - s).val),
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        rw [h1', ZMod.val_natCast_of_lt (by have := ZMod.val_lt (e - s); omega)]
      rw [hzd, hed]; omega
    have hβz1 : β.count z = 1 := by have := hab_cov z hz_mem; omega
    have hwb_yz_ge : 1 ≤ List.wordBinom (α ++ β) [y, z] := by
      rw [List.wordBinom_pair_append, hαy1, hβz1]; omega
    have hpair := (List.binomialEquiv_two_iff.mp h2).2 y z
    rw [wordBinom_pair_bordered_of_ne α u β hyz, wordBinom_pair_bordered_of_ne α' v β' hyz,
      hulen, hvlen, hαy1, hβz1, Nat.choose_succ_succ,
      show Nat.succ 1 = 2 from rfl, Nat.choose_one_right] at hpair
    have hsum_v : ∑ x ∈ cyclicIoc m z y, v.count x ≤ n := by
      simpa [hvlen] using sum_count_le_length v (cyclicIoc m z y)
    have hsum_u : 0 < ∑ x ∈ cyclicIoc m z y, u.count x := by
      rw [cyclicIoc_self_sub_one hm a]
      have htot := sum_count_univ u
      have hadd := Finset.add_sum_erase Finset.univ (fun x ↦ u.count x) (Finset.mem_univ a)
      have hlt := count_lt_length_of_mem_language hm (by omega : 3 ≤ n + 1) hu a
      omega
    have hα'β'_le : α'.count y + β'.count z ≤ 2 := by
      have := hα'_le y; have := hβ'_le z; omega
    have hwb'_yz := hwb'_le y z hyz
    have hmul_le : n * (α'.count y + β'.count z) ≤ n * 2 := Nat.mul_le_mul_left n hα'β'_le
    omega

/-- Characterization of $2$-binomial equivalence of bordered factors of $\mathbf{t}_m$ ($m \ge 3$):
for $u = \alpha \sigma_m(u') \beta$ and $v = \alpha' \sigma_m(v') \beta'$ occurring as factors of
$\mathbf{t}_m$ with $(\alpha, \beta), (\alpha', \beta') \in \mathcal{S} \times \mathcal{P}$ and
$\min\{|u'|, |v'|\} \ge 3$, $u \sim_2 v$ holds if and only if $\alpha = \alpha'$, $\beta = \beta'$,
and $u' \sim_1 v'$. -/
theorem bordered_binomialEquiv_two_iff [NeZero m] (hm : 3 ≤ m)
    {α β α' β' u' v' : List (ZMod m)}
    (hα : α ∈ properSuffixSet m) (hβ : β ∈ properPrefixSet m)
    (hα' : α' ∈ properSuffixSet m) (hβ' : β' ∈ properPrefixSet m)
    (hu_fac : α ++ sigmaExpand m u' ++ β ∈ InfiniteWord.oneSidedWordFactors (word m))
    (hv_fac : α' ++ sigmaExpand m v' ++ β' ∈ InfiniteWord.oneSidedWordFactors (word m))
    (hu'_len : 3 ≤ u'.length) (hv'_len : 3 ≤ v'.length) :
    List.BinomialEquiv 2 (α ++ sigmaExpand m u' ++ β) (α' ++ sigmaExpand m v' ++ β') ↔
      α = α' ∧ β = β' ∧ List.BinomialEquiv 1 u' v' := by
  have hm2 : 2 ≤ m := by omega
  refine ⟨fun h2 ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ h1 ▸ h2 ▸ bordered_binomialEquiv_two_of_eq hm2 h3⟩
  have hu'_mem : u' ∈ InfiniteWord.oneSidedLanguageOfLength (word m) u'.length :=
    mem_language_of_append_sigmaExpand_mem_language hm2 (by omega) hu_fac
  have hv'_mem : v' ∈ InfiniteWord.oneSidedLanguageOfLength (word m) v'.length :=
    mem_language_of_append_sigmaExpand_mem_language hm2 (by omega) hv_fac
  have hlen_eq :
      (α ++ sigmaExpand m u' ++ β).length = (α' ++ sigmaExpand m v' ++ β').length :=
    h2.length_eq (by omega)
  simp only [List.length_append, length_sigmaExpand] at hlen_eq
  have hα_lt := hα.2
  have hβ_lt := hβ.2
  have hα'_lt := hα'.2
  have hβ'_lt := hβ'.2
  have hdiff : u'.length = v'.length ∨ u'.length = v'.length + 1 ∨ v'.length = u'.length + 1 := by
    by_contra h
    push Not at h
    rcases lt_or_gt_of_ne h.1 with hlt | hgt
    · have : u'.length + 2 ≤ v'.length := by omega
      have : m * (u'.length + 2) ≤ m * v'.length := Nat.mul_le_mul_left m this
      nlinarith
    · have : v'.length + 2 ≤ u'.length := by omega
      have : m * (v'.length + 2) ≤ m * u'.length := Nat.mul_le_mul_left m this
      nlinarith
  have no_succ : ∀ {a₁ b₁ a₂ b₂ w₁ w₂ : List (ZMod m)},
      a₁ ∈ properSuffixSet m → b₁ ∈ properPrefixSet m →
      a₂ ∈ properSuffixSet m → b₂ ∈ properPrefixSet m →
      w₁ ∈ InfiniteWord.oneSidedLanguageOfLength (word m) (w₂.length + 1) →
      w₂ ∈ InfiniteWord.oneSidedLanguageOfLength (word m) w₂.length →
      3 ≤ w₂.length →
      List.BinomialEquiv 2 (a₁ ++ sigmaExpand m w₁ ++ b₁) (a₂ ++ sigmaExpand m w₂ ++ b₂) →
      False := by
    intro a₁ b₁ a₂ b₂ w₁ w₂ ha₁ hb₁ ha₂ hb₂ hw₁ hw₂ hw₂len hsim
    have hl := hsim.length_eq (by omega)
    simp only [List.length_append, length_sigmaExpand] at hl
    have hw₁len : w₁.length = w₂.length + 1 :=
      InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hw₁
    have ha₂_ne : a₂ ≠ [] := by
      intro h; simp only [h, List.length_nil, zero_add] at hl
      have := hb₂.2; nlinarith
    have hb₂_ne : b₂ ≠ [] := by
      intro h; simp only [h, List.length_nil, add_zero] at hl
      have := ha₂.2; nlinarith
    by_cases ha₁0 : a₁ = []
    · by_cases hb₁0 : b₁ = []
      · rw [ha₁0, hb₁0, List.nil_append, List.append_nil] at hsim
        exact not_bordered_binomialEquiv_two_sigmaExpand
          hm2 hw₂len ha₂ hb₂ ha₂_ne hb₂_ne hw₂ hw₁ hsim.symm
      · rw [ha₁0, List.nil_append] at hsim
        exact not_sigmaExpand_append_binomialEquiv_two
          hm2 hw₂len hb₁ ha₂ hb₂ hb₁0 ha₂_ne hb₂_ne hw₁ hw₂ hsim
    · by_cases hb₁0 : b₁ = []
      · rw [hb₁0, List.append_nil] at hsim
        exact not_prepend_sigmaExpand_binomialEquiv_two
          hm2 hw₂len ha₁ ha₂ hb₂ ha₁0 ha₂_ne hb₂_ne hw₁ hw₂ hsim
      · exact not_bordered_binomialEquiv_two_succ
          hm2 hw₂len ha₁ hb₁ ha₂ hb₂ ha₁0 hb₁0 ha₂_ne hb₂_ne hw₁ hw₂ hsim
  rcases hdiff with heq | hsucc | hpred
  · by_cases hab0 : α.length + β.length = 0
    · rw [heq] at hlen_eq
      have hα_nil : α = [] := List.length_eq_zero_iff.mp (by omega)
      have hβ_nil : β = [] := List.length_eq_zero_iff.mp (by omega)
      have hα'_nil : α' = [] := List.length_eq_zero_iff.mp (by omega)
      have hβ'_nil : β' = [] := List.length_eq_zero_iff.mp (by omega)
      subst hα_nil; subst hβ_nil; subst hα'_nil; subst hβ'_nil
      simp only [List.nil_append, List.append_nil] at h2
      exact ⟨rfl, rfl, (sigmaExpand_binomialEquiv_two_iff hm2 u' v').mp h2⟩
    · have hne_ab : 1 ≤ α.length + β.length := by omega
      by_cases hab2 : List.BinomialEquiv 2 (α ++ β) (α' ++ β')
      · exact eq_of_bordered_binomialEquiv_two_of_border_equiv hm2 hu'_len hα hβ hα' hβ' hne_ab
          hu'_mem (heq ▸ hv'_mem) h2 hab2
      · exact absurd h2
          (not_bordered_binomialEquiv_two_of_not_border_equiv hα hβ hα' hβ' hab2 heq)
  · exact absurd h2 (no_succ hα hβ hα' hβ' (hsucc ▸ hu'_mem) hv'_mem hv'_len)
  · exact absurd h2.symm (no_succ hα' hβ' hα hβ (hpred ▸ hv'_mem) hu'_mem hu'_len)

end PropositionsPartTwo

end Papers.arxiv_2112_05347
