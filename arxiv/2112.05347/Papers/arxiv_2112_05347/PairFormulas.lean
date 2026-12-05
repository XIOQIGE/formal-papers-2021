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

public import Papers.arxiv_2112_05347.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pair-Binomial Formulas and First Bordered $2$-Binomial Propositions

This module establishes the scattered-subword pair formulas for expanded words $\sigma_m(u)$ and
bordered words $\alpha \sigma_m(u) \beta$, together with Propositions 1 and 2 of Section 3.2.

## Main declarations

- `Papers.arxiv_2112_05347.wordBinom_pair_sigmaExpand`: equation `\eqref{u:ab}`,
  $\binom{\sigma_m(u)}{cd} = \binom{|u|}{2} + \sum_{x \in (d, c]} |u|_x$ ($c \ne d$).
- `Papers.arxiv_2112_05347.wordBinom_pair_bordered`: equation `\eqref{alpha:beta:c:d}`,
  $\binom{\alpha\sigma_m(u)\beta}{cd} = \binom{\alpha\beta}{cd} + |u|(|\alpha|_c + |\beta|_d) +
  \binom{\sigma_m(u)}{cd}$.
- `Papers.arxiv_2112_05347.sigmaExpand_binomialEquiv_two_iff`: Proposition `\label{0:0}`.
- `Papers.arxiv_2112_05347.eq_of_bordered_binomialEquiv_two_aux`,
  `Papers.arxiv_2112_05347.eq_of_bordered_binomialEquiv_two_of_border_equiv`: Proposition
  `\label{a:b:1}`.
- `Papers.arxiv_2112_05347.wordBinom_bordered_gt_of_step`: inequality `\eqref{prop:4-1}`.
- `Papers.arxiv_2112_05347.not_bordered_binomialEquiv_two_of_not_border_equiv`: Proposition
  `\label{a:b:2}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.05347`):
- §3.2 equations `\eqref{u:ab}` and `\eqref{alpha:beta:c:d}` (lines 348–372):
  `wordBinom_pair_sigmaExpand`, `wordBinom_pair_bordered`.
- §3.2 Proposition `\label{0:0}` (lines 397–414): `sigmaExpand_binomialEquiv_two_iff`.
- §3.2 Proposition `\label{a:b:1}` (lines 415–460):
  `eq_of_bordered_binomialEquiv_two_of_border_equiv`.
- §3.2 Proposition `\label{a:b:2}` (lines 461–504):
  `not_bordered_binomialEquiv_two_of_not_border_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_05347

section PairFormulas

variable {m : ℕ}

/-- For $c \ne d$ in $\mathbb{Z}/m\mathbb{Z}$ and any word $u \in \Sigma_m^*$,
$\binom{\sigma_m(u)}{[c, d]} = \binom{|u|}{2} + \sum_{x \in (d, c]} |u|_x$. -/
theorem wordBinom_pair_sigmaExpand [NeZero m] (u : List (ZMod m)) {c d : ZMod m} (hcd : c ≠ d) :
    List.wordBinom (sigmaExpand m u) [c, d] =
      u.length.choose 2 + ∑ x ∈ cyclicIoc m d c, u.count x := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [sigmaExpand_cons, List.wordBinom_pair_append, wordBinom_pair_sigmaWord a hcd,
      count_sigmaWord, count_sigmaExpand, ih, List.length_cons, Nat.choose_succ_succ,
      Nat.choose_one_right, one_mul]
    have hsum : ∑ x ∈ cyclicIoc m d c, (a :: u).count x =
        (∑ x ∈ cyclicIoc m d c, u.count x) + if a ∈ cyclicIoc m d c then 1 else 0 := by
      have hite : (if a ∈ cyclicIoc m d c then (1 : ℕ) else 0) =
          ∑ x ∈ cyclicIoc m d c, if a == x then 1 else 0 := by
        simp [beq_iff_eq]
      rw [hite, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [List.count_cons]
    rw [hsum]
    ring

/-- Sum of letter counts over any subset $S \subseteq \mathbb{Z}/m\mathbb{Z}$ is at most $|u|$. -/
theorem sum_count_le_length [NeZero m] (u : List (ZMod m)) (S : Finset (ZMod m)) :
    ∑ x ∈ S, u.count x ≤ u.length := by
  rw [← sum_count_univ u]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- For $c = d$, $\binom{\sigma_m(u)}{[c, c]} = \binom{|u|}{2}$. -/
theorem wordBinom_pair_self_sigmaExpand [NeZero m] (u : List (ZMod m)) (c : ZMod m) :
    List.wordBinom (sigmaExpand m u) [c, c] = u.length.choose 2 := by
  rw [List.wordBinom_pair_self, count_sigmaExpand]

/-- For all $\alpha, u, \beta \in \Sigma_m^*$ and all $c, d \in \Sigma_m$ (including $c = d$),
$\binom{\alpha \sigma_m(u) \beta}{[c, d]} = \binom{\alpha\beta}{[c, d]} +
  |u|(|\alpha|_c + |\beta|_d) + \binom{\sigma_m(u)}{[c, d]}$. -/
theorem wordBinom_pair_bordered [NeZero m] (α u β : List (ZMod m)) (c d : ZMod m) :
    List.wordBinom (α ++ sigmaExpand m u ++ β) [c, d] =
      List.wordBinom (α ++ β) [c, d] + u.length * (α.count c + β.count d) +
        List.wordBinom (sigmaExpand m u) [c, d] := by
  rw [List.wordBinom_pair_append, List.wordBinom_pair_append, List.wordBinom_pair_append,
    List.count_append, count_sigmaExpand, count_sigmaExpand]
  ring

/-- Expanded pair-binomial formula for a bordered word $\alpha \sigma_m(u) \beta$ when $c \ne d$:
$\binom{\alpha \sigma_m(u) \beta}{[c, d]} = \binom{\alpha\beta}{[c, d]} +
  |u|(|\alpha|_c + |\beta|_d) + \binom{|u|}{2} + \sum_{x \in (d, c]} |u|_x$. -/
theorem wordBinom_pair_bordered_of_ne [NeZero m] (α u β : List (ZMod m))
    {c d : ZMod m} (hcd : c ≠ d) :
    List.wordBinom (α ++ sigmaExpand m u ++ β) [c, d] =
      List.wordBinom (α ++ β) [c, d] + u.length * (α.count c + β.count d) +
        u.length.choose 2 + ∑ x ∈ cyclicIoc m d c, u.count x := by
  rw [wordBinom_pair_bordered, wordBinom_pair_sigmaExpand u hcd]
  ring

/-- The singleton half-open cyclic interval $(c - 1, c] = \{c\}$ for $m \ge 2$. -/
theorem cyclicIoc_sub_one [NeZero m] (hm : 2 ≤ m) (c : ZMod m) :
    cyclicIoc m (c - 1) c = {c} := by
  ext x
  simp only [mem_cyclicIoc_iff, Finset.mem_singleton]
  have h1 : c - (c - 1) = (1 : ZMod m) := by ring
  have hval1 : (1 : ZMod m).val = 1 := ZMod.val_one'' (by omega)
  rw [h1, hval1]
  constructor
  · rintro ⟨hne, hle⟩
    have hpos : 0 < (x - (c - 1)).val := Nat.pos_of_ne_zero fun h0 ↦
      hne (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (x - (c - 1)), h0, Nat.cast_zero]))
    have hv1 : (x - (c - 1)).val = 1 := by omega
    have hxeq : x - (c - 1) = 1 := by
      rw [← ZMod.natCast_zmod_val (x - (c - 1)), hv1, Nat.cast_one]
    have := congrArg (fun z ↦ z + (c - 1)) hxeq
    simpa [sub_add_cancel, add_comm] using this
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro h
      have h0 : (1 : ZMod m) = 0 := by
        have := congrArg (fun z ↦ z - (x - 1)) h
        simpa [sub_sub_cancel] using this
      have := congrArg ZMod.val h0
      rw [hval1, ZMod.val_zero] at this
      omega
    · rw [h1, hval1]

/-- Complementary half-open cyclic interval $(c, c - 1] = \mathrm{univ} \setminus \{c\}$ for
$m \ge 2$. -/
theorem cyclicIoc_self_sub_one [NeZero m] (hm : 2 ≤ m) (c : ZMod m) :
    cyclicIoc m c (c - 1) = Finset.univ.erase c := by
  ext x
  simp only [mem_cyclicIoc_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  have hcm1 : (c - 1 - c).val = m - 1 := by
    have heq : c - 1 - c = ((m - 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), ZMod.natCast_self, Nat.cast_one]; ring
    rw [heq, ZMod.val_natCast_of_lt (by omega)]
  rw [hcm1]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, by have := ZMod.val_lt (x - c); omega⟩⟩

/-- Distinct consecutive letters: $c \ne c - 1$ in $\mathbb{Z}/m\mathbb{Z}$ for $m \ge 2$. -/
theorem ne_sub_one (hm : 2 ≤ m) (c : ZMod m) : c ≠ c - 1 := by
  intro h
  have h1 : (1 : ZMod m) = 0 := by
    have := congrArg (fun z ↦ c - z) h
    simpa [sub_self, sub_sub_cancel] using this.symm
  have := congrArg ZMod.val h1
  rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
  omega

/-- Distinct consecutive letters: $c \ne c + 1$ in $\mathbb{Z}/m\mathbb{Z}$ for $m \ge 2$. -/
theorem ne_add_one (hm : 2 ≤ m) (c : ZMod m) : c ≠ c + 1 := by
  intro h
  exact ne_sub_one hm (c + 1) (by simpa [add_sub_cancel_right] using h.symm)

end PairFormulas

section PropositionsPartOne

variable {m : ℕ}

/-- For $m \ge 2$ and all $u', v' \in \Sigma_m^*$,
$\sigma_m(u') \sim_2 \sigma_m(v') \iff u' \sim_1 v'$. -/
theorem sigmaExpand_binomialEquiv_two_iff [NeZero m] (hm : 2 ≤ m) (u' v' : List (ZMod m)) :
    List.BinomialEquiv 2 (sigmaExpand m u') (sigmaExpand m v') ↔
      List.BinomialEquiv 1 u' v' := by
  constructor
  · intro h
    have hlen_exp : (sigmaExpand m u').length = (sigmaExpand m v').length :=
      h.length_eq (by omega)
    simp only [length_sigmaExpand] at hlen_exp
    have hlen : u'.length = v'.length := Nat.eq_of_mul_eq_mul_left (by omega) hlen_exp
    rw [List.binomialEquiv_one_iff_count_eq]
    intro c
    have hpair := (List.binomialEquiv_two_iff.mp h).2 c (c - 1)
    rw [wordBinom_pair_sigmaExpand u' (ne_sub_one hm c),
      wordBinom_pair_sigmaExpand v' (ne_sub_one hm c),
      cyclicIoc_sub_one hm c, Finset.sum_singleton, Finset.sum_singleton, hlen] at hpair
    exact Nat.add_left_cancel hpair
  · intro h
    have hlen : u'.length = v'.length := h.length_eq le_rfl
    rw [List.binomialEquiv_two_iff]
    refine ⟨fun a ↦ by simp [hlen], fun c d ↦ ?_⟩
    by_cases hcd : c = d
    · subst hcd
      rw [wordBinom_pair_self_sigmaExpand, wordBinom_pair_self_sigmaExpand, hlen]
    · rw [wordBinom_pair_sigmaExpand u' hcd, wordBinom_pair_sigmaExpand v' hcd, hlen]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ h.count_eq le_rfl x

/-- Shared length-preserving congruence: if $\alpha = \alpha'$, $\beta = \beta'$, and
$u' \sim_1 v'$, then $\alpha \sigma_m(u') \beta \sim_2 \alpha' \sigma_m(v') \beta'$. -/
theorem bordered_binomialEquiv_two_of_eq [NeZero m] (hm : 2 ≤ m) {α β u' v' : List (ZMod m)}
    (huv : List.BinomialEquiv 1 u' v') :
    List.BinomialEquiv 2 (α ++ sigmaExpand m u' ++ β) (α ++ sigmaExpand m v' ++ β) :=
  ((List.BinomialEquiv.refl 2 α).append
    ((sigmaExpand_binomialEquiv_two_iff hm u' v').mpr huv)).append (List.BinomialEquiv.refl 2 β)

/-- Assuming $|u|_c < |u|$ and $|v|_c < |v|$ for all $c$ (with $|u| = |v| > 0$,
$(\alpha, \beta), (\alpha', \beta') \in \mathcal{S} \times \mathcal{P}$, and
$|\alpha| + |\beta| \ge 1$), $\alpha \sigma_m(u) \beta \sim_2 \alpha' \sigma_m(v) \beta'$
and $\alpha \beta \sim_2 \alpha' \beta'$ imply $\alpha = \alpha'$, $\beta = \beta'$, and
$u \sim_1 v$. -/
theorem eq_of_bordered_binomialEquiv_two_aux [NeZero m] (hm : 2 ≤ m)
    {α β α' β' u v : List (ZMod m)}
    (hα : α ∈ properSuffixSet m) (hβ : β ∈ properPrefixSet m)
    (hα' : α' ∈ properSuffixSet m) (hβ' : β' ∈ properPrefixSet m)
    (hne_ab : 1 ≤ α.length + β.length)
    (hlen : u.length = v.length) (hu_pos : 0 < u.length)
    (hu_lt : ∀ c : ZMod m, u.count c < u.length)
    (hv_lt : ∀ c : ZMod m, v.count c < v.length)
    (h2 : List.BinomialEquiv 2 (α ++ sigmaExpand m u ++ β) (α' ++ sigmaExpand m v ++ β'))
    (hab2 : List.BinomialEquiv 2 (α ++ β) (α' ++ β')) :
    α = α' ∧ β = β' ∧ List.BinomialEquiv 1 u v := by
  have huv1 : List.BinomialEquiv 1 u v := by
    rw [List.binomialEquiv_one_iff_count_eq]
    intro c
    have hpair := (List.binomialEquiv_two_iff.mp h2).2 c (c - 1)
    have hab_pair := (List.binomialEquiv_two_iff.mp hab2).2 c (c - 1)
    rw [wordBinom_pair_bordered_of_ne α u β (ne_sub_one hm c),
      wordBinom_pair_bordered_of_ne α' v β' (ne_sub_one hm c),
      cyclicIoc_sub_one hm c, Finset.sum_singleton, Finset.sum_singleton, hab_pair, hlen] at hpair
    have huc : u.count c < v.length := hlen ▸ hu_lt c
    have hvc : v.count c < v.length := hv_lt c
    have hmod : v.length * (α.count c + β.count (c - 1)) + u.count c =
        v.length * (α'.count c + β'.count (c - 1)) + v.count c := by omega
    have hrem := congrArg (· % v.length) hmod
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt huc, Nat.mod_eq_of_lt hvc] at hrem
    exact hrem
  have hsig : List.BinomialEquiv 2 (sigmaExpand m u) (sigmaExpand m v) :=
    (sigmaExpand_binomialEquiv_two_iff hm u v).mpr huv1
  have hsum_eq : ∀ c d : ZMod m, α.count c + β.count d = α'.count c + β'.count d := by
    intro c d
    have hpair := (List.binomialEquiv_two_iff.mp h2).2 c d
    have hab_pair := (List.binomialEquiv_two_iff.mp hab2).2 c d
    have hsig_pair := (List.binomialEquiv_two_iff.mp hsig).2 c d
    rw [wordBinom_pair_bordered, wordBinom_pair_bordered, hab_pair, hsig_pair, hlen] at hpair
    have hv_pos : 0 < v.length := hlen ▸ hu_pos
    exact Nat.eq_of_mul_eq_mul_left hv_pos (by omega)
  obtain ⟨⟨a, ha⟩, hα_lt⟩ := hα
  obtain ⟨⟨b, hb⟩, hβ_lt⟩ := hβ
  obtain ⟨⟨a', ha'⟩, hα'_lt⟩ := hα'
  obtain ⟨⟨b', hb'⟩, hβ'_lt⟩ := hβ'
  have hα_cnt_le : ∀ c, α.count c ≤ 1 := count_le_one_of_infix_sigmaWord ha.isInfix
  have hβ_cnt_le : ∀ d, β.count d ≤ 1 := count_le_one_of_infix_sigmaWord hb.isInfix
  have hα'_cnt_le : ∀ c, α'.count c ≤ 1 := count_le_one_of_infix_sigmaWord ha'.isInfix
  have hβ'_cnt_le : ∀ d, β'.count d ≤ 1 := count_le_one_of_infix_sigmaWord hb'.isInfix
  have hαβ_eq : α = α' ∧ β = β' := by
    by_cases hα0 : α.length = 0
    · have hα_nil : α = [] := List.length_eq_zero_iff.mp hα0
      have hβ_pos : 0 < β.length := by omega
      have hβ_ne : β ≠ [] := fun h ↦ by simp [h] at hβ_pos
      let d := β.head hβ_ne
      have hβd : β.count d = 1 := by
        have hpos : 0 < β.count d := List.count_pos_iff.mpr (List.head_mem hβ_ne)
        have hle := hβ_cnt_le d
        omega
      have hall : ∀ c : ZMod m, α'.count c + β'.count d = 1 := by
        intro c
        have := (hsum_eq c d).symm
        rw [hα_nil, List.count_nil, zero_add, hβd] at this
        exact this
      have hβ'd_eq : β'.count d = 1 := by
        by_contra hne
        have hβ'd0 : β'.count d = 0 := by have := hβ'_cnt_le d; omega
        have hall1 : ∀ c : ZMod m, α'.count c = 1 := fun c ↦ by have := hall c; omega
        have hsum_α' := sum_count_univ α'
        simp only [hall1, Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul, mul_one] at hsum_α'
        omega
      have hα'_nil : α' = [] := by
        have hall0 : ∀ c : ZMod m, α'.count c = 0 := fun c ↦ by have := hall c; omega
        have hsum_α' := sum_count_univ α'
        simp only [hall0, Finset.sum_const_zero] at hsum_α'
        exact List.length_eq_zero_iff.mp hsum_α'.symm
      refine ⟨hα_nil.trans hα'_nil.symm, ?_⟩
      have hβ_sim : List.BinomialEquiv 1 β β' := by
        have h1 := hab2.of_le (by omega : 1 ≤ 2)
        simpa [hα_nil, hα'_nil] using h1
      exact (eq_of_binomialEquiv_one_of_infix_sigmaWord
        hb.isInfix hb'.isInfix hβ_lt hβ'_lt).mp hβ_sim
    · by_cases hβ0 : β.length = 0
      · have hβ_nil : β = [] := List.length_eq_zero_iff.mp hβ0
        have hα_pos : 0 < α.length := by omega
        have hα_ne : α ≠ [] := fun h ↦ by simp [h] at hα_pos
        let c := α.head hα_ne
        have hαc : α.count c = 1 := by
          have hpos : 0 < α.count c := List.count_pos_iff.mpr (List.head_mem hα_ne)
          have hle := hα_cnt_le c
          omega
        have hall : ∀ d : ZMod m, α'.count c + β'.count d = 1 := by
          intro d
          have := (hsum_eq c d).symm
          rw [hβ_nil, List.count_nil, add_zero, hαc] at this
          exact this
        have hα'c_eq : α'.count c = 1 := by
          by_contra hne
          have hα'c0 : α'.count c = 0 := by have := hα'_cnt_le c; omega
          have hall1 : ∀ d : ZMod m, β'.count d = 1 := fun d ↦ by have := hall d; omega
          have hsum_β' := sum_count_univ β'
          simp only [hall1, Finset.sum_const, Finset.card_univ, ZMod.card,
            smul_eq_mul, mul_one] at hsum_β'
          omega
        have hβ'_nil : β' = [] := by
          have hall0 : ∀ d : ZMod m, β'.count d = 0 := fun d ↦ by have := hall d; omega
          have hsum_β' := sum_count_univ β'
          simp only [hall0, Finset.sum_const_zero] at hsum_β'
          exact List.length_eq_zero_iff.mp hsum_β'.symm
        refine ⟨?_, hβ_nil.trans hβ'_nil.symm⟩
        have hα_sim : List.BinomialEquiv 1 α α' := by
          have h1 := hab2.of_le (by omega : 1 ≤ 2)
          simpa [hβ_nil, hβ'_nil] using h1
        exact (eq_of_binomialEquiv_one_of_infix_sigmaWord
          ha.isInfix ha'.isInfix hα_lt hα'_lt).mp hα_sim
      · have hα_ne : α ≠ [] := fun h ↦ hα0 (by simp [h])
        have hβ_ne : β ≠ [] := fun h ↦ hβ0 (by simp [h])
        let c₀ := α.head hα_ne
        let d₀ := β.head hβ_ne
        have hαc₀ : α.count c₀ = 1 := by
          have h1 : 0 < α.count c₀ := List.count_pos_iff.mpr (List.head_mem hα_ne)
          have h2' := hα_cnt_le c₀
          omega
        have hβd₀ : β.count d₀ = 1 := by
          have h1 : 0 < β.count d₀ := List.count_pos_iff.mpr (List.head_mem hβ_ne)
          have h2' := hβ_cnt_le d₀
          omega
        have h2_0 := hsum_eq c₀ d₀
        rw [hαc₀, hβd₀] at h2_0
        have hα'c₀ : α'.count c₀ = 1 := by have := hα'_cnt_le c₀; have := hβ'_cnt_le d₀; omega
        have hβ'd₀ : β'.count d₀ = 1 := by have := hα'_cnt_le c₀; have := hβ'_cnt_le d₀; omega
        have hα_sim : List.BinomialEquiv 1 α α' := by
          rw [List.binomialEquiv_one_iff_count_eq]
          intro c
          have h := hsum_eq c d₀
          rw [hβd₀, hβ'd₀] at h
          omega
        have hβ_sim : List.BinomialEquiv 1 β β' := by
          rw [List.binomialEquiv_one_iff_count_eq]
          intro d
          have h := hsum_eq c₀ d
          rw [hαc₀, hα'c₀] at h
          omega
        exact ⟨(eq_of_binomialEquiv_one_of_infix_sigmaWord
            ha.isInfix ha'.isInfix hα_lt hα'_lt).mp hα_sim,
          (eq_of_binomialEquiv_one_of_infix_sigmaWord
            hb.isInfix hb'.isInfix hβ_lt hβ'_lt).mp hβ_sim⟩
  exact ⟨hαβ_eq.1, hαβ_eq.2, huv1⟩

/-- For $(\alpha, \beta), (\alpha', \beta') \in \mathcal{S} \times \mathcal{P}$ with
$|\alpha| + |\beta| \ge 1$ and $u, v \in \mathcal{F}_{\mathbf{t}_m}(n)$ ($m \ge 2$, $n \ge 3$), if
$\alpha \sigma_m(u) \beta \sim_2 \alpha' \sigma_m(v) \beta'$ and
$\alpha \beta \sim_2 \alpha' \beta'$, then $\alpha = \alpha'$, $\beta = \beta'$, and
$u \sim_1 v$. -/
theorem eq_of_bordered_binomialEquiv_two_of_border_equiv [NeZero m] (hm : 2 ≤ m) {n : ℕ}
    (hn : 3 ≤ n) {α β α' β' u v : List (ZMod m)}
    (hα : α ∈ properSuffixSet m) (hβ : β ∈ properPrefixSet m)
    (hα' : α' ∈ properSuffixSet m) (hβ' : β' ∈ properPrefixSet m)
    (hne_ab : 1 ≤ α.length + β.length)
    (hu : u ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n)
    (hv : v ∈ InfiniteWord.oneSidedLanguageOfLength (word m) n)
    (h2 : List.BinomialEquiv 2 (α ++ sigmaExpand m u ++ β) (α' ++ sigmaExpand m v ++ β'))
    (hab2 : List.BinomialEquiv 2 (α ++ β) (α' ++ β')) :
    α = α' ∧ β = β' ∧ List.BinomialEquiv 1 u v := by
  have hulen : u.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hu
  have hvlen : v.length = n := InfiniteWord.length_eq_of_mem_oneSidedLanguageOfLength hv
  exact eq_of_bordered_binomialEquiv_two_aux hm hα hβ hα' hβ' hne_ab (hulen.trans hvlen.symm)
    (by omega) (count_lt_length_of_mem_language hm hn hu)
    (count_lt_length_of_mem_language hm hn hv) h2 hab2

/-- Strict pair-binomial domination for bordered words: if $|u| = |u'|$,
$\binom{\alpha \beta}{[c, d]} > \binom{\alpha' \beta'}{[c, d]}$ ($c \ne d$), and
$|\alpha|_c + |\beta|_d \ge |\alpha'|_c + |\beta'|_d + 1$, then
$\binom{\alpha \sigma_m(u) \beta}{[c, d]} > \binom{\alpha' \sigma_m(u') \beta'}{[c, d]}$. -/
theorem wordBinom_bordered_gt_of_step [NeZero m]
    {α β α' β' u u' : List (ZMod m)} (hlen : u.length = u'.length)
    {c d : ZMod m} (hcd : c ≠ d)
    (hbin : List.wordBinom (α' ++ β') [c, d] < List.wordBinom (α ++ β) [c, d])
    (hcnt : α'.count c + β'.count d + 1 ≤ α.count c + β.count d) :
    List.wordBinom (α' ++ sigmaExpand m u' ++ β') [c, d] <
      List.wordBinom (α ++ sigmaExpand m u ++ β) [c, d] := by
  rw [wordBinom_pair_bordered_of_ne α u β hcd, wordBinom_pair_bordered_of_ne α' u' β' hcd, hlen]
  have hsum_le : ∑ x ∈ cyclicIoc m d c, u'.count x ≤ u'.length :=
    sum_count_le_length u' (cyclicIoc m d c)
  have hmul : u'.length * (α'.count c + β'.count d) + u'.length ≤
      u'.length * (α.count c + β.count d) := by
    calc u'.length * (α'.count c + β'.count d) + u'.length
        = u'.length * (α'.count c + β'.count d + 1) := by ring
      _ ≤ u'.length * (α.count c + β.count d) := Nat.mul_le_mul_left _ hcnt
  omega

private theorem not_bordered_binomialEquiv_two_of_gt [NeZero m]
    {α β α' β' u u' : List (ZMod m)}
    (hα : α ∈ properSuffixSet m) (hβ : β ∈ properPrefixSet m)
    (hα' : α' ∈ properSuffixSet m) (hβ' : β' ∈ properPrefixSet m)
    (h1 : List.BinomialEquiv 1 (α ++ β) (α' ++ β'))
    (hlen : u.length = u'.length)
    {c d : ZMod m} (hcd : c ≠ d)
    (hgt : List.wordBinom (α' ++ β') [c, d] < List.wordBinom (α ++ β) [c, d]) :
    ¬ List.BinomialEquiv 2 (α ++ sigmaExpand m u ++ β) (α' ++ sigmaExpand m u' ++ β') := by
  obtain ⟨⟨a, ha⟩, hα_lt⟩ := hα
  obtain ⟨⟨b, hb⟩, hβ_lt⟩ := hβ
  obtain ⟨⟨a', ha'⟩, hα'_lt⟩ := hα'
  obtain ⟨⟨b', hb'⟩, hβ'_lt⟩ := hβ'
  have hα_le : ∀ x, α.count x ≤ 1 := count_le_one_of_infix_sigmaWord ha.isInfix
  have hβ_le : ∀ x, β.count x ≤ 1 := count_le_one_of_infix_sigmaWord hb.isInfix
  have hα'_le : ∀ x, α'.count x ≤ 1 := count_le_one_of_infix_sigmaWord ha'.isInfix
  have hβ'_le : ∀ x, β'.count x ≤ 1 := count_le_one_of_infix_sigmaWord hb'.isInfix
  have hbin_le : ∀ (γ : List (ZMod m)) (x₀ x y : ZMod m),
      γ <:+: sigmaWord m x₀ → x ≠ y → List.wordBinom γ [x, y] ≤ 1 := by
    intro γ x₀ x y hγ hxy
    have hsum := List.wordBinom_pair_add_swap γ hxy
    have hx := count_le_one_of_infix_sigmaWord hγ x
    have hy := count_le_one_of_infix_sigmaWord hγ y
    have hmul : γ.count x * γ.count y ≤ 1 := Nat.mul_le_mul hx hy
    omega
  have hbin_pos_counts : ∀ (γ : List (ZMod m)) (x₀ x y : ZMod m),
      γ <:+: sigmaWord m x₀ → x ≠ y → List.wordBinom γ [x, y] = 1 →
      γ.count x = 1 ∧ γ.count y = 1 := by
    intro γ x₀ x y hγ hxy h1'
    have hsum := List.wordBinom_pair_add_swap γ hxy
    have hx := count_le_one_of_infix_sigmaWord hγ x
    have hy := count_le_one_of_infix_sigmaWord hγ y
    constructor
    · by_contra hne
      have h0 : γ.count x = 0 := by omega
      simp [h0] at hsum; omega
    · by_contra hne
      have h0 : γ.count y = 0 := by omega
      simp [h0] at hsum; omega
  have hcnt_eq : ∀ x, α.count x + β.count x = α'.count x + β'.count x := fun x ↦ by
    simpa [List.count_append] using h1.count_eq le_rfl x
  have hexp1 : List.wordBinom (α ++ β) [c, d] =
      List.wordBinom α [c, d] + α.count c * β.count d + List.wordBinom β [c, d] :=
    List.wordBinom_pair_append α β c d
  have hexp2 : List.wordBinom (α' ++ β') [c, d] =
      List.wordBinom α' [c, d] + α'.count c * β'.count d + List.wordBinom β' [c, d] :=
    List.wordBinom_pair_append α' β' c d
  have hαcd_le := hbin_le α a c d ha.isInfix hcd
  have hβcd_le := hbin_le β b c d hb.isInfix hcd
  have hα'cd_le := hbin_le α' a' c d ha'.isInfix hcd
  have hβ'cd_le := hbin_le β' b' c d hb'.isInfix hcd
  have hmul_le : α.count c * β.count d ≤ 1 := Nat.mul_le_mul (hα_le c) (hβ_le d)
  have hmul'_le : α'.count c * β'.count d ≤ 1 := Nat.mul_le_mul (hα'_le c) (hβ'_le d)
  have hval_le : List.wordBinom (α ++ β) [c, d] ≤ 3 := by omega
  intro hsim
  have finish_gt : ∀ {x y : ZMod m}, x ≠ y →
      List.wordBinom (α' ++ β') [x, y] < List.wordBinom (α ++ β) [x, y] →
      α'.count x + β'.count y + 1 ≤ α.count x + β.count y → False := by
    intro x y hxy hlt hstep
    have hstrict := wordBinom_bordered_gt_of_step hlen hxy hlt hstep
    have heq := (List.binomialEquiv_two_iff.mp hsim).2 x y
    omega
  have finish_lt : ∀ {x y : ZMod m}, x ≠ y →
      List.wordBinom (α ++ β) [x, y] < List.wordBinom (α' ++ β') [x, y] →
      α.count x + β.count y + 1 ≤ α'.count x + β'.count y → False := by
    intro x y hxy hlt hstep
    have hstrict := wordBinom_bordered_gt_of_step hlen.symm hxy hlt hstep
    have heq := (List.binomialEquiv_two_iff.mp hsim).2 x y
    omega
  have swap_one : ∀ (γ : List (ZMod m)) (x₀ x y : ZMod m),
      γ <:+: sigmaWord m x₀ → x ≠ y → γ.count x = 1 → γ.count y = 1 →
      List.wordBinom γ [x, y] = 0 → List.wordBinom γ [y, x] = 1 := by
    intro γ x₀ x y hγ hxy hx hy h0
    rcases wordBinom_pair_or_swap_of_infix_sigmaWord hγ hxy hx hy with ⟨h1', _⟩ | ⟨_, h2'⟩
    · omega
    · exact h2'
  have mid_binoms : ∀ (γ : List (ZMod m)) (x₀ e : ZMod m),
      γ <:+: sigmaWord m x₀ → List.wordBinom γ [c, d] = 1 → e ∈ cyclicIoo m c d →
      List.wordBinom γ [c, e] = 1 ∧ List.wordBinom γ [e, d] = 1 := by
    intro γ x₀ e hγ hcd1 he
    obtain ⟨x, hx⟩ := exists_cyclicArc_of_infix_sigmaWord hγ
    have hγ_le : γ.length ≤ m := by simpa using hγ.length_le
    rw [hx, wordBinom_pair_cyclicArc x hγ_le hcd] at hcd1
    have hord : (c - x).val < (d - x).val ∧ (d - x).val < γ.length := by
      by_contra hnot
      rw [ite_eq_right hnot] at hcd1
      omega
    rw [mem_cyclicIoo_iff] at he
    obtain ⟨hed, hec, hle_ec⟩ := he
    have hdc_val : (d - c).val = (d - x).val - (c - x).val := by
      have h1' : d - c = (((d - x).val - (c - x).val : ℕ) : ZMod m) := by
        rw [Nat.cast_sub hord.1.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      rw [h1', ZMod.val_natCast_of_lt (by have := ZMod.val_lt (d - x); omega)]
    have hec_pos : 0 < (e - c).val := Nat.pos_of_ne_zero fun h0 ↦
      hec (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (e - c), h0, Nat.cast_zero]))
    have hec_lt : (e - c).val < (d - c).val := lt_of_le_of_ne hle_ec fun h0 ↦
      hed (by
        have h1' : e - c = d - c := by
          rw [← ZMod.natCast_zmod_val (e - c), h0, ZMod.natCast_zmod_val]
        exact sub_left_inj.mp h1')
    have hex_val : (e - x).val = (c - x).val + (e - c).val := by
      have h1' : e - x = (((c - x).val + (e - c).val : ℕ) : ZMod m) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      rw [h1', ZMod.val_natCast_of_lt (by have := ZMod.val_lt (d - x); omega)]
    constructor
    · rw [hx, wordBinom_pair_cyclicArc x hγ_le hec.symm, ite_eq_left (by omega)]
    · rw [hx, wordBinom_pair_cyclicArc x hγ_le hed, ite_eq_left (by omega)]
  rcases (by omega : List.wordBinom (α ++ β) [c, d] = 3 ∨
      List.wordBinom (α ++ β) [c, d] = 2 ∨ List.wordBinom (α ++ β) [c, d] = 1) with
    h3 | h2 | h1'
  · have hαcd : List.wordBinom α [c, d] = 1 := by omega
    have hβcd : List.wordBinom β [c, d] = 1 := by omega
    have ⟨hαc, hαd⟩ := hbin_pos_counts α a c d ha.isInfix hcd hαcd
    have ⟨hβc, hβd⟩ := hbin_pos_counts β b c d hb.isInfix hcd hβcd
    have hα'c : α'.count c = 1 := by have := hcnt_eq c; have := hα'_le c; have := hβ'_le c; omega
    have hβ'c : β'.count c = 1 := by have := hcnt_eq c; have := hα'_le c; have := hβ'_le c; omega
    have hα'd : α'.count d = 1 := by have := hcnt_eq d; have := hα'_le d; have := hβ'_le d; omega
    have hβ'd : β'.count d = 1 := by have := hcnt_eq d; have := hα'_le d; have := hβ'_le d; omega
    have hmul' : α'.count c * β'.count d = 1 := by rw [hα'c, hβ'd]
    have hlt_sum : List.wordBinom α' [c, d] + List.wordBinom β' [c, d] < 2 := by omega
    rcases (by omega : List.wordBinom α' [c, d] = 0 ∨ List.wordBinom β' [c, d] = 0) with h0 | h0
    · have hα'dc := swap_one α' a' c d ha'.isInfix hcd hα'c hα'd h0
      have hlen_m := length_eq_of_append_binomialEquiv_one ha'.isInfix hb'.isInfix ha.isInfix
        hb.isInfix h1.symm hcd.symm hα'dc hαcd hβcd
      omega
    · have hβ'dc := swap_one β' b' c d hb'.isInfix hcd hβ'c hβ'd h0
      have hsim_swap : List.BinomialEquiv 1 (β' ++ α') (α ++ β) := by
        rw [List.binomialEquiv_one_iff_count_eq]
        intro x; have := hcnt_eq x; simp only [List.count_append]; omega
      have hlen_m := length_eq_of_append_binomialEquiv_one hb'.isInfix ha'.isInfix ha.isInfix
        hb.isInfix hsim_swap hcd.symm hβ'dc hαcd hβcd
      omega
  · have hmul1 : α.count c * β.count d = 1 := by
      by_contra hne
      have h0 : α.count c * β.count d = 0 := by omega
      have hαcd : List.wordBinom α [c, d] = 1 := by omega
      have hβcd : List.wordBinom β [c, d] = 1 := by omega
      have ⟨hαc, _⟩ := hbin_pos_counts α a c d ha.isInfix hcd hαcd
      have ⟨_, hβd⟩ := hbin_pos_counts β b c d hb.isInfix hcd hβcd
      rw [hαc, hβd] at h0; omega
    have hαc : α.count c = 1 := by have := hα_le c; have := hβ_le d; nlinarith
    have hβd : β.count d = 1 := by have := hα_le c; have := hβ_le d; nlinarith
    by_cases hstep : α'.count c + β'.count d + 1 ≤ α.count c + β.count d
    · exact finish_gt hcd hgt hstep
    · have hα'c : α'.count c = 1 := by have := hα'_le c; have := hβ'_le d; omega
      have hβ'd : β'.count d = 1 := by have := hα'_le c; have := hβ'_le d; omega
      have hmul' : α'.count c * β'.count d = 1 := by rw [hα'c, hβ'd]
      have hα'cd0 : List.wordBinom α' [c, d] = 0 := by omega
      have hβ'cd0 : List.wordBinom β' [c, d] = 0 := by omega
      rcases (by omega : List.wordBinom α [c, d] = 1 ∨ List.wordBinom β [c, d] = 1) with
        hαcd | hβcd
      · have ⟨_, hαd⟩ := hbin_pos_counts α a c d ha.isInfix hcd hαcd
        have hα'd : α'.count d = 1 := by have := hcnt_eq d; omega
        have hα'dc := swap_one α' a' c d ha'.isInfix hcd hα'c hα'd hα'cd0
        obtain ⟨e, he, hα'e0⟩ :=
          exists_mem_cyclicIoo_count_zero ha'.isInfix hcd.symm hα'dc hα'_lt
        have he_mem : e ∈ cyclicIcc m c d := by
          have he' := (mem_cyclicIoo_iff (m := m)).mp he
          exact (mem_cyclicIcc_iff (m := m)).mpr he'.2.2
        have hαe1 := count_eq_one_of_mem_cyclicIcc ha.isInfix hcd hαcd he_mem
        have hβcd0 : List.wordBinom β [c, d] = 0 := by omega
        have hβ'e1 : β'.count e = 1 := by have := hcnt_eq e; have := hβ'_le e; omega
        have hβe0 : β.count e = 0 := by have := hcnt_eq e; have := hβ'_le e; omega
        have ⟨_, hαed1⟩ := mid_binoms α a e ha.isInfix hαcd he
        have hed : e ≠ d := ((mem_cyclicIoo_iff (m := m)).mp he).1
        have hwb1 : 2 ≤ List.wordBinom (α ++ β) [e, d] := by
          rw [List.wordBinom_pair_append, hαed1, hαe1, hβd]; omega
        have hwb2 : List.wordBinom (α' ++ β') [e, d] ≤ 1 := by
          rw [List.wordBinom_pair_append, hα'e0, zero_mul, add_zero]
          have hα'ed0 : List.wordBinom α' [e, d] = 0 := by
            have := List.wordBinom_pair_add_swap α' hed; rw [hα'e0, zero_mul] at this; omega
          have := hbin_le β' b' e d hb'.isInfix hed
          omega
        exact finish_gt hed (by omega) (by omega)
      · have ⟨hβc, _⟩ := hbin_pos_counts β b c d hb.isInfix hcd hβcd
        have hβ'c : β'.count c = 1 := by have := hcnt_eq c; omega
        have hβ'dc := swap_one β' b' c d hb'.isInfix hcd hβ'c hβ'd hβ'cd0
        obtain ⟨e, he, hβ'e0⟩ :=
          exists_mem_cyclicIoo_count_zero hb'.isInfix hcd.symm hβ'dc hβ'_lt
        have he_mem : e ∈ cyclicIcc m c d := by
          have he' := (mem_cyclicIoo_iff (m := m)).mp he
          exact (mem_cyclicIcc_iff (m := m)).mpr he'.2.2
        have hβe1 := count_eq_one_of_mem_cyclicIcc hb.isInfix hcd hβcd he_mem
        have hα'e1 : α'.count e = 1 := by have := hcnt_eq e; have := hα'_le e; omega
        have hαe0 : α.count e = 0 := by have := hcnt_eq e; have := hα'_le e; omega
        have ⟨hβce1, _⟩ := mid_binoms β b e hb.isInfix hβcd he
        have hce : c ≠ e := ((mem_cyclicIoo_iff (m := m)).mp he).2.1.symm
        have hwb1 : 2 ≤ List.wordBinom (α ++ β) [c, e] := by
          rw [List.wordBinom_pair_append, hβce1, hαc, hβe1]; omega
        have hwb2 : List.wordBinom (α' ++ β') [c, e] ≤ 1 := by
          rw [List.wordBinom_pair_append, hβ'e0, mul_zero, add_zero]
          have hβ'ce0 : List.wordBinom β' [c, e] = 0 := by
            have := List.wordBinom_pair_add_swap β' hce; rw [hβ'e0, mul_zero] at this; omega
          have := hbin_le α' a' c e ha'.isInfix hce
          omega
        exact finish_gt hce (by omega) (by omega)
  · have h0' : List.wordBinom (α' ++ β') [c, d] = 0 := by omega
    have hα'cd0 : List.wordBinom α' [c, d] = 0 := by omega
    have hβ'cd0 : List.wordBinom β' [c, d] = 0 := by omega
    have hmul'0 : α'.count c * β'.count d = 0 := by omega
    have hsum'_le : α'.count c + β'.count d ≤ 1 := by
      rcases Nat.mul_eq_zero.mp hmul'0 with h0 | h0
      · have := hβ'_le d; omega
      · have := hα'_le c; omega
    have hsum_ge : 1 ≤ α.count c + β.count d := by
      by_contra hlt'
      have hαc0 : α.count c = 0 := by omega
      have hβd0 : β.count d = 0 := by omega
      have hαcd0 : List.wordBinom α [c, d] = 0 := by
        have := List.wordBinom_pair_add_swap α hcd; rw [hαc0, zero_mul] at this; omega
      have hβcd0 : List.wordBinom β [c, d] = 0 := by
        have := List.wordBinom_pair_add_swap β hcd; rw [hβd0, mul_zero] at this; omega
      rw [hαcd0, hβcd0, hαc0, zero_mul] at hexp1; omega
    by_cases hstep : α'.count c + β'.count d + 1 ≤ α.count c + β.count d
    · exact finish_gt hcd hgt hstep
    · have hsum_eq1 : α.count c + β.count d = 1 := by omega
      have hsum'_eq1 : α'.count c + β'.count d = 1 := by omega
      have hmul0 : α.count c * β.count d = 0 := by have := hα_le c; have := hβ_le d; nlinarith
      rcases (by omega : (α.count c = 1 ∧ β.count d = 0) ∨ (α.count c = 0 ∧ β.count d = 1)) with
        ⟨hαc1, hβd0⟩ | ⟨hαc0, hβd1⟩
      · have hβcd0 : List.wordBinom β [c, d] = 0 := by
          have := List.wordBinom_pair_add_swap β hcd; rw [hβd0, mul_zero] at this; omega
        have hαcd1 : List.wordBinom α [c, d] = 1 := by omega
        have ⟨_, hαd1⟩ := hbin_pos_counts α a c d ha.isInfix hcd hαcd1
        rcases (by omega : (α'.count c = 1 ∧ β'.count d = 0) ∨
            (α'.count c = 0 ∧ β'.count d = 1)) with
          ⟨hα'c1, hβ'd0⟩ | ⟨hα'c0, hβ'd1⟩
        · have hα'd1 : α'.count d = 1 := by have := hcnt_eq d; omega
          have hα'dc := swap_one α' a' c d ha'.isInfix hcd hα'c1 hα'd1 hα'cd0
          obtain ⟨e, he, hα'e0⟩ :=
            exists_mem_cyclicIoo_count_zero ha'.isInfix hcd.symm hα'dc hα'_lt
          have he_mem : e ∈ cyclicIcc m c d := by
            have he' := (mem_cyclicIoo_iff (m := m)).mp he
            exact (mem_cyclicIcc_iff (m := m)).mpr he'.2.2
          have hαe1 := count_eq_one_of_mem_cyclicIcc ha.isInfix hcd hαcd1 he_mem
          have ⟨_, hαed1⟩ := mid_binoms α a e ha.isInfix hαcd1 he
          have hed : e ≠ d := ((mem_cyclicIoo_iff (m := m)).mp he).1
          have hwb1 : 1 ≤ List.wordBinom (α ++ β) [e, d] := by
            rw [List.wordBinom_pair_append, hαed1]; omega
          have hwb2 : List.wordBinom (α' ++ β') [e, d] = 0 := by
            rw [List.wordBinom_pair_append, hα'e0, zero_mul, add_zero]
            have h1' : List.wordBinom α' [e, d] = 0 := by
              have := List.wordBinom_pair_add_swap α' hed; rw [hα'e0, zero_mul] at this; omega
            have h2' : List.wordBinom β' [e, d] = 0 := by
              have := List.wordBinom_pair_add_swap β' hed; rw [hβ'd0, mul_zero] at this; omega
            omega
          exact finish_gt hed (by omega) (by omega)
        · have hβ'c1 : β'.count c = 1 := by have := hcnt_eq c; have := hβ'_le c; omega
          have hβ'dc := swap_one β' b' c d hb'.isInfix hcd hβ'c1 hβ'd1 hβ'cd0
          obtain ⟨e, he, hβ'e0⟩ :=
            exists_mem_cyclicIoo_count_zero hb'.isInfix hcd.symm hβ'dc hβ'_lt
          have he_mem : e ∈ cyclicIcc m c d := by
            have he' := (mem_cyclicIoo_iff (m := m)).mp he
            exact (mem_cyclicIcc_iff (m := m)).mpr he'.2.2
          have hαe1 := count_eq_one_of_mem_cyclicIcc ha.isInfix hcd hαcd1 he_mem
          have ⟨hαce1, _⟩ := mid_binoms α a e ha.isInfix hαcd1 he
          have hce : c ≠ e := ((mem_cyclicIoo_iff (m := m)).mp he).2.1.symm
          have hwb1 : 1 ≤ List.wordBinom (α ++ β) [c, e] := by
            rw [List.wordBinom_pair_append, hαce1]; omega
          have hwb2 : List.wordBinom (α' ++ β') [c, e] = 0 := by
            rw [List.wordBinom_pair_append, hα'c0, zero_mul, add_zero]
            have h1' : List.wordBinom α' [c, e] = 0 := by
              have := List.wordBinom_pair_add_swap α' hce; rw [hα'c0, zero_mul] at this; omega
            have h2' : List.wordBinom β' [c, e] = 0 := by
              have := List.wordBinom_pair_add_swap β' hce; rw [hβ'e0, mul_zero] at this; omega
            omega
          exact finish_gt hce (by omega) (by omega)
      · have hαcd0 : List.wordBinom α [c, d] = 0 := by
          have := List.wordBinom_pair_add_swap α hcd; rw [hαc0, zero_mul] at this; omega
        have hβcd1 : List.wordBinom β [c, d] = 1 := by omega
        have ⟨hβc1, _⟩ := hbin_pos_counts β b c d hb.isInfix hcd hβcd1
        rcases (by omega : (α'.count c = 1 ∧ β'.count d = 0) ∨
            (α'.count c = 0 ∧ β'.count d = 1)) with
          ⟨hα'c1, hβ'd0⟩ | ⟨hα'c0, hβ'd1⟩
        · have hαd0 : α.count d = 0 := by have := hcnt_eq d; have := hα'_le d; omega
          have hα'd1 : α'.count d = 1 := by have := hcnt_eq d; omega
          have hα'dc := swap_one α' a' c d ha'.isInfix hcd hα'c1 hα'd1 hα'cd0
          obtain ⟨e, he, hβe0⟩ :=
            exists_mem_cyclicIoo_count_zero hb.isInfix hcd hβcd1 hβ_lt
          have he_mem : e ∈ cyclicIcc m d c := by
            have he' := (mem_cyclicIoo_iff (m := m)).mp he
            exact (mem_cyclicIcc_iff (m := m)).mpr he'.2.2
          have hα'e1 := count_eq_one_of_mem_cyclicIcc ha'.isInfix hcd.symm hα'dc he_mem
          have hde : d ≠ e := ((mem_cyclicIoo_iff (m := m)).mp he).2.1.symm
          have hα'de1 : List.wordBinom α' [d, e] = 1 := by
            obtain ⟨x, hx⟩ := exists_cyclicArc_of_infix_sigmaWord ha'.isInfix
            rw [hx, wordBinom_pair_cyclicArc x hα'_lt.le hcd.symm] at hα'dc
            have hord : (d - x).val < (c - x).val ∧ (c - x).val < α'.length := by
              by_contra hnot
              rw [ite_eq_right hnot] at hα'dc
              omega
            rw [mem_cyclicIoo_iff] at he
            obtain ⟨hec, hed, hle_ed⟩ := he
            have hcd_val : (c - d).val = (c - x).val - (d - x).val := by
              have h1' : c - d = (((c - x).val - (d - x).val : ℕ) : ZMod m) := by
                rw [Nat.cast_sub hord.1.le, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
              rw [h1', ZMod.val_natCast_of_lt (by have := ZMod.val_lt (c - x); omega)]
            have hed_pos : 0 < (e - d).val := Nat.pos_of_ne_zero fun h0 ↦
              hed (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (e - d), h0, Nat.cast_zero]))
            have hed_lt : (e - d).val < (c - d).val := lt_of_le_of_ne hle_ed fun h0 ↦
              hec (sub_left_inj.mp
                (by rw [← ZMod.natCast_zmod_val (e - d), h0, ZMod.natCast_zmod_val]))
            have hex_val : (e - x).val = (d - x).val + (e - d).val := by
              have h1' : e - x = (((d - x).val + (e - d).val : ℕ) : ZMod m) := by
                rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
              rw [h1', ZMod.val_natCast_of_lt (by have := ZMod.val_lt (c - x); omega)]
            rw [hx, wordBinom_pair_cyclicArc x hα'_lt.le hde, ite_eq_left (by omega)]
          have hwb2 : 1 ≤ List.wordBinom (α' ++ β') [d, e] := by
            rw [List.wordBinom_pair_append, hα'de1]; omega
          have hwb1 : List.wordBinom (α ++ β) [d, e] = 0 := by
            rw [List.wordBinom_pair_append, hαd0, zero_mul, add_zero]
            have h1' : List.wordBinom α [d, e] = 0 := by
              have := List.wordBinom_pair_add_swap α hde; rw [hαd0, zero_mul] at this; omega
            have h2' : List.wordBinom β [d, e] = 0 := by
              have := List.wordBinom_pair_add_swap β hde; rw [hβe0, mul_zero] at this; omega
            omega
          exact finish_lt hde (by omega) (by omega)
        · have hβ'c1 : β'.count c = 1 := by have := hcnt_eq c; omega
          have hβ'dc := swap_one β' b' c d hb'.isInfix hcd hβ'c1 hβ'd1 hβ'cd0
          obtain ⟨e, he, hβ'e0⟩ :=
            exists_mem_cyclicIoo_count_zero hb'.isInfix hcd.symm hβ'dc hβ'_lt
          have he_mem : e ∈ cyclicIcc m c d := by
            have he' := (mem_cyclicIoo_iff (m := m)).mp he
            exact (mem_cyclicIcc_iff (m := m)).mpr he'.2.2
          have hβe1 := count_eq_one_of_mem_cyclicIcc hb.isInfix hcd hβcd1 he_mem
          have ⟨hβce1, _⟩ := mid_binoms β b e hb.isInfix hβcd1 he
          have hce : c ≠ e := ((mem_cyclicIoo_iff (m := m)).mp he).2.1.symm
          have hwb1 : 1 ≤ List.wordBinom (α ++ β) [c, e] := by
            rw [List.wordBinom_pair_append, hβce1]; omega
          have hwb2 : List.wordBinom (α' ++ β') [c, e] = 0 := by
            rw [List.wordBinom_pair_append, hα'c0, zero_mul, add_zero]
            have h1' : List.wordBinom α' [c, e] = 0 := by
              have := List.wordBinom_pair_add_swap α' hce; rw [hα'c0, zero_mul] at this; omega
            have h2' : List.wordBinom β' [c, e] = 0 := by
              have := List.wordBinom_pair_add_swap β' hce; rw [hβ'e0, mul_zero] at this; omega
            omega
          exact finish_gt hce (by omega) (by omega)

/-- For $(\alpha, \beta), (\alpha', \beta') \in \mathcal{S} \times \mathcal{P}$, if
$\alpha \beta \not\sim_2 \alpha' \beta'$, then for any $u, u' \in \Sigma_m^*$ with $|u| = |u'|$,
$\alpha \sigma_m(u) \beta \not\sim_2 \alpha' \sigma_m(u') \beta'$. -/
theorem not_bordered_binomialEquiv_two_of_not_border_equiv [NeZero m]
    {α β α' β' u u' : List (ZMod m)}
    (hα : α ∈ properSuffixSet m) (hβ : β ∈ properPrefixSet m)
    (hα' : α' ∈ properSuffixSet m) (hβ' : β' ∈ properPrefixSet m)
    (hnot : ¬ List.BinomialEquiv 2 (α ++ β) (α' ++ β'))
    (hlen : u.length = u'.length) :
    ¬ List.BinomialEquiv 2 (α ++ sigmaExpand m u ++ β) (α' ++ sigmaExpand m u' ++ β') := by
  by_cases h1 : List.BinomialEquiv 1 (α ++ β) (α' ++ β')
  · have hex : ∃ c d : ZMod m, c ≠ d ∧
        List.wordBinom (α ++ β) [c, d] ≠ List.wordBinom (α' ++ β') [c, d] := by
      by_contra hall
      push Not at hall
      apply hnot
      rw [List.binomialEquiv_two_iff]
      refine ⟨fun a ↦ h1.count_eq le_rfl a, fun c d ↦ ?_⟩
      by_cases hcd : c = d
      · subst hcd
        rw [List.wordBinom_pair_self, List.wordBinom_pair_self, h1.count_eq le_rfl c]
      · exact hall c d hcd
    obtain ⟨c, d, hcd, hne⟩ := hex
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact fun h ↦
        not_bordered_binomialEquiv_two_of_gt hα' hβ' hα hβ h1.symm hlen.symm hcd hlt h.symm
    · exact not_bordered_binomialEquiv_two_of_gt hα hβ hα' hβ' h1 hlen hcd hgt
  · intro h2
    apply h1
    rw [List.binomialEquiv_one_iff_count_eq]
    intro a
    have hc := h2.count_eq (by omega) a
    simp only [List.count_append, count_sigmaExpand, hlen] at hc ⊢
    omega

end PropositionsPartOne

end Papers.arxiv_2112_05347
