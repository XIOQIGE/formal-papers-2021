module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miikka Vilander, "Games for Succinctness of Regular Expressions", arXiv:2109.08324 (v1),
https://arxiv.org/abs/2109.08324 (also published in EPTCS 346, 2021, pp. 258-272,
doi:10.4204/EPTCS.346.17). Original paper copyright (c) 2021 Miikka Vilander, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2109_08324.StarHierarchyChains

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Negation-Move Partner and Star-Move Word Construction for Section 5

Helper module containing the two key word-level constructions in the proof of **Theorem 5.1** of
Miikka Vilander, *Games for Succinctness of Regular Expressions* (`arXiv:2109.08324v1`):

- `StarHierarchy.exists_negMove_partner`: given a factorization `witnessWord n k₀ i = u ++ w ++ v`
  with `k + 1 ≤ w.count i`, incrementing the `i`-chain by `1` produces `r` with `ChainEquiv k w r`
  and `u ++ r ++ v ∈ (lang n)ᶜ`.
- `StarHierarchy.starMove_word_in_compl_lang`: given factorizations for `i < j`, chooses a
  dominating prefix `u ∈ {uᵢ, uⱼ}`, dominating suffix `v ∈ {vᵢ, vⱼ}`, and exponents
  `m₁, m₂ ∈ {1, 2}` such that `u ++ repeatWord m₁ wⱼ ++ repeatWord m₂ wᵢ ++ v ∈ (lang n)ᶜ`.

All declarations live in `Papers.arxiv_2109_08324`.

## Main declarations

- `StarHierarchy.repeatWord`: `m`-fold concatenation `(List.replicate m w).flatten`.
- `StarHierarchy.exists_negMove_partner`: $\neg$-move partner construction.
- `StarHierarchy.starMove_word_in_compl_lang`: $\ast$-move complement-language word construction.

## Source correspondence

Corresponds to the $\neg$-move and $\ast$-move cases in the proof of Theorem 5.1 in Section 5 of
`regame.tex` (lines 434, 440–450).
-/

@[expose] public section

namespace Papers.arxiv_2109_08324

open scoped Computability

namespace StarHierarchy

/-! ### Negation-move partner construction -/

/-- Incrementing the `i`-chain in a factor `w` of `witnessWord n k₀ i = u ++ w ++ v` yields a
`ChainEquiv k`-equivalent word `r` such that `u ++ r ++ v` lies outside `lang n`. -/
theorem exists_negMove_partner {n k₀ k : ℕ} {i : Fin n} {u w v : List (Fin n)}
    (hdecomp : witnessWord n k₀ i = u ++ w ++ v) (hcnt : k + 1 ≤ w.count i) :
    ∃ r : List (Fin n), ChainEquiv k w r ∧ u ++ r ++ v ∈ (lang n)ᶜ := by
  have hpw_all : (u ++ w ++ v).Pairwise (· ≤ ·) := hdecomp ▸ witnessWord_pairwise_le n k₀ i
  have hpw_w : w.Pairwise (· ≤ ·) := pairwise_le_of_factor hpw_all
  rcases factor_block_decomp hpw_w i with ⟨pref, suff, hw_eq, hpref, hsuff⟩
  set r : List (Fin n) := pref ++ List.replicate (w.count i + 1) i ++ suff
  refine ⟨r, ?_, ?_⟩
  · rw [hw_eq]
    exact chainEquiv_of_single_chain pref suff i (by omega) (by omega)
  · have hpw_urv : (u ++ r ++ v).Pairwise (· ≤ ·) := by
      have hpw_uw : (u ++ w).Pairwise (· ≤ ·) := (List.pairwise_append.mp hpw_all).1
      have hpw_u : u.Pairwise (· ≤ ·) := (List.pairwise_append.mp hpw_uw).1
      have hpw_v : v.Pairwise (· ≤ ·) := (List.pairwise_append.mp hpw_all).2.1
      have hu_le_w : ∀ x ∈ u, ∀ y ∈ w, x ≤ y := (List.pairwise_append.mp hpw_uw).2.2
      have huw_le_v : ∀ x ∈ u ++ w, ∀ y ∈ v, x ≤ y := (List.pairwise_append.mp hpw_all).2.2
      have hpw_r : r.Pairwise (· ≤ ·) := by
        have hpw_pref : pref.Pairwise (· ≤ ·) := by
          have := hw_eq ▸ hpw_w
          exact (List.pairwise_append.mp (List.pairwise_append.mp this).1).1
        have hpw_suff : suff.Pairwise (· ≤ ·) := by
          have := hw_eq ▸ hpw_w
          exact (List.pairwise_append.mp this).2.1
        rw [List.pairwise_append]
        refine ⟨?_, hpw_suff, ?_⟩
        · rw [List.pairwise_append]
          refine ⟨hpw_pref, List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
          intro x hx y hy
          rw [List.eq_of_mem_replicate hy]
          exact le_of_lt (hpref x hx)
        · intro x hx y hy
          rcases List.mem_append.mp hx with hx1 | hx2
          · exact le_of_lt (lt_trans (hpref x hx1) (hsuff y hy))
          · rw [List.eq_of_mem_replicate hx2]
            exact le_of_lt (hsuff y hy)
      have hr_sub_w : ∀ x ∈ r, x ∈ w := by
        intro x hx
        rw [hw_eq]
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases List.mem_append.mp hx1 with hx11 | hx12
          · exact List.mem_append_left _ (List.mem_append_left _ hx11)
          · rw [List.eq_of_mem_replicate hx12]
            exact List.mem_append_left _
              (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩))
        · exact List.mem_append_right _ hx2
      rw [List.pairwise_append]
      refine ⟨?_, hpw_v, ?_⟩
      · rw [List.pairwise_append]
        exact ⟨hpw_u, hpw_r, fun x hx y hy => hu_le_w x hx y (hr_sub_w y hy)⟩
      · intro x hx y hy
        rcases List.mem_append.mp hx with hxu | hxr
        · exact huw_le_v x (List.mem_append_left w hxu) y hy
        · exact huw_le_v x (List.mem_append_right u (hr_sub_w x hxr)) y hy
    rw [mem_compl_lang_iff]
    intro p
    rw [hasOddChain_iff_odd_count hpw_urv p]
    have hcnt_orig : (u ++ w ++ v).count p = blockLen k₀ i p := by
      rw [← hdecomp, count_witnessWord]
    have hcnt_r : r.count p = w.count p + if p = i then 1 else 0 := by
      have hw_cnt : w.count p = pref.count p + (List.replicate (w.count i) i).count p +
          suff.count p := by
        conv_lhs => rw [hw_eq]
        simp only [List.count_append]
      have hr_cnt : r.count p = pref.count p + (List.replicate (w.count i + 1) i).count p +
          suff.count p := by
        simp only [r, List.count_append]
      by_cases hpi : p = i
      · subst hpi
        simp only [List.count_replicate_self, ↓reduceIte] at hw_cnt hr_cnt ⊢
        omega
      · have hne : i ≠ p := Ne.symm hpi
        simp only [List.count_replicate, beq_iff_eq, hne, ↓reduceIte] at hw_cnt hr_cnt
        simp only [hpi, ↓reduceIte]
        omega
    have hcnt_urv : (u ++ r ++ v).count p = (u ++ w ++ v).count p + if p = i then 1 else 0 := by
      simp only [List.count_append]
      omega
    rw [hcnt_urv, hcnt_orig]
    by_cases hpi : p = i
    · subst hpi
      simp only [blockLen_self, ↓reduceIte]
      exact ⟨k₀, rfl⟩
    · simp only [blockLen_of_ne k₀ hpi, hpi, ↓reduceIte, add_zero]
      exact ⟨k₀, rfl⟩

/-! ### Star-move dominating prefix/suffix and word construction -/

private lemma odd_count_prefix_downward {n k₀ : ℕ} {i : Fin n} {u w v : List (Fin n)}
    (hdecomp : witnessWord n k₀ i = u ++ w ++ v) (hiw : i ∈ w)
    {p q : Fin n} (hpq : p < q) (hq : Odd (u.count q)) :
    Odd (u.count p) := by
  have hpw_all : (u ++ w ++ v).Pairwise (· ≤ ·) := hdecomp ▸ witnessWord_pairwise_le n k₀ i
  have hpw_uw : (u ++ w).Pairwise (· ≤ ·) := (List.pairwise_append.mp hpw_all).1
  have hu_le_w : ∀ x ∈ u, ∀ y ∈ w, x ≤ y := (List.pairwise_append.mp hpw_uw).2.2
  have huw_le_v : ∀ x ∈ u ++ w, ∀ y ∈ v, x ≤ y := (List.pairwise_append.mp hpw_all).2.2
  have hq_mem_u : q ∈ u := by
    have hpos : 0 < u.count q := by rcases hq with ⟨m, hm⟩; omega
    exact List.count_pos_iff.mp hpos
  have hqi : q ≤ i := hu_le_w q hq_mem_u i hiw
  have hpi : p < i := lt_of_lt_of_le hpq hqi
  have hp_not_w : p ∉ w := fun hpw =>
    not_lt_of_ge (hu_le_w q hq_mem_u p hpw) hpq
  have hp_not_v : p ∉ v := fun hpv =>
    not_lt_of_ge (huw_le_v q (List.mem_append_left w hq_mem_u) p hpv) hpq
  have hcnt_all : (u ++ w ++ v).count p = blockLen k₀ i p := by
    rw [← hdecomp, count_witnessWord]
  simp only [List.count_append, List.count_eq_zero.mpr hp_not_w,
    List.count_eq_zero.mpr hp_not_v, add_zero] at hcnt_all
  rw [hcnt_all, blockLen_of_ne k₀ (ne_of_lt hpi)]
  exact ⟨k₀, rfl⟩

private lemma odd_count_suffix_upward {n k₀ : ℕ} {i : Fin n} {u w v : List (Fin n)}
    (hdecomp : witnessWord n k₀ i = u ++ w ++ v) (hiw : i ∈ w)
    {p q : Fin n} (hpq : p < q) (hp : Odd (v.count p)) :
    Odd (v.count q) := by
  have hpw_all : (u ++ w ++ v).Pairwise (· ≤ ·) := hdecomp ▸ witnessWord_pairwise_le n k₀ i
  have huw_le_v : ∀ x ∈ u ++ w, ∀ y ∈ v, x ≤ y := (List.pairwise_append.mp hpw_all).2.2
  have hp_mem_v : p ∈ v := by
    have hpos : 0 < v.count p := by rcases hp with ⟨m, hm⟩; omega
    exact List.count_pos_iff.mp hpos
  have hip : i ≤ p := huw_le_v i (List.mem_append_right u hiw) p hp_mem_v
  have hiq : i < q := lt_of_le_of_lt hip hpq
  have hq_not_uw : q ∉ u ++ w := fun hquw =>
    not_lt_of_ge (huw_le_v q hquw p hp_mem_v) hpq
  have hcnt_all : (u ++ w ++ v).count q = blockLen k₀ i q := by
    rw [← hdecomp, count_witnessWord]
  rw [List.count_append, List.count_eq_zero.mpr hq_not_uw, zero_add] at hcnt_all
  rw [hcnt_all, blockLen_of_ne k₀ (ne_of_gt hiq)]
  exact ⟨k₀, rfl⟩

private lemma exists_dominating_prefix {n : ℕ} (u₁ u₂ : List (Fin n))
    (h₁ : ∀ p q : Fin n, p < q → Odd (u₁.count q) → Odd (u₁.count p))
    (h₂ : ∀ p q : Fin n, p < q → Odd (u₂.count q) → Odd (u₂.count p)) :
    (∀ p : Fin n, Odd (u₁.count p) → Odd (u₂.count p)) ∨
    (∀ p : Fin n, Odd (u₂.count p) → Odd (u₁.count p)) := by
  by_cases h12 : ∀ p : Fin n, Odd (u₁.count p) → Odd (u₂.count p)
  · exact Or.inl h12
  · right
    push Not at h12
    rcases h12 with ⟨q, hq1, hq2⟩
    rw [← Nat.not_odd_iff_even] at hq2
    intro p hp2
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact h₁ p q hlt hq1
    · exact absurd hp2 hq2
    · exact absurd (h₂ q p hgt hp2) hq2

private lemma exists_dominating_suffix {n : ℕ} (v₁ v₂ : List (Fin n))
    (h₁ : ∀ p q : Fin n, p < q → Odd (v₁.count p) → Odd (v₁.count q))
    (h₂ : ∀ p q : Fin n, p < q → Odd (v₂.count p) → Odd (v₂.count q)) :
    (∀ p : Fin n, Odd (v₁.count p) → Odd (v₂.count p)) ∨
    (∀ p : Fin n, Odd (v₂.count p) → Odd (v₁.count p)) := by
  by_cases h12 : ∀ p : Fin n, Odd (v₁.count p) → Odd (v₂.count p)
  · exact Or.inl h12
  · right
    push Not at h12
    rcases h12 with ⟨q, hq1, hq2⟩
    rw [← Nat.not_odd_iff_even] at hq2
    intro p hp2
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact absurd (h₂ p q hlt hp2) hq2
    · exact absurd hp2 hq2
    · exact h₁ q p hgt hq1

/-- `m`-fold concatenation of a word `w`. -/
def repeatWord {α : Type*} (m : ℕ) (w : List α) : List α :=
  (List.replicate m w).flatten

lemma repeatWord_one {α : Type*} (w : List α) : repeatWord 1 w = w := by
  simp [repeatWord]

lemma repeatWord_two {α : Type*} (w : List α) : repeatWord 2 w = w ++ w := by
  simp [repeatWord]

lemma repeatWord_succ {α : Type*} (m : ℕ) (w : List α) :
    repeatWord (m + 1) w = w ++ repeatWord m w := by
  simp [repeatWord, List.replicate_succ]

private lemma exists_left_repeat_odd_chains {n : ℕ} {u w : List (Fin n)}
    (hpw_u : u.Pairwise (· ≤ ·)) (hpw_w : w.Pairwise (· ≤ ·)) (hw_ne : w ≠ [])
    {f l : Fin n} (hf : w.head? = some f) (hl : w.getLast? = some l) :
    ∃ m₁ : ℕ, (m₁ = 1 ∨ m₁ = 2) ∧
      (u ++ repeatWord m₁ w).getLast? = some l ∧
      (∀ p : Fin n, (Odd (u.count p) ∨ Odd (w.count p)) →
        HasOddChain p (u ++ repeatWord m₁ w)) := by
  by_cases hmerge : u.getLast? = some f ∧ Odd (u.count f) ∧ Odd (w.count f)
  · rcases hmerge with ⟨hu_last, hu_odd, hw_odd⟩
    rcases pairwise_const_or_head_lt_last hpw_w hf hl with hconst | hlt
    · refine ⟨2, Or.inr rfl, ?_, ?_⟩
      · rw [repeatWord_two,
          List.getLast?_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil w hw_ne),
          List.getLast?_append_of_ne_nil _ hw_ne, hl]
      · intro p hp
        by_cases hpf : p = f
        · subst hpf
          rcases factor_block_decomp hpw_u p with ⟨upref, usuff, hu_eq, hupref, husuff⟩
          have husuff_nil : usuff = [] := by
            cases usuff with
            | nil => rfl
            | cons s0 ss =>
              have hs_gt : p < s0 := husuff s0 List.mem_cons_self
              have hs_mem : s0 ∈ u := by rw [hu_eq]; simp
              exact absurd (le_getLast_of_pairwise hpw_u hu_last hs_mem) (not_le_of_gt hs_gt)
          subst husuff_nil
          simp only [List.append_nil] at hu_eq
          rcases hu_odd with ⟨a, ha⟩
          have hupref_last : upref.getLast? ≠ some p := fun h =>
            lt_irrefl p (hupref p (List.mem_of_getLast? h))
          refine ⟨upref, [], a + w.length, ?_, hupref_last, by simp⟩
          rw [repeatWord_two, ← List.append_assoc, hu_eq, ha]
          conv_lhs => rw [hconst]
          simp only [List.append_nil, List.append_assoc, ← List.replicate_add]
          congr 2; omega
        · rcases hp with hpu | hpw
          · exact hasOddChain_append_right_of_ne_last hpw_u hpu
              (by rw [hu_last]; exact fun h => hpf (Option.some.inj h).symm)
          · rw [hconst, List.count_replicate] at hpw
            simp only [beq_iff_eq, Ne.symm hpf, ↓reduceIte] at hpw
            exact absurd hpw (by decide)
    · refine ⟨2, Or.inr rfl, ?_, ?_⟩
      · rw [repeatWord_two,
          List.getLast?_append_of_ne_nil _ (List.append_ne_nil_of_right_ne_nil w hw_ne),
          List.getLast?_append_of_ne_nil _ hw_ne, hl]
      · intro p hp
        by_cases hpf : p = f
        · subst hpf
          rw [repeatWord_two, ← List.append_assoc]
          refine HasOddChain.append_left
            ((hasOddChain_iff_odd_count hpw_w p).mpr hw_odd) ?_
          rw [List.getLast?_append_of_ne_nil _ hw_ne, hl]
          exact fun h => ne_of_gt hlt (Option.some.inj h)
        · rcases hp with hpu | hpw
          · exact hasOddChain_append_right_of_ne_last hpw_u hpu
              (by rw [hu_last]; exact fun h => hpf (Option.some.inj h).symm)
          · rw [repeatWord_two, ← List.append_assoc]
            exact hasOddChain_append_left_of_ne_head hpw_w hpw
              (by rw [hf]; exact fun h => hpf (Option.some.inj h).symm)
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · rw [repeatWord_one, List.getLast?_append_of_ne_nil _ hw_ne, hl]
    · intro p hp
      rw [repeatWord_one]
      by_cases hpf : p = f
      · subst hpf
        by_cases hul : u.getLast? = some p
        · have hsum_odd : Odd (u.count p + w.count p) := by
            rcases hp with huo | hwo
            · have hwe : Even (w.count p) := by
                rw [← Nat.not_odd_iff_even]
                intro hwo; exact hmerge ⟨hul, huo, hwo⟩
              exact huo.add_even hwe
            · have hue : Even (u.count p) := by
                rw [← Nat.not_odd_iff_even]
                intro huo; exact hmerge ⟨hul, huo, hwo⟩
              exact hue.add_odd hwo
          rcases factor_block_decomp hpw_u p with ⟨upref, usuff, hu_eq, hupref, husuff⟩
          have husuff_nil : usuff = [] := by
            cases usuff with
            | nil => rfl
            | cons s0 ss =>
              have hs_gt : p < s0 := husuff s0 List.mem_cons_self
              have hs_mem : s0 ∈ u := by rw [hu_eq]; simp
              exact absurd (le_getLast_of_pairwise hpw_u hul hs_mem) (not_le_of_gt hs_gt)
          subst husuff_nil
          simp only [List.append_nil] at hu_eq
          rcases factor_block_decomp hpw_w p with ⟨wpref, wsuff, hw_eq, hwpref, hwsuff⟩
          have hwpref_nil : wpref = [] := by
            cases wpref with
            | nil => rfl
            | cons s0 ss =>
              have hs_lt : s0 < p := hwpref s0 List.mem_cons_self
              have hs_mem : s0 ∈ w := by rw [hw_eq]; simp
              exact absurd (head_le_of_pairwise hpw_w hf hs_mem) (not_le_of_gt hs_lt)
          subst hwpref_nil
          simp only [List.nil_append] at hw_eq
          rcases hsum_odd with ⟨m, hm⟩
          refine ⟨upref, wsuff, m, ?_,
            fun h => lt_irrefl p (hupref p (List.mem_of_getLast? h)),
            fun h => lt_irrefl p (hwsuff p (List.mem_of_head? h))⟩
          rw [hu_eq, hw_eq, List.append_assoc, ← List.append_assoc (List.replicate _ p),
            ← List.replicate_add, hm, List.append_assoc]
        · rcases hp with hpu | hpw
          · exact hasOddChain_append_right_of_ne_last hpw_u hpu hul
          · exact HasOddChain.append_left ((hasOddChain_iff_odd_count hpw_w p).mpr hpw) hul
      · rcases hp with hpu | hpw
        · exact HasOddChain.append_right ((hasOddChain_iff_odd_count hpw_u p).mpr hpu)
            (by rw [hf]; exact fun h => hpf (Option.some.inj h).symm)
        · exact hasOddChain_append_left_of_ne_head hpw_w hpw
            (by rw [hf]; exact fun h => hpf (Option.some.inj h).symm)

private lemma exists_right_repeat_odd_chains {n : ℕ} {w v : List (Fin n)}
    (hpw_w : w.Pairwise (· ≤ ·)) (hpw_v : v.Pairwise (· ≤ ·)) (hw_ne : w ≠ [])
    {f l : Fin n} (hf : w.head? = some f) (hl : w.getLast? = some l) :
    ∃ m₂ : ℕ, (m₂ = 1 ∨ m₂ = 2) ∧
      (repeatWord m₂ w ++ v).head? = some f ∧
      (∀ p : Fin n, (Odd (w.count p) ∨ Odd (v.count p)) →
        HasOddChain p (repeatWord m₂ w ++ v)) := by
  by_cases hmerge : v.head? = some l ∧ Odd (w.count l) ∧ Odd (v.count l)
  · rcases hmerge with ⟨hv_head, hw_odd, hv_odd⟩
    rcases pairwise_const_or_head_lt_last hpw_w hf hl with hconst | hlt
    · have hfl : f = l := by
        have : l ∈ w := List.mem_of_getLast? hl
        rw [hconst] at this
        exact (List.eq_of_mem_replicate this).symm
      subst hfl
      refine ⟨2, Or.inr rfl, ?_, ?_⟩
      · rw [repeatWord_two, List.append_assoc, List.head?_append_of_ne_nil _ hw_ne, hf]
      · intro p hp
        by_cases hpf : p = f
        · subst hpf
          rcases factor_block_decomp hpw_v p with ⟨vpref, vsuff, hv_eq, hvpref, hvsuff⟩
          have hvpref_nil : vpref = [] := by
            cases vpref with
            | nil => rfl
            | cons s0 ss =>
              have hs_lt : s0 < p := hvpref s0 List.mem_cons_self
              have hs_mem : s0 ∈ v := by rw [hv_eq]; simp
              exact absurd (head_le_of_pairwise hpw_v hv_head hs_mem) (not_le_of_gt hs_lt)
          subst hvpref_nil
          simp only [List.nil_append] at hv_eq
          rcases hv_odd with ⟨a, ha⟩
          have hvsuff_head : vsuff.head? ≠ some p := fun h =>
            lt_irrefl p (hvsuff p (List.mem_of_head? h))
          refine ⟨[], vsuff, w.length + a, ?_, by simp, hvsuff_head⟩
          rw [repeatWord_two, hv_eq, ha]
          conv_lhs => rw [hconst]
          simp only [List.nil_append, ← List.append_assoc, ← List.replicate_add]
          congr 2; omega
        · rcases hp with hpw | hpv
          · rw [hconst, List.count_replicate] at hpw
            simp only [beq_iff_eq, Ne.symm hpf, ↓reduceIte] at hpw
            exact absurd hpw (by decide)
          · exact hasOddChain_append_left_of_ne_head hpw_v hpv
              (by rw [hv_head]; exact fun h => hpf (Option.some.inj h).symm)
    · refine ⟨2, Or.inr rfl, ?_, ?_⟩
      · rw [repeatWord_two, List.append_assoc, List.head?_append_of_ne_nil _ hw_ne, hf]
      · intro p hp
        by_cases hpl : p = l
        · subst hpl
          rw [repeatWord_two, List.append_assoc]
          refine HasOddChain.append_right
            ((hasOddChain_iff_odd_count hpw_w p).mpr hw_odd) ?_
          rw [List.head?_append_of_ne_nil _ hw_ne, hf]
          exact fun h => ne_of_lt hlt (Option.some.inj h)
        · rcases hp with hpw | hpv
          · rw [repeatWord_two, List.append_assoc]
            exact hasOddChain_append_right_of_ne_last hpw_w hpw
              (by rw [hl]; exact fun h => hpl (Option.some.inj h).symm)
          · exact hasOddChain_append_left_of_ne_head hpw_v hpv
              (by rw [hv_head]; exact fun h => hpl (Option.some.inj h).symm)
  · refine ⟨1, Or.inl rfl, ?_, ?_⟩
    · rw [repeatWord_one, List.head?_append_of_ne_nil _ hw_ne, hf]
    · intro p hp
      rw [repeatWord_one]
      by_cases hpl : p = l
      · subst hpl
        by_cases hvh : v.head? = some p
        · have hsum_odd : Odd (w.count p + v.count p) := by
            rcases hp with hwo | hvo
            · have hve : Even (v.count p) := by
                rw [← Nat.not_odd_iff_even]
                intro hvo; exact hmerge ⟨hvh, hwo, hvo⟩
              exact hwo.add_even hve
            · have hwe : Even (w.count p) := by
                rw [← Nat.not_odd_iff_even]
                intro hwo; exact hmerge ⟨hvh, hwo, hvo⟩
              exact hwe.add_odd hvo
          rcases factor_block_decomp hpw_w p with ⟨wpref, wsuff, hw_eq, hwpref, hwsuff⟩
          have hwsuff_nil : wsuff = [] := by
            cases wsuff with
            | nil => rfl
            | cons s0 ss =>
              have hs_gt : p < s0 := hwsuff s0 List.mem_cons_self
              have hs_mem : s0 ∈ w := by rw [hw_eq]; simp
              exact absurd (le_getLast_of_pairwise hpw_w hl hs_mem) (not_le_of_gt hs_gt)
          subst hwsuff_nil
          simp only [List.append_nil] at hw_eq
          rcases factor_block_decomp hpw_v p with ⟨vpref, vsuff, hv_eq, hvpref, hvsuff⟩
          have hvpref_nil : vpref = [] := by
            cases vpref with
            | nil => rfl
            | cons s0 ss =>
              have hs_lt : s0 < p := hvpref s0 List.mem_cons_self
              have hs_mem : s0 ∈ v := by rw [hv_eq]; simp
              exact absurd (head_le_of_pairwise hpw_v hvh hs_mem) (not_le_of_gt hs_lt)
          subst hvpref_nil
          simp only [List.nil_append] at hv_eq
          rcases hsum_odd with ⟨m, hm⟩
          refine ⟨wpref, vsuff, m, ?_,
            fun h => lt_irrefl p (hwpref p (List.mem_of_getLast? h)),
            fun h => lt_irrefl p (hvsuff p (List.mem_of_head? h))⟩
          rw [hw_eq, hv_eq, List.append_assoc, ← List.append_assoc (List.replicate _ p),
            ← List.replicate_add, hm, List.append_assoc]
        · rcases hp with hpw | hpv
          · exact HasOddChain.append_right ((hasOddChain_iff_odd_count hpw_w p).mpr hpw) hvh
          · exact hasOddChain_append_left_of_ne_head hpw_v hpv hvh
      · rcases hp with hpw | hpv
        · exact hasOddChain_append_right_of_ne_last hpw_w hpw
            (by rw [hl]; exact fun h => hpl (Option.some.inj h).symm)
        · exact HasOddChain.append_left ((hasOddChain_iff_odd_count hpw_v p).mpr hpv)
            (by rw [hl]; exact fun h => hpl (Option.some.inj h).symm)

private lemma hasOddChain_append_of_disjoint_boundary_left {α : Type*} {L R : List α}
    {l f p : α} (hL : L.getLast? = some l) (hR : R.head? = some f) (hne : l ≠ f)
    (hodd : HasOddChain p L) : HasOddChain p (L ++ R) := by
  rcases hodd with ⟨x, y, m, heq, hx, hy⟩
  refine ⟨x, y ++ R, m, by rw [heq]; simp [List.append_assoc], hx, ?_⟩
  cases y with
  | nil =>
    have hpl : p = l := by
      rw [heq, List.append_nil] at hL
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hL
      simp only [List.getLast?_replicate, Nat.add_eq_zero_iff, Nat.mul_eq_zero,
        OfNat.ofNat_ne_zero, false_or, one_ne_zero, and_false, ↓reduceIte,
        Option.some.injEq] at hL
      exact hL
    rw [List.nil_append, hR, hpl]
    exact fun h => hne (Option.some.inj h).symm
  | cons y0 ys => simpa using hy

private lemma hasOddChain_append_of_disjoint_boundary_right {α : Type*} {L R : List α}
    {l f p : α} (hL : L.getLast? = some l) (hR : R.head? = some f) (hne : l ≠ f)
    (hodd : HasOddChain p R) : HasOddChain p (L ++ R) := by
  rcases hodd with ⟨x, y, m, heq, hx, hy⟩
  refine ⟨L ++ x, y, m, by rw [heq]; simp [List.append_assoc], ?_, hy⟩
  cases x with
  | nil =>
    have hpf : p = f := by
      rw [heq, List.nil_append] at hR
      simp only [List.replicate_succ, List.cons_append, List.head?_cons, Option.some.injEq] at hR
      exact hR
    rw [List.append_nil, hL, hpf]
    exact fun h => hne (Option.some.inj h)
  | cons x0 xs =>
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x0 xs)]
    exact hx

private lemma exists_head_of_ne_nil {α : Type*} {w : List α} (hw : w ≠ []) :
    ∃ a, w.head? = some a := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a _ => exact ⟨a, rfl⟩

/-- Star-move complement-language construction: given factorizations of `witnessWord n k₀ i` and
`witnessWord n k₀ j` for `i < j`, selects `u ∈ {uᵢ, uⱼ}`, `v ∈ {vᵢ, vⱼ}`, and `m₁, m₂ ∈ {1, 2}`
so that `u ++ repeatWord m₁ wⱼ ++ repeatWord m₂ wᵢ ++ v ∈ (lang n)ᶜ`. -/
theorem starMove_word_in_compl_lang {n k₀ : ℕ} {i j : Fin n} (hij : i < j)
    {uᵢ wᵢ vᵢ uⱼ wⱼ vⱼ : List (Fin n)}
    (hdecᵢ : witnessWord n k₀ i = uᵢ ++ wᵢ ++ vᵢ) (hiw : i ∈ wᵢ)
    (hdecⱼ : witnessWord n k₀ j = uⱼ ++ wⱼ ++ vⱼ) (hjw : j ∈ wⱼ) :
    ∃ (u v : List (Fin n)) (m₁ m₂ : ℕ),
      (u = uᵢ ∨ u = uⱼ) ∧ (v = vᵢ ∨ v = vⱼ) ∧
      (m₁ = 1 ∨ m₁ = 2) ∧ (m₂ = 1 ∨ m₂ = 2) ∧
      u ++ repeatWord m₁ wⱼ ++ repeatWord m₂ wᵢ ++ v ∈ (lang n)ᶜ := by
  have hpw_allᵢ : (uᵢ ++ wᵢ ++ vᵢ).Pairwise (· ≤ ·) := hdecᵢ ▸ witnessWord_pairwise_le n k₀ i
  have hpw_allⱼ : (uⱼ ++ wⱼ ++ vⱼ).Pairwise (· ≤ ·) := hdecⱼ ▸ witnessWord_pairwise_le n k₀ j
  have hpw_uᵢ : uᵢ.Pairwise (· ≤ ·) :=
    (List.pairwise_append.mp (List.pairwise_append.mp hpw_allᵢ).1).1
  have hpw_wᵢ : wᵢ.Pairwise (· ≤ ·) := pairwise_le_of_factor hpw_allᵢ
  have hpw_vᵢ : vᵢ.Pairwise (· ≤ ·) := (List.pairwise_append.mp hpw_allᵢ).2.1
  have hpw_uⱼ : uⱼ.Pairwise (· ≤ ·) :=
    (List.pairwise_append.mp (List.pairwise_append.mp hpw_allⱼ).1).1
  have hpw_wⱼ : wⱼ.Pairwise (· ≤ ·) := pairwise_le_of_factor hpw_allⱼ
  have hpw_vⱼ : vⱼ.Pairwise (· ≤ ·) := (List.pairwise_append.mp hpw_allⱼ).2.1
  have hdom_u : ∃ u : List (Fin n), (u = uᵢ ∨ u = uⱼ) ∧ u.Pairwise (· ≤ ·) ∧
      (∀ p, Odd (uᵢ.count p) → Odd (u.count p)) ∧
      (∀ p, Odd (uⱼ.count p) → Odd (u.count p)) := by
    rcases exists_dominating_prefix uᵢ uⱼ
        (fun p q => odd_count_prefix_downward hdecᵢ hiw)
        (fun p q => odd_count_prefix_downward hdecⱼ hjw) with h12 | h21
    · exact ⟨uⱼ, Or.inr rfl, hpw_uⱼ, h12, fun _ h => h⟩
    · exact ⟨uᵢ, Or.inl rfl, hpw_uᵢ, fun _ h => h, h21⟩
  have hdom_v : ∃ v : List (Fin n), (v = vᵢ ∨ v = vⱼ) ∧ v.Pairwise (· ≤ ·) ∧
      (∀ p, Odd (vᵢ.count p) → Odd (v.count p)) ∧
      (∀ p, Odd (vⱼ.count p) → Odd (v.count p)) := by
    rcases exists_dominating_suffix vᵢ vⱼ
        (fun p q => odd_count_suffix_upward hdecᵢ hiw)
        (fun p q => odd_count_suffix_upward hdecⱼ hjw) with h12 | h21
    · exact ⟨vⱼ, Or.inr rfl, hpw_vⱼ, h12, fun _ h => h⟩
    · exact ⟨vᵢ, Or.inl rfl, hpw_vᵢ, fun _ h => h, h21⟩
  rcases hdom_u with ⟨u, hu_mem, hpw_u, hu_domᵢ, hu_domⱼ⟩
  rcases hdom_v with ⟨v, hv_mem, hpw_v, hv_domᵢ, hv_domⱼ⟩
  have hcover : ∀ p : Fin n,
      Odd (u.count p) ∨ Odd (wⱼ.count p) ∨ Odd (wᵢ.count p) ∨ Odd (v.count p) := by
    intro p
    rcases lt_trichotomy p i with hlt | heq_pi | hgt
    · have hp_not_vᵢ : p ∉ vᵢ := fun hpv =>
        not_lt_of_ge ((List.pairwise_append.mp hpw_allᵢ).2.2 i
          (List.mem_append_right uᵢ hiw) p hpv) hlt
      have hsum : uᵢ.count p + wᵢ.count p = 2 * k₀ + 1 := by
        have hc := count_witnessWord n k₀ i p
        rw [hdecᵢ, List.count_append, List.count_append, List.count_eq_zero.mpr hp_not_vᵢ,
          add_zero, blockLen_of_ne k₀ (ne_of_lt hlt)] at hc
        exact hc
      by_cases hodd_w : Odd (wᵢ.count p)
      · exact Or.inr (Or.inr (Or.inl hodd_w))
      · rw [Nat.not_odd_iff_even] at hodd_w
        rcases hodd_w with ⟨t, ht⟩
        exact Or.inl (hu_domᵢ p ⟨k₀ - t, by omega⟩)
    · subst heq_pi
      have hi_not_vⱼ : p ∉ vⱼ := fun hiv =>
        not_lt_of_ge ((List.pairwise_append.mp hpw_allⱼ).2.2 j
          (List.mem_append_right uⱼ hjw) p hiv) hij
      have hsum : uⱼ.count p + wⱼ.count p = 2 * k₀ + 1 := by
        have hc := count_witnessWord n k₀ j p
        rw [hdecⱼ, List.count_append, List.count_append, List.count_eq_zero.mpr hi_not_vⱼ,
          add_zero, blockLen_of_ne k₀ (ne_of_lt hij)] at hc
        exact hc
      by_cases hodd_w : Odd (wⱼ.count p)
      · exact Or.inr (Or.inl hodd_w)
      · rw [Nat.not_odd_iff_even] at hodd_w
        rcases hodd_w with ⟨t, ht⟩
        exact Or.inl (hu_domⱼ p ⟨k₀ - t, by omega⟩)
    · have hp_not_uᵢ : p ∉ uᵢ := fun hpu =>
        not_lt_of_ge ((List.pairwise_append.mp (List.pairwise_append.mp hpw_allᵢ).1).2.2
          p hpu i hiw) hgt
      have hsum : wᵢ.count p + vᵢ.count p = 2 * k₀ + 1 := by
        have hc := count_witnessWord n k₀ i p
        rw [hdecᵢ, List.count_append, List.count_append, List.count_eq_zero.mpr hp_not_uᵢ,
          zero_add, blockLen_of_ne k₀ (ne_of_gt hgt)] at hc
        exact hc
      by_cases hodd_w : Odd (wᵢ.count p)
      · exact Or.inr (Or.inr (Or.inl hodd_w))
      · rw [Nat.not_odd_iff_even] at hodd_w
        rcases hodd_w with ⟨t, ht⟩
        exact Or.inr (Or.inr (Or.inr (hv_domᵢ p ⟨k₀ - t, by omega⟩)))
  have hwᵢ_ne : wᵢ ≠ [] := List.ne_nil_of_mem hiw
  have hwⱼ_ne : wⱼ ≠ [] := List.ne_nil_of_mem hjw
  rcases exists_head_of_ne_nil hwᵢ_ne with ⟨fᵢ, hfᵢ⟩
  rcases Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hwᵢ_ne) with ⟨lᵢ, hlᵢ⟩
  rcases exists_head_of_ne_nil hwⱼ_ne with ⟨fⱼ, hfⱼ⟩
  rcases Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hwⱼ_ne) with ⟨lⱼ, hlⱼ⟩
  have hne_lⱼ_fᵢ : lⱼ ≠ fᵢ := ne_of_gt (lt_of_lt_of_le
    (lt_of_le_of_lt (head_le_of_pairwise hpw_wᵢ hfᵢ hiw) hij)
    (le_getLast_of_pairwise hpw_wⱼ hlⱼ hjw))
  rcases exists_left_repeat_odd_chains hpw_u hpw_wⱼ hwⱼ_ne hfⱼ hlⱼ with
    ⟨m₁, hm₁_val, hleft_last, hleft_odd⟩
  rcases exists_right_repeat_odd_chains hpw_wᵢ hpw_v hwᵢ_ne hfᵢ hlᵢ with
    ⟨m₂, hm₂_val, hright_head, hright_odd⟩
  refine ⟨u, v, m₁, m₂, hu_mem, hv_mem, hm₁_val, hm₂_val, ?_⟩
  rw [mem_compl_lang_iff]
  intro p
  have heq_cat : u ++ repeatWord m₁ wⱼ ++ repeatWord m₂ wᵢ ++ v =
      (u ++ repeatWord m₁ wⱼ) ++ (repeatWord m₂ wᵢ ++ v) := by
    simp [List.append_assoc]
  rw [heq_cat]
  rcases hcover p with hpu | hpwⱼ | hpwᵢ | hpv
  · exact hasOddChain_append_of_disjoint_boundary_left hleft_last hright_head hne_lⱼ_fᵢ
      (hleft_odd p (Or.inl hpu))
  · exact hasOddChain_append_of_disjoint_boundary_left hleft_last hright_head hne_lⱼ_fᵢ
      (hleft_odd p (Or.inr hpwⱼ))
  · exact hasOddChain_append_of_disjoint_boundary_right hleft_last hright_head hne_lⱼ_fᵢ
      (hright_odd p (Or.inl hpwᵢ))
  · exact hasOddChain_append_of_disjoint_boundary_right hleft_last hright_head hne_lⱼ_fᵢ
      (hright_odd p (Or.inr hpv))

end StarHierarchy

end Papers.arxiv_2109_08324
