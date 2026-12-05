module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miikka Vilander, "Games for Succinctness of Regular Expressions", arXiv:2109.08324 (v1),
https://arxiv.org/abs/2109.08324 (also published in EPTCS 346, 2021, pp. 258-272,
doi:10.4204/EPTCS.346.17). Original paper copyright (c) 2021 Miikka Vilander, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2109_08324.StarHierarchyMove

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Star-Count Hierarchy for Regular Expressions over Star-Free Expressions

This module completes the formalization of Section 5 of Miikka Vilander, *Games for Succinctness
of Regular Expressions* (`arXiv:2109.08324v1`):

- Delilah's winning invariant `StarHierarchy.GameInvariant` in $\mathrm{RESFS}(k, s, A, B)$ and
  its inductive preservation across all six moves (`StarHierarchy.delilahWins_of_gameInvariant`).
- Delilah's winning strategy from the initial position $(k_0, n - 1, L_{n, k_0}, L_n^c)$
  (`StarHierarchy.delilahWins_witness`).
- **Theorem 5.1**: Every RE over star-free expression defining $L_n$ has at least $n$ stars
  (`StarHierarchy.le_starCount_of_reOverStarFree`), yielding a strict hierarchy in star count
  already at star height one (`StarHierarchy.starCount_hierarchy`).

All declarations live in `Papers.arxiv_2109_08324`.

## Main declarations

- `StarHierarchy.GameInvariant`: Delilah's three-condition invariant for $\mathrm{RESFS}$.
- `StarHierarchy.delilahWins_of_gameInvariant`, `StarHierarchy.delilahWins_witness`.
- `StarHierarchy.le_starCount_of_reOverStarFree`: **Theorem 5.1** of Vilander (2021).
- `StarHierarchy.starCount_hierarchy`: strict star-count hierarchy for RE over star-free
  expressions (upper bound $n$ via `StarHierarchy.reOfLang`, lower bound $n$ via Theorem 5.1).

## Source correspondence

Corresponds to Section 5 of `regame.tex`:
- Theorem 5.1 (line 416) — `StarHierarchy.le_starCount_of_reOverStarFree`,
  `StarHierarchy.starCount_hierarchy`.
-/

@[expose] public section

namespace Papers.arxiv_2109_08324

open scoped Computability

namespace StarHierarchy

/-! ### Delilah's winning invariant and Theorem 5.1 -/

/-- Delilah's invariant in $\mathrm{RESFS}(k, s, A, B)$ for the proof of Theorem 5.1:
there is a subset `I : Finset (Fin n)` with `s < I.card`, together with factorizations
`witnessWord n k₀ i = u i ++ w i ++ v i` for each `i ∈ I` such that `w i ∈ A`,
`(w i).count i ≥ k + 1` (equivalently `a_i^{k+1}` is a subword of `w i`), and whenever
`i, j ∈ I` and `u i ++ r ++ v j ∈ (lang n)ᶜ`, we have `r ∈ B`. -/
def GameInvariant (n k₀ k s : ℕ) (A B : Language (Fin n)) : Prop :=
  ∃ (I : Finset (Fin n)) (u w v : Fin n → List (Fin n)),
    s < I.card ∧
    (∀ i ∈ I, w i ∈ A ∧ witnessWord n k₀ i = u i ++ w i ++ v i ∧ k + 1 ≤ (w i).count i) ∧
    (∀ i ∈ I, ∀ j ∈ I, ∀ r : List (Fin n), u i ++ r ++ v j ∈ (lang n)ᶜ → r ∈ B)

/-- Main game lemma for Theorem 5.1: whenever `GameInvariant n k₀ k s A B` holds, Delilah has a
winning strategy in $\mathrm{RESFS}(k, s, A, B)$. -/
theorem delilahWins_of_gameInvariant {n k₀ k s : ℕ} {A B : Language (Fin n)}
    (hinv : GameInvariant n k₀ k s A B) :
    RESFS.DelilahWins k s A B := by
  intro hS
  induction hS with
  | @charMove k s A B hk a hA hB =>
    rcases hinv with ⟨I, u, w, v, hcard, hfac, _⟩
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨i, hi⟩
    rcases hfac i hi with ⟨hwA, _, hcnt⟩
    have hlen : k + 1 ≤ (w i).length := le_trans hcnt (List.count_le_length)
    have hweq : w i = a.toList := hA (w i) hwA
    have hlen1 : (w i).length ≤ 1 := by
      rw [hweq]; cases a <;> simp [Option.toList]
    omega
  | @emptyMove k s A B hk hA =>
    rcases hinv with ⟨I, u, w, v, hcard, hfac, _⟩
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨i, hi⟩
    exact Language.notMem_zero (w i) (hA ▸ (hfac i hi).1)
  | @unionMove k s A B hk A₁ A₂ hA₁ hA₂ hU k₁ k₂ s₁ s₂ hksum hssum h₁ h₂ ih₁ ih₂ =>
    classical
    rcases hinv with ⟨I, u, w, v, hcard, hfac, hB⟩
    set I₁ : Finset (Fin n) := I.filter (fun i => w i ∈ A₁)
    set I₂ : Finset (Fin n) := I.filter (fun i => w i ∈ A₂)
    have hsub : I ⊆ I₁ ∪ I₂ := by
      intro i hi
      have hmem : w i ∈ A₁ + A₂ := hU.symm ▸ (hfac i hi).1
      rcases hmem with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, h2⟩)
    have hcard_le : I.card ≤ I₁.card + I₂.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le I₁ I₂)
    by_cases h1 : s₁ < I₁.card
    · refine ih₁ ⟨I₁, u, w, v, h1, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiI, hw1⟩
        rcases hfac i hiI with ⟨_, hdec, hcnt⟩
        exact ⟨hw1, hdec, by omega⟩
      · intro i hi j hj r hr
        exact hB i (Finset.mem_of_mem_filter i hi) j (Finset.mem_of_mem_filter j hj) r hr
    · have h2 : s₂ < I₂.card := by omega
      refine ih₂ ⟨I₂, u, w, v, h2, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiI, hw2⟩
        rcases hfac i hiI with ⟨_, hdec, hcnt⟩
        exact ⟨hw2, hdec, by omega⟩
      · intro i hi j hj r hr
        exact hB i (Finset.mem_of_mem_filter i hi) j (Finset.mem_of_mem_filter j hj) r hr
  | @catMove k s A B hk splitA hsplitA chooseB k₁ k₂ s₁ s₂ hksum hssum h₁ h₂ ih₁ ih₂ =>
    classical
    rcases hinv with ⟨I, u, w, v, hcard, hfac, hB⟩
    set A₁ : Language (Fin n) := {x | ∃ z, ∃ hz : z ∈ A, (splitA z hz).1 = x}
    set A₂ : Language (Fin n) := {x | ∃ z, ∃ hz : z ∈ A, (splitA z hz).2 = x}
    set B₁ : Language (Fin n) := {x | ∃ z, ∃ hz : z ∈ B, ∃ z₁ z₂, ∃ h : z₁ ++ z₂ = z,
      chooseB z hz z₁ z₂ h = false ∧ z₁ = x}
    set B₂ : Language (Fin n) := {x | ∃ z, ∃ hz : z ∈ B, ∃ z₁ z₂, ∃ h : z₁ ++ z₂ = z,
      chooseB z hz z₁ z₂ h = true ∧ z₂ = x}
    let w₁ : Fin n → List (Fin n) := fun i =>
      if hi : i ∈ I then (splitA (w i) (hfac i hi).1).1 else []
    let w₂ : Fin n → List (Fin n) := fun i =>
      if hi : i ∈ I then (splitA (w i) (hfac i hi).1).2 else []
    have hw_cat : ∀ i ∈ I, w₁ i ++ w₂ i = w i := fun i hi => by
      simp only [w₁, w₂, hi, ↓reduceDIte]
      exact hsplitA (w i) (hfac i hi).1
    set I₁ : Finset (Fin n) := I.filter (fun i => k₁ + 1 ≤ (w₁ i).count i)
    set I₂ : Finset (Fin n) := I.filter (fun i => k₂ + 1 ≤ (w₂ i).count i)
    have hsub : I ⊆ I₁ ∪ I₂ := by
      intro i hi
      have hcnt_sum : (w₁ i).count i + (w₂ i).count i = (w i).count i := by
        rw [← List.count_append, hw_cat i hi]
      have hcnt : k + 1 ≤ (w i).count i := (hfac i hi).2.2
      by_cases hc1 : k₁ + 1 ≤ (w₁ i).count i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hc1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, by omega⟩)
    have hcard_le : I.card ≤ I₁.card + I₂.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le I₁ I₂)
    by_cases h1 : s₁ < I₁.card
    · by_cases hB₁ : ∀ i ∈ I₁, ∀ j ∈ I₁, ∀ r : List (Fin n),
          u i ++ r ++ (w₂ j ++ v j) ∈ (lang n)ᶜ → r ∈ B₁
      · refine ih₁ ⟨I₁, u, w₁, fun j => w₂ j ++ v j, h1, ?_, hB₁⟩
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiI, hcnt1⟩
        refine ⟨⟨w i, (hfac i hiI).1, by simp [w₁, hiI]⟩, ?_, hcnt1⟩
        rw [(hfac i hiI).2.1, ← hw_cat i hiI]
        simp [List.append_assoc]
      · push Not at hB₁
        rcases hB₁ with ⟨i, hi, j, hj, r, hcompl, hr_not_B₁⟩
        have hiI : i ∈ I := Finset.mem_of_mem_filter i hi
        have hjI : j ∈ I := Finset.mem_of_mem_filter j hj
        have hrw₂_B : r ++ w₂ j ∈ B := by
          refine hB i hiI j hjI (r ++ w₂ j) ?_
          simpa [List.append_assoc] using hcompl
        cases hc : chooseB (r ++ w₂ j) hrw₂_B r (w₂ j) rfl with
        | false =>
          exact hr_not_B₁ ⟨r ++ w₂ j, hrw₂_B, r, w₂ j, rfl, hc, rfl⟩
        | true =>
          have hw₂_A₂ : w₂ j ∈ A₂ := ⟨w j, (hfac j hjI).1, by simp [w₂, hjI]⟩
          have hw₂_B₂ : w₂ j ∈ B₂ := ⟨r ++ w₂ j, hrw₂_B, r, w₂ j, rfl, hc, rfl⟩
          exact RESFS.delilahWins_of_mem_inter hw₂_A₂ hw₂_B₂ h₂
    · have h2 : s₂ < I₂.card := by omega
      by_cases hB₂ : ∀ i ∈ I₂, ∀ j ∈ I₂, ∀ r : List (Fin n),
          (u i ++ w₁ i) ++ r ++ v j ∈ (lang n)ᶜ → r ∈ B₂
      · refine ih₂ ⟨I₂, fun i => u i ++ w₁ i, w₂, v, h2, ?_, hB₂⟩
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiI, hcnt2⟩
        refine ⟨⟨w i, (hfac i hiI).1, by simp [w₂, hiI]⟩, ?_, hcnt2⟩
        rw [(hfac i hiI).2.1, ← hw_cat i hiI]
        simp [List.append_assoc]
      · push Not at hB₂
        rcases hB₂ with ⟨i, hi, j, hj, r, hcompl, hr_not_B₂⟩
        have hiI : i ∈ I := Finset.mem_of_mem_filter i hi
        have hjI : j ∈ I := Finset.mem_of_mem_filter j hj
        have hw₁r_B : w₁ i ++ r ∈ B := by
          refine hB i hiI j hjI (w₁ i ++ r) ?_
          simpa [List.append_assoc] using hcompl
        cases hc : chooseB (w₁ i ++ r) hw₁r_B (w₁ i) r rfl with
        | false =>
          have hw₁_A₁ : w₁ i ∈ A₁ := ⟨w i, (hfac i hiI).1, by simp [w₁, hiI]⟩
          have hw₁_B₁ : w₁ i ∈ B₁ := ⟨w₁ i ++ r, hw₁r_B, w₁ i, r, rfl, hc, rfl⟩
          exact RESFS.delilahWins_of_mem_inter hw₁_A₁ hw₁_B₁ h₁
        | true =>
          exact hr_not_B₂ ⟨w₁ i ++ r, hw₁r_B, w₁ i, r, rfl, hc, rfl⟩
  | @starMove k s A B hk hs hnilB splitA hne hflat helem chooseB hnext _ =>
    rcases hinv with ⟨I, u, w, v, hcard, hfac, hB⟩
    have hgt1 : 1 < I.card := by omega
    rcases Finset.one_lt_card.mp hgt1 with ⟨a, ha, b, hb, hab⟩
    have hex_pair : ∃ i ∈ I, ∃ j ∈ I, i < j := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, ha, b, hb, hlt⟩
      · exact ⟨b, hb, a, ha, hgt⟩
    rcases hex_pair with ⟨i, hi, j, hj, hij⟩
    rcases hfac i hi with ⟨hwᵢA, hdecᵢ, hcntᵢ⟩
    rcases hfac j hj with ⟨hwⱼA, hdecⱼ, hcntⱼ⟩
    have hiw : i ∈ w i := List.count_pos_iff.mp (by omega)
    have hjw : j ∈ w j := List.count_pos_iff.mp (by omega)
    rcases starMove_word_in_compl_lang hij hdecᵢ hiw hdecⱼ hjw with
      ⟨u', v', m₁, m₂, hu', hv', hm₁, hm₂, hcompl⟩
    set z : List (Fin n) := repeatWord m₁ (w j) ++ repeatWord m₂ (w i)
    have hzB : z ∈ B := by
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact hB i hi i hi z (by simpa [z, List.append_assoc] using hcompl)
      · exact hB i hi j hj z (by simpa [z, List.append_assoc] using hcompl)
      · exact hB j hj i hi z (by simpa [z, List.append_assoc] using hcompl)
      · exact hB j hj j hj z (by simpa [z, List.append_assoc] using hcompl)
    have hwᵢ_ne : w i ≠ [] := List.ne_nil_of_mem hiw
    have hwⱼ_ne : w j ≠ [] := List.ne_nil_of_mem hjw
    set spᵢ : List (List (Fin n)) := splitA (w i) hwᵢA hwᵢ_ne
    set spⱼ : List (List (Fin n)) := splitA (w j) hwⱼA hwⱼ_ne
    set zs : List (List (Fin n)) :=
      (List.replicate m₁ spⱼ).flatten ++ (List.replicate m₂ spᵢ).flatten
    have hzs_flat : zs.flatten = z := by
      have hflat_rep : ∀ (m : ℕ) (xs : List (List (Fin n))),
          (List.replicate m xs).flatten.flatten = repeatWord m xs.flatten := by
        intro m xs
        induction m with
        | zero => rfl
        | succ m ih =>
          simp only [List.replicate_succ, List.flatten_cons, List.flatten_append, repeatWord_succ]
          rw [ih]
      simp only [zs, z, List.flatten_append, hflat_rep]
      rw [hflat (w j) hwⱼA hwⱼ_ne, hflat (w i) hwᵢA hwᵢ_ne]
    let idx := chooseB z hzB zs hzs_flat
    have hmem_zs : zs.get idx ∈ zs := List.get_mem zs idx
    have hmem_A' : zs.get idx ∈
        {x | ∃ y, ∃ hy : y ∈ A, ∃ hne : y ≠ [], x ∈ splitA y hy hne} := by
      simp only [zs, List.mem_append, List.mem_flatten, List.mem_replicate] at hmem_zs
      rcases hmem_zs with ⟨l, ⟨_, rfl⟩, hl⟩ | ⟨l, ⟨_, rfl⟩, hl⟩
      · exact ⟨w j, hwⱼA, hwⱼ_ne, hl⟩
      · exact ⟨w i, hwᵢA, hwᵢ_ne, hl⟩
    have hmem_B' : zs.get idx ∈
        {x | ∃ y, ∃ hy : y ∈ B, ∃ ys : List (List (Fin n)), ∃ h : ys.flatten = y,
          ys.get (chooseB y hy ys h) = x} :=
      ⟨z, hzB, zs, hzs_flat, rfl⟩
    exact RESFS.delilahWins_of_mem_inter hmem_A' hmem_B' hnext
  | @negMove k s A B hk hnext _ =>
    rcases hinv with ⟨I, u, w, v, hcard, hfac, hB⟩
    have hne : I.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨i, hi⟩
    rcases hfac i hi with ⟨hwA, hdec, hcnt⟩
    rcases exists_negMove_partner hdec hcnt with ⟨r, hchain, hcompl⟩
    have hrB : r ∈ B := hB i hi i hi r hcompl
    exact RESFS.delilahWins_of_chainEquiv hrB hwA (hchain.symm.mono (by omega)) hnext

/-- Delilah wins $\mathrm{RESFS}(k_0, n - 1, L_{n, k_0}, L_n^c)$ whenever $1 \le n$ and
$1 \le k_0$ (in particular for all $k_0 \ge n$). -/
theorem delilahWins_witness (n k₀ : ℕ) (hn : 1 ≤ n) (hk₀ : 1 ≤ k₀) :
    RESFS.DelilahWins k₀ (n - 1) (witnessLang n k₀) (lang n)ᶜ := by
  refine delilahWins_of_gameInvariant (n := n) (k₀ := k₀)
    ⟨Finset.univ, fun _ => [], fun i => witnessWord n k₀ i, fun _ => [], ?_, ?_, ?_⟩
  · simp; omega
  · intro i _
    refine ⟨⟨i, rfl⟩, by simp, ?_⟩
    rw [count_witnessWord, blockLen_self]
    omega
  · intro _ _ _ _ r hr
    simpa using hr

/-- **Theorem 5.1** of Vilander (2021): any RE over star-free expression $R$ defining the
language $L_n$ (`StarHierarchy.lang n`) has at least $n$ stars. -/
theorem le_starCount_of_reOverStarFree (n : ℕ) (R : GeneralizedRegularExpression (Fin n))
    (hsf : R.IsReOverStarFree) (hL : R.matches' = lang n) :
    n ≤ R.starCount := by
  by_cases hn : n = 0
  · omega
  · by_contra hlt
    push Not at hlt
    set k₀ := max R.size 1
    have hS : RESFS.SamsonWins k₀ (n - 1) (witnessLang n k₀) (lang n)ᶜ := by
      refine RESFS.samsonWins_of_exists_reOverStarFree ⟨R, hsf, ?_, le_max_left _ _, by omega⟩
      have hsep : LanguageSeparates R.matches' (lang n) (lang n)ᶜ :=
        (languageSeparates_compl_iff_eq _ _).mpr hL
      exact hsep.mono (witnessLang_le_lang n k₀) le_rfl
    exact delilahWins_witness n k₀ (Nat.pos_of_ne_zero hn) (le_max_right _ _) hS

/-- Full star-count hierarchy corollary: for every `n : ℕ`, there is a language over `Fin n`
definable by an ordinary regular expression with exactly `n` stars (of star height at most 1),
yet no RE over star-free expression with strictly fewer than `n` stars can define it. -/
theorem starCount_hierarchy (n : ℕ) :
    ∃ L : Language (Fin n),
      (∃ R : RegularExpression (Fin n), R.matches' = L ∧ reStarCount R = n) ∧
      (∀ R : GeneralizedRegularExpression (Fin n),
        R.IsReOverStarFree → R.matches' = L → n ≤ R.starCount) :=
  ⟨lang n, ⟨reOfLang n, matches'_reOfLang n, starCount_reOfLang n⟩,
    le_starCount_of_reOverStarFree n⟩

end StarHierarchy

end Papers.arxiv_2109_08324
