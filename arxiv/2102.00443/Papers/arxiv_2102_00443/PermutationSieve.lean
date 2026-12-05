module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Pattern
   occurrences in k-ary words revisited: A few new and old observations", arXiv:2102.00443,
   https://arxiv.org/abs/2102.00443, DOI: https://doi.org/10.1016/j.jcta.2022.105596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.PatternOccurrence

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice

/-!
# Inclusion-Exclusion Word-to-Permutation Bridge and Section 4 Sieve

Formalizes the Section 1 permutation-word characterization (`main.tex:195`), Theorem 1.2(a)
(`\label{i^nSn}`, `\label{f_perm_n}`, Eq. (3)), the Section 4 exact-letter sieve (`\label{LnA}`
and intermediate sieve identities), the `12`-avoidance stars-and-bars formula and alternating
binomial identity (lines 598--602), and the Section 4 first-occurrence splitting upper bounds
(`\label{rel1}`, `\label{rel2}`, `\label{sdisc}`, Eqs. (17)--(19)) of
`main.tex` (`arXiv:2102.00443`) under standard Lean axioms.
Corollary 1.3 and its examples are formalized in `Papers/arxiv-2102.00443/Corollary13.lean`.

## Main declarations

- `mem_exactOccWords_constTwo_zero_univ_iff`.
- `exactOccExactLetterWords_eq_sdiff_biUnion`, `biUnion_exactOccWords_erase`,
  `not_biUnion_exactOccWords_erase_wordsOn_biUnion`, `not_biUnion_exactOccWords_erase_literal`,
  `inf'_exactOccWords_erase`, `card_exactOccExactLetterWords_eq_sum_powerset`,
  `card_exactOccExactLetterWords_fin_eq_alt_sum`.
- `card_exactOccSetPerm_eq_alt_sum`, `card_exactOccPerm_eq_alt_sum`.
- `card_exactOccExactLetterWords_zero_le`, `card_exactOccWords_univ_le_sum`.
- `card_exactOccWords_inc2_zero`, `sum_neg_one_pow_mul_choose_choose_eq_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443`):
- Section 1 (`\label{i^nSn}`, `\label{f_perm_n}`, lines 195, 207--210) & Section 4 (`\label{LnA}`,
  lines 558--584): `mem_exactOccWords_constTwo_zero_univ_iff`,
  `exactOccExactLetterWords_eq_sdiff_biUnion`, `biUnion_exactOccWords_erase`,
  `not_biUnion_exactOccWords_erase_wordsOn_biUnion`, `not_biUnion_exactOccWords_erase_literal`,
  `inf'_exactOccWords_erase`, `card_exactOccExactLetterWords_eq_sum_powerset`,
  `card_exactOccExactLetterWords_fin_eq_alt_sum`, `card_exactOccSetPerm_eq_alt_sum`,
  `card_exactOccPerm_eq_alt_sum`.
- Section 4 `12`-avoidance application (lines 598--602): `card_exactOccWords_inc2_zero`,
  `sum_neg_one_pow_mul_choose_choose_eq_one`.
- Section 4 splitting bounds (`\label{rel1}`, `\label{rel2}`, `\label{sdisc}`,
  lines 611--622): `List.card_exactOccWords_eq_sum_exactLetterWords`,
  `card_exactOccExactLetterWords_zero_le`, `card_exactOccWords_univ_le_sum`.

## Formalization notes

- **Section 4 union and intersection lines (lines 569, 573)**: line 569 is formalized as the
  word-set union identity `biUnion_exactOccWords_erase`, while the misparenthesized alphabet-union
  reading `exactOccWords v r (I.biUnion fun e ↦ A.erase e) n` is refuted in
  `not_biUnion_exactOccWords_erase_wordsOn_biUnion`; line 573 is formalized as
  `inf'_exactOccWords_erase`.
-/

@[expose] public section

namespace Papers.arxiv_2102_00443

open List

private lemma avoidsWordPattern_toWord_of_eq_entries {v : List (Fin 1)} (hv : 2 ≤ v.length)
    {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    AvoidsWordPattern v ω.toWord := by
  rw [avoidsWordPattern_iff_isEmpty]
  refine ⟨fun f ↦ ?_⟩
  let i₀ : Fin v.length := ⟨0, by omega⟩
  let i₁ : Fin v.length := ⟨1, by omega⟩
  have hlt : f i₀ < f i₁ := f.strictMono (Fin.lt_def.mpr (by decide : 0 < 1))
  have heq : ω.toWord.get (f i₀) = ω.toWord.get (f i₁) :=
    (isOrderIsomorphic_eq_iff f.orderIso_values i₀ i₁).mpr (Subsingleton.elim _ _)
  have hget : ∀ j : Fin ω.toWord.length,
      ω.toWord.get j = ω (j.cast (Equiv.Perm.length_toWord ω)) := fun j ↦ by
    rw [List.get_eq_getElem, Equiv.Perm.getElem_toWord]; rfl
  rw [hget, hget] at heq
  exact hlt.ne (Fin.ext (by simpa using congrArg Fin.val (ω.injective heq)))

section Section1PermWords

/-- Permutation-word characterization (`main.tex:195`): a word `w` of length `n` over `Fin n`
avoids `[0, 0]` (`11`) if and only if `w = ω.toWord` for some permutation `ω : Equiv.Perm (Fin n)`.
-/
theorem mem_exactOccWords_constTwo_zero_univ_iff {n : ℕ} {w : List (Fin n)} :
    w ∈ exactOccWords ([0, 0] : List (Fin 1)) 0 (Finset.univ : Finset (Fin n)) n ↔
      ∃ ω : Equiv.Perm (Fin n), ω.toWord = w := by
  rw [mem_exactOccWords, mem_wordsOn, and_iff_left (fun _ _ ↦ Finset.mem_univ _)]
  constructor
  · rintro ⟨hw_len, hw_cnt⟩
    have hinj : Function.Injective w.get := by
      intro i j hij
      by_contra hne
      have hpair : ∀ a b : Fin w.length, a < b → w.get a = w.get b → False := by
        intro a b hab heq
        let f : Fin ([0, 0] : List (Fin 1)).length ↪o Fin w.length :=
          OrderEmbedding.ofStrictMono (fun t : Fin 2 ↦ if t = 0 then a else b)
            fun x y hxy ↦ by
              fin_cases x <;> fin_cases y <;>
                first | exact absurd hxy (by decide) | exact hab
        have hiso : IsOrderIsomorphic (fun t ↦ w.get (f t)) ([0, 0] : List (Fin 1)).get := by
          rw [isOrderIsomorphic_def]
          intro x y
          have h0 : f 0 = a := rfl
          have h1 : f 1 = b := rfl
          rw [List.get_eq_getElem, List.get_eq_getElem] at heq
          fin_cases x <;> fin_cases y <;> simp [h0, h1, heq]
        exact ((avoidsWordPattern_iff_forall _ _).mp
          ((avoidsWordPattern_def _ _).mpr hw_cnt) f) hiso
      rcases lt_or_gt_of_ne hne with hij' | hji'
      · exact hpair i j hij' hij
      · exact hpair j i hji' hij.symm
    let g : Fin n → Fin n := fun i ↦ w.get (i.cast hw_len.symm)
    have hg_surj : Function.Surjective g :=
      Finite.surjective_of_injective (hinj.comp (Fin.cast_injective _))
    refine mem_exactLetterWords_univ_fin_iff.mp (mem_exactLetterWords.mpr ⟨hw_len, ?_⟩)
    refine Finset.eq_univ_iff_forall.mpr fun x ↦ mem_toFinset.mpr ?_
    obtain ⟨i, rfl⟩ := hg_surj x
    exact List.get_mem _ _
  · rintro ⟨ω, rfl⟩
    exact ⟨Equiv.Perm.length_toWord ω,
      (avoidsWordPattern_def _ _).mp (avoidsWordPattern_toWord_of_eq_entries (by decide) ω)⟩

end Section1PermWords

section Section4SieveIdentities

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Exact-letter sieve difference identity: words using every letter of `A` with `r` occurrences of
`v` are those words over `A` with `r` occurrences that omit no letter `e ∈ A`. -/
theorem exactOccExactLetterWords_eq_sdiff_biUnion (v : List α) (r : ℕ) (A : Finset β) (n : ℕ) :
    exactOccExactLetterWords v r A n =
      exactOccWords v r A n \ A.biUnion fun e ↦ exactOccWords v r (A.erase e) n := by
  ext w
  simp only [mem_exactOccExactLetterWords, exactLetterWords_eq_sdiff_biUnion, Finset.mem_sdiff,
    Finset.mem_biUnion, mem_exactOccWords, not_exists, not_and]
  exact ⟨fun ⟨⟨hwA, hnot⟩, hcnt⟩ ↦ ⟨⟨hwA, hcnt⟩, fun e heA hwe _ ↦ hnot e heA hwe⟩,
    fun ⟨⟨hwA, hcnt⟩, hnot⟩ ↦ ⟨⟨hwA, fun e heA hwe ↦ hnot e heA hwe hcnt⟩, hcnt⟩⟩

/-- Union sieve identity (`main.tex:569`): the union of `F_r^v(A_e^n)` over `e ∈ I` equals
`F_r^v(⋃_{e ∈ I} A_e^n)`, i.e., words in `⋃_{e ∈ I} wordsOn (A.erase e) n` with `r` occurrences of
`v`. -/
theorem biUnion_exactOccWords_erase (v : List α) (r : ℕ) (A I : Finset β) (n : ℕ) :
    I.biUnion (fun e ↦ exactOccWords v r (A.erase e) n) =
      (I.biUnion fun e ↦ wordsOn (A.erase e) n).filter fun w ↦ patternOccCount v w = r := by
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_filter, mem_exactOccWords]
  exact ⟨fun ⟨e, he, hw, hcnt⟩ ↦ ⟨⟨e, he, hw⟩, hcnt⟩, fun ⟨⟨e, he, hw⟩, hcnt⟩ ↦ ⟨e, he, hw, hcnt⟩⟩

/-- Refutation of the misparenthesized alphabet-union reading `F_r^v((⋃_{e ∈ I} A_e)^n)` of
`main.tex:569`: even for a nonempty proper subset `I ⊂ A`, `0 < n`, `2 ≤ v.length`, and
`v.toFinset.card < A.card`, `⋃_{e ∈ I} F_r^v(A_e^n)` can strictly differ from
`F_r^v((⋃_{e ∈ I} A_e)^n)` (e.g. at `v = [0, 0]`, `r = 0`, `A = univ : Finset (Fin 3)`,
`I = {0, 1}`, `n = 2`). -/
theorem not_biUnion_exactOccWords_erase_wordsOn_biUnion :
    ¬ (∀ (v : List (Fin 1)) (r : ℕ) (A I : Finset (Fin 3)) (n : ℕ),
      I.Nonempty → I ⊂ A → 0 < n → 2 ≤ v.length → v.toFinset.card < A.card →
      I.biUnion (fun e ↦ exactOccWords v r (A.erase e) n) =
        exactOccWords v r (I.biUnion fun e ↦ A.erase e) n) := by
  intro h
  have heq := h ([0, 0] : List (Fin 1)) 0 Finset.univ {0, 1} 2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hmemR : ([0, 1] : List (Fin 3)) ∈
      exactOccWords ([0, 0] : List (Fin 1)) 0
        (({0, 1} : Finset (Fin 3)).biUnion fun e ↦ (Finset.univ : Finset (Fin 3)).erase e) 2 := by
    decide
  have hnotL : ([0, 1] : List (Fin 3)) ∉
      ({0, 1} : Finset (Fin 3)).biUnion
        (fun e ↦ exactOccWords ([0, 0] : List (Fin 1)) 0
          ((Finset.univ : Finset (Fin 3)).erase e) 2) := by
    decide
  exact hnotL (heq ▸ hmemR)

/-- Refutation of the unguarded equality `⋃_{e ∈ I} F_r^v(A_e^n) = F_r^v((⋃_{e ∈ I} A_e)^n)`. -/
theorem not_biUnion_exactOccWords_erase_literal :
    ¬ (∀ {α β : Type} [LinearOrder α] [LinearOrder β]
      (v : List α) (r : ℕ) (A I : Finset β) (n : ℕ),
      I.biUnion (fun e ↦ exactOccWords v r (A.erase e) n) =
        exactOccWords v r (I.biUnion fun e ↦ A.erase e) n) := by
  intro h
  exact not_biUnion_exactOccWords_erase_wordsOn_biUnion
    fun v r A I n _ _ _ _ _ ↦ h v r A I n

/-- Intersection sieve identity: intersecting `exactOccWords v r (A.erase e) n` over a nonempty
subset `I` yields `exactOccWords v r (A \ I) n`. -/
theorem inf'_exactOccWords_erase (v : List α) (r : ℕ) (A : Finset β) {I : Finset β}
    (hI : I.Nonempty) (n : ℕ) :
    I.inf' hI (fun e ↦ exactOccWords v r (A.erase e) n) = exactOccWords v r (A \ I) n := by
  ext w
  simp only [Finset.mem_inf', mem_exactOccWords, mem_wordsOn, Finset.mem_erase, Finset.mem_sdiff]
  constructor
  · intro h
    obtain ⟨e₀, he₀⟩ := hI
    refine ⟨⟨(h e₀ he₀).1.1, fun x hx ↦ ⟨((h e₀ he₀).1.2 x hx).2, fun hxI ↦ ?_⟩⟩, (h e₀ he₀).2⟩
    exact ((h x hxI).1.2 x hx).1 rfl
  · rintro ⟨⟨hlen, hsub⟩, hcnt⟩ e heI
    exact ⟨⟨hlen, fun x hx ↦ ⟨fun hxe ↦ (hsub x hx).2 (hxe ▸ heI), (hsub x hx).1⟩⟩, hcnt⟩

/-- Inclusion-exclusion alternating powerset sum for exact-letter words (`main.tex:577--578`). -/
theorem card_exactOccExactLetterWords_eq_sum_powerset (v : List α) (r : ℕ) (A : Finset β)
    (n : ℕ) :
    ((exactOccExactLetterWords v r A n).card : ℤ) =
      ∑ I ∈ A.powerset, (-1 : ℤ) ^ I.card * ((exactOccWords v r (A \ I) n).card : ℤ) := by
  let W := exactOccWords v r A n
  let S : β → Finset {w : List β // w ∈ W} := fun e ↦ Finset.univ.filter fun w ↦ e ∉ w.1
  have hleft_card : (exactOccExactLetterWords v r A n).card = (A.inf fun e ↦ (S e)ᶜ).card := by
    have hmap : (A.inf fun e ↦ (S e)ᶜ).map ⟨Subtype.val, Subtype.coe_injective⟩ =
        exactOccExactLetterWords v r A n := by
      ext w
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_inf,
        Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not, S,
        mem_exactOccExactLetterWords, mem_exactLetterWords]
      constructor
      · rintro ⟨w, hwW, hmem, rfl⟩
        rw [mem_exactOccWords, mem_wordsOn] at hwW
        exact ⟨⟨hwW.1.1, Finset.ext fun a ↦
          ⟨fun ha ↦ hwW.1.2 a (mem_toFinset.mp ha), fun haA ↦ mem_toFinset.mpr (hmem a haA)⟩⟩,
          hwW.2⟩
      · rintro ⟨⟨hlen, hset⟩, hcnt⟩
        exact ⟨w, mem_exactOccWords.mpr
          ⟨mem_wordsOn.mpr ⟨hlen, fun x hx ↦ hset ▸ mem_toFinset.mpr hx⟩, hcnt⟩,
          fun e heA ↦ mem_toFinset.mp (hset.symm ▸ heA), rfl⟩
    rw [← hmap, Finset.card_map]
  have hinf_card : ∀ I : Finset β, (I.inf S).card = (exactOccWords v r (A \ I) n).card :=
    fun I ↦ by
      have hmap : (I.inf S).map ⟨Subtype.val, Subtype.coe_injective⟩ =
          exactOccWords v r (A \ I) n := by
        ext w
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_inf,
          Finset.mem_filter, Finset.mem_univ, true_and, S, mem_exactOccWords, mem_wordsOn,
          Finset.mem_sdiff]
        constructor
        · rintro ⟨w, hwW, hmem, rfl⟩
          rw [mem_exactOccWords, mem_wordsOn] at hwW
          exact ⟨⟨hwW.1.1, fun x hx ↦ ⟨hwW.1.2 x hx, fun hxI ↦ hmem x hxI hx⟩⟩, hwW.2⟩
        · rintro ⟨⟨hlen, hsub⟩, hcnt⟩
          exact ⟨w, mem_exactOccWords.mpr
            ⟨mem_wordsOn.mpr ⟨hlen, fun x hx ↦ (hsub x hx).1⟩, hcnt⟩,
            fun e heI hew ↦ (hsub e hew).2 heI, rfl⟩
      rw [← hmap, Finset.card_map]
  rw [hleft_card, Finset.inclusion_exclusion_card_inf_compl A S]
  simp_rw [hinf_card]

end Section4SieveIdentities

section InclusionExclusionAndSplitting

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

private lemma powerset_eq_biUnion_powersetCard (n : ℕ) :
    (Finset.univ : Finset (Fin n)).powerset =
      (Finset.range (n + 1)).biUnion fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j := by
  ext t; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_powersetCard]
  exact ⟨fun ht ↦ ⟨t.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_card ht), ht, rfl⟩,
    fun ⟨_, _, ht, _⟩ ↦ ht⟩

private lemma pairwiseDisjoint_powersetCard (n : ℕ) :
    (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint
      fun j ↦ (Finset.univ : Finset (Fin n)).powersetCard j := fun _ _ _ _ hne ↦ by
  change _root_.Disjoint _ _; rw [Finset.disjoint_left]; intro _ h₁ h₂
  exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)

/-- Alternating binomial sum over `Fin a` alphabets for exact-letter occurrence enumeration
(`main.tex:582`). -/
theorem card_exactOccExactLetterWords_fin_eq_alt_sum (v : List α) (r a : ℕ) {n : ℕ}
    (hn : 0 < n) :
    ((exactOccExactLetterWords v r (Finset.univ : Finset (Fin a)) n).card : ℤ) =
      ((exactOccWords v r (Finset.univ : Finset (Fin a)) n).card : ℤ) +
        ∑ k ∈ Finset.Icc 1 (a - 1), (-1 : ℤ) ^ k * (a.choose k : ℤ) *
          ((exactOccWords v r (Finset.univ : Finset (Fin (a - k))) n).card : ℤ) := by
  rcases a with _ | a
  · have hemp : Finset.Icc 1 (0 - 1) = ∅ := Finset.Icc_eq_empty (by decide)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h1 : exactOccExactLetterWords v r (Finset.univ : Finset (Fin 0)) (m + 1) = ∅ := by
      rw [show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, exactOccExactLetterWords_def,
        exactLetterWords_def, wordsOn_empty_succ, Finset.filter_empty, Finset.filter_empty]
    have h2 : exactOccWords v r (Finset.univ : Finset (Fin 0)) (m + 1) = ∅ := by
      rw [show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, exactOccWords_def,
        wordsOn_empty_succ, Finset.filter_empty]
    rw [hemp, h1, h2]
    simp
  · let U : Finset (Fin (a + 1)) := Finset.univ
    rw [card_exactOccExactLetterWords_eq_sum_powerset v r U n,
      show U.powerset = (Finset.range (a + 2)).biUnion fun j ↦ U.powersetCard j from
        powerset_eq_biUnion_powersetCard (a + 1),
      Finset.sum_biUnion (pairwiseDisjoint_powersetCard (a + 1))]
    have hterm : ∀ k ∈ Finset.range (a + 2),
        (∑ I ∈ U.powersetCard k, (-1 : ℤ) ^ I.card * ((exactOccWords v r (U \ I) n).card : ℤ)) =
        (-1 : ℤ) ^ k * ((a + 1).choose k : ℤ) *
          ((exactOccWords v r (Finset.univ : Finset (Fin (a + 1 - k))) n).card : ℤ) := by
      intro k _
      have hconst : ∀ I ∈ U.powersetCard k,
          (-1 : ℤ) ^ I.card * ((exactOccWords v r (U \ I) n).card : ℤ) = (-1 : ℤ) ^ k *
            ((exactOccWords v r (Finset.univ : Finset (Fin (a + 1 - k))) n).card : ℤ) := by
        intro I hI
        obtain ⟨hIU, hcard⟩ := Finset.mem_powersetCard.mp hI
        have hdiff : (U \ I).card = (Finset.univ : Finset (Fin (a + 1 - k))).card := by
          rw [Finset.card_sdiff_of_subset hIU, Finset.card_univ, Fintype.card_fin,
            Finset.card_univ, Fintype.card_fin, hcard]
        rw [hcard, card_exactOccWords_eq_of_card_eq v r hdiff n]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        show U.card = a + 1 by simp [U], nsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ]
    have ha_zero : (exactOccWords v r (Finset.univ : Finset (Fin (a + 1 - (a + 1)))) n).card =
        0 := by
      rw [Nat.sub_self, show (Finset.univ : Finset (Fin 0)) = ∅ from rfl]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [exactOccWords_def, wordsOn_empty_succ, Finset.filter_empty, Finset.card_empty]
    rw [ha_zero, Nat.cast_zero, mul_zero, add_zero, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)

/-- Inclusion-exclusion alternating sum for exact-count permutation enumeration across `P`. -/
theorem card_exactOccSetPerm_eq_alt_sum (P : Finset (List α)) (r : ℕ) {n : ℕ} (hn : 0 < n) :
    ((exactOccSetPerm P r n).card : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) *
        ((exactOccSetWords P r (Finset.univ : Finset (Fin k)) n).card : ℤ) := by
  let U : Finset (Fin n) := Finset.univ
  have hperm_eq : (exactOccSetPerm P r n).card = (exactOccSetExactLetterWords P r U n).card := by
    have himg : (exactOccSetPerm P r n).image Equiv.Perm.toWord =
        exactOccSetExactLetterWords P r U n := by
      ext w; constructor
      · rintro hw; obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hw
        exact mem_exactOccSetExactLetterWords.mpr
          ⟨toWord_mem_exactLetterWords ω, mem_exactOccSetPerm.mp hω⟩
      · intro hw; obtain ⟨hwl, hcnt⟩ := mem_exactOccSetExactLetterWords.mp hw
        obtain ⟨ω, rfl⟩ := mem_exactLetterWords_univ_fin_iff.mp hwl
        exact Finset.mem_image.mpr ⟨ω, mem_exactOccSetPerm.mpr hcnt, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Equiv.Perm.toWord_injective]
  let W := exactOccSetWords P r U n
  let S : Fin n → Finset {w : List (Fin n) // w ∈ W} := fun e ↦ Finset.univ.filter fun w ↦ e ∉ w.1
  have hleft_card : (exactOccSetExactLetterWords P r U n).card = (U.inf fun e ↦ (S e)ᶜ).card := by
    have hmap : (U.inf fun e ↦ (S e)ᶜ).map ⟨Subtype.val, Subtype.coe_injective⟩ =
        exactOccSetExactLetterWords P r U n := by
      ext w; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_inf,
        Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not, S,
        mem_exactOccSetExactLetterWords, mem_exactLetterWords]; constructor
      · rintro ⟨w, hwW, hmem, rfl⟩; rw [mem_exactOccSetWords, mem_wordsOn] at hwW
        exact ⟨⟨hwW.1.1, Finset.eq_univ_iff_forall.mpr fun e ↦
          mem_toFinset.mpr (hmem e (Finset.mem_univ e))⟩, hwW.2⟩
      · rintro ⟨⟨hlen, hset⟩, hcnt⟩
        exact ⟨w, mem_exactOccSetWords.mpr
          ⟨mem_wordsOn.mpr ⟨hlen, fun _ _ ↦ Finset.mem_univ _⟩, hcnt⟩,
          fun e _ ↦ mem_toFinset.mp (show e ∈ w.toFinset from hset.symm ▸ Finset.mem_univ e), rfl⟩
    rw [← hmap, Finset.card_map]
  have hinf_card : ∀ t : Finset (Fin n), (t.inf S).card = (exactOccSetWords P r (U \ t) n).card :=
    fun t ↦ by
      have hmap : (t.inf S).map ⟨Subtype.val, Subtype.coe_injective⟩ =
          exactOccSetWords P r (U \ t) n := by
        ext w; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
          Finset.mem_inf, Finset.mem_filter, Finset.mem_univ, true_and, S, mem_exactOccSetWords,
          mem_wordsOn, Finset.mem_sdiff]; constructor
        · rintro ⟨w, hwW, hmem, rfl⟩; rw [mem_exactOccSetWords, mem_wordsOn] at hwW
          exact ⟨⟨hwW.1.1, fun x hx ↦ ⟨Finset.mem_univ _, fun hxt ↦ hmem x hxt hx⟩⟩, hwW.2⟩
        · rintro ⟨⟨hlen, hsub⟩, hcnt⟩
          exact ⟨w, mem_exactOccSetWords.mpr
            ⟨mem_wordsOn.mpr ⟨hlen, fun _ _ ↦ Finset.mem_univ _⟩, hcnt⟩,
            fun e het hew ↦ (hsub e hew).2 het, rfl⟩
      rw [← hmap, Finset.card_map]
  rw [hperm_eq, hleft_card, Finset.inclusion_exclusion_card_inf_compl U S]; simp_rw [hinf_card]
  rw [show U.powerset = (Finset.range (n + 1)).biUnion fun j ↦ U.powersetCard j from
    powerset_eq_biUnion_powersetCard n, Finset.sum_biUnion (pairwiseDisjoint_powersetCard n)]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (∑ t ∈ U.powersetCard j, (-1 : ℤ) ^ t.card * ((exactOccSetWords P r (U \ t) n).card : ℤ)) =
      (-1 : ℤ) ^ j * (n.choose j : ℤ) *
        ((exactOccSetWords P r (Finset.univ : Finset (Fin (n - j))) n).card : ℤ) := fun j _ ↦ by
    have hconst : ∀ t ∈ U.powersetCard j,
        (-1 : ℤ) ^ t.card * ((exactOccSetWords P r (U \ t) n).card : ℤ) = (-1 : ℤ) ^ j *
          ((exactOccSetWords P r (Finset.univ : Finset (Fin (n - j))) n).card : ℤ) := fun t ht ↦ by
      obtain ⟨htU, hcard⟩ := Finset.mem_powersetCard.mp ht
      have hdiff : (U \ t).card = (Finset.univ : Finset (Fin (n - j))).card := by
        rw [Finset.card_sdiff_of_subset htU, Finset.card_univ, Fintype.card_fin,
          Finset.card_univ, Fintype.card_fin, hcard]
      rw [hcard, card_exactOccSetWords_eq_of_card_eq P r hdiff n]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      show U.card = n by simp [U], nsmul_eq_mul]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ]
  have hn_zero : (exactOccSetWords P r (Finset.univ : Finset (Fin (n - n))) n).card = 0 := by
    rw [Nat.sub_self, show (Finset.univ : Finset (Fin 0)) = ∅ from rfl]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [exactOccSetWords_def, wordsOn_empty_succ, Finset.filter_empty, Finset.card_empty]
  rw [hn_zero, Nat.cast_zero, mul_zero, add_zero]
  refine Finset.sum_bij (fun j _ ↦ n - j)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, Nat.sub_le n j⟩)
    (fun _ hj₁ _ hj₂ h ↦ by
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
    (fun k hk ↦ ⟨n - k, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      by have := Finset.mem_Icc.mp hk; omega⟩)
    fun j hj ↦ by
      have hjlt : j < n := Finset.mem_range.mp hj
      rw [Nat.sub_sub_self hjlt.le, Nat.choose_symm hjlt.le]

/-- Inclusion-exclusion alternating sum for exact-count permutation enumeration of `v`. -/
theorem card_exactOccPerm_eq_alt_sum (v : List α) (r : ℕ) {n : ℕ} (hn : 0 < n) :
    ((exactOccPerm v r n).card : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) *
        ((exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℤ) := by
  simpa only [exactOccSetPerm_singleton, exactOccSetWords_singleton] using
    card_exactOccSetPerm_eq_alt_sum {v} r hn

/-- First-occurrence splitting upper bound for `v`-avoiding exact-letter words on `B : Finset β`.
-/
theorem card_exactOccExactLetterWords_zero_le (v : List α) (B : Finset β) (n : ℕ) :
    (exactOccExactLetterWords v 0 B n).card ≤
      n.choose B.card *
        (exactOccWords v 0 (Finset.univ : Finset (Fin B.card)) (n - B.card)).card *
        (exactOccPerm v 0 B.card).card := by
  by_cases hbn : n < B.card
  · have hemp : exactOccExactLetterWords v 0 B n = ∅ := by
      ext w; simp only [mem_exactOccExactLetterWords, mem_exactLetterWords, Finset.notMem_empty,
        iff_false, not_and]; rintro ⟨hlen, rfl⟩ -; have := w.toFinset_card_le; omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  rcases Nat.eq_zero_or_pos B.card with hB0 | hBpos
  · obtain rfl := Finset.card_eq_zero.mp hB0
    rcases n with _ | n
    · by_cases hnil : patternOccCount v ([] : List β) = 0
      · have h0 : patternOccCount v ([] : List (Fin 0)) = 0 := by
          have := patternOccCount_map_of_strictMono (f := (Fin.elim0 : Fin 0 → β))
            (fun a ↦ a.elim0) v ([] : List (Fin 0))
          simpa using this.symm.trans hnil
        have h1 : ([] : List (Fin 0)) ∈ exactOccWords v 0 (Finset.univ : Finset (Fin 0)) 0 :=
          mem_exactOccWords.mpr ⟨mem_wordsOn.mpr ⟨rfl, fun x hx ↦ by cases hx⟩, h0⟩
        have h2 : (1 : Equiv.Perm (Fin 0)) ∈ exactOccPerm v 0 0 := by
          rw [mem_exactOccPerm, List.eq_nil_of_length_eq_zero (Equiv.Perm.length_toWord _)]
          exact h0
        have hle1 : (exactOccExactLetterWords v 0 (∅ : Finset β) 0).card ≤ 1 :=
          (Finset.card_le_card (fun w hw ↦ Finset.mem_singleton.mpr (length_eq_zero_iff.mp
            (mem_exactLetterWords.mp (mem_exactOccExactLetterWords.mp hw).1).1))).trans (by simp)
        simp only [Finset.card_empty, Nat.choose_zero_right, Nat.sub_zero, one_mul]
        exact hle1.trans
          (Nat.mul_pos (Finset.card_pos.mpr ⟨[], h1⟩) (Finset.card_pos.mpr ⟨1, h2⟩))
      · have hemp : exactOccExactLetterWords v 0 (∅ : Finset β) 0 = ∅ := by
          ext w; simp only [mem_exactOccExactLetterWords, mem_exactLetterWords, length_eq_zero_iff,
            Finset.notMem_empty, iff_false, not_and]; rintro ⟨rfl, _⟩; exact hnil
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · rw [exactOccExactLetterWords_def, exactLetterWords_def, wordsOn_empty_succ,
        Finset.filter_empty, Finset.filter_empty, Finset.card_empty]; exact Nat.zero_le _
  let i := B.card; let φ : Fin i ↪o β := B.orderEmbOfFin rfl
  let ψ : β → Fin i := fun b ↦
    if hb : b ∈ B then (B.orderIsoOfFin rfl).symm ⟨b, hb⟩ else ⟨0, hBpos⟩
  have hφψ : ∀ b ∈ B, φ (ψ b) = b := fun b hb ↦ by
    simp only [ψ, hb, ↓reduceDIte, φ]
    exact congrArg Subtype.val ((B.orderIsoOfFin rfl).apply_symm_apply ⟨b, hb⟩)
  have hψφ : ∀ x : Fin i, ψ (φ x) = x := fun x ↦ by
    change (if hb : φ x ∈ B then (B.orderIsoOfFin rfl).symm ⟨φ x, hb⟩ else ⟨0, hBpos⟩) = x
    split_ifs with hb
    · exact (B.orderIsoOfFin rfl).symm_apply_apply x
    · exact absurd (Finset.orderEmbOfFin_mem B rfl x) hb
  have hmap_φψ : ∀ l : List β, (∀ b ∈ l, b ∈ B) → (l.map ψ).map φ = l := fun l hl ↦ by
    rw [List.map_map]; exact (List.map_congr_left fun b hb ↦ hφψ b (hl b hb)).trans (List.map_id l)
  let tgt := (Finset.powersetCard i (Finset.univ : Finset (Fin n))) ×ˢ
    ((exactOccWords v 0 (Finset.univ : Finset (Fin i)) (n - i)) ×ˢ (exactOccPerm v 0 i))
  have hsub_fin : ∀ (w : List β) (hw : w ∈ exactOccExactLetterWords v 0 B n),
      ∃ (S : Finset (Fin n)) (u₂ : List (Fin i)) (ω : Equiv.Perm (Fin i)), (S, u₂, ω) ∈ tgt ∧
        w.extractSubword (S.map (Fin.castOrderIso
          (mem_exactLetterWords.mp (mem_exactOccExactLetterWords.mp hw).1).1.symm).toEmbedding) =
          ω.toWord.map φ ∧
        w.extractSubword (S.map (Fin.castOrderIso
          (mem_exactLetterWords.mp (mem_exactOccExactLetterWords.mp hw).1).1.symm).toEmbedding)ᶜ =
          u₂.map φ := by
    intro w hw; obtain ⟨hw_elt, hw_occ⟩ := mem_exactOccExactLetterWords.mp hw
    obtain ⟨hw_len, hw_set⟩ := mem_exactLetterWords.mp hw_elt
    have hpos_ex : ∀ x : Fin i, ∃ p : Fin n, w.get (p.cast hw_len.symm) = φ x := fun x ↦ by
      have hx : φ x ∈ w.toFinset := hw_set.symm ▸ Finset.orderEmbOfFin_mem B rfl x
      obtain ⟨q, hq⟩ := mem_iff_get.mp (mem_toFinset.mp hx)
      exact ⟨q.cast hw_len, by simpa using hq⟩
    let pos : Fin i → Fin n := fun x ↦ Classical.choose (hpos_ex x)
    have hpos_spec : ∀ x : Fin i, w.get ((pos x).cast hw_len.symm) = φ x :=
      fun x ↦ Classical.choose_spec (hpos_ex x)
    let S : Finset (Fin n) := Finset.univ.image pos
    have hS_card : S.card = i := by
      rw [Finset.card_image_of_injective _ (fun x y hxy ↦ φ.injective <| by
        rw [← hpos_spec x, ← hpos_spec y, hxy]), Finset.card_univ, Fintype.card_fin]
    let S_w : Finset (Fin w.length) := S.map (Fin.castOrderIso hw_len.symm).toEmbedding
    have hSw_card : S_w.card = i := (Finset.card_map _).trans hS_card
    let u₁ : List (Fin i) := (w.extractSubword S_w).map ψ
    have hu₁_elt : u₁ ∈ exactLetterWords (Finset.univ : Finset (Fin i)) i := by
      rw [mem_exactLetterWords]
      refine ⟨by simp [u₁, length_extractSubword, hSw_card],
        Finset.eq_univ_iff_forall.mpr fun x ↦ mem_toFinset.mpr ?_⟩
      have hqx : (pos x).cast hw_len.symm ∈ S_w :=
        Finset.mem_map.mpr ⟨pos x, Finset.mem_image_of_mem _ (Finset.mem_univ x), rfl⟩
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp
        ((Finset.image_orderEmbOfFin_univ S_w rfl).symm ▸ hqx)
      have hk_ext : (w.extractSubword S_w).get (k.cast (length_extractSubword w S_w).symm) =
          φ x := by
        rw [get_extractSubword]
        have hidx : (k.cast (length_extractSubword w S_w).symm).cast (length_extractSubword w S_w) =
            k := Fin.ext rfl
        rw [hidx, hk]; exact hpos_spec x
      exact mem_map.mpr ⟨φ x, mem_iff_get.mpr ⟨_, hk_ext⟩, hψφ x⟩
    obtain ⟨ω, hω⟩ := mem_exactLetterWords_univ_fin_iff.mp hu₁_elt
    have hmap₁ : w.extractSubword S_w = ω.toWord.map φ := by
      rw [hω]; exact (hmap_φψ (w.extractSubword S_w) fun b hb ↦
        hw_set ▸ mem_toFinset.mpr ((extractSubword_sublist w S_w).mem hb)).symm
    have hω_occ : ω ∈ exactOccPerm v 0 i := by
      rw [mem_exactOccPerm, ← patternOccCount_map_of_strictMono φ.strictMono v ω.toWord, ← hmap₁]
      exact Nat.eq_zero_of_le_zero ((patternOccCount_extractSubword_le v w S_w).trans hw_occ.le)
    let u₂ : List (Fin i) := (w.extractSubword S_wᶜ).map ψ
    have hmap₂ : w.extractSubword S_wᶜ = u₂.map φ :=
      (hmap_φψ (w.extractSubword S_wᶜ) fun b hb ↦
        hw_set ▸ mem_toFinset.mpr ((extractSubword_sublist w S_wᶜ).mem hb)).symm
    have hu₂_mem : u₂ ∈ exactOccWords v 0 (Finset.univ : Finset (Fin i)) (n - i) := by
      rw [mem_exactOccWords, mem_wordsOn]
      refine ⟨⟨by simp [u₂, length_extractSubword, Finset.card_compl, hw_len, hSw_card],
        fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
      rw [← patternOccCount_map_of_strictMono φ.strictMono v u₂, ← hmap₂]
      exact Nat.eq_zero_of_le_zero ((patternOccCount_extractSubword_le v w S_wᶜ).trans hw_occ.le)
    exact ⟨S, u₂, ω, Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, hS_card⟩, Finset.mem_product.mpr ⟨hu₂_mem, hω_occ⟩⟩, hmap₁, hmap₂⟩
  choose S_fn u₂_fn ω_fn hspec₁ hspec₂ hspec₃ using hsub_fin
  let Φ : exactOccExactLetterWords v 0 B n → tgt := fun w ↦
    ⟨(S_fn w.1 w.2, u₂_fn w.1 w.2, ω_fn w.1 w.2), hspec₁ w.1 w.2⟩
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    have hp := congrArg Subtype.val heq
    have hS_eq : S_fn w₁ hw₁ = S_fn w₂ hw₂ := congrArg Prod.fst hp
    have hu₂_eq : u₂_fn w₁ hw₁ = u₂_fn w₂ hw₂ := congrArg (Prod.fst ∘ Prod.snd) hp
    have hω_eq : ω_fn w₁ hw₁ = ω_fn w₂ hw₂ := congrArg (Prod.snd ∘ Prod.snd) hp
    have hl₁ := (mem_exactLetterWords.mp (mem_exactOccExactLetterWords.mp hw₁).1).1
    have hl₂ := (mem_exactLetterWords.mp (mem_exactOccExactLetterWords.mp hw₂).1).1
    have h1 : w₁.extractSubword ((S_fn w₁ hw₁).map (Fin.castOrderIso hl₁.symm).toEmbedding) =
        w₂.extractSubword ((S_fn w₁ hw₁).map (Fin.castOrderIso hl₂.symm).toEmbedding) := by
      rw [hspec₂ w₁ hw₁, hω_eq]
      have h2' := hspec₂ w₂ hw₂; rw [← hS_eq] at h2'; exact h2'.symm
    have h2 : w₁.extractSubword ((S_fn w₁ hw₁).map (Fin.castOrderIso hl₁.symm).toEmbedding)ᶜ =
        w₂.extractSubword ((S_fn w₁ hw₁).map (Fin.castOrderIso hl₂.symm).toEmbedding)ᶜ := by
      rw [hspec₃ w₁ hw₁, hu₂_eq]
      have h3' := hspec₃ w₂ hw₂; rw [← hS_eq] at h3'; exact h3'.symm
    exact Subtype.ext (eq_of_extractSubword_eq hl₁ hl₂ (S_fn w₁ hw₁) h1 h2)
  have hle_card := Fintype.card_le_of_injective Φ hΦ_inj
  simp only [Fintype.card_coe, tgt, Finset.card_product, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, ← mul_assoc] at hle_card
  exact hle_card

/-- Splitting upper bound for pattern-avoiding words over `Fin n` (valid for `0 < n`). -/
theorem card_exactOccWords_univ_le_sum (v : List α) {n : ℕ} (hn : 0 < n) :
    (exactOccWords v 0 (Finset.univ : Finset (Fin n)) n).card ≤
      ∑ i ∈ Finset.Icc 1 n, (n.choose i) ^ 2 *
        (exactOccWords v 0 (Finset.univ : Finset (Fin i)) (n - i)).card *
        (exactOccPerm v 0 i).card := by
  let U : Finset (Fin n) := Finset.univ
  rw [card_exactOccWords_eq_sum_exactLetterWords v 0 U n,
    show U.powerset = (Finset.range (n + 1)).biUnion fun j ↦ U.powersetCard j from
      powerset_eq_biUnion_powersetCard n, Finset.sum_biUnion (pairwiseDisjoint_powersetCard n),
    Finset.sum_range_succ]
  have hn_zero : ∑ t ∈ U.powersetCard n, (exactOccExactLetterWords v 0 (U \ t) n).card = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      obtain ⟨htU, hcard⟩ := Finset.mem_powersetCard.mp ht
      have hdiff_empty : U \ t = ∅ := Finset.card_eq_zero.mp <| by
        rw [Finset.card_sdiff_of_subset htU, show U.card = n by simp [U], hcard, Nat.sub_self]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [hdiff_empty, exactOccExactLetterWords_def, exactLetterWords_def, wordsOn_empty_succ,
        Finset.filter_empty, Finset.filter_empty, Finset.card_empty]
  rw [hn_zero, add_zero]
  have hbound : ∀ j ∈ Finset.range n,
      (∑ t ∈ U.powersetCard j, (exactOccExactLetterWords v 0 (U \ t) n).card) ≤
        (n.choose (n - j)) ^ 2 *
          (exactOccWords v 0 (Finset.univ : Finset (Fin (n - j))) (n - (n - j))).card *
          (exactOccPerm v 0 (n - j)).card := fun j hj ↦ by
    have hjlt : j < n := Finset.mem_range.mp hj
    have hsum_le : ∑ t ∈ U.powersetCard j, (exactOccExactLetterWords v 0 (U \ t) n).card ≤
        ∑ _t ∈ U.powersetCard j, n.choose (n - j) *
          (exactOccWords v 0 (Finset.univ : Finset (Fin (n - j))) (n - (n - j))).card *
          (exactOccPerm v 0 (n - j)).card := Finset.sum_le_sum fun t ht ↦ by
      obtain ⟨htU, hcard⟩ := Finset.mem_powersetCard.mp ht
      have hle := card_exactOccExactLetterWords_zero_le v (U \ t) n
      rwa [Finset.card_sdiff_of_subset htU, show U.card = n by simp [U], hcard] at hle
    refine hsum_le.trans_eq ?_
    rw [Finset.sum_const, Finset.card_powersetCard, show U.card = n by simp [U], smul_eq_mul,
      Nat.choose_symm hjlt.le]; ring
  calc
    ∑ j ∈ Finset.range n, ∑ t ∈ U.powersetCard j, (exactOccExactLetterWords v 0 (U \ t) n).card
      ≤ ∑ j ∈ Finset.range n, (n.choose (n - j)) ^ 2 *
          (exactOccWords v 0 (Finset.univ : Finset (Fin (n - j))) (n - (n - j))).card *
          (exactOccPerm v 0 (n - j)).card := Finset.sum_le_sum hbound
    _ = ∑ i ∈ Finset.Icc 1 n, (n.choose i) ^ 2 *
          (exactOccWords v 0 (Finset.univ : Finset (Fin i)) (n - i)).card *
          (exactOccPerm v 0 i).card :=
        Finset.sum_bij (fun j _ ↦ n - j)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, Nat.sub_le n j⟩)
          (fun _ hj₁ _ hj₂ h ↦ by
            have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
          (fun i hi ↦ ⟨n - i, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
            by have := Finset.mem_Icc.mp hi; omega⟩)
          (fun _ _ ↦ rfl)

private lemma mem_exactOccWords_inc2_zero_iff {k n : ℕ} {w : List (Fin k)} :
    w ∈ exactOccWords ([0, 1] : List (Fin 2)) 0 (Finset.univ : Finset (Fin k)) n ↔
      w.length = n ∧ w.Pairwise (· ≥ ·) := by
  rw [mem_exactOccWords, mem_wordsOn, and_iff_left (fun _ _ ↦ Finset.mem_univ _),
    ← avoidsWordPattern_def, avoidsWordPattern_iff_forall]
  have hlt : ∀ f : Fin 2 ↪o Fin w.length,
      IsOrderIsomorphic (fun i ↦ w.get (f i)) ([0, 1] : List (Fin 2)).get ↔
        w.get (f 0) < w.get (f 1) := fun f ↦ by
    constructor
    · intro h; exact ((isOrderIsomorphic_def _ _).mp h 0 1).mpr (by decide)
    · intro h; rw [isOrderIsomorphic_def]; intro i j; fin_cases i <;> fin_cases j
      · simp
      · simpa using h
      · exact ⟨fun h' ↦ absurd (lt_trans h h') (lt_irrefl _), fun h' ↦ absurd h' (by decide)⟩
      · simp
  have hpair : (∀ f : Fin ([0, 1] : List (Fin 2)).length ↪o Fin w.length,
      ¬ IsOrderIsomorphic (fun i ↦ w.get (f i)) ([0, 1] : List (Fin 2)).get) ↔
      w.Pairwise (· ≥ ·) := by
    rw [pairwise_iff_getElem]; constructor
    · intro h i j hi hj hij
      let f : Fin ([0, 1] : List (Fin 2)).length ↪o Fin w.length := OrderEmbedding.ofStrictMono
        (fun t : Fin 2 ↦ if t = 0 then ⟨i, hi⟩ else ⟨j, hj⟩) fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;>
            first | exact absurd hab (by decide) | exact Fin.lt_def.mpr hij
      exact not_lt.mp fun hltf ↦ h f ((hlt f).mpr hltf)
    · intro h f hiso
      have hltf := (hlt f).mp hiso
      exact not_le_of_gt hltf
        (h (f 0).val (f 1).val (f 0).isLt (f 1).isLt (f.strictMono (by decide)))
  exact and_congr_right fun _ ↦ hpair

private lemma card_exactOccWords_inc2_zero_rec (k n : ℕ) :
    (exactOccWords ([0, 1] : List (Fin 2)) 0 (Finset.univ : Finset (Fin (k + 1))) (n + 1)).card =
      (exactOccWords ([0, 1] : List (Fin 2)) 0 (Finset.univ : Finset (Fin k)) (n + 1)).card +
      (exactOccWords ([0, 1] : List (Fin 2)) 0 (Finset.univ : Finset (Fin (k + 1))) n).card := by
  let S := exactOccWords ([0, 1] : List (Fin 2)) 0
    (Finset.univ : Finset (Fin (k + 1))) (n + 1)
  let S₁ := S.filter fun w ↦ w.head? ≠ some (Fin.last k)
  let S₂ := S.filter fun w ↦ w.head? = some (Fin.last k)
  have hpart : S.card = S₁.card + S₂.card := by
    rw [← S.card_filter_add_card_filter_not (fun w ↦ w.head? ≠ some (Fin.last k))]
    congr 2; ext w; simp [S₂]
  have h1 : S₁ = (exactOccWords ([0, 1] : List (Fin 2)) 0
      (Finset.univ : Finset (Fin k)) (n + 1)).image (List.map Fin.castSucc) := by
    ext w; simp only [S₁, S, Finset.mem_filter, Finset.mem_image, mem_exactOccWords_inc2_zero_iff]
    constructor
    · rintro ⟨⟨hlen, hpair⟩, hne⟩; cases w with
      | nil => simp at hlen
      | cons a u =>
        have ha_lt : a.val < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt)
          fun h ↦ hne (by simp [show a = Fin.last k from Fin.ext (by simpa using h)])
        let w' : List (Fin k) := ⟨a.val, ha_lt⟩ :: u.attach.map fun x ↦
          ⟨x.1.val, lt_of_le_of_lt ((pairwise_cons.mp hpair).1 x.1 x.2) ha_lt⟩
        have hwmap : w'.map Fin.castSucc = a :: u := by
          simp only [w', map_cons, map_map, Function.comp_def, Fin.castSucc_mk, Fin.eta]
          congr 1; exact List.ext_getElem (by simp) fun j _ _ ↦ by simp
        rw [← hwmap] at hpair
        exact ⟨w', ⟨by simpa [w'] using hlen, (List.pairwise_map.mp hpair).imp fun h ↦ h⟩, hwmap⟩
    · rintro ⟨u, ⟨hlen, hpair⟩, rfl⟩
      refine ⟨⟨by simpa using hlen, List.pairwise_map.mpr (hpair.imp fun h ↦ h)⟩, ?_⟩
      cases u with
      | nil => simp at hlen
      | cons a _ =>
        simp only [map_cons, head?_cons, ne_eq, Option.some.injEq]
        intro h; exact Nat.ne_of_lt a.isLt (by simpa using congrArg Fin.val h)
  have h2 : S₂ = (exactOccWords ([0, 1] : List (Fin 2)) 0
      (Finset.univ : Finset (Fin (k + 1))) n).image (Fin.last k :: ·) := by
    ext w; simp only [S₂, S, Finset.mem_filter, Finset.mem_image, mem_exactOccWords_inc2_zero_iff]
    constructor
    · rintro ⟨⟨hlen, hpair⟩, hhead⟩; cases w with
      | nil => simp at hlen
      | cons a u =>
        have ha : a = Fin.last k := by simpa using hhead
        subst ha; exact ⟨u, ⟨by simpa using hlen, (pairwise_cons.mp hpair).2⟩, rfl⟩
    · rintro ⟨u, ⟨hlen, hpair⟩, rfl⟩
      exact ⟨⟨by simpa using hlen, pairwise_cons.mpr ⟨fun x _ ↦ Fin.le_last x, hpair⟩⟩, rfl⟩
  rw [hpart, h1, Finset.card_image_of_injective _
    (map_injective_iff.mpr (Fin.castSucc_injective k)),
    h2, Finset.card_image_of_injective _ cons_injective]

/-- Number of `[0, 1]`-avoiding length-`n` words over `Fin k` (weakly decreasing words):
stars-and-bars formula `(n + k - 1).choose n` for `k > 0` (and `1` iff `n = 0` when `k = 0`). -/
theorem card_exactOccWords_inc2_zero (k n : ℕ) :
    (exactOccWords ([0, 1] : List (Fin 2)) 0 (Finset.univ : Finset (Fin k)) n).card =
      if k = 0 then (if n = 0 then 1 else 0) else (n + k - 1).choose n := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero =>
      have hemp : exactOccWords ([0, 1] : List (Fin 2)) 0 (Finset.univ : Finset (Fin 0)) 0 =
          {[]} := by
        ext w; rw [mem_exactOccWords_inc2_zero_iff, Finset.mem_singleton, length_eq_zero_iff]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ List.Pairwise.nil⟩⟩
      rw [hemp]; simp
    | succ n =>
      have hemp : exactOccWords ([0, 1] : List (Fin 2)) 0 (Finset.univ : Finset (Fin 0))
          (n + 1) = ∅ := by
        ext w; simp only [mem_exactOccWords_inc2_zero_iff, Finset.notMem_empty, iff_false, not_and]
        intro hlen; cases w with | nil => simp at hlen | cons a _ => exact Fin.elim0 a
      rw [hemp]; simp
  | succ k ihk =>
    induction n with
    | zero =>
      have hemp : exactOccWords ([0, 1] : List (Fin 2)) 0
          (Finset.univ : Finset (Fin (k + 1))) 0 = {[]} := by
        ext w; rw [mem_exactOccWords_inc2_zero_iff, Finset.mem_singleton, length_eq_zero_iff]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ List.Pairwise.nil⟩⟩
      rw [hemp]; simp
    | succ n ihn =>
      rw [card_exactOccWords_inc2_zero_rec k n, ihk (n + 1), ihn]
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          show n + 1 + (k + 1) - 1 = n + k + 1 by omega,
          show n + (k + 1 + 1) - 1 = n + k + 1 by omega,
          show n + 1 + (k + 1 + 1) - 1 = n + k + 2 by omega]
        rw [Nat.add_comm ((n + k + 1).choose (n + 1))]
        exact (Nat.choose_succ_succ (n + k + 1) n).symm

private lemma strictMono_perm_eq_one {n : ℕ} {f : Equiv.Perm (Fin n)} (hf : StrictMono f) :
    f = 1 := by
  have hle : ∀ (g : Equiv.Perm (Fin n)), StrictMono g → ∀ i : Fin n, i.val ≤ (g i).val := by
    intro g hg i; rcases i with ⟨m, hm⟩
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ihm =>
      have hm' : m < n := Nat.lt_of_succ_lt hm
      have hgt : (g ⟨m, hm'⟩).val < (g ⟨m + 1, hm⟩).val :=
        Fin.lt_def.mp (hg (Fin.lt_def.mpr (Nat.lt_succ_self m)))
      have ihm' : m ≤ (g ⟨m, hm'⟩).val := ihm hm'
      change m + 1 ≤ (g ⟨m + 1, hm⟩).val; omega
  have hfsymm : StrictMono f.symm := fun x y hxy ↦ by
    by_contra h
    rcases eq_or_lt_of_le (le_of_not_gt h) with heq | hlt
    · exact hxy.ne (f.symm.injective heq.symm)
    · exact not_lt_of_gt hxy (by simpa using hf hlt)
  ext i; exact le_antisymm (by simpa using hle f.symm hfsymm (f i)) (hle f hf i)

/-- Alternating binomial identity proved via inclusion-exclusion on `[0, 1]`-avoiding words and
permutations: `∑_{k=1}^n (-1)^{n-k} binom(n, k) binom(n+k-1, n) = 1` for `n > 0`. -/
theorem sum_neg_one_pow_mul_choose_choose_eq_one {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k - 1).choose n : ℤ) = 1 := by
  have halt := card_exactOccPerm_eq_alt_sum ([0, 1] : List (Fin 2)) 0 hn
  have hsum : ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) *
        ((exactOccWords ([0, 1] : List (Fin 2)) 0 (Finset.univ : Finset (Fin k)) n).card : ℤ) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * ((n + k - 1).choose n : ℤ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [card_exactOccWords_inc2_zero]; simp [hk0]
  have hperm : exactOccPerm ([0, 1] : List (Fin 2)) 0 n = {Fin.revPerm} := by
    ext ω; simp only [mem_exactOccPerm, Finset.mem_singleton]
    have hiff : patternOccCount ([0, 1] : List (Fin 2)) ω.toWord = 0 ↔
        ω.toWord.Pairwise (· ≥ ·) := by
      have hm := mem_exactOccWords_inc2_zero_iff (k := n) (n := n) (w := ω.toWord)
      rw [mem_exactOccWords, mem_wordsOn, and_iff_left (fun _ _ ↦ Finset.mem_univ _),
        Equiv.Perm.length_toWord] at hm
      simpa using hm
    rw [hiff]; constructor
    · intro hpair; rw [pairwise_iff_getElem] at hpair
      have hsm : StrictMono (ω * Fin.revPerm : Equiv.Perm (Fin n)) := fun i j hij ↦ by
        have hlen : ∀ x : Fin n, x.val < ω.toWord.length := fun x ↦ by
          rw [Equiv.Perm.length_toWord]; exact x.isLt
        have h1 : ω.toWord[(Fin.rev j).val]'(hlen _) ≥ ω.toWord[(Fin.rev i).val]'(hlen _) :=
          hpair _ _ _ _ (Fin.rev_lt_rev.mpr hij)
        rw [Equiv.Perm.getElem_toWord, Equiv.Perm.getElem_toWord] at h1
        exact lt_of_le_of_ne h1 fun heq ↦ hij.ne
          (Fin.rev_injective (by simpa using ω.injective heq))
      calc
        ω = (ω * Fin.revPerm) * Fin.revPerm := by ext i; simp
        _ = 1 * Fin.revPerm := by rw [strictMono_perm_eq_one hsm]
        _ = Fin.revPerm := one_mul _
    · rintro rfl; rw [pairwise_iff_getElem]; intro i j hi hj hij
      rw [Equiv.Perm.getElem_toWord, Equiv.Perm.getElem_toWord]
      change Fin.rev ⟨j, by simpa using hj⟩ ≤ Fin.rev ⟨i, by simpa using hi⟩
      rw [Fin.rev_le_rev]; exact le_of_lt hij
  rw [← hsum, ← halt, hperm, Finset.card_singleton, Nat.cast_one]

end InclusionExclusionAndSplitting

end Papers.arxiv_2102_00443
