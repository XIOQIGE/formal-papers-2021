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

public import PaperLib.Combinatorics.Permutation.Bona1342Wilf
public import PaperLib.Combinatorics.PermutationPattern.BursteinConjecture
public import PaperLib.Combinatorics.PermutationPattern.CatalanAvoidance
public import PaperLib.Combinatorics.PermutationPattern.SchroderPatterns
public import PaperLib.Combinatorics.Words.PatternOccurrence
public import Papers.arxiv_2102_00443.PermutationSieve

import Papers.arxiv_2102_00443.WordWilf123

/-!
# Corollary 1.3: Word-to-Permutation Wilf-Equivalence Transfer and Examples

Formalizes Corollary 1.3 of `main.tex` (`arXiv:2102.00443`) under
standard Lean axioms: word-to-permutation Wilf-equivalence transfer, Catalan enumeration of
`123`/`132`-avoiding permutations, general-pattern non-converse, Bóna's `1342` vs `2413`
permutation Wilf-equivalence, `1342`/`1423` inversion duality, and explicit `1342` vs `2413`
word-avoidance separation at `k = 5, n = 6`.

## Main declarations

- `perm1342`, `size_perm1342`, `val_perm_perm1342`, `inv_perm1342`, `inv_perm1423`,
  `perm1423_eq_inv_perm1342`, `perm1342_ne_perm1423`.
- `card_exactOccPerm_eq_of_card_exactOccWords_eq`, `card_exactOccPerm_perm132_eq_catalan`,
  `card_exactOccPerm_perm123_eq_catalan`, `card_exactOccPerm_perm123_eq_perm132`,
  `card_exactOccPerm_perm123_eq_centralBinom_div`, `exists_wilfEquivPerm_not_wilfEquivWords`,
  `card_exactOccPerm_inv_eq`, `card_exactOccPerm_perm1342_eq_perm2413`,
  `card_exactOccPerm_perm1342_eq_perm1423`, `card_exactOccWords_perm1342_5_6`,
  `card_exactOccWords_perm2413_5_6`, `perm1342_not_wilfEquivWords_perm2413`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443`), Section 1,
Corollary 1.3 (lines 222--234).

## Formalization notes

- **Corollary 1.3 example (line 234)**: `1324` is a transposition slip for `1342` matching the
  cited Bóna reference; we formalize the non-converse (`exists_wilfEquivPerm_not_wilfEquivWords`),
  Bóna's `1342`/`2413` permutation Wilf-equivalence (`card_exactOccPerm_perm1342_eq_perm2413`),
  `1342`/`1423` inversion symmetry (`card_exactOccPerm_perm1342_eq_perm1423`), and the exact
  word-avoidance separation between `1342` and `2413` at `(k, n) = (5, 6)` (`14494 ≠ 14493`,
  via `card_exactOccWords_perm1342_5_6`, `card_exactOccWords_perm2413_5_6`, and
  `perm1342_not_wilfEquivWords_perm2413`).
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

section Perm1342

/-- The permutation `1342` of size `4` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 3, 3 ↦ 1`). -/
abbrev perm1342 : PatternPerm := PatternPerm.perm1342

@[simp, grind =] theorem size_perm1342 : perm1342.size = 4 := PatternPerm.size_perm1342

theorem val_perm_perm1342 (i : Fin 4) :
    (perm1342.perm i).val = ([0, 2, 3, 1] : List ℕ)[i.val] := PatternPerm.val_perm_perm1342 i

theorem inv_perm1342 : perm1342.inv = PatternPerm.perm1423 :=
  PatternPerm.inv_perm1342

theorem inv_perm1423 : PatternPerm.perm1423.inv = perm1342 := PatternPerm.inv_perm1423

/-- `1423` is the inverse of `1342`. -/
theorem perm1423_eq_inv_perm1342 : PatternPerm.perm1423 = perm1342.inv :=
  PatternPerm.inv_perm1342.symm

theorem perm1342_ne_perm1423 : perm1342 ≠ PatternPerm.perm1423 := by decide

end Perm1342

section Corollary1_3

private lemma card_exactOccPerm_zero_eq_card_exactOccWords_zero {γ : Type*} [LinearOrder γ]
    (v : List γ) (r : ℕ) :
    (exactOccPerm v r 0).card =
      (exactOccWords v r (Finset.univ : Finset (Fin 0)) 0).card := by
  have himg : (exactOccPerm v r 0).image Equiv.Perm.toWord =
      exactOccWords v r (Finset.univ : Finset (Fin 0)) 0 := by
    ext w
    simp only [Finset.mem_image, mem_exactOccPerm, mem_exactOccWords, mem_wordsOn,
      Finset.mem_univ, implies_true, and_true]
    constructor
    · rintro ⟨ω, hcnt, rfl⟩; exact ⟨Equiv.Perm.length_toWord ω, hcnt⟩
    · rintro ⟨hlen, hcnt⟩
      have h1 : (1 : Equiv.Perm (Fin 0)).toWord = [] :=
        length_eq_zero_iff.mp (Equiv.Perm.length_toWord 1)
      have hw : w = [] := length_eq_zero_iff.mp hlen
      exact ⟨1, by rwa [h1, ← hw], h1.trans hw.symm⟩
  rw [← himg, Finset.card_image_of_injective _ Equiv.Perm.toWord_injective]

/-- Exact-occurrence word Wilf-equivalence over all finite alphabets `Fin k` implies
exact-occurrence permutation Wilf-equivalence for every `n : ℕ` (including `n = 0`) and `r : ℕ`. -/
theorem card_exactOccPerm_eq_of_card_exactOccWords_eq {α β : Type*} [LinearOrder α] [LinearOrder β]
    {v₁ : List α} {v₂ : List β} {r : ℕ}
    (h : ∀ k n : ℕ,
      (exactOccWords v₁ r (Finset.univ : Finset (Fin k)) n).card =
        (exactOccWords v₂ r (Finset.univ : Finset (Fin k)) n).card) :
    ∀ n : ℕ, (exactOccPerm v₁ r n).card = (exactOccPerm v₂ r n).card := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [card_exactOccPerm_zero_eq_card_exactOccWords_zero v₁,
      card_exactOccPerm_zero_eq_card_exactOccWords_zero v₂, h 0 0]
  · refine Nat.cast_injective (R := ℤ) ?_
    rw [card_exactOccPerm_eq_alt_sum v₁ r hn, card_exactOccPerm_eq_alt_sum v₂ r hn]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [h k n]

/-- Corollary 1.3 Catalan example (`main.tex:230--233`): the number of `132`-avoiding permutations
in `S_n` equals the `n`-th Catalan number `catalan n`. -/
theorem card_exactOccPerm_perm132_eq_catalan (n : ℕ) :
    (exactOccPerm PatternPerm.perm132.perm.toWord 0 n).card = catalan n := by
  rw [card_exactOccPerm_zero_eq_card_avoidsPattern,
    Equiv.Perm.card_avoidsPattern_perm132_eq_catalan]

/-- Corollary 1.3 Wilf-equivalence (`main.tex:230--233`): `123` and `132` are Wilf-equivalent in
`S_n` for every `n : ℕ`. -/
theorem card_exactOccPerm_perm123_eq_perm132 (n : ℕ) :
    (exactOccPerm PatternPerm.perm123.perm.toWord 0 n).card =
      (exactOccPerm PatternPerm.perm132.perm.toWord 0 n).card := by
  exact card_exactOccPerm_eq_of_card_exactOccWords_eq card_exactOccWords_perm123_eq_perm132 n

/-- Corollary 1.3 Catalan example (`main.tex:230--233`): the number of `123`-avoiding permutations
in `S_n` equals the `n`-th Catalan number `catalan n`. -/
theorem card_exactOccPerm_perm123_eq_catalan (n : ℕ) :
    (exactOccPerm PatternPerm.perm123.perm.toWord 0 n).card = catalan n := by
  rw [card_exactOccPerm_perm123_eq_perm132, card_exactOccPerm_perm132_eq_catalan]

/-- Corollary 1.3 central binomial formula (`main.tex:232`): the number of `123`-avoiding
permutations in `S_n` equals `Nat.centralBinom n / (n + 1)`. -/
theorem card_exactOccPerm_perm123_eq_centralBinom_div (n : ℕ) :
    (exactOccPerm PatternPerm.perm123.perm.toWord 0 n).card = n.centralBinom / (n + 1) := by
  rw [card_exactOccPerm_perm123_eq_catalan, catalan_eq_centralBinom_div]

/-- The converse of word-to-permutation Wilf-equivalence fails for general patterns: `[0, 0]` and
`[0, 0, 0]` are trivially Wilf-equivalent in `S_n` (every permutation avoids repeated letters) yet
disagree on `k`-ary words already at `k = 1, n = 2`. -/
theorem exists_wilfEquivPerm_not_wilfEquivWords :
    ∃ v₁ v₂ : List (Fin 1),
      (∀ n : ℕ, (exactOccPerm v₁ 0 n).card = (exactOccPerm v₂ 0 n).card) ∧
      ¬ ∀ k n : ℕ,
        (exactOccWords v₁ 0 (Finset.univ : Finset (Fin k)) n).card =
          (exactOccWords v₂ 0 (Finset.univ : Finset (Fin k)) n).card := by
  refine ⟨([0, 0] : List (Fin 1)), ([0, 0, 0] : List (Fin 1)), fun n ↦ ?_, fun h ↦ ?_⟩
  · have hEq : ∀ {v : List (Fin 1)}, 2 ≤ v.length →
        exactOccPerm v 0 n = Finset.univ := fun hv ↦ by
      ext ω
      simp only [mem_exactOccPerm, Finset.mem_univ, iff_true]
      exact (avoidsWordPattern_def _ _).mp (avoidsWordPattern_toWord_of_eq_entries hv ω)
    rw [hEq (by decide : 2 ≤ ([0, 0] : List (Fin 1)).length),
      hEq (by decide : 2 ≤ ([0, 0, 0] : List (Fin 1)).length)]
  · have h12 := h 1 2
    have hval : (exactOccWords ([0, 0] : List (Fin 1)) 0 (Finset.univ : Finset (Fin 1)) 2).card ≠
        (exactOccWords ([0, 0, 0] : List (Fin 1)) 0 (Finset.univ : Finset (Fin 1)) 2).card := by
      decide
    exact hval h12

/-- Inversion induces a bijection between `π`-avoiding and `π.inv`-avoiding permutations of every
length `n`. -/
theorem card_exactOccPerm_inv_eq (π : PatternPerm) (n : ℕ) :
    (exactOccPerm π.inv.perm.toWord 0 n).card = (exactOccPerm π.perm.toWord 0 n).card := by
  rw [card_exactOccPerm_zero_eq_card_avoidsPattern, card_exactOccPerm_zero_eq_card_avoidsPattern]
  refine Finset.card_bij (fun ω _ ↦ ω⁻¹)
    (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Equiv.Perm.avoidsPattern_inv_iff ω π).mpr (Finset.mem_filter.mp hω).2⟩)
    (fun _ _ _ _ h ↦ inv_injective h)
    fun ω hω ↦ ⟨ω⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Equiv.Perm.avoidsPattern_inv_iff ω⁻¹ π).mp
        (by simpa only [inv_inv] using (Finset.mem_filter.mp hω).2)⟩, inv_inv ω⟩

/-- Corollary 1.3 (Bóna's theorem, `main.tex:234`): the length-4 permutation patterns `1342`
and `2413` are Wilf-equivalent in `S_n` for every `n : ℕ`. -/
theorem card_exactOccPerm_perm1342_eq_perm2413 (n : ℕ) :
    (exactOccPerm perm1342.perm.toWord 0 n).card =
      (exactOccPerm PatternPerm.perm2413.perm.toWord 0 n).card := by
  rw [card_exactOccPerm_zero_eq_card_avoidsPattern,
    card_exactOccPerm_zero_eq_card_avoidsPattern]
  exact Equiv.Perm.card_avoidsPattern_perm1342_eq_perm2413 n

/-- The length-4 permutation patterns `1342` and `1423` are Wilf-equivalent in `S_n` for every
`n : ℕ`. -/
theorem card_exactOccPerm_perm1342_eq_perm1423 (n : ℕ) :
    (exactOccPerm perm1342.perm.toWord 0 n).card =
      (exactOccPerm PatternPerm.perm1423.perm.toWord 0 n).card := by
  rw [perm1423_eq_inv_perm1342, card_exactOccPerm_inv_eq]

private lemma patternOccCount_perm_toWord_eq_zero_of_lt {π : PatternPerm} {β : Type*}
    [LinearOrder β] {w : List β} (hw : w.toFinset.card < π.size) :
    patternOccCount π.perm.toWord w = 0 := by
  rw [← avoidsWordPattern_def, avoidsWordPattern_iff_isEmpty]
  refine ⟨fun f ↦ ?_⟩
  have hlen : π.perm.toWord.length = π.size := Equiv.Perm.length_toWord π.perm
  have hinj : Function.Injective (fun i : Fin π.perm.toWord.length ↦ w.get (f i)) := by
    intro i j hij
    have heq := (isOrderIsomorphic_eq_iff f.orderIso_values i j).mp hij
    have hget : ∀ x : Fin π.perm.toWord.length,
        π.perm.toWord.get x = π.perm (x.cast hlen) := fun x ↦ by
      rw [List.get_eq_getElem, Equiv.Perm.getElem_toWord]; rfl
    rw [hget, hget] at heq
    exact Fin.ext (by simpa using congrArg Fin.val (π.perm.injective heq))
  have hle : π.perm.toWord.length ≤ w.toFinset.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective
      (fun i : Fin π.perm.toWord.length ↦
        (⟨w.get (f i), List.mem_toFinset.mpr (List.get_mem _ _)⟩ : w.toFinset))
      (fun i j h ↦ hinj (congrArg Subtype.val h))
  omega

private lemma card_exactOccWords_fin_of_lt {π : PatternPerm} (hsz : π.size = 4)
    {b : ℕ} (hb : b < 4) (n : ℕ) :
    (exactOccWords π.perm.toWord 0 (Finset.univ : Finset (Fin b)) n).card = b ^ n := by
  have heq : exactOccWords π.perm.toWord 0 (Finset.univ : Finset (Fin b)) n =
      wordsOn (Finset.univ : Finset (Fin b)) n := by
    rw [exactOccWords_def, Finset.filter_eq_self]
    intro w _
    refine patternOccCount_perm_toWord_eq_zero_of_lt ?_
    have hle : w.toFinset.card ≤ b := by simpa using Finset.card_le_univ w.toFinset
    omega
  rw [heq, card_wordsOn, Finset.card_univ, Fintype.card_fin]

private lemma card_exactOccWords_fin5_six_eq {α : Type*} [LinearOrder α] (v : List α) :
    (exactOccWords v 0 (Finset.univ : Finset (Fin 5)) 6).card =
      ∑ d ∈ Finset.range 6, (5 : ℕ).choose d *
        (exactOccExactLetterWords v 0 (Finset.univ : Finset (Fin d)) 6).card := by
  let U : Finset (Fin 5) := Finset.univ
  rw [List.card_exactOccWords_eq_sum_exactLetterWords v 0 U 6,
    show U.powerset = (Finset.range 6).biUnion fun j ↦ U.powersetCard j from
      powerset_eq_biUnion_powersetCard 5,
    Finset.sum_biUnion (pairwiseDisjoint_powersetCard 5)]
  have hterm : ∀ j ∈ Finset.range 6,
      (∑ I ∈ U.powersetCard j, (exactOccExactLetterWords v 0 (U \ I) 6).card) =
        (5 : ℕ).choose j *
          (exactOccExactLetterWords v 0 (Finset.univ : Finset (Fin (5 - j))) 6).card := by
    intro j _
    have hconst : ∀ I ∈ U.powersetCard j,
        (exactOccExactLetterWords v 0 (U \ I) 6).card =
          (exactOccExactLetterWords v 0 (Finset.univ : Finset (Fin (5 - j))) 6).card := by
      intro I hI
      obtain ⟨hIU, hcard⟩ := Finset.mem_powersetCard.mp hI
      have hdiff : (U \ I).card = (Finset.univ : Finset (Fin (5 - j))).card := by
        rw [Finset.card_sdiff_of_subset hIU, Finset.card_univ, Fintype.card_fin,
          Finset.card_univ, Fintype.card_fin, hcard]
      exact card_exactOccExactLetterWords_eq_of_card_eq v 0 hdiff 6
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      show U.card = 5 by simp [U], smul_eq_mul]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_bij (fun j _ ↦ 5 - j)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
    (fun _ hj₁ _ hj₂ h ↦ by
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
    (fun d hd ↦ ⟨5 - d, Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega),
      by have := Finset.mem_range.mp hd; omega⟩)
    fun j hj ↦ by
      have hjle : j ≤ 5 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [Nat.choose_symm hjle]

private lemma card_exactOccExactLetterWords_perm4_decomp {π : PatternPerm} (hsz : π.size = 4) :
    (exactOccWords π.perm.toWord 0 (Finset.univ : Finset (Fin 5)) 6).card =
      6025 +
        5 * (exactOccExactLetterWords π.perm.toWord 0 (Finset.univ : Finset (Fin 4)) 6).card +
        (exactOccExactLetterWords π.perm.toWord 0 (Finset.univ : Finset (Fin 5)) 6).card := by
  rw [card_exactOccWords_fin5_six_eq]
  have hr : Finset.range 6 = {0, 1, 2, 3, 4, 5} := by decide
  rw [hr]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton]
  have h0 : (exactOccExactLetterWords π.perm.toWord 0 (Finset.univ : Finset (Fin 0)) 6).card =
      0 := by
    rw [show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, exactOccExactLetterWords_def,
      exactLetterWords_def, wordsOn_empty_succ, Finset.filter_empty, Finset.filter_empty,
      Finset.card_empty]
  have h1 : (exactOccExactLetterWords π.perm.toWord 0 (Finset.univ : Finset (Fin 1)) 6).card =
      1 := by
    refine Nat.cast_injective (R := ℤ) ?_
    rw [card_exactOccExactLetterWords_fin_eq_alt_sum π.perm.toWord 0 1 (n := 6) (by decide),
      show Finset.Icc 1 (1 - 1) = ∅ from Finset.Icc_eq_empty (by decide), Finset.sum_empty,
      add_zero, card_exactOccWords_fin_of_lt hsz (by decide)]
    decide
  have h2 : (exactOccExactLetterWords π.perm.toWord 0 (Finset.univ : Finset (Fin 2)) 6).card =
      62 := by
    refine Nat.cast_injective (R := ℤ) ?_
    rw [card_exactOccExactLetterWords_fin_eq_alt_sum π.perm.toWord 0 2 (n := 6) (by decide),
      show Finset.Icc 1 (2 - 1) = {1} from by decide, Finset.sum_singleton,
      card_exactOccWords_fin_of_lt hsz (by decide),
      card_exactOccWords_fin_of_lt hsz (by decide)]
    decide
  have h3 : (exactOccExactLetterWords π.perm.toWord 0 (Finset.univ : Finset (Fin 3)) 6).card =
      540 := by
    refine Nat.cast_injective (R := ℤ) ?_
    rw [card_exactOccExactLetterWords_fin_eq_alt_sum π.perm.toWord 0 3 (n := 6) (by decide),
      show Finset.Icc 1 (3 - 1) = {1, 2} from by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      card_exactOccWords_fin_of_lt hsz (by decide),
      card_exactOccWords_fin_of_lt hsz (by decide),
      card_exactOccWords_fin_of_lt hsz (by decide)]
    decide
  have hc0 : (5 : ℕ).choose 0 = 1 := by decide
  have hc1 : (5 : ℕ).choose 1 = 5 := by decide
  have hc2 : (5 : ℕ).choose 2 = 10 := by decide
  have hc3 : (5 : ℕ).choose 3 = 10 := by decide
  have hc4 : (5 : ℕ).choose 4 = 5 := by decide
  have hc5 : (5 : ℕ).choose 5 = 1 := by decide
  rw [h0, h1, h2, h3, hc0, hc1, hc2, hc3, hc4, hc5]
  omega

private def vec6 {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) : Fin 6 → α
  | ⟨0, _⟩ => a₀
  | ⟨1, _⟩ => a₁
  | ⟨2, _⟩ => a₂
  | ⟨3, _⟩ => a₃
  | ⟨4, _⟩ => a₄
  | ⟨5, _⟩ => a₅

private def allQuads6 : List (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [ (0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 2, 5), (0, 1, 3, 4), (0, 1, 3, 5),
    (0, 1, 4, 5), (0, 2, 3, 4), (0, 2, 3, 5), (0, 2, 4, 5), (0, 3, 4, 5),
    (1, 2, 3, 4), (1, 2, 3, 5), (1, 2, 4, 5), (1, 3, 4, 5), (2, 3, 4, 5) ]

private lemma mem_allQuads6_iff :
    ∀ i₀ i₁ i₂ i₃ : Fin 6, (i₀, i₁, i₂, i₃) ∈ allQuads6 ↔ i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ := by
  decide

private def hasPat6 (P : ℕ → ℕ → ℕ → ℕ → Bool) (a₀ a₁ a₂ a₃ a₄ a₅ : ℕ) : Bool :=
  P a₀ a₁ a₂ a₃ || (P a₀ a₁ a₂ a₄ || (P a₀ a₁ a₂ a₅ ||
  (P a₀ a₁ a₃ a₄ || (P a₀ a₁ a₃ a₅ || (P a₀ a₁ a₄ a₅ ||
  (P a₀ a₂ a₃ a₄ || (P a₀ a₂ a₃ a₅ || (P a₀ a₂ a₄ a₅ || (P a₀ a₃ a₄ a₅ ||
  (P a₁ a₂ a₃ a₄ || (P a₁ a₂ a₃ a₅ || (P a₁ a₂ a₄ a₅ || (P a₁ a₃ a₄ a₅ ||
  P a₂ a₃ a₄ a₅)))))))))))))

private lemma hasPat6_eq_true_iff (P : ℕ → ℕ → ℕ → ℕ → Bool) (a₀ a₁ a₂ a₃ a₄ a₅ : ℕ) :
    hasPat6 P a₀ a₁ a₂ a₃ a₄ a₅ = true ↔
      ∃ i₀ i₁ i₂ i₃ : Fin 6, i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧
        P (vec6 a₀ a₁ a₂ a₃ a₄ a₅ i₀) (vec6 a₀ a₁ a₂ a₃ a₄ a₅ i₁)
          (vec6 a₀ a₁ a₂ a₃ a₄ a₅ i₂) (vec6 a₀ a₁ a₂ a₃ a₄ a₅ i₃) = true := by
  have h1 : hasPat6 P a₀ a₁ a₂ a₃ a₄ a₅ = true ↔
      ∃ q ∈ allQuads6,
        P (vec6 a₀ a₁ a₂ a₃ a₄ a₅ q.1) (vec6 a₀ a₁ a₂ a₃ a₄ a₅ q.2.1)
          (vec6 a₀ a₁ a₂ a₃ a₄ a₅ q.2.2.1) (vec6 a₀ a₁ a₂ a₃ a₄ a₅ q.2.2.2) = true := by
    simp [hasPat6, allQuads6, vec6]
  rw [h1]
  constructor
  · rintro ⟨⟨i₀, i₁, i₂, i₃⟩, hmem, hp⟩
    obtain ⟨h01, h12, h23⟩ := (mem_allQuads6_iff i₀ i₁ i₂ i₃).mp hmem
    exact ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hp⟩
  · rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hp⟩
    exact ⟨(i₀, i₁, i₂, i₃), (mem_allQuads6_iff i₀ i₁ i₂ i₃).mpr ⟨h01, h12, h23⟩, hp⟩

private lemma patternOccCount_four_six_eq_zero_iff {k : ℕ} {π : PatternPerm} (hsz : π.size = 4)
    {p₀ p₁ p₂ p₃ : Fin 4}
    (h0 : (π.perm (p₀.cast hsz.symm)).val = 0)
    (h1 : (π.perm (p₁.cast hsz.symm)).val = 1)
    (h2 : (π.perm (p₂.cast hsz.symm)).val = 2)
    (h3 : (π.perm (p₃.cast hsz.symm)).val = 3)
    (P : ℕ → ℕ → ℕ → ℕ → Bool)
    (hP : ∀ x₀ x₁ x₂ x₃ : ℕ, P x₀ x₁ x₂ x₃ = true ↔
      let v : Fin 4 → ℕ := ![x₀, x₁, x₂, x₃]
      v p₀ < v p₁ ∧ v p₁ < v p₂ ∧ v p₂ < v p₃)
    (a₀ a₁ a₂ a₃ a₄ a₅ : Fin k) :
    patternOccCount π.perm.toWord [a₀, a₁, a₂, a₃, a₄, a₅] = 0 ↔
      (!hasPat6 P a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val) = true := by
  let w : List (Fin k) := [a₀, a₁, a₂, a₃, a₄, a₅]
  have hwlen : w.length = 6 := rfl
  have hnot : ((!hasPat6 P a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val) = true) ↔
      ¬ (hasPat6 P a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val = true) := by
    cases hasPat6 P a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val <;> decide
  rw [← avoidsWordPattern_def, avoidsWordPattern_iff_forall, hnot, hasPat6_eq_true_iff]
  let c : Fin 4 ≃o Fin π.perm.toWord.length :=
    Fin.castOrderIso (hsz.symm.trans (Equiv.Perm.length_toWord π.perm).symm)
  have hgetπ : ∀ u : Fin 4, (π.perm.toWord.get (c u)).val = (π.perm (u.cast hsz.symm)).val :=
    fun u ↦ by rw [List.get_eq_getElem, Equiv.Perm.getElem_toWord]; rfl
  have hgetw : ∀ i : Fin 6, (w.get (i.cast hwlen.symm)).val =
      vec6 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val i := fun i ↦ by
    fin_cases i <;> rfl
  let q : Fin 4 → Fin 4 := ![p₀, p₁, p₂, p₃]
  have hq : ∀ u : Fin 4, (π.perm.toWord.get (c (q u))).val = u.val := fun u ↦ by
    rw [hgetπ]
    fin_cases u
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hq_surj : ∀ x : Fin 4, ∃ u : Fin 4, q u = x := fun x ↦ by
    let u : Fin 4 := ⟨(π.perm (x.cast hsz.symm)).val, by
      have hlt := (π.perm (x.cast hsz.symm)).isLt; omega⟩
    refine ⟨u, Fin.ext (congrArg Fin.val (Fin.cast_injective hsz.symm (π.perm.injective ?_)))⟩
    ext
    have hqu : (π.perm ((q u).cast hsz.symm)).val = u.val := by
      have h := hq u; rwa [hgetπ] at h
    exact hqu
  constructor
  · rintro h ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hp⟩
    let v : Fin 4 → ℕ :=
      ![vec6 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val i₀,
        vec6 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val i₁,
        vec6 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val i₂,
        vec6 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val i₃]
    obtain ⟨hp01, hp12, hp23⟩ := (hP _ _ _ _).mp hp
    let g : Fin 4 → Fin 6 := ![i₀, i₁, i₂, i₃]
    have hg_sm : StrictMono g := (Fin.strictMono_iff_lt_succ).mpr fun t ↦ by
      fin_cases t <;> assumption
    let f : Fin π.perm.toWord.length ↪o Fin w.length :=
      (c.symm.toOrderEmbedding.trans (OrderEmbedding.ofStrictMono g hg_sm)).trans
        (Fin.castOrderIso hwlen.symm).toOrderEmbedding
    have hv_eq : ∀ u : Fin 4, (w.get (f (c u))).val = v u := fun u ↦ by
      have hfg : f (c u) = (g u).cast hwlen.symm := rfl
      rw [hfg, hgetw (g u)]
      fin_cases u <;> rfl
    have hsm_w : StrictMono (fun u : Fin 4 ↦ w.get (f (c (q u)))) :=
      (Fin.strictMono_iff_lt_succ).mpr fun t ↦ by
        change (w.get (f (c (q t.castSucc)))).val < (w.get (f (c (q t.succ)))).val
        rw [hv_eq (q t.castSucc), hv_eq (q t.succ)]
        fin_cases t
        · exact hp01
        · exact hp12
        · exact hp23
    have hsm_π : StrictMono (fun u : Fin 4 ↦ π.perm.toWord.get (c (q u))) := fun u₁ u₂ hu ↦ by
      change (π.perm.toWord.get (c (q u₁))).val < (π.perm.toWord.get (c (q u₂))).val
      rw [hq u₁, hq u₂]
      exact hu
    refine h f ((isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_)
    obtain ⟨u₁, hu₁⟩ := hq_surj (c.symm a)
    obtain ⟨u₂, hu₂⟩ := hq_surj (c.symm b)
    have ha : c (q u₁) = a := by rw [hu₁, c.apply_symm_apply]
    have hb : c (q u₂) = b := by rw [hu₂, c.apply_symm_apply]
    rw [← ha, ← hb]
    exact hsm_w.lt_iff_lt.trans hsm_π.lt_iff_lt.symm
  · rintro h f hiso
    refine h ?_
    let i₀ : Fin 6 := (f (c 0)).cast hwlen
    let i₁ : Fin 6 := (f (c 1)).cast hwlen
    let i₂ : Fin 6 := (f (c 2)).cast hwlen
    let i₃ : Fin 6 := (f (c 3)).cast hwlen
    have h01 : i₀ < i₁ := f.strictMono (c.strictMono (by decide))
    have h12 : i₁ < i₂ := f.strictMono (c.strictMono (by decide))
    have h23 : i₂ < i₃ := f.strictMono (c.strictMono (by decide))
    refine ⟨i₀, i₁, i₂, i₃, h01, h12, h23, (hP _ _ _ _).mpr ?_⟩
    have hget_f : ∀ u : Fin 4,
        vec6 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val ((f (c u)).cast hwlen) =
          (w.get (f (c u))).val := fun u ↦ by
      rw [← hgetw ((f (c u)).cast hwlen)]
      rfl
    have hlt_u : ∀ u₁ u₂ : Fin 4, u₁ < u₂ →
        (w.get (f (c (q u₁)))).val < (w.get (f (c (q u₂)))).val := fun u₁ u₂ hu ↦ by
      change w.get (f (c (q u₁))) < w.get (f (c (q u₂)))
      rw [(isOrderIsomorphic_def _ _).mp hiso]
      change (π.perm.toWord.get (c (q u₁))).val < (π.perm.toWord.get (c (q u₂))).val
      rw [hq u₁, hq u₂]
      exact hu
    have hmat0 : ∀ j : Fin 4,
        (![vec6 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val i₀,
           vec6 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val i₁,
           vec6 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val i₂,
           vec6 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val i₃] j) =
          (w.get (f (c j))).val := fun j ↦ by
      fin_cases j
      · exact hget_f 0
      · exact hget_f 1
      · exact hget_f 2
      · exact hget_f 3
    refine ⟨?_, ?_, ?_⟩
    · rw [show p₀ = q 0 from rfl, show p₁ = q 1 from rfl, hmat0 (q 0), hmat0 (q 1)]
      exact hlt_u 0 1 (by decide)
    · rw [show p₁ = q 1 from rfl, show p₂ = q 2 from rfl, hmat0 (q 1), hmat0 (q 2)]
      exact hlt_u 1 2 (by decide)
    · rw [show p₂ = q 2 from rfl, show p₃ = q 3 from rfl, hmat0 (q 2), hmat0 (q 3)]
      exact hlt_u 2 3 (by decide)

private def isPat1342 (x₀ x₁ x₂ x₃ : ℕ) : Bool :=
  Nat.ble (x₀ + 1) x₃ && Nat.ble (x₃ + 1) x₁ && Nat.ble (x₁ + 1) x₂

private def isPat2413 (x₀ x₁ x₂ x₃ : ℕ) : Bool :=
  Nat.ble (x₂ + 1) x₀ && Nat.ble (x₀ + 1) x₃ && Nat.ble (x₃ + 1) x₁

private lemma isPat1342_eq_true_iff (x₀ x₁ x₂ x₃ : ℕ) :
    isPat1342 x₀ x₁ x₂ x₃ = true ↔
      let v : Fin 4 → ℕ := ![x₀, x₁, x₂, x₃]
      v 0 < v 3 ∧ v 3 < v 1 ∧ v 1 < v 2 := by
  simp [isPat1342, Nat.ble_eq]
  omega

private lemma isPat2413_eq_true_iff (x₀ x₁ x₂ x₃ : ℕ) :
    isPat2413 x₀ x₁ x₂ x₃ = true ↔
      let v : Fin 4 → ℕ := ![x₀, x₁, x₂, x₃]
      v 2 < v 0 ∧ v 0 < v 3 ∧ v 3 < v 1 := by
  simp [isPat2413, Nat.ble_eq]
  omega

private def hasVal6 (a₀ a₁ a₂ a₃ a₄ a₅ k : ℕ) : Bool :=
  Nat.beq k a₀ || Nat.beq k a₁ || Nat.beq k a₂ ||
    Nat.beq k a₃ || Nat.beq k a₄ || Nat.beq k a₅

private lemma hasVal6_eq_true_iff {d : ℕ} (a₀ a₁ a₂ a₃ a₄ a₅ k : Fin d) :
    hasVal6 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val k.val = true ↔
      k ∈ ([a₀, a₁, a₂, a₃, a₄, a₅] : List (Fin d)) := by
  simp [hasVal6, Nat.beq_eq, Fin.ext_iff, or_assoc]

private def hasAll4 (a₀ a₁ a₂ a₃ a₄ a₅ : ℕ) : Bool :=
  hasVal6 a₀ a₁ a₂ a₃ a₄ a₅ 0 && hasVal6 a₀ a₁ a₂ a₃ a₄ a₅ 1 &&
    hasVal6 a₀ a₁ a₂ a₃ a₄ a₅ 2 && hasVal6 a₀ a₁ a₂ a₃ a₄ a₅ 3

private def hasAll5 (a₀ a₁ a₂ a₃ a₄ a₅ : ℕ) : Bool :=
  hasAll4 a₀ a₁ a₂ a₃ a₄ a₅ && hasVal6 a₀ a₁ a₂ a₃ a₄ a₅ 4

private lemma toFinset_eq_univ_fin4_iff (a₀ a₁ a₂ a₃ a₄ a₅ : Fin 4) :
    ([a₀, a₁, a₂, a₃, a₄, a₅] : List (Fin 4)).toFinset = Finset.univ ↔
      hasAll4 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val = true := by
  rw [Finset.eq_univ_iff_forall]
  simp only [hasAll4, Bool.and_eq_true, List.mem_toFinset, ← hasVal6_eq_true_iff]
  exact ⟨fun h ↦ ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ c ↦ by
    fin_cases c <;> assumption⟩

private lemma toFinset_eq_univ_fin5_iff (a₀ a₁ a₂ a₃ a₄ a₅ : Fin 5) :
    ([a₀, a₁, a₂, a₃, a₄, a₅] : List (Fin 5)).toFinset = Finset.univ ↔
      hasAll5 a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val = true := by
  rw [Finset.eq_univ_iff_forall]
  simp only [hasAll5, hasAll4, Bool.and_eq_true, List.mem_toFinset, ← hasVal6_eq_true_iff]
  exact ⟨fun h ↦ ⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, fun ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ c ↦ by
    fin_cases c <;> assumption⟩

private def sumFin4 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  [0, 1, 2, 3].foldl (fun acc a₀ ↦ acc +
    [0, 1, 2, 3].foldl (fun acc a₁ ↦ acc +
      [0, 1, 2, 3].foldl (fun acc a₂ ↦ acc +
        [0, 1, 2, 3].foldl (fun acc a₃ ↦ acc +
          [0, 1, 2, 3].foldl (fun acc a₄ ↦ acc +
            [0, 1, 2, 3].foldl (fun acc a₅ ↦ acc + f a₀ a₁ a₂ a₃ a₄ a₅) 0)
          0) 0) 0) 0) 0

private def sumFin5 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  [0, 1, 2, 3, 4].foldl (fun acc a₀ ↦ acc +
    [0, 1, 2, 3, 4].foldl (fun acc a₁ ↦ acc +
      [0, 1, 2, 3, 4].foldl (fun acc a₂ ↦ acc +
        [0, 1, 2, 3, 4].foldl (fun acc a₃ ↦ acc +
          [0, 1, 2, 3, 4].foldl (fun acc a₄ ↦ acc +
            [0, 1, 2, 3, 4].foldl (fun acc a₅ ↦ acc + f a₀ a₁ a₂ a₃ a₄ a₅) 0)
          0) 0) 0) 0) 0

private lemma sum_fin_four_val (g : ℕ → ℕ) :
    (∑ x : Fin 4, g x.val) = [0, 1, 2, 3].foldl (fun acc x ↦ acc + g x) 0 := by
  rw [Fin.sum_univ_four]
  change g 0 + g 1 + g 2 + g 3 = _
  simp only [List.foldl_cons, List.foldl_nil, zero_add]

private lemma sum_fin_five_val (g : ℕ → ℕ) :
    (∑ x : Fin 5, g x.val) = [0, 1, 2, 3, 4].foldl (fun acc x ↦ acc + g x) 0 := by
  rw [Fin.sum_univ_five]
  change g 0 + g 1 + g 2 + g 3 + g 4 = _
  simp only [List.foldl_cons, List.foldl_nil, zero_add]

private lemma card_exactOccExactLetterWords_fin_six {d : ℕ} {π : PatternPerm} (hsz : π.size = 4)
    {p₀ p₁ p₂ p₃ : Fin 4}
    (h0 : (π.perm (p₀.cast hsz.symm)).val = 0)
    (h1 : (π.perm (p₁.cast hsz.symm)).val = 1)
    (h2 : (π.perm (p₂.cast hsz.symm)).val = 2)
    (h3 : (π.perm (p₃.cast hsz.symm)).val = 3)
    (P : ℕ → ℕ → ℕ → ℕ → Bool)
    (hP : ∀ x₀ x₁ x₂ x₃ : ℕ, P x₀ x₁ x₂ x₃ = true ↔
      let v : Fin 4 → ℕ := ![x₀, x₁, x₂, x₃]
      v p₀ < v p₁ ∧ v p₁ < v p₂ ∧ v p₂ < v p₃)
    (hasAll : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hAll : ∀ a₀ a₁ a₂ a₃ a₄ a₅ : Fin d,
      ([a₀, a₁, a₂, a₃, a₄, a₅] : List (Fin d)).toFinset = Finset.univ ↔
        hasAll a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val = true) :
    (exactOccExactLetterWords π.perm.toWord 0 (Finset.univ : Finset (Fin d)) 6).card =
      ∑ a₀ : Fin d, ∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ a₃ : Fin d, ∑ a₄ : Fin d, ∑ a₅ : Fin d,
        if hasAll a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val &&
          !hasPat6 P a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val then 1 else 0 := by
  let T := Fin d × Fin d × Fin d × Fin d × Fin d × Fin d
  have hbij :
      (exactOccExactLetterWords π.perm.toWord 0 (Finset.univ : Finset (Fin d)) 6).card =
        (Finset.univ.filter fun t : T ↦
          (hasAll t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.1.val t.2.2.2.2.2.val &&
            !hasPat6 P t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.1.val
              t.2.2.2.2.2.val) = true).card := by
    refine Finset.card_bij
      (fun w hw ↦
        have hl : w.length = 6 :=
          (mem_exactLetterWords.mp (mem_exactOccExactLetterWords.mp hw).1).1
        (w[0]'(by omega), w[1]'(by omega), w[2]'(by omega),
          w[3]'(by omega), w[4]'(by omega), w[5]'(by omega)))
      ?_ ?_ ?_
    · intro w hw
      obtain ⟨hw_elt, hw_occ⟩ := mem_exactOccExactLetterWords.mp hw
      obtain ⟨hl, hset⟩ := mem_exactLetterWords.mp hw_elt
      rcases w with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, _ | ⟨a₅, _ | _⟩⟩⟩⟩⟩⟩ <;>
        simp at hl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
      · exact (hAll a₀ a₁ a₂ a₃ a₄ a₅).mp hset
      · exact (patternOccCount_four_six_eq_zero_iff hsz h0 h1 h2 h3 P hP
          a₀ a₁ a₂ a₃ a₄ a₅).mp hw_occ
    · intro w₁ hw₁ w₂ hw₂ heq
      have hl₁ := (mem_exactLetterWords.mp (mem_exactOccExactLetterWords.mp hw₁).1).1
      have hl₂ := (mem_exactLetterWords.mp (mem_exactOccExactLetterWords.mp hw₂).1).1
      rcases w₁ with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, _ | ⟨a₅, _ | _⟩⟩⟩⟩⟩⟩ <;>
        simp at hl₁
      rcases w₂ with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, _ | ⟨b₅, _ | _⟩⟩⟩⟩⟩⟩ <;>
        simp at hl₂
      dsimp only at heq
      have e0 : a₀ = b₀ := congrArg Prod.fst heq
      have e1 : a₁ = b₁ := congrArg (Prod.fst ∘ Prod.snd) heq
      have e2 : a₂ = b₂ := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) heq
      have e3 : a₃ = b₃ := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) heq
      have e4 : a₄ = b₄ := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) heq
      have e5 : a₅ = b₅ := congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) heq
      subst e0 e1 e2 e3 e4 e5; rfl
    · rintro ⟨a₀, a₁, a₂, a₃, a₄, a₅⟩ ht
      obtain ⟨-, hbool⟩ := Finset.mem_filter.mp ht
      obtain ⟨ha, hp⟩ := Bool.and_eq_true _ _ |>.mp hbool
      refine ⟨[a₀, a₁, a₂, a₃, a₄, a₅], mem_exactOccExactLetterWords.mpr
        ⟨mem_exactLetterWords.mpr ⟨rfl, (hAll a₀ a₁ a₂ a₃ a₄ a₅).mpr ha⟩,
          (patternOccCount_four_six_eq_zero_iff hsz h0 h1 h2 h3 P hP
            a₀ a₁ a₂ a₃ a₄ a₅).mpr hp⟩, rfl⟩
  rw [hbij, Finset.card_filter]
  dsimp only [T]
  simp_rw [Fintype.sum_prod_type]

private lemma sum_univ_fin4_six (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    sumFin4 f =
      ∑ a₀ : Fin 4, ∑ a₁ : Fin 4, ∑ a₂ : Fin 4, ∑ a₃ : Fin 4, ∑ a₄ : Fin 4, ∑ a₅ : Fin 4,
        f a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val := by
  dsimp only [sumFin4]
  rw [← sum_fin_four_val]; refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  rw [← sum_fin_four_val]; refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [← sum_fin_four_val]; refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [← sum_fin_four_val]; refine Finset.sum_congr rfl fun a₃ _ ↦ ?_
  rw [← sum_fin_four_val]; refine Finset.sum_congr rfl fun a₄ _ ↦ ?_
  rw [← sum_fin_four_val]

private lemma sum_univ_fin5_six (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) :
    sumFin5 f =
      ∑ a₀ : Fin 5, ∑ a₁ : Fin 5, ∑ a₂ : Fin 5, ∑ a₃ : Fin 5, ∑ a₄ : Fin 5, ∑ a₅ : Fin 5,
        f a₀.val a₁.val a₂.val a₃.val a₄.val a₅.val := by
  dsimp only [sumFin5]
  rw [← sum_fin_five_val]; refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
  rw [← sum_fin_five_val]; refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [← sum_fin_five_val]; refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [← sum_fin_five_val]; refine Finset.sum_congr rfl fun a₃ _ ↦ ?_
  rw [← sum_fin_five_val]; refine Finset.sum_congr rfl fun a₄ _ ↦ ?_
  rw [← sum_fin_five_val]

/-- Exact number of `1342`-avoiding length-`6` words over `Fin 5`: `14494` (`main.tex:234`). -/
theorem card_exactOccWords_perm1342_5_6 :
    (exactOccWords perm1342.perm.toWord 0 (Finset.univ : Finset (Fin 5)) 6).card = 14494 := by
  have h4 :
      (exactOccExactLetterWords perm1342.perm.toWord 0 (Finset.univ : Finset (Fin 4)) 6).card =
        1406 := by
    rw [card_exactOccExactLetterWords_fin_six size_perm1342 (p₀ := 0) (p₁ := 3) (p₂ := 1) (p₃ := 2)
      (by decide) (by decide) (by decide) (by decide)
      isPat1342 isPat1342_eq_true_iff hasAll4 toFinset_eq_univ_fin4_iff,
      ← sum_univ_fin4_six (fun a₀ a₁ a₂ a₃ a₄ a₅ ↦
        if hasAll4 a₀ a₁ a₂ a₃ a₄ a₅ && !hasPat6 isPat1342 a₀ a₁ a₂ a₃ a₄ a₅ then 1 else 0)]
    decide
  have h5 :
      (exactOccExactLetterWords perm1342.perm.toWord 0 (Finset.univ : Finset (Fin 5)) 6).card =
        1439 := by
    rw [card_exactOccExactLetterWords_fin_six size_perm1342 (p₀ := 0) (p₁ := 3) (p₂ := 1) (p₃ := 2)
      (by decide) (by decide) (by decide) (by decide)
      isPat1342 isPat1342_eq_true_iff hasAll5 toFinset_eq_univ_fin5_iff,
      ← sum_univ_fin5_six (fun a₀ a₁ a₂ a₃ a₄ a₅ ↦
        if hasAll5 a₀ a₁ a₂ a₃ a₄ a₅ && !hasPat6 isPat1342 a₀ a₁ a₂ a₃ a₄ a₅ then 1 else 0)]
    decide
  rw [card_exactOccExactLetterWords_perm4_decomp size_perm1342, h4, h5]

/-- Exact number of `2413`-avoiding length-`6` words over `Fin 5`: `14493` (`main.tex:234`). -/
theorem card_exactOccWords_perm2413_5_6 :
    (exactOccWords PatternPerm.perm2413.perm.toWord 0 (Finset.univ : Finset (Fin 5)) 6).card =
      14493 := by
  have h4 :
      (exactOccExactLetterWords PatternPerm.perm2413.perm.toWord 0
          (Finset.univ : Finset (Fin 4)) 6).card = 1406 := by
    rw [card_exactOccExactLetterWords_fin_six PatternPerm.size_perm2413
      (p₀ := 2) (p₁ := 0) (p₂ := 3) (p₃ := 1)
      (by decide) (by decide) (by decide) (by decide)
      isPat2413 isPat2413_eq_true_iff hasAll4 toFinset_eq_univ_fin4_iff,
      ← sum_univ_fin4_six (fun a₀ a₁ a₂ a₃ a₄ a₅ ↦
        if hasAll4 a₀ a₁ a₂ a₃ a₄ a₅ && !hasPat6 isPat2413 a₀ a₁ a₂ a₃ a₄ a₅ then 1 else 0)]
    decide
  have h5 :
      (exactOccExactLetterWords PatternPerm.perm2413.perm.toWord 0
          (Finset.univ : Finset (Fin 5)) 6).card = 1438 := by
    rw [card_exactOccExactLetterWords_fin_six PatternPerm.size_perm2413
      (p₀ := 2) (p₁ := 0) (p₂ := 3) (p₃ := 1)
      (by decide) (by decide) (by decide) (by decide)
      isPat2413 isPat2413_eq_true_iff hasAll5 toFinset_eq_univ_fin5_iff,
      ← sum_univ_fin5_six (fun a₀ a₁ a₂ a₃ a₄ a₅ ↦
        if hasAll5 a₀ a₁ a₂ a₃ a₄ a₅ && !hasPat6 isPat2413 a₀ a₁ a₂ a₃ a₄ a₅ then 1 else 0)]
    decide
  rw [card_exactOccExactLetterWords_perm4_decomp PatternPerm.size_perm2413, h4, h5]

/-- Corollary 1.3 non-converse (`main.tex:234`): `1342` and `2413` are not word-Wilf-equivalent
over `[k]^n`, separated at `k = 5, n = 6` (`14494 ≠ 14493`). -/
theorem perm1342_not_wilfEquivWords_perm2413 :
    ¬ ∀ k n : ℕ,
      (exactOccWords perm1342.perm.toWord 0 (Finset.univ : Finset (Fin k)) n).card =
        (exactOccWords PatternPerm.perm2413.perm.toWord 0
          (Finset.univ : Finset (Fin k)) n).card := by
  intro h
  have h56 := h 5 6
  rw [card_exactOccWords_perm1342_5_6, card_exactOccWords_perm2413_5_6] at h56
  omega

end Corollary1_3

end Papers.arxiv_2102_00443
