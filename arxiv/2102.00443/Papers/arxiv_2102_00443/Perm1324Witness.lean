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

public import PaperLib.Combinatorics.PermutationPattern.BursteinConjecture
public import PaperLib.Combinatorics.PermutationPattern.CycleAvoidance
public import PaperLib.Combinatorics.Words.PatternOccurrence

import PaperLib.Combinatorics.PermutationPattern.Baxter
import Papers.arxiv_2102_00443.PermutationSieve

/-!
# Corollary 1.3 Transposition Witness: 1324 vs. 2413

Formal counterexample witnessing the transposition slip in the Corollary 1.3 example of Mansour
and Rastegar's paper *Pattern occurrences in $k$-ary words revisited: a few new and old
observations* (`arXiv:2102.00443`, `main.tex:234`) under standard
Lean axioms: explicit `Fin 6` permutations and exact `S_6` avoidance counts (`513 ≠ 512`)
witnessing that `1324` and `2413` are not Wilf-equivalent.

## Main declarations

- `card_avoidsPattern_perm1324_six`
- `card_avoidsPattern_perm2413_six`
- `perm1324_not_wilfEquiv_perm2413_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443`), Corollary 1.3
example (line 234).

## Formalization notes

See `Papers/arxiv-2102.00443/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2102_00443

open List

section Corollary13TranspositionWitness

private def hasGt (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => decide (a < x) || hasGt a xs

private def hasBetweenGt (a b : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => (decide (a < x) && decide (x < b) && hasGt b xs) || hasBetweenGt a b xs

private def has1324Aux (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => (decide (a < x) && hasBetweenGt a x xs) || has1324Aux a xs

private def has1324List : List ℕ → Bool
  | [] => false
  | x :: xs => has1324Aux x xs || has1324List xs

private lemma hasGt_iff (a : ℕ) (l : List ℕ) :
    hasGt a l = true ↔ ∃ i : Fin l.length, a < l[i.val] := by
  induction l with
  | nil => simp [hasGt]
  | cons x xs ih =>
    rw [hasGt, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨⟨0, by simp⟩, h⟩
      · exact ⟨⟨i.val + 1, by simp⟩, hi⟩
    · rintro ⟨⟨i, hi⟩, h⟩
      rcases i with _ | i
      · exact Or.inl h
      · exact Or.inr ⟨⟨i, by simpa using hi⟩, h⟩

private lemma hasBetweenGt_iff (a b : ℕ) (l : List ℕ) :
    hasBetweenGt a b l = true ↔
      ∃ i j : Fin l.length, i < j ∧ a < l[i.val] ∧ l[i.val] < b ∧ b < l[j.val] := by
  induction l with
  | nil => simp [hasBetweenGt]
  | cons x xs ih =>
    rw [hasBetweenGt, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, ih, hasGt_iff]
    constructor
    · rintro (⟨⟨h1, h2⟩, j, hj⟩ | ⟨i, j, hij, h1, h2, h3⟩)
      · exact ⟨⟨0, by simp⟩, ⟨j.val + 1, by simp⟩, Fin.mk_lt_mk.mpr (by omega), h1, h2, hj⟩
      · exact ⟨⟨i.val + 1, by simp⟩, ⟨j.val + 1, by simp⟩,
          Fin.mk_lt_mk.mpr (by omega), h1, h2, h3⟩
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, h1, h2, h3⟩
      rcases i with _ | i <;> rcases j with _ | j
      · exact absurd (Fin.mk_lt_mk.mp hij) (by omega)
      · exact Or.inl ⟨⟨h1, h2⟩, ⟨j, by simpa using hj⟩, h3⟩
      · exact absurd (Fin.mk_lt_mk.mp hij) (by omega)
      · exact Or.inr ⟨⟨i, by simpa using hi⟩, ⟨j, by simpa using hj⟩,
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hij; omega), h1, h2, h3⟩

private lemma has1324Aux_iff (a : ℕ) (l : List ℕ) :
    has1324Aux a l = true ↔
      ∃ j k m : Fin l.length,
        j < k ∧ k < m ∧ a < l[k.val] ∧ l[k.val] < l[j.val] ∧ l[j.val] < l[m.val] := by
  induction l with
  | nil => simp [has1324Aux]
  | cons x xs ih =>
    rw [has1324Aux, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, hasBetweenGt_iff]
    constructor
    · rintro (⟨_, k, m, hkm, h1, h2, h3⟩ | ⟨j, k, m, hjk, hkm, h1, h2, h3⟩)
      · exact ⟨⟨0, by simp⟩, ⟨k.val + 1, by simp⟩, ⟨m.val + 1, by simp⟩,
          Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), h1, h2, h3⟩
      · exact ⟨⟨j.val + 1, by simp⟩, ⟨k.val + 1, by simp⟩, ⟨m.val + 1, by simp⟩,
          Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), h1, h2, h3⟩
    · rintro ⟨⟨j, hj⟩, ⟨k, hk⟩, ⟨m, hm⟩, hjk, hkm, h1, h2, h3⟩
      rcases j with _ | j <;> rcases k with _ | k <;> rcases m with _ | m
      all_goals try exact absurd (Fin.mk_lt_mk.mp hjk) (by omega)
      all_goals try exact absurd (Fin.mk_lt_mk.mp hkm) (by omega)
      · exact Or.inl ⟨h1.trans h2, ⟨k, by simpa using hk⟩, ⟨m, by simpa using hm⟩,
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hkm; omega), h1, h2, h3⟩
      · exact Or.inr ⟨⟨j, by simpa using hj⟩, ⟨k, by simpa using hk⟩, ⟨m, by simpa using hm⟩,
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hjk; omega),
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hkm; omega), h1, h2, h3⟩

private lemma has1324List_iff (l : List ℕ) :
    has1324List l = true ↔
      ∃ i j k m : Fin l.length,
        i < j ∧ j < k ∧ k < m ∧
          l[i.val] < l[k.val] ∧ l[k.val] < l[j.val] ∧ l[j.val] < l[m.val] := by
  induction l with
  | nil => simp [has1324List]
  | cons x xs ih =>
    rw [has1324List, Bool.or_eq_true, ih, has1324Aux_iff]
    constructor
    · rintro (⟨j, k, m, hjk, hkm, h1, h2, h3⟩ | ⟨i, j, k, m, hij, hjk, hkm, h1, h2, h3⟩)
      · exact ⟨⟨0, by simp⟩, ⟨j.val + 1, by simp⟩, ⟨k.val + 1, by simp⟩,
          ⟨m.val + 1, by simp⟩, Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega),
          Fin.mk_lt_mk.mpr (by omega), h1, h2, h3⟩
      · exact ⟨⟨i.val + 1, by simp⟩, ⟨j.val + 1, by simp⟩, ⟨k.val + 1, by simp⟩,
          ⟨m.val + 1, by simp⟩, Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega),
          Fin.mk_lt_mk.mpr (by omega), h1, h2, h3⟩
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨m, hm⟩, hij, hjk, hkm, h1, h2, h3⟩
      rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;> rcases m with _ | m
      all_goals try exact absurd (Fin.mk_lt_mk.mp hij) (by omega)
      all_goals try exact absurd (Fin.mk_lt_mk.mp hjk) (by omega)
      all_goals try exact absurd (Fin.mk_lt_mk.mp hkm) (by omega)
      · exact Or.inl ⟨⟨j, by simpa using hj⟩, ⟨k, by simpa using hk⟩, ⟨m, by simpa using hm⟩,
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hjk; omega),
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hkm; omega), h1, h2, h3⟩
      · exact Or.inr ⟨⟨i, by simpa using hi⟩, ⟨j, by simpa using hj⟩, ⟨k, by simpa using hk⟩,
          ⟨m, by simpa using hm⟩, Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hij; omega),
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hjk; omega),
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hkm; omega), h1, h2, h3⟩

private def hasOpenGt (a b : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => (decide (a < x) && decide (x < b)) || hasOpenGt a b xs

private def hasLtOpenGt (a b : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => (decide (x < a) && hasOpenGt a b xs) || hasLtOpenGt a b xs

private def has2413Aux (a : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => (decide (a < x) && hasLtOpenGt a x xs) || has2413Aux a xs

private def has2413List : List ℕ → Bool
  | [] => false
  | x :: xs => has2413Aux x xs || has2413List xs

private lemma hasOpenGt_iff (a b : ℕ) (l : List ℕ) :
    hasOpenGt a b l = true ↔ ∃ m : Fin l.length, a < l[m.val] ∧ l[m.val] < b := by
  induction l with
  | nil => simp [hasOpenGt]
  | cons x xs ih =>
    rw [hasOpenGt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨m, hm⟩)
      · exact ⟨⟨0, by simp⟩, h⟩
      · exact ⟨⟨m.val + 1, by simp⟩, hm⟩
    · rintro ⟨⟨m, hm⟩, h⟩
      rcases m with _ | m
      · exact Or.inl h
      · exact Or.inr ⟨⟨m, by simpa using hm⟩, h⟩

private lemma hasLtOpenGt_iff (a b : ℕ) (l : List ℕ) :
    hasLtOpenGt a b l = true ↔
      ∃ k m : Fin l.length, k < m ∧ l[k.val] < a ∧ a < l[m.val] ∧ l[m.val] < b := by
  induction l with
  | nil => simp [hasLtOpenGt]
  | cons x xs ih =>
    rw [hasLtOpenGt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, hasOpenGt_iff]
    constructor
    · rintro (⟨h1, m, h2, h3⟩ | ⟨k, m, hkm, h1, h2, h3⟩)
      · exact ⟨⟨0, by simp⟩, ⟨m.val + 1, by simp⟩, Fin.mk_lt_mk.mpr (by omega), h1, h2, h3⟩
      · exact ⟨⟨k.val + 1, by simp⟩, ⟨m.val + 1, by simp⟩,
          Fin.mk_lt_mk.mpr (by omega), h1, h2, h3⟩
    · rintro ⟨⟨k, hk⟩, ⟨m, hm⟩, hkm, h1, h2, h3⟩
      rcases k with _ | k <;> rcases m with _ | m
      · exact absurd (Fin.mk_lt_mk.mp hkm) (by omega)
      · exact Or.inl ⟨h1, ⟨m, by simpa using hm⟩, h2, h3⟩
      · exact absurd (Fin.mk_lt_mk.mp hkm) (by omega)
      · exact Or.inr ⟨⟨k, by simpa using hk⟩, ⟨m, by simpa using hm⟩,
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hkm; omega), h1, h2, h3⟩

private lemma has2413Aux_iff (a : ℕ) (l : List ℕ) :
    has2413Aux a l = true ↔
      ∃ j k m : Fin l.length,
        j < k ∧ k < m ∧ l[k.val] < a ∧ a < l[m.val] ∧ l[m.val] < l[j.val] := by
  induction l with
  | nil => simp [has2413Aux]
  | cons x xs ih =>
    rw [has2413Aux, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, hasLtOpenGt_iff]
    constructor
    · rintro (⟨_, k, m, hkm, h1, h2, h3⟩ | ⟨j, k, m, hjk, hkm, h1, h2, h3⟩)
      · exact ⟨⟨0, by simp⟩, ⟨k.val + 1, by simp⟩, ⟨m.val + 1, by simp⟩,
          Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), h1, h2, h3⟩
      · exact ⟨⟨j.val + 1, by simp⟩, ⟨k.val + 1, by simp⟩, ⟨m.val + 1, by simp⟩,
          Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega), h1, h2, h3⟩
    · rintro ⟨⟨j, hj⟩, ⟨k, hk⟩, ⟨m, hm⟩, hjk, hkm, h1, h2, h3⟩
      rcases j with _ | j <;> rcases k with _ | k <;> rcases m with _ | m
      all_goals try exact absurd (Fin.mk_lt_mk.mp hjk) (by omega)
      all_goals try exact absurd (Fin.mk_lt_mk.mp hkm) (by omega)
      · exact Or.inl ⟨h2.trans h3, ⟨k, by simpa using hk⟩, ⟨m, by simpa using hm⟩,
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hkm; omega), h1, h2, h3⟩
      · exact Or.inr ⟨⟨j, by simpa using hj⟩, ⟨k, by simpa using hk⟩, ⟨m, by simpa using hm⟩,
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hjk; omega),
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hkm; omega), h1, h2, h3⟩

private lemma has2413List_iff (l : List ℕ) :
    has2413List l = true ↔
      ∃ i j k m : Fin l.length,
        i < j ∧ j < k ∧ k < m ∧
          l[k.val] < l[i.val] ∧ l[i.val] < l[m.val] ∧ l[m.val] < l[j.val] := by
  induction l with
  | nil => simp [has2413List]
  | cons x xs ih =>
    rw [has2413List, Bool.or_eq_true, ih, has2413Aux_iff]
    constructor
    · rintro (⟨j, k, m, hjk, hkm, h1, h2, h3⟩ | ⟨i, j, k, m, hij, hjk, hkm, h1, h2, h3⟩)
      · exact ⟨⟨0, by simp⟩, ⟨j.val + 1, by simp⟩, ⟨k.val + 1, by simp⟩,
          ⟨m.val + 1, by simp⟩, Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega),
          Fin.mk_lt_mk.mpr (by omega), h1, h2, h3⟩
      · exact ⟨⟨i.val + 1, by simp⟩, ⟨j.val + 1, by simp⟩, ⟨k.val + 1, by simp⟩,
          ⟨m.val + 1, by simp⟩, Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr (by omega),
          Fin.mk_lt_mk.mpr (by omega), h1, h2, h3⟩
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨m, hm⟩, hij, hjk, hkm, h1, h2, h3⟩
      rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;> rcases m with _ | m
      all_goals try exact absurd (Fin.mk_lt_mk.mp hij) (by omega)
      all_goals try exact absurd (Fin.mk_lt_mk.mp hjk) (by omega)
      all_goals try exact absurd (Fin.mk_lt_mk.mp hkm) (by omega)
      · exact Or.inl ⟨⟨j, by simpa using hj⟩, ⟨k, by simpa using hk⟩, ⟨m, by simpa using hm⟩,
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hjk; omega),
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hkm; omega), h1, h2, h3⟩
      · exact Or.inr ⟨⟨i, by simpa using hi⟩, ⟨j, by simpa using hj⟩, ⟨k, by simpa using hk⟩,
          ⟨m, by simpa using hm⟩, Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hij; omega),
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hjk; omega),
          Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hkm; omega), h1, h2, h3⟩

private lemma avoidsPattern_perm1324_iff_not_has1324List {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm1324 ↔ (!has1324List (ω.toWord.map Fin.val)) = true := by
  have hnot : ((!has1324List (ω.toWord.map Fin.val)) = true) ↔
      ¬ (has1324List (ω.toWord.map Fin.val) = true) := by
    cases has1324List (ω.toWord.map Fin.val) <;> decide
  rw [Equiv.Perm.avoidsPattern_perm1324_iff, hnot, has1324List_iff]
  have hlen : (ω.toWord.map Fin.val).length = n := by simp
  let e : Fin (ω.toWord.map Fin.val).length ≃o Fin n := Fin.castOrderIso hlen
  have hget : ∀ i : Fin (ω.toWord.map Fin.val).length,
      (ω.toWord.map Fin.val)[i.val] = (ω (e i)).val := fun i ↦ by
    rw [List.getElem_map, Equiv.Perm.getElem_toWord]
    exact congrArg (fun x : Fin n ↦ (ω x).val) (Fin.ext rfl)
  constructor
  · rintro h ⟨i, j, k, m, hij, hjk, hkm, h1, h2, h3⟩
    simp only [hget] at h1 h2 h3
    exact h (e i) (e j) (e k) (e m) (e.strictMono hij) (e.strictMono hjk)
      (e.strictMono hkm) ⟨h1, h2, h3⟩
  · intro h i j k m hij hjk hkm ⟨h1, h2, h3⟩
    refine h ⟨e.symm i, e.symm j, e.symm k, e.symm m,
      e.symm.strictMono hij, e.symm.strictMono hjk, e.symm.strictMono hkm, ?_⟩
    simp only [hget, e.apply_symm_apply]
    exact ⟨h1, h2, h3⟩

private lemma avoidsPattern_perm2413_iff_not_has2413List {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    ω.AvoidsPattern PatternPerm.perm2413 ↔ (!has2413List (ω.toWord.map Fin.val)) = true := by
  have hnot : ((!has2413List (ω.toWord.map Fin.val)) = true) ↔
      ¬ (has2413List (ω.toWord.map Fin.val) = true) := by
    cases has2413List (ω.toWord.map Fin.val) <;> decide
  rw [Equiv.Perm.avoidsPattern_perm2413_iff, hnot, has2413List_iff]
  have hlen : (ω.toWord.map Fin.val).length = n := by simp
  let e : Fin (ω.toWord.map Fin.val).length ≃o Fin n := Fin.castOrderIso hlen
  have hget : ∀ i : Fin (ω.toWord.map Fin.val).length,
      (ω.toWord.map Fin.val)[i.val] = (ω (e i)).val := fun i ↦ by
    rw [List.getElem_map, Equiv.Perm.getElem_toWord]
    exact congrArg (fun x : Fin n ↦ (ω x).val) (Fin.ext rfl)
  constructor
  · rintro h ⟨i, j, k, m, hij, hjk, hkm, h1, h2, h3⟩
    simp only [hget] at h1 h2 h3
    exact h (e i) (e j) (e k) (e m) (e.strictMono hij) (e.strictMono hjk)
      (e.strictMono hkm) ⟨h1, h2, h3⟩
  · intro h i j k m hij hjk hkm ⟨h1, h2, h3⟩
    refine h ⟨e.symm i, e.symm j, e.symm k, e.symm m,
      e.symm.strictMono hij, e.symm.strictMono hjk, e.symm.strictMono hkm, ?_⟩
    simp only [hget, e.apply_symm_apply]
    exact ⟨h1, h2, h3⟩

private def count6 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  (List.range 6).foldl (fun acc a ↦ acc +
    (List.range 6).foldl (fun acc b ↦ acc + if b == a then 0 else
      (List.range 6).foldl (fun acc c ↦ acc + if c == a || c == b then 0 else
        (List.range 6).foldl (fun acc d ↦ acc + if d == a || d == b || d == c then 0 else
          (List.range 6).foldl (fun acc e ↦
            acc + if e == a || e == b || e == c || e == d then 0 else
              (List.range 6).foldl (fun acc g ↦
                acc + if g == a || g == b || g == c || g == d || g == e then 0 else
                  f a b c d e g) 0) 0) 0) 0) 0) 0

private lemma sum_fin_six_val (g : ℕ → ℕ) :
    (∑ x : Fin 6, g x.val) = (List.range 6).foldl (fun acc x ↦ acc + g x) 0 := by
  have hfr : List.range 6 = [0, 1, 2, 3, 4, 5] := by decide
  rw [Fin.sum_univ_six, hfr]
  change g 0 + g 1 + g 2 + g 3 + g 4 + g 5 = _
  simp only [List.foldl_cons, List.foldl_nil, zero_add]

private abbrev Tuple6 := Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6

private def distinct6 (t : Tuple6) : Prop :=
  t.2.1 ≠ t.1 ∧
  (t.2.2.1 ≠ t.1 ∧ t.2.2.1 ≠ t.2.1) ∧
  (t.2.2.2.1 ≠ t.1 ∧ t.2.2.2.1 ≠ t.2.1 ∧ t.2.2.2.1 ≠ t.2.2.1) ∧
  (t.2.2.2.2.1 ≠ t.1 ∧ t.2.2.2.2.1 ≠ t.2.1 ∧ t.2.2.2.2.1 ≠ t.2.2.1 ∧
    t.2.2.2.2.1 ≠ t.2.2.2.1) ∧
  (t.2.2.2.2.2 ≠ t.1 ∧ t.2.2.2.2.2 ≠ t.2.1 ∧ t.2.2.2.2.2 ≠ t.2.2.1 ∧
    t.2.2.2.2.2 ≠ t.2.2.2.1 ∧ t.2.2.2.2.2 ≠ t.2.2.2.2.1)

private instance : DecidablePred distinct6 := fun _ ↦
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

private def tuple6Fun (t : Tuple6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => t.1
  | ⟨1, _⟩ => t.2.1
  | ⟨2, _⟩ => t.2.2.1
  | ⟨3, _⟩ => t.2.2.2.1
  | ⟨4, _⟩ => t.2.2.2.2.1
  | ⟨5, _⟩ => t.2.2.2.2.2

private lemma tuple6Fun_injective {t : Tuple6} (ht : distinct6 t) :
    Function.Injective (tuple6Fun t) := by
  rcases ht with ⟨h1, ⟨h2a, h2b⟩, ⟨h3a, h3b, h3c⟩, ⟨h4a, h4b, h4c, h4d⟩,
    ⟨h5a, h5b, h5c, h5d, h5e⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [tuple6Fun]

private def permToTuple6 (ω : Equiv.Perm (Fin 6)) : Tuple6 :=
  (ω 0, ω 1, ω 2, ω 3, ω 4, ω 5)

private lemma distinct6_permToTuple6 (ω : Equiv.Perm (Fin 6)) : distinct6 (permToTuple6 ω) := by
  refine ⟨ω.injective.ne (by decide), ⟨ω.injective.ne (by decide), ω.injective.ne (by decide)⟩,
    ⟨ω.injective.ne (by decide), ω.injective.ne (by decide), ω.injective.ne (by decide)⟩,
    ⟨ω.injective.ne (by decide), ω.injective.ne (by decide), ω.injective.ne (by decide),
      ω.injective.ne (by decide)⟩,
    ⟨ω.injective.ne (by decide), ω.injective.ne (by decide), ω.injective.ne (by decide),
      ω.injective.ne (by decide), ω.injective.ne (by decide)⟩⟩

private lemma toWord_map_eq_tuple6 (ω : Equiv.Perm (Fin 6)) :
    ω.toWord.map Fin.val =
      [(ω 0).val, (ω 1).val, (ω 2).val, (ω 3).val, (ω 4).val, (ω 5).val] := by
  have hfr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  simp [Equiv.Perm.toWord_def, hfr]

private lemma card_filter_perm6_eq_count6 (b : List ℕ → Bool) :
    (Finset.univ.filter fun ω : Equiv.Perm (Fin 6) ↦ b (ω.toWord.map Fin.val) = true).card =
      count6 (fun a b' c d e g ↦ if b [a, b', c, d, e, g] then 1 else 0) := by
  have hbij :
      (Finset.univ.filter fun ω : Equiv.Perm (Fin 6) ↦ b (ω.toWord.map Fin.val) = true).card =
      (Finset.univ.filter fun t : Tuple6 ↦
        distinct6 t ∧ b [t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.1.val,
          t.2.2.2.2.1.val, t.2.2.2.2.2.val] = true).card := by
    refine Finset.card_bij (fun ω _ ↦ permToTuple6 ω) ?_ ?_ ?_
    · intro ω hω
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, distinct6_permToTuple6 ω, ?_⟩
      simpa [permToTuple6, toWord_map_eq_tuple6] using (Finset.mem_filter.mp hω).2
    · intro ω₁ _ ω₂ _ h
      ext i
      have h0 : ω₁ 0 = ω₂ 0 := congrArg Prod.fst h
      have h1 : ω₁ 1 = ω₂ 1 := congrArg (Prod.fst ∘ Prod.snd) h
      have h2 : ω₁ 2 = ω₂ 2 := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h
      have h3 : ω₁ 3 = ω₂ 3 := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h
      have h4 : ω₁ 4 = ω₂ 4 :=
        congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h
      have h5 : ω₁ 5 = ω₂ 5 :=
        congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h
      fin_cases i
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
      · exact congrArg Fin.val h2
      · exact congrArg Fin.val h3
      · exact congrArg Fin.val h4
      · exact congrArg Fin.val h5
    · rintro ⟨a, b', c, d, e, g⟩ ht
      obtain ⟨_, hdist, hb⟩ := Finset.mem_filter.mp ht
      let ω : Equiv.Perm (Fin 6) :=
        Equiv.ofBijective (tuple6Fun (a, b', c, d, e, g))
          (Finite.injective_iff_bijective.mp (tuple6Fun_injective hdist))
      have hperm : permToTuple6 ω = (a, b', c, d, e, g) := rfl
      refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hperm⟩
      have hw : ω.toWord.map Fin.val = [a.val, b'.val, c.val, d.val, e.val, g.val] :=
        toWord_map_eq_tuple6 ω
      rwa [hw]
  rw [hbij, Finset.card_filter]
  simp_rw [Fintype.sum_prod_type]
  symm
  dsimp only [count6]
  rw [← sum_fin_six_val]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← sum_fin_six_val]; refine Finset.sum_congr rfl fun b' _ ↦ ?_
  by_cases hba : b' = a
  · have hbeq : (b'.val == a.val) = true := beq_iff_eq.mpr (congrArg Fin.val hba)
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hbeq hn]
    exact (Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦
      Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun g _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd hba h.1.1).symm
  · have hbeq : ¬ (b'.val == a.val) = true := fun h ↦ hba (Fin.ext (beq_iff_eq.mp h))
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hbeq, ← sum_fin_six_val]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hca : c = a ∨ c = b'
    · have hceq : (c.val == a.val || c.val == b'.val) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq]; rcases hca with rfl | rfl <;> simp
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hceq hn]
      exact (Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun e _ ↦
        Finset.sum_eq_zero fun g _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (by
          rcases hca with rfl | rfl
          · exact h.1.2.1.1 rfl
          · exact h.1.2.1.2 rfl)).symm
    · have hceq : ¬ (c.val == a.val || c.val == b'.val) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, Fin.ext_iff] at hca ⊢; exact hca
      rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hceq, ← sum_fin_six_val]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hda : d = a ∨ d = b' ∨ d = c
      · have hdeq : (d.val == a.val || d.val == b'.val || d.val == c.val) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]
          rcases hda with rfl | rfl | rfl <;> simp
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hdeq hn]
        exact (Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun g _ ↦
          ite_eq_right_iff.mpr fun h ↦ False.elim (by
            rcases hda with rfl | rfl | rfl
            · exact h.1.2.2.1.1 rfl
            · exact h.1.2.2.1.2.1 rfl
            · exact h.1.2.2.1.2.2 rfl)).symm
      · have hdeq : ¬ (d.val == a.val || d.val == b'.val || d.val == c.val) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq, Fin.ext_iff, or_assoc] at hda ⊢; exact hda
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hdeq, ← sum_fin_six_val]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hea : e = a ∨ e = b' ∨ e = c ∨ e = d
        · have heeq : (e.val == a.val || e.val == b'.val || e.val == c.val ||
              e.val == d.val) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq]
            rcases hea with rfl | rfl | rfl | rfl <;> simp
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd heeq hn]
          exact (Finset.sum_eq_zero fun g _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (by
            rcases hea with rfl | rfl | rfl | rfl
            · exact h.1.2.2.2.1.1 rfl
            · exact h.1.2.2.2.1.2.1 rfl
            · exact h.1.2.2.2.1.2.2.1 rfl
            · exact h.1.2.2.2.1.2.2.2 rfl)).symm
        · have heeq : ¬ (e.val == a.val || e.val == b'.val || e.val == c.val ||
              e.val == d.val) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq, Fin.ext_iff, or_assoc] at hea ⊢; exact hea
          rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp heeq, ← sum_fin_six_val]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hdist_iff : distinct6 (a, b', c, d, e, g) ↔
              ¬ (g.val == a.val || g.val == b'.val || g.val == c.val ||
                g.val == d.val || g.val == e.val) = true := by
            simp only [distinct6, Bool.or_eq_true, beq_iff_eq, ne_eq, Fin.ext_iff, not_or]
            refine ⟨fun h ↦ ⟨⟨⟨⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.1⟩,
              h.2.2.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.2.2⟩, fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ ↦ ?_⟩
            simp only [Fin.ext_iff, not_or] at hba hca hda hea
            exact ⟨hba, ⟨hca.1, hca.2⟩, ⟨hda.1, hda.2.1, hda.2.2⟩,
              ⟨hea.1, hea.2.1, hea.2.2.1, hea.2.2.2⟩, ⟨h1, h2, h3, h4, h5⟩⟩
          by_cases hg : (g.val == a.val || g.val == b'.val || g.val == c.val ||
              g.val == d.val || g.val == e.val) = true
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hg hn]
            exact (ite_eq_right_iff.mpr
              fun h ↦ absurd h.1 (hdist_iff.not.mpr (not_not.mpr hg))).symm
          · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hg]
            by_cases hb : b [a.val, b'.val, c.val, d.val, e.val, g.val] = true
            · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hb hn]
              exact (ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hdist_iff.mpr hg, hb⟩ hn).symm
            · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hb]
              exact (ite_eq_right_iff.mpr fun h ↦ absurd h.2 hb).symm

/-- Exact number of `1324`-avoiding permutations in `Equiv.Perm (Fin 6)` is `513`. -/
theorem card_avoidsPattern_perm1324_six :
    (Finset.univ.filter fun ω : Equiv.Perm (Fin 6) ↦
      ω.AvoidsPattern PatternPerm.perm1324).card = 513 := by
  have heq :
      (Finset.univ.filter fun ω : Equiv.Perm (Fin 6) ↦ ω.AvoidsPattern PatternPerm.perm1324) =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin 6) ↦
        (!has1324List (ω.toWord.map Fin.val)) = true) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      avoidsPattern_perm1324_iff_not_has1324List]
  rw [heq, card_filter_perm6_eq_count6 (fun l ↦ !has1324List l)]
  decide

/-- Exact number of `2413`-avoiding permutations in `Equiv.Perm (Fin 6)` is `512`. -/
theorem card_avoidsPattern_perm2413_six :
    (Finset.univ.filter fun ω : Equiv.Perm (Fin 6) ↦
      ω.AvoidsPattern PatternPerm.perm2413).card = 512 := by
  have heq :
      (Finset.univ.filter fun ω : Equiv.Perm (Fin 6) ↦ ω.AvoidsPattern PatternPerm.perm2413) =
      (Finset.univ.filter fun ω : Equiv.Perm (Fin 6) ↦
        (!has2413List (ω.toWord.map Fin.val)) = true) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      avoidsPattern_perm2413_iff_not_has2413List]
  rw [heq, card_filter_perm6_eq_count6 (fun l ↦ !has2413List l)]
  decide

/-- Corollary 1.3 transposition witness (`main.tex:234`): `1324` (`[0, 2, 1, 3]`) and `2413`
(`[1, 3, 0, 2]`) are not Wilf-equivalent in `Equiv.Perm (Fin 6)`, witnessed explicitly by
`[4, 5, 1, 3, 0, 2]` (avoids `1324`, contains `2413`), `[4, 5, 0, 2, 1, 3]` (avoids `2413`,
contains `1324`), and exact `S_6` avoidance counts `513 ≠ 512`. -/
theorem perm1324_not_wilfEquiv_perm2413_witness :
    let ω₁ : Equiv.Perm (Fin 6) := Equiv.Perm.ofWord [4, 5, 1, 3, 0, 2] (by decide)
    let ω₂ : Equiv.Perm (Fin 6) := Equiv.Perm.ofWord [4, 5, 0, 2, 1, 3] (by decide)
    (ω₁.AvoidsPattern PatternPerm.perm1324 ∧ ω₁.ContainsPattern PatternPerm.perm2413) ∧
    (ω₂.AvoidsPattern PatternPerm.perm2413 ∧ ω₂.ContainsPattern PatternPerm.perm1324) ∧
    (exactOccPerm PatternPerm.perm1324.perm.toWord 0 6).card = 513 ∧
    (exactOccPerm PatternPerm.perm2413.perm.toWord 0 6).card = 512 ∧
    ¬ (∀ n : ℕ,
      (exactOccPerm PatternPerm.perm1324.perm.toWord 0 n).card =
        (exactOccPerm PatternPerm.perm2413.perm.toWord 0 n).card) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, fun h ↦ ?_⟩
  · rw [Equiv.Perm.avoidsPattern_perm1324_iff]
    decide
  · rw [Equiv.Perm.containsPattern_perm2413_iff]
    refine ⟨2, 3, 4, 5, by decide, by decide, by decide, ?_⟩
    decide
  · rw [Equiv.Perm.avoidsPattern_perm2413_iff]
    decide
  · rw [Equiv.Perm.containsPattern_perm1324_iff]
    refine ⟨2, 3, 4, 5, by decide, by decide, by decide, ?_⟩
    decide
  · rw [card_exactOccPerm_zero_eq_card_avoidsPattern, card_avoidsPattern_perm1324_six]
  · rw [card_exactOccPerm_zero_eq_card_avoidsPattern, card_avoidsPattern_perm2413_six]
  · have h6 := h 6
    rw [card_exactOccPerm_zero_eq_card_avoidsPattern,
      card_exactOccPerm_zero_eq_card_avoidsPattern,
      card_avoidsPattern_perm1324_six, card_avoidsPattern_perm2413_six] at h6
    omega

end Corollary13TranspositionWitness

end Papers.arxiv_2102_00443
