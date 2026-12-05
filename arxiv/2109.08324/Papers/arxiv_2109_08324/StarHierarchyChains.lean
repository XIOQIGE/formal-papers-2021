module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miikka Vilander, "Games for Succinctness of Regular Expressions", arXiv:2109.08324 (v1),
https://arxiv.org/abs/2109.08324 (also published in EPTCS 346, 2021, pp. 258-272,
doi:10.4204/EPTCS.346.17). Original paper copyright (c) 2021 Miikka Vilander, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2109_08324.ChainEquiv
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Maximal Contiguous Chains and Witness Words for Section 5

Helper module providing maximal contiguous run predicates (`StarHierarchy.HasAllEvenChains`,
`StarHierarchy.HasOddChain`), the Section 5 language `StarHierarchy.lang`, its $n$-star regular
expression upper bound `StarHierarchy.reOfLang`, and the witness words
`StarHierarchy.witnessWord` with monotonicity and odd-chain preservation lemmas.

All declarations live in `Papers.arxiv_2109_08324`.

## Main declarations

- `StarHierarchy.HasAllEvenChains`, `StarHierarchy.HasOddChain`,
  `StarHierarchy.not_hasAllEvenChains_iff_hasOddChain`.
- `StarHierarchy.lang`, `StarHierarchy.mem_compl_lang_iff`.
- `StarHierarchy.reOfLang`, `StarHierarchy.matches'_reOfLang`, `StarHierarchy.starCount_reOfLang`.
- `StarHierarchy.witnessWord`, `StarHierarchy.witnessLang`, `StarHierarchy.witnessWord_mem_lang`.

## Source correspondence

Corresponds to the definitions and chain lemmas in Section 5 of
`regame.tex` (lines 402–450).
-/

@[expose] public section

namespace Papers.arxiv_2109_08324

open scoped Computability

namespace StarHierarchy

/-! ### Maximal contiguous chains (runs) of a symbol in a word -/

section Chains

variable {α : Type*}

/-- The single-step language `{[a, a]} ∪ {[b] | b ≠ a}` generating words whose maximal
contiguous `a`-chains all have even length. -/
def evenChainStep (a : α) : Language α :=
  {u | u = [a, a] ∨ ∃ b, b ≠ a ∧ u = [b]}

lemma mem_evenChainStep_iff {a : α} {u : List α} :
    u ∈ evenChainStep a ↔ u = [a, a] ∨ ∃ b, b ≠ a ∧ u = [b] := Iff.rfl

/-- Every maximal contiguous run of `a` in `w` has even length. -/
def HasAllEvenChains (a : α) (w : List α) : Prop :=
  w ∈ (evenChainStep a)∗

lemma hasAllEvenChains_def (a : α) (w : List α) :
    HasAllEvenChains a w ↔ w ∈ (evenChainStep a)∗ := Iff.rfl

/-- `w` contains a maximal contiguous `a`-chain of odd length. -/
def HasOddChain (a : α) (w : List α) : Prop :=
  ∃ u v : List α, ∃ m : ℕ,
    w = u ++ List.replicate (2 * m + 1) a ++ v ∧
    u.getLast? ≠ some a ∧
    v.head? ≠ some a

lemma hasOddChain_def (a : α) (w : List α) :
    HasOddChain a w ↔
      ∃ u v : List α, ∃ m : ℕ,
        w = u ++ List.replicate (2 * m + 1) a ++ v ∧
        u.getLast? ≠ some a ∧
        v.head? ≠ some a := Iff.rfl

@[simp] lemma hasAllEvenChains_nil (a : α) : HasAllEvenChains a [] :=
  Language.nil_mem_kstar _

lemma hasAllEvenChains_cons_of_ne {a b : α} (h : b ≠ a) {w : List α}
    (hw : HasAllEvenChains a w) : HasAllEvenChains a (b :: w) := by
  rw [HasAllEvenChains, Language.mem_kstar] at hw ⊢
  rcases hw with ⟨L, rfl, hL⟩
  refine ⟨[b] :: L, rfl, fun y hy => ?_⟩
  rcases List.mem_cons.mp hy with rfl | hyL
  · exact Or.inr ⟨b, h, rfl⟩
  · exact hL y hyL

lemma hasAllEvenChains_cons_cons (a : α) {w : List α}
    (hw : HasAllEvenChains a w) : HasAllEvenChains a (a :: a :: w) := by
  rw [HasAllEvenChains, Language.mem_kstar] at hw ⊢
  rcases hw with ⟨L, rfl, hL⟩
  refine ⟨[a, a] :: L, rfl, fun y hy => ?_⟩
  rcases List.mem_cons.mp hy with rfl | hyL
  · exact Or.inl rfl
  · exact hL y hyL

lemma hasAllEvenChains_append {a : α} {w₁ w₂ : List α}
    (h₁ : HasAllEvenChains a w₁) (h₂ : HasAllEvenChains a w₂) :
    HasAllEvenChains a (w₁ ++ w₂) := by
  rw [HasAllEvenChains, Language.mem_kstar] at h₁ h₂ ⊢
  rcases h₁ with ⟨L₁, rfl, hL₁⟩
  rcases h₂ with ⟨L₂, rfl, hL₂⟩
  refine ⟨L₁ ++ L₂, by simp, fun y hy => ?_⟩
  rcases List.mem_append.mp hy with hy1 | hy2
  · exact hL₁ y hy1
  · exact hL₂ y hy2

lemma hasAllEvenChains_replicate_two_mul (a : α) (m : ℕ) :
    HasAllEvenChains a (List.replicate (2 * m) a) := by
  induction m with
  | zero => exact hasAllEvenChains_nil a
  | succ m ih =>
    have heq : List.replicate (2 * (m + 1)) a = a :: a :: List.replicate (2 * m) a := by
      have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [this, List.replicate_succ, List.replicate_succ]
    rw [heq]
    exact hasAllEvenChains_cons_cons a ih

lemma hasAllEvenChains_of_forall_ne {a : α} {w : List α} (hw : ∀ x ∈ w, x ≠ a) :
    HasAllEvenChains a w := by
  induction w with
  | nil => exact hasAllEvenChains_nil a
  | cons x xs ih =>
    exact hasAllEvenChains_cons_of_ne (hw x List.mem_cons_self)
      (ih fun y hy => hw y (List.mem_cons_of_mem _ hy))

private lemma hasAllEvenChains_step {a : α} {w : List α} (hw : HasAllEvenChains a w) :
    w = [] ∨ (∃ b, b ≠ a ∧ ∃ t, w = b :: t ∧ HasAllEvenChains a t) ∨
      (∃ t, w = a :: a :: t ∧ HasAllEvenChains a t) := by
  rw [HasAllEvenChains, Language.mem_kstar] at hw
  rcases hw with ⟨L, rfl, hL⟩
  cases L with
  | nil => exact Or.inl rfl
  | cons y L' =>
    have hy : y ∈ evenChainStep a := hL y List.mem_cons_self
    have hrest : HasAllEvenChains a L'.flatten :=
      ⟨L', rfl, fun z hz => hL z (List.mem_cons_of_mem _ hz)⟩
    rcases hy with rfl | ⟨b, hb, rfl⟩
    · exact Or.inr (Or.inr ⟨L'.flatten, rfl, hrest⟩)
    · exact Or.inr (Or.inl ⟨b, hb, L'.flatten, rfl, hrest⟩)

private lemma hasAllEvenChains_cons_of_ne_iff {a b : α} (h : b ≠ a) (w : List α) :
    HasAllEvenChains a (b :: w) ↔ HasAllEvenChains a w := by
  constructor
  · intro hw
    rcases hasAllEvenChains_step hw with hnil | ⟨_, _, t, heq, ht⟩ | ⟨_, heq, _⟩
    · exact absurd hnil (List.cons_ne_nil _ _)
    · injection heq with _ htl; subst htl; exact ht
    · injection heq with hba; exact absurd hba h
  · exact hasAllEvenChains_cons_of_ne h

private lemma hasAllEvenChains_cons_cons_iff (a : α) (w : List α) :
    HasAllEvenChains a (a :: a :: w) ↔ HasAllEvenChains a w := by
  constructor
  · intro hw
    rcases hasAllEvenChains_step hw with hnil | ⟨_, hb', _, heq, _⟩ | ⟨_, heq, ht⟩
    · exact absurd hnil (List.cons_ne_nil _ _)
    · injection heq with hba; exact absurd hba.symm hb'
    · injection heq with _ htl
      injection htl with _ htl2
      subst htl2; exact ht
  · exact hasAllEvenChains_cons_cons a

private lemma not_hasAllEvenChains_cons_of_head_ne {a : α} {w : List α}
    (hhead : w.head? ≠ some a) : ¬ HasAllEvenChains a (a :: w) := by
  intro hw
  rcases hasAllEvenChains_step hw with hnil | ⟨_, hb', _, heq, _⟩ | ⟨_, heq, _⟩
  · exact absurd hnil (List.cons_ne_nil _ _)
  · injection heq with hba; exact hb' hba.symm
  · injection heq with _ htl
    subst htl
    exact hhead rfl

/-- Fundamental characterization: `w` fails to have all even `a`-chains if and only if
`w` contains a maximal contiguous `a`-chain of odd length (`HasOddChain a w`). -/
theorem not_hasAllEvenChains_iff_hasOddChain (a : α) (w : List α) :
    ¬ HasAllEvenChains a w ↔ HasOddChain a w := by
  classical
  constructor
  · intro hnot
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | ind len ih =>
      cases w with
      | nil => exact absurd (hasAllEvenChains_nil a) hnot
      | cons x xs =>
        by_cases hxa : x = a
        · rw [hxa] at hnot
          cases xs with
          | nil => exact ⟨[], [], 0, by rw [hxa]; rfl, by simp, by simp⟩
          | cons y ys =>
            by_cases hya : y = a
            · rw [hya] at hnot
              have hnot_ys : ¬ HasAllEvenChains a ys := fun hys =>
                hnot (hasAllEvenChains_cons_cons a hys)
              have hlt : ys.length < len := by
                simp only [List.length_cons] at hn; omega
              rcases ih ys.length hlt ys hnot_ys rfl with ⟨u, v, m, heq, hu, hv⟩
              cases u with
              | nil =>
                refine ⟨[], v, m + 1, ?_, by simp, hv⟩
                simp only [List.nil_append] at heq ⊢
                rw [hxa, hya, heq]
                have hrep : List.replicate (2 * (m + 1) + 1) a =
                    a :: a :: List.replicate (2 * m + 1) a := by
                  have : 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 := by omega
                  rw [this, List.replicate_succ, List.replicate_succ]
                rw [hrep]; rfl
              | cons u0 us =>
                refine ⟨a :: a :: u0 :: us, v, m, ?_, ?_, hv⟩
                · rw [hxa, hya, heq]; rfl
                · simpa [List.getLast?_cons_cons] using hu
            · refine ⟨[], y :: ys, 0, by rw [hxa]; rfl, by simp, ?_⟩
              simp [hya]
        · have hnot_xs : ¬ HasAllEvenChains a xs := fun hxs =>
            hnot (hasAllEvenChains_cons_of_ne hxa hxs)
          have hlt : xs.length < len := by simp [← hn]
          rcases ih xs.length hlt xs hnot_xs rfl with ⟨u, v, m, heq, hu, hv⟩
          refine ⟨x :: u, v, m, by simp [heq], ?_, hv⟩
          cases u with
          | nil => simp [hxa]
          | cons u0 us => simpa [List.getLast?_cons] using hu
  · rintro ⟨u, v, m, rfl, hu, hv⟩ heven
    have hmid : HasAllEvenChains a (List.replicate (2 * m + 1) a ++ v) := by
      clear hv
      induction hlen : u.length using Nat.strong_induction_on generalizing u with
      | ind k ih =>
        cases u with
        | nil => simpa using heven
        | cons x xs =>
          by_cases hxa : x = a
          · rw [hxa] at hu heven
            cases xs with
            | nil => simp at hu
            | cons y ys =>
              by_cases hya : y = a
              · rw [hya] at hu heven
                have heven' : HasAllEvenChains a (ys ++ List.replicate (2 * m + 1) a ++ v) := by
                  have h1 :
                      HasAllEvenChains a (a :: a :: (ys ++ List.replicate (2 * m + 1) a ++ v)) := by
                    simpa [List.cons_append] using heven
                  exact (hasAllEvenChains_cons_cons_iff a _).mp h1
                have hu' : ys.getLast? ≠ some a := by
                  cases ys with
                  | nil => simp
                  | cons z zs => simpa [List.getLast?_cons_cons] using hu
                have hlt : ys.length < k := by
                  simp only [List.length_cons] at hlen; omega
                exact ih ys.length hlt ys hu' heven' rfl
              · have h1 :
                    HasAllEvenChains a (a :: (y :: ys ++ List.replicate (2 * m + 1) a ++ v)) := by
                  simpa [List.cons_append] using heven
                exact absurd h1 (not_hasAllEvenChains_cons_of_head_ne (by simp [hya]))
          · have heven' : HasAllEvenChains a (xs ++ List.replicate (2 * m + 1) a ++ v) := by
              have h1 : HasAllEvenChains a (x :: (xs ++ List.replicate (2 * m + 1) a ++ v)) := by
                simpa [List.cons_append] using heven
              exact (hasAllEvenChains_cons_of_ne_iff hxa _).mp h1
            have hu' : xs.getLast? ≠ some a := by
              cases xs with
              | nil => simp
              | cons z zs => simpa [List.getLast?_cons] using hu
            exact ih xs.length (by simp [← hlen]) xs hu' heven' rfl
    have h1 : HasAllEvenChains a (a :: v) := by
      clear hu heven
      induction m with
      | zero => simpa using hmid
      | succ m ih =>
        have heq : List.replicate (2 * (m + 1) + 1) a ++ v =
            a :: a :: (List.replicate (2 * m + 1) a ++ v) := by
          have : 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 := by omega
          rw [this, List.replicate_succ, List.replicate_succ]
          rfl
        rw [heq] at hmid
        exact ih ((hasAllEvenChains_cons_cons_iff a _).mp hmid)
    exact not_hasAllEvenChains_cons_of_head_ne hv h1

/-- Left concatenation preserves an odd `a`-chain whenever the left word does not end with `a`. -/
lemma HasOddChain.append_left {a : α} {l x : List α} (hx : HasOddChain a x)
    (hl : l.getLast? ≠ some a) : HasOddChain a (l ++ x) := by
  rcases hx with ⟨u, v, m, rfl, hu, hv⟩
  refine ⟨l ++ u, v, m, by simp [List.append_assoc], ?_, hv⟩
  cases u with
  | nil => simpa using hl
  | cons u0 us =>
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u0 us)]
    exact hu

/-- Right concatenation preserves an odd `a`-chain whenever the right word does not start
with `a`. -/
lemma HasOddChain.append_right {a : α} {x r : List α} (hx : HasOddChain a x)
    (hr : r.head? ≠ some a) : HasOddChain a (x ++ r) := by
  rcases hx with ⟨u, v, m, rfl, hu, hv⟩
  refine ⟨u, v ++ r, m, by simp [List.append_assoc], hu, ?_⟩
  cases v with
  | nil => simpa using hr
  | cons v0 vs => simpa using hv

end Chains

/-! ### Section 5 language $L_n$, upper bound, and witness words -/

/-- The Section 5 language $L_n$ over $\Sigma_n = \mathrm{Fin}\ n$:
a word $w$ belongs to $L_n$ iff there exists $i \in \mathrm{Fin}\ n$ such that every maximal
contiguous $i$-chain in $w$ has even length. -/
def lang (n : ℕ) : Language (Fin n) :=
  {w | ∃ i : Fin n, HasAllEvenChains i w}

lemma mem_lang_iff {n : ℕ} {w : List (Fin n)} :
    w ∈ lang n ↔ ∃ i : Fin n, HasAllEvenChains i w := Iff.rfl

/-- Complement characterization of $L_n$: a word $w$ lies outside $L_n$ iff for every symbol
$i \in \mathrm{Fin}\ n$, $w$ contains a maximal contiguous $i$-chain of odd length. -/
theorem mem_compl_lang_iff {n : ℕ} {w : List (Fin n)} :
    w ∈ (lang n)ᶜ ↔ ∀ i : Fin n, HasOddChain i w := by
  change w ∉ lang n ↔ _
  simp only [mem_lang_iff, not_exists, not_hasAllEvenChains_iff_hasOddChain]

/-- Finite union of a list of regular expressions. -/
def reSum {α : Type*} : List (RegularExpression α) → RegularExpression α
  | [] => 0
  | [R] => R
  | R :: Rs => R + reSum Rs

lemma matches'_reSum {α : Type*} :
    ∀ (Rs : List (RegularExpression α)) (w : List α),
      w ∈ (reSum Rs).matches' ↔ ∃ R ∈ Rs, w ∈ R.matches'
  | [], w => by simp [reSum]
  | [R], w => by simp [reSum]
  | R :: R' :: Rs, w => by
    change w ∈ R.matches' + (reSum (R' :: Rs)).matches' ↔ _
    rw [Language.mem_add, matches'_reSum (R' :: Rs) w]
    simp

lemma starCount_reSum {α : Type*} :
    ∀ Rs : List (RegularExpression α),
      reStarCount (reSum Rs) = (Rs.map reStarCount).sum
  | [] => rfl
  | [R] => by simp [reSum]
  | R :: R' :: Rs => by
    change reStarCount R + reStarCount (reSum (R' :: Rs)) = _
    rw [starCount_reSum (R' :: Rs)]
    simp

/-- The star-free single-step expression for symbol `i`:
`(a_0 ∪ ... ∪ a_{i-1} ∪ a_i^2 ∪ a_{i+1} ∪ ... ∪ a_{n-1})`. -/
def stepRE (n : ℕ) (i : Fin n) : RegularExpression (Fin n) :=
  reSum ((List.finRange n).map fun j => if j = i then .char i * .char i else .char j)

lemma matches'_stepRE (n : ℕ) (i : Fin n) :
    (stepRE n i).matches' = evenChainStep i := by
  ext w
  rw [stepRE, matches'_reSum, evenChainStep]
  constructor
  · rintro ⟨R, hR, hw⟩
    rcases List.mem_map.mp hR with ⟨j, _, rfl⟩
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, RegularExpression.matches'_mul, RegularExpression.matches'_char,
        Language.mem_mul] at hw
      rcases hw with ⟨u, hu, v, hv, rfl⟩
      change u = [j] at hu
      change v = [j] at hv
      subst hu hv
      exact Or.inl rfl
    · simp only [hji, ↓reduceIte, RegularExpression.matches'_char] at hw
      change w = [j] at hw
      exact Or.inr ⟨j, hji, hw⟩
  · rintro (rfl | ⟨b, hb, rfl⟩)
    · refine ⟨.char i * .char i, List.mem_map.mpr ⟨i, List.mem_finRange i, by simp⟩, ?_⟩
      rw [RegularExpression.matches'_mul, Language.mem_mul]
      exact ⟨[i], rfl, [i], rfl, rfl⟩
    · refine ⟨.char b, List.mem_map.mpr ⟨b, List.mem_finRange b, by simp [hb]⟩, rfl⟩

private lemma list_sum_eq_zero_of_forall {L : List ℕ} (h : ∀ x ∈ L, x = 0) : L.sum = 0 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.sum_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private lemma list_sum_replicate_one (n : ℕ) : (List.replicate n (1 : ℕ)).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, Nat.add_comm]

lemma starCount_stepRE (n : ℕ) (i : Fin n) : reStarCount (stepRE n i) = 0 := by
  rw [stepRE, starCount_reSum]
  apply list_sum_eq_zero_of_forall
  intro x hx
  rcases List.mem_map.mp hx with ⟨R, hR, rfl⟩
  rcases List.mem_map.mp hR with ⟨j, _, rfl⟩
  split_ifs <;> rfl

/-- The regular expression $\bigcup_{i \in \mathrm{Fin}\ n} (\mathrm{stepRE}\ n\ i)^*$ of
Section 5 defining $L_n$ with exactly $n$ stars (and star height at most $1$). -/
def reOfLang (n : ℕ) : RegularExpression (Fin n) :=
  reSum ((List.finRange n).map fun i => (stepRE n i).star)

/-- `reOfLang n` defines the language `lang n` ($L_n$). -/
theorem matches'_reOfLang (n : ℕ) : (reOfLang n).matches' = lang n := by
  ext w
  rw [reOfLang, matches'_reSum, mem_lang_iff]
  constructor
  · rintro ⟨R, hR, hw⟩
    rcases List.mem_map.mp hR with ⟨i, _, rfl⟩
    refine ⟨i, ?_⟩
    rw [RegularExpression.matches'_star, matches'_stepRE] at hw
    exact hw
  · rintro ⟨i, hi⟩
    refine ⟨(stepRE n i).star, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
    rw [RegularExpression.matches'_star, matches'_stepRE]
    exact hi

/-- `reOfLang n` uses exactly `n` stars (giving the upper bound in the star-count hierarchy). -/
theorem starCount_reOfLang (n : ℕ) : reStarCount (reOfLang n) = n := by
  rw [reOfLang, starCount_reSum, List.map_map]
  have hmap : ((List.finRange n).map (reStarCount ∘ fun i => (stepRE n i).star)) =
      List.replicate n 1 := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp [starCount_stepRE]
  rw [hmap, list_sum_replicate_one]

/-- The block length of symbol `j` in witness word $\ell_i$: `2 * k` when `j = i`, and `2 * k + 1`
when `j ≠ i`. -/
def blockLen {n : ℕ} (k : ℕ) (i j : Fin n) : ℕ :=
  if j = i then 2 * k else 2 * k + 1

lemma blockLen_def {n : ℕ} (k : ℕ) (i j : Fin n) :
    blockLen k i j = if j = i then 2 * k else 2 * k + 1 := rfl

@[simp, grind =] lemma blockLen_self {n : ℕ} (k : ℕ) (i : Fin n) :
    blockLen k i i = 2 * k := by simp [blockLen]

lemma blockLen_of_ne {n : ℕ} (k : ℕ) {i j : Fin n} (h : j ≠ i) :
    blockLen k i j = 2 * k + 1 := by simp [blockLen, h]

/-- The witness word $\ell_i = a_0^{2k+1} \cdots a_i^{2k} \cdots a_{n-1}^{2k+1}$ from Section 5
(with `Fin n` indices ordered from `0` to `n - 1`). -/
def witnessWord (n k : ℕ) (i : Fin n) : List (Fin n) :=
  ((List.finRange n).map fun j => List.replicate (blockLen k i j) j).flatten

/-- The finite witness language $L_{n, k} = \{\ell_i \mid i \in \mathrm{Fin}\ n\}$. -/
def witnessLang (n k : ℕ) : Language (Fin n) :=
  {w | ∃ i : Fin n, w = witnessWord n k i}

/-- Decomposition of `witnessWord n k i` around any symbol `j : Fin n`. -/
theorem witnessWord_decomp (n k : ℕ) (i j : Fin n) :
    ∃ p q : List (Fin n),
      witnessWord n k i = p ++ List.replicate (blockLen k i j) j ++ q ∧
      (∀ x ∈ p, x < j) ∧
      (∀ x ∈ q, j < x) := by
  set f : Fin n → List (Fin n) := fun r => List.replicate (blockLen k i r) r
  have hrange : List.finRange n =
      (List.finRange n).take j.val ++ [j] ++ (List.finRange n).drop (j.val + 1) := by
    have hlt : j.val < (List.finRange n).length := by simp
    have hget : (List.finRange n)[j.val] = j := by simp
    conv_lhs => rw [← List.take_append_drop j.val (List.finRange n)]
    rw [List.drop_eq_getElem_cons hlt, hget]
    simp [List.append_assoc]
  refine ⟨((List.finRange n).take j.val |>.map f).flatten,
    ((List.finRange n).drop (j.val + 1) |>.map f).flatten, ?_, ?_, ?_⟩
  · unfold witnessWord
    conv_lhs => rw [hrange]
    simp [f, List.map_append, List.flatten_append, List.append_assoc]
  · intro x hx
    rw [List.mem_flatten] at hx
    rcases hx with ⟨blk, hblk, hxblk⟩
    rcases List.mem_map.mp hblk with ⟨r, hr, rfl⟩
    have hxr : x = r := List.eq_of_mem_replicate hxblk
    subst hxr
    rcases List.mem_iff_getElem.mp hr with ⟨idx, hidx, hr_eq⟩
    have hidx_lt : idx < j.val := by
      simp only [List.length_take, List.length_finRange] at hidx
      omega
    have hget_eq : ((List.finRange n).take j.val)[idx]'hidx = ⟨idx, by omega⟩ := by
      rw [List.getElem_take, List.getElem_finRange]; rfl
    rw [← hr_eq, hget_eq]
    exact Fin.mk_lt_mk.mpr hidx_lt
  · intro x hx
    rw [List.mem_flatten] at hx
    rcases hx with ⟨blk, hblk, hxblk⟩
    rcases List.mem_map.mp hblk with ⟨r, hr, rfl⟩
    have hxr : x = r := List.eq_of_mem_replicate hxblk
    subst hxr
    rcases List.mem_iff_getElem.mp hr with ⟨idx, hidx, hr_eq⟩
    have hidx_lt : j.val + 1 + idx < n := by
      simp only [List.length_drop, List.length_finRange] at hidx
      omega
    have hget_eq : ((List.finRange n).drop (j.val + 1))[idx]'hidx =
        ⟨j.val + 1 + idx, hidx_lt⟩ := by
      rw [List.getElem_drop, List.getElem_finRange]; rfl
    rw [← hr_eq, hget_eq]
    exact Fin.mk_lt_mk.mpr (by omega)

/-- Every witness word $\ell_i$ belongs to $L_n$: its $i$-chain has even length $2k$, and all
other symbols differ from $i$. -/
theorem witnessWord_mem_lang (n k : ℕ) (i : Fin n) : witnessWord n k i ∈ lang n := by
  refine ⟨i, ?_⟩
  rcases witnessWord_decomp n k i i with ⟨p, q, heq, hp, hq⟩
  rw [heq, blockLen, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  exact hasAllEvenChains_append
    (hasAllEvenChains_append
      (hasAllEvenChains_of_forall_ne fun x hx => ne_of_lt (hp x hx))
      (hasAllEvenChains_replicate_two_mul i k))
    (hasAllEvenChains_of_forall_ne fun x hx => ne_of_gt (hq x hx))

theorem witnessLang_le_lang (n k : ℕ) : witnessLang n k ≤ lang n := by
  rintro w ⟨i, rfl⟩
  exact witnessWord_mem_lang n k i

/-- Every witness word $\ell_i$ is weakly increasing in its symbols. -/
theorem witnessWord_pairwise_le (n k : ℕ) (i : Fin n) :
    (witnessWord n k i).Pairwise (· ≤ ·) := by
  unfold witnessWord
  have hfin : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp [Fin.mk_lt_mk, hab]
  have hgen : ∀ L : List (Fin n), L.Pairwise (· < ·) →
      (L.map fun j => List.replicate (blockLen k i j) j).flatten.Pairwise (· ≤ ·) := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
      rw [List.pairwise_cons] at hL
      simp only [List.map_cons, List.flatten_cons]
      rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hL.2, ?_⟩
      intro x hx y hy
      have hxa : x = a := List.eq_of_mem_replicate hx
      subst hxa
      rw [List.mem_flatten] at hy
      rcases hy with ⟨blk, hblk, hyblk⟩
      rcases List.mem_map.mp hblk with ⟨b, hb, rfl⟩
      have hyb : y = b := List.eq_of_mem_replicate hyblk
      rw [hyb]
      exact le_of_lt (hL.1 b hb)
  exact hgen _ hfin

theorem pairwise_le_of_factor {α : Type*} [Preorder α] {u w v : List α}
    (h : (u ++ w ++ v).Pairwise (· ≤ ·)) : w.Pairwise (· ≤ ·) := by
  rw [List.pairwise_append] at h
  exact (List.pairwise_append.mp h.1).2.1

/-- In a `Pairwise (· ≤ ·)` list `x`, all occurrences of a symbol `p` form a single contiguous
block: `x = pref ++ List.replicate (x.count p) p ++ suff` with `pref < p < suff`. -/
theorem factor_block_decomp {n : ℕ} {x : List (Fin n)} (hx : x.Pairwise (· ≤ ·)) (p : Fin n) :
    ∃ pref suff : List (Fin n),
      x = pref ++ List.replicate (x.count p) p ++ suff ∧
      (∀ y ∈ pref, y < p) ∧
      (∀ y ∈ suff, p < y) := by
  induction x with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a as ih =>
    rw [List.pairwise_cons] at hx
    rcases ih hx.2 with ⟨pref, suff, heq, hpref, hsuff⟩
    rcases lt_trichotomy a p with hlt | rfl | hgt
    · refine ⟨a :: pref, suff, ?_, ?_, hsuff⟩
      · have hne : a ≠ p := ne_of_lt hlt
        rw [List.count_cons_of_ne hne, List.cons_append, List.cons_append, ← heq]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hlt
        · exact hpref y hy'
    · have hpref_nil : pref = [] := by
        cases pref with
        | nil => rfl
        | cons z zs =>
          have hz_lt : z < a := hpref z List.mem_cons_self
          have hz_mem : z ∈ as := by rw [heq]; simp
          exact absurd (lt_of_le_of_lt (hx.1 z hz_mem) hz_lt) (lt_irrefl a)
      subst hpref_nil
      refine ⟨[], suff, ?_, by simp, hsuff⟩
      rw [List.count_cons_self, List.nil_append, List.replicate_succ, List.cons_append]
      congr 1
    · have hpref_nil : pref = [] := by
        cases pref with
        | nil => rfl
        | cons z zs =>
          have hz_lt : z < p := hpref z List.mem_cons_self
          have hz_mem : z ∈ as := by rw [heq]; simp
          exact absurd (lt_trans hz_lt hgt) (not_lt_of_ge (hx.1 z hz_mem))
      have hcnt0 : as.count p = 0 := List.count_eq_zero.mpr fun hp =>
        not_lt_of_ge (hx.1 p hp) hgt
      subst hpref_nil
      refine ⟨[], a :: suff, ?_, by simp, ?_⟩
      · have hne : a ≠ p := ne_of_gt hgt
        rw [List.count_cons_of_ne hne, hcnt0]
        rw [hcnt0] at heq
        simp only [List.replicate_zero, List.nil_append] at heq ⊢
        rw [heq]
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hgt
        · exact hsuff y hy'

/-- In a `Pairwise (· ≤ ·)` list `x`, `HasOddChain p x` holds iff `x.count p` is odd. -/
theorem hasOddChain_iff_odd_count {n : ℕ} {x : List (Fin n)} (hx : x.Pairwise (· ≤ ·))
    (p : Fin n) : HasOddChain p x ↔ Odd (x.count p) := by
  rcases factor_block_decomp hx p with ⟨pref, suff, heq, hpref, hsuff⟩
  have hpref_last : pref.getLast? ≠ some p := fun h =>
    lt_irrefl p (hpref p (List.mem_of_getLast? h))
  have hsuff_head : suff.head? ≠ some p := fun h =>
    lt_irrefl p (hsuff p (List.mem_of_head? h))
  constructor
  · intro hodd
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    rcases hnot with ⟨m, hm⟩
    have heven : HasAllEvenChains p x := by
      rw [heq, hm, ← two_mul]
      exact hasAllEvenChains_append
        (hasAllEvenChains_append
          (hasAllEvenChains_of_forall_ne fun y hy => ne_of_lt (hpref y hy))
          (hasAllEvenChains_replicate_two_mul p m))
        (hasAllEvenChains_of_forall_ne fun y hy => ne_of_gt (hsuff y hy))
    exact (not_hasAllEvenChains_iff_hasOddChain p x).mpr hodd heven
  · rintro ⟨m, hm⟩
    exact ⟨pref, suff, m, by rw [heq, hm], hpref_last, hsuff_head⟩

/-- Exact count of symbol `p` in `witnessWord n k i` equals `blockLen k i p`. -/
theorem count_witnessWord (n k : ℕ) (i p : Fin n) :
    (witnessWord n k i).count p = blockLen k i p := by
  rcases witnessWord_decomp n k i p with ⟨pref, suff, heq, hpref, hsuff⟩
  rw [heq, List.count_append, List.count_append, List.count_replicate_self]
  have hc1 : pref.count p = 0 := List.count_eq_zero.mpr fun hp => lt_irrefl p (hpref p hp)
  have hc2 : suff.count p = 0 := List.count_eq_zero.mpr fun hp => lt_irrefl p (hsuff p hp)
  omega

theorem head_le_of_pairwise {n : ℕ} {x : List (Fin n)} (hx : x.Pairwise (· ≤ ·))
    {a b : Fin n} (hhead : x.head? = some a) (hb : b ∈ x) : a ≤ b := by
  cases x with
  | nil => simp at hhead
  | cons c cs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rw [List.pairwise_cons] at hx
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact le_rfl
    · exact hx.1 b hb'

theorem le_getLast_of_pairwise {n : ℕ} {x : List (Fin n)} (hx : x.Pairwise (· ≤ ·))
    {a b : Fin n} (hlast : x.getLast? = some b) (ha : a ∈ x) : a ≤ b := by
  induction x with
  | nil => simp at hlast
  | cons c cs ih =>
    rw [List.pairwise_cons] at hx
    cases cs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp only [List.mem_singleton] at ha
      subst ha; exact le_rfl
    | cons d ds =>
      rw [List.getLast?_cons_cons] at hlast
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hx.1 b (List.mem_of_getLast? hlast)
      · exact ih hx.2 hlast ha'

theorem pairwise_const_or_head_lt_last {n : ℕ} {w : List (Fin n)}
    (hw : w.Pairwise (· ≤ ·)) {f l : Fin n} (hf : w.head? = some f) (hl : w.getLast? = some l) :
    (w = List.replicate w.length f) ∨ f < l := by
  have hfle : f ≤ l := head_le_of_pairwise hw hf (List.mem_of_getLast? hl)
  rcases eq_or_lt_of_le hfle with rfl | hlt
  · left
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, fun x hx => ?_⟩
    exact le_antisymm (le_getLast_of_pairwise hw hl hx) (head_le_of_pairwise hw hf hx)
  · exact Or.inr hlt

theorem hasOddChain_append_left_of_ne_head {n : ℕ} {l x : List (Fin n)}
    (hx : x.Pairwise (· ≤ ·)) {p : Fin n} (hodd : Odd (x.count p)) (hhead : x.head? ≠ some p) :
    HasOddChain p (l ++ x) := by
  rcases factor_block_decomp hx p with ⟨pref, suff, heq, hpref, hsuff⟩
  rcases hodd with ⟨m, hm⟩
  have hpref_ne : pref ≠ [] := by
    intro hnil
    subst hnil
    rw [heq, hm, List.nil_append, List.replicate_succ, List.cons_append, List.head?_cons] at hhead
    exact hhead rfl
  have hpref_last : pref.getLast? ≠ some p := fun h =>
    lt_irrefl p (hpref p (List.mem_of_getLast? h))
  have hsuff_head : suff.head? ≠ some p := fun h =>
    lt_irrefl p (hsuff p (List.mem_of_head? h))
  refine ⟨l ++ pref, suff, m, by rw [heq, hm]; simp [List.append_assoc], ?_, hsuff_head⟩
  rw [List.getLast?_append_of_ne_nil _ hpref_ne]
  exact hpref_last

theorem hasOddChain_append_right_of_ne_last {n : ℕ} {x r : List (Fin n)}
    (hx : x.Pairwise (· ≤ ·)) {p : Fin n} (hodd : Odd (x.count p)) (hlast : x.getLast? ≠ some p) :
    HasOddChain p (x ++ r) := by
  rcases factor_block_decomp hx p with ⟨pref, suff, heq, hpref, hsuff⟩
  rcases hodd with ⟨m, hm⟩
  have hsuff_ne : suff ≠ [] := by
    intro hnil
    subst hnil
    rw [heq, hm, List.append_nil, List.getLast?_append_of_ne_nil _ (by simp)] at hlast
    simp only [List.getLast?_replicate, Nat.add_eq_zero_iff, Nat.mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, one_ne_zero, and_false, ↓reduceIte] at hlast
    exact hlast rfl
  have hpref_last : pref.getLast? ≠ some p := fun h =>
    lt_irrefl p (hpref p (List.mem_of_getLast? h))
  have hsuff_head : suff.head? ≠ some p := fun h =>
    lt_irrefl p (hsuff p (List.mem_of_head? h))
  refine ⟨pref, suff ++ r, m, by rw [heq, hm]; simp [List.append_assoc], hpref_last, ?_⟩
  cases suff with
  | nil => exact absurd rfl hsuff_ne
  | cons s0 ss => simpa using hsuff_head

end StarHierarchy

end Papers.arxiv_2109_08324
