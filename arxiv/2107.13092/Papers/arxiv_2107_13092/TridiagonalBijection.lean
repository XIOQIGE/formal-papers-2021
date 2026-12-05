module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "On
   Invariance Properties of Entries of Matrix Powers", arXiv:2107.13092 (v1),
   https://arxiv.org/abs/2107.13092. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.List.Chain

import Mathlib.Tactic.Ring

/-!
# Bijective Proof of the Larcombe–Fennessey Theorem on Tridiagonal Matrix Powers

This module formalizes the combinatorial weight-enumerator proof of the Larcombe–Fennessey
tridiagonal matrix power invariance identity from Ekhad and Zeilberger (`arXiv:2107.13092v1`) in
standard Lean axioms over arbitrary commutative semirings `R`:

1. **Word weight-enumerators and continuous tridiagonal words**: `wordWeight` assigns to each word
   `w : List (Fin n)` the product of transition entries `A w_r w_{r+1}`, satisfying multiplicative
   concatenation (`wordWeight_append`) and enumerating all `(i, j)` entries of `A ^ m` over
   `(m + 1)`-letter words (`pow_apply_eq_sum_endpointWords`). For tridiagonal matrices
   (`Matrix.IsTridiagonal`), words with non-adjacent steps have weight zero, reducing the sum to
   continuous legal words `legalWords` (`pow_apply_eq_sum_legalWords`), with the `Fin 5` legal and
   illegal word examples verified (`exampleLegalWord_isContinuousWord`,
   `exampleIllegalWord_not_isContinuousWord`).
2. **Prefix word families and discrete crossing indices**: `leftPrefixWords`
   ($i\,\mathcal{W}_m(i', i)$) and `rightPrefixWords` ($i'\,\mathcal{W}_m(i, i')$) enumerate the
   two sides of the Larcombe–Fennessey identity (`sum_wordWeight_leftPrefixWords`,
   `sum_wordWeight_rightPrefixWords`). Discrete continuity yields the smallest `i' → i` step index
   `firstDownIdx` and largest `i → i'` step index `lastUpIdx`, together with strict lower-bound
   invariants on the prefix and suffix segments.
3. **Weight-preserving bijection and explicit three-regime formulas**: `larcombeMapT` ($T_i$) and
   `larcombeMapU` ($U_i$) form the finite equivalence `larcombeWordEquiv` preserving `wordWeight`
   for every matrix `A` (`wordWeight_larcombeWordEquiv`), and satisfy all eight explicit subword
   decompositions (`larcombeMapT_case_one_eq_one`, `larcombeMapT_case_one_of_two_le`,
   `larcombeMapT_case_two`, `larcombeMapT_case_three`, `larcombeMapU_case_one_eq_one`,
   `larcombeMapU_case_one_of_two_le`, `larcombeMapU_case_two`, `larcombeMapU_case_three`).
4. **Larcombe–Fennessey tridiagonal theorem, specializations, and sharpness**: reindexing the
   weight sum along `larcombeWordEquiv` proves `larcombe_fennessey_tridiagonal_invariance_of_one_le`
   and `larcombe_fennessey_tridiagonal_invariance`, specialized to `Matrix.tridiagonalMatrix` and
   generic multivariate polynomial tridiagonal matrices (`genericTridiagMatrix`), complemented by
   a concrete `4 × 4` asymmetric integer witness (`asymmetricTridiagWitness_nonvacuity`) and a
   `3 × 3` non-tridiagonal sharpness counterexample (`exists_not_isTridiagonal_larcombe_ne`).

## Main declarations

* `Papers.arxiv_2107_13092.wordWeight`, `Papers.arxiv_2107_13092.IsTridiagStep`,
  `Papers.arxiv_2107_13092.IsContinuousWord`
* `Papers.arxiv_2107_13092.wordsOfLength`, `Papers.arxiv_2107_13092.endpointWords`,
  `Papers.arxiv_2107_13092.legalWords`, `Papers.arxiv_2107_13092.leftPrefixWords`,
  `Papers.arxiv_2107_13092.rightPrefixWords`
* `Papers.arxiv_2107_13092.pow_apply_eq_sum_endpointWords`,
  `Papers.arxiv_2107_13092.pow_apply_eq_sum_legalWords`,
  `Papers.arxiv_2107_13092.sum_wordWeight_leftPrefixWords`,
  `Papers.arxiv_2107_13092.sum_wordWeight_rightPrefixWords`
* `Papers.arxiv_2107_13092.firstDownIdx`, `Papers.arxiv_2107_13092.lastUpIdx`,
  `Papers.arxiv_2107_13092.larcombeMapT`, `Papers.arxiv_2107_13092.larcombeMapU`,
  `Papers.arxiv_2107_13092.larcombeWordEquiv`,
  `Papers.arxiv_2107_13092.wordWeight_larcombeWordEquiv`
* `Papers.arxiv_2107_13092.larcombe_fennessey_tridiagonal_invariance_of_one_le`,
  `Papers.arxiv_2107_13092.larcombe_fennessey_tridiagonal_invariance`,
  `Papers.arxiv_2107_13092.larcombe_fennessey_tridiagonalMatrix`,
  `Papers.arxiv_2107_13092.larcombe_fennessey_genericTridiagMatrix`
* `Papers.arxiv_2107_13092.asymmetricTridiagWitness_nonvacuity`,
  `Papers.arxiv_2107_13092.exists_not_isTridiagonal_larcombe_ne`

## Source correspondence

* `main.tex` (`arXiv:2107.13092v1`), Section "A bijective proof of
  the Larcombe-Fennessey theorem about Tridiagonal matrices" (lines 127–260):
  - Lines 132–136 (Larcombe–Fennessey theorem, Eq. (2)) ->
    `larcombe_fennessey_tridiagonal_invariance_of_one_le`,
    `larcombe_fennessey_tridiagonal_invariance`, `larcombe_fennessey_tridiagonalMatrix`,
    `larcombe_fennessey_genericTridiagMatrix`
  - Lines 139–144 (word weight-enumerator of $A^m$) -> `wordWeight`, `wordWeight_append`,
    `wordsOfLength`, `endpointWords`, `pow_apply_eq_sum_endpointWords`
  - Lines 145–158 (continuous tridiagonal words, `n = 5` examples, $\mathcal{W}_m(i, j)$) ->
    `IsTridiagStep`, `IsContinuousWord`, `exampleLegalWord_isContinuousWord`,
    `exampleIllegalWord_not_isContinuousWord`, `legalWords`, `pow_apply_eq_sum_legalWords`
  - Lines 159–166 (prefix word sets $i\,\mathcal{W}_m(i', i)$ and $i'\,\mathcal{W}_m(i, i')$) ->
    `adjSucc`, `leftPrefixWords`, `sum_wordWeight_leftPrefixWords`, `rightPrefixWords`,
    `sum_wordWeight_rightPrefixWords`
  - Lines 167–216 (crossing index $k$ and forward bijection $T_i$, Cases I–III) ->
    `firstDownIdx`, `larcombeMapT`, `larcombeMapT_case_one_eq_one`,
    `larcombeMapT_case_one_of_two_le`, `larcombeMapT_case_two`, `larcombeMapT_case_three`
  - Lines 218–260 (largest up-step index and inverse bijection $U_i$, Cases I–III) ->
    `lastUpIdx`, `larcombeMapU`, `larcombeMapU_case_one_eq_one`,
    `larcombeMapU_case_one_of_two_le`, `larcombeMapU_case_two`, `larcombeMapU_case_three`,
    `larcombeWordEquiv`, `wordWeight_larcombeWordEquiv`

## Formalization Notes

Two minor exposition typos appear in the case descriptions of `T_i` and `U_i` in
`arXiv:2107.13092v1` (neither affects the main theorem or the bijection itself):
* Line 225 (`U_i`, Case I `k = m + 1`): the 3-letter boundary case `w = i' i i'` occurs at `m = 1`
  (where `(m + 2)`-letter words have length `3`), rather than `m = 2` (where members of
  $i'\,\mathcal{W}_2(i, i')$ have length `4`); see
  `erratum_larcombeMapU_case_one_m_two_ne_three_letter` and repaired `larcombeMapU_case_one_eq_one`.
* Lines 211 and 255 (`T_i` and `U_i`, Case III `2 < k < m + 1`): in `w = i i' u i' i v i` and
  `z = i' i v i i' u i'`, five explicit letters are separated out of an `(m + 2)`-letter word, so
  `u.length + v.length = m - 3` rather than `m - 2`; see `erratum_case_three_subword_length_sum`
  and repaired `larcombeMapT_case_three` and `larcombeMapU_case_three`.
-/

@[expose] public section

namespace Papers.arxiv_2107_13092

open Finset

/-! ### 1. Word weights and multiplicative concatenation -/

section WordWeight

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- Transition weight of a finite word `w : List (Fin n)` with respect to an `n × n` matrix `A`,
equal to `1` on empty or singleton words and `∏_{r=0}^{len-2} A w_r w_{r+1}` on longer words. -/
def wordWeight (A : Matrix (Fin n) (Fin n) R) : List (Fin n) → R
  | [] => 1
  | [_] => 1
  | x :: y :: rest => A x y * wordWeight A (y :: rest)

/-- Pattern-matching characterization of `wordWeight`. -/
theorem wordWeight_def (A : Matrix (Fin n) (Fin n) R) (w : List (Fin n)) :
    wordWeight A w = match w with
      | [] => 1
      | [_] => 1
      | x :: y :: rest => A x y * wordWeight A (y :: rest) := by
  cases w with
  | nil => rfl
  | cons _ t => cases t <;> rfl

@[simp, grind =]
theorem wordWeight_nil (A : Matrix (Fin n) (Fin n) R) : wordWeight A [] = 1 := rfl

@[simp, grind =]
theorem wordWeight_singleton (A : Matrix (Fin n) (Fin n) R) (x : Fin n) :
    wordWeight A [x] = 1 := rfl

@[simp, grind =]
theorem wordWeight_cons_cons (A : Matrix (Fin n) (Fin n) R) (x y : Fin n) (rest : List (Fin n)) :
    wordWeight A (x :: y :: rest) = A x y * wordWeight A (y :: rest) := rfl

/-- Transition weight of a two-letter word `[x, y]`. -/
theorem wordWeight_pair (A : Matrix (Fin n) (Fin n) R) (x y : Fin n) :
    wordWeight A [x, y] = A x y :=
  mul_one (A x y)

/-- Concatenating two nonempty words `L₁` and `L₂` multiplies their weights together with the
bridge transition entry `A (L₁.getLast h₁) (L₂.head h₂)`. -/
theorem wordWeight_append (A : Matrix (Fin n) (Fin n) R) {L₁ L₂ : List (Fin n)}
    (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    wordWeight A (L₁ ++ L₂) =
      wordWeight A L₁ * A (L₁.getLast h₁) (L₂.head h₂) * wordWeight A L₂ := by
  induction L₁ with
  | nil => contradiction
  | cons x t ih =>
    cases t with
    | nil =>
      cases L₂ with
      | nil => contradiction
      | cons y rest => simp
    | cons x' rest₁ =>
      have ht : x' :: rest₁ ≠ [] := List.cons_ne_nil x' rest₁
      change A x x' * wordWeight A ((x' :: rest₁) ++ L₂) = _
      rw [ih ht, wordWeight_cons_cons, List.getLast_cons ht]
      ring

end WordWeight

/-! ### 2. Continuous tridiagonal words and concrete alphabet examples -/

section ContinuousWords

/-- Adjacency relation on `Fin n` allowing steps of size at most `1` (`|x - y| ≤ 1`). -/
def IsTridiagStep {n : ℕ} (x y : Fin n) : Prop :=
  (x : ℕ) ≤ (y : ℕ) + 1 ∧ (y : ℕ) ≤ (x : ℕ) + 1

/-- Definitional equation for `IsTridiagStep`. -/
theorem isTridiagStep_def {n : ℕ} (x y : Fin n) :
    IsTridiagStep x y ↔ (x : ℕ) ≤ (y : ℕ) + 1 ∧ (y : ℕ) ≤ (x : ℕ) + 1 := Iff.rfl

@[simp, grind =]
theorem isTridiagStep_iff {n : ℕ} {x y : Fin n} :
    IsTridiagStep x y ↔ (x : ℕ) ≤ (y : ℕ) + 1 ∧ (y : ℕ) ≤ (x : ℕ) + 1 := Iff.rfl

/-- Decidability of `IsTridiagStep`. -/
instance instDecidableRelIsTridiagStep {n : ℕ} : DecidableRel (@IsTridiagStep n) :=
  fun x y ↦ inferInstanceAs (Decidable ((x : ℕ) ≤ (y : ℕ) + 1 ∧ (y : ℕ) ≤ (x : ℕ) + 1))

/-- Reflexivity of `IsTridiagStep`. -/
theorem isTridiagStep_refl {n : ℕ} (x : Fin n) : IsTridiagStep x x := by
  simp [IsTridiagStep]

/-- Symmetry of `IsTridiagStep`. -/
theorem IsTridiagStep.symm {n : ℕ} {x y : Fin n} (h : IsTridiagStep x y) : IsTridiagStep y x :=
  ⟨h.2, h.1⟩

/-- If `A` is tridiagonal and `(x, y)` is not a tridiagonal step, then `A x y = 0`. -/
theorem apply_eq_zero_of_not_isTridiagStep {R : Type*} [Zero R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) {x y : Fin n}
    (hxy : ¬ IsTridiagStep x y) : A x y = 0 := by
  apply Matrix.isTridiagonal_iff.mp hA
  rw [isTridiagStep_iff] at hxy
  omega

/-- A word over `Fin n` is continuous (legal for a tridiagonal matrix) if consecutive letters
differ by at most `1`. -/
def IsContinuousWord {n : ℕ} (w : List (Fin n)) : Prop :=
  w.IsChain IsTridiagStep

/-- Definitional equation for `IsContinuousWord`. -/
theorem isContinuousWord_def {n : ℕ} (w : List (Fin n)) :
    IsContinuousWord w ↔ w.IsChain IsTridiagStep := Iff.rfl

theorem isContinuousWord_iff {n : ℕ} {w : List (Fin n)} :
    IsContinuousWord w ↔ w.IsChain IsTridiagStep := Iff.rfl

/-- Decidability of `IsContinuousWord`. -/
instance instDecidablePredIsContinuousWord {n : ℕ} : DecidablePred (@IsContinuousWord n) :=
  fun w ↦ inferInstanceAs (Decidable (w.IsChain IsTridiagStep))

@[simp]
theorem isContinuousWord_nil {n : ℕ} : IsContinuousWord ([] : List (Fin n)) :=
  List.isChain_nil

@[simp]
theorem isContinuousWord_singleton {n : ℕ} (x : Fin n) : IsContinuousWord [x] :=
  List.isChain_singleton x

@[simp]
theorem isContinuousWord_cons_cons {n : ℕ} {x y : Fin n} {rest : List (Fin n)} :
    IsContinuousWord (x :: y :: rest) ↔ IsTridiagStep x y ∧ IsContinuousWord (y :: rest) :=
  List.isChain_cons_cons

/-- Append characterization of `IsContinuousWord`. -/
@[simp]
theorem isContinuousWord_append {n : ℕ} {w₁ w₂ : List (Fin n)} :
    IsContinuousWord (w₁ ++ w₂) ↔
      IsContinuousWord w₁ ∧ IsContinuousWord w₂ ∧
        ∀ x ∈ w₁.getLast?, ∀ y ∈ w₂.head?, IsTridiagStep x y :=
  List.isChain_append

/-- Nonempty append characterization of `IsContinuousWord`. -/
theorem isContinuousWord_append_of_ne_nil {n : ℕ} {w₁ w₂ : List (Fin n)}
    (h₁ : w₁ ≠ []) (h₂ : w₂ ≠ []) :
    IsContinuousWord (w₁ ++ w₂) ↔
      IsContinuousWord w₁ ∧ IsContinuousWord w₂ ∧
        IsTridiagStep (w₁.getLast h₁) (w₂.head h₂) := by
  rw [isContinuousWord_append, List.getLast?_eq_some_getLast h₁, List.head?_eq_some_head h₂]
  simp

/-- Any word containing a non-tridiagonal transition has weight `0` for a tridiagonal matrix. -/
theorem wordWeight_eq_zero_of_not_isContinuousWord {R : Type*} [CommSemiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) {w : List (Fin n)}
    (hw : ¬ IsContinuousWord w) : wordWeight A w = 0 := by
  induction w with
  | nil => exact absurd isContinuousWord_nil hw
  | cons x t ih =>
    cases t with
    | nil => exact absurd (isContinuousWord_singleton x) hw
    | cons y rest =>
      rw [isContinuousWord_cons_cons] at hw
      by_cases hxy : IsTridiagStep x y
      · rw [wordWeight_cons_cons, ih (fun hr ↦ hw ⟨hxy, hr⟩), mul_zero]
      · rw [wordWeight_cons_cons, apply_eq_zero_of_not_isTridiagStep hA hxy, zero_mul]

/-- Zero-indexed `Fin 5` representation of the 28-letter legal word
`2333234333221122112234455443` over `{1, 2, 3, 4, 5}`. -/
def exampleLegalWord : List (Fin 5) :=
  [1, 2, 2, 2, 1, 2, 3, 2, 2, 2, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 2, 3, 3, 4, 4, 3, 3, 2]

/-- The 28-letter example word `exampleLegalWord` over `Fin 5` is continuous. -/
theorem exampleLegalWord_isContinuousWord : IsContinuousWord exampleLegalWord := by decide

/-- Zero-indexed `Fin 5` representation of the 6-letter illegal word `233312` over
`{1, 2, 3, 4, 5}`, which jumps from `2` (`'3'`) to `0` (`'1'`). -/
def exampleIllegalWord : List (Fin 5) :=
  [1, 2, 2, 2, 0, 1]

/-- The 6-letter example word `exampleIllegalWord` over `Fin 5` is not continuous. -/
theorem exampleIllegalWord_not_isContinuousWord : ¬ IsContinuousWord exampleIllegalWord := by decide

end ContinuousWords

/-! ### 3. Finite word families and weight-enumerator formulas for matrix powers -/

section WordFamilies

private def consEmb {α : Type*} (a : α) : List α ↪ List α :=
  ⟨List.cons a, List.cons_injective⟩

@[simp]
private lemma consEmb_apply {α : Type*} (a : α) (u : List α) : consEmb a u = a :: u := rfl

/-- The finite set of all words of length `len` over the alphabet `Fin n`. -/
def wordsOfLength (n : ℕ) : ℕ → Finset (List (Fin n))
  | 0 => {[]}
  | len + 1 =>
    ((univ : Finset (Fin n)) ×ˢ wordsOfLength n len).map
      ⟨fun p ↦ p.1 :: p.2,
        by intro _ _ h; exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

/-- Recursive characterization of `wordsOfLength`. -/
theorem wordsOfLength_def (n len : ℕ) :
    wordsOfLength n len = match len with
      | 0 => {[]}
      | k + 1 =>
        ((univ : Finset (Fin n)) ×ˢ wordsOfLength n k).map
          ⟨fun p ↦ p.1 :: p.2,
            by intro _ _ h; exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩ := by
  cases len <;> rfl

@[simp, grind =]
theorem mem_wordsOfLength {n len : ℕ} {w : List (Fin n)} :
    w ∈ wordsOfLength n len ↔ w.length = len := by
  induction len generalizing w with
  | zero => simp [wordsOfLength]
  | succ len ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons x tail => simp [wordsOfLength, ih]

/-- The finite set of `(m + 1)`-letter words over `Fin n` starting at `i` and ending at `j`. -/
def endpointWords (n m : ℕ) (i j : Fin n) : Finset (List (Fin n)) :=
  {w ∈ wordsOfLength n (m + 1) | w.head? = some i ∧ w.getLast? = some j}

/-- Definitional equation for `endpointWords`. -/
theorem endpointWords_def (n m : ℕ) (i j : Fin n) :
    endpointWords n m i j =
      {w ∈ wordsOfLength n (m + 1) | w.head? = some i ∧ w.getLast? = some j} := rfl

@[simp, grind =]
theorem mem_endpointWords {n m : ℕ} {i j : Fin n} {w : List (Fin n)} :
    w ∈ endpointWords n m i j ↔
      w.length = m + 1 ∧ w.head? = some i ∧ w.getLast? = some j := by
  simp [endpointWords]

private lemma endpointWords_zero (n : ℕ) (i j : Fin n) :
    endpointWords n 0 i j = if i = j then {[i]} else ∅ := by
  ext w; rw [mem_endpointWords]
  split_ifs with hij
  · subst j
    refine ⟨fun ⟨hlen, hhead, _⟩ ↦ ?_, fun h ↦ by rw [mem_singleton.mp h]; simp⟩
    rcases w with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> simp_all
  · refine ⟨fun ⟨hlen, hhead, hlast⟩ ↦ False.elim ?_, fun h ↦ (notMem_empty w h).elim⟩
    rcases w with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> simp_all

private lemma endpointWords_succ (n m : ℕ) (i j : Fin n) :
    endpointWords n (m + 1) i j =
      (univ : Finset (Fin n)).biUnion fun k ↦ (endpointWords n m k j).map (consEmb i) := by
  ext w
  simp only [mem_endpointWords, mem_biUnion, mem_univ, true_and, mem_map, consEmb_apply]
  constructor
  · rintro ⟨hlen, hhead, hlast⟩
    rcases w with _ | ⟨x, _ | ⟨k, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead; subst x
      exact ⟨k, k :: rest, ⟨by simpa using hlen, rfl, by simpa using hlast⟩, rfl⟩
  · rintro ⟨k, u, ⟨hlen, _, hlast⟩, rfl⟩
    have hu_ne : u ≠ [] := by intro h; simp [h] at hlen
    exact ⟨by simp [hlen], rfl, by rwa [List.getLast?_cons_of_ne_nil hu_ne]⟩

private lemma endpointWords_disjoint (n m : ℕ) (i j : Fin n) :
    Set.PairwiseDisjoint (univ : Finset (Fin n)) fun k ↦
      (endpointWords n m k j).map (consEmb i) := by
  intro k₁ _ k₂ _ hk
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
  rcases mem_map.mp hw₁ with ⟨u₁, hu₁, rfl⟩
  rcases mem_map.mp hw₂ with ⟨u₂, hu₂, heq⟩
  cases (consEmb i).injective heq
  exact hk (Option.some.inj ((mem_endpointWords.mp hu₁).2.1.symm.trans
    (mem_endpointWords.mp hu₂).2.1))

/-- **Matrix Power Weight-Enumerator Formula.** For every `n × n` matrix `A` over a commutative
semiring `R`, `(A ^ m) i j` equals the sum of `wordWeight A w` over all `(m + 1)`-letter words `w`
starting at `i` and ending at `j`. -/
theorem pow_apply_eq_sum_endpointWords {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (i j : Fin n) :
    (A ^ m) i j = ∑ w ∈ endpointWords n m i j, wordWeight A w := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, endpointWords_zero]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, endpointWords_succ,
      sum_biUnion (endpointWords_disjoint n m i j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ih k j, Finset.mul_sum, sum_map]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rcases mem_endpointWords.mp hu with ⟨hlen, hhead, _⟩
    rcases u with _ | ⟨x, rest⟩
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead; subst x; rfl

/-- The finite set $\mathcal{W}_m(i, j)$ of continuous `(m + 1)`-letter words over `Fin n`
starting at `i` and ending at `j`. -/
def legalWords (n m : ℕ) (i j : Fin n) : Finset (List (Fin n)) :=
  {w ∈ endpointWords n m i j | IsContinuousWord w}

/-- Definitional equation for `legalWords`. -/
theorem legalWords_def (n m : ℕ) (i j : Fin n) :
    legalWords n m i j = {w ∈ endpointWords n m i j | IsContinuousWord w} := rfl

@[simp, grind =]
theorem mem_legalWords {n m : ℕ} {i j : Fin n} {w : List (Fin n)} :
    w ∈ legalWords n m i j ↔
      w.length = m + 1 ∧ w.head? = some i ∧ w.getLast? = some j ∧ IsContinuousWord w := by
  simp [legalWords, and_assoc]

/-- **Tridiagonal Matrix Power Weight-Enumerator Formula.** If `A` is tridiagonal, `(A ^ m) i j`
equals the weight sum over the continuous word set `legalWords n m i j`. -/
theorem pow_apply_eq_sum_legalWords {R : Type*} [CommSemiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) (m : ℕ) (i j : Fin n) :
    (A ^ m) i j = ∑ w ∈ legalWords n m i j, wordWeight A w := by
  rw [pow_apply_eq_sum_endpointWords, legalWords]
  symm
  refine Finset.sum_subset (filter_subset _ _) fun w hw hnot ↦ ?_
  rw [mem_filter] at hnot
  exact wordWeight_eq_zero_of_not_isContinuousWord hA fun hc ↦ hnot ⟨hw, hc⟩

/-- Adjacent successor index `i' = i + 1` in `Fin n` for `i : Fin n` with `(i : ℕ) + 1 < n`. -/
def adjSucc {n : ℕ} (i : Fin n) (hi : (i : ℕ) + 1 < n) : Fin n :=
  ⟨(i : ℕ) + 1, hi⟩

/-- Definitional equation for `adjSucc`. -/
theorem adjSucc_def {n : ℕ} (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    adjSucc i hi = ⟨(i : ℕ) + 1, hi⟩ := rfl

@[simp, grind =]
theorem val_adjSucc {n : ℕ} (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    ((adjSucc i hi : Fin n) : ℕ) = (i : ℕ) + 1 := rfl

/-- Stepping from `i` to `adjSucc i hi` is a valid tridiagonal step. -/
theorem isTridiagStep_adjSucc_right {n : ℕ} (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    IsTridiagStep i (adjSucc i hi) := by
  rw [isTridiagStep_iff]; simp; omega

/-- Stepping from `adjSucc i hi` to `i` is a valid tridiagonal step. -/
theorem isTridiagStep_adjSucc_left {n : ℕ} (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    IsTridiagStep (adjSucc i hi) i :=
  (isTridiagStep_adjSucc_right i hi).symm

private lemma filter_second_legalWords_eq_map (n m : ℕ) {a b : Fin n} (hab : IsTridiagStep a b) :
    ({w ∈ legalWords n (m + 1) a a | w[1]? = some b} : Finset (List (Fin n))) =
      (legalWords n m b a).map ⟨List.cons a, List.cons_injective⟩ := by
  ext w
  simp only [mem_filter, mem_legalWords, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨hlen, hhead, hlast, hcont⟩, hsec⟩
    rcases w with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead; subst x
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsec
      subst y
      exact ⟨b :: rest, ⟨by simpa using hlen, rfl, by simpa using hlast,
        (isContinuousWord_cons_cons.mp hcont).2⟩, rfl⟩
  · rintro ⟨u, ⟨hlen, hhead, hlast, hcont⟩, rfl⟩
    rcases u with _ | ⟨y, rest⟩
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead; subst y
      exact ⟨⟨by simp [hlen], rfl, by simpa using hlast,
        isContinuousWord_cons_cons.mpr ⟨hab, hcont⟩⟩, rfl⟩

/-- The prefix word set $i\,\mathcal{W}_m(i', i)$ of continuous `(m + 2)`-letter words starting
and ending with `i` whose second letter is `i' = adjSucc i hi`. -/
def leftPrefixWords (n m : ℕ) (i : Fin n) (hi : (i : ℕ) + 1 < n) : Finset (List (Fin n)) :=
  {w ∈ legalWords n (m + 1) i i | w[1]? = some (adjSucc i hi)}

/-- Definitional equation for `leftPrefixWords`. -/
theorem leftPrefixWords_def (n m : ℕ) (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    leftPrefixWords n m i hi =
      {w ∈ legalWords n (m + 1) i i | w[1]? = some (adjSucc i hi)} := rfl

@[simp, grind =]
theorem mem_leftPrefixWords {n m : ℕ} {i : Fin n} {hi : (i : ℕ) + 1 < n} {w : List (Fin n)} :
    w ∈ leftPrefixWords n m i hi ↔
      w.length = m + 2 ∧ w.head? = some i ∧ w.getLast? = some i ∧
        IsContinuousWord w ∧ w[1]? = some (adjSucc i hi) := by
  simp [leftPrefixWords, and_assoc]

/-- `leftPrefixWords n m i hi` is obtained by prepending `i` to
`legalWords n m (adjSucc i hi) i`. -/
theorem leftPrefixWords_eq_map_cons (n m : ℕ) (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    leftPrefixWords n m i hi =
      (legalWords n m (adjSucc i hi) i).map ⟨List.cons i, List.cons_injective⟩ :=
  filter_second_legalWords_eq_map n m (isTridiagStep_adjSucc_right i hi)

/-- Weight-enumerator identity for `leftPrefixWords`: summing `wordWeight A` over
$i\,\mathcal{W}_m(i', i)$ yields `A i i' * (A ^ m) i' i`. -/
theorem sum_wordWeight_leftPrefixWords {R : Type*} [CommSemiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) (m : ℕ) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) :
    ∑ w ∈ leftPrefixWords n m i hi, wordWeight A w =
      A i (adjSucc i hi) * (A ^ m) (adjSucc i hi) i := by
  rw [leftPrefixWords_eq_map_cons, sum_map, pow_apply_eq_sum_legalWords hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rcases mem_legalWords.mp hu with ⟨hlen, hhead, _, _⟩
  rcases u with _ | ⟨y, rest⟩
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hhead; subst y; rfl

/-- The prefix word set $i'\,\mathcal{W}_m(i, i')$ of continuous `(m + 2)`-letter words starting
and ending with `i' = adjSucc i hi` whose second letter is `i`. -/
def rightPrefixWords (n m : ℕ) (i : Fin n) (hi : (i : ℕ) + 1 < n) : Finset (List (Fin n)) :=
  {w ∈ legalWords n (m + 1) (adjSucc i hi) (adjSucc i hi) | w[1]? = some i}

/-- Definitional equation for `rightPrefixWords`. -/
theorem rightPrefixWords_def (n m : ℕ) (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    rightPrefixWords n m i hi =
      {w ∈ legalWords n (m + 1) (adjSucc i hi) (adjSucc i hi) | w[1]? = some i} := rfl

@[simp, grind =]
theorem mem_rightPrefixWords {n m : ℕ} {i : Fin n} {hi : (i : ℕ) + 1 < n} {w : List (Fin n)} :
    w ∈ rightPrefixWords n m i hi ↔
      w.length = m + 2 ∧ w.head? = some (adjSucc i hi) ∧ w.getLast? = some (adjSucc i hi) ∧
        IsContinuousWord w ∧ w[1]? = some i := by
  simp [rightPrefixWords, and_assoc]

/-- `rightPrefixWords n m i hi` is obtained by prepending `adjSucc i hi` to
`legalWords n m i (adjSucc i hi)`. -/
theorem rightPrefixWords_eq_map_cons (n m : ℕ) (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    rightPrefixWords n m i hi =
      (legalWords n m i (adjSucc i hi)).map ⟨List.cons (adjSucc i hi), List.cons_injective⟩ :=
  filter_second_legalWords_eq_map n m (isTridiagStep_adjSucc_left i hi)

/-- Weight-enumerator identity for `rightPrefixWords`: summing `wordWeight A` over
$i'\,\mathcal{W}_m(i, i')$ yields `A i' i * (A ^ m) i i'`. -/
theorem sum_wordWeight_rightPrefixWords {R : Type*} [CommSemiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal) (m : ℕ) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) :
    ∑ w ∈ rightPrefixWords n m i hi, wordWeight A w =
      A (adjSucc i hi) i * (A ^ m) i (adjSucc i hi) := by
  rw [rightPrefixWords_eq_map_cons, sum_map, pow_apply_eq_sum_legalWords hA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rcases mem_legalWords.mp hu with ⟨hlen, hhead, _, _⟩
  rcases u with _ | ⟨y, rest⟩
  · simp at hlen
  · simp only [List.head?_cons, Option.some.injEq] at hhead; subst y; rfl

end WordFamilies

/-! ### 4. Discrete continuity and crossing indices `firstDownIdx` and `lastUpIdx` -/

section CrossingIndices

private lemma getElem_last_of_getLast? {α : Type*} {w : List α} {x : α} {k : ℕ}
    (hlen : w.length = k + 1) (hl : w.getLast? = some x) : w[k]'(by omega) = x := by
  have hne : w ≠ [] := by intro h; simp [h] at hlen
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem hne] at hl
  convert hl using 2; omega

/-- Discrete intermediate-value crossing downward on `[a, b]`. -/
private lemma exists_down_step_between {n : ℕ} {i : Fin n} (hi : (i : ℕ) + 1 < n)
    {w : List (Fin n)} (hcont : IsContinuousWord w) {a : ℕ} (ha : a < w.length)
    (ha_ge : (i : ℕ) + 1 ≤ (w[a]'ha : ℕ)) {b : ℕ} (hab : a < b) (hb : b < w.length)
    (hb_le : (w[b]'hb : ℕ) ≤ (i : ℕ)) :
    ∃ k, a ≤ k ∧ k < b ∧ w[k]? = some (adjSucc i hi) ∧ w[k + 1]? = some i := by
  induction b with
  | zero => omega
  | succ b' ih =>
    have hstep := List.isChain_iff_getElem.mp hcont b' hb
    rw [isTridiagStep_iff] at hstep
    by_cases hab' : a = b'
    · subst b'
      refine ⟨a, le_rfl, Nat.lt_succ_self a, ?_, ?_⟩
      · rw [List.getElem?_eq_getElem ha, Option.some.injEq]
        apply Fin.ext; rw [val_adjSucc]; omega
      · rw [List.getElem?_eq_getElem hb, Option.some.injEq]; apply Fin.ext; omega
    · by_cases hmid : (w[b']'(Nat.lt_of_succ_lt hb) : ℕ) ≤ (i : ℕ)
      · obtain ⟨k, hka, hkb', hk0, hk1⟩ := ih (by omega) (Nat.lt_of_succ_lt hb) hmid
        exact ⟨k, hka, Nat.lt_succ_of_lt hkb', hk0, hk1⟩
      · refine ⟨b', by omega, Nat.lt_succ_self b', ?_, ?_⟩
        · rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hb), Option.some.injEq]
          apply Fin.ext; rw [val_adjSucc]; omega
        · rw [List.getElem?_eq_getElem hb, Option.some.injEq]; apply Fin.ext; omega

/-- Discrete intermediate-value crossing upward on `[a, b]`. -/
private lemma exists_up_step_between {n : ℕ} {i : Fin n} (hi : (i : ℕ) + 1 < n)
    {z : List (Fin n)} (hcont : IsContinuousWord z) {a : ℕ} (ha : a < z.length)
    (ha_le : (z[a]'ha : ℕ) ≤ (i : ℕ)) {b : ℕ} (hab : a < b) (hb : b < z.length)
    (hb_ge : (i : ℕ) + 1 ≤ (z[b]'hb : ℕ)) :
    ∃ k, a ≤ k ∧ k < b ∧ z[k]? = some i ∧ z[k + 1]? = some (adjSucc i hi) := by
  induction b with
  | zero => omega
  | succ b' ih =>
    have hstep := List.isChain_iff_getElem.mp hcont b' hb
    rw [isTridiagStep_iff] at hstep
    by_cases hab' : a = b'
    · subst b'
      refine ⟨a, le_rfl, Nat.lt_succ_self a, ?_, ?_⟩
      · rw [List.getElem?_eq_getElem ha, Option.some.injEq]; apply Fin.ext; omega
      · rw [List.getElem?_eq_getElem hb, Option.some.injEq]
        apply Fin.ext; rw [val_adjSucc]; omega
    · by_cases hmid : (i : ℕ) + 1 ≤ (z[b']'(Nat.lt_of_succ_lt hb) : ℕ)
      · obtain ⟨k, hka, hkb', hk0, hk1⟩ := ih (by omega) (Nat.lt_of_succ_lt hb) hmid
        exact ⟨k, hka, Nat.lt_succ_of_lt hkb', hk0, hk1⟩
      · refine ⟨b', by omega, Nat.lt_succ_self b', ?_, ?_⟩
        · rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hb), Option.some.injEq]
          apply Fin.ext; omega
        · rw [List.getElem?_eq_getElem hb, Option.some.injEq]
          apply Fin.ext; rw [val_adjSucc]; omega

private lemma downStepFinset_nonempty {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) :
    ({k ∈ Icc 1 m | w.1[k]? = some (adjSucc i hi) ∧ w.1[k + 1]? = some i}).Nonempty := by
  rcases mem_leftPrefixWords.mp w.2 with ⟨hlen, _, hlast, hcont, hsec⟩
  have h1 : 1 < w.1.length := by omega
  have hw1 : w.1[1]'h1 = adjSucc i hi :=
    Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hsec)
  have hwm : w.1[m + 1]'(by omega) = i := getElem_last_of_getLast? hlen hlast
  obtain ⟨k, hk1, hkm, hk0, hk1_eq⟩ :=
    exists_down_step_between hi hcont h1 (by simp [hw1]) (b := m + 1) (by omega) (by omega)
      (by simp [hwm])
  exact ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1, by omega⟩, hk0, hk1_eq⟩⟩

/-- Smallest 0-based index `k` (`1 ≤ k ≤ m`) at which `w ∈ leftPrefixWords n m i hi` makes a
downward step `w[k] = adjSucc i hi` to `w[k + 1] = i`. -/
def firstDownIdx {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) : ℕ :=
  ({k ∈ Icc 1 m | w.1[k]? = some (adjSucc i hi) ∧ w.1[k + 1]? = some i}).min'
    (by exact downStepFinset_nonempty hm w)

/-- Definitional characterization of `firstDownIdx` as the minimum of the downward-step set. -/
theorem firstDownIdx_def {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) :
    firstDownIdx hm w =
      ({k ∈ Icc 1 m | w.1[k]? = some (adjSucc i hi) ∧ w.1[k + 1]? = some i}).min'
        (by exact downStepFinset_nonempty hm w) := rfl

/-- `firstDownIdx hm w` lies in `1 .. m`. -/
theorem firstDownIdx_bounds {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) :
    1 ≤ firstDownIdx hm w ∧ firstDownIdx hm w ≤ m := by
  have hmem := Finset.min'_mem
    ({k ∈ Icc 1 m | w.1[k]? = some (adjSucc i hi) ∧ w.1[k + 1]? = some i})
    (by exact downStepFinset_nonempty hm w)
  exact mem_Icc.mp (mem_filter.mp hmem).1

/-- At `k = firstDownIdx hm w`, `w[k]? = some (adjSucc i hi)` and `w[k + 1]? = some i`. -/
theorem getElem?_firstDownIdx {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) :
    w.1[firstDownIdx hm w]? = some (adjSucc i hi) ∧ w.1[firstDownIdx hm w + 1]? = some i := by
  have hmem := Finset.min'_mem
    ({k ∈ Icc 1 m | w.1[k]? = some (adjSucc i hi) ∧ w.1[k + 1]? = some i})
    (by exact downStepFinset_nonempty hm w)
  exact (mem_filter.mp hmem).2

/-- Every letter of `w ∈ leftPrefixWords n m i hi` at positions `1 .. firstDownIdx hm w` has value
at least `(i : ℕ) + 1`, so `w` never visits `i` on `1 .. firstDownIdx hm w`. -/
theorem val_ge_adjSucc_le_firstDownIdx {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ firstDownIdx hm w)
    (hj : j < w.1.length) : (i : ℕ) + 1 ≤ (w.1[j]'hj : ℕ) := by
  rcases mem_leftPrefixWords.mp w.2 with ⟨hlen, _, _, hcont, hsec⟩
  have h1 : 1 < w.1.length := by omega
  have hw1 : w.1[1]'h1 = adjSucc i hi :=
    Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hsec)
  by_contra hlt
  have hle : (w.1[j]'hj : ℕ) ≤ (i : ℕ) := by omega
  have hj_gt : 1 < j := by
    rcases eq_or_lt_of_le hj1 with rfl | hgt
    · simp [hw1] at hle
    · exact hgt
  obtain ⟨r, hr1, hrj, hr0, hr1_eq⟩ :=
    exists_down_step_between hi hcont h1 (by simp [hw1]) hj_gt hj hle
  have hb : firstDownIdx hm w ≤ m := (firstDownIdx_bounds hm w).2
  have hrmem : r ∈ ({k ∈ Icc 1 m | w.1[k]? = some (adjSucc i hi) ∧ w.1[k + 1]? = some i}) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hr1, by omega⟩, hr0, hr1_eq⟩
  have hmin : firstDownIdx hm w ≤ r := by
    rw [firstDownIdx_def]; exact Finset.min'_le _ r hrmem
  omega

/-- On positions `1 .. firstDownIdx hm w`, `w` never takes the value `i`. -/
theorem getElem_ne_self_le_firstDownIdx {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ firstDownIdx hm w)
    (hj : j < w.1.length) : w.1[j]'hj ≠ i := by
  have hge := val_ge_adjSucc_le_firstDownIdx hm w hj1 hjk hj
  intro heq; rw [heq] at hge; omega

/-- `w` has no upward step `i → adjSucc i hi` starting at any position
`1 ≤ j < firstDownIdx hm w`. -/
theorem not_up_step_lt_firstDownIdx {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < firstDownIdx hm w) :
    ¬ (w.1[j]? = some i ∧ w.1[j + 1]? = some (adjSucc i hi)) := by
  have hlen : w.1.length = m + 2 := (mem_leftPrefixWords.mp w.2).1
  have hb : firstDownIdx hm w ≤ m := (firstDownIdx_bounds hm w).2
  rintro ⟨hj_eq, _⟩
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hj_eq
  exact getElem_ne_self_le_firstDownIdx hm w hj1 (Nat.le_of_lt hjk) (by omega) hj_eq

private lemma upStepFinset_nonempty {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) :
    ({k ∈ Icc 1 m | z.1[k]? = some i ∧ z.1[k + 1]? = some (adjSucc i hi)}).Nonempty := by
  rcases mem_rightPrefixWords.mp z.2 with ⟨hlen, _, hlast, hcont, hsec⟩
  have h1 : 1 < z.1.length := by omega
  have hz1 : z.1[1]'h1 = i :=
    Option.some.inj ((List.getElem?_eq_getElem h1).symm.trans hsec)
  have hzm : z.1[m + 1]'(by omega) = adjSucc i hi := getElem_last_of_getLast? hlen hlast
  obtain ⟨k, hk1, hkm, hk0, hk1_eq⟩ :=
    exists_up_step_between hi hcont h1 (by simp [hz1]) (b := m + 1) (by omega) (by omega)
      (by simp [hzm])
  exact ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1, by omega⟩, hk0, hk1_eq⟩⟩

/-- Largest 0-based index `r` (`1 ≤ r ≤ m`) at which `z ∈ rightPrefixWords n m i hi` makes an
upward step `z[r] = i` to `z[r + 1] = adjSucc i hi`. -/
def lastUpIdx {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) : ℕ :=
  ({k ∈ Icc 1 m | z.1[k]? = some i ∧ z.1[k + 1]? = some (adjSucc i hi)}).max'
    (by exact upStepFinset_nonempty hm z)

/-- Definitional characterization of `lastUpIdx` as the maximum of the upward-step set. -/
theorem lastUpIdx_def {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) :
    lastUpIdx hm z =
      ({k ∈ Icc 1 m | z.1[k]? = some i ∧ z.1[k + 1]? = some (adjSucc i hi)}).max'
        (by exact upStepFinset_nonempty hm z) := rfl

/-- `lastUpIdx hm z` lies in `1 .. m`. -/
theorem lastUpIdx_bounds {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) :
    1 ≤ lastUpIdx hm z ∧ lastUpIdx hm z ≤ m := by
  have hmem := Finset.max'_mem
    ({k ∈ Icc 1 m | z.1[k]? = some i ∧ z.1[k + 1]? = some (adjSucc i hi)})
    (by exact upStepFinset_nonempty hm z)
  exact mem_Icc.mp (mem_filter.mp hmem).1

/-- At `r = lastUpIdx hm z`, `z[r]? = some i` and `z[r + 1]? = some (adjSucc i hi)`. -/
theorem getElem?_lastUpIdx {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) :
    z.1[lastUpIdx hm z]? = some i ∧ z.1[lastUpIdx hm z + 1]? = some (adjSucc i hi) := by
  have hmem := Finset.max'_mem
    ({k ∈ Icc 1 m | z.1[k]? = some i ∧ z.1[k + 1]? = some (adjSucc i hi)})
    (by exact upStepFinset_nonempty hm z)
  exact (mem_filter.mp hmem).2

/-- Every letter of `z ∈ rightPrefixWords n m i hi` at positions `lastUpIdx hm z + 1 .. m + 1`
is at least `(i : ℕ) + 1`, so `z` never visits `i` after `lastUpIdx hm z`. -/
theorem val_ge_adjSucc_gt_lastUpIdx {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) {j : ℕ} (hjr : lastUpIdx hm z + 1 ≤ j) (hjm : j ≤ m + 1)
    (hj : j < z.1.length) : (i : ℕ) + 1 ≤ (z.1[j]'hj : ℕ) := by
  rcases mem_rightPrefixWords.mp z.2 with ⟨hlen, _, hlast, hcont, _⟩
  have hb : 1 ≤ lastUpIdx hm z := (lastUpIdx_bounds hm z).1
  have hzm : z.1[m + 1]'(by omega) = adjSucc i hi := getElem_last_of_getLast? hlen hlast
  by_contra hlt
  have hle : (z.1[j]'hj : ℕ) ≤ (i : ℕ) := by omega
  have hj_lt : j < m + 1 := by
    rcases eq_or_lt_of_le hjm with rfl | hgt
    · simp [hzm] at hle
    · exact hgt
  obtain ⟨s, hsj, hsm, hs0, hs1⟩ :=
    exists_up_step_between hi hcont hj hle hj_lt (by omega) (by simp [hzm])
  have hsmem : s ∈ ({k ∈ Icc 1 m | z.1[k]? = some i ∧ z.1[k + 1]? = some (adjSucc i hi)}) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hs0, hs1⟩
  have hmax : s ≤ lastUpIdx hm z := by
    rw [lastUpIdx_def]; exact Finset.le_max' _ s hsmem
  omega

/-- On positions `lastUpIdx hm z + 1 .. m + 1`, `z` never takes the value `i`. -/
theorem getElem_ne_self_gt_lastUpIdx {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) {j : ℕ} (hjr : lastUpIdx hm z + 1 ≤ j) (hjm : j ≤ m + 1)
    (hj : j < z.1.length) : z.1[j]'hj ≠ i := by
  have hge := val_ge_adjSucc_gt_lastUpIdx hm z hjr hjm hj
  intro heq; rw [heq] at hge; omega

/-- `z` has no downward step `adjSucc i hi → i` starting at any position
`lastUpIdx hm z + 1 ≤ j ≤ m`. -/
theorem not_down_step_gt_lastUpIdx {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) {j : ℕ} (hjr : lastUpIdx hm z + 1 ≤ j) (hjm : j ≤ m) :
    ¬ (z.1[j]? = some (adjSucc i hi) ∧ z.1[j + 1]? = some i) := by
  have hlen : z.1.length = m + 2 := (mem_rightPrefixWords.mp z.2).1
  rintro ⟨_, hj1_eq⟩
  rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hj1_eq
  exact getElem_ne_self_gt_lastUpIdx hm z (j := j + 1) (by omega) (by omega) (by omega) hj1_eq

end CrossingIndices

/-! ### 5. Weight-preserving bijections `larcombeMapT` and `larcombeMapU` -/

section Bijection

/-- Shared assembly lemma: if `P` (starting and ending at `b`) and `Q` (starting and ending at `a`)
are continuous nonempty words of total length `m + 1` with `IsTridiagStep a b`, then
`[a] ++ P ++ Q` belongs to `{w ∈ legalWords n (m + 1) a a | w[1]? = some b}`. -/
private lemma mem_prefixFilter_of_segments {n m : ℕ} {a b : Fin n} (hab : IsTridiagStep a b)
    {P Q : List (Fin n)} (hP : P ≠ []) (hQ : Q ≠ []) (hlen : P.length + Q.length = m + 1)
    (hP_h : P.head hP = b) (hP_l : P.getLast hP = b)
    (hQ_h : Q.head hQ = a) (hQ_l : Q.getLast hQ = a)
    (hP_c : IsContinuousWord P) (hQ_c : IsContinuousWord Q) :
    ([a] ++ P ++ Q) ∈
      ({w ∈ legalWords n (m + 1) a a | w[1]? = some b} : Finset (List (Fin n))) := by
  have hPQ : P ++ Q ≠ [] := List.append_ne_nil_of_left_ne_nil hP Q
  rw [mem_filter, mem_legalWords]
  refine ⟨⟨by simp; omega, rfl, ?_, ?_⟩, ?_⟩
  · rw [List.append_assoc, List.singleton_append, List.getLast?_cons_of_ne_nil hPQ,
      List.getLast?_append_of_ne_nil _ hQ, List.getLast?_eq_some_getLast hQ, hQ_l]
  · have hPQ_c : IsContinuousWord (P ++ Q) :=
      (isContinuousWord_append_of_ne_nil hP hQ).mpr ⟨hP_c, hQ_c, by rw [hP_l, hQ_h]; exact hab.symm⟩
    rw [List.append_assoc, isContinuousWord_append_of_ne_nil (List.cons_ne_nil _ _) hPQ]
    refine ⟨isContinuousWord_singleton a, hPQ_c, ?_⟩
    rw [List.getLast_singleton, List.head_append_of_ne_nil hP, hP_h]
    exact hab
  · rcases P with _ | ⟨p, ps⟩
    · contradiction
    · simp only [List.head_cons] at hP_h; simp [hP_h]

/-- Shared tail-splitting helper for `(m + 2)`-letter continuous words at index `1 ≤ k ≤ m`. -/
private lemma split_tail_at {n m : ℕ} {a b : Fin n} {w : List (Fin n)}
    (hlen : w.length = m + 2) (hhead : w.head? = some a) (hlast : w.getLast? = some a)
    (hcont : IsContinuousWord w) (hsec : w[1]? = some b)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hwk : w[k]? = some b) (hwk1 : w[k + 1]? = some a) :
    let P := w.tail.take k
    let Q := w.tail.drop k
    ∃ (hP : P ≠ []) (hQ : Q ≠ []),
      w = [a] ++ P ++ Q ∧ P.length = k ∧ Q.length = m + 1 - k ∧
      P.head hP = b ∧ P.getLast hP = b ∧ Q.head hQ = a ∧ Q.getLast hQ = a ∧
      IsContinuousWord P ∧ IsContinuousWord Q := by
  intro P Q
  have hP_len : P.length = k := by simp [P, hlen]; omega
  have hQ_len : Q.length = m + 1 - k := by simp [Q, hlen]
  have hP : P ≠ [] := by intro h; simp [h] at hP_len; omega
  have hQ : Q ≠ [] := by intro h; simp [h] at hQ_len; omega
  refine ⟨hP, hQ, ?_, hP_len, hQ_len, ?_, ?_, ?_, ?_, hcont.tail.take k, hcont.tail.drop k⟩
  · rcases w with _ | ⟨x, tail⟩
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead; subst x
      simp [P, Q]
  · rw [List.head_eq_getElem hP]
    simp only [P, List.getElem_take, List.getElem_tail]
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hsec)
  · rw [List.getLast_eq_getElem hP]
    simp only [hP_len, P, List.getElem_take, List.getElem_tail]
    have hidx : k - 1 + 1 = k := by omega
    have hwk' := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hwk)
    simpa [hidx] using hwk'
  · rw [List.head_eq_getElem hQ]
    simp only [Q, List.getElem_drop, List.getElem_tail, Nat.add_zero]
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hwk1)
  · rw [List.getLast_eq_getElem hQ]
    simp only [hQ_len, Q, List.getElem_drop, List.getElem_tail]
    have hidx : k + (m + 1 - k - 1) + 1 = m + 1 := by omega
    simpa [hidx] using getElem_last_of_getLast? hlen hlast

/-- Forward Larcombe–Zeilberger bijection
$T_i : i\,\mathcal{W}_m(i', i) \to i'\,\mathcal{W}_m(i, i')$ splitting `w = [i] ++ A_seg ++ B_seg`
at `firstDownIdx hm w` and returning `[i'] ++ B_seg ++ A_seg`. -/
def larcombeMapT {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) : rightPrefixWords n m i hi :=
  ⟨[adjSucc i hi] ++ w.1.tail.drop (firstDownIdx hm w) ++ w.1.tail.take (firstDownIdx hm w), by
    rcases mem_leftPrefixWords.mp w.2 with ⟨hlen, hhead, hlast, hcont, hsec⟩
    rcases firstDownIdx_bounds hm w with ⟨hk1, hkm⟩
    rcases getElem?_firstDownIdx hm w with ⟨hwk, hwk1⟩
    rcases split_tail_at hlen hhead hlast hcont hsec hk1 hkm hwk hwk1 with
      ⟨hA, hB, _, hA_l, hB_l, hA_hd, hA_lt, hB_hd, hB_lt, hA_c, hB_c⟩
    exact mem_prefixFilter_of_segments (isTridiagStep_adjSucc_left i hi) hB hA (by omega)
      hB_hd hB_lt hA_hd hA_lt hB_c hA_c⟩

/-- Definitional equation for the underlying word of `larcombeMapT`. -/
theorem larcombeMapT_coe {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) :
    (larcombeMapT hm w).1 =
      [adjSucc i hi] ++ w.1.tail.drop (firstDownIdx hm w) ++
        w.1.tail.take (firstDownIdx hm w) := rfl

/-- Inverse Larcombe–Zeilberger bijection
$U_i : i'\,\mathcal{W}_m(i, i') \to i\,\mathcal{W}_m(i', i)$ splitting `z = [i'] ++ B_seg ++ A_seg`
at `lastUpIdx hm z` and returning `[i] ++ A_seg ++ B_seg`. -/
def larcombeMapU {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) : leftPrefixWords n m i hi :=
  ⟨[i] ++ z.1.tail.drop (lastUpIdx hm z) ++ z.1.tail.take (lastUpIdx hm z), by
    rcases mem_rightPrefixWords.mp z.2 with ⟨hlen, hhead, hlast, hcont, hsec⟩
    rcases lastUpIdx_bounds hm z with ⟨hr1, hrm⟩
    rcases getElem?_lastUpIdx hm z with ⟨hzr, hzr1⟩
    rcases split_tail_at hlen hhead hlast hcont hsec hr1 hrm hzr hzr1 with
      ⟨hB, hA, _, hB_l, hA_l, hB_hd, hB_lt, hA_hd, hA_lt, hB_c, hA_c⟩
    exact mem_prefixFilter_of_segments (isTridiagStep_adjSucc_right i hi) hA hB (by omega)
      hA_hd hA_lt hB_hd hB_lt hA_c hB_c⟩

/-- Definitional equation for the underlying word of `larcombeMapU`. -/
theorem larcombeMapU_coe {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) :
    (larcombeMapU hm z).1 =
      [i] ++ z.1.tail.drop (lastUpIdx hm z) ++ z.1.tail.take (lastUpIdx hm z) := rfl

/-- Abstract segment package for `w ∈ leftPrefixWords n m i hi` and `larcombeMapT hm w`. -/
private lemma exists_left_segments {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) :
    ∃ (A_seg B_seg : List (Fin n)) (hA : A_seg ≠ []) (hB : B_seg ≠ []),
      w.1 = [i] ++ A_seg ++ B_seg ∧
      (larcombeMapT hm w).1 = [adjSucc i hi] ++ B_seg ++ A_seg ∧
      A_seg.length = firstDownIdx hm w ∧
      B_seg.length = m + 1 - firstDownIdx hm w ∧
      A_seg.head hA = adjSucc i hi ∧ A_seg.getLast hA = adjSucc i hi ∧
      B_seg.head hB = i ∧ B_seg.getLast hB = i ∧ (∀ x ∈ A_seg, x ≠ i) := by
  rcases mem_leftPrefixWords.mp w.2 with ⟨hlen, hhead, hlast, hcont, hsec⟩
  rcases firstDownIdx_bounds hm w with ⟨hk1, hkm⟩
  rcases getElem?_firstDownIdx hm w with ⟨hwk, hwk1⟩
  obtain ⟨hA, hB, hw_eq, hA_l, hB_l, hA_hd, hA_lt, hB_hd, hB_lt, _, _⟩ :=
    split_tail_at hlen hhead hlast hcont hsec hk1 hkm hwk hwk1
  refine ⟨_, _, hA, hB, hw_eq, rfl, hA_l, hB_l, hA_hd, hA_lt, hB_hd, hB_lt, fun x hx ↦ ?_⟩
  obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hx
  simp only [List.getElem_take, List.getElem_tail]
  exact getElem_ne_self_le_firstDownIdx hm w (j := j + 1) (by omega) (by omega) (by omega)

/-- Abstract segment package for `z ∈ rightPrefixWords n m i hi` and `larcombeMapU hm z`. -/
private lemma exists_right_segments {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) :
    ∃ (A_seg B_seg : List (Fin n)) (hA : A_seg ≠ []) (hB : B_seg ≠ []),
      z.1 = [adjSucc i hi] ++ B_seg ++ A_seg ∧
      (larcombeMapU hm z).1 = [i] ++ A_seg ++ B_seg ∧
      B_seg.length = lastUpIdx hm z ∧
      A_seg.length = m + 1 - lastUpIdx hm z ∧
      A_seg.head hA = adjSucc i hi ∧ A_seg.getLast hA = adjSucc i hi ∧
      B_seg.head hB = i ∧ B_seg.getLast hB = i ∧ (∀ x ∈ A_seg, x ≠ i) := by
  rcases mem_rightPrefixWords.mp z.2 with ⟨hlen, hhead, hlast, hcont, hsec⟩
  rcases lastUpIdx_bounds hm z with ⟨hr1, hrm⟩
  rcases getElem?_lastUpIdx hm z with ⟨hzr, hzr1⟩
  obtain ⟨hB, hA, hz_eq, hB_l, hA_l, hB_hd, hB_lt, hA_hd, hA_lt, _, _⟩ :=
    split_tail_at hlen hhead hlast hcont hsec hr1 hrm hzr hzr1
  refine ⟨_, _, hA, hB, hz_eq, rfl, hB_l, hA_l, hA_hd, hA_lt, hB_hd, hB_lt, fun x hx ↦ ?_⟩
  obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hx
  simp only [List.getElem_drop, List.getElem_tail]
  exact getElem_ne_self_gt_lastUpIdx hm z (j := lastUpIdx hm z + j + 1)
    (by omega) (by omega) (by omega)

/-- Uniqueness of `lastUpIdx` on `[i'] ++ B_seg ++ A_seg` when `A_seg` avoids `i`. -/
private lemma lastUpIdx_eq_of_split {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) {A_seg B_seg : List (Fin n)}
    (hA : A_seg ≠ []) (hB : B_seg ≠ []) (hz_eq : z.1 = [adjSucc i hi] ++ B_seg ++ A_seg)
    (hB_last : B_seg.getLast hB = i) (hA_head : A_seg.head hA = adjSucc i hi)
    (hA_avoid : ∀ x ∈ A_seg, x ≠ i) :
    lastUpIdx hm z = B_seg.length := by
  have hlen : z.1.length = m + 2 := (mem_rightPrefixWords.mp z.2).1
  have hA_pos : 1 ≤ A_seg.length := List.length_pos_iff.mpr hA
  have hB_pos : 1 ≤ B_seg.length := List.length_pos_iff.mpr hB
  have hsum : B_seg.length + A_seg.length = m + 1 := by
    have := congrArg List.length hz_eq; simp at this; omega
  have hz_cons : z.1 = adjSucc i hi :: (B_seg ++ A_seg) := by simpa using hz_eq
  rw [lastUpIdx_def, Finset.max'_eq_iff]
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hB_pos, by omega⟩, ?_, ?_⟩, fun s hs ↦ ?_⟩
  · have hb_eq : B_seg.length = B_seg.length - 1 + 1 := (Nat.sub_add_cancel hB_pos).symm
    rw [hz_cons, hb_eq, List.getElem?_cons_succ, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.some.injEq, ← List.getLast_eq_getElem hB,
      hB_last]
  · rw [List.getElem?_eq_getElem (by omega), Option.some.injEq]
    simp only [hz_cons, List.getElem_cons_succ]
    rw [List.getElem_append_right (le_refl _)]
    simp [← List.head_eq_getElem hA, hA_head]
  · rcases mem_filter.mp hs with ⟨hsIcc, hs0, _⟩
    rcases mem_Icc.mp hsIcc with ⟨hs1, hsm⟩
    by_contra hgt
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hs0
    rcases s with _ | s'
    · omega
    · simp only [hz_cons, List.getElem_cons_succ] at hs0
      rw [List.getElem_append_right (by omega)] at hs0
      exact hA_avoid _ (List.getElem_mem _) hs0

/-- Uniqueness of `firstDownIdx` on `[i] ++ A_seg ++ B_seg` when `A_seg` avoids `i`. -/
private lemma firstDownIdx_eq_of_split {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) {A_seg B_seg : List (Fin n)}
    (hA : A_seg ≠ []) (hB : B_seg ≠ []) (hw_eq : w.1 = [i] ++ A_seg ++ B_seg)
    (hA_last : A_seg.getLast hA = adjSucc i hi) (hB_head : B_seg.head hB = i)
    (hA_avoid : ∀ x ∈ A_seg, x ≠ i) :
    firstDownIdx hm w = A_seg.length := by
  have hlen : w.1.length = m + 2 := (mem_leftPrefixWords.mp w.2).1
  have hA_pos : 1 ≤ A_seg.length := List.length_pos_iff.mpr hA
  have hB_pos : 1 ≤ B_seg.length := List.length_pos_iff.mpr hB
  have hsum : A_seg.length + B_seg.length = m + 1 := by
    have := congrArg List.length hw_eq; simp at this; omega
  have hw_cons : w.1 = i :: (A_seg ++ B_seg) := by simpa using hw_eq
  rw [firstDownIdx_def, Finset.min'_eq_iff]
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hA_pos, by omega⟩, ?_, ?_⟩, fun s hs ↦ ?_⟩
  · have ha_eq : A_seg.length = A_seg.length - 1 + 1 := (Nat.sub_add_cancel hA_pos).symm
    rw [hw_cons, ha_eq, List.getElem?_cons_succ, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.some.injEq, ← List.getLast_eq_getElem hA,
      hA_last]
  · rw [List.getElem?_eq_getElem (by omega), Option.some.injEq]
    simp only [hw_cons, List.getElem_cons_succ]
    rw [List.getElem_append_right (le_refl _)]
    simp [← List.head_eq_getElem hB, hB_head]
  · rcases mem_filter.mp hs with ⟨hsIcc, _, hs1⟩
    rcases mem_Icc.mp hsIcc with ⟨_, hsm⟩
    by_contra hlt
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hs1
    simp only [hw_cons, List.getElem_cons_succ] at hs1
    rw [List.getElem_append_left (by omega)] at hs1
    exact hA_avoid _ (List.getElem_mem _) hs1

/-- `larcombeMapU` is a left inverse to `larcombeMapT`. -/
@[simp]
theorem larcombeMapU_larcombeMapT {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) :
    larcombeMapU hm (larcombeMapT hm w) = w := by
  apply Subtype.ext
  obtain ⟨A_seg, B_seg, hA, hB, hw_eq, hz_eq, _, _, hA_h, _, _, hB_l, hA_avoid⟩ :=
    exists_left_segments hm w
  have hr : lastUpIdx hm (larcombeMapT hm w) = B_seg.length :=
    lastUpIdx_eq_of_split hm (larcombeMapT hm w) hA hB hz_eq hB_l hA_h hA_avoid
  have htail : (larcombeMapT hm w).1.tail = B_seg ++ A_seg := by simp [hz_eq]
  rw [larcombeMapU_coe, htail, hr, List.drop_left, List.take_left, hw_eq]

/-- `larcombeMapT` is a right inverse to `larcombeMapU`. -/
@[simp]
theorem larcombeMapT_larcombeMapU {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) :
    larcombeMapT hm (larcombeMapU hm z) = z := by
  apply Subtype.ext
  obtain ⟨A_seg, B_seg, hA, hB, hz_eq, hw_eq, _, _, _, hA_l, hB_h, _, hA_avoid⟩ :=
    exists_right_segments hm z
  have hk : firstDownIdx hm (larcombeMapU hm z) = A_seg.length :=
    firstDownIdx_eq_of_split hm (larcombeMapU hm z) hA hB hw_eq hA_l hB_h hA_avoid
  have htail : (larcombeMapU hm z).1.tail = A_seg ++ B_seg := by simp [hw_eq]
  rw [larcombeMapT_coe, htail, hk, List.drop_left, List.take_left, hz_eq]

/-- The Larcombe–Zeilberger weight-preserving bijection
`leftPrefixWords n m i hi ≃ rightPrefixWords n m i hi` with forward map `larcombeMapT` and
inverse map `larcombeMapU`. -/
def larcombeWordEquiv (n m : ℕ) (hm : 1 ≤ m) (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    leftPrefixWords n m i hi ≃ rightPrefixWords n m i hi where
  toFun := larcombeMapT hm
  invFun := larcombeMapU hm
  left_inv := larcombeMapU_larcombeMapT hm
  right_inv := larcombeMapT_larcombeMapU hm

/-- Definitional equation for `larcombeWordEquiv`. -/
theorem larcombeWordEquiv_def (n m : ℕ) (hm : 1 ≤ m) (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    larcombeWordEquiv n m hm i hi =
      ⟨larcombeMapT hm, larcombeMapU hm,
        larcombeMapU_larcombeMapT hm, larcombeMapT_larcombeMapU hm⟩ := rfl

@[simp]
theorem larcombeWordEquiv_apply (n m : ℕ) (hm : 1 ≤ m) (i : Fin n) (hi : (i : ℕ) + 1 < n)
    (w : leftPrefixWords n m i hi) :
    larcombeWordEquiv n m hm i hi w = larcombeMapT hm w := rfl

@[simp]
theorem larcombeWordEquiv_symm_apply (n m : ℕ) (hm : 1 ≤ m) (i : Fin n) (hi : (i : ℕ) + 1 < n)
    (z : rightPrefixWords n m i hi) :
    (larcombeWordEquiv n m hm i hi).symm z = larcombeMapU hm z := rfl

/-- `larcombeMapT` preserves `wordWeight A` for **every** matrix `A` over a commutative semiring
(without requiring tridiagonality of `A`). -/
@[simp]
theorem wordWeight_larcombeMapT {R : Type*} [CommSemiring R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) :
    wordWeight A (larcombeMapT hm w).1 = wordWeight A w.1 := by
  obtain ⟨A_seg, B_seg, hA, hB, hw_eq, hz_eq, _, _, hA_h, hA_l, hB_h, hB_l, _⟩ :=
    exists_left_segments hm w
  have hiB : [adjSucc i hi] ++ B_seg ≠ [] := List.cons_ne_nil _ _
  have hiA : [i] ++ A_seg ≠ [] := List.cons_ne_nil _ _
  rw [hz_eq, hw_eq,
    wordWeight_append A hiB hA, wordWeight_append A (List.cons_ne_nil _ _) hB,
    wordWeight_append A hiA hB, wordWeight_append A (List.cons_ne_nil _ _) hA]
  simp only [wordWeight_singleton, List.getLast_singleton,
    List.getLast_append_of_ne_nil _ hB, List.getLast_append_of_ne_nil _ hA,
    hA_h, hA_l, hB_h, hB_l]
  ring

/-- `larcombeMapU` preserves `wordWeight A` for **every** matrix `A` over a commutative semiring. -/
@[simp]
theorem wordWeight_larcombeMapU {R : Type*} [CommSemiring R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) :
    wordWeight A (larcombeMapU hm z).1 = wordWeight A z.1 := by
  have h := wordWeight_larcombeMapT A hm (larcombeMapU hm z)
  rw [larcombeMapT_larcombeMapU] at h
  exact h.symm

/-- `larcombeWordEquiv` preserves `wordWeight A` for **every** matrix `A` over a commutative
semiring. -/
theorem wordWeight_larcombeWordEquiv {R : Type*} [CommSemiring R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hm : 1 ≤ m) (i : Fin n) (hi : (i : ℕ) + 1 < n)
    (w : leftPrefixWords n m i hi) :
    wordWeight A (larcombeWordEquiv n m hm i hi w).1 = wordWeight A w.1 :=
  wordWeight_larcombeMapT A hm w

end Bijection

/-! ### 6. Explicit three-regime subword decompositions and source discrepancy witnesses -/

section CaseDecompositions

private lemma eq_singleton_of_length_one_head {α : Type*} {L : List α} (hL : L ≠ [])
    (hlen : L.length = 1) {a : α} (hh : L.head hL = a) : L = [a] := by
  rcases L with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> simp_all

private lemma exists_cons_append_singleton_of_two_le_length {α : Type*} {L : List α}
    (hL : L ≠ []) (h2 : 2 ≤ L.length) {a b : α} (hh : L.head hL = a) (hl : L.getLast hL = b) :
    ∃ u : List α, u.length = L.length - 2 ∧ L = [a] ++ u ++ [b] := by
  cases L with
  | nil => contradiction
  | cons x rest =>
    have hrest : rest ≠ [] := by intro h; simp [h] at h2
    simp only [List.head_cons] at hh
    rw [List.getLast_cons hrest] at hl
    subst x; subst b
    exact ⟨rest.dropLast, by simp,
      by simpa using congrArg (a :: ·) (List.dropLast_append_getLast hrest).symm⟩

/-- Forward map `larcombeMapT` in the boundary regime `firstDownIdx hm w = 1` with `m = 1`:
`w = [i, i', i]` maps to `[i', i, i']`. -/
theorem larcombeMapT_case_one_eq_one {n : ℕ} {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n 1 i hi) (hk : firstDownIdx (le_refl 1) w = 1) :
    w.1 = [i, adjSucc i hi, i] ∧
      (larcombeMapT (le_refl 1) w).1 = [adjSucc i hi, i, adjSucc i hi] := by
  obtain ⟨A_seg, B_seg, hA, hB, hw_eq, hz_eq, hA_l, hB_l, hA_h, _, hB_h, _, _⟩ :=
    exists_left_segments (le_refl 1) w
  rw [eq_singleton_of_length_one_head hA (by omega) hA_h,
    eq_singleton_of_length_one_head hB (by omega) hB_h] at hw_eq hz_eq
  exact ⟨hw_eq, hz_eq⟩

/-- Forward map `larcombeMapT` in the first boundary regime `firstDownIdx hm w = 1` for `2 ≤ m`:
`w = [i, i', i] ++ u ++ [i]` maps to `[i', i] ++ u ++ [i, i']` for a word `u` of length `m - 2`. -/
theorem larcombeMapT_case_one_of_two_le {n m : ℕ} (hm : 1 ≤ m) (h2 : 2 ≤ m)
    {i : Fin n} {hi : (i : ℕ) + 1 < n} (w : leftPrefixWords n m i hi)
    (hk : firstDownIdx hm w = 1) :
    ∃ u : List (Fin n), u.length = m - 2 ∧
      w.1 = [i, adjSucc i hi, i] ++ u ++ [i] ∧
      (larcombeMapT hm w).1 = [adjSucc i hi, i] ++ u ++ [i, adjSucc i hi] := by
  obtain ⟨A_seg, B_seg, hA, hB, hw_eq, hz_eq, hA_l, hB_l, hA_h, _, hB_h, hB_lt, _⟩ :=
    exists_left_segments hm w
  have hA_eq := eq_singleton_of_length_one_head hA (by omega) hA_h
  obtain ⟨u, hu_l, hB_eq⟩ :=
    exists_cons_append_singleton_of_two_le_length hB (by omega) hB_h hB_lt
  refine ⟨u, by omega, ?_, ?_⟩
  · rw [hw_eq, hA_eq, hB_eq]; simp
  · rw [hz_eq, hA_eq, hB_eq]; simp

/-- Forward map `larcombeMapT` in the final-step boundary regime `firstDownIdx hm w = m` for
`2 ≤ m`: `w = [i, i'] ++ u ++ [i', i]` maps to `[i', i, i'] ++ u ++ [i']` for a word `u` of length
`m - 2`. -/
theorem larcombeMapT_case_two {n m : ℕ} (hm : 1 ≤ m) (h2 : 2 ≤ m)
    {i : Fin n} {hi : (i : ℕ) + 1 < n} (w : leftPrefixWords n m i hi)
    (hk : firstDownIdx hm w = m) :
    ∃ u : List (Fin n), u.length = m - 2 ∧
      w.1 = [i, adjSucc i hi] ++ u ++ [adjSucc i hi, i] ∧
      (larcombeMapT hm w).1 = [adjSucc i hi, i, adjSucc i hi] ++ u ++ [adjSucc i hi] := by
  obtain ⟨A_seg, B_seg, hA, hB, hw_eq, hz_eq, hA_l, hB_l, hA_h, hA_lt, hB_h, _, _⟩ :=
    exists_left_segments hm w
  obtain ⟨u, hu_l, hA_eq⟩ :=
    exists_cons_append_singleton_of_two_le_length hA (by omega) hA_h hA_lt
  have hB_eq := eq_singleton_of_length_one_head hB (by omega) hB_h
  refine ⟨u, by omega, ?_, ?_⟩
  · rw [hw_eq, hA_eq, hB_eq]; simp
  · rw [hz_eq, hA_eq, hB_eq]; simp

/-- Forward map `larcombeMapT` in the interior crossing regime `1 < firstDownIdx hm w < m`:
`w = [i, i'] ++ u ++ [i', i] ++ v ++ [i]` maps to `[i', i] ++ v ++ [i, i'] ++ u ++ [i']` with
`u.length + v.length = m - 3`. -/
theorem larcombeMapT_case_three {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (w : leftPrefixWords n m i hi) (hk1 : 1 < firstDownIdx hm w) (hkm : firstDownIdx hm w < m) :
    ∃ u v : List (Fin n), u.length + v.length = m - 3 ∧
      w.1 = [i, adjSucc i hi] ++ u ++ [adjSucc i hi, i] ++ v ++ [i] ∧
      (larcombeMapT hm w).1 =
        [adjSucc i hi, i] ++ v ++ [i, adjSucc i hi] ++ u ++ [adjSucc i hi] := by
  obtain ⟨A_seg, B_seg, hA, hB, hw_eq, hz_eq, hA_l, hB_l, hA_h, hA_lt, hB_h, hB_lt, _⟩ :=
    exists_left_segments hm w
  obtain ⟨u, hu_l, hA_eq⟩ :=
    exists_cons_append_singleton_of_two_le_length hA (by omega) hA_h hA_lt
  obtain ⟨v, hv_l, hB_eq⟩ :=
    exists_cons_append_singleton_of_two_le_length hB (by omega) hB_h hB_lt
  refine ⟨u, v, by omega, ?_, ?_⟩
  · rw [hw_eq, hA_eq, hB_eq]; simp
  · rw [hz_eq, hA_eq, hB_eq]; simp

/-- Inverse map `larcombeMapU` in the final-step boundary regime `lastUpIdx hm z = 1` with `m = 1`:
`z = [i', i, i']` maps to `[i, i', i]`. -/
theorem larcombeMapU_case_one_eq_one {n : ℕ} {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n 1 i hi) (hr : lastUpIdx (le_refl 1) z = 1) :
    z.1 = [adjSucc i hi, i, adjSucc i hi] ∧
      (larcombeMapU (le_refl 1) z).1 = [i, adjSucc i hi, i] := by
  obtain ⟨A_seg, B_seg, hA, hB, hz_eq, hw_eq, hB_l, hA_l, hA_h, _, hB_h, _, _⟩ :=
    exists_right_segments (le_refl 1) z
  rw [eq_singleton_of_length_one_head hB (by omega) hB_h,
    eq_singleton_of_length_one_head hA (by omega) hA_h] at hz_eq hw_eq
  exact ⟨hz_eq, hw_eq⟩

/-- Inverse map `larcombeMapU` in the final-step boundary regime `lastUpIdx hm z = m` for `2 ≤ m`:
`z = [i', i] ++ u ++ [i, i']` maps to `[i, i', i] ++ u ++ [i]` for a word `u` of length `m - 2`. -/
theorem larcombeMapU_case_one_of_two_le {n m : ℕ} (hm : 1 ≤ m) (h2 : 2 ≤ m)
    {i : Fin n} {hi : (i : ℕ) + 1 < n} (z : rightPrefixWords n m i hi)
    (hr : lastUpIdx hm z = m) :
    ∃ u : List (Fin n), u.length = m - 2 ∧
      z.1 = [adjSucc i hi, i] ++ u ++ [i, adjSucc i hi] ∧
      (larcombeMapU hm z).1 = [i, adjSucc i hi, i] ++ u ++ [i] := by
  obtain ⟨A_seg, B_seg, hA, hB, hz_eq, hw_eq, hB_l, hA_l, hA_h, _, hB_h, hB_lt, _⟩ :=
    exists_right_segments hm z
  obtain ⟨u, hu_l, hB_eq⟩ :=
    exists_cons_append_singleton_of_two_le_length hB (by omega) hB_h hB_lt
  have hA_eq := eq_singleton_of_length_one_head hA (by omega) hA_h
  refine ⟨u, by omega, ?_, ?_⟩
  · rw [hz_eq, hB_eq, hA_eq]; simp
  · rw [hw_eq, hA_eq, hB_eq]; simp

/-- Inverse map `larcombeMapU` in the initial-step boundary regime `lastUpIdx hm z = 1` for
`2 ≤ m`: `z = [i', i, i'] ++ u ++ [i']` maps to `[i, i'] ++ u ++ [i', i]` for a word `u` of length
`m - 2`. -/
theorem larcombeMapU_case_two {n m : ℕ} (hm : 1 ≤ m) (h2 : 2 ≤ m)
    {i : Fin n} {hi : (i : ℕ) + 1 < n} (z : rightPrefixWords n m i hi)
    (hr : lastUpIdx hm z = 1) :
    ∃ u : List (Fin n), u.length = m - 2 ∧
      z.1 = [adjSucc i hi, i, adjSucc i hi] ++ u ++ [adjSucc i hi] ∧
      (larcombeMapU hm z).1 = [i, adjSucc i hi] ++ u ++ [adjSucc i hi, i] := by
  obtain ⟨A_seg, B_seg, hA, hB, hz_eq, hw_eq, hB_l, hA_l, hA_h, hA_lt, hB_h, _, _⟩ :=
    exists_right_segments hm z
  have hB_eq := eq_singleton_of_length_one_head hB (by omega) hB_h
  obtain ⟨u, hu_l, hA_eq⟩ :=
    exists_cons_append_singleton_of_two_le_length hA (by omega) hA_h hA_lt
  refine ⟨u, by omega, ?_, ?_⟩
  · rw [hz_eq, hB_eq, hA_eq]; simp
  · rw [hw_eq, hA_eq, hB_eq]; simp

/-- Inverse map `larcombeMapU` in the interior crossing regime `1 < lastUpIdx hm z < m`:
`z = [i', i] ++ v ++ [i, i'] ++ u ++ [i']` maps to `[i, i'] ++ u ++ [i', i] ++ v ++ [i]` with
`u.length + v.length = m - 3`. -/
theorem larcombeMapU_case_three {n m : ℕ} (hm : 1 ≤ m) {i : Fin n} {hi : (i : ℕ) + 1 < n}
    (z : rightPrefixWords n m i hi) (hr1 : 1 < lastUpIdx hm z) (hrm : lastUpIdx hm z < m) :
    ∃ u v : List (Fin n), u.length + v.length = m - 3 ∧
      z.1 = [adjSucc i hi, i] ++ v ++ [i, adjSucc i hi] ++ u ++ [adjSucc i hi] ∧
      (larcombeMapU hm z).1 = [i, adjSucc i hi] ++ u ++ [adjSucc i hi, i] ++ v ++ [i] := by
  obtain ⟨A_seg, B_seg, hA, hB, hz_eq, hw_eq, hB_l, hA_l, hA_h, hA_lt, hB_h, hB_lt, _⟩ :=
    exists_right_segments hm z
  obtain ⟨v, hv_l, hB_eq⟩ :=
    exists_cons_append_singleton_of_two_le_length hB (by omega) hB_h hB_lt
  obtain ⟨u, hu_l, hA_eq⟩ :=
    exists_cons_append_singleton_of_two_le_length hA (by omega) hA_h hA_lt
  refine ⟨u, v, by omega, ?_, ?_⟩
  · rw [hz_eq, hB_eq, hA_eq]; simp
  · rw [hw_eq, hA_eq, hB_eq]; simp

/-- Boundary-exponent witness for `rightPrefixWords`: for `n = 2, i = 0, m = 2`, the legal word
`z = [1, 0, 0, 1] ∈ rightPrefixWords 2 2 0` has `lastUpIdx = 2` (`= m`) and length `4`
(`z ≠ [1, 0, 1]`), whereas the 3-letter word `[1, 0, 1]` belongs to `rightPrefixWords 2 1 0`
(`m = 1`). -/
theorem erratum_larcombeMapU_case_one_m_two_ne_three_letter :
    ∃ hz : ([1, 0, 0, 1] : List (Fin 2)) ∈ rightPrefixWords 2 2 0 (by decide),
      lastUpIdx (by decide) ⟨[1, 0, 0, 1], hz⟩ = 2 ∧
        ([1, 0, 0, 1] : List (Fin 2)).length = 4 ∧
        ([1, 0, 0, 1] : List (Fin 2)) ≠ [1, 0, 1] ∧
        ([1, 0, 1] : List (Fin 2)) ∉ rightPrefixWords 2 2 0 (by decide) ∧
        ([1, 0, 1] : List (Fin 2)) ∈ rightPrefixWords 2 1 0 (by decide) := by
  refine ⟨by decide, ?_, rfl, by decide, by decide, by decide⟩
  rw [lastUpIdx_def, Finset.max'_eq_iff]
  decide

/-- Interior-crossing subword length witness for `leftPrefixWords`: for `n = 2, i = 0, m = 3`,
`w = [0, 1, 1, 0, 0] ∈ leftPrefixWords 2 3 0` has interior crossing index `firstDownIdx = 2`
(`1 < 2 < 3`), and every decomposition `w = [0, 1] ++ u ++ [1, 0] ++ v ++ [0]` satisfies
`u.length + v.length = 0 = 3 - 3 ≠ 3 - 2`. -/
theorem erratum_case_three_subword_length_sum :
    ∃ hw : ([0, 1, 1, 0, 0] : List (Fin 2)) ∈ leftPrefixWords 2 3 0 (by decide),
      firstDownIdx (by decide) ⟨[0, 1, 1, 0, 0], hw⟩ = 2 ∧
        ∀ u v : List (Fin 2),
          ([0, 1, 1, 0, 0] : List (Fin 2)) = [0, 1] ++ u ++ [1, 0] ++ v ++ [0] →
            u.length + v.length = 0 ∧ u.length + v.length ≠ 3 - 2 := by
  refine ⟨by decide, ?_, fun u v huv ↦ ?_⟩
  · rw [firstDownIdx_def, Finset.min'_eq_iff]; decide
  · have hlen := congrArg List.length huv
    simp at hlen; omega

end CaseDecompositions

/-! ### 7. The Larcombe–Fennessey tridiagonal theorem, specializations, and witnesses -/

section LarcombeFennessey

/-- **Larcombe–Fennessey Tridiagonal Power Invariance Theorem (positive powers).** For every
`n × n` tridiagonal matrix `A` over a commutative semiring `R`, every `i : Fin n` with
`(i : ℕ) + 1 < n`, and every `1 ≤ m`,
`A i (i + 1) * (A ^ m) (i + 1) i = A (i + 1) i * (A ^ m) i (i + 1)`. -/
theorem larcombe_fennessey_tridiagonal_invariance_of_one_le {R : Type*} [CommSemiring R]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal)
    (i : Fin n) (hi : (i : ℕ) + 1 < n) {m : ℕ} (hm : 1 ≤ m) :
    A i ⟨(i : ℕ) + 1, hi⟩ * (A ^ m) ⟨(i : ℕ) + 1, hi⟩ i =
      A ⟨(i : ℕ) + 1, hi⟩ i * (A ^ m) i ⟨(i : ℕ) + 1, hi⟩ := by
  change A i (adjSucc i hi) * (A ^ m) (adjSucc i hi) i =
    A (adjSucc i hi) i * (A ^ m) i (adjSucc i hi)
  rw [← sum_wordWeight_leftPrefixWords hA m i hi,
    ← sum_wordWeight_rightPrefixWords hA m i hi,
    ← Finset.sum_coe_sort (leftPrefixWords n m i hi),
    ← Finset.sum_coe_sort (rightPrefixWords n m i hi)]
  exact Fintype.sum_equiv (larcombeWordEquiv n m hm i hi)
    (fun w ↦ wordWeight A w.1) (fun z ↦ wordWeight A z.1)
    (fun w ↦ (wordWeight_larcombeWordEquiv A hm i hi w).symm)

/-- **Larcombe–Fennessey Tridiagonal Power Invariance Theorem (all natural exponents).** For every
`n × n` tridiagonal matrix `A` over a commutative semiring `R`, every `i : Fin n` with
`(i : ℕ) + 1 < n`, and every `m : ℕ`,
`A i (i + 1) * (A ^ m) (i + 1) i = A (i + 1) i * (A ^ m) i (i + 1)`. -/
theorem larcombe_fennessey_tridiagonal_invariance {R : Type*} [CommSemiring R]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTridiagonal)
    (i : Fin n) (hi : (i : ℕ) + 1 < n) (m : ℕ) :
    A i ⟨(i : ℕ) + 1, hi⟩ * (A ^ m) ⟨(i : ℕ) + 1, hi⟩ i =
      A ⟨(i : ℕ) + 1, hi⟩ i * (A ^ m) i ⟨(i : ℕ) + 1, hi⟩ := by
  cases m with
  | zero =>
    have hne : (⟨(i : ℕ) + 1, hi⟩ : Fin n) ≠ i := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    simp [pow_zero, hne, hne.symm]
  | succ m =>
    exact larcombe_fennessey_tridiagonal_invariance_of_one_le hA i hi (Nat.succ_pos m)

/-- Specialization of `larcombe_fennessey_tridiagonal_invariance` to the canonical parameterized
tridiagonal matrix `Matrix.tridiagonalMatrix a b c n`, simplifying the adjacent entries to the
superdiagonal `c i` and subdiagonal `a i`. -/
theorem larcombe_fennessey_tridiagonalMatrix {R : Type*} [CommSemiring R]
    (a b c : ℕ → R) {n : ℕ} (i : Fin n) (hi : (i : ℕ) + 1 < n) (m : ℕ) :
    c i * (Matrix.tridiagonalMatrix a b c n ^ m) ⟨(i : ℕ) + 1, hi⟩ i =
      a i * (Matrix.tridiagonalMatrix a b c n ^ m) i ⟨(i : ℕ) + 1, hi⟩ := by
  have hid := larcombe_fennessey_tridiagonal_invariance
    (Matrix.isTridiagonal_tridiagonalMatrix a b c n) i hi m
  have hsuper : Matrix.tridiagonalMatrix a b c n i ⟨(i : ℕ) + 1, hi⟩ = c i := by
    rw [Matrix.tridiagonalMatrix_apply]; simp
  have hsub : Matrix.tridiagonalMatrix a b c n ⟨(i : ℕ) + 1, hi⟩ i = a i := by
    rw [Matrix.tridiagonalMatrix_apply]; simp; omega
  rwa [hsuper, hsub] at hid

/-- Generic `n × n` tridiagonal matrix over the polynomial ring `MvPolynomial (Fin n × Fin n) ℤ`
whose main, subdiagonal, and superdiagonal entries are distinct commuting indeterminates `X (i, j)`
and all other entries vanish. -/
noncomputable def genericTridiagMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℤ) :=
  Matrix.of fun i j ↦ if IsTridiagStep i j then MvPolynomial.X (i, j) else 0

/-- Definitional equation for `genericTridiagMatrix`. -/
theorem genericTridiagMatrix_def (n : ℕ) :
    genericTridiagMatrix n =
      Matrix.of fun i j ↦ if IsTridiagStep i j then MvPolynomial.X (i, j) else 0 := rfl

@[simp, grind =]
theorem genericTridiagMatrix_apply {n : ℕ} (i j : Fin n) :
    genericTridiagMatrix n i j =
      if IsTridiagStep i j then MvPolynomial.X (i, j) else 0 := rfl

/-- `genericTridiagMatrix n` satisfies `Matrix.IsTridiagonal`. -/
@[simp]
theorem isTridiagonal_genericTridiagMatrix (n : ℕ) :
    (genericTridiagMatrix n).IsTridiagonal := by
  refine Matrix.isTridiagonal_iff.mpr fun i j hij ↦ ?_
  rw [genericTridiagMatrix_apply, ite_eq_right_iff]
  intro hstep; rw [isTridiagStep_iff] at hstep; omega

/-- **Generic Multivariate Polynomial Larcombe–Fennessey Identity.** Over
`MvPolynomial (Fin n × Fin n) ℤ`, `X (i, i + 1) * (genericTridiagMatrix n ^ m) (i + 1) i` equals
`X (i + 1, i) * (genericTridiagMatrix n ^ m) i (i + 1)`. -/
theorem larcombe_fennessey_genericTridiagMatrix (n : ℕ) (i : Fin n) (hi : (i : ℕ) + 1 < n)
    (m : ℕ) :
    MvPolynomial.X (i, ⟨(i : ℕ) + 1, hi⟩) *
        (genericTridiagMatrix n ^ m) ⟨(i : ℕ) + 1, hi⟩ i =
      MvPolynomial.X (⟨(i : ℕ) + 1, hi⟩, i) *
        (genericTridiagMatrix n ^ m) i ⟨(i : ℕ) + 1, hi⟩ := by
  have hid := larcombe_fennessey_tridiagonal_invariance
    (isTridiagonal_genericTridiagMatrix n) i hi m
  have hsuper : genericTridiagMatrix n i ⟨(i : ℕ) + 1, hi⟩ =
      MvPolynomial.X (i, ⟨(i : ℕ) + 1, hi⟩) := by
    have hs : IsTridiagStep i ⟨(i : ℕ) + 1, hi⟩ := isTridiagStep_adjSucc_right i hi
    rw [genericTridiagMatrix_apply]; split_ifs; rfl
  have hsub : genericTridiagMatrix n ⟨(i : ℕ) + 1, hi⟩ i =
      MvPolynomial.X (⟨(i : ℕ) + 1, hi⟩, i) := by
    have hs : IsTridiagStep ⟨(i : ℕ) + 1, hi⟩ i := isTridiagStep_adjSucc_left i hi
    rw [genericTridiagMatrix_apply]; split_ifs; rfl
  rwa [hsuper, hsub] at hid

/-- Concrete `4 × 4` asymmetric tridiagonal integer matrix with subdiagonal `(2, 3, 4)`, main
diagonal `(1, 2, 3, 4)`, and superdiagonal `(3, 5, 7)`. -/
def asymmetricTridiagWitness : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.tridiagonalMatrix (fun j ↦ (j : ℤ) + 2) (fun i ↦ (i : ℤ) + 1)
    (fun i ↦ 2 * (i : ℤ) + 3) 4

/-- Definitional equation for `asymmetricTridiagWitness`. -/
theorem asymmetricTridiagWitness_def :
    asymmetricTridiagWitness =
      Matrix.tridiagonalMatrix (fun j ↦ (j : ℤ) + 2) (fun i ↦ (i : ℤ) + 1)
        (fun i ↦ 2 * (i : ℤ) + 3) 4 := rfl

/-- Non-vacuity witness on `Fin 4` at power `m = 4`: `asymmetricTridiagWitness` is tridiagonal and
genuinely asymmetric (`A.transpose ≠ A`), and for every adjacent index pair `i ∈ {0, 1, 2}` both
sides of the Larcombe–Fennessey identity are strictly nonzero and equal. -/
theorem asymmetricTridiagWitness_nonvacuity :
    asymmetricTridiagWitness.IsTridiagonal ∧
      asymmetricTridiagWitness.transpose ≠ asymmetricTridiagWitness ∧
      ∀ (i : Fin 4) (hi : (i : ℕ) + 1 < 4),
        asymmetricTridiagWitness i ⟨(i : ℕ) + 1, hi⟩ *
            (asymmetricTridiagWitness ^ 4) ⟨(i : ℕ) + 1, hi⟩ i ≠ 0 ∧
          asymmetricTridiagWitness i ⟨(i : ℕ) + 1, hi⟩ *
            (asymmetricTridiagWitness ^ 4) ⟨(i : ℕ) + 1, hi⟩ i =
          asymmetricTridiagWitness ⟨(i : ℕ) + 1, hi⟩ i *
            (asymmetricTridiagWitness ^ 4) i ⟨(i : ℕ) + 1, hi⟩ := by
  have htrid : asymmetricTridiagWitness.IsTridiagonal :=
    Matrix.isTridiagonal_tridiagonalMatrix _ _ _ 4
  have hnonzero : ∀ (i : Fin 4) (hi : (i : ℕ) + 1 < 4),
      asymmetricTridiagWitness i ⟨(i : ℕ) + 1, hi⟩ *
        (asymmetricTridiagWitness ^ 4) ⟨(i : ℕ) + 1, hi⟩ i ≠ 0 := by decide
  refine ⟨htrid, ?_, fun i hi ↦
    ⟨hnonzero i hi, larcombe_fennessey_tridiagonal_invariance htrid i hi 4⟩⟩
  intro hsymm
  have h01 := congrFun (congrFun hsymm 0) 1
  revert h01; decide

/-- Explicit `3 × 3` non-tridiagonal integer matrix with `A 0 1 = 1`, `A 1 0 = 1`, `A 1 2 = 1`,
`A 2 0 = 1`, and `0` elsewhere, violating the Larcombe–Fennessey relation at `i = 0, m = 2`. -/
def nonTridiagWitness : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

/-- Definitional equation for `nonTridiagWitness`. -/
theorem nonTridiagWitness_def :
    nonTridiagWitness =
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
        then 1 else 0 := rfl

/-- At `i = 0` and `m = 2`, `nonTridiagWitness` satisfies `A 0 1 ≠ 0` and `A 1 0 ≠ 0` yet
`A 0 1 * (A ^ 2) 1 0 ≠ A 1 0 * (A ^ 2) 0 1`. -/
theorem nonTridiagWitness_larcombe_ne :
    ¬ nonTridiagWitness.IsTridiagonal ∧
      nonTridiagWitness 0 1 ≠ 0 ∧
      nonTridiagWitness 1 0 ≠ 0 ∧
      nonTridiagWitness 0 1 * (nonTridiagWitness ^ 2) 1 0 ≠
        nonTridiagWitness 1 0 * (nonTridiagWitness ^ 2) 0 1 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro hA
  have h20 := Matrix.isTridiagonal_iff.mp hA 2 0 (Or.inr (by decide))
  revert h20; decide

/-- Hypothesis-sharpness theorem: `Matrix.IsTridiagonal` cannot be omitted in
`larcombe_fennessey_tridiagonal_invariance` for `n = 3`. -/
theorem exists_not_isTridiagonal_larcombe_ne :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ,
      ¬ A.IsTridiagonal ∧ A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧
        A 0 1 * (A ^ 2) 1 0 ≠ A 1 0 * (A ^ 2) 0 1 :=
  ⟨nonTridiagWitness, nonTridiagWitness_larcombe_ne⟩

end LarcombeFennessey

end Papers.arxiv_2107_13092
