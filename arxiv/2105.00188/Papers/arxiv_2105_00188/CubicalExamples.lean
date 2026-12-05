module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2105_00188.LRMultisemigroup
public import Papers.arxiv_2105_00188.AlgebraExamples

/-!
# Higher-Dimensional Examples: Precubical Sets and Shuffle Words

This module formalizes the precubical-set example in Section 9 of Uli Fahrenberg, Christian
Johnsen, Georg Struth, and Krzysztof Ziemiański, *$\ell r$-Multisemigroups and Modal Convolution
Algebras* (`arXiv:2105.00188v1`), under standard Lean axioms:

1. **Precubical sets and iterated face maps**: `PrecubicalSet`, the surviving-coordinate
   embedding `PrecubicalSet.surviveEmb`, iterated face maps `PrecubicalSet.iterFace`, and the
   cubical composition and commutation laws `PrecubicalSet.iterFace_comp_same` and
   `PrecubicalSet.iterFace_comp_comm`.
2. **Total cube $\ell r$-multisemigroup**: `TotalCube X` equipped with `TotalCube.instMultimagma`,
   `TotalCube.instLRMultimagma`, `TotalCube.instMultisemigroup`, and
   `TotalCube.instLRMultisemigroup`.
3. **Counterexamples**: the truncated precubical set `truncatedPrecubical` witnessing failure of
   partiality (`exists_totalCube_not_isPartialOp`) and locality (`exists_totalCube_not_isLRLocal`).
4. **Length-indexed words and shuffle**: `wordPrecubicalSet α` and the $\ell r$-multimagma
   isomorphism `totalCubeWordEquivShuffle α : TotalCube (wordPrecubicalSet α) ≃ ShuffleWord α`.

## Main declarations

- `Papers.arxiv_2105_00188.PrecubicalSet`, `PrecubicalSet.surviveEmb`,
  `PrecubicalSet.iterFace`, `PrecubicalSet.iterFace_comp_same`,
  `PrecubicalSet.iterFace_comp_comm`.
- `Papers.arxiv_2105_00188.TotalCube`, `TotalCube.instLRMultisemigroup`,
  `exists_totalCube_not_isPartialOp`, `exists_totalCube_not_isLRLocal`.
- `Papers.arxiv_2105_00188.wordPrecubicalSet`, `totalCubeWordEquivShuffle`,
  `totalCubeWordEquivShuffle_isLRMultimagmaHom`,
  `totalCubeWordEquivShuffle_symm_isLRMultimagmaHom`.

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`):
  - Section 9: Example (Precubical sets, lines 2384–2422).

## Formalization Notes

None in this module; see `Papers/arxiv_2105_00188/README.md`.
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)

universe u

/-! ### 1. Precubical Sets and Iterated Face Maps -/

/-- A precubical set `X`: a graded family `cube : ℕ → Type u` with face maps
`d^ε_i : X_{n+1} → X_n` (`ε : Bool`, `i : Fin (n + 1)`) satisfying the cubical identity
`d^ε_i (d^η_{j+1} x) = d^η_j (d^ε_i x)` for `i ≤ j`. -/
structure PrecubicalSet : Type (u + 1) where
  /-- Type of `n`-cubes `X_n`. -/
  cube : ℕ → Type u
  /-- Face map `d^ε_i : X_{n+1} → X_n` (`false` = `0`, `true` = `1`). -/
  face : ∀ {n : ℕ}, Bool → Fin (n + 1) → cube (n + 1) → cube n
  /-- Cubical identity `d^ε_i (d^η_{j+1} x) = d^η_j (d^ε_i x)` for `i ≤ j`. -/
  face_face : ∀ {n : ℕ} {i j : Fin (n + 1)}, i ≤ j → ∀ (ε η : Bool) (x : cube (n + 2)),
    face ε i (face η j.succ x) = face η j (face ε i.castSucc x)

namespace PrecubicalSet

/-- Canonical order-preserving embedding of surviving coordinates `Fin (n - |B|) ↪o Fin n`
enumerating `Bᶜ` in increasing order. -/
def surviveEmb {n : ℕ} (B : Finset (Fin n)) : Fin (n - B.card) ↪o Fin n :=
  Bᶜ.orderEmbOfFin (by simp [Finset.card_compl])

@[simp]
theorem surviveEmb_mem_compl {n : ℕ} (B : Finset (Fin n)) (i : Fin (n - B.card)) :
    surviveEmb B i ∉ B :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Bᶜ (by simp [Finset.card_compl]) i)

@[simp]
theorem range_surviveEmb {n : ℕ} (B : Finset (Fin n)) :
    Set.range (surviveEmb B) = (Bᶜ : Finset (Fin n)) :=
  Finset.range_orderEmbOfFin Bᶜ (by simp [Finset.card_compl])

@[simp]
theorem map_surviveEmb_univ {n : ℕ} (B : Finset (Fin n)) :
    Finset.univ.map (surviveEmb B).toEmbedding = Bᶜ :=
  Finset.map_orderEmbOfFin_univ Bᶜ (by simp [Finset.card_compl])

section IterFaceHelpers

private def sortVals {n : ℕ} (A : Finset (Fin n)) : List ℕ :=
  (A.sort (· ≤ ·)).map Fin.val

private lemma sortVals_length {n : ℕ} (A : Finset (Fin n)) : (sortVals A).length = A.card := by
  simp [sortVals]

private lemma sortVals_pairwise {n : ℕ} (A : Finset (Fin n)) : (sortVals A).Pairwise (· < ·) :=
  (A.sortedLT_sort).pairwise.map _ fun _ _ h ↦ h

private lemma sortVals_lt {n : ℕ} (A : Finset (Fin n)) : ∀ a ∈ sortVals A, a < n := by
  intro a ha; rcases List.mem_map.mp ha with ⟨i, _, rfl⟩; exact i.2

private lemma mem_sortVals_iff {n : ℕ} (A : Finset (Fin n)) {k : ℕ} (hk : k < n) :
    k ∈ sortVals A ↔ ⟨k, hk⟩ ∈ A := by
  simp only [sortVals, List.mem_map, Finset.mem_sort]
  exact ⟨fun ⟨i, hi, hik⟩ ↦ by cases i; simp only at hik; subst hik; exact hi,
    fun h ↦ ⟨⟨k, hk⟩, h, rfl⟩⟩

private lemma list_eq_of_pairwise_lt {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact absurd ((hmem b).mpr (by simp)) (by simp)
  | cons a l₁' ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (by simp)) (by simp)
    | cons b l₂' =>
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp (by simp)) with h | h
        · exact h
        · have hba : b < a := (List.pairwise_cons.mp h₂).1 a h
          rcases List.mem_cons.mp ((hmem b).mpr (by simp)) with h' | h'
          · exact h'.symm
          · exact absurd hba (Nat.not_lt_of_gt ((List.pairwise_cons.mp h₁).1 b h'))
      subst hab
      refine congrArg (a :: ·)
        (ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 fun x ↦ ?_)
      have hx := hmem x
      simp only [List.mem_cons] at hx
      refine ⟨fun hx1 ↦ ?_, fun hx2 ↦ ?_⟩
      · have hne : x ≠ a := Nat.ne_of_gt ((List.pairwise_cons.mp h₁).1 x hx1)
        exact (hx.mp (Or.inr hx1)).elim (fun h ↦ absurd h hne) id
      · have hne : x ≠ a := Nat.ne_of_gt ((List.pairwise_cons.mp h₂).1 x hx2)
        exact (hx.mpr (Or.inr hx2)).elim (fun h ↦ absurd h hne) id

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: l => if x < a then x :: a :: l else if x = a then a :: l else a :: insertSorted x l

private lemma mem_insertSorted {x y : ℕ} {l : List ℕ} :
    y ∈ insertSorted x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons a l' ih =>
    simp only [insertSorted]
    split_ifs with h1 h2
    · simp [List.mem_cons]
    · subst h2; simp [List.mem_cons, eq_comm]
    · simp [List.mem_cons, ih, or_left_comm]

private lemma length_insertSorted {x : ℕ} {l : List ℕ} (hx : x ∉ l) :
    (insertSorted x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons a l' ih =>
    have hxa : x ≠ a := fun h ↦ hx (by simp [h])
    simp only [insertSorted]; by_cases h1 : x < a
    · simp [h1]
    · simp [h1, hxa, ih fun h ↦ hx (by simp [h])]

private lemma pairwise_insertSorted {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (insertSorted x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a l' ih =>
    simp only [insertSorted]; split_ifs with h1 h2
    · exact List.pairwise_cons.mpr ⟨fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact h1
        · exact Nat.lt_trans h1 ((List.pairwise_cons.mp hl).1 b hb'), hl⟩
    · exact hl
    · have hax : a < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
      refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ih (List.pairwise_cons.mp hl).2⟩
      rcases mem_insertSorted.mp hb with rfl | hb'
      · exact hax
      · exact (List.pairwise_cons.mp hl).1 b hb'

private lemma countP_insertSorted_lt {x b : ℕ} {l : List ℕ} (hx : x ∉ l) :
    (insertSorted x l).countP (· < b) = l.countP (· < b) + (if x < b then 1 else 0) := by
  induction l with
  | nil => simp [insertSorted]
  | cons a l' ih =>
    have hxa : x ≠ a := fun h ↦ hx (by simp [h])
    have hx' : x ∉ l' := fun h ↦ hx (by simp [h])
    simp only [insertSorted]; by_cases h1 : x < a
    · simp only [h1, ↓reduceIte, List.countP_cons, decide_eq_true_eq]
    · simp only [h1, hxa, ↓reduceIte, List.countP_cons, decide_eq_true_eq, ih hx']
      split_ifs <;> omega

private def mergeSorted : List ℕ → List ℕ → List ℕ
  | [], l₂ => l₂
  | x :: l₁, l₂ => insertSorted x (mergeSorted l₁ l₂)

private lemma mem_mergeSorted {x : ℕ} {l₁ l₂ : List ℕ} :
    x ∈ mergeSorted l₁ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by
  induction l₁ with
  | nil => simp [mergeSorted]
  | cons a l₁' ih => simp [mergeSorted, mem_insertSorted, ih, or_assoc]

private lemma pairwise_mergeSorted {l₁ l₂ : List ℕ} (h₂ : l₂.Pairwise (· < ·)) :
    (mergeSorted l₁ l₂).Pairwise (· < ·) := by
  induction l₁ with | nil => exact h₂ | cons _ _ ih => exact pairwise_insertSorted ih

private lemma length_mergeSorted {l₁ l₂ : List ℕ} (hl₁ : l₁.Pairwise (· < ·))
    (hdisj : ∀ x ∈ l₁, x ∉ l₂) :
    (mergeSorted l₁ l₂).length = l₁.length + l₂.length := by
  induction l₁ with
  | nil => simp [mergeSorted]
  | cons a l₁' ih =>
    have ha1 : a ∉ l₁' := fun h ↦ Nat.lt_irrefl a ((List.pairwise_cons.mp hl₁).1 a h)
    have ha_m : a ∉ mergeSorted l₁' l₂ := fun h ↦
      (mem_mergeSorted.mp h).elim ha1 (hdisj a (by simp))
    have ih' := ih (List.pairwise_cons.mp hl₁).2 fun x hx ↦ hdisj x (by simp [hx])
    simp only [mergeSorted, length_insertSorted ha_m, ih', List.length_cons]; omega

private def shiftUp : List ℕ → ℕ → ℕ
  | [], k => k
  | a :: l, k => if k < a then k else shiftUp l (k + 1)

private lemma le_shiftUp (l : List ℕ) (k : ℕ) : k ≤ shiftUp l k := by
  induction l generalizing k with
  | nil => exact le_rfl
  | cons a l' ih =>
    simp only [shiftUp]; split_ifs
    · exact le_rfl
    · exact Nat.le_trans (Nat.le_succ k) (ih (k + 1))

private lemma shiftUp_strictMono (l : List ℕ) : StrictMono (shiftUp l) := by
  intro k₁ k₂ hk
  induction l generalizing k₁ k₂ with
  | nil => exact hk
  | cons a l' ih =>
    simp only [shiftUp]; split_ifs with h1 h2 h2
    · exact hk
    · exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_succ a)
        (Nat.le_trans (Nat.succ_le_succ (Nat.le_of_not_lt h2)) (le_shiftUp l' (k₂ + 1))))
    · exact absurd (Nat.lt_trans hk h2) h1
    · exact ih (Nat.succ_lt_succ hk)

private lemma shiftUp_notMem {l : List ℕ} (hl : l.Pairwise (· < ·)) (k : ℕ) :
    shiftUp l k ∉ l := by
  induction l generalizing k with
  | nil => simp [shiftUp]
  | cons a l' ih =>
    simp only [shiftUp]; split_ifs with h
    · intro hmem
      rcases List.mem_cons.mp hmem with hka | hkl
      · exact absurd h (by omega)
      · exact absurd ((List.pairwise_cons.mp hl).1 k hkl) (by omega)
    · intro hmem
      rcases List.mem_cons.mp hmem with hka | hkl
      · have hle : a < shiftUp l' (k + 1) := Nat.lt_of_le_of_lt (Nat.le_of_not_lt h)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_shiftUp l' (k + 1)))
        exact absurd hka (Nat.ne_of_gt hle)
      · exact ih (List.pairwise_cons.mp hl).2 (k + 1) hkl

private lemma shiftUp_lt {l : List ℕ} {n : ℕ} (hb : ∀ a ∈ l, a < n) {k : ℕ}
    (hk : k < n - l.length) : shiftUp l k < n := by
  induction l generalizing k with
  | nil => simpa [shiftUp] using hk
  | cons a l' ih =>
    simp only [shiftUp]; split_ifs with h
    · exact Nat.lt_trans h (hb a (by simp))
    · refine ih (fun b hmem ↦ hb b (by simp [hmem])) ?_
      simp only [List.length_cons] at hk; omega

private lemma shiftUp_eq_of_forall_lt {l : List ℕ} {k : ℕ} (h : ∀ a ∈ l, k < a) :
    shiftUp l k = k := by
  cases l with | nil => rfl | cons a _ => simp [shiftUp, h a (by simp)]

private lemma countP_lt_eq_zero {a : ℕ} {l : List ℕ} (hl : (a :: l).Pairwise (· < ·)) {b : ℕ}
    (hb : b ≤ a) : (a :: l).countP (· < b) = 0 := by
  refine List.countP_eq_zero.mpr fun x hx ↦ ?_
  rcases List.mem_cons.mp hx with rfl | hx'
  · simp; omega
  · have := (List.pairwise_cons.mp hl).1 x hx'; simp; omega

private lemma countP_lt_le_sub {l : List ℕ} (hl : l.Pairwise (· < ·)) {a b : ℕ}
    (ha : ∀ x ∈ l, a < x) (hab : a < b) : l.countP (· < b) ≤ b - a - 1 := by
  induction l generalizing a with
  | nil => simp
  | cons u l' ih =>
    have hu : a < u := ha u (by simp)
    by_cases hub : u < b
    · have ih' := ih (List.pairwise_cons.mp hl).2 (List.pairwise_cons.mp hl).1 hub
      have hcp : (u :: l').countP (· < b) = 1 + l'.countP (· < b) := by simp [hub, Nat.add_comm]
      omega
    · have hzero := countP_lt_eq_zero hl (Nat.le_of_not_lt hub)
      omega

private lemma countP_lt_shiftUp {l : List ℕ} (hl : l.Pairwise (· < ·)) (k : ℕ) :
    l.countP (· < shiftUp l k) = shiftUp l k - k := by
  induction l generalizing k with
  | nil => simp [shiftUp]
  | cons a l' ih =>
    simp only [shiftUp]; split_ifs with h
    · rw [countP_lt_eq_zero hl h.le, Nat.sub_self]
    · have ha : a < shiftUp l' (k + 1) := Nat.lt_of_le_of_lt (Nat.le_of_not_lt h)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (le_shiftUp l' (k + 1)))
      have ih' := ih (List.pairwise_cons.mp hl).2 (k + 1)
      have hle : k + 1 ≤ shiftUp l' (k + 1) := le_shiftUp l' (k + 1)
      simp only [List.countP_cons, decide_eq_true_eq, ha, ↓reduceIte]; omega

private lemma shiftUp_sub_countP {l : List ℕ} (hl : l.Pairwise (· < ·)) {j : ℕ} (hj : j ∉ l) :
    shiftUp l (j - l.countP (· < j)) = j := by
  induction l with
  | nil => simp [shiftUp]
  | cons a l' ih =>
    have hj_ne : j ≠ a := fun h ↦ hj (by simp [h])
    by_cases hja : j < a
    · rw [countP_lt_eq_zero hl hja.le, Nat.sub_zero, shiftUp, ite_eq_left_iff.mpr (by omega)]
    · have haj : a < j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hja) (Ne.symm hj_ne)
      have hle := countP_lt_le_sub (List.pairwise_cons.mp hl).2 (List.pairwise_cons.mp hl).1 haj
      have hcp : (a :: l').countP (· < j) = l'.countP (· < j) + 1 := by simp [haj]
      rw [hcp, shiftUp, ite_eq_right_iff.mpr (by omega)]
      have hsucc : j - (l'.countP (· < j) + 1) + 1 = j - l'.countP (· < j) := by omega
      rw [hsucc]
      exact ih (List.pairwise_cons.mp hl).2 fun h ↦ hj (by simp [h])

private lemma sub_countP_lt_iff {l : List ℕ} (hl : l.Pairwise (· < ·)) {x y : ℕ}
    (hx : x ∉ l) (hy : y ∉ l) :
    x - l.countP (· < x) < y - l.countP (· < y) ↔ x < y := by
  constructor
  · intro h; have hmono := shiftUp_strictMono l h
    rwa [shiftUp_sub_countP hl hx, shiftUp_sub_countP hl hy] at hmono
  · intro hxy; by_contra hnot
    have hle : y - l.countP (· < y) ≤ x - l.countP (· < x) := Nat.le_of_not_lt hnot
    have hmono := (shiftUp_strictMono l).monotone hle
    rw [shiftUp_sub_countP hl hx, shiftUp_sub_countP hl hy] at hmono
    exact absurd hxy (Nat.not_lt_of_ge hmono)

private lemma surviveEmb_val {n : ℕ} (B : Finset (Fin n)) (i : Fin (n - B.card)) :
    (surviveEmb B i).1 = shiftUp (sortVals B) i.1 := by
  let f : Fin (n - B.card) → Fin n := fun k ↦
    ⟨shiftUp (sortVals B) k.1, shiftUp_lt (sortVals_lt B) (by simp [sortVals_length])⟩
  have hf_mem : ∀ k, f k ∈ Bᶜ := fun k ↦ Finset.mem_compl.mpr fun hmem ↦
    shiftUp_notMem (sortVals_pairwise B) k.1 ((mem_sortVals_iff B (f k).2).mpr hmem)
  have hf_mono : StrictMono f := fun k₁ k₂ hk ↦
    Fin.mk_lt_mk.mpr (shiftUp_strictMono (sortVals B) (Fin.mk_lt_mk.mp hk))
  exact congrArg Fin.val
    (congrFun (Finset.orderEmbOfFin_unique (by simp [Finset.card_compl]) hf_mem hf_mono) i).symm

private lemma pairwise_lt_head_add_length_lt {a : ℕ} {l : List ℕ} {n : ℕ}
    (hl : (a :: l).Pairwise (· < ·)) (hb : ∀ x ∈ a :: l, x < n) : a + l.length < n := by
  induction l generalizing a with
  | nil => simpa using hb a (by simp)
  | cons b l' ih =>
    have hab : a < b := (List.pairwise_cons.mp hl).1 b (by simp)
    have hbl := ih (List.pairwise_cons.mp hl).2 fun x hx ↦ hb x (by simp [hx])
    simp only [List.length_cons]; omega

private def faceStep (X : PrecubicalSet.{u}) (ε : Bool) (i : ℕ) :
    (Σ k : ℕ, X.cube k) → (Σ k : ℕ, X.cube k)
  | ⟨0, x⟩ => ⟨0, x⟩
  | ⟨m + 1, x⟩ => if h : i < m + 1 then ⟨m, X.face ε ⟨i, h⟩ x⟩ else ⟨m + 1, x⟩

private lemma faceStep_succ (X : PrecubicalSet.{u}) (ε : Bool) {m : ℕ} (i : Fin (m + 1))
    (x : X.cube (m + 1)) :
    faceStep X ε i.1 ⟨m + 1, x⟩ = ⟨m, X.face ε i x⟩ := by
  simp only [faceStep, i.2, ↓reduceDIte]

private lemma faceStep_faceStep (X : PrecubicalSet.{u}) (ε η : Bool) {i j : ℕ} (hij : i < j)
    (p : Σ k : ℕ, X.cube k) (hj : j < p.1) :
    faceStep X ε i (faceStep X η j p) = faceStep X η (j - 1) (faceStep X ε i p) := by
  rcases p with ⟨n, x⟩; dsimp only at hj
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let i' : Fin (m + 1) := ⟨i, by omega⟩; let j' : Fin (m + 1) := ⟨j - 1, by omega⟩
  have hj_eq : j = j'.succ.1 := by simp [j']; omega
  conv_lhs => rw [hj_eq, faceStep_succ, show i = i'.1 from rfl, faceStep_succ]
  conv_rhs => rw [show i = i'.castSucc.1 from rfl, faceStep_succ,
    show j - 1 = j'.1 from rfl, faceStep_succ]
  exact congrArg (Sigma.mk m) (X.face_face (Nat.le_pred_of_lt hij) ε η x)

private def foldFace (X : PrecubicalSet.{u}) (ε : Bool) (l : List ℕ) (p : Σ k : ℕ, X.cube k) :
    Σ k : ℕ, X.cube k :=
  l.foldr (faceStep X ε) p

private lemma foldFace_dim (X : PrecubicalSet.{u}) (ε : Bool) {l : List ℕ}
    (hl : l.Pairwise (· < ·)) (p : Σ k : ℕ, X.cube k) (hb : ∀ a ∈ l, a < p.1) :
    (foldFace X ε l p).1 = p.1 - l.length := by
  induction l with
  | nil => simp [foldFace]
  | cons a l' ih =>
    have hlt := pairwise_lt_head_add_length_lt hl hb
    have hdim := ih (List.pairwise_cons.mp hl).2 fun x hx ↦ hb x (by simp [hx])
    change (faceStep X ε a (foldFace X ε l' p)).1 = p.1 - (l'.length + 1)
    have ha : a < (foldFace X ε l' p).1 := by rw [hdim]; omega
    rcases hq : foldFace X ε l' p with ⟨_ | m, v⟩
    · simp only [hq] at ha; exact absurd ha (Nat.not_lt_zero a)
    · simp only [hq] at ha hdim; simp only [faceStep, ha, ↓reduceDIte]; omega

private lemma faceStep_foldFace_same (X : PrecubicalSet.{u}) (ε : Bool) {l : List ℕ}
    (hl : l.Pairwise (· < ·)) (p : Σ k : ℕ, X.cube k) (hb : ∀ a ∈ l, a < p.1)
    {k : ℕ} (hk : k < p.1 - l.length) :
    faceStep X ε k (foldFace X ε l p) = foldFace X ε (insertSorted (shiftUp l k) l) p := by
  induction l generalizing k with
  | nil => simp [foldFace, shiftUp, insertSorted]
  | cons a l' ih =>
    have hbl : ∀ x ∈ l', x < p.1 := fun x hx ↦ hb x (by simp [hx])
    by_cases hka : k < a
    · have hsh : shiftUp (a :: l') k = k := by simp [shiftUp, hka]
      rw [hsh, insertSorted, ite_eq_left_iff.mpr (by omega)]; rfl
    · have hsh : shiftUp (a :: l') k = shiftUp l' (k + 1) := by simp [shiftUp, hka]
      have haj : a < shiftUp l' (k + 1) :=
        Nat.lt_of_lt_of_le (by omega) (le_shiftUp l' (k + 1))
      rw [hsh, insertSorted, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      have hdim := foldFace_dim X ε (List.pairwise_cons.mp hl).2 p hbl
      have hk1 : k + 1 < p.1 - l'.length := by simp only [List.length_cons] at hk; omega
      have hcomm := faceStep_faceStep X ε ε (by omega : a < k + 1) (foldFace X ε l' p)
        (by rw [hdim]; exact hk1)
      rw [show k + 1 - 1 = k from by omega] at hcomm
      change faceStep X ε k (faceStep X ε a (foldFace X ε l' p)) =
        faceStep X ε a (foldFace X ε (insertSorted (shiftUp l' (k + 1)) l') p)
      rw [← hcomm, ih (List.pairwise_cons.mp hl).2 hbl hk1]

private def shiftDownElem (j b : ℕ) : ℕ :=
  if j < b then b - 1 else b

private def shiftDownList (m : List ℕ) (b : ℕ) : ℕ :=
  b - m.countP (· < b)

private lemma faceStep_foldFace_comm (X : PrecubicalSet.{u}) (ε η : Bool) {l : List ℕ}
    (hl : l.Pairwise (· < ·)) (p : Σ k : ℕ, X.cube k) (hb : ∀ a ∈ l, a < p.1)
    {k : ℕ} (hk : k < p.1 - l.length) :
    faceStep X ε k (foldFace X η l p) =
      foldFace X η (l.map (shiftDownElem (shiftUp l k))) (faceStep X ε (shiftUp l k) p) := by
  induction l generalizing k with
  | nil => simp [foldFace, shiftUp]
  | cons a l' ih =>
    have hlt := pairwise_lt_head_add_length_lt hl hb
    have hb' : ∀ x ∈ l', a < x := (List.pairwise_cons.mp hl).1
    have hbl : ∀ x ∈ l', x < p.1 := fun x hx ↦ hb x (by simp [hx])
    have hdim := foldFace_dim X η (List.pairwise_cons.mp hl).2 p hbl
    by_cases hka : k < a
    · have hsh : shiftUp (a :: l') k = k := by simp [shiftUp, hka]
      have hsh' : shiftUp l' k = k :=
        shiftUp_eq_of_forall_lt fun x hx ↦ Nat.lt_trans hka (hb' x hx)
      rw [hsh, List.map_cons, shiftDownElem, ite_eq_left_iff.mpr (by omega)]
      change faceStep X ε k (faceStep X η a (foldFace X η l' p)) =
        faceStep X η (a - 1) (foldFace X η (l'.map (shiftDownElem k)) (faceStep X ε k p))
      rw [faceStep_faceStep X ε η hka (foldFace X η l' p) (by rw [hdim]; omega)]
      have hk' : k < p.1 - l'.length := by simp only [List.length_cons] at hk; omega
      have ih' := ih (List.pairwise_cons.mp hl).2 hbl hk'
      rw [hsh'] at ih'; rw [ih']
    · have hsh : shiftUp (a :: l') k = shiftUp l' (k + 1) := by simp [shiftUp, hka]
      have haj : a < shiftUp l' (k + 1) :=
        Nat.lt_of_lt_of_le (by omega) (le_shiftUp l' (k + 1))
      rw [hsh, List.map_cons, shiftDownElem, ite_eq_right_iff.mpr (by omega)]
      have hk1 : k + 1 < p.1 - l'.length := by simp only [List.length_cons] at hk; omega
      have hcomm := faceStep_faceStep X η ε (by omega : a < k + 1) (foldFace X η l' p)
        (by rw [hdim]; exact hk1)
      rw [show k + 1 - 1 = k from by omega] at hcomm
      change faceStep X ε k (faceStep X η a (foldFace X η l' p)) =
        faceStep X η a (foldFace X η (l'.map (shiftDownElem (shiftUp l' (k + 1))))
          (faceStep X ε (shiftUp l' (k + 1)) p))
      rw [← hcomm, ih (List.pairwise_cons.mp hl).2 hbl hk1]

private lemma shiftUp_mergeSorted_of_gt {m l : List ℕ}
    (hl : l.Pairwise (· < ·)) (a : ℕ) (hgt : ∀ x ∈ m, shiftUp l a < x) :
    shiftUp (mergeSorted m l) a = shiftUp l a := by
  induction l generalizing a m with
  | nil =>
    exact shiftUp_eq_of_forall_lt fun x hx ↦
      (mem_mergeSorted.mp hx).elim (hgt x) (fun h ↦ by simp at h)
  | cons b l' ih =>
    by_cases hab : a < b
    · have hsh : shiftUp (b :: l') a = a := by simp [shiftUp, hab]
      rw [hsh]; refine shiftUp_eq_of_forall_lt fun x hx ↦ ?_
      rcases mem_mergeSorted.mp hx with h | h
      · exact hsh ▸ hgt x h
      · rcases List.mem_cons.mp h with rfl | hx'
        · exact hab
        · exact Nat.lt_trans hab ((List.pairwise_cons.mp hl).1 x hx')
    · have hsh : shiftUp (b :: l') a = shiftUp l' (a + 1) := by simp [shiftUp, hab]
      rw [hsh]
      have hbm : ∀ x ∈ m, b < x := fun x hx ↦ Nat.lt_of_le_of_lt (Nat.le_of_not_lt hab)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self a)
          (Nat.le_trans (le_shiftUp l' (a + 1)) (Nat.le_of_lt (hsh ▸ hgt x hx))))
      have hsplit : mergeSorted m (b :: l') = b :: mergeSorted m l' := by
        refine list_eq_of_pairwise_lt (pairwise_mergeSorted hl) ?_ fun x ↦ ?_
        · refine List.pairwise_cons.mpr
            ⟨fun y hy ↦ ?_, pairwise_mergeSorted (List.pairwise_cons.mp hl).2⟩
          rcases mem_mergeSorted.mp hy with h | h
          · exact hbm y h
          · exact (List.pairwise_cons.mp hl).1 y h
        · simp only [mem_mergeSorted, List.mem_cons]; tauto
      rw [hsplit, shiftUp, ite_eq_right_iff.mpr (by omega)]
      exact ih (List.pairwise_cons.mp hl).2 (a + 1) fun x hx ↦ hsh ▸ hgt x hx

private lemma foldFace_foldFace_same (X : PrecubicalSet.{u}) (ε : Bool) {l₁ l₂ : List ℕ}
    (hl₁ : l₁.Pairwise (· < ·)) (hl₂ : l₂.Pairwise (· < ·)) (p : Σ k : ℕ, X.cube k)
    (hb₁ : ∀ a ∈ l₁, a < p.1 - l₂.length) (hb₂ : ∀ b ∈ l₂, b < p.1) :
    foldFace X ε l₁ (foldFace X ε l₂ p) =
      foldFace X ε (mergeSorted (l₁.map (shiftUp l₂)) l₂) p := by
  induction l₁ with
  | nil => simp [foldFace, mergeSorted]
  | cons a l₁' ih =>
    have hlt₁ := pairwise_lt_head_add_length_lt hl₁ hb₁
    have hb₁' : ∀ x ∈ l₁', x < p.1 - l₂.length := fun x hx ↦ hb₁ x (by simp [hx])
    change faceStep X ε a (foldFace X ε l₁' (foldFace X ε l₂ p)) =
      foldFace X ε (insertSorted (shiftUp l₂ a) (mergeSorted (l₁'.map (shiftUp l₂)) l₂)) p
    rw [ih (List.pairwise_cons.mp hl₁).2 hb₁']
    have hpm := pairwise_mergeSorted (l₁ := l₁'.map (shiftUp l₂)) hl₂
    have hbm : ∀ x ∈ mergeSorted (l₁'.map (shiftUp l₂)) l₂, x < p.1 := fun x hx ↦ by
      rcases mem_mergeSorted.mp hx with h | h
      · rcases List.mem_map.mp h with ⟨u, hu, rfl⟩; exact shiftUp_lt hb₂ (hb₁' u hu)
      · exact hb₂ x h
    have hlen : (mergeSorted (l₁'.map (shiftUp l₂)) l₂).length = l₁'.length + l₂.length := by
      refine (length_mergeSorted ((List.pairwise_cons.mp hl₁).2.map _ fun _ _ h ↦
        shiftUp_strictMono l₂ h) fun x hx ↦ ?_).trans (by simp)
      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact shiftUp_notMem hl₂ u
    have hgt : ∀ x ∈ l₁'.map (shiftUp l₂), shiftUp l₂ a < x := fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      exact shiftUp_strictMono l₂ ((List.pairwise_cons.mp hl₁).1 u hu)
    rw [faceStep_foldFace_same X ε hpm p hbm (by rw [hlen]; omega),
      shiftUp_mergeSorted_of_gt hl₂ a hgt]

private lemma shiftUp_map_shiftDownList {m l₂ : List ℕ} (hm : m.Pairwise (· < ·))
    (hl₂ : l₂.Pairwise (· < ·)) (hdisj : ∀ b ∈ l₂, b ∉ m) (a : ℕ)
    (hgt : ∀ u ∈ m, shiftUp l₂ a < u) :
    shiftUp (l₂.map (shiftDownList m)) a = shiftUp l₂ a := by
  induction l₂ generalizing a with
  | nil => simp [shiftUp]
  | cons b l₂' ih =>
    have hdisj' : ∀ x ∈ l₂', x ∉ m := fun x hx ↦ hdisj x (by simp [hx])
    by_cases hab : a < b
    · have hsh : shiftUp (b :: l₂') a = a := by simp [shiftUp, hab]
      rw [hsh]; have hcp := countP_lt_le_sub hm (fun u hu ↦ hsh ▸ hgt u hu) hab
      rw [List.map_cons, shiftUp, ite_eq_left_iff.mpr (by dsimp [shiftDownList]; omega)]
    · have hsh : shiftUp (b :: l₂') a = shiftUp l₂' (a + 1) := by simp [shiftUp, hab]
      rw [hsh]
      have hbm : ∀ u ∈ m, b < u := fun u hu ↦ Nat.lt_of_le_of_lt (Nat.le_of_not_lt hab)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self a)
          (Nat.le_trans (le_shiftUp l₂' (a + 1)) (Nat.le_of_lt (hsh ▸ hgt u hu))))
      have hzero : m.countP (· < b) = 0 := List.countP_eq_zero.mpr fun u hu ↦ by
        simp only [decide_eq_true_eq]; exact Nat.not_lt_of_gt (hbm u hu)
      have hsd : shiftDownList m b = b := by simp [shiftDownList, hzero]
      rw [List.map_cons, hsd, shiftUp, ite_eq_right_iff.mpr (by omega)]
      exact ih (List.pairwise_cons.mp hl₂).2 hdisj' (a + 1) fun u hu ↦ hsh ▸ hgt u hu

private lemma shiftDownElem_shiftDownList {m : List ℕ} (hm : m.Pairwise (· < ·))
    {j b : ℕ} (hj_not : j ∉ m) (hb_not : b ∉ m) (_hjb : b ≠ j)
    (hj_lt : ∀ u ∈ m, j < u) :
    shiftDownElem j (shiftDownList m b) = shiftDownList (j :: m) b := by
  have hm_zero : m.countP (· < j) = 0 := List.countP_eq_zero.mpr fun u hu ↦ by
    simp only [decide_eq_true_eq]; exact Nat.not_lt_of_gt (hj_lt u hu)
  have hlt_iff : j < shiftDownList m b ↔ j < b := by
    rw [shiftDownList]; conv_lhs => rw [show j = j - m.countP (· < j) by simp [hm_zero]]
    exact sub_countP_lt_iff hm hj_not hb_not
  dsimp only [shiftDownElem, shiftDownList]
  by_cases hjb_lt : j < b
  · have h1 : j < b - m.countP (· < b) := hlt_iff.mpr hjb_lt
    simp only [hjb_lt, h1, ↓reduceIte, List.countP_cons, decide_eq_true_eq]; omega
  · have h1 : ¬ (j < b - m.countP (· < b)) := fun h ↦ hjb_lt (hlt_iff.mp h)
    simp only [hjb_lt, h1, ↓reduceIte, List.countP_cons, decide_eq_true_eq]; omega

private lemma countP_lt_le {m : List ℕ} (hm : m.Pairwise (· < ·)) (b : ℕ) :
    m.countP (· < b) ≤ b := by
  cases m with
  | nil => simp
  | cons u m' =>
    have hm_cons := List.pairwise_cons.mp hm
    by_cases hub : u < b
    · have hle := countP_lt_le_sub hm_cons.2 hm_cons.1 hub
      simp only [List.countP_cons, decide_eq_true_eq, hub, ↓reduceIte]; omega
    · rw [countP_lt_eq_zero hm (Nat.le_of_not_lt hub)]; exact Nat.zero_le b

private lemma add_countP_gt_lt {m : List ℕ} (hm : m.Pairwise (· < ·)) {b n : ℕ}
    (hb_lt : b < n) (hm_lt : ∀ u ∈ m, u < n) : b + m.countP (b < ·) < n := by
  induction m with
  | nil => simpa using hb_lt
  | cons u m' ih =>
    have hm_cons := List.pairwise_cons.mp hm
    by_cases hbu : b < u
    · have hu : u < n := hm_lt u (by simp)
      have hle := countP_lt_le_sub hm_cons.2 hm_cons.1 hu
      have hcp_n : m'.countP (· < n) = m'.length :=
        List.countP_eq_length.mpr fun x hx ↦ decide_eq_true (hm_lt x (by simp [hx]))
      have hcp_le : (u :: m').countP (b < ·) ≤ m'.length + 1 := List.countP_le_length
      omega
    · have hcp : (u :: m').countP (b < ·) = m'.countP (b < ·) := by simp [hbu]
      rw [hcp]; exact ih hm_cons.2 fun x hx ↦ hm_lt x (by simp [hx])

private lemma countP_lt_add_gt {m : List ℕ} {b : ℕ} (hb : b ∉ m) :
    m.countP (· < b) + m.countP (b < ·) = m.length := by
  induction m with
  | nil => simp
  | cons u m' ih =>
    have hbu : u ≠ b := fun h ↦ hb (by simp [h])
    have ih' := ih fun h ↦ hb (by simp [h])
    simp only [List.countP_cons, decide_eq_true_eq, List.length_cons]; split_ifs <;> omega

private lemma sub_countP_lt_sub_length {m : List ℕ} (hm : m.Pairwise (· < ·)) {b n : ℕ}
    (hb_not : b ∉ m) (hb_lt : b < n) (hm_lt : ∀ u ∈ m, u < n) :
    b - m.countP (· < b) < n - m.length := by
  have h1 := countP_lt_le hm b
  have h2 := add_countP_gt_lt hm hb_lt hm_lt
  have h3 := countP_lt_add_gt hb_not
  omega

private lemma foldFace_foldFace_comm (X : PrecubicalSet.{u}) (ε η : Bool) {l₁ l₂ : List ℕ}
    (hl₁ : l₁.Pairwise (· < ·)) (hl₂ : l₂.Pairwise (· < ·)) (p : Σ k : ℕ, X.cube k)
    (hb₁ : ∀ a ∈ l₁, a < p.1 - l₂.length) (hb₂ : ∀ b ∈ l₂, b < p.1) :
    foldFace X ε l₁ (foldFace X η l₂ p) =
      foldFace X η (l₂.map (shiftDownList (l₁.map (shiftUp l₂))))
        (foldFace X ε (l₁.map (shiftUp l₂)) p) := by
  induction l₁ with
  | nil =>
    have hmap : l₂.map (shiftDownList ([] : List ℕ)) = l₂ :=
      (List.map_congr_left fun _ _ ↦ rfl).trans (List.map_id l₂)
    simp [foldFace, hmap]
  | cons a l₁' ih =>
    have hb₁' : ∀ x ∈ l₁', x < p.1 - l₂.length := fun x hx ↦ hb₁ x (by simp [hx])
    have ih' := ih (List.pairwise_cons.mp hl₁).2 hb₁'
    let m' := l₁'.map (shiftUp l₂); let j := shiftUp l₂ a
    have hm'_pw : m'.Pairwise (· < ·) :=
      (List.pairwise_cons.mp hl₁).2.map _ fun _ _ h ↦ shiftUp_strictMono l₂ h
    have hj_lt : ∀ u ∈ m', j < u := fun u hu ↦ by
      rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
      exact shiftUp_strictMono l₂ ((List.pairwise_cons.mp hl₁).1 x hx)
    have hj_not : j ∉ m' := fun h ↦ Nat.lt_irrefl j (hj_lt j h)
    have hdisj : ∀ b ∈ l₂, b ∉ m' := fun b hb hm ↦ by
      rcases List.mem_map.mp hm with ⟨x, _, rfl⟩; exact shiftUp_notMem hl₂ x hb
    have hjb_ne : ∀ b ∈ l₂, b ≠ j := fun b hb h ↦ shiftUp_notMem hl₂ a (show j ∈ l₂ from h ▸ hb)
    have hm'_bound : ∀ u ∈ m', u < p.1 := fun u hu ↦ by
      rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩; exact shiftUp_lt hb₂ (hb₁' x hx)
    have h_l₂'_pw : (l₂.map (shiftDownList m')).Pairwise (· < ·) :=
      List.pairwise_map.mpr <| hl₂.imp_of_mem fun {x y} hx hy hxy ↦
        (sub_countP_lt_iff hm'_pw (hdisj x hx) (hdisj y hy)).mpr hxy
    let p' := foldFace X ε m' p
    have hp'_dim : p'.1 = p.1 - m'.length := foldFace_dim X ε hm'_pw p hm'_bound
    have h_l₂'_bound : ∀ b' ∈ l₂.map (shiftDownList m'), b' < p'.1 := fun b' hb' ↦ by
      rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
      rw [hp'_dim]; exact sub_countP_lt_sub_length hm'_pw (hdisj b hb) (hb₂ b hb) hm'_bound
    have hlt₁ := pairwise_lt_head_add_length_lt hl₁ hb₁
    have ha_bound : a < p'.1 - (l₂.map (shiftDownList m')).length := by
      rw [hp'_dim, List.length_map]; dsimp only [m']; rw [List.length_map]; omega
    have hcomm := faceStep_foldFace_comm X ε η h_l₂'_pw p' h_l₂'_bound ha_bound
    have hsh := shiftUp_map_shiftDownList hm'_pw hl₂ hdisj a hj_lt
    have hmap_eq : (l₂.map (shiftDownList m')).map (shiftDownElem j) =
        l₂.map (shiftDownList (j :: m')) := by
      rw [List.map_map]; exact List.map_congr_left fun b hb ↦
        shiftDownElem_shiftDownList hm'_pw hj_not (hdisj b hb) (hjb_ne b hb) hj_lt
    change faceStep X ε a (foldFace X ε l₁' (foldFace X η l₂ p)) =
      foldFace X η (l₂.map (shiftDownList (j :: m'))) (faceStep X ε j p')
    rw [ih', hcomm, hsh, hmap_eq]

private lemma foldFace_sortVals_dim (X : PrecubicalSet.{u}) (ε : Bool) {n : ℕ}
    (A : Finset (Fin n)) (x : X.cube n) :
    (foldFace X ε (sortVals A) ⟨n, x⟩).1 = n - A.card := by
  rw [foldFace_dim X ε (sortVals_pairwise A) ⟨n, x⟩ (sortVals_lt A), sortVals_length]

private lemma sigma_mk_cast {X : PrecubicalSet.{u}} {p : Σ k : ℕ, X.cube k} {m : ℕ}
    (hp : p.1 = m) : (⟨m, hp ▸ p.2⟩ : Σ k : ℕ, X.cube k) = p := by
  rcases p with ⟨_, _⟩; cases hp; rfl

end IterFaceHelpers

/-- Iterated face map `d^ε_A : X_n → X_{n - |A|}` applying `d^ε_a` in decreasing index order
along `A : Finset (Fin n)`. -/
def iterFace (X : PrecubicalSet.{u}) (ε : Bool) {n : ℕ} (A : Finset (Fin n))
    (x : X.cube n) : X.cube (n - A.card) :=
  foldFace_sortVals_dim X ε A x ▸ (foldFace X ε (sortVals A) ⟨n, x⟩).2

private lemma sigma_mk_iterFace (X : PrecubicalSet.{u}) (ε : Bool) {n : ℕ}
    (A : Finset (Fin n)) (x : X.cube n) :
    (⟨n - A.card, X.iterFace ε A x⟩ : Σ k : ℕ, X.cube k) =
      foldFace X ε (sortVals A) ⟨n, x⟩ :=
  sigma_mk_cast (foldFace_sortVals_dim X ε A x)

/-- Iterating over the empty coordinate set acts as the identity: `d^ε_∅(x) = x`. -/
@[simp]
theorem iterFace_empty (X : PrecubicalSet.{u}) (ε : Bool) {n : ℕ} (x : X.cube n) :
    X.iterFace ε (∅ : Finset (Fin n)) x = x := by
  have h : (⟨n - (∅ : Finset (Fin n)).card, X.iterFace ε ∅ x⟩ :
      Σ k : ℕ, X.cube k) = ⟨n, x⟩ := by rw [sigma_mk_iterFace]; simp [sortVals, foldFace]
  exact eq_of_heq (Sigma.ext_iff.mp h).2

/-- Iterating over a singleton `{i}` agrees with the elementary face map `d^ε_i`. -/
theorem iterFace_singleton (X : PrecubicalSet.{u}) (ε : Bool) {n : ℕ} (i : Fin (n + 1))
    (x : X.cube (n + 1)) :
    X.iterFace ε ({i} : Finset (Fin (n + 1))) x = X.face ε i x := by
  have h : (⟨n + 1 - ({i} : Finset (Fin (n + 1))).card, X.iterFace ε {i} x⟩ :
      Σ k : ℕ, X.cube k) = ⟨n, X.face ε i x⟩ := by
    rw [sigma_mk_iterFace]; simp [sortVals, foldFace, faceStep_succ]
  exact eq_of_heq (Sigma.ext_iff.mp h).2

private lemma sortVals_map_surviveEmb {n : ℕ} (B : Finset (Fin n))
    (C : Finset (Fin (n - B.card))) :
    (sortVals C).map (shiftUp (sortVals B)) =
      sortVals (C.map (surviveEmb B).toEmbedding) := by
  refine list_eq_of_pairwise_lt
    ((sortVals_pairwise C).map _ fun _ _ h ↦ shiftUp_strictMono (sortVals B) h)
    (sortVals_pairwise _) fun k ↦ ?_
  simp only [List.mem_map]; constructor
  · rintro ⟨c, hc, rfl⟩; have hcn := sortVals_lt C c hc
    rw [← surviveEmb_val B ⟨c, hcn⟩]
    exact (mem_sortVals_iff _ (surviveEmb B ⟨c, hcn⟩).2).mpr
      (Finset.mem_map.mpr ⟨⟨c, hcn⟩, (mem_sortVals_iff C hcn).mp hc, rfl⟩)
  · intro hk; have hkn := sortVals_lt _ k hk
    rcases Finset.mem_map.mp ((mem_sortVals_iff _ hkn).mp hk) with ⟨i, hi, hik⟩
    refine ⟨i.1, (mem_sortVals_iff C i.2).mpr hi, ?_⟩
    rw [← surviveEmb_val B i]; exact congrArg Fin.val hik

private lemma mergeSorted_sortVals_surviveEmb {n : ℕ} (B : Finset (Fin n))
    (C : Finset (Fin (n - B.card))) :
    mergeSorted (sortVals (C.map (surviveEmb B).toEmbedding)) (sortVals B) =
      sortVals (B ∪ C.map (surviveEmb B).toEmbedding) := by
  refine list_eq_of_pairwise_lt (pairwise_mergeSorted (sortVals_pairwise B))
    (sortVals_pairwise _) fun k ↦ ?_
  rw [mem_mergeSorted]; by_cases hkn : k < n
  · simp only [mem_sortVals_iff _ hkn, Finset.mem_union, or_comm]
  · refine ⟨fun h ↦ False.elim ?_, fun h ↦ False.elim (hkn (sortVals_lt _ k h))⟩
    rcases h with h | h <;> exact hkn (sortVals_lt _ k h)

private lemma map_preimage_surviveEmb {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    (B.preimage (surviveEmb A) (surviveEmb A).injective.injOn).map
      (surviveEmb A).toEmbedding = B := by
  ext x; simp only [Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun hx ↦ ?_⟩
  have hxr : x ∈ Set.range (surviveEmb A) := by
    rw [range_surviveEmb]
    exact Finset.mem_coe.mpr (Finset.mem_compl.mpr (Finset.disjoint_right.mp hAB hx))
  rcases hxr with ⟨i, rfl⟩; exact ⟨i, hx, rfl⟩

private lemma map_shiftDownList_sortVals {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    (sortVals A).map (shiftDownList (sortVals B)) =
      sortVals (A.preimage (surviveEmb B) (surviveEmb B).injective.injOn) := by
  have hdisj : ∀ a ∈ sortVals A, a ∉ sortVals B := fun a ha hb ↦ by
    have han := sortVals_lt A a ha
    exact Finset.disjoint_left.mp hAB ((mem_sortVals_iff A han).mp ha)
      ((mem_sortVals_iff B han).mp hb)
  have hpw : ((sortVals A).map (shiftDownList (sortVals B))).Pairwise (· < ·) :=
    List.pairwise_map.mpr ((sortVals_pairwise A).imp_of_mem fun {x y} hx hy hxy ↦
      (sub_countP_lt_iff (sortVals_pairwise B) (hdisj x hx) (hdisj y hy)).mpr hxy)
  refine list_eq_of_pairwise_lt hpw (sortVals_pairwise _) fun k ↦ ?_
  simp only [List.mem_map]; constructor
  · rintro ⟨a, ha, rfl⟩; have han := sortVals_lt A a ha
    have haA : ⟨a, han⟩ ∈ A := (mem_sortVals_iff A han).mp ha
    have ha_rng : (⟨a, han⟩ : Fin n) ∈ Set.range (surviveEmb B) := by
      rw [range_surviveEmb]
      exact Finset.mem_coe.mpr (Finset.mem_compl.mpr (Finset.disjoint_left.mp hAB haA))
    rcases ha_rng with ⟨i, hi⟩
    have hsh : shiftUp (sortVals B) (shiftDownList (sortVals B) a) = shiftUp (sortVals B) i.1 := by
      rw [shiftDownList, shiftUp_sub_countP (sortVals_pairwise B) (hdisj a ha),
        ← surviveEmb_val B i, hi]
    rw [(shiftUp_strictMono (sortVals B)).injective hsh]
    exact (mem_sortVals_iff _ i.2).mpr (Finset.mem_preimage.mpr (hi ▸ haA))
  · intro hk; have hkn := sortVals_lt _ k hk
    have hiA : surviveEmb B ⟨k, hkn⟩ ∈ A :=
      Finset.mem_preimage.mp ((mem_sortVals_iff _ hkn).mp hk)
    refine ⟨(surviveEmb B ⟨k, hkn⟩).1,
      (mem_sortVals_iff A (surviveEmb B ⟨k, hkn⟩).2).mpr hiA, ?_⟩
    have hs_not : (surviveEmb B ⟨k, hkn⟩).1 ∉ sortVals B :=
      hdisj _ ((mem_sortVals_iff A (surviveEmb B ⟨k, hkn⟩).2).mpr hiA)
    apply (shiftUp_strictMono (sortVals B)).injective
    rw [shiftDownList, shiftUp_sub_countP (sortVals_pairwise B) hs_not, surviveEmb_val B ⟨k, hkn⟩]

/-- Composition of iterated face maps of the same polarity:
`d^ε_C (d^ε_B x) ≍ d^ε_{B ∪ emb_B(C)} x`. -/
theorem iterFace_comp_same (X : PrecubicalSet.{u}) (ε : Bool) {n : ℕ}
    (B : Finset (Fin n)) (C : Finset (Fin (n - B.card))) (x : X.cube n) :
    HEq (X.iterFace ε C (X.iterFace ε B x))
      (X.iterFace ε (B ∪ C.map (surviveEmb B).toEmbedding) x) := by
  have h : (⟨n - B.card - C.card, X.iterFace ε C (X.iterFace ε B x)⟩ : Σ k : ℕ, X.cube k) =
      ⟨n - (B ∪ C.map (surviveEmb B).toEmbedding).card,
        X.iterFace ε (B ∪ C.map (surviveEmb B).toEmbedding) x⟩ := by
    conv_lhs =>
      rw [sigma_mk_iterFace, sigma_mk_iterFace,
        foldFace_foldFace_same X ε (sortVals_pairwise C) (sortVals_pairwise B) ⟨n, x⟩
          (by simpa [sortVals_length] using sortVals_lt C) (sortVals_lt B),
        sortVals_map_surviveEmb, mergeSorted_sortVals_surviveEmb]
    rw [sigma_mk_iterFace]
  exact (Sigma.ext_iff.mp h).2

/-- Commutation of iterated face maps on disjoint coordinate sets `A, B ⊆ Fin n`. -/
theorem iterFace_comp_comm (X : PrecubicalSet.{u}) (ε η : Bool) {n : ℕ}
    {A B : Finset (Fin n)} (hAB : Disjoint A B) (x : X.cube n) :
    HEq (X.iterFace ε (B.preimage (surviveEmb A) (surviveEmb A).injective.injOn)
        (X.iterFace η A x))
      (X.iterFace η (A.preimage (surviveEmb B) (surviveEmb B).injective.injOn)
        (X.iterFace ε B x)) := by
  let B_sub := B.preimage (surviveEmb A) (surviveEmb A).injective.injOn
  let A_sub := A.preimage (surviveEmb B) (surviveEmb B).injective.injOn
  have h : (⟨n - A.card - B_sub.card, X.iterFace ε B_sub (X.iterFace η A x)⟩ :
      Σ k : ℕ, X.cube k) =
      ⟨n - B.card - A_sub.card, X.iterFace η A_sub (X.iterFace ε B x)⟩ := by
    conv_lhs =>
      rw [sigma_mk_iterFace, sigma_mk_iterFace,
        foldFace_foldFace_comm X ε η (sortVals_pairwise B_sub) (sortVals_pairwise A) ⟨n, x⟩
          (by simpa [sortVals_length] using sortVals_lt B_sub) (sortVals_lt A),
        sortVals_map_surviveEmb, map_preimage_surviveEmb hAB, map_shiftDownList_sortVals hAB]
    conv_rhs => rw [sigma_mk_iterFace, sigma_mk_iterFace]
  exact (Sigma.ext_iff.mp h).2

end PrecubicalSet

/-! ### 2. Total Cube $\ell r$-Multisemigroup -/

/-- Total cube carrier `⨆ n, X.cube n` of a precubical set `X`. -/
@[ext]
structure TotalCube (X : PrecubicalSet.{u}) : Type u where
  /-- Dimension `n` of the cube. -/
  dim : ℕ
  /-- Underlying `n`-cube in `X.cube dim`. -/
  val : X.cube dim

namespace TotalCube

private lemma card_union_map_surviveEmb {n : ℕ} (B : Finset (Fin n))
    (C : Finset (Fin (n - B.card))) :
    (B ∪ C.map (PrecubicalSet.surviveEmb B).toEmbedding).card = B.card + C.card := by
  have hdisj : Disjoint B (C.map (PrecubicalSet.surviveEmb B).toEmbedding) :=
    Finset.disjoint_right.mpr fun _ hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact PrecubicalSet.surviveEmb_mem_compl B i
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]

private lemma card_preimage_surviveEmb {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    (B.preimage (PrecubicalSet.surviveEmb A)
      (PrecubicalSet.surviveEmb A).injective.injOn).card = B.card := by
  have hm := congrArg Finset.card (PrecubicalSet.map_preimage_surviveEmb hAB)
  simpa only [Finset.card_map] using hm

private lemma compl_union_map_surviveEmb {n : ℕ} (A : Finset (Fin n))
    (B : Finset (Fin (n - A.card))) :
    (A ∪ B.map (PrecubicalSet.surviveEmb A).toEmbedding)ᶜ =
      Bᶜ.map (PrecubicalSet.surviveEmb A).toEmbedding := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    not_or]
  constructor
  · rintro ⟨hxA, hxB⟩
    have hxr : x ∈ Set.range (PrecubicalSet.surviveEmb A) := by
      rw [PrecubicalSet.range_surviveEmb]; exact Finset.mem_coe.mpr (Finset.mem_compl.mpr hxA)
    rcases hxr with ⟨i, rfl⟩
    exact ⟨i, fun hi ↦ hxB ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨PrecubicalSet.surviveEmb_mem_compl A i, ?_⟩
    rintro ⟨j, hj, hij⟩
    exact hi ((PrecubicalSet.surviveEmb A).injective hij ▸ hj)

private lemma preimage_compl_surviveEmb {n : ℕ} (A : Finset (Fin n)) :
    Aᶜ.preimage (PrecubicalSet.surviveEmb A)
      (PrecubicalSet.surviveEmb A).injective.injOn = Finset.univ := by
  ext i; simp [PrecubicalSet.surviveEmb_mem_compl A i]

private lemma preimage_self_compl_surviveEmb {n : ℕ} (A : Finset (Fin n)) :
    A.preimage (PrecubicalSet.surviveEmb Aᶜ)
      (PrecubicalSet.surviveEmb Aᶜ).injective.injOn = Finset.univ := by
  ext i; simpa using PrecubicalSet.surviveEmb_mem_compl Aᶜ i

/-- Multimagma composition on `TotalCube X`: `x ∈ y ⊙ z` iff `y = d^0_A(x)` and
`z = d^1_{Aᶜ}(x)` for some `A ⊆ Fin x.dim`. -/
instance instMultimagma {X : PrecubicalSet.{u}} : Multimagma (TotalCube X) where
  mcomp y z :=
    {x : TotalCube X |
      ∃ A : Finset (Fin x.dim),
        y = ⟨_, X.iterFace false A x.val⟩ ∧ z = ⟨_, X.iterFace true Aᶜ x.val⟩}

@[simp]
lemma mem_mcomp_iff {X : PrecubicalSet.{u}} {x y z : TotalCube X} :
    x ∈ mcomp y z ↔
      ∃ A : Finset (Fin x.dim),
        y = ⟨_, X.iterFace false A x.val⟩ ∧ z = ⟨_, X.iterFace true Aᶜ x.val⟩ := by rfl

/-- $\ell r$-multimagma structure on `TotalCube X` with `ℓ(x) = d^0_{[n]}(x)` and
`r(x) = d^1_{[n]}(x)`. -/
instance instLRMultimagma {X : PrecubicalSet.{u}} : LRMultimagma (TotalCube X) where
  leftMap x := ⟨_, X.iterFace false Finset.univ x.val⟩
  rightMap x := ⟨_, X.iterFace true Finset.univ x.val⟩
  defined_imp_right_eq_left x y h := by
    rcases defined_iff.mp h with ⟨z, A, rfl, rfl⟩
    refine TotalCube.ext (by simp [Finset.card_compl]) ?_
    have hc := X.iterFace_comp_comm true false (disjoint_compl_right : Disjoint A Aᶜ) z.val
    rwa [preimage_compl_surviveEmb A, preimage_self_compl_surviveEmb A] at hc
  leftMap_mcomp_self x := by
    ext z; simp only [mem_mcomp_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨A, h1, h2⟩
      have hdim : 0 = z.dim - A.card := by simpa using congrArg TotalCube.dim h1
      have hle : A.card ≤ z.dim := by simpa using Finset.card_le_univ A
      have hA : A = Finset.univ := Finset.eq_univ_of_card A (by simp; omega)
      rw [hA, Finset.compl_univ, PrecubicalSet.iterFace_empty] at h2
      have hz : z = ⟨z.dim - (∅ : Finset (Fin z.dim)).card, z.val⟩ :=
        TotalCube.ext (by simp) HEq.rfl
      exact hz.trans h2.symm
    · rintro rfl; refine ⟨Finset.univ, rfl, TotalCube.ext (by simp) ?_⟩
      rw [Finset.compl_univ, PrecubicalSet.iterFace_empty]; exact HEq.rfl
  self_mcomp_rightMap x := by
    ext z; simp only [mem_mcomp_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨A, h1, h2⟩
      have hdim : 0 = z.dim - Aᶜ.card := by simpa using congrArg TotalCube.dim h2
      have hle : Aᶜ.card ≤ z.dim := by simpa using Finset.card_le_univ Aᶜ
      have hAc : Aᶜ = Finset.univ := Finset.eq_univ_of_card Aᶜ (by simp; omega)
      have hA : A = ∅ := compl_inj_iff.mp (hAc.trans Finset.compl_empty.symm)
      rw [hA, PrecubicalSet.iterFace_empty] at h1
      have hz : z = ⟨z.dim - (∅ : Finset (Fin z.dim)).card, z.val⟩ :=
        TotalCube.ext (by simp) HEq.rfl
      exact hz.trans h1.symm
    · rintro rfl; refine ⟨∅, TotalCube.ext (by simp) ?_, by rw [Finset.compl_empty]⟩
      rw [PrecubicalSet.iterFace_empty]; exact HEq.rfl

@[simp] lemma leftMap_dim {X : PrecubicalSet.{u}} (x : TotalCube X) : (leftMap x).dim = 0 :=
  Nat.sub_eq_zero_of_le (by simp)

@[simp] lemma rightMap_dim {X : PrecubicalSet.{u}} (x : TotalCube X) : (rightMap x).dim = 0 :=
  Nat.sub_eq_zero_of_le (by simp)

/-- Multisemigroup associativity `(a ⊙ b) ⊙ c = a ⊙ (b ⊙ c)` on `TotalCube X`. -/
instance instMultisemigroup {X : PrecubicalSet.{u}} : Multisemigroup (TotalCube X) where
  mcomp_assoc a b c := by
    ext x
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_mcomp_iff]
    constructor
    · rintro ⟨u, ⟨B, rfl, rfl⟩, A, rfl, rfl⟩
      let A' : Finset (Fin x.dim) := A ∪ B.map (PrecubicalSet.surviveEmb A).toEmbedding
      let v : TotalCube X := ⟨_, X.iterFace true A'ᶜ x.val⟩
      let C : Finset (Fin (x.dim - A'ᶜ.card)) :=
        A.preimage (PrecubicalSet.surviveEmb A'ᶜ) (PrecubicalSet.surviveEmb A'ᶜ).injective.injOn
      have hAc : A'ᶜ = Bᶜ.map (PrecubicalSet.surviveEmb A).toEmbedding :=
        compl_union_map_surviveEmb A B
      have hdisj : Disjoint A A'ᶜ :=
        Disjoint.mono_left Finset.subset_union_left disjoint_compl_right
      have hB_pre : Bᶜ = A'ᶜ.preimage (PrecubicalSet.surviveEmb A)
          (PrecubicalSet.surviveEmb A).injective.injOn := by
        rw [hAc]; exact (Finset.preimage_map (PrecubicalSet.surviveEmb A).toEmbedding Bᶜ).symm
      have hC_compl_union : A'ᶜ ∪ Cᶜ.map (PrecubicalSet.surviveEmb A'ᶜ).toEmbedding = Aᶜ := by
        ext i; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_compl,
          RelEmbedding.coe_toEmbedding]
        constructor
        · rintro (hi | ⟨j, hjC, rfl⟩)
          · exact Finset.disjoint_right.mp hdisj (Finset.mem_compl.mpr hi)
          · exact fun hiA ↦ hjC (Finset.mem_preimage.mpr hiA)
        · intro hiAc; by_cases hiA' : i ∈ A'
          · have hxr : i ∈ Set.range (PrecubicalSet.surviveEmb A'ᶜ) := by
              rw [PrecubicalSet.range_surviveEmb, Finset.mem_coe, compl_compl]; exact hiA'
            rcases hxr with ⟨j, rfl⟩
            exact Or.inr ⟨j, fun hj ↦ hiAc (Finset.mem_preimage.mp hj), rfl⟩
          · exact Or.inl hiA'
      have hC_card : C.card = A.card := card_preimage_surviveEmb hdisj.symm
      refine ⟨v, ⟨C, TotalCube.ext ?_ ?_, TotalCube.ext ?_ ?_⟩, A', TotalCube.ext ?_ ?_, rfl⟩
      · dsimp [v]; rw [hC_card, hAc, Finset.card_map, Nat.sub_right_comm]
      · dsimp [v]; rw [hB_pre]; exact X.iterFace_comp_comm true false hdisj x.val
      · dsimp [v]; rw [← Nat.sub_add_eq, ← card_union_map_surviveEmb A'ᶜ Cᶜ, hC_compl_union]
      · dsimp [v]; have h1 := X.iterFace_comp_same true A'ᶜ Cᶜ x.val
        rw [hC_compl_union] at h1; exact h1.symm
      · dsimp [A']; rw [card_union_map_surviveEmb, Nat.sub_sub]
      · exact X.iterFace_comp_same false A B x.val
    · rintro ⟨v, ⟨B, rfl, rfl⟩, A, rfl, rfl⟩
      let D : Finset (Fin x.dim) := Aᶜ ∪ Bᶜ.map (PrecubicalSet.surviveEmb Aᶜ).toEmbedding
      let u : TotalCube X := ⟨_, X.iterFace false Dᶜ x.val⟩
      let C : Finset (Fin (x.dim - Dᶜ.card)) :=
        (A \ Dᶜ).preimage (PrecubicalSet.surviveEmb Dᶜ)
          (PrecubicalSet.surviveEmb Dᶜ).injective.injOn
      have hDc : Dᶜ = B.map (PrecubicalSet.surviveEmb Aᶜ).toEmbedding := by
        dsimp [D]; rw [compl_union_map_surviveEmb Aᶜ Bᶜ, compl_compl]
      have hDc_compl : (Dᶜ)ᶜ = D := compl_compl D
      have hDc_sub_A : Dᶜ ⊆ A := fun i hi ↦ by
        rw [hDc] at hi; rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
        simpa using PrecubicalSet.surviveEmb_mem_compl Aᶜ j
      have hdisj : Disjoint Aᶜ Dᶜ := Disjoint.mono_right hDc_sub_A disjoint_compl_left
      have hB_pre : B = Dᶜ.preimage (PrecubicalSet.surviveEmb Aᶜ)
          (PrecubicalSet.surviveEmb Aᶜ).injective.injOn := by
        rw [hDc]; exact (Finset.preimage_map (PrecubicalSet.surviveEmb Aᶜ).toEmbedding B).symm
      have hC_map : C.map (PrecubicalSet.surviveEmb Dᶜ).toEmbedding = A \ Dᶜ :=
        PrecubicalSet.map_preimage_surviveEmb
          (Finset.disjoint_right.mpr fun _ h ↦ (Finset.mem_sdiff.mp h).2)
      have hDc_union_C : Dᶜ ∪ C.map (PrecubicalSet.surviveEmb Dᶜ).toEmbedding = A := by
        rw [hC_map, Finset.union_sdiff_of_subset hDc_sub_A]
      have hC_compl : Cᶜ = Aᶜ.preimage (PrecubicalSet.surviveEmb Dᶜ)
          (PrecubicalSet.surviveEmb Dᶜ).injective.injOn := by
        ext i; have hi : PrecubicalSet.surviveEmb Dᶜ i ∈ D := by
          simpa using PrecubicalSet.surviveEmb_mem_compl Dᶜ i
        simp [C, hi]
      have hC_card : Cᶜ.card = Aᶜ.card := by rw [hC_compl, card_preimage_surviveEmb hdisj.symm]
      refine ⟨u, ⟨C, TotalCube.ext ?_ ?_, TotalCube.ext ?_ ?_⟩, Dᶜ, rfl, TotalCube.ext ?_ ?_⟩
      · dsimp [u]; rw [← Nat.sub_add_eq, ← card_union_map_surviveEmb Dᶜ C, hDc_union_C]
      · dsimp [u]; have h1 := X.iterFace_comp_same false Dᶜ C x.val
        rw [hDc_union_C] at h1; exact h1.symm
      · dsimp [u]; rw [hC_card, hDc, Finset.card_map, Nat.sub_right_comm]
      · dsimp [u]; rw [hB_pre, hC_compl]; exact X.iterFace_comp_comm false true hdisj x.val
      · rw [hDc_compl]; dsimp [D]; rw [card_union_map_surviveEmb, Nat.sub_sub]
      · rw [hDc_compl]; exact X.iterFace_comp_same true Aᶜ Bᶜ x.val

/-- $\ell r$-multisemigroup structure on `TotalCube X`. -/
instance instLRMultisemigroup {X : PrecubicalSet.{u}} : LRMultisemigroup (TotalCube X) := {}

end TotalCube

/-! ### 3. Counterexamples: Failure of Partiality and Locality -/

/-- Graded cube family for the counterexample precubical set `truncatedPrecubical`. -/
@[expose] def truncatedCube : ℕ → Type u
  | 0 => PUnit
  | 1 => PUnit
  | 2 => ULift.{u} Bool
  | _ + 3 => PEmpty

/-- A truncated precubical set with one vertex, one edge, two squares, and no cells of
dimension `≥ 3`, witnessing failure of partiality (`IsPartialOp`) and locality (`IsLRLocal`). -/
@[expose] def truncatedPrecubical : PrecubicalSet.{u} where
  cube := truncatedCube.{u}
  face {n} _ _ x :=
    match n with
    | 0 => PUnit.unit
    | 1 => PUnit.unit
    | _ + 2 => x.elim
  face_face {n} _ _ _ _ _ x :=
    match n with
    | 0 => rfl
    | _ + 1 => x.elim

private lemma truncated_heq0 {n : ℕ} (h : 0 = n) (a : truncatedPrecubical.{u}.cube 0)
    (b : truncatedPrecubical.{u}.cube n) : HEq a b := by
  subst h; cases a; cases b; rfl

private lemma truncated_heq1 {n : ℕ} (h : 1 = n) (a : truncatedPrecubical.{u}.cube 1)
    (b : truncatedPrecubical.{u}.cube n) : HEq a b := by
  subst h; cases a; cases b; rfl

/-- `TotalCube X` is not partial in general (`IsPartialOp` fails). -/
theorem exists_totalCube_not_isPartialOp :
    ∃ X : PrecubicalSet.{u}, ¬IsPartialOp (TotalCube X) := by
  refine ⟨truncatedPrecubical.{u}, fun hpart ↦ ?_⟩
  let e : TotalCube truncatedPrecubical.{u} := ⟨1, PUnit.unit⟩
  have hmem (b : Bool) :
      (⟨2, ULift.up b⟩ : TotalCube truncatedPrecubical.{u}) ∈ mcomp e e := by
    refine ⟨{0}, TotalCube.ext (by simp [e]) ?_,
      TotalCube.ext (by simp [e, Finset.card_compl]) ?_⟩
    · dsimp only [e]; apply truncated_heq1; simp
    · dsimp only [e]; apply truncated_heq1; simp [Finset.card_compl]
  have heq := (isPartialOp_iff.mp hpart e e) (hmem false) (hmem true)
  have hval : ULift.up.{u} false = ULift.up.{u} true := eq_of_heq (TotalCube.ext_iff.mp heq).2
  exact Bool.false_ne_true (congrArg ULift.down hval)

/-- `TotalCube X` is not local in general (`IsLRLocal` fails). -/
theorem exists_totalCube_not_isLRLocal :
    ∃ X : PrecubicalSet.{u}, ¬IsLRLocal (TotalCube X) := by
  refine ⟨truncatedPrecubical.{u}, fun hloc ↦ ?_⟩
  let y : TotalCube truncatedPrecubical.{u} := ⟨2, ULift.up false⟩
  let z : TotalCube truncatedPrecubical.{u} := ⟨1, PUnit.unit⟩
  have h0 : rightMap y = (⟨0, PUnit.unit⟩ : TotalCube truncatedPrecubical.{u}) :=
    TotalCube.ext (by simp) (HEq.symm (truncated_heq0 (by simp) _ _))
  have h1 : leftMap z = (⟨0, PUnit.unit⟩ : TotalCube truncatedPrecubical.{u}) :=
    TotalCube.ext (by simp) (HEq.symm (truncated_heq0 (by simp) _ _))
  rcases defined_iff.mp (isLRLocal_iff.mp hloc (h0.trans h1.symm)) with ⟨x, A, hy, hz⟩
  have h2 : 2 = x.dim - A.card := congrArg TotalCube.dim hy
  have h1' : 1 = x.dim - Aᶜ.card := congrArg TotalCube.dim hz
  have hsum : A.card + Aᶜ.card = x.dim := by
    simpa only [Fintype.card_fin] using Finset.card_add_card_compl A
  have hdim : x.dim = 3 := by omega
  exact (hdim ▸ x.val).elim

/-! ### 4. Length-Indexed Words and Shuffle Isomorphism -/

private lemma word_fn_heq {α : Type u} {m n : ℕ} (h : m = n) (w : Fin m → α) (w' : Fin n → α)
    (hw : ∀ (i : Fin m) (j : Fin n), i.1 = j.1 → w i = w' j) : HEq w w' := by
  subst h; exact heq_of_eq (funext fun i ↦ hw i i rfl)

/-- The precubical set of length-indexed words over an alphabet `α`: `n`-cubes are maps
`Fin n → α`, and `d^ε_i` drops the `i`-th letter via `Fin.succAbove`. -/
@[expose] def wordPrecubicalSet (α : Type u) : PrecubicalSet.{u} where
  cube n := Fin n → α
  face _ i w := w ∘ i.succAbove
  face_face {n i j} hij _ _ x := funext fun k ↦ congrArg x <| by
    apply Fin.ext
    have hij' : i.1 ≤ j.1 := hij
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *
    split_ifs <;> simp_all <;> omega

@[simp] lemma wordPrecubicalSet_cube (α : Type u) (n : ℕ) :
    (wordPrecubicalSet α).cube n = (Fin n → α) := by rfl

@[simp] lemma wordPrecubicalSet_face (α : Type u) {n : ℕ} (ε : Bool) (i : Fin (n + 1))
    (w : Fin (n + 1) → α) :
    (wordPrecubicalSet α).face ε i w = w ∘ i.succAbove := by rfl

/-- Equivalence between `TotalCube (wordPrecubicalSet α)` and `ShuffleWord α`. -/
@[expose] def totalCubeWordEquivShuffle (α : Type u) :
    TotalCube (wordPrecubicalSet α) ≃ ShuffleWord α where
  toFun x := ShuffleWord.ofList (List.ofFn (x.val : Fin x.dim → α))
  invFun w :=
    ⟨w.toList.length, (fun i ↦ w.toList[i] : (wordPrecubicalSet α).cube w.toList.length)⟩
  left_inv x := by
    refine TotalCube.ext List.length_ofFn (word_fn_heq List.length_ofFn _ _ fun i j hij ↦ ?_)
    exact (List.getElem_ofFn (f := (x.val : Fin x.dim → α)) (h := i.2)).trans
      (congrArg x.val (Fin.ext hij))
  right_inv w := by cases w; exact ShuffleWord.ext List.ofFn_getElem

@[simp] lemma totalCubeWordEquivShuffle_apply (α : Type u)
    (x : TotalCube (wordPrecubicalSet α)) :
    totalCubeWordEquivShuffle α x =
      ShuffleWord.ofList (List.ofFn (x.val : Fin x.dim → α)) := by rfl

@[simp] lemma totalCubeWordEquivShuffle_symm_apply (α : Type u) (w : ShuffleWord α) :
    (totalCubeWordEquivShuffle α).symm w = ⟨w.toList.length, fun i ↦ w.toList[i]⟩ := by rfl

private lemma foldFace_word {α : Type u} (ε : Bool) {n : ℕ} (l : List ℕ)
    (hl : l.Pairwise (· < ·)) (hb : ∀ a ∈ l, a < n) (w : Fin n → α) :
    PrecubicalSet.foldFace (wordPrecubicalSet α) ε l ⟨n, w⟩ =
      ⟨n - l.length,
        (fun i : Fin (n - l.length) ↦
          w ⟨PrecubicalSet.shiftUp l i.1, PrecubicalSet.shiftUp_lt hb i.2⟩ :
          (wordPrecubicalSet α).cube (n - l.length))⟩ := by
  induction l with
  | nil => rfl
  | cons a l' ih =>
    have hl_cons := List.pairwise_cons.mp hl
    have hb' : ∀ x ∈ l', x < n := fun x hx ↦ hb x (by simp [hx])
    have ih' := ih hl_cons.2 hb'
    have hlt := PrecubicalSet.pairwise_lt_head_add_length_lt hl hb
    let m := n - (a :: l').length
    have hm_succ : n - l'.length = m + 1 := by simp only [m, List.length_cons]; omega
    have ha_m : a < m + 1 := by omega
    have hstep : PrecubicalSet.foldFace (wordPrecubicalSet α) ε (a :: l') ⟨n, w⟩ =
        PrecubicalSet.faceStep (wordPrecubicalSet α) ε a
          (PrecubicalSet.foldFace (wordPrecubicalSet α) ε l' ⟨n, w⟩) := rfl
    rw [hstep, ih']
    have hcast : (⟨n - l'.length, (fun i : Fin (n - l'.length) ↦
          w ⟨PrecubicalSet.shiftUp l' i.1, PrecubicalSet.shiftUp_lt hb' i.2⟩ :
          (wordPrecubicalSet α).cube (n - l'.length))⟩ :
          Σ k : ℕ, (wordPrecubicalSet α).cube k) =
        ⟨m + 1, (fun i : Fin (m + 1) ↦
          w ⟨PrecubicalSet.shiftUp l' i.1,
            PrecubicalSet.shiftUp_lt hb' (by omega : i.1 < n - l'.length)⟩ :
          (wordPrecubicalSet α).cube (m + 1))⟩ :=
      Sigma.ext hm_succ (word_fn_heq hm_succ _ _ fun _ _ hij ↦
        congrArg w (Fin.ext (by dsimp only; rw [hij])))
    rw [hcast]
    refine (PrecubicalSet.faceStep_succ (wordPrecubicalSet α) ε ⟨a, ha_m⟩
      (fun i : Fin (m + 1) ↦ w ⟨PrecubicalSet.shiftUp l' i.1,
        PrecubicalSet.shiftUp_lt hb' (by omega : i.1 < n - l'.length)⟩)).trans ?_
    refine Sigma.ext rfl (word_fn_heq rfl _ _ fun i j hij ↦ congrArg w (Fin.ext ?_))
    dsimp only [wordPrecubicalSet_face, Function.comp_apply]
    by_cases hia : i.1 < a
    · rw [Fin.succAbove_of_castSucc_lt ⟨a, ha_m⟩ i (Fin.lt_def.mpr hia)]
      have hsh1 : PrecubicalSet.shiftUp l' i.1 = i.1 :=
        PrecubicalSet.shiftUp_eq_of_forall_lt fun x hx ↦ Nat.lt_trans hia (hl_cons.1 x hx)
      have hsh2 : PrecubicalSet.shiftUp (a :: l') j.1 = j.1 := by
        simp [PrecubicalSet.shiftUp, ← hij, hia]
      change PrecubicalSet.shiftUp l' i.1 = PrecubicalSet.shiftUp (a :: l') j.1
      rw [hsh1, hsh2, hij]
    · rw [Fin.succAbove_of_le_castSucc ⟨a, ha_m⟩ i (Fin.le_def.mpr (Nat.le_of_not_lt hia))]
      have hsh2 : PrecubicalSet.shiftUp (a :: l') j.1 = PrecubicalSet.shiftUp l' (j.1 + 1) := by
        simp [PrecubicalSet.shiftUp, ← hij, hia]
      change PrecubicalSet.shiftUp l' (i.1 + 1) = PrecubicalSet.shiftUp (a :: l') j.1
      rw [hsh2, hij]

private lemma iterFace_word {α : Type u} (ε : Bool) {n : ℕ} (A : Finset (Fin n))
    (w : Fin n → α) :
    (wordPrecubicalSet α).iterFace ε A w = w ∘ PrecubicalSet.surviveEmb A := by
  have h : (⟨n - A.card, (wordPrecubicalSet α).iterFace ε A w⟩ :
      Σ k : ℕ, (wordPrecubicalSet α).cube k) =
      ⟨n - A.card, (w ∘ PrecubicalSet.surviveEmb A : (wordPrecubicalSet α).cube (n - A.card))⟩ := by
    rw [PrecubicalSet.sigma_mk_iterFace (wordPrecubicalSet α) ε A w,
      foldFace_word ε (PrecubicalSet.sortVals A)
        (PrecubicalSet.sortVals_pairwise A) (PrecubicalSet.sortVals_lt A) w]
    refine Sigma.ext (by simp [PrecubicalSet.sortVals_length])
      (word_fn_heq (by simp [PrecubicalSet.sortVals_length]) _ _ fun _ _ hij ↦
        congrArg w (Fin.ext (by dsimp only; rw [hij, PrecubicalSet.surviveEmb_val])))
  exact eq_of_heq (Sigma.ext_iff.mp h).2

private def succEmb (n : ℕ) : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, @Fin.succ_injective n⟩

private lemma compl_preimage_succ {n : ℕ} (A : Finset (Fin (n + 1))) :
    Aᶜ.preimage Fin.succ (@Fin.succ_injective n).injOn =
      (A.preimage Fin.succ (@Fin.succ_injective n).injOn)ᶜ := by
  ext i; simp

private lemma list_ofFn_surviveEmb_of_mem {α : Type u} {n : ℕ} {A : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ A) (w : Fin (n + 1) → α) :
    List.ofFn (w ∘ PrecubicalSet.surviveEmb A) =
      List.ofFn ((w ∘ Fin.succ) ∘
        PrecubicalSet.surviveEmb (A.preimage Fin.succ (@Fin.succ_injective n).injOn)) := by
  let A' := A.preimage Fin.succ (@Fin.succ_injective n).injOn
  have hcompl : Aᶜ = A'ᶜ.map (succEmb n) := by
    ext x; refine Fin.cases (by simp [h0, succEmb]) (fun i ↦ by simp [A', succEmb]) x
  have hdim : n + 1 - A.card = n - A'.card := by
    have h1 : n + 1 - A.card = Aᶜ.card := by simp [Finset.card_compl]
    have h2 : n - A'.card = A'ᶜ.card := by simp [Finset.card_compl]
    rw [h1, h2, hcompl, Finset.card_map]
  let f : Fin (n + 1 - A.card) → Fin (n + 1) :=
    fun j ↦ (PrecubicalSet.surviveEmb A' (j.cast hdim)).succ
  have hf_mem : ∀ j, f j ∈ Aᶜ := fun j ↦ by
    simp only [f, Finset.mem_compl]
    exact fun hj ↦ PrecubicalSet.surviveEmb_mem_compl A' (j.cast hdim) (Finset.mem_preimage.mpr hj)
  have hf_eq : f = PrecubicalSet.surviveEmb A :=
    Finset.orderEmbOfFin_unique (by simp [Finset.card_compl])
      hf_mem fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr ((PrecubicalSet.surviveEmb A').strictMono h)
  refine List.ext_getElem (by simp [hdim, A']) fun k hk1 _ ↦ ?_
  rw [List.getElem_ofFn, List.getElem_ofFn]; dsimp only [Function.comp_apply]
  have hk_dim : k < n + 1 - A.card := by simpa only [List.length_ofFn] using hk1
  rw [congrFun hf_eq.symm ⟨k, hk_dim⟩]; rfl

private lemma list_ofFn_surviveEmb_of_notMem {α : Type u} {n : ℕ} {A : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ A) (w : Fin (n + 1) → α) :
    List.ofFn (w ∘ PrecubicalSet.surviveEmb A) =
      w 0 :: List.ofFn ((w ∘ Fin.succ) ∘
        PrecubicalSet.surviveEmb (A.preimage Fin.succ (@Fin.succ_injective n).injOn)) := by
  let A' := A.preimage Fin.succ (@Fin.succ_injective n).injOn
  have hcompl : Aᶜ = insert 0 (A'ᶜ.map (succEmb n)) := by
    ext x; refine Fin.cases (by simp [h0]) (fun i ↦ by simp [A', succEmb]) x
  have h0_not : (0 : Fin (n + 1)) ∉ A'ᶜ.map (succEmb n) := by simp [succEmb]
  have hdim : n + 1 - A.card = n - A'.card + 1 := by
    have h1 : n + 1 - A.card = Aᶜ.card := by simp [Finset.card_compl]
    have h2 : n - A'.card = A'ᶜ.card := by simp [Finset.card_compl]
    rw [h1, h2, hcompl, Finset.card_insert_of_notMem h0_not, Finset.card_map, Nat.add_comm]
  let f : Fin (n + 1 - A.card) → Fin (n + 1) :=
    fun j ↦ Fin.cases 0 (fun i ↦ (PrecubicalSet.surviveEmb A' i).succ) (j.cast hdim)
  have hf_mem : ∀ j, f j ∈ Aᶜ := fun j ↦ by
    dsimp only [f]
    rcases Fin.eq_zero_or_eq_succ (j.cast hdim) with h1 | ⟨i, h1⟩ <;> rw [h1]
    · simp [h0]
    · simp only [Fin.cases_succ, Finset.mem_compl]
      exact fun hj ↦ PrecubicalSet.surviveEmb_mem_compl A' i (Finset.mem_preimage.mpr hj)
  have hf_mono : StrictMono f := fun j₁ j₂ hj ↦ by
    have hj' : j₁.cast hdim < j₂.cast hdim := hj
    dsimp only [f]
    rcases Fin.eq_zero_or_eq_succ (j₁.cast hdim) with h1 | ⟨i₁, h1⟩ <;>
      rcases Fin.eq_zero_or_eq_succ (j₂.cast hdim) with h2 | ⟨i₂, h2⟩ <;>
      simp only [h1, h2, Fin.cases_zero, Fin.cases_succ] at hj' ⊢
    · exact absurd hj' (lt_irrefl _)
    · exact Fin.succ_pos _
    · exact absurd hj' (Fin.not_lt_zero _)
    · exact Fin.succ_lt_succ_iff.mpr ((PrecubicalSet.surviveEmb A').strictMono
        (Fin.succ_lt_succ_iff.mp hj'))
  have hf_eq : f = PrecubicalSet.surviveEmb A :=
    Finset.orderEmbOfFin_unique (by simp [Finset.card_compl]) hf_mem hf_mono
  refine List.ext_getElem (by simp [hdim, A']) fun k hk1 hk2 ↦ ?_
  rw [List.getElem_ofFn]; dsimp only [Function.comp_apply]
  have hk_dim : k < n + 1 - A.card := by simpa only [List.length_ofFn] using hk1
  rw [congrFun hf_eq.symm ⟨k, hk_dim⟩]
  cases k with
  | zero =>
    have hc : (⟨0, hk_dim⟩ : Fin (n + 1 - A.card)).cast hdim = 0 := Fin.ext rfl
    dsimp only [f]; rw [hc, Fin.cases_zero]; rfl
  | succ m =>
    have hm_lt : m < n - A'.card := by
      simp only [List.length_cons, List.length_ofFn] at hk2; omega
    have hc : (⟨m + 1, hk_dim⟩ : Fin (n + 1 - A.card)).cast hdim =
        (⟨m, hm_lt⟩ : Fin _).succ := Fin.ext rfl
    dsimp only [f]; rw [hc, Fin.cases_succ]; simp [A', List.getElem_ofFn]

private lemma wordShuffle_of_surviveEmb {α : Type u} {n : ℕ} (w : Fin n → α)
    (A : Finset (Fin n)) :
    WordShuffle (List.ofFn (w ∘ PrecubicalSet.surviveEmb A))
      (List.ofFn (w ∘ PrecubicalSet.surviveEmb Aᶜ)) (List.ofFn w) := by
  induction n with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by simp : (List.ofFn _).length = 0),
      List.eq_nil_of_length_eq_zero (by simp : (List.ofFn _).length = 0), List.ofFn_zero]
    exact .nil
  | succ n ih =>
    rw [List.ofFn_succ]
    have ih' := ih (w ∘ Fin.succ) (A.preimage Fin.succ (@Fin.succ_injective n).injOn)
    by_cases h0 : (0 : Fin (n + 1)) ∈ A
    · have h0c : (0 : Fin (n + 1)) ∉ Aᶜ := by simp [h0]
      rw [list_ofFn_surviveEmb_of_mem h0 w, list_ofFn_surviveEmb_of_notMem h0c w,
        compl_preimage_succ A]
      exact .right (w 0) ih'
    · have h0c : (0 : Fin (n + 1)) ∈ Aᶜ := by simp [h0]
      rw [list_ofFn_surviveEmb_of_notMem h0 w, list_ofFn_surviveEmb_of_mem h0c w,
        compl_preimage_succ A]
      exact .left (w 0) ih'

private lemma exists_surviveEmb_of_wordShuffle {α : Type u} {n : ℕ} (w : Fin n → α)
    {u v : List α} (h : WordShuffle u v (List.ofFn w)) :
    ∃ A : Finset (Fin n),
      u = List.ofFn (w ∘ PrecubicalSet.surviveEmb A) ∧
      v = List.ofFn (w ∘ PrecubicalSet.surviveEmb Aᶜ) := by
  induction n generalizing u v with
  | zero =>
    rw [List.ofFn_zero] at h; cases h; exact ⟨∅, List.ofFn_zero.symm, List.ofFn_zero.symm⟩
  | succ n ih =>
    rw [List.ofFn_succ] at h
    cases h with
    | left _ h' =>
      rcases ih (w ∘ Fin.succ) h' with ⟨A', hu', hv'⟩
      let A : Finset (Fin (n + 1)) := A'.map (succEmb n)
      have h0 : (0 : Fin (n + 1)) ∉ A := by simp [A, succEmb]
      have hpre : A.preimage Fin.succ (@Fin.succ_injective n).injOn = A' := by
        ext i; simp [A, succEmb]
      refine ⟨A, ?_, ?_⟩
      · rw [list_ofFn_surviveEmb_of_notMem h0 w, hpre, hu']
      · rw [list_ofFn_surviveEmb_of_mem (by simp [h0] : (0 : Fin (n + 1)) ∈ Aᶜ) w,
          compl_preimage_succ A, hpre, hv']
    | right _ h' =>
      rcases ih (w ∘ Fin.succ) h' with ⟨A', hu', hv'⟩
      let A : Finset (Fin (n + 1)) := insert 0 (A'.map (succEmb n))
      have h0 : (0 : Fin (n + 1)) ∈ A := by simp [A]
      have hpre : A.preimage Fin.succ (@Fin.succ_injective n).injOn = A' := by
        ext i; simp [A, succEmb]
      refine ⟨A, ?_, ?_⟩
      · rw [list_ofFn_surviveEmb_of_mem h0 w, hpre, hu']
      · rw [list_ofFn_surviveEmb_of_notMem (by simp [h0] : (0 : Fin (n + 1)) ∉ Aᶜ) w,
          compl_preimage_succ A, hpre, hv']

private lemma mem_mcomp_word_iff_wordShuffle {α : Type u}
    (x y z : TotalCube (wordPrecubicalSet α)) :
    x ∈ mcomp y z ↔
      WordShuffle (List.ofFn (y.val : Fin y.dim → α)) (List.ofFn (z.val : Fin z.dim → α))
        (List.ofFn (x.val : Fin x.dim → α)) := by
  constructor
  · rintro ⟨A, rfl, rfl⟩
    have hL : List.ofFn ((wordPrecubicalSet α).iterFace false A x.val :
        Fin (x.dim - A.card) → α) = List.ofFn (x.val ∘ PrecubicalSet.surviveEmb A) :=
      congrArg List.ofFn (iterFace_word false A x.val)
    have hR : List.ofFn ((wordPrecubicalSet α).iterFace true Aᶜ x.val :
        Fin (x.dim - Aᶜ.card) → α) = List.ofFn (x.val ∘ PrecubicalSet.surviveEmb Aᶜ) :=
      congrArg List.ofFn (iterFace_word true Aᶜ x.val)
    change WordShuffle (List.ofFn ((wordPrecubicalSet α).iterFace false A x.val :
        Fin (x.dim - A.card) → α))
      (List.ofFn ((wordPrecubicalSet α).iterFace true Aᶜ x.val :
        Fin (x.dim - Aᶜ.card) → α)) (List.ofFn (x.val : Fin x.dim → α))
    rw [hL, hR]; exact wordShuffle_of_surviveEmb x.val A
  · intro h
    rcases exists_surviveEmb_of_wordShuffle (x.val : Fin x.dim → α) h with ⟨A, hu, hv⟩
    refine ⟨A, (totalCubeWordEquivShuffle α).injective ?_,
      (totalCubeWordEquivShuffle α).injective ?_⟩
    · rw [totalCubeWordEquivShuffle_apply, totalCubeWordEquivShuffle_apply]
      exact ShuffleWord.ext (hu.trans (congrArg List.ofFn (iterFace_word false A x.val).symm))
    · rw [totalCubeWordEquivShuffle_apply, totalCubeWordEquivShuffle_apply]
      exact ShuffleWord.ext (hv.trans (congrArg List.ofFn (iterFace_word true Aᶜ x.val).symm))

private lemma wordShuffle_length' {α : Type u} {u v w : List α} (h : WordShuffle u v w) :
    w.length = u.length + v.length := by
  induction h with
  | nil => rfl
  | left _ _ ih => simp [ih]; omega
  | right _ _ ih => simp [ih]; omega

private lemma shuffleWord_leftMap_eq {α : Type u} (w : ShuffleWord α) : leftMap w = ⟨[]⟩ := by
  have hmem : w ∈ mcomp (leftMap w) w := (LRMultimagma.leftMap_mcomp_self w).symm ▸ rfl
  have hl := wordShuffle_length' (ShuffleWord.mem_mcomp_iff.mp hmem)
  exact ShuffleWord.ext (List.eq_nil_of_length_eq_zero (by omega))

private lemma shuffleWord_rightMap_eq {α : Type u} (w : ShuffleWord α) : rightMap w = ⟨[]⟩ := by
  have hmem : w ∈ mcomp w (rightMap w) := (LRMultimagma.self_mcomp_rightMap w).symm ▸ rfl
  have hl := wordShuffle_length' (ShuffleWord.mem_mcomp_iff.mp hmem)
  exact ShuffleWord.ext (List.eq_nil_of_length_eq_zero (by omega))

/-- `totalCubeWordEquivShuffle α` is an $\ell r$-multimagma homomorphism. -/
theorem totalCubeWordEquivShuffle_isLRMultimagmaHom (α : Type u) :
    IsLRMultimagmaHom (totalCubeWordEquivShuffle α) := by
  rw [isLRMultimagmaHom_iff, isMultimagmaHom_iff_mem]
  refine ⟨fun x y z h ↦ (mem_mcomp_word_iff_wordShuffle x y z).mp h, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [totalCubeWordEquivShuffle_apply, shuffleWord_leftMap_eq]
    exact ShuffleWord.ext (List.eq_nil_of_length_eq_zero
      ((List.length_ofFn (f := ((leftMap x).val : Fin (leftMap x).dim → α))).trans
        (TotalCube.leftMap_dim x)))
  · rw [totalCubeWordEquivShuffle_apply, shuffleWord_rightMap_eq]
    exact ShuffleWord.ext (List.eq_nil_of_length_eq_zero
      ((List.length_ofFn (f := ((rightMap x).val : Fin (rightMap x).dim → α))).trans
        (TotalCube.rightMap_dim x)))

/-- `(totalCubeWordEquivShuffle α).symm` is an $\ell r$-multimagma homomorphism, completing the
isomorphism `TotalCube (wordPrecubicalSet α) ≃ ShuffleWord α`. -/
theorem totalCubeWordEquivShuffle_symm_isLRMultimagmaHom (α : Type u) :
    IsLRMultimagmaHom (totalCubeWordEquivShuffle α).symm := by
  have hhom := isLRMultimagmaHom_iff.mp (totalCubeWordEquivShuffle_isLRMultimagmaHom α)
  rw [isLRMultimagmaHom_iff, isMultimagmaHom_iff_mem]
  refine ⟨fun x y z h ↦ ?_,
    fun x ↦ (totalCubeWordEquivShuffle α).injective
      (by rw [Equiv.apply_symm_apply, hhom.2.1, Equiv.apply_symm_apply]),
    fun x ↦ (totalCubeWordEquivShuffle α).injective
      (by rw [Equiv.apply_symm_apply, hhom.2.2, Equiv.apply_symm_apply])⟩
  rw [mem_mcomp_word_iff_wordShuffle]
  have hf (w : ShuffleWord α) : List.ofFn
      (((totalCubeWordEquivShuffle α).symm w).val : Fin w.toList.length → α) = w.toList :=
    List.ofFn_getElem
  rw [hf y, hf z, hf x]; exact h

end Papers.arxiv_2105_00188
