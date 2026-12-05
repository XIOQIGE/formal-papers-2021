module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Peñaloza, "An Upper Bound for
   Provenance in ELHr", arXiv:2108.12774, https://arxiv.org/abs/2108.12774. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Language
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup

/-!
# Preliminaries for Provenance in $\mathcal{ELH}^r$

This module formalizes the algebraic and description-logic preliminaries of
`arXiv:2108.12774` (*An Upper Bound for Provenance in $\mathcal{ELH}^r$* by Rafael Peñaloza),
Section 2 (lines 683–793), Section 4 (Definition 4, lines 1046–1049), and Section 5
(lines 1163–1179).

## Main definitions

* `TrioMonomial`, `TrioMon`, `trioRep`, `TrioEquiv`: commutative idempotent monomials in the
  Trio semiring and $\mathbb{K}$-equivalence of languages (Definition 4).
* `firstOcc`, `LeftAbsorbMonomial`, `leftAbsorbRep`, `LeftAbsorbEquiv`: non-commutative
  left-absorbing monomials preserving first-occurrence order.
* `ConceptExpr`, `RhsExpr`, `Axiom`, `AnnotatedTBox`: general $\mathcal{ELH}^r$ syntax and
  annotated TBoxes with provenance labels in $N_V \cup \{1\}$.
* `NormAxiom`, `NormTBox`: $\mathcal{ELH}^r$ axioms in restricted normal form.
* `AnnotatedInterp`, `Entails`, `NormEntails`, `EntailsLA`, `NormEntailsLA`, `EntailsLALeft`:
  annotated interpretations and entailment for commutative Trio provenance, non-commutative
  left-absorbing provenance (right-multiplication matching Section 5 Example 3), and literal
  left-multiplication.

## Main results

* `LeftAbsorbMonomial.left_absorb`, `LeftAbsorbMonomial.absorb_middle`: left-absorption laws.
* `AnnotatedInterp.satisfies_iff_satisfiesLeft_trio`: left- and right-multiplication axiom
  satisfaction coincide identically in the commutative Trio semiring.
-/

public section

namespace Papers.arxiv_2108_12774

/-! ### Commutative Idempotent Monomials (Trio Semiring) -/

/-- A monomial in the commutative idempotent Trio semiring over `ℕ`-indexed provenance variables,
represented by the finite set of variables occurring in it. The empty set represents `1`. -/
abbrev TrioMonomial := Finset ℕ

/-- The Trio representative `[ω]` of a finite word `ω : List ℕ` modulo associativity,
commutativity, and idempotency. -/
@[expose] def trioRep (w : List ℕ) : TrioMonomial := w.toFinset

@[simp] theorem trioRep_nil : trioRep [] = ∅ := rfl

theorem trioRep_cons (v : ℕ) (w : List ℕ) : trioRep (v :: w) = insert v (trioRep w) := by
  simp [trioRep]

@[simp] theorem trioRep_singleton (v : ℕ) : trioRep [v] = {v} := by
  simp [trioRep]

@[simp] theorem trioRep_append (u v : List ℕ) : trioRep (u ++ v) = trioRep u ∪ trioRep v := by
  simp [trioRep]

@[simp] theorem mem_trioRep (w : List ℕ) (x : ℕ) : x ∈ trioRep w ↔ x ∈ w :=
  List.mem_toFinset

/-- Language equivalence modulo the Trio semiring (`L₁ ≡_K L₂`, Definition 4, `main.tex:1046-1049`):
two languages are $\mathbb{K}$-equivalent iff they yield the same set of Trio monomials. -/
def TrioEquiv (L₁ L₂ : Language ℕ) : Prop :=
  (trioRep '' (L₁ : Set (List ℕ))) = (trioRep '' (L₂ : Set (List ℕ)))

theorem trioEquiv_iff {L₁ L₂ : Language ℕ} :
    TrioEquiv L₁ L₂ ↔
      ∀ m : TrioMonomial, (∃ w ∈ L₁, trioRep w = m) ↔ (∃ w ∈ L₂, trioRep w = m) := by
  unfold TrioEquiv
  simp only [Set.ext_iff]
  rfl

theorem trioEquiv_refl (L : Language ℕ) : TrioEquiv L L := by
  unfold TrioEquiv
  rfl

theorem trioEquiv_symm {L₁ L₂ : Language ℕ} (h : TrioEquiv L₁ L₂) : TrioEquiv L₂ L₁ :=
  Eq.symm h

theorem trioEquiv_trans {L₁ L₂ L₃ : Language ℕ} (h₁ : TrioEquiv L₁ L₂) (h₂ : TrioEquiv L₂ L₃) :
    TrioEquiv L₁ L₃ :=
  Eq.trans h₁ h₂

/-! ### Non-Commutative Left-Absorbing Monomials -/

/-- Helper accumulating elements of a list in order of their first (leftmost) occurrence. -/
@[expose] def firstOccAux {α : Type*} [DecidableEq α] (seen : List α) : List α → List α
  | [] => []
  | a :: t => if a ∈ seen then firstOccAux seen t else a :: firstOccAux (a :: seen) t

@[simp] theorem firstOccAux_nil {α : Type*} [DecidableEq α] (seen : List α) :
    firstOccAux seen [] = [] := rfl

@[simp] theorem firstOccAux_cons {α : Type*} [DecidableEq α] (seen : List α) (a : α)
    (t : List α) :
    firstOccAux seen (a :: t) =
      if a ∈ seen then firstOccAux seen t else a :: firstOccAux (a :: seen) t := rfl

/-- Deduplicate a list while preserving the order of first (leftmost) occurrences,
representing a word in the free left-absorbing idempotent monoid (`[uvu] = [uv] ≠ [vu]`). -/
@[expose] def firstOcc {α : Type*} [DecidableEq α] (w : List α) : List α :=
  firstOccAux [] w

theorem firstOccAux_nil_left {α : Type*} [DecidableEq α] (w : List α) :
    firstOccAux [] w = firstOcc w := rfl

theorem firstOcc_cons {α : Type*} [DecidableEq α] (a : α) (t : List α) :
    firstOcc (a :: t) = a :: firstOccAux [a] t := rfl

private theorem mem_firstOccAux {α : Type*} [DecidableEq α] (seen w : List α) (x : α) :
    x ∈ firstOccAux seen w ↔ x ∈ w ∧ x ∉ seen := by
  induction w generalizing seen with
  | nil => simp [firstOccAux]
  | cons a t ih =>
    simp only [firstOccAux]
    split_ifs with ha
    · rw [ih]
      constructor
      · rintro ⟨ht, hx⟩; exact ⟨List.mem_cons_of_mem a ht, hx⟩
      · rintro ⟨h, hx⟩
        rcases List.mem_cons.mp h with rfl | ht
        · exact (hx ha).elim
        · exact ⟨ht, hx⟩
    · rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨ht, hx⟩)
        · exact ⟨List.mem_cons_self, ha⟩
        · exact ⟨List.mem_cons_of_mem a ht, fun h => hx (List.mem_cons_of_mem a h)⟩
      · rintro ⟨h, hx⟩
        rcases List.mem_cons.mp h with rfl | ht
        · exact Or.inl rfl
        · by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨ht, by simp [hxa, hx]⟩

theorem mem_firstOcc {α : Type*} [DecidableEq α] (w : List α) (x : α) :
    x ∈ firstOcc w ↔ x ∈ w := by
  simp [firstOcc, mem_firstOccAux]

private theorem nodup_firstOccAux {α : Type*} [DecidableEq α] (seen w : List α) :
    (firstOccAux seen w).Nodup := by
  induction w generalizing seen with
  | nil => simp [firstOccAux]
  | cons a t ih =>
    simp only [firstOccAux]
    split_ifs with ha
    · exact ih seen
    · rw [List.nodup_cons]
      refine ⟨?_, ih (a :: seen)⟩
      rw [mem_firstOccAux]
      simp

theorem nodup_firstOcc {α : Type*} [DecidableEq α] (w : List α) : (firstOcc w).Nodup :=
  nodup_firstOccAux [] w

private theorem firstOccAux_congr {α : Type*} [DecidableEq α] {s₁ s₂ : List α}
    (hs : ∀ x, x ∈ s₁ ↔ x ∈ s₂) (w : List α) :
    firstOccAux s₁ w = firstOccAux s₂ w := by
  induction w generalizing s₁ s₂ with
  | nil => rfl
  | cons a t ih =>
    simp only [firstOccAux, hs a]
    split_ifs with ha
    · exact ih hs
    · congr 1
      exact ih fun x => by simp [hs x]

private theorem firstOccAux_append {α : Type*} [DecidableEq α] (seen u v : List α) :
    firstOccAux seen (u ++ v) =
      firstOccAux seen u ++ firstOccAux (u ++ seen) v := by
  induction u generalizing seen with
  | nil => simp [firstOccAux]
  | cons a t ih =>
    simp only [List.cons_append, firstOccAux]
    split_ifs with ha
    · rw [ih seen]
      congr 1
      apply firstOccAux_congr
      intro x
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (ht | hx)
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr hx)
      · rintro (rfl | ht | hx)
        · exact Or.inr ha
        · exact Or.inl ht
        · exact Or.inr hx
    · rw [List.cons_append, ih (a :: seen)]
      congr 2
      apply firstOccAux_congr
      intro x
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (ht | rfl | hx)
        · exact Or.inr (Or.inl ht)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hx)
      · rintro (rfl | ht | hx)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl ht
        · exact Or.inr (Or.inr hx)

theorem firstOcc_append {α : Type*} [DecidableEq α] (u v : List α) :
    firstOcc (u ++ v) = firstOcc u ++ firstOccAux u v := by
  simpa [firstOcc] using firstOccAux_append ([] : List α) u v

theorem firstOccAux_eq_self_of_nodup_disjoint {α : Type*} [DecidableEq α] {seen w : List α}
    (hn : w.Nodup) (hd : ∀ x ∈ w, x ∉ seen) :
    firstOccAux seen w = w := by
  induction w generalizing seen with
  | nil => rfl
  | cons a t ih =>
    rw [List.nodup_cons] at hn
    simp only [firstOccAux, hd a List.mem_cons_self, ↓reduceIte]
    congr 1
    exact ih hn.2 fun x hx hxs => by
      rcases List.mem_cons.mp hxs with rfl | hxs'
      · exact hn.1 hx
      · exact hd x (List.mem_cons_of_mem a hx) hxs'

theorem firstOcc_eq_self_of_nodup {α : Type*} [DecidableEq α] {w : List α} (hn : w.Nodup) :
    firstOcc w = w :=
  firstOccAux_eq_self_of_nodup_disjoint hn (fun _ _ => List.not_mem_nil)

@[simp] theorem firstOcc_nil {α : Type*} [DecidableEq α] : firstOcc ([] : List α) = [] := rfl

@[simp] theorem firstOcc_singleton {α : Type*} [DecidableEq α] (a : α) :
    firstOcc [a] = [a] := rfl

@[simp] theorem firstOcc_idem {α : Type*} [DecidableEq α] (w : List α) :
    firstOcc (firstOcc w) = firstOcc w :=
  firstOcc_eq_self_of_nodup (nodup_firstOcc w)

private theorem firstOccAux_firstOccAux {α : Type*} [DecidableEq α] (s₁ s₂ w : List α) :
    firstOccAux s₁ (firstOccAux s₂ w) = firstOccAux (s₁ ++ s₂) w := by
  induction w generalizing s₁ s₂ with
  | nil => rfl
  | cons a t ih =>
    simp only [firstOccAux, List.mem_append]
    by_cases h₂ : a ∈ s₂
    · simp only [h₂, ↓reduceIte, or_true]
      exact ih s₁ s₂
    · simp only [h₂, ↓reduceIte, or_false]
      by_cases h₁ : a ∈ s₁
      · simp only [firstOccAux, h₁, ↓reduceIte]
        rw [ih s₁ (a :: s₂)]
        apply firstOccAux_congr
        intro x
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro (hx | rfl | hx)
          · exact Or.inl hx
          · exact Or.inl h₁
          · exact Or.inr hx
        · rintro (hx | hx)
          · exact Or.inl hx
          · exact Or.inr (Or.inr hx)
      · simp only [firstOccAux, h₁, ↓reduceIte]
        congr 1
        rw [ih (a :: s₁) (a :: s₂)]
        apply firstOccAux_congr
        intro x
        simp only [List.mem_append, List.mem_cons]
        constructor
        · rintro ((rfl | hx) | (rfl | hx))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hx)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hx)
        · rintro (rfl | hx | hx)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr hx)
          · exact Or.inr (Or.inr hx)

theorem firstOcc_append_firstOcc_left {α : Type*} [DecidableEq α] (u v : List α) :
    firstOcc (firstOcc u ++ v) = firstOcc (u ++ v) := by
  rw [firstOcc_append, firstOcc_append, firstOcc_idem]
  congr 1
  apply firstOccAux_congr
  intro x
  exact mem_firstOcc u x

theorem firstOcc_append_firstOcc_right {α : Type*} [DecidableEq α] (u v : List α) :
    firstOcc (u ++ firstOcc v) = firstOcc (u ++ v) := by
  rw [firstOcc_append, firstOcc_append]
  congr 1
  simpa [firstOcc] using firstOccAux_firstOccAux u [] v

theorem firstOcc_append_eq_left_of_subset {α : Type*} [DecidableEq α] {u v : List α}
    (h : ∀ x ∈ v, x ∈ u) : firstOcc (u ++ v) = firstOcc u := by
  rw [firstOcc_append]
  suffices firstOccAux u v = [] by simp [this]
  induction v with
  | nil => rfl
  | cons a t ih =>
    simp only [firstOccAux, h a List.mem_cons_self, ↓reduceIte]
    exact ih fun x hx => h x (List.mem_cons_of_mem a hx)

theorem firstOcc_eq_nil_iff {α : Type*} [DecidableEq α] {w : List α} :
    firstOcc w = [] ↔ w = [] := by
  constructor
  · intro h
    cases w with
    | nil => rfl
    | cons a t => simp [firstOcc, firstOccAux] at h
  · rintro rfl; rfl

theorem firstOcc_cons_of_not_mem {α : Type*} [DecidableEq α] {a : α} {w : List α} (h : a ∉ w) :
    firstOcc (a :: w) = a :: firstOcc w := by
  have h1 : firstOcc ([a] ++ w) = [a] ++ firstOccAux [a] w := firstOcc_append [a] w
  have h2 : firstOccAux [a] w = firstOccAux [] w := by
    suffices ∀ s : List α, ∀ u : List α, a ∉ u → firstOccAux (s ++ [a]) u = firstOccAux s u by
      simpa using this [] w h
    intro s u hu
    induction u generalizing s with
    | nil => rfl
    | cons c r ihr =>
      have hca : c ≠ a := fun hc => hu (hc ▸ List.mem_cons_self)
      have hr : a ∉ r := fun hmem => hu (List.mem_cons_of_mem c hmem)
      simp only [firstOccAux, List.mem_append, List.mem_singleton, hca, or_false]
      split_ifs with hc
      · exact ihr s hr
      · congr 1
        exact ihr (c :: s) hr
  exact h1.trans (by rw [h2]; rfl)

theorem firstOcc_filter_eq {α : Type*} [DecidableEq α] (p : α → Bool) (w : List α) :
    firstOcc (w.filter p) = (firstOcc w).filter p := by
  suffices ∀ seen : List α,
      firstOccAux (seen.filter p) (w.filter p) = (firstOccAux seen w).filter p by
    simpa [firstOcc] using this []
  intro seen
  induction w generalizing seen with
  | nil => rfl
  | cons a t ih =>
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ↓reduceIte, firstOccAux]
      have hmem : a ∈ seen.filter p ↔ a ∈ seen := by simp [List.mem_filter, hp]
      by_cases ha : a ∈ seen
      · have hap : a ∈ seen.filter p := hmem.mpr ha
        simp only [hap, ha, ↓reduceIte]
        exact ih seen
      · have hap : a ∉ seen.filter p := fun h => ha (hmem.mp h)
        simp only [hap, ha, ↓reduceIte, List.filter_cons, hp]
        congr 1
        simpa [List.filter_cons, hp] using ih (a :: seen)
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, firstOccAux]
      by_cases ha : a ∈ seen
      · simp only [ha, ↓reduceIte]
        exact ih seen
      · simp only [ha, ↓reduceIte, List.filter_cons, hpf, Bool.false_eq_true]
        simpa [List.filter_cons, hpf] using ih (a :: seen)

/-- An element of the free left-absorbing idempotent monoid on `ℕ` (Section 5,
`main.tex:1169-1171`), represented canonically as a duplicate-free list of variables in
first-occurrence order. -/
@[ext]
structure LeftAbsorbMonomial where
  /-- The canonical duplicate-free list of variables in order of first occurrence. -/
  word : List ℕ
  /-- Every variable appears at most once. -/
  nodup : word.Nodup
  deriving DecidableEq

/-- The empty left-absorbing monomial `1`. -/
@[expose] def LeftAbsorbMonomial.one : LeftAbsorbMonomial := ⟨[], List.nodup_nil⟩

/-- Left-absorbing product of two monomials: retains the first occurrence of each variable. -/
@[expose] def LeftAbsorbMonomial.mul (m n : LeftAbsorbMonomial) : LeftAbsorbMonomial :=
  ⟨firstOcc (m.word ++ n.word), nodup_firstOcc _⟩

/-- Canonical map sending a word `w : List ℕ` to its left-absorbing representative `[w]`. -/
@[expose] def leftAbsorbRep (w : List ℕ) : LeftAbsorbMonomial :=
  ⟨firstOcc w, nodup_firstOcc w⟩

@[simp] theorem leftAbsorbRep_word (w : List ℕ) : (leftAbsorbRep w).word = firstOcc w := rfl

/-- Singleton left-absorbing monomial for a provenance variable `v ∈ N_V`. -/
@[expose] def LeftAbsorbMonomial.var (v : ℕ) : LeftAbsorbMonomial :=
  ⟨[v], List.nodup_singleton v⟩

instance : One LeftAbsorbMonomial := ⟨LeftAbsorbMonomial.one⟩
instance : Mul LeftAbsorbMonomial := ⟨LeftAbsorbMonomial.mul⟩

@[simp] theorem LeftAbsorbMonomial.one_word : (1 : LeftAbsorbMonomial).word = [] := rfl

@[simp] theorem LeftAbsorbMonomial.mul_word (m n : LeftAbsorbMonomial) :
    (m * n).word = firstOcc (m.word ++ n.word) := rfl

@[simp] theorem LeftAbsorbMonomial.var_word (v : ℕ) :
    (LeftAbsorbMonomial.var v).word = [v] := rfl

@[simp] theorem leftAbsorbRep_nil : leftAbsorbRep [] = 1 := rfl

@[simp] theorem leftAbsorbRep_singleton (v : ℕ) :
    leftAbsorbRep [v] = LeftAbsorbMonomial.var v := rfl

@[simp] theorem leftAbsorbRep_append (u v : List ℕ) :
    leftAbsorbRep (u ++ v) = leftAbsorbRep u * leftAbsorbRep v := by
  ext
  simp [leftAbsorbRep, firstOcc_append_firstOcc_left, firstOcc_append_firstOcc_right]

theorem LeftAbsorbMonomial.one_mul (m : LeftAbsorbMonomial) : 1 * m = m := by
  ext
  simp [firstOcc_eq_self_of_nodup m.nodup]

theorem LeftAbsorbMonomial.mul_one (m : LeftAbsorbMonomial) : m * 1 = m := by
  ext
  simp [firstOcc_eq_self_of_nodup m.nodup]

theorem LeftAbsorbMonomial.mul_assoc (m n k : LeftAbsorbMonomial) : (m * n) * k = m * (n * k) := by
  ext
  simp [firstOcc_append_firstOcc_left, firstOcc_append_firstOcc_right, List.append_assoc]

instance : Monoid LeftAbsorbMonomial where
  one_mul := LeftAbsorbMonomial.one_mul
  mul_one := LeftAbsorbMonomial.mul_one
  mul_assoc := LeftAbsorbMonomial.mul_assoc

/-- Left-absorption law: `(m * n) * m = m * n`. -/
theorem LeftAbsorbMonomial.left_absorb (m n : LeftAbsorbMonomial) : (m * n) * m = m * n := by
  ext
  simp only [mul_word]
  rw [firstOcc_append_firstOcc_left,
    firstOcc_append_eq_left_of_subset (fun x hx => List.mem_append_left n.word hx)]

/-- General left-absorption of a repeated prefix `k`: `(k * r) * (p * k * q) = k * r * p * q`. -/
theorem LeftAbsorbMonomial.absorb_middle (k r p q : LeftAbsorbMonomial) :
    (k * r) * (p * k * q) = k * r * p * q := by
  apply LeftAbsorbMonomial.ext
  simp only [mul_word, firstOcc_append_firstOcc_left, firstOcc_append_firstOcc_right]
  have hsub : ∀ x ∈ k.word, x ∈ (k.word ++ r.word) ++ p.word := fun x hx =>
    List.mem_append_left _ (List.mem_append_left _ hx)
  calc
    firstOcc ((k.word ++ r.word) ++ ((p.word ++ k.word) ++ q.word))
        = firstOcc ((((k.word ++ r.word) ++ p.word) ++ k.word) ++ q.word) := by
            simp only [List.append_assoc]
    _ = firstOcc (firstOcc (((k.word ++ r.word) ++ p.word) ++ k.word) ++ q.word) := by
            rw [firstOcc_append_firstOcc_left]
    _ = firstOcc (firstOcc ((k.word ++ r.word) ++ p.word) ++ q.word) := by
            rw [firstOcc_append_eq_left_of_subset hsub]
    _ = firstOcc (((k.word ++ r.word) ++ p.word) ++ q.word) := by
            rw [firstOcc_append_firstOcc_left]

/-- Idempotency in `LeftAbsorbMonomial`: `m * m = m`. -/
theorem LeftAbsorbMonomial.mul_self (m : LeftAbsorbMonomial) : m * m = m := by
  simpa using LeftAbsorbMonomial.left_absorb m 1

/-- Language equivalence modulo left-absorbing non-commutative product. -/
def LeftAbsorbEquiv (L₁ L₂ : Language ℕ) : Prop :=
  (leftAbsorbRep '' (L₁ : Set (List ℕ))) = (leftAbsorbRep '' (L₂ : Set (List ℕ)))

theorem leftAbsorbEquiv_iff {L₁ L₂ : Language ℕ} :
    LeftAbsorbEquiv L₁ L₂ ↔
      ∀ m : LeftAbsorbMonomial,
        (∃ w ∈ L₁, leftAbsorbRep w = m) ↔ (∃ w ∈ L₂, leftAbsorbRep w = m) := by
  unfold LeftAbsorbEquiv
  simp only [Set.ext_iff]
  rfl

/-! ### $\mathcal{ELH}^r$ Syntax and Restricted Normal Form -/

/-- Left-hand-side $\mathcal{ELH}^r$ concept expressions (`main.tex:718`):
`C ::= A | ∃R.C | C ⊓ C | ⊤`, with concept names `A ∈ ℕ` and role names `R ∈ ℕ`. -/
inductive ConceptExpr where
  | top : ConceptExpr
  | name (A : ℕ) : ConceptExpr
  | and (C₁ C₂ : ConceptExpr) : ConceptExpr
  | existsRole (R : ℕ) (C : ConceptExpr) : ConceptExpr
  deriving DecidableEq, Repr

/-- Right-hand-side $\mathcal{ELH}^r$ concept expressions (`main.tex:719`):
`D ::= A | ∃R`, with `A ∈ ℕ` and `R ∈ ℕ`. -/
inductive RhsExpr where
  | name (A : ℕ) : RhsExpr
  | existsSome (R : ℕ) : RhsExpr
  deriving DecidableEq, Repr

/-- General $\mathcal{ELH}^r$ axioms (`main.tex:715-725`): GCIs `C ⊑ D`, role inclusions `R ⊑ S`,
and range restrictions `ran(R) ⊑ A`. -/
inductive Axiom where
  | gci (C : ConceptExpr) (D : RhsExpr) : Axiom
  | ri (R S : ℕ) : Axiom
  | rr (R A : ℕ) : Axiom
  deriving DecidableEq, Repr

/-- Provenance annotation on a TBox axiom (`main.tex:733`): `none` represents `1` and `some v`
represents a provenance variable `v ∈ N_V`. -/
abbrev Annotation := Option ℕ

/-- The word over `ℕ` corresponding to an axiom annotation: `[]` for `1`, `[v]` for `some v`. -/
@[expose] def Annotation.toWord : Annotation → List ℕ
  | none => []
  | some v => [v]

@[simp] theorem Annotation.toWord_none : Annotation.toWord none = [] := rfl
@[simp] theorem Annotation.toWord_some (v : ℕ) : Annotation.toWord (some v) = [v] := rfl

/-- The Trio monomial of an axiom annotation. -/
@[expose] def Annotation.toTrio (a : Annotation) : TrioMonomial := trioRep a.toWord

@[simp] theorem Annotation.toTrio_none : Annotation.toTrio none = ∅ := rfl
@[simp] theorem Annotation.toTrio_some (v : ℕ) : Annotation.toTrio (some v) = {v} := by
  simp [Annotation.toTrio]

theorem Annotation.toTrio_eq_trioRep (a : Annotation) : a.toTrio = trioRep a.toWord := rfl

/-- The left-absorbing monomial of an axiom annotation. -/
@[expose] def Annotation.toLA (a : Annotation) : LeftAbsorbMonomial := leftAbsorbRep a.toWord

@[simp] theorem Annotation.toLA_none : Annotation.toLA none = 1 := rfl
@[simp] theorem Annotation.toLA_some (v : ℕ) :
    Annotation.toLA (some v) = LeftAbsorbMonomial.var v := rfl

theorem Annotation.toLA_eq_leftAbsorbRep (a : Annotation) :
    a.toLA = leftAbsorbRep a.toWord := rfl

/-- An annotated general $\mathcal{ELH}^r$ TBox: a finite list of annotated axioms. -/
abbrev AnnotatedTBox := List (Axiom × Annotation)

/-- Atomic concept or `⊤`, represented by `Option ℕ` (`none = ⊤`, `some A = A`). -/
abbrev OptConcept := Option ℕ

/-- Embed an optional concept (`⊤` or `A`) into `ConceptExpr`. -/
@[expose] def OptConcept.toExpr : OptConcept → ConceptExpr
  | none => .top
  | some A => .name A

@[simp] theorem OptConcept.toExpr_none : OptConcept.toExpr none = .top := rfl
@[simp] theorem OptConcept.toExpr_some (A : ℕ) : OptConcept.toExpr (some A) = .name A := rfl

/-- $\mathcal{ELH}^r$ axioms in restricted normal form (`main.tex:927`, Table 1). -/
inductive NormAxiom where
  | subConcept (lhs : OptConcept) (rhs : ℕ) : NormAxiom
  | andSub (lhs₁ lhs₂ : OptConcept) (rhs : ℕ) : NormAxiom
  | existsSub (role : ℕ) (filler : OptConcept) (rhs : ℕ) : NormAxiom
  | subExists (lhs : OptConcept) (role : ℕ) : NormAxiom
  | roleSub (sub sup : ℕ) : NormAxiom
  | ranSub (role rhs : ℕ) : NormAxiom
  deriving DecidableEq, Repr

/-- Embed a normalized $\mathcal{ELH}^r$ axiom into general `Axiom`. -/
@[expose] def NormAxiom.toAxiom : NormAxiom → Axiom
  | .subConcept lhs rhs => .gci lhs.toExpr (.name rhs)
  | .andSub lhs₁ lhs₂ rhs => .gci (.and lhs₁.toExpr lhs₂.toExpr) (.name rhs)
  | .existsSub r filler rhs => .gci (.existsRole r filler.toExpr) (.name rhs)
  | .subExists lhs r => .gci lhs.toExpr (.existsSome r)
  | .roleSub r s => .ri r s
  | .ranSub r a => .rr r a

@[simp] theorem NormAxiom.toAxiom_subConcept (lhs : OptConcept) (rhs : ℕ) :
    (NormAxiom.subConcept lhs rhs).toAxiom = .gci lhs.toExpr (.name rhs) := rfl
@[simp] theorem NormAxiom.toAxiom_andSub (l₁ l₂ : OptConcept) (rhs : ℕ) :
    (NormAxiom.andSub l₁ l₂ rhs).toAxiom = .gci (.and l₁.toExpr l₂.toExpr) (.name rhs) := rfl
@[simp] theorem NormAxiom.toAxiom_existsSub (r : ℕ) (f : OptConcept) (rhs : ℕ) :
    (NormAxiom.existsSub r f rhs).toAxiom = .gci (.existsRole r f.toExpr) (.name rhs) := rfl
@[simp] theorem NormAxiom.toAxiom_subExists (lhs : OptConcept) (r : ℕ) :
    (NormAxiom.subExists lhs r).toAxiom = .gci lhs.toExpr (.existsSome r) := rfl
@[simp] theorem NormAxiom.toAxiom_roleSub (r s : ℕ) :
    (NormAxiom.roleSub r s).toAxiom = .ri r s := rfl
@[simp] theorem NormAxiom.toAxiom_ranSub (r a : ℕ) :
    (NormAxiom.ranSub r a).toAxiom = .rr r a := rfl

/-- An annotated normalized $\mathcal{ELH}^r$ TBox. -/
abbrev NormTBox := List (NormAxiom × Annotation)

/-- Embed an annotated normalized TBox as a general annotated TBox. -/
@[expose] def NormTBox.toTBox (T : NormTBox) : AnnotatedTBox :=
  T.map fun p => (p.1.toAxiom, p.2)

@[simp] theorem NormTBox.toTBox_nil : NormTBox.toTBox [] = [] := rfl
@[simp] theorem NormTBox.toTBox_cons (p : NormAxiom × Annotation) (T : NormTBox) :
    NormTBox.toTBox (p :: T) = (p.1.toAxiom, p.2) :: T.toTBox := rfl
@[simp] theorem NormTBox.toTBox_append (T₁ T₂ : NormTBox) :
    NormTBox.toTBox (T₁ ++ T₂) = T₁.toTBox ++ T₂.toTBox := List.map_append
theorem NormTBox.mem_toTBox_iff {T : NormTBox} {q : Axiom × Annotation} :
    q ∈ T.toTBox ↔ ∃ p ∈ T, (p.1.toAxiom, p.2) = q := List.mem_map

/-! ### Annotated Interpretations and Entailment -/

/-- An annotated interpretation (`main.tex:739-756`) over an abstract monomial monoid `M`
(instantiated with `TrioMon` in Sections 2–4 and `LeftAbsorbMonomial` in Section 5). -/
structure AnnotatedInterp.{u, v, w} (M : Type u) where
  /-- Non-empty individual domain `Δ^I`. -/
  dom : Type v
  /-- Non-emptiness of `Δ^I`. -/
  nonempty_dom : Nonempty dom
  /-- Non-empty domain of monomials `Δ_m^I`. -/
  monDom : Type w
  /-- Interpretation of monomials `m ↦ m^I`, faithful to equality in `M`. -/
  interpMon : M → monDom
  /-- Injectivity of `interpMon` (`m^I = n^I ↔ m = n` in `M`). -/
  interpMon_inj : Function.Injective interpMon
  /-- Interpretation of concept names `A^I ⊆ Δ^I × Δ_m^I`. -/
  concept : ℕ → dom → monDom → Prop
  /-- Interpretation of role names `R^I ⊆ Δ^I × Δ^I × Δ_m^I`. -/
  role : ℕ → dom → dom → monDom → Prop

section Semantics

variable {M : Type*} [Monoid M]

/-- Evaluation of left-hand-side $\mathcal{ELH}^r$ concept expressions (`main.tex:760-770`). -/
def AnnotatedInterp.evalConcept (I : AnnotatedInterp M) : ConceptExpr → I.dom → I.monDom → Prop
  | .top, _, μ => μ = I.interpMon 1
  | .name A, d, μ => I.concept A d μ
  | .and C₁ C₂, d, μ =>
      ∃ m₁ m₂ : M, μ = I.interpMon (m₁ * m₂) ∧
        I.evalConcept C₁ d (I.interpMon m₁) ∧ I.evalConcept C₂ d (I.interpMon m₂)
  | .existsRole R C, d, μ =>
      ∃ e : I.dom, ∃ m₁ m₂ : M, μ = I.interpMon (m₁ * m₂) ∧
        I.role R d e (I.interpMon m₁) ∧ I.evalConcept C e (I.interpMon m₂)

/-- Evaluation of right-hand-side $\mathcal{ELH}^r$ concept expressions (`main.tex:762-763`). -/
def AnnotatedInterp.evalRhs (I : AnnotatedInterp M) : RhsExpr → I.dom → I.monDom → Prop
  | .name A, d, μ => I.concept A d μ
  | .existsSome R, d, μ => ∃ e : I.dom, I.role R d e μ

/-- Evaluation of role range `ran(R)^I` (`main.tex:765-766`). -/
def AnnotatedInterp.evalRan (I : AnnotatedInterp M) (R : ℕ) (e : I.dom) (μ : I.monDom) : Prop :=
  ∃ d : I.dom, I.role R d e μ

/-- Axiom satisfaction using right-multiplication `(d, n^I) ∈ C^I → (d, (n * m)^I) ∈ D^I`.
In the commutative Trio semiring this coincides identically with left-multiplication; in the
non-commutative left-absorbing case (Section 5) it matches Example 3 (`main.tex:1175-1179`). -/
def AnnotatedInterp.Satisfies (I : AnnotatedInterp M) (α : Axiom) (m : M) : Prop :=
  match α with
  | .gci C D => ∀ d : I.dom, ∀ n : M,
      I.evalConcept C d (I.interpMon n) → I.evalRhs D d (I.interpMon (n * m))
  | .ri R S => ∀ d e : I.dom, ∀ n : M,
      I.role R d e (I.interpMon n) → I.role S d e (I.interpMon (n * m))
  | .rr R A => ∀ e : I.dom, ∀ n : M,
      I.evalRan R e (I.interpMon n) → I.concept A e (I.interpMon (n * m))

/-- Axiom satisfaction using literal left-multiplication `(d, n^I) ∈ C^I → (d, (m * n)^I) ∈ D^I`
(`main.tex:774-777`), retained to state exact Section 5 formalization-note counterexamples. -/
def AnnotatedInterp.SatisfiesLeft (I : AnnotatedInterp M) (α : Axiom) (m : M) : Prop :=
  match α with
  | .gci C D => ∀ d : I.dom, ∀ n : M,
      I.evalConcept C d (I.interpMon n) → I.evalRhs D d (I.interpMon (m * n))
  | .ri R S => ∀ d e : I.dom, ∀ n : M,
      I.role R d e (I.interpMon n) → I.role S d e (I.interpMon (m * n))
  | .rr R A => ∀ e : I.dom, ∀ n : M,
      I.evalRan R e (I.interpMon n) → I.concept A e (I.interpMon (m * n))

/-- Model relation `I ⊨ T` with respect to an annotation embedding `emb : Annotation → M`. -/
def AnnotatedInterp.Models (I : AnnotatedInterp M) (emb : Annotation → M) (T : AnnotatedTBox) :
    Prop :=
  ∀ p ∈ T, I.Satisfies p.1 (emb p.2)

/-- Left-multiplication model relation `I ⊨_L T`. -/
def AnnotatedInterp.ModelsLeft (I : AnnotatedInterp M) (emb : Annotation → M) (T : AnnotatedTBox) :
    Prop :=
  ∀ p ∈ T, I.SatisfiesLeft p.1 (emb p.2)

@[simp] theorem AnnotatedInterp.evalConcept_top (I : AnnotatedInterp M) (d : I.dom)
    (μ : I.monDom) : I.evalConcept .top d μ ↔ μ = I.interpMon 1 := Iff.rfl

@[simp] theorem AnnotatedInterp.evalConcept_name (I : AnnotatedInterp M) (A : ℕ) (d : I.dom)
    (μ : I.monDom) : I.evalConcept (.name A) d μ ↔ I.concept A d μ := Iff.rfl

theorem AnnotatedInterp.evalConcept_and_iff (I : AnnotatedInterp M) (C₁ C₂ : ConceptExpr)
    (d : I.dom) (μ : I.monDom) :
    I.evalConcept (.and C₁ C₂) d μ ↔
      ∃ m₁ m₂ : M, μ = I.interpMon (m₁ * m₂) ∧
        I.evalConcept C₁ d (I.interpMon m₁) ∧ I.evalConcept C₂ d (I.interpMon m₂) := Iff.rfl

theorem AnnotatedInterp.evalConcept_existsRole_iff (I : AnnotatedInterp M) (R : ℕ)
    (C : ConceptExpr) (d : I.dom) (μ : I.monDom) :
    I.evalConcept (.existsRole R C) d μ ↔
      ∃ e : I.dom, ∃ m₁ m₂ : M, μ = I.interpMon (m₁ * m₂) ∧
        I.role R d e (I.interpMon m₁) ∧ I.evalConcept C e (I.interpMon m₂) := Iff.rfl

omit [Monoid M] in
@[simp] theorem AnnotatedInterp.evalRhs_name (I : AnnotatedInterp M) (A : ℕ) (d : I.dom)
    (μ : I.monDom) : I.evalRhs (.name A) d μ ↔ I.concept A d μ := Iff.rfl

omit [Monoid M] in
theorem AnnotatedInterp.evalRhs_existsSome_iff (I : AnnotatedInterp M) (R : ℕ) (d : I.dom)
    (μ : I.monDom) : I.evalRhs (.existsSome R) d μ ↔ ∃ e : I.dom, I.role R d e μ := Iff.rfl

omit [Monoid M] in
theorem AnnotatedInterp.evalRan_iff (I : AnnotatedInterp M) (R : ℕ) (e : I.dom) (μ : I.monDom) :
    I.evalRan R e μ ↔ ∃ d : I.dom, I.role R d e μ := Iff.rfl

theorem AnnotatedInterp.satisfies_gci_iff (I : AnnotatedInterp M) (C : ConceptExpr) (D : RhsExpr)
    (m : M) :
    I.Satisfies (.gci C D) m ↔
      ∀ d : I.dom, ∀ n : M,
        I.evalConcept C d (I.interpMon n) → I.evalRhs D d (I.interpMon (n * m)) := Iff.rfl

theorem AnnotatedInterp.satisfies_ri_iff (I : AnnotatedInterp M) (R S : ℕ) (m : M) :
    I.Satisfies (.ri R S) m ↔
      ∀ d e : I.dom, ∀ n : M,
        I.role R d e (I.interpMon n) → I.role S d e (I.interpMon (n * m)) := Iff.rfl

theorem AnnotatedInterp.satisfies_rr_iff (I : AnnotatedInterp M) (R A : ℕ) (m : M) :
    I.Satisfies (.rr R A) m ↔
      ∀ e : I.dom, ∀ n : M,
        I.evalRan R e (I.interpMon n) → I.concept A e (I.interpMon (n * m)) := Iff.rfl

theorem AnnotatedInterp.satisfiesLeft_gci_iff (I : AnnotatedInterp M) (C : ConceptExpr)
    (D : RhsExpr) (m : M) :
    I.SatisfiesLeft (.gci C D) m ↔
      ∀ d : I.dom, ∀ n : M,
        I.evalConcept C d (I.interpMon n) → I.evalRhs D d (I.interpMon (m * n)) := Iff.rfl

theorem AnnotatedInterp.satisfiesLeft_ri_iff (I : AnnotatedInterp M) (R S : ℕ) (m : M) :
    I.SatisfiesLeft (.ri R S) m ↔
      ∀ d e : I.dom, ∀ n : M,
        I.role R d e (I.interpMon n) → I.role S d e (I.interpMon (m * n)) := Iff.rfl

theorem AnnotatedInterp.satisfiesLeft_rr_iff (I : AnnotatedInterp M) (R A : ℕ) (m : M) :
    I.SatisfiesLeft (.rr R A) m ↔
      ∀ e : I.dom, ∀ n : M,
        I.evalRan R e (I.interpMon n) → I.concept A e (I.interpMon (m * n)) := Iff.rfl

theorem AnnotatedInterp.models_iff (I : AnnotatedInterp M) (emb : Annotation → M)
    (T : AnnotatedTBox) :
    I.Models emb T ↔ ∀ p ∈ T, I.Satisfies p.1 (emb p.2) := Iff.rfl

theorem AnnotatedInterp.modelsLeft_iff (I : AnnotatedInterp M) (emb : Annotation → M)
    (T : AnnotatedTBox) :
    I.ModelsLeft emb T ↔ ∀ p ∈ T, I.SatisfiesLeft p.1 (emb p.2) := Iff.rfl

end Semantics

/-- Commutative idempotent monoid wrapper for `TrioMonomial` (`1 = ∅`, `m * n = m ∪ n`). -/
@[ext]
structure TrioMon where
  /-- Underlying finite set of provenance variables. -/
  vars : TrioMonomial
  deriving DecidableEq

instance : One TrioMon := ⟨⟨∅⟩⟩
instance : Mul TrioMon := ⟨fun a b => ⟨a.vars ∪ b.vars⟩⟩

instance : CommMonoid TrioMon where
  mul_assoc a b c := by ext x; simp [HMul.hMul, Mul.mul, Finset.union_assoc]
  one_mul a := by ext x; simp [OfNat.ofNat, One.one, HMul.hMul, Mul.mul]
  mul_one a := by ext x; simp [OfNat.ofNat, One.one, HMul.hMul, Mul.mul]
  mul_comm a b := by ext x; simp [HMul.hMul, Mul.mul, Finset.union_comm]

@[simp] theorem TrioMon.one_vars : (1 : TrioMon).vars = ∅ := rfl
@[simp] theorem TrioMon.mul_vars (a b : TrioMon) : (a * b).vars = a.vars ∪ b.vars := rfl

theorem TrioMon.mul_self (a : TrioMon) : a * a = a := by
  ext x; simp

/-- Map a word to `TrioMon`. -/
@[expose] def toTrioMon (w : List ℕ) : TrioMon := ⟨trioRep w⟩

@[simp] theorem toTrioMon_vars (w : List ℕ) : (toTrioMon w).vars = trioRep w := rfl

/-- Map an annotation to `TrioMon`. -/
@[expose] def Annotation.toTrioMon (a : Annotation) : TrioMon := ⟨a.toTrio⟩

@[simp] theorem Annotation.toTrioMon_vars (a : Annotation) : a.toTrioMon.vars = a.toTrio := rfl
@[simp] theorem Annotation.toTrioMon_none : Annotation.toTrioMon none = 1 := rfl
@[simp] theorem Annotation.toTrioMon_some (v : ℕ) :
    Annotation.toTrioMon (some v) = ⟨{v}⟩ := by ext x; simp [Annotation.toTrioMon]

@[simp] theorem toTrioMon_nil : toTrioMon [] = 1 := rfl
@[simp] theorem toTrioMon_append (u v : List ℕ) :
    toTrioMon (u ++ v) = toTrioMon u * toTrioMon v := by
  ext x; simp [toTrioMon]

/-- In the commutative Trio semiring, left-multiplication and right-multiplication satisfaction
are identical. -/
theorem AnnotatedInterp.satisfies_iff_satisfiesLeft_trio (I : AnnotatedInterp TrioMon)
    (α : Axiom) (m : TrioMon) : I.Satisfies α m ↔ I.SatisfiesLeft α m := by
  cases α <;> simp [AnnotatedInterp.Satisfies, AnnotatedInterp.SatisfiesLeft, mul_comm]

/-- Semantic entailment `T ⊨ (α, m)` in commutative $\mathcal{ELH}^r$ (Trio semiring),
quantifying over all annotated interpretations in universe `0`. -/
def Entails (T : AnnotatedTBox) (α : Axiom) (m : TrioMonomial) : Prop :=
  ∀ I : AnnotatedInterp.{0, 0, 0} TrioMon,
    I.Models Annotation.toTrioMon T → I.Satisfies α ⟨m⟩

theorem entails_iff (T : AnnotatedTBox) (α : Axiom) (m : TrioMonomial) :
    Entails T α m ↔
      ∀ I : AnnotatedInterp.{0, 0, 0} TrioMon,
        I.Models Annotation.toTrioMon T → I.Satisfies α ⟨m⟩ := Iff.rfl

/-- Semantic entailment `T ⊨ (α, m)` for a normalized TBox in commutative $\mathcal{ELH}^r$. -/
def NormEntails (T : NormTBox) (α : Axiom) (m : TrioMonomial) : Prop :=
  Entails T.toTBox α m

theorem normEntails_iff (T : NormTBox) (α : Axiom) (m : TrioMonomial) :
    NormEntails T α m ↔ Entails T.toTBox α m := Iff.rfl

/-- Semantic entailment `T ⊨_LA (α, m)` in non-commutative left-absorbing $\mathcal{ELH}^r$
(right-multiplication convention matching Section 5 Example 3). -/
def EntailsLA (T : AnnotatedTBox) (α : Axiom) (m : LeftAbsorbMonomial) : Prop :=
  ∀ I : AnnotatedInterp.{0, 0, 0} LeftAbsorbMonomial,
    I.Models Annotation.toLA T → I.Satisfies α m

theorem entailsLA_iff (T : AnnotatedTBox) (α : Axiom) (m : LeftAbsorbMonomial) :
    EntailsLA T α m ↔
      ∀ I : AnnotatedInterp.{0, 0, 0} LeftAbsorbMonomial,
        I.Models Annotation.toLA T → I.Satisfies α m := Iff.rfl

/-- Semantic entailment for a normalized TBox in non-commutative left-absorbing
$\mathcal{ELH}^r$. -/
def NormEntailsLA (T : NormTBox) (α : Axiom) (m : LeftAbsorbMonomial) : Prop :=
  EntailsLA T.toTBox α m

theorem normEntailsLA_iff (T : NormTBox) (α : Axiom) (m : LeftAbsorbMonomial) :
    NormEntailsLA T α m ↔ EntailsLA T.toTBox α m := Iff.rfl

/-- Literal left-multiplication entailment in non-commutative left-absorbing $\mathcal{ELH}^r$
(`main.tex:774-777`), used for Section 5 formalization-note counterexamples. -/
def EntailsLALeft (T : AnnotatedTBox) (α : Axiom) (m : LeftAbsorbMonomial) : Prop :=
  ∀ I : AnnotatedInterp.{0, 0, 0} LeftAbsorbMonomial,
    I.ModelsLeft Annotation.toLA T → I.SatisfiesLeft α m

theorem entailsLALeft_iff (T : AnnotatedTBox) (α : Axiom) (m : LeftAbsorbMonomial) :
    EntailsLALeft T α m ↔
      ∀ I : AnnotatedInterp.{0, 0, 0} LeftAbsorbMonomial,
        I.ModelsLeft Annotation.toLA T → I.SatisfiesLeft α m := Iff.rfl

end Papers.arxiv_2108_12774
