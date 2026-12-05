module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Defant, Nathan Williams, "Semidistrim
   Lattices", arXiv:2111.08122, https://arxiv.org/abs/2111.08122. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice
public import Mathlib.Order.Cover
public import Mathlib.Order.Sublattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Logic.Equiv.Defs

/-!
# Examples and Counterexamples for Semidistrim Lattices (Figures 1–8)

This module provides a verified finite-lattice builder from Hasse cover edge tables and constructs
the concrete finite lattices appearing in Figures 1–8 of Colin Defant and Nathan Williams,
*Semidistrim Lattices* (`arXiv:2111.08122v1`). Figures 9–12 and computable lattice-property
validators are formalized in `Papers/arxiv_2111_08122/Examples2.lean`, and the concrete separation
theorems are formalized in `Papers/arxiv_2111_08122/SeparatingLattices.lean`.

## Main declarations

- **Verified finite-lattice and Hasse-diagram builder**: `finAll`, `finAny`, `finFind`,
  `rowMaskLe`, `hasEdge`, `isJoinBound`, `isMeetBound`, `isValidLatticeTable`, `isCovBy`,
  `matchesHasseEdges`, `tableSup`, `tableInf`, `latticeOfTable`, `boundedOrderOfTable`,
  `decidableLEOfTable`, `decidableLTOfTable`, `decidableCovByOfTable`, `latticeOfEquiv`,
  `boundedOrderOfEquiv`, `decidableLEOfEquiv`, `decidableLTOfEquiv`, `decidableCovByOfEquiv`,
  `covBy_iff_ofEquiv`, `countEdgesAux`, `countEdgesInTable_eq`, `card_covBy_ofEquiv`.
- **Concrete lattice carriers and cover characterizations (Figures 1–8)**:
  - `Fig1Left` (6 elements, 6 covers): semidistributive lattice that is not trim.
  - `Fig1Middle` (7 elements, 8 covers): trim lattice that is not semidistributive.
  - `Fig1Right` (8 elements, 9 covers): semidistrim lattice that is neither trim nor
    semidistributive.
  - `Fig2` (5 elements, 6 covers): diamond lattice $\mathcal{M}_3$, paired but not uniquely paired.
  - `Fig3` (9 elements, 13 covers): extremal (uniquely paired) lattice that is not trim.
  - `Fig4` (9 elements, 12 covers): compatibly dismantlable lattice that is not semidistributive.
  - `Fig5` (12 elements, 19 covers): compatibly dismantlable lattice with a
    non-compatibly-dismantlable lower interval $[\hat{0}, m_1]$.
  - `Fig6` (8 elements, 10 covers): overlapping, non-compatibly-dismantlable lattice whose join map
    on independent sets of the Galois graph is a bijection.
  - `Fig7` (10 elements, 12 covers): semidistrim lattice with a tight orthogonal pair
    $(\{j_1, j_2\}, \{j_5, j_6\})$ not of the form $(\mathcal{D}(x), \mathcal{U}(x))$.
  - `Fig8` (20 elements, 25 covers): semidistrim lattice with no join-prime atom and no
    meet-prime coatom.

## Source correspondence

All lattices and element labels correspond to the Hasse diagrams in `arXiv:2111.08122v1`:
- `\label{fig:semidistrim}` (left, middle, right): `Fig1Left`, `Fig1Middle`, `Fig1Right`.
- `\label{fig:nc3}`: `Fig2`.
- `\label{fig:extremal_paired}`: `Fig3`.
- `\label{fig:reduced}`: `Fig4`.
- `\label{fig:not_intervals}`: `Fig5`.
- `\label{fig:not_defining}`: `Fig6`.
- `\label{fig:tops}`: `Fig7`.
- `\label{fig:noatoms}`: `Fig8`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_08122

section TableBuilder

/-- Recursive helper for `finAll`. -/
def allFinAux (n : ℕ) (p : Fin n → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if h : k < n then
      if p ⟨k, h⟩ then allFinAux n p k else false
    else allFinAux n p k

/-- Boolean universal quantifier over `Fin n`. -/
def finAll (n : ℕ) (p : Fin n → Bool) : Bool :=
  allFinAux n p n

/-- Boolean existential quantifier over `Fin n`. -/
def finAny (n : ℕ) (p : Fin n → Bool) : Bool :=
  !(finAll n (fun i => !(p i)))

/-- Recursive helper for `finFind`. -/
def findFinAux (n : ℕ) (p : Fin n → Bool) (default : Fin n) : ℕ → Fin n
  | 0 => default
  | k + 1 =>
    if h : k < n then
      if p ⟨k, h⟩ then ⟨k, h⟩ else findFinAux n p default k
    else findFinAux n p default k

/-- Computable witness search over `Fin n` with fallback `default`. -/
def finFind (n : ℕ) (p : Fin n → Bool) (default : Fin n) : Fin n :=
  findFinAux n p default n

private lemma allFinAux_eq_true (n : ℕ) (p : Fin n → Bool) :
    ∀ k, allFinAux n p k = true ↔ ∀ i : Fin n, i.1 < k → p i = true
  | 0 => ⟨fun _ i hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1 => by
    unfold allFinAux
    split_ifs with hk hp
    · rw [allFinAux_eq_true n p k]
      constructor
      · intro h ⟨i, hi⟩ hik
        rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hik' | rfl
        · exact h ⟨i, hi⟩ hik'
        · exact hp
      · intro h i hik
        exact h i (Nat.lt_succ_of_lt hik)
    · exact ⟨fun h => absurd h (by decide), fun h => absurd (h ⟨k, hk⟩ (Nat.lt_succ_self k)) hp⟩
    · rw [allFinAux_eq_true n p k]
      constructor
      · intro h i hi
        exact h i ((Nat.lt_succ_iff.mp hi).lt_of_ne (fun hki => hk (hki ▸ i.2)))
      · intro h i hik
        exact h i (Nat.lt_succ_of_lt hik)

/-- `finAll n p = true` if and only if `p i = true` for all `i : Fin n`. -/
@[simp]
theorem finAll_eq_true {n : ℕ} {p : Fin n → Bool} :
    finAll n p = true ↔ ∀ i : Fin n, p i = true := by
  simpa [finAll] using allFinAux_eq_true n p n

/-- `finAny n p = true` if and only if `p i = true` for some `i : Fin n`. -/
@[simp]
theorem finAny_eq_true {n : ℕ} {p : Fin n → Bool} :
    finAny n p = true ↔ ∃ i : Fin n, p i = true := by
  rw [finAny, Bool.not_eq_true', ← not_iff_not]
  simp [finAll_eq_true]

private lemma findFinAux_spec (n : ℕ) (p : Fin n → Bool) (default : Fin n) :
    ∀ k, (∃ i : Fin n, i.1 < k ∧ p i = true) → p (findFinAux n p default k) = true
  | 0, ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  | k + 1, ⟨i, hik, hi⟩ => by
    unfold findFinAux
    split_ifs with hk hp
    · exact hp
    · apply findFinAux_spec n p default k
      rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hik' | rfl
      · exact ⟨i, hik', hi⟩
      · exact absurd hi (by simp [hp])
    · apply findFinAux_spec n p default k
      exact ⟨i, (Nat.lt_succ_iff.mp hik).lt_of_ne (fun hki => hk (hki ▸ i.2)), hi⟩

/-- If some index satisfies `p`, `finFind n p default` returns an index satisfying `p`. -/
theorem finFind_spec {n : ℕ} {p : Fin n → Bool} (default : Fin n)
    (h : ∃ i : Fin n, p i = true) : p (finFind n p default) = true := by
  unfold finFind
  exact findFinAux_spec n p default n (let ⟨i, hi⟩ := h; ⟨i, i.2, hi⟩)

/-- Boolean order lookup from an array of row bitmasks `rows` on `Fin n`. -/
def rowMaskLe {n : ℕ} (rows : Array ℕ) (i j : Fin n) : Bool :=
  ((rows.getD i.1 0 / (2 ^ j.1)) % 2) == 1

/-- Boolean membership test `(i, j) ∈ edges`. -/
def hasEdge (edges : List (ℕ × ℕ)) (i j : ℕ) : Bool :=
  edges.any fun e => (e.1 == i) && (e.2 == j)

/-- Equivalence between `hasEdge edges i j = true` and `(i, j) ∈ edges`. -/
theorem hasEdge_iff_mem (edges : List (ℕ × ℕ)) (i j : ℕ) :
    hasEdge edges i j = true ↔ (i, j) ∈ edges := by
  simp [hasEdge]

/-- Boolean check that `u` is the least upper bound of `i` and `j` under `le`. -/
def isJoinBound (n : ℕ) (le : Fin n → Fin n → Bool) (i j u : Fin n) : Bool :=
  le i u && le j u && finAll n (fun w => !(le i w && le j w) || le u w)

theorem isJoinBound_def (n : ℕ) (le : Fin n → Fin n → Bool) (i j u : Fin n) :
    isJoinBound n le i j u =
      (le i u && le j u && finAll n (fun w => !(le i w && le j w) || le u w)) := rfl

/-- Boolean check that `l` is the greatest lower bound of `i` and `j` under `le`. -/
def isMeetBound (n : ℕ) (le : Fin n → Fin n → Bool) (i j l : Fin n) : Bool :=
  le l i && le l j && finAll n (fun w => !(le w i && le w j) || le w l)

theorem isMeetBound_def (n : ℕ) (le : Fin n → Fin n → Bool) (i j l : Fin n) :
    isMeetBound n le i j l =
      (le l i && le l j && finAll n (fun w => !(le w i && le w j) || le w l)) := rfl

/-- Boolean validator checking that `(Fin n, le, bot, top)` is a bounded lattice. -/
def isValidLatticeTable (n : ℕ) (le : Fin n → Fin n → Bool) (bot top : Fin n) : Bool :=
  finAll n (fun i => le i i) &&
  finAll n (fun i => finAll n (fun j => !(le i j && le j i) || (i == j))) &&
  finAll n (fun i => finAll n (fun j => finAll n (fun k =>
    !(le i j && le j k) || le i k))) &&
  finAll n (fun i => le bot i && le i top) &&
  finAll n (fun i => finAll n (fun j => finAny n (isJoinBound n le i j))) &&
  finAll n (fun i => finAll n (fun j => finAny n (isMeetBound n le i j)))

/-- Boolean check that `j` covers `i` under `le`. -/
def isCovBy (n : ℕ) (le : Fin n → Fin n → Bool) (i j : Fin n) : Bool :=
  le i j && !(le j i) &&
  finAll n (fun k => !(le i k && !(le k i) && le k j && !(le j k)))

theorem isCovBy_def (n : ℕ) (le : Fin n → Fin n → Bool) (i j : Fin n) :
    isCovBy n le i j =
      (le i j && !(le j i) &&
        finAll n (fun k => !(le i k && !(le k i) && le k j && !(le j k)))) := rfl

/-- Boolean check that the cover relation of `le` coincides with `edges`. -/
def matchesHasseEdges (n : ℕ) (le : Fin n → Fin n → Bool) (edges : List (ℕ × ℕ)) : Bool :=
  finAll n (fun i => finAll n (fun j => isCovBy n le i j == hasEdge edges i.1 j.1))

/-- Computable edge counter on `Fin n × Fin n` for `edges`. -/
def countEdgesInTable (n : ℕ) (edges : List (ℕ × ℕ)) : ℕ :=
  ∑ i : Fin n, (Finset.univ.filter fun j : Fin n => hasEdge edges i.1 j.1 = true).card

/-- Row-wise edge counter for `countEdgesAux`. -/
def countRowEdges (edges : List (ℕ × ℕ)) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => countRowEdges edges i j + if hasEdge edges i j then 1 else 0

/-- Pure `Nat` edge counter for `edges` on `{0, ..., n - 1} × {0, ..., n - 1}`. -/
def countEdgesAux (edges : List (ℕ × ℕ)) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => countEdgesAux edges n i + countRowEdges edges i n

private lemma card_rowFilter_eq (edges : List (ℕ × ℕ)) (n i : ℕ) :
    ∀ k ≤ n, (Finset.univ.filter fun j : Fin n =>
      j.1 < k ∧ hasEdge edges i j.1 = true).card = countRowEdges edges i k
  | 0, _ => by simp [countRowEdges]
  | k + 1, hk1 => by
    have hk : k < n := hk1
    have ih := card_rowFilter_eq edges n i k (Nat.le_of_lt hk)
    rw [countRowEdges, ← ih]
    cases hEdge : hasEdge edges i k
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro ⟨hj | hjk, hjEdge⟩
        · exact ⟨hj, hjEdge⟩
        · have hjEq : j = ⟨k, hk⟩ := Fin.ext hjk
          subst hjEq
          rw [hEdge] at hjEdge
          exact absurd hjEdge (by decide)
      · rintro ⟨hj, hjEdge⟩
        exact ⟨Or.inl hj, hjEdge⟩
    · simp only [↓reduceIte]
      have hIns : (Finset.univ.filter fun j : Fin n =>
          j.1 < k + 1 ∧ hasEdge edges i j.1 = true) =
          insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin n =>
            j.1 < k ∧ hasEdge edges i j.1 = true) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
        constructor
        · rintro ⟨hj | hjk, hjEdge⟩
          · exact Or.inr ⟨hj, hjEdge⟩
          · exact Or.inl hjk
        · rintro (rfl | ⟨hj, hjEdge⟩)
          · exact ⟨Or.inr rfl, hEdge⟩
          · exact ⟨Or.inl hj, hjEdge⟩
      rw [hIns, Finset.card_insert_of_notMem]
      simp

private lemma sum_rows_eq (edges : List (ℕ × ℕ)) (n : ℕ) :
    ∀ m ≤ n, (Finset.univ.filter fun i : Fin n => i.1 < m).sum
      (fun i => countRowEdges edges i.1 n) = countEdgesAux edges n m
  | 0, _ => by simp [countEdgesAux]
  | m + 1, hm1 => by
    have hm : m < n := hm1
    have ih := sum_rows_eq edges n m (Nat.le_of_lt hm)
    rw [countEdgesAux, ← ih]
    have hIns : (Finset.univ.filter fun i : Fin n => i.1 < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter fun i : Fin n => i.1 < m) := by
      ext i
      simp [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff, or_comm]
    rw [hIns, Finset.sum_insert (by simp), add_comm]

/-- Equivalence between `countEdgesInTable n edges` and `countEdgesAux edges n n`. -/
theorem countEdgesInTable_eq (n : ℕ) (edges : List (ℕ × ℕ)) :
    countEdgesInTable n edges = countEdgesAux edges n n := by
  unfold countEdgesInTable
  have h1 : ∀ i : Fin n, (Finset.univ.filter fun j : Fin n =>
      hasEdge edges i.1 j.1 = true).card = countRowEdges edges i.1 n := by
    intro i
    have h := card_rowFilter_eq edges n i.1 n le_rfl
    simpa using h
  simp_rw [h1]
  have h2 := sum_rows_eq edges n n le_rfl
  simpa using h2

/-- Computable binary join on `Fin n` from a validated order table. -/
def tableSup (n : ℕ) (le : Fin n → Fin n → Bool) (top i j : Fin n) : Fin n :=
  finFind n (isJoinBound n le i j) top

/-- Computable binary meet on `Fin n` from a validated order table. -/
def tableInf (n : ℕ) (le : Fin n → Fin n → Bool) (bot i j : Fin n) : Fin n :=
  finFind n (isMeetBound n le i j) bot

/-- Reflexivity extracted from a validated lattice table. -/
theorem table_refl {n : ℕ} {le : Fin n → Fin n → Bool} {bot top : Fin n}
    (h : isValidLatticeTable n le bot top = true) (i : Fin n) : le i i = true := by
  simp only [isValidLatticeTable, Bool.and_eq_true, finAll_eq_true] at h
  exact h.1.1.1.1.1 i

/-- Antisymmetry extracted from a validated lattice table. -/
theorem table_antisymm {n : ℕ} {le : Fin n → Fin n → Bool} {bot top : Fin n}
    (h : isValidLatticeTable n le bot top = true) (i j : Fin n)
    (hij : le i j = true) (hji : le j i = true) : i = j := by
  simp only [isValidLatticeTable, Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at h
  rcases h.1.1.1.1.2 i j with hne | heq
  · rw [hij, hji] at hne
    exact absurd hne (by decide)
  · exact heq

/-- Transitivity extracted from a validated lattice table. -/
theorem table_trans {n : ℕ} {le : Fin n → Fin n → Bool} {bot top : Fin n}
    (h : isValidLatticeTable n le bot top = true) (i j k : Fin n)
    (hij : le i j = true) (hjk : le j k = true) : le i k = true := by
  simp only [isValidLatticeTable, Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  rcases h.1.1.1.2 i j k with hne | hik
  · rw [hij, hjk] at hne
    exact absurd hne (by decide)
  · exact hik

/-- Least-element property extracted from a validated lattice table. -/
theorem table_bot_le {n : ℕ} {le : Fin n → Fin n → Bool} {bot top : Fin n}
    (h : isValidLatticeTable n le bot top = true) (i : Fin n) : le bot i = true := by
  simp only [isValidLatticeTable, Bool.and_eq_true, finAll_eq_true] at h
  exact (h.1.1.2 i).1

/-- Greatest-element property extracted from a validated lattice table. -/
theorem table_le_top {n : ℕ} {le : Fin n → Fin n → Bool} {bot top : Fin n}
    (h : isValidLatticeTable n le bot top = true) (i : Fin n) : le i top = true := by
  simp only [isValidLatticeTable, Bool.and_eq_true, finAll_eq_true] at h
  exact (h.1.1.2 i).2

/-- Least-upper-bound specification for `tableSup`. -/
theorem table_sup_spec {n : ℕ} {le : Fin n → Fin n → Bool} {bot top : Fin n}
    (h : isValidLatticeTable n le bot top = true) (i j : Fin n) :
    isJoinBound n le i j (tableSup n le top i j) = true := by
  apply finFind_spec top
  simp only [isValidLatticeTable, Bool.and_eq_true, finAll_eq_true, finAny_eq_true] at h
  exact h.1.2 i j

/-- Greatest-lower-bound specification for `tableInf`. -/
theorem table_inf_spec {n : ℕ} {le : Fin n → Fin n → Bool} {bot top : Fin n}
    (h : isValidLatticeTable n le bot top = true) (i j : Fin n) :
    isMeetBound n le i j (tableInf n le bot i j) = true := by
  apply finFind_spec bot
  simp only [isValidLatticeTable, Bool.and_eq_true, finAll_eq_true, finAny_eq_true] at h
  exact h.2 i j

/-- Constructs a `Lattice α` instance from an equivalence `e : α ≃ Fin n` and a validated
lattice order table. -/
@[instance_reducible]
def latticeOfEquiv {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    (bot top : Fin n) (h : isValidLatticeTable n leFun bot top = true) : Lattice α where
  le x y := leFun (e x) (e y) = true
  lt x y := leFun (e x) (e y) = true ∧ ¬ leFun (e y) (e x) = true
  le_refl x := table_refl h (e x)
  le_trans x y z hxy hyz := table_trans h (e x) (e y) (e z) hxy hyz
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y hxy hyx := e.injective (table_antisymm h (e x) (e y) hxy hyx)
  sup x y := e.symm (tableSup n leFun top (e x) (e y))
  le_sup_left x y := by
    have hs := table_sup_spec h (e x) (e y)
    simp only [isJoinBound, Bool.and_eq_true] at hs
    change leFun (e x) (e (e.symm (tableSup n leFun top (e x) (e y)))) = true
    simpa [e.apply_symm_apply] using hs.1.1
  le_sup_right x y := by
    have hs := table_sup_spec h (e x) (e y)
    simp only [isJoinBound, Bool.and_eq_true] at hs
    change leFun (e y) (e (e.symm (tableSup n leFun top (e x) (e y)))) = true
    simpa [e.apply_symm_apply] using hs.1.2
  sup_le x y z hxz hyz := by
    have hs := table_sup_spec h (e x) (e y)
    simp only [isJoinBound, Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at hs
    change leFun (e (e.symm (tableSup n leFun top (e x) (e y)))) (e z) = true
    rw [e.apply_symm_apply]
    rcases hs.2 (e z) with hne | hle
    · have h1 : leFun (e x) (e z) = true := hxz
      have h2 : leFun (e y) (e z) = true := hyz
      rw [h1, h2] at hne
      exact absurd hne (by decide)
    · exact hle
  inf x y := e.symm (tableInf n leFun bot (e x) (e y))
  inf_le_left x y := by
    have hi := table_inf_spec h (e x) (e y)
    simp only [isMeetBound, Bool.and_eq_true] at hi
    change leFun (e (e.symm (tableInf n leFun bot (e x) (e y)))) (e x) = true
    simpa [e.apply_symm_apply] using hi.1.1
  inf_le_right x y := by
    have hi := table_inf_spec h (e x) (e y)
    simp only [isMeetBound, Bool.and_eq_true] at hi
    change leFun (e (e.symm (tableInf n leFun bot (e x) (e y)))) (e y) = true
    simpa [e.apply_symm_apply] using hi.1.2
  le_inf z x y hzx hzy := by
    have hi := table_inf_spec h (e x) (e y)
    simp only [isMeetBound, Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at hi
    change leFun (e z) (e (e.symm (tableInf n leFun bot (e x) (e y)))) = true
    rw [e.apply_symm_apply]
    rcases hi.2 (e z) with hne | hle
    · have h1 : leFun (e z) (e x) = true := hzx
      have h2 : leFun (e z) (e y) = true := hzy
      rw [h1, h2] at hne
      exact absurd hne (by decide)
    · exact hle

/-- Constructs a `BoundedOrder α` instance from `e : α ≃ Fin n` and a validated order table. -/
@[instance_reducible]
def boundedOrderOfEquiv {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    (bot top : Fin n) (h : isValidLatticeTable n leFun bot top = true) :
    @BoundedOrder α (latticeOfEquiv e leFun bot top h).toLE :=
  @BoundedOrder.mk α (latticeOfEquiv e leFun bot top h).toLE
    (@OrderTop.mk α (latticeOfEquiv e leFun bot top h).toLE ⟨e.symm top⟩ fun x => by
      have ht := table_le_top h (e x)
      rw [← e.apply_symm_apply top] at ht
      exact ht)
    (@OrderBot.mk α (latticeOfEquiv e leFun bot top h).toLE ⟨e.symm bot⟩ fun x => by
      have hb := table_bot_le h (e x)
      rw [← e.apply_symm_apply bot] at hb
      exact hb)

/-- Decidable `≤` relation for `latticeOfEquiv`. -/
@[instance_reducible]
def decidableLEOfEquiv {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    {bot top : Fin n} (h : isValidLatticeTable n leFun bot top = true) :
    @DecidableRel α α (latticeOfEquiv e leFun bot top h).toLE.le :=
  fun x y => inferInstanceAs (Decidable (leFun (e x) (e y) = true))

/-- Decidable `<` relation for `latticeOfEquiv`. -/
@[instance_reducible]
def decidableLTOfEquiv {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    {bot top : Fin n} (h : isValidLatticeTable n leFun bot top = true) :
    @DecidableRel α α (latticeOfEquiv e leFun bot top h).toLT.lt :=
  fun x y => inferInstanceAs (Decidable (leFun (e x) (e y) = true ∧ ¬ leFun (e y) (e x) = true))

/-- Characterization of the cover relation `x ⋖ y` in terms of `isCovBy` for `latticeOfEquiv`. -/
theorem covBy_iff_isCovBy {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    (bot top : Fin n) (h : isValidLatticeTable n leFun bot top = true) (x y : α) :
    @CovBy α (latticeOfEquiv e leFun bot top h).toLT x y ↔
      isCovBy n leFun (e x) (e y) = true := by
  constructor
  · rintro ⟨hxy, hw⟩
    have hlt1 : leFun (e x) (e y) = true := hxy.1
    have hlt2 : leFun (e y) (e x) = false := Bool.eq_false_iff.mpr hxy.2
    simp only [isCovBy, Bool.and_eq_true, Bool.not_eq_true', finAll_eq_true]
    refine ⟨⟨hlt1, hlt2⟩, fun k => ?_⟩
    by_contra hk
    have hk' : (leFun (e x) k && !(leFun k (e x)) &&
        leFun k (e y) && !(leFun (e y) k)) = true :=
      Bool.eq_true_of_ne_false hk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk'
    have hxk : (latticeOfEquiv e leFun bot top h).lt x (e.symm k) := by
      change leFun (e x) (e (e.symm k)) = true ∧ ¬ leFun (e (e.symm k)) (e x) = true
      rw [e.apply_symm_apply]
      exact ⟨hk'.1.1.1, Bool.eq_false_iff.mp hk'.1.1.2⟩
    have hky : (latticeOfEquiv e leFun bot top h).lt (e.symm k) y := by
      change leFun (e (e.symm k)) (e y) = true ∧ ¬ leFun (e y) (e (e.symm k)) = true
      rw [e.apply_symm_apply]
      exact ⟨hk'.1.2, Bool.eq_false_iff.mp hk'.2⟩
    exact hw hxk hky
  · intro hcov
    simp only [isCovBy, Bool.and_eq_true, Bool.not_eq_true', finAll_eq_true] at hcov
    refine ⟨⟨hcov.1.1, Bool.eq_false_iff.mp hcov.1.2⟩, fun z hxz hzy => ?_⟩
    have hk := hcov.2 (e z)
    have h1 : leFun (e x) (e z) = true := hxz.1
    have h2 : leFun (e z) (e x) = false := Bool.eq_false_iff.mpr hxz.2
    have h3 : leFun (e z) (e y) = true := hzy.1
    have h4 : leFun (e y) (e z) = false := Bool.eq_false_iff.mpr hzy.2
    rw [h1, h2, h3, h4] at hk
    exact absurd hk (by decide)

/-- Decidable cover relation `· ⋖ ·` for `latticeOfEquiv`. -/
@[instance_reducible]
def decidableCovByOfEquiv {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    {bot top : Fin n} (h : isValidLatticeTable n leFun bot top = true) :
    @DecidableRel α α (@CovBy α (latticeOfEquiv e leFun bot top h).toLT) :=
  fun x y => decidable_of_iff' (isCovBy n leFun (e x) (e y) = true)
    (covBy_iff_isCovBy e leFun bot top h x y)

/-- Characterization of `x ⋖ y` in terms of membership in `edges` when `matchesHasseEdges`
holds. -/
theorem covBy_iff_ofEquiv {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    (bot top : Fin n) (edges : List (ℕ × ℕ))
    (hValid : isValidLatticeTable n leFun bot top = true)
    (hHasse : matchesHasseEdges n leFun edges = true) (x y : α) :
    @CovBy α (latticeOfEquiv e leFun bot top hValid).toLT x y ↔
      ((e x).1, (e y).1) ∈ edges := by
  rw [covBy_iff_isCovBy e leFun bot top hValid x y]
  simp only [matchesHasseEdges, finAll_eq_true, beq_iff_eq] at hHasse
  rw [hHasse (e x) (e y), hasEdge_iff_mem]

/-- Reduces the cover-pair cardinality on `α × α` to `countEdgesAux edges n n`. -/
theorem card_covBy_ofEquiv {α : Type*} [Fintype α] [LT α]
    [DecidableRel (· ⋖ · : α → α → Prop)] {n : ℕ} (e : α ≃ Fin n)
    (edges : List (ℕ × ℕ)) (hcov : ∀ x y : α, x ⋖ y ↔ ((e x).1, (e y).1) ∈ edges) :
    (Finset.univ.filter fun p : α × α => p.1 ⋖ p.2).card =
      countEdgesAux edges n n := by
  rw [← countEdgesInTable_eq, countEdgesInTable, Finset.card_filter,
    ← Finset.univ_product_univ, Finset.sum_product]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun y _ => e y) ?_ (fun _ _ _ _ h => e.injective h) ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [hasEdge_iff_mem, ← hcov x y]
    exact hy
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcov x (e.symm j), e.apply_symm_apply, ← hasEdge_iff_mem]
    exact hj

/-- Constructs a `Lattice (Fin n)` instance directly from a validated order table. -/
@[instance_reducible]
def latticeOfTable (n : ℕ) (leFun : Fin n → Fin n → Bool) (bot top : Fin n)
    (h : isValidLatticeTable n leFun bot top = true) : Lattice (Fin n) :=
  latticeOfEquiv (Equiv.refl (Fin n)) leFun bot top h

/-- Constructs a `BoundedOrder (Fin n)` instance directly from a validated order table. -/
@[instance_reducible]
def boundedOrderOfTable (n : ℕ) (leFun : Fin n → Fin n → Bool) (bot top : Fin n)
    (h : isValidLatticeTable n leFun bot top = true) :
    @BoundedOrder (Fin n) (latticeOfTable n leFun bot top h).toLE :=
  boundedOrderOfEquiv (Equiv.refl (Fin n)) leFun bot top h

/-- Decidable `≤` relation for `latticeOfTable`. -/
@[instance_reducible]
def decidableLEOfTable (n : ℕ) (leFun : Fin n → Fin n → Bool) {bot top : Fin n}
    (h : isValidLatticeTable n leFun bot top = true) :
    @DecidableRel (Fin n) (Fin n) (latticeOfTable n leFun bot top h).toLE.le :=
  decidableLEOfEquiv (Equiv.refl (Fin n)) leFun h

/-- Decidable `<` relation for `latticeOfTable`. -/
@[instance_reducible]
def decidableLTOfTable (n : ℕ) (leFun : Fin n → Fin n → Bool) {bot top : Fin n}
    (h : isValidLatticeTable n leFun bot top = true) :
    @DecidableRel (Fin n) (Fin n) (latticeOfTable n leFun bot top h).toLT.lt :=
  decidableLTOfEquiv (Equiv.refl (Fin n)) leFun h

/-- Decidable cover relation for `latticeOfTable`. -/
@[instance_reducible]
def decidableCovByOfTable (n : ℕ) (leFun : Fin n → Fin n → Bool) {bot top : Fin n}
    (h : isValidLatticeTable n leFun bot top = true) :
    @DecidableRel (Fin n) (Fin n) (@CovBy (Fin n) (latticeOfTable n leFun bot top h).toLT) :=
  decidableCovByOfEquiv (Equiv.refl (Fin n)) leFun h

/-- Characterization of `≤` for `latticeOfTable`. -/
theorem latticeOfTable_le_iff (n : ℕ) (leFun : Fin n → Fin n → Bool) (bot top : Fin n)
    (h : isValidLatticeTable n leFun bot top = true) (i j : Fin n) :
    (latticeOfTable n leFun bot top h).le i j ↔ leFun i j = true :=
  Iff.rfl

/-- Characterization of `<` for `latticeOfTable`. -/
theorem latticeOfTable_lt_iff (n : ℕ) (leFun : Fin n → Fin n → Bool) (bot top : Fin n)
    (h : isValidLatticeTable n leFun bot top = true) (i j : Fin n) :
    (latticeOfTable n leFun bot top h).lt i j ↔ leFun i j = true ∧ ¬ leFun j i = true :=
  Iff.rfl

/-- Bottom element of `boundedOrderOfTable`. -/
theorem boundedOrderOfTable_bot (n : ℕ) (leFun : Fin n → Fin n → Bool) (bot top : Fin n)
    (h : isValidLatticeTable n leFun bot top = true) :
    (boundedOrderOfTable n leFun bot top h).toOrderBot.bot = bot :=
  rfl

/-- Top element of `boundedOrderOfTable`. -/
theorem boundedOrderOfTable_top (n : ℕ) (leFun : Fin n → Fin n → Bool) (bot top : Fin n)
    (h : isValidLatticeTable n leFun bot top = true) :
    (boundedOrderOfTable n leFun bot top h).toOrderTop.top = top :=
  rfl

/-- Characterization of `≤` for `latticeOfEquiv`. -/
theorem latticeOfEquiv_le_iff {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    (bot top : Fin n) (h : isValidLatticeTable n leFun bot top = true) (x y : α) :
    (latticeOfEquiv e leFun bot top h).le x y ↔ leFun (e x) (e y) = true :=
  Iff.rfl

/-- Characterization of `<` for `latticeOfEquiv`. -/
theorem latticeOfEquiv_lt_iff {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    (bot top : Fin n) (h : isValidLatticeTable n leFun bot top = true) (x y : α) :
    (latticeOfEquiv e leFun bot top h).lt x y ↔
      leFun (e x) (e y) = true ∧ ¬ leFun (e y) (e x) = true :=
  Iff.rfl

/-- Join formula for `latticeOfEquiv`. -/
theorem latticeOfEquiv_sup {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    (bot top : Fin n) (h : isValidLatticeTable n leFun bot top = true) (x y : α) :
    (latticeOfEquiv e leFun bot top h).sup x y = e.symm (tableSup n leFun top (e x) (e y)) :=
  rfl

/-- Meet formula for `latticeOfEquiv`. -/
theorem latticeOfEquiv_inf {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    (bot top : Fin n) (h : isValidLatticeTable n leFun bot top = true) (x y : α) :
    (latticeOfEquiv e leFun bot top h).inf x y = e.symm (tableInf n leFun bot (e x) (e y)) :=
  rfl

/-- Bottom element of `boundedOrderOfEquiv`. -/
theorem boundedOrderOfEquiv_bot {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    (bot top : Fin n) (h : isValidLatticeTable n leFun bot top = true) :
    (boundedOrderOfEquiv e leFun bot top h).toOrderBot.bot = e.symm bot :=
  rfl

/-- Top element of `boundedOrderOfEquiv`. -/
theorem boundedOrderOfEquiv_top {α : Type*} {n : ℕ} (e : α ≃ Fin n) (leFun : Fin n → Fin n → Bool)
    (bot top : Fin n) (h : isValidLatticeTable n leFun bot top = true) :
    (boundedOrderOfEquiv e leFun bot top h).toOrderTop.top = e.symm top :=
  rfl

end TableBuilder

section Figures

/-! ### Figure 1 (Left): Semidistributive lattice that is not trim (6 elements) -/

/-- Six-element semidistributive lattice that is not trim. -/
@[ext]
structure Fig1Left where
  /-- Underlying `Fin 6` index. -/
  val : Fin 6
  deriving DecidableEq

namespace Fig1Left

/-- Hasse cover edges of `Fig1Left`. -/
def edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 3), (2, 4), (3, 5), (4, 5)]
/-- Precomputed row-bitmask table of the partial order on `Fig1Left`. -/
def rows : Array ℕ := #[63, 42, 52, 40, 48, 32]
/-- Boolean partial-order lookup on `Fin 6` for `Fig1Left`. -/
def leBool (i j : Fin 6) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig1Left` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 6 leBool 0 5 = true := rfl
/-- Certificate that `Fig1Left.edges` matches the cover relation of `Fig1Left`. -/
theorem hasse : matchesHasseEdges 6 leBool edges = true := rfl
/-- Equivalence between `Fig1Left` and `Fin 6`. -/
def equivFin : Fig1Left ≃ Fin 6 := ⟨Fig1Left.val, Fig1Left.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig1Left k := ⟨⟨Fin.ofNat 6 k⟩⟩
instance : Fintype Fig1Left := Fintype.ofEquiv (Fin 6) equivFin.symm
instance : Lattice Fig1Left := latticeOfEquiv equivFin leBool 0 5 valid
instance : BoundedOrder Fig1Left := boundedOrderOfEquiv equivFin leBool 0 5 valid
instance : DecidableRel (· ≤ · : Fig1Left → Fig1Left → Prop) :=
  decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig1Left → Fig1Left → Prop) :=
  decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig1Left → Fig1Left → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Characterization of `≤` on `Fig1Left` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig1Left) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig1Left`. -/
theorem covBy_iff (x y : Fig1Left) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 5 edges valid hasse x y
/-- `Fig1Left` has 6 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig1Left × Fig1Left => p.1 ⋖ p.2).card = 6 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig1Left` has 6 elements. -/
theorem card : Fintype.card Fig1Left = 6 := by decide

end Fig1Left

/-! ### Figure 1 (Middle): Trim lattice that is not semidistributive (7 elements) -/

/-- Seven-element trim lattice that is not semidistributive. -/
@[ext]
structure Fig1Middle where
  /-- Underlying `Fin 7` index. -/
  val : Fin 7
  deriving DecidableEq

namespace Fig1Middle

/-- Hasse cover edges of `Fig1Middle`. -/
def edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 3), (1, 5), (2, 4), (3, 4), (4, 6), (5, 6)]
/-- Precomputed row-bitmask table of the partial order on `Fig1Middle`. -/
def rows : Array ℕ := #[127, 122, 84, 88, 80, 96, 64]
/-- Boolean partial-order lookup on `Fin 7` for `Fig1Middle`. -/
def leBool (i j : Fin 7) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig1Middle` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 7 leBool 0 6 = true := rfl
/-- Certificate that `Fig1Middle.edges` matches the cover relation of `Fig1Middle`. -/
theorem hasse : matchesHasseEdges 7 leBool edges = true := rfl
/-- Equivalence between `Fig1Middle` and `Fin 7`. -/
def equivFin : Fig1Middle ≃ Fin 7 :=
  ⟨Fig1Middle.val, Fig1Middle.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig1Middle k := ⟨⟨Fin.ofNat 7 k⟩⟩
instance : Fintype Fig1Middle := Fintype.ofEquiv (Fin 7) equivFin.symm
instance : Lattice Fig1Middle := latticeOfEquiv equivFin leBool 0 6 valid
instance : BoundedOrder Fig1Middle := boundedOrderOfEquiv equivFin leBool 0 6 valid
instance : DecidableRel (· ≤ · : Fig1Middle → Fig1Middle → Prop) :=
  decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig1Middle → Fig1Middle → Prop) :=
  decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig1Middle → Fig1Middle → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Characterization of `≤` on `Fig1Middle` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig1Middle) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig1Middle`. -/
theorem covBy_iff (x y : Fig1Middle) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 6 edges valid hasse x y
/-- `Fig1Middle` has 8 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig1Middle × Fig1Middle => p.1 ⋖ p.2).card = 8 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig1Middle` has 7 elements. -/
theorem card : Fintype.card Fig1Middle = 7 := by decide

end Fig1Middle

/-! ### Figure 1 (Right): Semidistrim lattice neither trim nor semidistributive (8 elements) -/

/-- Eight-element semidistrim lattice that is neither trim nor semidistributive. -/
@[ext]
structure Fig1Right where
  /-- Underlying `Fin 8` index. -/
  val : Fin 8
  deriving DecidableEq

namespace Fig1Right

/-- Hasse cover edges of `Fig1Right`. -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 7), (1, 3), (1, 5), (2, 4), (3, 4), (4, 6), (5, 6), (7, 2)]
/-- Precomputed row-bitmask table of the partial order on `Fig1Right`. -/
def rows : Array ℕ := #[255, 122, 84, 88, 80, 96, 64, 212]
/-- Boolean partial-order lookup on `Fin 8` for `Fig1Right`. -/
def leBool (i j : Fin 8) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig1Right` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 8 leBool 0 6 = true := rfl
/-- Certificate that `Fig1Right.edges` matches the cover relation of `Fig1Right`. -/
theorem hasse : matchesHasseEdges 8 leBool edges = true := rfl
/-- Equivalence between `Fig1Right` and `Fin 8`. -/
def equivFin : Fig1Right ≃ Fin 8 :=
  ⟨Fig1Right.val, Fig1Right.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig1Right k := ⟨⟨Fin.ofNat 8 k⟩⟩
instance : Fintype Fig1Right := Fintype.ofEquiv (Fin 8) equivFin.symm
instance : Lattice Fig1Right := latticeOfEquiv equivFin leBool 0 6 valid
instance : BoundedOrder Fig1Right := boundedOrderOfEquiv equivFin leBool 0 6 valid
instance : DecidableRel (· ≤ · : Fig1Right → Fig1Right → Prop) :=
  decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig1Right → Fig1Right → Prop) :=
  decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig1Right → Fig1Right → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Characterization of `≤` on `Fig1Right` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig1Right) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig1Right`. -/
theorem covBy_iff (x y : Fig1Right) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 6 edges valid hasse x y
/-- `Fig1Right` has 9 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig1Right × Fig1Right => p.1 ⋖ p.2).card = 9 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig1Right` has 8 elements. -/
theorem card : Fintype.card Fig1Right = 8 := by decide

end Fig1Right

/-! ### Figure 2: Paired lattice that is not uniquely paired (M_3, 5 elements) -/

/-- Five-element diamond lattice $\mathcal{M}_3$, which is paired but not uniquely paired. -/
@[ext]
structure Fig2 where
  /-- Underlying `Fin 5` index. -/
  val : Fin 5
  deriving DecidableEq

namespace Fig2

/-- Hasse cover edges of `Fig2`. -/
def edges : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)]
/-- Precomputed row-bitmask table of the partial order on `Fig2`. -/
def rows : Array ℕ := #[31, 18, 20, 24, 16]
/-- Boolean partial-order lookup on `Fin 5` for `Fig2`. -/
def leBool (i j : Fin 5) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig2` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 5 leBool 0 4 = true := rfl
/-- Certificate that `Fig2.edges` matches the cover relation of `Fig2`. -/
theorem hasse : matchesHasseEdges 5 leBool edges = true := rfl
/-- Equivalence between `Fig2` and `Fin 5`. -/
def equivFin : Fig2 ≃ Fin 5 := ⟨Fig2.val, Fig2.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig2 k := ⟨⟨Fin.ofNat 5 k⟩⟩
instance : Fintype Fig2 := Fintype.ofEquiv (Fin 5) equivFin.symm
instance : Lattice Fig2 := latticeOfEquiv equivFin leBool 0 4 valid
instance : BoundedOrder Fig2 := boundedOrderOfEquiv equivFin leBool 0 4 valid
instance : DecidableRel (· ≤ · : Fig2 → Fig2 → Prop) := decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig2 → Fig2 → Prop) := decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig2 → Fig2 → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Characterization of `≤` on `Fig2` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig2) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig2`. -/
theorem covBy_iff (x y : Fig2) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 4 edges valid hasse x y
/-- `Fig2` has 6 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig2 × Fig2 => p.1 ⋖ p.2).card = 6 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig2` has 5 elements. -/
theorem card : Fintype.card Fig2 = 5 := by decide

end Fig2

/-! ### Figure 3: Extremal (uniquely paired) lattice that is not trim (9 elements) -/

/-- Nine-element extremal (hence uniquely paired) lattice that is not trim. -/
@[ext]
structure Fig3 where
  /-- Underlying `Fin 9` index. -/
  val : Fin 9
  deriving DecidableEq

namespace Fig3

/-- Hasse cover edges of `Fig3`. -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 5), (1, 6), (2, 4), (2, 5), (3, 6), (3, 7),
   (4, 7), (5, 8), (6, 8), (7, 8)]
/-- Precomputed row-bitmask table of the partial order on `Fig3`. -/
def rows : Array ℕ := #[511, 354, 436, 456, 400, 288, 320, 384, 256]
/-- Boolean partial-order lookup on `Fin 9` for `Fig3`. -/
def leBool (i j : Fin 9) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig3` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 9 leBool 0 8 = true := rfl
/-- Certificate that `Fig3.edges` matches the cover relation of `Fig3`. -/
theorem hasse : matchesHasseEdges 9 leBool edges = true := rfl
/-- Equivalence between `Fig3` and `Fin 9`. -/
def equivFin : Fig3 ≃ Fin 9 := ⟨Fig3.val, Fig3.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig3 k := ⟨⟨Fin.ofNat 9 k⟩⟩
instance : Fintype Fig3 := Fintype.ofEquiv (Fin 9) equivFin.symm
instance : Lattice Fig3 := latticeOfEquiv equivFin leBool 0 8 valid
instance : BoundedOrder Fig3 := boundedOrderOfEquiv equivFin leBool 0 8 valid
instance : DecidableRel (· ≤ · : Fig3 → Fig3 → Prop) := decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig3 → Fig3 → Prop) := decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig3 → Fig3 → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Join-irreducible element $j_1$ of `Fig3`. -/
def j₁ : Fig3 := 1
/-- Join-irreducible element $j_2$ of `Fig3`. -/
def j₂ : Fig3 := 2
/-- Join-irreducible element $j_3$ of `Fig3`. -/
def j₃ : Fig3 := 3
/-- Join-irreducible element $j_4$ (also meet-irreducible $m_3$) of `Fig3`. -/
def j₄ : Fig3 := 4
/-- Meet-irreducible element $m_1$ of `Fig3`. -/
def m₁ : Fig3 := 7
/-- Meet-irreducible element $m_2$ of `Fig3`. -/
def m₂ : Fig3 := 6
/-- Meet-irreducible element $m_3$ (also join-irreducible $j_4$) of `Fig3`. -/
def m₃ : Fig3 := 4
/-- Meet-irreducible element $m_4$ of `Fig3`. -/
def m₄ : Fig3 := 5

/-- Characterization of `≤` on `Fig3` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig3) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig3`. -/
theorem covBy_iff (x y : Fig3) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 8 edges valid hasse x y
/-- `Fig3` has 13 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig3 × Fig3 => p.1 ⋖ p.2).card = 13 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig3` has 9 elements. -/
theorem card : Fintype.card Fig3 = 9 := by decide

end Fig3

/-! ### Figure 4: Compatibly dismantlable lattice that is not semidistributive (9 elements) -/

/-- Nine-element compatibly dismantlable lattice that is not semidistributive. -/
@[ext]
structure Fig4 where
  /-- Underlying `Fin 9` index. -/
  val : Fin 9
  deriving DecidableEq

namespace Fig4

/-- Hasse cover edges of `Fig4`. -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (4, 7),
   (5, 7), (6, 8), (7, 8)]
/-- Precomputed row-bitmask table of the partial order on `Fig4`. -/
def rows : Array ℕ := #[511, 434, 452, 328, 400, 416, 320, 384, 256]
/-- Boolean partial-order lookup on `Fin 9` for `Fig4`. -/
def leBool (i j : Fin 9) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig4` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 9 leBool 0 8 = true := rfl
/-- Certificate that `Fig4.edges` matches the cover relation of `Fig4`. -/
theorem hasse : matchesHasseEdges 9 leBool edges = true := rfl
/-- Equivalence between `Fig4` and `Fin 9`. -/
def equivFin : Fig4 ≃ Fin 9 := ⟨Fig4.val, Fig4.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig4 k := ⟨⟨Fin.ofNat 9 k⟩⟩
instance : Fintype Fig4 := Fintype.ofEquiv (Fin 9) equivFin.symm
instance : Lattice Fig4 := latticeOfEquiv equivFin leBool 0 8 valid
instance : BoundedOrder Fig4 := boundedOrderOfEquiv equivFin leBool 0 8 valid
instance : DecidableRel (· ≤ · : Fig4 → Fig4 → Prop) := decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig4 → Fig4 → Prop) := decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig4 → Fig4 → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Join-irreducible element $j_0$ of `Fig4`. -/
def j₀ : Fig4 := 1
/-- Join-irreducible element $j_1$ of `Fig4`. -/
def j₁ : Fig4 := 2
/-- Join-irreducible element $j_2$ (also meet-irreducible $m_1$) of `Fig4`. -/
def j₂ : Fig4 := 3
/-- Join-irreducible element $j_3$ (also meet-irreducible $m_4$) of `Fig4`. -/
def j₃ : Fig4 := 4
/-- Join-irreducible element $j_4$ (also meet-irreducible $m_3$) of `Fig4`. -/
def j₄ : Fig4 := 5
/-- Meet-irreducible element $m_0$ of `Fig4`. -/
def m₀ : Fig4 := 6
/-- Meet-irreducible element $m_1$ (also join-irreducible $j_2$) of `Fig4`. -/
def m₁ : Fig4 := 3
/-- Meet-irreducible element $m_2$ of `Fig4`. -/
def m₂ : Fig4 := 7
/-- Meet-irreducible element $m_3$ (also join-irreducible $j_4$) of `Fig4`. -/
def m₃ : Fig4 := 5
/-- Meet-irreducible element $m_4$ (also join-irreducible $j_3$) of `Fig4`. -/
def m₄ : Fig4 := 4

/-- Characterization of `≤` on `Fig4` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig4) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig4`. -/
theorem covBy_iff (x y : Fig4) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 8 edges valid hasse x y
/-- `Fig4` has 12 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig4 × Fig4 => p.1 ⋖ p.2).card = 12 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig4` has 9 elements. -/
theorem card : Fintype.card Fig4 = 9 := by decide

end Fig4

/-! ### Figure 5: Compatibly dismantlable lattice with non-dismantlable lower interval -/

/-- Twelve-element compatibly dismantlable lattice whose lower interval $[\hat{0}, m_1]$ is not
compatibly dismantlable. -/
@[ext]
structure Fig5 where
  /-- Underlying `Fin 12` index. -/
  val : Fin 12
  deriving DecidableEq

namespace Fig5

/-- Hasse cover edges of `Fig5`. -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (1, 6), (2, 4), (2, 10), (3, 6),
   (3, 7), (4, 8), (5, 8), (5, 9), (6, 9), (7, 9), (7, 10), (8, 11), (9, 11),
   (10, 11)]
/-- Precomputed row-bitmask table of the partial order on `Fig5`. -/
def rows : Array ℕ := #[4095, 2930, 3348, 3784, 2320, 2848, 2624, 3712, 2304, 2560, 3072, 2048]
/-- Boolean partial-order lookup on `Fin 12` for `Fig5`. -/
def leBool (i j : Fin 12) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig5` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 12 leBool 0 11 = true := rfl
/-- Certificate that `Fig5.edges` matches the cover relation of `Fig5`. -/
theorem hasse : matchesHasseEdges 12 leBool edges = true := rfl
/-- Equivalence between `Fig5` and `Fin 12`. -/
def equivFin : Fig5 ≃ Fin 12 := ⟨Fig5.val, Fig5.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig5 k := ⟨⟨Fin.ofNat 12 k⟩⟩
instance : Fintype Fig5 := Fintype.ofEquiv (Fin 12) equivFin.symm
instance : Lattice Fig5 := latticeOfEquiv equivFin leBool 0 11 valid
instance : BoundedOrder Fig5 := boundedOrderOfEquiv equivFin leBool 0 11 valid
instance : DecidableRel (· ≤ · : Fig5 → Fig5 → Prop) := decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig5 → Fig5 → Prop) := decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig5 → Fig5 → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Join-irreducible element $j_0$ of `Fig5`. -/
def j₀ : Fig5 := 3
/-- Join-irreducible element $j_1$ of `Fig5`. -/
def j₁ : Fig5 := 2
/-- Join-irreducible element $j_2$ of `Fig5`. -/
def j₂ : Fig5 := 1
/-- Join-irreducible element $j_3$ of `Fig5`. -/
def j₃ : Fig5 := 5
/-- Join-irreducible element $j_4$ of `Fig5`. -/
def j₄ : Fig5 := 7
/-- Meet-irreducible element $m_0$ of `Fig5`. -/
def m₀ : Fig5 := 8
/-- Meet-irreducible element $m_1$ of `Fig5`. -/
def m₁ : Fig5 := 9
/-- Meet-irreducible element $m_2$ of `Fig5`. -/
def m₂ : Fig5 := 10
/-- Meet-irreducible element $m_3$ of `Fig5`. -/
def m₃ : Fig5 := 4
/-- Meet-irreducible element $m_4$ of `Fig5`. -/
def m₄ : Fig5 := 6

/-- Characterization of `≤` on `Fig5` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig5) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig5`. -/
theorem covBy_iff (x y : Fig5) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 11 edges valid hasse x y
/-- `Fig5` has 19 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig5 × Fig5 => p.1 ⋖ p.2).card = 19 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig5` has 12 elements. -/
theorem card : Fintype.card Fig5 = 12 := by decide

end Fig5

/-! ### Figure 6: Overlapping, non-compatibly-dismantlable lattice (8 elements) -/

/-- Eight-element overlapping lattice that is not compatibly dismantlable, yet whose join map on
independent sets of the Galois graph is a bijection. -/
@[ext]
structure Fig6 where
  /-- Underlying `Fin 8` index. -/
  val : Fin 8
  deriving DecidableEq

namespace Fig6

/-- Hasse cover edges of `Fig6`. -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 5), (1, 2), (1, 3), (1, 4), (2, 7), (3, 6), (4, 6), (5, 7), (6, 7)]
/-- Precomputed row-bitmask table of the partial order on `Fig6`. -/
def rows : Array ℕ := #[255, 222, 132, 200, 208, 160, 192, 128]
/-- Boolean partial-order lookup on `Fin 8` for `Fig6`. -/
def leBool (i j : Fin 8) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig6` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 8 leBool 0 7 = true := rfl
/-- Certificate that `Fig6.edges` matches the cover relation of `Fig6`. -/
theorem hasse : matchesHasseEdges 8 leBool edges = true := rfl
/-- Equivalence between `Fig6` and `Fin 8`. -/
def equivFin : Fig6 ≃ Fin 8 := ⟨Fig6.val, Fig6.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig6 k := ⟨⟨Fin.ofNat 8 k⟩⟩
instance : Fintype Fig6 := Fintype.ofEquiv (Fin 8) equivFin.symm
instance : Lattice Fig6 := latticeOfEquiv equivFin leBool 0 7 valid
instance : BoundedOrder Fig6 := boundedOrderOfEquiv equivFin leBool 0 7 valid
instance : DecidableRel (· ≤ · : Fig6 → Fig6 → Prop) := decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig6 → Fig6 → Prop) := decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig6 → Fig6 → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Join-irreducible element $j_1$ (also meet-irreducible $m_2$) of `Fig6`. -/
def j₁ : Fig6 := 5
/-- Join-irreducible element $j_2$ of `Fig6`. -/
def j₂ : Fig6 := 1
/-- Join-irreducible element $j_3$ (also meet-irreducible $m_5$) of `Fig6`. -/
def j₃ : Fig6 := 3
/-- Join-irreducible element $j_4$ (also meet-irreducible $m_1$) of `Fig6`. -/
def j₄ : Fig6 := 2
/-- Join-irreducible element $j_5$ (also meet-irreducible $m_3$) of `Fig6`. -/
def j₅ : Fig6 := 4
/-- Meet-irreducible element $m_1$ (also join-irreducible $j_4$) of `Fig6`. -/
def m₁ : Fig6 := 2
/-- Meet-irreducible element $m_2$ (also join-irreducible $j_1$) of `Fig6`. -/
def m₂ : Fig6 := 5
/-- Meet-irreducible element $m_3$ (also join-irreducible $j_5$) of `Fig6`. -/
def m₃ : Fig6 := 4
/-- Meet-irreducible element $m_4$ of `Fig6`. -/
def m₄ : Fig6 := 6
/-- Meet-irreducible element $m_5$ (also join-irreducible $j_3$) of `Fig6`. -/
def m₅ : Fig6 := 3

/-- Characterization of `≤` on `Fig6` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig6) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig6`. -/
theorem covBy_iff (x y : Fig6) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 7 edges valid hasse x y
/-- `Fig6` has 10 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig6 × Fig6 => p.1 ⋖ p.2).card = 10 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig6` has 8 elements. -/
theorem card : Fintype.card Fig6 = 8 := by decide

end Fig6

/-! ### Figure 7: Semidistrim lattice with non-principal tight orthogonal pair (10 elements) -/

/-- Ten-element semidistrim lattice admitting a tight orthogonal pair
$(\{j_1, j_2\}, \{j_5, j_6\})$ not of the form $(\mathcal{D}(x), \mathcal{U}(x))$. -/
@[ext]
structure Fig7 where
  /-- Underlying `Fin 10` index. -/
  val : Fin 10
  deriving DecidableEq

namespace Fig7

/-- Hasse cover edges of `Fig7`. -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (3, 5), (4, 6), (5, 6), (6, 7),
   (6, 8), (7, 9), (8, 9)]
/-- Precomputed row-bitmask table of the partial order on `Fig7`. -/
def rows : Array ℕ := #[1023, 1018, 996, 1000, 976, 992, 960, 640, 768, 512]
/-- Boolean partial-order lookup on `Fin 10` for `Fig7`. -/
def leBool (i j : Fin 10) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig7` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 10 leBool 0 9 = true := rfl
/-- Certificate that `Fig7.edges` matches the cover relation of `Fig7`. -/
theorem hasse : matchesHasseEdges 10 leBool edges = true := rfl
/-- Equivalence between `Fig7` and `Fin 10`. -/
def equivFin : Fig7 ≃ Fin 10 := ⟨Fig7.val, Fig7.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig7 k := ⟨⟨Fin.ofNat 10 k⟩⟩
instance : Fintype Fig7 := Fintype.ofEquiv (Fin 10) equivFin.symm
instance : Lattice Fig7 := latticeOfEquiv equivFin leBool 0 9 valid
instance : BoundedOrder Fig7 := boundedOrderOfEquiv equivFin leBool 0 9 valid
instance : DecidableRel (· ≤ · : Fig7 → Fig7 → Prop) := decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig7 → Fig7 → Prop) := decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig7 → Fig7 → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Join-irreducible element $j_1$ of `Fig7`. -/
def j₁ : Fig7 := 1
/-- Join-irreducible element $j_2$ (also meet-irreducible $m_1$) of `Fig7`. -/
def j₂ : Fig7 := 2
/-- Join-irreducible element $j_3$ (also meet-irreducible $m_2$) of `Fig7`. -/
def j₃ : Fig7 := 3
/-- Join-irreducible element $j_4$ (also meet-irreducible $m_3$) of `Fig7`. -/
def j₄ : Fig7 := 4
/-- Join-irreducible element $j_5$ (also meet-irreducible $m_6$) of `Fig7`. -/
def j₅ : Fig7 := 8
/-- Join-irreducible element $j_6$ (also meet-irreducible $m_5$) of `Fig7`. -/
def j₆ : Fig7 := 7
/-- Meet-irreducible element $m_1$ (also join-irreducible $j_2$) of `Fig7`. -/
def m₁ : Fig7 := 2
/-- Meet-irreducible element $m_2$ (also join-irreducible $j_3$) of `Fig7`. -/
def m₂ : Fig7 := 3
/-- Meet-irreducible element $m_3$ (also join-irreducible $j_4$) of `Fig7`. -/
def m₃ : Fig7 := 4
/-- Meet-irreducible element $m_4$ of `Fig7`. -/
def m₄ : Fig7 := 5
/-- Meet-irreducible element $m_5$ (also join-irreducible $j_6$) of `Fig7`. -/
def m₅ : Fig7 := 7
/-- Meet-irreducible element $m_6$ (also join-irreducible $j_5$) of `Fig7`. -/
def m₆ : Fig7 := 8

/-- Characterization of `≤` on `Fig7` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig7) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig7`. -/
theorem covBy_iff (x y : Fig7) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 9 edges valid hasse x y
/-- `Fig7` has 12 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig7 × Fig7 => p.1 ⋖ p.2).card = 12 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig7` has 10 elements. -/
theorem card : Fintype.card Fig7 = 10 := by decide

end Fig7

/-! ### Figure 8: Semidistrim lattice with no join-prime atom or meet-prime coatom (20 elements) -/

/-- Twenty-element semidistrim lattice having no join-prime atom and no meet-prime coatom. -/
@[ext]
structure Fig8 where
  /-- Underlying `Fin 20` index (representing vertices $1, \dots, 20$ shifted by $-1$). -/
  val : Fin 20
  deriving DecidableEq

namespace Fig8

/-- Hasse cover edges of `Fig8` (with 1-based vertex labels $1, \dots, 20$ shifted to `0..19`). -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 8), (4, 7), (5, 7),
   (6, 9), (7, 8), (8, 9), (9, 19), (11, 10), (12, 10), (13, 11), (14, 11),
   (15, 12), (16, 12), (17, 14), (17, 15), (18, 13), (18, 17), (19, 16),
   (19, 18)]
/-- Precomputed row-bitmask table of the partial order on `Fig8`. -/
def rows : Array ℕ :=
  #[1048575, 1048474, 1048548, 1048328, 1048464, 1048480, 1048128, 1048448, 1048320,
    1048064, 1024, 3072, 5120, 11264, 19456, 37888, 70656, 187392, 457728, 1047552]
/-- Boolean partial-order lookup on `Fin 20` for `Fig8`. -/
def leBool (i j : Fin 20) : Bool := rowMaskLe rows i j
/-- Certificate that `Fig8` satisfies the bounded lattice axioms. -/
theorem valid : isValidLatticeTable 20 leBool 0 10 = true := rfl
/-- Certificate that `Fig8.edges` matches the cover relation of `Fig8`. -/
theorem hasse : matchesHasseEdges 20 leBool edges = true := rfl
/-- Equivalence between `Fig8` and `Fin 20`. -/
def equivFin : Fig8 ≃ Fin 20 := ⟨Fig8.val, Fig8.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

instance (k : ℕ) : OfNat Fig8 k := ⟨⟨Fin.ofNat 20 k⟩⟩
instance : Fintype Fig8 := Fintype.ofEquiv (Fin 20) equivFin.symm
instance : Lattice Fig8 := latticeOfEquiv equivFin leBool 0 10 valid
instance : BoundedOrder Fig8 := boundedOrderOfEquiv equivFin leBool 0 10 valid
instance : DecidableRel (· ≤ · : Fig8 → Fig8 → Prop) := decidableLEOfEquiv equivFin leBool valid
instance : DecidableRel (· < · : Fig8 → Fig8 → Prop) := decidableLTOfEquiv equivFin leBool valid
instance : DecidableRel (· ⋖ · : Fig8 → Fig8 → Prop) :=
  decidableCovByOfEquiv equivFin leBool valid

/-- Characterization of `≤` on `Fig8` via `leBool`. -/
@[simp, grind =]
theorem le_iff (x y : Fig8) : x ≤ y ↔ leBool x.val y.val = true := Iff.rfl
/-- Exact cover relation characterization for `Fig8`. -/
theorem covBy_iff (x y : Fig8) : x ⋖ y ↔ (x.val.1, y.val.1) ∈ edges :=
  covBy_iff_ofEquiv equivFin leBool 0 10 edges valid hasse x y
/-- `Fig8` has 25 cover relations. -/
theorem card_covBy_pairs :
    (Finset.univ.filter fun p : Fig8 × Fig8 => p.1 ⋖ p.2).card = 25 := by
  rw [card_covBy_ofEquiv equivFin edges covBy_iff]; rfl
/-- `Fig8` has 20 elements. -/
theorem card : Fintype.card Fig8 = 20 := by decide

end Fig8

end Figures

end Papers.arxiv_2111_08122
