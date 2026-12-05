module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shravas Rao, "The Fourier Transform of Restrictions of Functions on the Slice",
   arXiv:2111.03213 (v1), https://arxiv.org/abs/2111.03213. Original paper copyright (c) 2021
   Shravas Rao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith

/-!
# Ballot-Admissible Index Sets and Bertrand's Ballot Enumeration

This module develops the combinatorics of ballot-admissible subsets $\mathcal{H}_{n, k}$, their
last-coordinate recursive decomposition, the squared-norm product factor `ballotNormSq`, and
Bertrand's ballot enumeration for Shravas Rao,
*"The Fourier Transform of Restrictions of Functions on the Slice"* (`arXiv:2111.03213v1`):

1. **Ballot-admissible index sets**: 0-indexed ballot admissibility `IsBallotSet` on
   `Finset (Fin n)` (representing $s_j \ge 2j$ under `a ↦ a.val + 1`), families `ballotSubsets`
   ($\mathcal{H}_{n, k}$) and `ballotSubsetsOfCard`.
2. **Last-coordinate subset decomposition**: `liftFinset` and `eraseLast` relating
   `Finset (Fin n)` and `Finset (Fin (n + 1))`, with exact characterizations
   `isBallotSet_liftFinset_iff` and `isBallotSet_insert_last_liftFinset_iff`.
3. **Squared-norm product factor**: `ballotNormSq`
   ($\prod_{i=1}^{|S|} \frac{s_i - 2i + 2}{s_i - 2i + 1}$), strict positivity on ballot sets, and
   last-coordinate recurrences (`ballotNormSq_liftFinset`, `ballotNormSq_insert_last_liftFinset`).
4. **Bertrand's ballot enumeration**: `#(ballotSubsetsOfCard n i) = n.choose i - n.choose (i - 1)`,
   `#(ballotSubsets n k) = n.choose k` for `2 * k ≤ n + 1`, and
   `#(ballotSubsets n (min k (n - k))) = n.choose k` for `k ≤ n`, plus `n = 4, k = 2` checks.

## Main declarations

- `Papers.arxiv_2111_03213.IsBallotSet`, `Papers.arxiv_2111_03213.isBallotSet_iff_sort`,
  `Papers.arxiv_2111_03213.ballotSubsets`, `Papers.arxiv_2111_03213.ballotSubsetsOfCard`:
  ballot-admissible index sets and families $\mathcal{H}_{n, k}$.
- `Papers.arxiv_2111_03213.liftFinset`, `Papers.arxiv_2111_03213.eraseLast`,
  `Papers.arxiv_2111_03213.isBallotSet_liftFinset_iff`,
  `Papers.arxiv_2111_03213.isBallotSet_insert_last_liftFinset_iff`: recursive last-coordinate
  decomposition of subsets and ballot sets in `Fin (n + 1)`.
- `Papers.arxiv_2111_03213.ballotNormSq`, `Papers.arxiv_2111_03213.ballotNormSq_pos`,
  `Papers.arxiv_2111_03213.ballotNormSq_liftFinset`,
  `Papers.arxiv_2111_03213.ballotNormSq_insert_last_liftFinset`: squared-norm product factor
  and its last-coordinate recurrence.
- `Papers.arxiv_2111_03213.card_ballotSubsetsOfCard`,
  `Papers.arxiv_2111_03213.card_ballotSubsets`,
  `Papers.arxiv_2111_03213.card_ballotSubsets_min`: Bertrand's ballot counts.

## Source correspondence

From Shravas Rao, *"The Fourier Transform of Restrictions of Functions on the Slice"*,
`arXiv:2111.03213v1` (`slicenew.tex`):

- Sections 1, 2, and 3.1 (`slicenew.tex`, lines 145–146, 195–196, 399–416):
  ballot-admissible family $\mathcal{H}_{n, k}$ and Bertrand's ballot enumeration (`IsBallotSet`,
  `ballotSubsets`, `ballotSubsetsOfCard`, `card_ballotSubsetsOfCard`, `card_ballotSubsets`,
  `card_ballotSubsets_min`).
- Section 3.2 (Claim 3.8, `slicenew.tex`, lines 516–521): squared-norm
  product factor `ballotNormSq` and its recursive step `ballotNormSq_insert_last_liftFinset`.
-/

public section

namespace Papers.arxiv_2111_03213

open Finset

/-! ### 1. Ballot-Admissible Index Family $\mathcal{H}_{n, k}$ -/

/-- Ballot-admissibility predicate on `S : Finset (Fin n)`: when the elements of `S` are listed in
strictly increasing order via `S.orderEmbOfFin rfl : Fin #S ↪o Fin n`, each `j`-th element
satisfies `2 * j.val + 1 ≤ (S.orderEmbOfFin rfl j).val` (corresponding in 1-based indexing
`a ↦ a.val + 1`, `r = j.val + 1` to $s_r \ge 2r$). -/
def IsBallotSet {n : ℕ} (S : Finset (Fin n)) : Prop :=
  ∀ j : Fin #S, 2 * j.val + 1 ≤ (S.orderEmbOfFin rfl j).val

/-- Definitional unfolding of `IsBallotSet`. -/
theorem isBallotSet_def {n : ℕ} (S : Finset (Fin n)) :
    IsBallotSet S ↔ ∀ j : Fin #S, 2 * j.val + 1 ≤ (S.orderEmbOfFin rfl j).val := Iff.rfl

/-- Decidability instance for `IsBallotSet`. -/
instance instDecidablePredIsBallotSet {n : ℕ} : DecidablePred (IsBallotSet (n := n)) := fun S ↦
  decidable_of_iff' _ (isBallotSet_def S)

/-- Characterization of `IsBallotSet` in terms of the sorted list `S.sort (· ≤ ·)`. -/
theorem isBallotSet_iff_sort {n : ℕ} (S : Finset (Fin n)) :
    IsBallotSet S ↔
      ∀ (r : ℕ) (hr : r < (S.sort (· ≤ ·)).length),
        2 * r + 1 ≤ ((S.sort (· ≤ ·))[r]).val := by
  rw [isBallotSet_def]
  constructor
  · intro h r hr
    have hr' : r < #S := by simpa [length_sort] using hr
    simpa [orderEmbOfFin_apply] using h ⟨r, hr'⟩
  · intro h j
    have hj : j.val < (S.sort (· ≤ ·)).length := by simp [j.isLt]
    simpa [orderEmbOfFin_apply] using h j.val hj

/-- The ballot-admissible subset family $\mathcal{H}_{n, k}$ of subsets `S ⊆ Fin n` of size at most
`k` satisfying `IsBallotSet S`. -/
def ballotSubsets (n k : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun S : Finset (Fin n) ↦ #S ≤ k ∧ IsBallotSet S

/-- Definitional unfolding of `ballotSubsets`. -/
theorem ballotSubsets_def (n k : ℕ) :
    ballotSubsets n k = univ.filter fun S : Finset (Fin n) ↦ #S ≤ k ∧ IsBallotSet S := by rfl

/-- Membership characterization for `ballotSubsets`. -/
@[simp, grind =]
theorem mem_ballotSubsets {n k : ℕ} {S : Finset (Fin n)} :
    S ∈ ballotSubsets n k ↔ #S ≤ k ∧ IsBallotSet S := by
  simp [ballotSubsets]

/-- The fixed-cardinality ballot family of subsets `S ⊆ Fin n` of size `i` satisfying
`IsBallotSet S`. -/
def ballotSubsetsOfCard (n i : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun S : Finset (Fin n) ↦ #S = i ∧ IsBallotSet S

/-- Definitional unfolding of `ballotSubsetsOfCard`. -/
theorem ballotSubsetsOfCard_def (n i : ℕ) :
    ballotSubsetsOfCard n i =
      univ.filter fun S : Finset (Fin n) ↦ #S = i ∧ IsBallotSet S := by rfl

/-- Membership characterization for `ballotSubsetsOfCard`. -/
@[simp, grind =]
theorem mem_ballotSubsetsOfCard {n i : ℕ} {S : Finset (Fin n)} :
    S ∈ ballotSubsetsOfCard n i ↔ #S = i ∧ IsBallotSet S := by
  simp [ballotSubsetsOfCard]

/-- Monotonicity of `ballotSubsets` in the cardinality bound `k`. -/
theorem ballotSubsets_mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ballotSubsets n k₁ ⊆ ballotSubsets n k₂ := by
  intro S hS
  rw [mem_ballotSubsets] at hS ⊢
  exact ⟨hS.1.trans hk, hS.2⟩

/-- The empty subset of `Fin n` is always ballot-admissible. -/
@[simp]
theorem isBallotSet_empty (n : ℕ) : IsBallotSet (∅ : Finset (Fin n)) := fun j ↦
  Fin.elim0 (Fin.cast card_empty j)

/-- Every ballot-admissible subset `S : Finset (Fin n)` has `2 * #S ≤ n`. -/
theorem two_mul_card_le_of_isBallotSet {n : ℕ} {S : Finset (Fin n)} (hS : IsBallotSet S) :
    2 * #S ≤ n := by
  rcases Nat.eq_zero_or_pos #S with h0 | hpos
  · omega
  · let j : Fin #S := ⟨#S - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
    have hj := hS j
    have hlt : (S.orderEmbOfFin rfl j).val < n := (S.orderEmbOfFin rfl j).isLt
    dsimp only [j] at hj
    omega

/-- No subset of `Fin (n + 1)` containing `0` (representing `1` in 1-based indexing) is
ballot-admissible. -/
theorem not_isBallotSet_of_zero_mem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ S) : ¬ IsBallotSet S := by
  intro hS
  have hpos : 0 < #S := card_pos.mpr ⟨0, h0⟩
  have hmin : S.orderEmbOfFin rfl ⟨0, hpos⟩ = S.min' ⟨0, h0⟩ := orderEmbOfFin_zero rfl hpos
  have hle : S.min' ⟨0, h0⟩ ≤ 0 := min'_le S 0 h0
  have hj := hS ⟨0, hpos⟩
  rw [hmin] at hj
  have hval : (S.min' ⟨0, h0⟩).val = 0 := Nat.eq_zero_of_le_zero hle
  omega

/-- A singleton `{a}` in `Fin n` is ballot-admissible if and only if `1 ≤ a.val`. -/
@[simp]
theorem isBallotSet_singleton_iff {n : ℕ} (a : Fin n) :
    IsBallotSet ({a} : Finset (Fin n)) ↔ 1 ≤ a.val := by
  rw [isBallotSet_def]
  constructor
  · intro h
    let j0 : Fin #{a} := ⟨0, by simp⟩
    have hj0 := h j0
    have heq : ({a} : Finset (Fin n)).orderEmbOfFin rfl j0 = a :=
      mem_singleton.mp (orderEmbOfFin_mem {a} rfl j0)
    simpa [j0, heq] using hj0
  · intro ha j
    have hj : j.val = 0 := by
      have hlt : j.val < 1 := by simpa [card_singleton] using j.isLt
      omega
    have heq : ({a} : Finset (Fin n)).orderEmbOfFin rfl j = a :=
      mem_singleton.mp (orderEmbOfFin_mem {a} rfl j)
    simpa [hj, heq] using ha

/-! ### 2. Last-Coordinate Decomposition of Subsets of `Fin (n + 1)` -/

/-- Embedding `Finset (Fin n) → Finset (Fin (n + 1))` along `Fin.castSuccEmb`. -/
def liftFinset {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.map Fin.castSuccEmb

/-- Definitional unfolding of `liftFinset`. -/
theorem liftFinset_def {n : ℕ} (S : Finset (Fin n)) :
    liftFinset S = S.map Fin.castSuccEmb := by rfl

/-- Restriction `Finset (Fin (n + 1)) → Finset (Fin n)` dropping `Fin.last n` and pulling back
along `Fin.castSucc`. -/
def eraseLast {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun i : Fin n ↦ i.castSucc ∈ S

/-- Definitional unfolding of `eraseLast`. -/
theorem eraseLast_def {n : ℕ} (S : Finset (Fin (n + 1))) :
    eraseLast S = univ.filter fun i : Fin n ↦ i.castSucc ∈ S := by rfl

/-- Membership characterization for `eraseLast`. -/
@[simp, grind =]
theorem mem_eraseLast {n : ℕ} {S : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ eraseLast S ↔ i.castSucc ∈ S := by
  simp [eraseLast]

/-- Membership characterization for `liftFinset`. -/
@[simp, grind =]
theorem mem_liftFinset {n : ℕ} {S : Finset (Fin n)} {x : Fin (n + 1)} :
    x ∈ liftFinset S ↔ ∃ i ∈ S, i.castSucc = x := by
  simp [liftFinset]

/-- `liftFinset` preserves set cardinality. -/
@[simp]
theorem card_liftFinset {n : ℕ} (S : Finset (Fin n)) : #(liftFinset S) = #S := by
  rw [liftFinset_def, card_map]

/-- `Fin.last n` never belongs to `liftFinset S`. -/
theorem last_notMem_liftFinset {n : ℕ} (S : Finset (Fin n)) :
    Fin.last n ∉ liftFinset S := by
  simp

/-- `eraseLast` is a left inverse to `liftFinset`. -/
@[simp]
theorem eraseLast_liftFinset {n : ℕ} (S : Finset (Fin n)) :
    eraseLast (liftFinset S) = S := by
  ext i; simp

/-- Inserting `Fin.last n` into `liftFinset S` and applying `eraseLast` recovers `S`. -/
@[simp]
theorem eraseLast_insert_last_liftFinset {n : ℕ} (S : Finset (Fin n)) :
    eraseLast (insert (Fin.last n) (liftFinset S)) = S := by
  ext i; simp [Fin.castSucc_ne_last]

/-- Every subset `S : Finset (Fin (n + 1))` not containing `Fin.last n` equals
`liftFinset (eraseLast S)`. -/
theorem eq_liftFinset_eraseLast_of_last_notMem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : Fin.last n ∉ S) : S = liftFinset (eraseLast S) := by
  ext x
  refine Fin.lastCases ?_ (fun i ↦ by simp) x
  simp [h]

/-- Every subset `S : Finset (Fin (n + 1))` containing `Fin.last n` equals
`insert (Fin.last n) (liftFinset (eraseLast S))`. -/
theorem eq_insert_last_liftFinset_eraseLast_of_last_mem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : Fin.last n ∈ S) : S = insert (Fin.last n) (liftFinset (eraseLast S)) := by
  ext x
  refine Fin.lastCases ?_ (fun i ↦ by simp [Fin.castSucc_ne_last]) x
  simp [h]

/-- When `Fin.last n ∉ S`, `eraseLast S` has cardinality `#S`. -/
theorem card_eraseLast_of_last_notMem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : Fin.last n ∉ S) : #(eraseLast S) = #S := by
  conv_rhs => rw [eq_liftFinset_eraseLast_of_last_notMem h]
  rw [card_liftFinset]

/-- When `Fin.last n ∈ S`, `eraseLast S` has cardinality `#S - 1`. -/
theorem card_eraseLast_of_last_mem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : Fin.last n ∈ S) : #(eraseLast S) = #S - 1 := by
  conv_rhs => rw [eq_insert_last_liftFinset_eraseLast_of_last_mem h]
  rw [card_insert_of_notMem (last_notMem_liftFinset _), card_liftFinset, Nat.add_sub_cancel]

private lemma orderEmbOfFin_liftFinset {n : ℕ} (S : Finset (Fin n))
    (j : Fin #(liftFinset S)) :
    (liftFinset S).orderEmbOfFin rfl j =
      (S.orderEmbOfFin rfl (Fin.cast (card_liftFinset S) j)).castSucc := by
  have hf := orderEmbOfFin_unique (s := liftFinset S) (rfl : #(liftFinset S) = #(liftFinset S))
    (f := fun x : Fin #(liftFinset S) ↦
      (S.orderEmbOfFin rfl (Fin.cast (card_liftFinset S) x)).castSucc)
    (fun x ↦ mem_liftFinset.mpr ⟨_, orderEmbOfFin_mem S rfl _, rfl⟩)
    (Fin.strictMono_castSucc.comp
      ((S.orderEmbOfFin rfl).strictMono.comp (Fin.castOrderIso (card_liftFinset S)).strictMono))
  exact (congrFun hf j).symm

private lemma card_insert_last_liftFinset {n : ℕ} (S : Finset (Fin n)) :
    #(insert (Fin.last n) (liftFinset S)) = #S + 1 := by
  rw [card_insert_of_notMem (last_notMem_liftFinset S), card_liftFinset]

private lemma orderEmbOfFin_insert_last_liftFinset {n : ℕ} (S : Finset (Fin n))
    (x : Fin (#S + 1)) :
    (insert (Fin.last n) (liftFinset S)).orderEmbOfFin (card_insert_last_liftFinset S) x =
      Fin.snoc (α := fun _ ↦ Fin (n + 1))
        (fun j : Fin #S ↦ (S.orderEmbOfFin rfl j).castSucc) (Fin.last n) x := by
  have hf : Fin.snoc (α := fun _ ↦ Fin (n + 1))
        (fun j : Fin #S ↦ (S.orderEmbOfFin rfl j).castSucc) (Fin.last n) =
      ⇑((insert (Fin.last n) (liftFinset S)).orderEmbOfFin (card_insert_last_liftFinset S)) := by
    refine orderEmbOfFin_unique (card_insert_last_liftFinset S) ?_ ?_
    · intro y
      refine Fin.lastCases ?_ (fun j ↦ ?_) y
      · simp [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc, mem_insert, mem_liftFinset]
        exact Or.inr ⟨_, orderEmbOfFin_mem S rfl j, rfl⟩
    · intro a b
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · intro hab
        exact absurd hab (not_lt_of_ge (Fin.le_last b))
      · refine Fin.lastCases ?_ (fun j ↦ ?_) b
        · intro _
          simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_last]
        · intro hab
          simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff] at hab ⊢
          exact (S.orderEmbOfFin rfl).strictMono hab
  exact (congrFun hf x).symm

/-- `liftFinset S` is ballot-admissible in `Fin (n + 1)` if and only if `S` is ballot-admissible
in `Fin n`. -/
@[simp]
theorem isBallotSet_liftFinset_iff {n : ℕ} {S : Finset (Fin n)} :
    IsBallotSet (liftFinset S) ↔ IsBallotSet S := by
  rw [isBallotSet_def, isBallotSet_def]
  constructor
  · intro h j
    let j' : Fin #(liftFinset S) := Fin.cast (card_liftFinset S).symm j
    have hj := h j'
    rw [orderEmbOfFin_liftFinset] at hj
    simpa [j'] using hj
  · intro h j
    rw [orderEmbOfFin_liftFinset, Fin.val_castSucc]
    exact h (Fin.cast (card_liftFinset S) j)

/-- `insert (Fin.last n) (liftFinset S)` is ballot-admissible in `Fin (n + 1)` if and only if
`S` is ballot-admissible in `Fin n` and `2 * #S + 1 ≤ n`. -/
@[simp]
theorem isBallotSet_insert_last_liftFinset_iff {n : ℕ} {S : Finset (Fin n)} :
    IsBallotSet (insert (Fin.last n) (liftFinset S)) ↔ IsBallotSet S ∧ 2 * #S + 1 ≤ n := by
  rw [isBallotSet_def, isBallotSet_def]
  let hcard := card_insert_last_liftFinset S
  have heq : ∀ x : Fin (#S + 1),
      ((insert (Fin.last n) (liftFinset S)).orderEmbOfFin rfl (Fin.cast hcard.symm x)).val =
        (Fin.snoc (α := fun _ ↦ Fin (n + 1))
          (fun j : Fin #S ↦ (S.orderEmbOfFin rfl j).castSucc) (Fin.last n) x).val := by
    intro x
    have h1 : (insert (Fin.last n) (liftFinset S)).orderEmbOfFin rfl (Fin.cast hcard.symm x) =
        (insert (Fin.last n) (liftFinset S)).orderEmbOfFin hcard x := by
      rw [orderEmbOfFin_eq_orderEmbOfFin_iff]; rfl
    rw [h1, orderEmbOfFin_insert_last_liftFinset]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := h (Fin.cast hcard.symm j.castSucc)
      rw [heq] at hj
      simpa [Fin.snoc_castSucc] using hj
    · have hl := h (Fin.cast hcard.symm (Fin.last #S))
      rw [heq] at hl
      simpa [Fin.snoc_last] using hl
  · rintro ⟨hS, hn⟩ y
    let x : Fin (#S + 1) := Fin.cast hcard y
    have hy : y = Fin.cast hcard.symm x := by ext; rfl
    rw [hy, heq]
    refine Fin.lastCases ?_ (fun j ↦ ?_) x
    · simpa [Fin.snoc_last] using hn
    · simpa [Fin.snoc_castSucc] using hS j

/-- When `Fin.last n ∉ S`, `S` is ballot-admissible in `Fin (n + 1)` if and only if `eraseLast S`
is ballot-admissible in `Fin n`. -/
theorem isBallotSet_of_last_notMem_iff {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : Fin.last n ∉ S) : IsBallotSet S ↔ IsBallotSet (eraseLast S) := by
  conv_lhs => rw [eq_liftFinset_eraseLast_of_last_notMem h]
  exact isBallotSet_liftFinset_iff

/-- When `Fin.last n ∈ S`, `S` is ballot-admissible in `Fin (n + 1)` if and only if `eraseLast S`
is ballot-admissible in `Fin n` and `2 * #(eraseLast S) + 1 ≤ n`. -/
theorem isBallotSet_of_last_mem_iff {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : Fin.last n ∈ S) :
    IsBallotSet S ↔ IsBallotSet (eraseLast S) ∧ 2 * #(eraseLast S) + 1 ≤ n := by
  conv_lhs => rw [eq_insert_last_liftFinset_eraseLast_of_last_mem h]
  exact isBallotSet_insert_last_liftFinset_iff

/-! ### 3. Squared-Norm Product Factor for Harmonic Basis Vectors -/

/-- The product factor $\prod_{j=0}^{|S|-1} \frac{a_j - 2j + 1}{a_j - 2j}$ (matching
$\prod_{i=1}^{|S|} \frac{s_i - 2i + 2}{s_i - 2i + 1}$ under $s_i = a_{i-1} + 1$) governing the
squared $\ell_2$ norm of the nullspace basis vector indexed by `S`. -/
noncomputable def ballotNormSq {n : ℕ} (S : Finset (Fin n)) : ℝ :=
  ∏ j : Fin #S,
    (((S.orderEmbOfFin rfl j).val : ℝ) - 2 * (j.val : ℝ) + 1) /
      (((S.orderEmbOfFin rfl j).val : ℝ) - 2 * (j.val : ℝ))

/-- Definitional unfolding of `ballotNormSq`. -/
theorem ballotNormSq_def {n : ℕ} (S : Finset (Fin n)) :
    ballotNormSq S =
      ∏ j : Fin #S,
        (((S.orderEmbOfFin rfl j).val : ℝ) - 2 * (j.val : ℝ) + 1) /
          (((S.orderEmbOfFin rfl j).val : ℝ) - 2 * (j.val : ℝ)) := by rfl

/-- On the empty set, `ballotNormSq` equals `1`. -/
@[simp]
theorem ballotNormSq_empty (n : ℕ) : ballotNormSq (∅ : Finset (Fin n)) = 1 := by
  rw [ballotNormSq_def]
  exact prod_eq_one fun j _ ↦ Fin.elim0 (Fin.cast card_empty j)

/-- For every ballot-admissible set `S`, every factor in `ballotNormSq S` has positive numerator
and denominator (`≥ 1`), so `0 < ballotNormSq S`. -/
theorem ballotNormSq_pos {n : ℕ} {S : Finset (Fin n)} (hS : IsBallotSet S) :
    0 < ballotNormSq S := by
  rw [ballotNormSq_def]
  refine prod_pos fun j _ ↦ ?_
  have hj : (2 * (j.val : ℝ)) + 1 ≤ ((S.orderEmbOfFin rfl j).val : ℝ) := by
    exact_mod_cast hS j
  exact div_pos (by linarith) (by linarith)

/-- `ballotNormSq` is invariant under `liftFinset`. -/
@[simp]
theorem ballotNormSq_liftFinset {n : ℕ} (S : Finset (Fin n)) :
    ballotNormSq (liftFinset S) = ballotNormSq S := by
  rw [ballotNormSq_def, ballotNormSq_def]
  refine Fintype.prod_equiv (Fin.castOrderIso (card_liftFinset S)).toEquiv _ _ fun j ↦ ?_
  rw [orderEmbOfFin_liftFinset, Fin.val_castSucc]
  rfl

/-- Multiplicative step of `ballotNormSq` upon inserting `Fin.last n` into `liftFinset S`. -/
@[simp]
theorem ballotNormSq_insert_last_liftFinset {n : ℕ} (S : Finset (Fin n)) :
    ballotNormSq (insert (Fin.last n) (liftFinset S)) =
      ballotNormSq S * (((n : ℝ) - 2 * (#S : ℝ) + 1) / ((n : ℝ) - 2 * (#S : ℝ))) := by
  rw [ballotNormSq_def, ballotNormSq_def]
  let hcard := card_insert_last_liftFinset S
  have hreindex :
      (∏ j : Fin #(insert (Fin.last n) (liftFinset S)),
        ((((insert (Fin.last n) (liftFinset S)).orderEmbOfFin rfl j).val : ℝ) -
            2 * (j.val : ℝ) + 1) /
          ((((insert (Fin.last n) (liftFinset S)).orderEmbOfFin rfl j).val : ℝ) -
            2 * (j.val : ℝ))) =
      ∏ x : Fin (#S + 1),
        (((Fin.snoc (α := fun _ ↦ Fin (n + 1))
            (fun j : Fin #S ↦ (S.orderEmbOfFin rfl j).castSucc) (Fin.last n) x).val : ℝ) -
            2 * (x.val : ℝ) + 1) /
          (((Fin.snoc (α := fun _ ↦ Fin (n + 1))
            (fun j : Fin #S ↦ (S.orderEmbOfFin rfl j).castSucc) (Fin.last n) x).val : ℝ) -
            2 * (x.val : ℝ)) := by
    refine Fintype.prod_equiv (Fin.castOrderIso hcard).toEquiv _ _ fun j ↦ ?_
    have h1 : (insert (Fin.last n) (liftFinset S)).orderEmbOfFin rfl j =
        (insert (Fin.last n) (liftFinset S)).orderEmbOfFin hcard
          ((Fin.castOrderIso hcard).toEquiv j) := by
      rw [orderEmbOfFin_eq_orderEmbOfFin_iff]; rfl
    rw [h1, orderEmbOfFin_insert_last_liftFinset]
    simp
  rw [hreindex, Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- When `Fin.last n ∉ S`, `ballotNormSq S = ballotNormSq (eraseLast S)`. -/
theorem ballotNormSq_of_last_notMem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : Fin.last n ∉ S) : ballotNormSq S = ballotNormSq (eraseLast S) := by
  conv_lhs => rw [eq_liftFinset_eraseLast_of_last_notMem h]
  exact ballotNormSq_liftFinset (eraseLast S)

/-- When `Fin.last n ∈ S`, `ballotNormSq S` factors via `ballotNormSq (eraseLast S)`. -/
theorem ballotNormSq_of_last_mem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : Fin.last n ∈ S) :
    ballotNormSq S =
      ballotNormSq (eraseLast S) *
        (((n : ℝ) - 2 * (#(eraseLast S) : ℝ) + 1) /
          ((n : ℝ) - 2 * (#(eraseLast S) : ℝ))) := by
  conv_lhs => rw [eq_insert_last_liftFinset_eraseLast_of_last_mem h]
  exact ballotNormSq_insert_last_liftFinset (eraseLast S)

/-! ### 4. Bertrand's Ballot Enumeration -/

/-- At cardinality `0`, `ballotSubsetsOfCard n 0` consists solely of `∅`. -/
theorem ballotSubsetsOfCard_zero (n : ℕ) : ballotSubsetsOfCard n 0 = {∅} := by
  ext S
  simp +contextual [card_eq_zero]

/-- There is exactly `1` ballot-admissible subset of `Fin n` of cardinality `0`. -/
@[simp]
theorem card_ballotSubsetsOfCard_zero (n : ℕ) : #(ballotSubsetsOfCard n 0) = 1 := by
  simp [ballotSubsetsOfCard_zero]

/-- When `n < 2 * i`, there are no ballot-admissible subsets of `Fin n` of cardinality `i`. -/
theorem card_ballotSubsetsOfCard_eq_zero_of_lt {n i : ℕ} (h : n < 2 * i) :
    #(ballotSubsetsOfCard n i) = 0 := by
  rw [ballotSubsetsOfCard_def, card_eq_zero, filter_eq_empty_iff]
  rintro S - ⟨rfl, hS⟩
  have := two_mul_card_le_of_isBallotSet hS
  omega

/-- Monotonicity of adjacent binomial coefficients `n.choose (i - 1) ≤ n.choose i` in the ballot
range `1 ≤ i` and `2 * i ≤ n + 1`. -/
theorem choose_pred_le_choose {n i : ℕ} (hi : 1 ≤ i) (h2i : 2 * i ≤ n + 1) :
    n.choose (i - 1) ≤ n.choose i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [Nat.add_sub_cancel]
  have habs := (Nat.choose_succ_right_eq n r).symm
  have hmul : n.choose r * (r + 1) ≤ n.choose (r + 1) * (r + 1) := by
    rw [← habs]
    exact Nat.mul_le_mul_left (n.choose r) (by omega)
  exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)

/-- **Bertrand's ballot count for fixed size**: for `1 ≤ i` and `2 * i ≤ n + 1`, the number of
ballot-admissible subsets of `Fin n` of cardinality `i` is `n.choose i - n.choose (i - 1)`. -/
theorem card_ballotSubsetsOfCard {n i : ℕ} (hi : 1 ≤ i) (h2i : 2 * i ≤ n + 1) :
    #(ballotSubsetsOfCard n i) = n.choose i - n.choose (i - 1) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge (n + 1) (2 * i) with hlt | hle
    · rw [card_ballotSubsetsOfCard_eq_zero_of_lt hlt]
      have hsym : (n + 1).choose i = (n + 1).choose (i - 1) := by
        rw [← Nat.choose_symm (by omega : i ≤ n + 1), show n + 1 - i = i - 1 by omega]
      omega
    · have hsplit := (card_filter_add_card_filter_not (s := ballotSubsetsOfCard (n + 1) i)
        (fun S : Finset (Fin (n + 1)) ↦ Fin.last n ∈ S)).symm
      have hnot : #((ballotSubsetsOfCard (n + 1) i).filter fun S ↦ Fin.last n ∉ S) =
          #(ballotSubsetsOfCard n i) := by
        refine card_bij (fun S _ ↦ eraseLast S) ?_ ?_ ?_
        · intro S hS
          simp only [mem_filter, mem_ballotSubsetsOfCard] at hS ⊢
          exact ⟨by rw [card_eraseLast_of_last_notMem hS.2, hS.1.1],
            (isBallotSet_of_last_notMem_iff hS.2).mp hS.1.2⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          simp only [mem_filter] at hS₁ hS₂
          rw [eq_liftFinset_eraseLast_of_last_notMem hS₁.2,
            eq_liftFinset_eraseLast_of_last_notMem hS₂.2, heq]
        · intro T hT
          rw [mem_ballotSubsetsOfCard] at hT
          exact ⟨liftFinset T, mem_filter.mpr ⟨mem_ballotSubsetsOfCard.mpr
            ⟨by rw [card_liftFinset, hT.1], isBallotSet_liftFinset_iff.mpr hT.2⟩,
            last_notMem_liftFinset T⟩, eraseLast_liftFinset T⟩
      have hmem : #((ballotSubsetsOfCard (n + 1) i).filter fun S ↦ Fin.last n ∈ S) =
          #(ballotSubsetsOfCard n (i - 1)) := by
        refine card_bij (fun S _ ↦ eraseLast S) ?_ ?_ ?_
        · intro S hS
          simp only [mem_filter, mem_ballotSubsetsOfCard] at hS ⊢
          exact ⟨by rw [card_eraseLast_of_last_mem hS.2, hS.1.1],
            ((isBallotSet_of_last_mem_iff hS.2).mp hS.1.2).1⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          simp only [mem_filter] at hS₁ hS₂
          rw [eq_insert_last_liftFinset_eraseLast_of_last_mem hS₁.2,
            eq_insert_last_liftFinset_eraseLast_of_last_mem hS₂.2, heq]
        · intro T hT
          rw [mem_ballotSubsetsOfCard] at hT
          refine ⟨insert (Fin.last n) (liftFinset T), mem_filter.mpr
            ⟨mem_ballotSubsetsOfCard.mpr ⟨?_, ?_⟩, mem_insert_self _ _⟩,
            eraseLast_insert_last_liftFinset T⟩
          · rw [card_insert_last_liftFinset, hT.1]; omega
          · exact isBallotSet_insert_last_liftFinset_iff.mpr ⟨hT.2, by omega⟩
      rw [hsplit, hmem, hnot]
      rcases eq_or_lt_of_le hi with rfl | hgt
      · rw [Nat.sub_self, card_ballotSubsetsOfCard_zero, ih le_rfl hle]
        simp only [Nat.sub_self, Nat.choose_one_right, Nat.choose_zero_right]
        omega
      · obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 + 1 := ⟨i - 2, by omega⟩
        simp only [Nat.add_sub_cancel]
        have ih1 := ih (by omega : 1 ≤ r + 1) (by omega)
        have ih2 := ih (by omega : 1 ≤ r + 1 + 1) hle
        have hle1 := choose_pred_le_choose (n := n) (i := r + 1) (by omega) (by omega)
        have hle2 := choose_pred_le_choose (n := n) (i := r + 1 + 1) (by omega) hle
        simp only [Nat.add_sub_cancel] at ih1 ih2 hle1 hle2
        have hp1 := Nat.choose_succ_succ n (r + 1)
        have hp2 := Nat.choose_succ_succ n r
        simp only [Nat.succ_eq_add_one] at hp1 hp2
        rw [ih1, ih2, hp1, hp2]
        omega

/-- **Bertrand's ballot count up to cardinality `k`**: for `2 * k ≤ n + 1`, the family
`ballotSubsets n k` ($\mathcal{H}_{n, k}$) has cardinality `n.choose k`. -/
theorem card_ballotSubsets {n k : ℕ} (h2k : 2 * k ≤ n + 1) :
    #(ballotSubsets n k) = n.choose k := by
  induction k with
  | zero =>
    have heq : ballotSubsets n 0 = ballotSubsetsOfCard n 0 := by
      ext S; simp +contextual [card_eq_zero]
    rw [heq, card_ballotSubsetsOfCard_zero, Nat.choose_zero_right]
  | succ k ih =>
    have hunion : ballotSubsets n (k + 1) =
        ballotSubsets n k ∪ ballotSubsetsOfCard n (k + 1) := by
      ext S
      simp only [mem_ballotSubsets, mem_union, mem_ballotSubsetsOfCard]
      by_cases hS : IsBallotSet S <;> [ (simp only [hS, and_true]; omega); simp [hS] ]
    have hdisj : Disjoint (ballotSubsets n k) (ballotSubsetsOfCard n (k + 1)) := by
      rw [disjoint_left]
      intro S h₁ h₂
      rw [mem_ballotSubsets] at h₁
      rw [mem_ballotSubsetsOfCard] at h₂
      omega
    rw [hunion, card_union_of_disjoint hdisj, ih (by omega),
      card_ballotSubsetsOfCard (by omega) h2k]
    have hle := choose_pred_le_choose (n := n) (i := k + 1) (by omega) h2k
    simp only [Nat.add_sub_cancel] at hle ⊢
    omega

/-- **Dimension match for the slice Fourier index set**: for every `k ≤ n`,
`#(ballotSubsets n (min k (n - k))) = n.choose k`. -/
theorem card_ballotSubsets_min {n k : ℕ} (hkn : k ≤ n) :
    #(ballotSubsets n (min k (n - k))) = n.choose k := by
  rw [card_ballotSubsets (by omega)]
  rcases le_total k (n - k) with hle | hge
  · rw [min_eq_left hle]
  · rw [min_eq_right hge, Nat.choose_symm hkn]

/-! ### 5. Concrete Non-Vacuity Benchmark Checks (`n = 4, k = 2`) -/

/-- For `n = 4, k = 2`, `#(ballotSubsets 4 2) = 6 = Nat.choose 4 2`. -/
theorem card_ballotSubsets_four_two : #(ballotSubsets 4 2) = 6 := by
  rw [card_ballotSubsets (by omega)]
  decide

/-- For `n = 4, i = 2`, `#(ballotSubsetsOfCard 4 2) = 2 = Nat.choose 4 2 - Nat.choose 4 1`. -/
theorem card_ballotSubsetsOfCard_four_two : #(ballotSubsetsOfCard 4 2) = 2 := by
  rw [card_ballotSubsetsOfCard (by omega) (by omega)]
  decide

/-- `{1, 3} ⊆ Fin 4` (representing `{2, 4} ⊆ {1, 2, 3, 4}` with $2 \ge 2$ and $4 \ge 4$) belongs
to `ballotSubsets 4 2`. -/
theorem pair_one_three_mem_ballotSubsets_four_two :
    ({1, 3} : Finset (Fin 4)) ∈ ballotSubsets 4 2 := by
  have heq : ({1, 3} : Finset (Fin 4)) =
      insert (Fin.last 3) (liftFinset ({1} : Finset (Fin 3))) := by decide
  rw [heq, mem_ballotSubsets]
  refine ⟨by decide, isBallotSet_insert_last_liftFinset_iff.mpr ?_⟩
  simp

/-- `{1, 2} ⊆ Fin 4` (representing `{2, 3} ⊆ {1, 2, 3, 4}` where $3 < 4$) does not belong to
`ballotSubsets 4 2`. -/
theorem pair_one_two_notMem_ballotSubsets_four_two :
    ({1, 2} : Finset (Fin 4)) ∉ ballotSubsets 4 2 := by
  rw [mem_ballotSubsets]
  rintro ⟨-, hS⟩
  have hnot : Fin.last 3 ∉ ({1, 2} : Finset (Fin 4)) := by decide
  have hS' : IsBallotSet (eraseLast ({1, 2} : Finset (Fin 4))) :=
    (isBallotSet_of_last_notMem_iff hnot).mp hS
  have hcard : #(eraseLast ({1, 2} : Finset (Fin 4))) = 2 := by decide
  have hle := two_mul_card_le_of_isBallotSet hS'
  omega

end Papers.arxiv_2111_03213
