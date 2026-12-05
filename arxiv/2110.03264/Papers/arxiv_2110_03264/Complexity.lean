module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Sehrawat, Bikash Bhattacharjya, "RNA
   Number of Some Parity Signed Generalized Petersen Graphs", arXiv:2110.03264,
   https://arxiv.org/abs/2110.03264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03264.Preliminaries
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Data.Nat.Choose.Sum

/-!
# Complexity of Computing the *rna* Number and Open Problems (`arXiv:2110.03264`)

This module formalizes Sections 7 and 8 of `arXiv:2110.03264` under standard Lean axioms:

1. **Equicut families $\mathcal{A}$ and $\mathcal{B}$** (Equations `` and
   ``):
   - `Papers.arxiv_2110_03264.familyA`: the finset of all vertex subsets of cardinality
     `⌊|V| / 2⌋`, with `familyA_def`, `mem_familyA_iff`, `card_familyA`, and `familyA_nonempty`.
   - `Papers.arxiv_2110_03264.familyB`: the multiset of edge-boundary sizes
     `|(G.edgeBoundaryFinset A)|` for `A ∈ familyA V`, with `familyB_def`, `card_familyB`,
     `card_familyB_eq_choose`, `familyB_ne_zero`, `mem_familyB_iff`, and `rnaNumber_mem_familyB`.
2. **Computable Algorithm 1 and correctness** (Algorithm 1 and Lemma 14 at `main.tex:1225-1248`):
   - `Papers.arxiv_2110_03264.allSubsetsList` and
     `Papers.arxiv_2110_03264.equicutSubsetsList`:
     computable duplicate-free list enumeration of `familyA (Fin n)`.
   - `Papers.arxiv_2110_03264.cutSizeComputable`, `Papers.arxiv_2110_03264.cutList`,
     `Papers.arxiv_2110_03264.minList`, and `Papers.arxiv_2110_03264.rnaAlgorithm`:
     computable implementation of Algorithm 1 on `SimpleGraph (Fin n)`.
   - `Papers.arxiv_2110_03264.rnaAlgorithm_eq_rnaNumber`:
     proof that `rnaAlgorithm G = G.rnaNumber` (Lemma 14).
3. **Step-accumulating complexity analysis (Theorem 16, ``)**:
   - `Papers.arxiv_2110_03264.rnaAlgorithmTimed`: a step-accumulating execution of Algorithm 1
     tracking subset branching, filtering, `(Fin n × Fin n)` adjacency checks, list construction,
     and minimum-selection comparisons.
   - `Papers.arxiv_2110_03264.rnaAlgorithmTimed_steps_le` and
     `Papers.arxiv_2110_03264.rnaAlgorithmTimed_steps_isBigO`: uniform worst-case bound
     `rnaAlgorithmWorstSteps` and the asymptotic bound $O(2^n + n^{\lfloor n/2 \rfloor})$.
4. **Section 8 Open Problems and Conjecture 1** (``, Problems 2–4):
   - `Papers.arxiv_2110_03264.rnaPolyTimeConjecture`: abbreviation for the canonical
     `SimpleGraph.RnaPolyTimeConjecture` in
     `PaperLib.Combinatorics.SimpleGraph.RnaCutCharacterization`.
   - `Papers.arxiv_2110_03264.remainingGPParams`,
     `Papers.arxiv_2110_03264.four_le_rnaNumber_of_remainingGPParams`,
     `Papers.arxiv_2110_03264.rnaNumber_le_of_remainingGPParams` (Problem 2).
   - `Papers.arxiv_2110_03264.oddFourNMinusOneSharpnessSet`,
     `Papers.arxiv_2110_03264.oddFourNMinusOneMinOrder`, and lower/witness bounds (Problem 3).
   - `Papers.arxiv_2110_03264.oddRegularRnaSet`,
     `Papers.arxiv_2110_03264.maxOddRegularRna`, upper bound `m * k / 2`, emptiness guards, and
     complete/cubic/generalized-Petersen witnesses (Problem 4).

## Main declarations

* `Papers.arxiv_2110_03264.familyA`, `Papers.arxiv_2110_03264.familyB`.
* `Papers.arxiv_2110_03264.allSubsetsList`, `Papers.arxiv_2110_03264.equicutSubsetsList`,
  `Papers.arxiv_2110_03264.cutSizeComputable`, `Papers.arxiv_2110_03264.cutList`,
  `Papers.arxiv_2110_03264.rnaAlgorithm`, `Papers.arxiv_2110_03264.rnaAlgorithm_eq_rnaNumber`.
* `Papers.arxiv_2110_03264.rnaAlgorithmTimed`,
  `Papers.arxiv_2110_03264.rnaAlgorithmWorstSteps`,
  `Papers.arxiv_2110_03264.rnaAlgorithmTimed_steps_le`,
  `Papers.arxiv_2110_03264.rnaAlgorithmTimed_steps_isBigO`,
  `Papers.arxiv_2110_03264.rnaAlgorithmTimed_isBigO`.
* `Papers.arxiv_2110_03264.rnaPolyTimeConjecture`,
  `Papers.arxiv_2110_03264.rnaPolyTimeConjecture_iff`,
  `Papers.arxiv_2110_03264.remainingGPParams`,
  `Papers.arxiv_2110_03264.four_le_rnaNumber_of_remainingGPParams`,
  `Papers.arxiv_2110_03264.oddFourNMinusOneSharpnessSet`,
  `Papers.arxiv_2110_03264.oddFourNMinusOneMinOrder`,
  `Papers.arxiv_2110_03264.oddRegularRnaSet`,
  `Papers.arxiv_2110_03264.maxOddRegularRna`,
  `Papers.arxiv_2110_03264.maxOddRegularRna_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.03264`):

* Section 7 (``, ``, L1209–1219):
  `familyA`, `familyB`.
* Section 7, Algorithm 1 and Lemma 14 (L1225–1248):
  `equicutSubsetsList`, `cutSizeComputable`, `cutList`, `rnaAlgorithm`,
  `rnaAlgorithm_eq_rnaNumber`.
* Section 7, Theorem 16 (``, L1252–1259):
  `rnaAlgorithmTimed`, `rnaAlgorithmWorstSteps`, `rnaAlgorithmTimed_steps_isBigO`.
* Section 8, Problem 2 (``,
  L1264–1266): `remainingGPParams`, `four_le_rnaNumber_of_remainingGPParams`.
* Section 8, Problem 3 (``, L1270–1272):
  `oddFourNMinusOneSharpnessSet`, `oddFourNMinusOneMinOrder`.
* Section 8, Problem 4 (``,
  L1274–1276): `oddRegularRnaSet`, `maxOddRegularRna`, `maxOddRegularRna_le`,
  `complete_rna_mem_oddRegularRnaSet`, `one_mem_oddRegularRnaSet_three`,
  `gp_three_rna_mem_oddRegularRnaSet`.
* Section 8, Conjecture 1 (``, L1280–1282):
  `rnaPolyTimeConjecture`, `rnaPolyTimeConjecture_iff`.

## Formalization Notes

None.
-/

public section

open SimpleGraph Finset

namespace Papers.arxiv_2110_03264

/-! ### 1. Equicut Families $\mathcal{A}$ and $\mathcal{B}$ -/

section Families

/-- The family of all vertex subsets of `V` of cardinality `⌊|V| / 2⌋`. -/
@[expose] def familyA (V : Type*) [Fintype V] : Finset (Finset V) :=
  Finset.univ.powersetCard (Fintype.card V / 2)

/-- Definitional expansion of `familyA`. -/
theorem familyA_def (V : Type*) [Fintype V] :
    familyA V = Finset.univ.powersetCard (Fintype.card V / 2) :=
  rfl

/-- Membership characterization for `familyA`. -/
@[simp, grind =]
theorem mem_familyA_iff {V : Type*} [Fintype V] {A : Finset V} :
    A ∈ familyA V ↔ A.card = Fintype.card V / 2 := by
  simp [familyA_def, Finset.mem_powersetCard]

/-- Cardinality of `familyA`: `C(|V|, ⌊|V| / 2⌋)`. -/
theorem card_familyA (V : Type*) [Fintype V] :
    (familyA V).card = Nat.choose (Fintype.card V) (Fintype.card V / 2) := by
  rw [familyA_def, Finset.card_powersetCard, Finset.card_univ]

/-- The family `familyA V` is always nonempty. -/
theorem familyA_nonempty (V : Type*) [Fintype V] : (familyA V).Nonempty := by
  rw [← Finset.card_pos, card_familyA]
  exact Nat.choose_pos (Nat.div_le_self _ 2)

/-- The multiset of cut sizes `|(G.edgeBoundaryFinset A)|` over all `A ∈ familyA V`. -/
@[expose] def familyB {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Multiset ℕ :=
  (familyA V).val.map fun A ↦ (G.edgeBoundaryFinset A).card

/-- Definitional expansion of `familyB`. -/
theorem familyB_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    familyB G = (familyA V).val.map fun A ↦ (G.edgeBoundaryFinset A).card :=
  rfl

/-- Counting multiplicities, `familyB G` has the same cardinality as `familyA V`. -/
theorem card_familyB {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (familyB G).card = (familyA V).card := by
  rw [familyB_def, Multiset.card_map, Finset.card_def]

/-- Cardinality of `familyB G` as a central binomial coefficient. -/
theorem card_familyB_eq_choose {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (familyB G).card = Nat.choose (Fintype.card V) (Fintype.card V / 2) := by
  rw [card_familyB, card_familyA]

/-- The multiset `familyB G` is never empty. -/
theorem familyB_ne_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : familyB G ≠ 0 := by
  intro h0
  have hcard : (familyB G).card = 0 := by rw [h0, Multiset.card_zero]
  rw [card_familyB, Finset.card_eq_zero] at hcard
  exact (familyA_nonempty V).ne_empty hcard

/-- Membership characterization for `familyB`. -/
@[simp, grind =]
theorem mem_familyB_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} :
    k ∈ familyB G ↔
      ∃ A : Finset V, A.card = Fintype.card V / 2 ∧ (G.edgeBoundaryFinset A).card = k := by
  rw [familyB_def, Multiset.mem_map]
  simp only [Finset.mem_val, mem_familyA_iff]

/-- Every element of `familyB G` is an upper bound on `G.rnaNumber`. -/
theorem rnaNumber_le_of_mem_familyB {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : k ∈ familyB G) : G.rnaNumber ≤ k := by
  obtain ⟨A, hA, rfl⟩ := mem_familyB_iff.mp hk
  exact SimpleGraph.rnaNumber_le_card_edgeBoundaryFinset G hA

/-- `G.rnaNumber` belongs to `familyB G`. -/
theorem rnaNumber_mem_familyB {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.rnaNumber ∈ familyB G := by
  obtain ⟨A, hA, hcard⟩ := SimpleGraph.exists_card_edgeBoundaryFinset_eq_rnaNumber G
  exact mem_familyB_iff.mpr ⟨A, hA, hcard⟩

end Families

/-! ### 2. Computable Algorithm 1 and Correctness -/

section Algorithm1

/-- Computable recursive enumeration of all subsets of the elements of a list `xs`. -/
@[expose] def allSubsetsList {α : Type*} [DecidableEq α] : List α → List (Finset α)
  | [] => [∅]
  | x :: xs =>
    let rest := allSubsetsList xs
    rest ++ rest.map (insert x)

/-- Base case for `allSubsetsList`. -/
@[simp, grind =]
theorem allSubsetsList_nil {α : Type*} [DecidableEq α] :
    (allSubsetsList ([] : List α)) = [∅] :=
  rfl

/-- Recursive step for `allSubsetsList`. -/
theorem allSubsetsList_cons {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    allSubsetsList (x :: xs) = allSubsetsList xs ++ (allSubsetsList xs).map (insert x) :=
  rfl

/-- `allSubsetsList xs` has length `2 ^ xs.length`. -/
theorem length_allSubsetsList {α : Type*} [DecidableEq α] (xs : List α) :
    (allSubsetsList xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [allSubsetsList_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.pow_succ, Nat.mul_two]

/-- Membership characterization for `allSubsetsList`: `A ∈ allSubsetsList xs` iff all elements of
`A` occur in `xs`. -/
theorem mem_allSubsetsList_iff {α : Type*} [DecidableEq α] {xs : List α} {A : Finset α} :
    A ∈ allSubsetsList xs ↔ ∀ a ∈ A, a ∈ xs := by
  induction xs generalizing A with
  | nil =>
    simp only [allSubsetsList_nil, List.mem_singleton, List.not_mem_nil, imp_false]
    constructor
    · rintro rfl a ha; simp at ha
    · intro h; ext a; simp [h a]
  | cons x xs ih =>
    rw [allSubsetsList_cons, List.mem_append, List.mem_map]
    constructor
    · rintro (hA | ⟨B, hB, rfl⟩) a ha
      · exact List.mem_cons_of_mem x ((ih.mp hA) a ha)
      · rcases Finset.mem_insert.mp ha with rfl | haB
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x ((ih.mp hB) a haB)
    · intro hsub
      by_cases hx : x ∈ A
      · right
        refine ⟨A.erase x, ih.mpr fun a ha ↦ ?_, Finset.insert_erase hx⟩
        obtain ⟨hax, haA⟩ := Finset.mem_erase.mp ha
        rcases List.mem_cons.mp (hsub a haA) with rfl | hmem
        · exact (hax rfl).elim
        · exact hmem
      · left
        refine ih.mpr fun a ha ↦ ?_
        rcases List.mem_cons.mp (hsub a ha) with rfl | hmem
        · exact (hx ha).elim
        · exact hmem

/-- If `xs` has no duplicates, then `allSubsetsList xs` has no duplicates. -/
theorem nodup_allSubsetsList {α : Type*} [DecidableEq α] {xs : List α} (hxs : xs.Nodup) :
    (allSubsetsList xs).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hxs
    obtain ⟨hx_not, hxs'⟩ := hxs
    have hrest : (allSubsetsList xs).Nodup := ih hxs'
    have hnot : ∀ B ∈ allSubsetsList xs, x ∉ B := fun B hB hxB ↦
      hx_not (mem_allSubsetsList_iff.mp hB x hxB)
    have hmap : ((allSubsetsList xs).map (insert x)).Nodup := by
      refine hrest.map_on fun B₁ hB₁ B₂ hB₂ heq ↦ ?_
      have hx₁ : x ∉ B₁ := hnot B₁ hB₁
      have hx₂ : x ∉ B₂ := hnot B₂ hB₂
      have her := congrArg (fun S ↦ Finset.erase S x) heq
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using her
    rw [allSubsetsList_cons, List.nodup_append]
    refine ⟨hrest, hmap, fun A hA₁ B hB heq ↦ ?_⟩
    subst heq
    rw [List.mem_map] at hB
    obtain ⟨C, -, rfl⟩ := hB
    exact hnot (insert x C) hA₁ (Finset.mem_insert_self x C)

/-- Computable duplicate-free list enumeration of `familyA (Fin n)`. -/
@[expose] def equicutSubsetsList (n : ℕ) : List (Finset (Fin n)) :=
  (allSubsetsList (List.finRange n)).filter fun A ↦ decide (A.card = n / 2)

/-- Definitional expansion of `equicutSubsetsList`. -/
theorem equicutSubsetsList_def (n : ℕ) :
    equicutSubsetsList n =
      (allSubsetsList (List.finRange n)).filter fun A ↦ decide (A.card = n / 2) :=
  rfl

/-- Membership characterization for `equicutSubsetsList`. -/
@[simp, grind =]
theorem mem_equicutSubsetsList_iff {n : ℕ} {A : Finset (Fin n)} :
    A ∈ equicutSubsetsList n ↔ A.card = n / 2 := by
  rw [equicutSubsetsList_def, List.mem_filter, mem_allSubsetsList_iff, decide_eq_true_iff]
  simp [List.mem_finRange]

/-- `equicutSubsetsList n` has no duplicate subsets. -/
theorem nodup_equicutSubsetsList (n : ℕ) : (equicutSubsetsList n).Nodup :=
  (nodup_allSubsetsList (List.nodup_finRange n)).filter _

/-- `equicutSubsetsList n` converts to the finset `familyA (Fin n)`. -/
theorem toFinset_equicutSubsetsList (n : ℕ) :
    (equicutSubsetsList n).toFinset = familyA (Fin n) := by
  ext A
  simp [List.mem_toFinset]

/-- The length of `equicutSubsetsList n` is `C(n, ⌊n / 2⌋)`. -/
theorem length_equicutSubsetsList (n : ℕ) :
    (equicutSubsetsList n).length = Nat.choose n (n / 2) := by
  rw [← List.toFinset_card_of_nodup (nodup_equicutSubsetsList n), toFinset_equicutSubsetsList,
    card_familyA, Fintype.card_fin]

/-- `equicutSubsetsList n` is never empty. -/
theorem equicutSubsetsList_ne_nil (n : ℕ) : equicutSubsetsList n ≠ [] := by
  intro hnil
  have hlen : (equicutSubsetsList n).length = 0 := by rw [hnil, List.length_nil]
  rw [length_equicutSubsetsList] at hlen
  have hpos : 0 < Nat.choose n (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
  omega

/-- Computable cut size `|[A : A^c]|` in `G : SimpleGraph (Fin n)`. -/
@[expose] def cutSizeComputable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : ℕ :=
  ∑ u ∈ A, ∑ v : Fin n, if v ∉ A ∧ G.Adj u v then 1 else 0

/-- Definitional expansion of `cutSizeComputable`. -/
theorem cutSizeComputable_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) :
    cutSizeComputable G A = ∑ u ∈ A, ∑ v : Fin n, if v ∉ A ∧ G.Adj u v then 1 else 0 :=
  rfl

/-- `cutSizeComputable G A` equals `|(G.edgeBoundaryFinset A)|`. -/
theorem cutSizeComputable_eq_card_edgeBoundaryFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A : Finset (Fin n)) :
    cutSizeComputable G A = (G.edgeBoundaryFinset A).card := by
  rw [cutSizeComputable_def, SimpleGraph.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset, and_comm]

/-- Computable list of cut sizes over all equicut subsets in `equicutSubsetsList n`. -/
@[expose] def cutList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  (equicutSubsetsList n).map (cutSizeComputable G)

/-- Definitional expansion of `cutList`. -/
theorem cutList_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    cutList G = (equicutSubsetsList n).map (cutSizeComputable G) :=
  rfl

/-- As a multiset, `cutList G` coincides with `familyB G`. -/
theorem cutList_coe_eq_familyB {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (cutList G : Multiset ℕ) = familyB G := by
  have hval : (equicutSubsetsList n : Multiset (Finset (Fin n))) = (familyA (Fin n)).val := by
    rw [← toFinset_equicutSubsetsList n, List.toFinset_val, (nodup_equicutSubsetsList n).dedup]
  rw [cutList_def, ← Multiset.map_coe, hval, familyB_def]
  exact Multiset.map_congr rfl fun A _ ↦ cutSizeComputable_eq_card_edgeBoundaryFinset G A

/-- The length of `cutList G` is `C(n, ⌊n / 2⌋)`. -/
theorem length_cutList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (cutList G).length = Nat.choose n (n / 2) := by
  rw [cutList_def, List.length_map, length_equicutSubsetsList]

/-- `cutList G` is never empty. -/
theorem cutList_ne_nil {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    cutList G ≠ [] := by
  rw [cutList_def, ne_eq, List.map_eq_nil_iff]
  exact equicutSubsetsList_ne_nil n

/-- Membership characterization for `cutList G`. -/
@[simp, grind =]
theorem mem_cutList_iff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {k : ℕ} :
    k ∈ cutList G ↔
      ∃ A : Finset (Fin n), A.card = n / 2 ∧ (G.edgeBoundaryFinset A).card = k := by
  rw [cutList_def, List.mem_map]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, mem_equicutSubsetsList_iff.mp hA,
      (cutSizeComputable_eq_card_edgeBoundaryFinset G A).symm⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, mem_equicutSubsetsList_iff.mpr hA, cutSizeComputable_eq_card_edgeBoundaryFinset G A⟩

/-- Recursive accumulator for the minimum of a list of natural numbers. -/
@[expose] def minListAux (acc : ℕ) : List ℕ → ℕ
  | [] => acc
  | y :: ys => minListAux (min acc y) ys

/-- Computable minimum of a list of natural numbers (totalized to `0` on `[]`). -/
@[expose] def minList : List ℕ → ℕ
  | [] => 0
  | x :: xs => minListAux x xs

private lemma minListAux_mem (acc : ℕ) (ys : List ℕ) :
    minListAux acc ys = acc ∨ minListAux acc ys ∈ ys := by
  induction ys generalizing acc with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    rw [minListAux]
    rcases ih (min acc y) with h | h
    · rw [h]
      rcases min_cases acc y with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exact Or.inl hmin
      · exact Or.inr (by simp [hmin])
    · exact Or.inr (List.mem_cons_of_mem y h)

private lemma minListAux_le (acc : ℕ) (ys : List ℕ) :
    minListAux acc ys ≤ acc ∧ ∀ y ∈ ys, minListAux acc ys ≤ y := by
  induction ys generalizing acc with
  | nil => simp [minListAux]
  | cons y ys ih =>
    rw [minListAux]
    obtain ⟨hacc, hys⟩ := ih (min acc y)
    refine ⟨hacc.trans (min_le_left acc y), ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hacc.trans (min_le_right acc z)
    · exact hys z hz'

/-- For any nonempty list `l`, `minList l` belongs to `l`. -/
theorem minList_mem_of_ne_nil {l : List ℕ} (hl : l ≠ []) : minList l ∈ l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons x xs =>
    rw [minList]
    rcases minListAux_mem x xs with h | h
    · simp [h]
    · exact List.mem_cons_of_mem x h

/-- For every `k ∈ l`, `minList l ≤ k`. -/
theorem minList_le_of_mem {l : List ℕ} {k : ℕ} (hk : k ∈ l) : minList l ≤ k := by
  cases l with
  | nil => simp at hk
  | cons x xs =>
    rw [minList]
    obtain ⟨hx, hxs⟩ := minListAux_le x xs
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hx
    · exact hxs k hk'

/-- Computable procedure returning the *rna* number of `G` by minimizing cut sizes over all
nearly-equal vertex bipartitions. -/
@[expose] def rnaAlgorithm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  minList (cutList G)

/-- Definitional expansion of `rnaAlgorithm`. -/
theorem rnaAlgorithm_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    rnaAlgorithm G = minList (cutList G) :=
  rfl

/-- The natural number returned by `rnaAlgorithm G` equals `G.rnaNumber`. -/
theorem rnaAlgorithm_eq_rnaNumber {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    rnaAlgorithm G = G.rnaNumber := by
  rw [rnaAlgorithm_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨A₀, hA₀, hcard₀⟩ := SimpleGraph.exists_card_edgeBoundaryFinset_eq_rnaNumber G
    have hA₀' : A₀.card = n / 2 := by simpa [Fintype.card_fin] using hA₀
    have hmem : G.rnaNumber ∈ cutList G := mem_cutList_iff.mpr ⟨A₀, hA₀', hcard₀⟩
    exact minList_le_of_mem hmem
  · have hmem : minList (cutList G) ∈ cutList G := minList_mem_of_ne_nil (cutList_ne_nil G)
    obtain ⟨A, hA, hcard⟩ := mem_cutList_iff.mp hmem
    have hA' : A.card = Fintype.card (Fin n) / 2 := by simpa [Fintype.card_fin] using hA
    exact hcard ▸ SimpleGraph.rnaNumber_le_card_edgeBoundaryFinset G hA'

end Algorithm1

/-! ### 3. Step-Accumulating Complexity Analysis (Theorem 16) -/

section TimeComplexity

/-- Step-accumulating list map returning `(l.map f, steps)`. -/
@[expose] def mapTimed {α β : Type*} (f : α → β) : List α → List β × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let r := mapTimed f xs
    (f x :: r.1, r.2 + 1)

private lemma mapTimed_fst {α β : Type*} (f : α → β) (xs : List α) :
    (mapTimed f xs).1 = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapTimed, ih]

private lemma mapTimed_snd {α β : Type*} (f : α → β) (xs : List α) :
    (mapTimed f xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mapTimed, ih]

/-- Step-accumulating list append returning `(xs ++ ys, steps)`. -/
@[expose] def appendTimed {α : Type*} : List α → List α → List α × ℕ
  | [], ys => (ys, 0)
  | x :: xs, ys =>
    let r := appendTimed xs ys
    (x :: r.1, r.2 + 1)

private lemma appendTimed_fst {α : Type*} (xs ys : List α) :
    (appendTimed xs ys).1 = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendTimed, ih]

private lemma appendTimed_snd {α : Type*} (xs ys : List α) :
    (appendTimed xs ys).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [appendTimed, ih]

/-- Step-accumulating list filter returning `(xs.filter p, steps)`. -/
@[expose] def filterTimed {α : Type*} (p : α → Bool) : List α → List α × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let r := filterTimed p xs
    (if p x then x :: r.1 else r.1, r.2 + 1)

private lemma filterTimed_fst {α : Type*} (p : α → Bool) (xs : List α) :
    (filterTimed p xs).1 = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterTimed, List.filter_cons, ih]

private lemma filterTimed_snd {α : Type*} (p : α → Bool) (xs : List α) :
    (filterTimed p xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [filterTimed, ih]

/-- Step-accumulating enumeration of all subsets of `xs`, sharing the recursive call `rest` and
accumulating the map, append, and branching step costs. -/
@[expose] def allSubsetsTimed {α : Type*} [DecidableEq α] : List α → List (Finset α) × ℕ
  | [] => ([∅], 1)
  | x :: xs =>
    let rest := allSubsetsTimed xs
    let mapped := mapTimed (insert x) rest.1
    let combined := appendTimed rest.1 mapped.1
    (combined.1, rest.2 + mapped.2 + combined.2 + 1)

private lemma allSubsetsTimed_fst {α : Type*} [DecidableEq α] (xs : List α) :
    (allSubsetsTimed xs).1 = allSubsetsList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [allSubsetsTimed, allSubsetsList_cons, appendTimed_fst, mapTimed_fst, ih]

private lemma allSubsetsTimed_snd_le {α : Type*} [DecidableEq α] (xs : List α) :
    (allSubsetsTimed xs).2 + 2 ≤ 3 * 2 ^ xs.length := by
  induction xs with
  | nil => simp [allSubsetsTimed]
  | cons x xs ih =>
    rw [allSubsetsTimed, List.length_cons, Nat.pow_succ]
    simp only [mapTimed_snd, appendTimed_snd, allSubsetsTimed_fst, length_allSubsetsList]
    have hpow : 1 ≤ 2 ^ xs.length := Nat.one_le_two_pow
    omega

/-- Step-accumulating enumeration and filtering of vertex subsets of size `n / 2`. -/
@[expose] def equicutSubsetsTimed (n : ℕ) : List (Finset (Fin n)) × ℕ :=
  let all := allSubsetsTimed (List.finRange n)
  let eqs := filterTimed (fun A ↦ decide (A.card = n / 2)) all.1
  (eqs.1, all.2 + eqs.2)

private lemma equicutSubsetsTimed_fst (n : ℕ) :
    (equicutSubsetsTimed n).1 = equicutSubsetsList n := by
  simp [equicutSubsetsTimed, equicutSubsetsList_def, filterTimed_fst, allSubsetsTimed_fst]

private lemma equicutSubsetsTimed_snd_le (n : ℕ) :
    (equicutSubsetsTimed n).2 ≤ 4 * 2 ^ n := by
  simp only [equicutSubsetsTimed, filterTimed_snd, allSubsetsTimed_fst, length_allSubsetsList,
    List.length_finRange]
  have h := allSubsetsTimed_snd_le (List.finRange n)
  rw [List.length_finRange] at h
  omega

/-- Inner loop of cut-size computation: checks adjacency `G.Adj u v` across `v ∈ vs`. -/
@[expose] def cutRowTimed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (u : Fin n) : List (Fin n) → ℕ × ℕ
  | [] => (0, 0)
  | v :: vs =>
    let r := cutRowTimed G A u vs
    (r.1 + (if u ∈ A ∧ v ∉ A ∧ G.Adj u v then 1 else 0), r.2 + 1)

private lemma cutRowTimed_fst {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (u : Fin n) (vs : List (Fin n)) :
    (cutRowTimed G A u vs).1 =
      (vs.map fun v ↦ if u ∈ A ∧ v ∉ A ∧ G.Adj u v then 1 else 0).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp [cutRowTimed, ih, Nat.add_comm]

private lemma cutRowTimed_snd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (u : Fin n) (vs : List (Fin n)) :
    (cutRowTimed G A u vs).2 = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [cutRowTimed, ih]

/-- Outer loop of cut-size computation over `u ∈ us` and `v ∈ vs`. -/
@[expose] def cutRowsTimed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (vs : List (Fin n)) : List (Fin n) → ℕ × ℕ
  | [] => (0, 0)
  | u :: us =>
    let row := cutRowTimed G A u vs
    let rest := cutRowsTimed G A vs us
    (row.1 + rest.1, row.2 + rest.2)

private lemma cutRowsTimed_fst {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (vs us : List (Fin n)) :
    (cutRowsTimed G A vs us).1 =
      (us.map fun u ↦ (vs.map fun v ↦ if u ∈ A ∧ v ∉ A ∧ G.Adj u v then 1 else 0).sum).sum := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [cutRowsTimed, cutRowTimed_fst, ih]

private lemma cutRowsTimed_snd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) (vs us : List (Fin n)) :
    (cutRowsTimed G A vs us).2 = us.length * vs.length := by
  induction us with
  | nil => simp [cutRowsTimed]
  | cons u us ih =>
    simp [cutRowsTimed, cutRowTimed_snd, ih, Nat.succ_mul, Nat.add_comm]

/-- Step-accumulating computation of `|[A : A^c]|` performing all `n * n` adjacency checks over
`List.finRange n × List.finRange n`. -/
@[expose] def cutSizeTimed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : ℕ × ℕ :=
  cutRowsTimed G A (List.finRange n) (List.finRange n)

private lemma list_sum_map_finRange (n : ℕ) (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ x : Fin n, f x := by
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hto : (List.finRange n).toFinset = Finset.univ := by
    ext x; simp
  rw [← hto, List.sum_toFinset _ hnodup]

private lemma cutSizeTimed_fst {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : (cutSizeTimed G A).1 = cutSizeComputable G A := by
  rw [cutSizeTimed, cutRowsTimed_fst]
  have hinner : ∀ u : Fin n,
      ((List.finRange n).map fun v ↦ if u ∈ A ∧ v ∉ A ∧ G.Adj u v then 1 else 0).sum =
        ∑ v : Fin n, if u ∈ A ∧ v ∉ A ∧ G.Adj u v then 1 else 0 := fun u ↦
    list_sum_map_finRange n _
  simp only [hinner]
  rw [list_sum_map_finRange, cutSizeComputable_def]
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [hu]
  · intro u _ huA
    simp [huA]

private lemma cutSizeTimed_snd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : Finset (Fin n)) : (cutSizeTimed G A).2 = n * n := by
  rw [cutSizeTimed, cutRowsTimed_snd, List.length_finRange]

/-- Step-accumulating computation of cut sizes over a list of vertex subsets `As`. -/
@[expose] def cutListTimed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Finset (Fin n)) → List ℕ × ℕ
  | [] => ([], 1)
  | A :: As =>
    let c := cutSizeTimed G A
    let rest := cutListTimed G As
    (c.1 :: rest.1, c.2 + 1 + rest.2)

private lemma cutListTimed_fst {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (As : List (Finset (Fin n))) :
    (cutListTimed G As).1 = As.map (cutSizeComputable G) := by
  induction As with
  | nil => rfl
  | cons A As ih => simp [cutListTimed, cutSizeTimed_fst, ih]

private lemma cutListTimed_snd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (As : List (Finset (Fin n))) :
    (cutListTimed G As).2 = As.length * (n * n + 1) + 1 := by
  induction As with
  | nil => simp [cutListTimed]
  | cons A As ih =>
    simp only [cutListTimed, cutSizeTimed_snd, ih, List.length_cons, Nat.succ_mul]
    ring

/-- Step-accumulating minimum helper counting list comparisons. -/
@[expose] def minListTimedAux (acc : ℕ) : List ℕ → ℕ × ℕ
  | [] => (acc, 1)
  | y :: ys =>
    let r := minListTimedAux (min acc y) ys
    (r.1, r.2 + 1)

/-- Step-accumulating minimum search over a list `l : List ℕ`. -/
@[expose] def minListTimed : List ℕ → ℕ × ℕ
  | [] => (0, 1)
  | x :: xs => minListTimedAux x xs

private lemma minListTimedAux_fst (acc : ℕ) (ys : List ℕ) :
    (minListTimedAux acc ys).1 = minListAux acc ys := by
  induction ys generalizing acc with
  | nil => rfl
  | cons y ys ih => simp [minListTimedAux, minListAux, ih]

private lemma minListTimedAux_snd (acc : ℕ) (ys : List ℕ) :
    (minListTimedAux acc ys).2 = ys.length + 1 := by
  induction ys generalizing acc with
  | nil => rfl
  | cons y ys ih => simp [minListTimedAux, ih]

private lemma minListTimed_fst (l : List ℕ) : (minListTimed l).1 = minList l := by
  cases l with
  | nil => rfl
  | cons x xs => exact minListTimedAux_fst x xs

private lemma minListTimed_snd_le (l : List ℕ) : (minListTimed l).2 ≤ l.length + 1 := by
  cases l with
  | nil => simp [minListTimed]
  | cons x xs =>
    rw [minListTimed, minListTimedAux_snd, List.length_cons]
    omega

/-- Step-accumulating execution of `rnaAlgorithm G` returning `(rnaAlgorithm G, steps)`. -/
@[expose] def rnaAlgorithmTimed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ × ℕ :=
  let eqs := equicutSubsetsTimed n
  let cuts := cutListTimed G eqs.1
  let ans := minListTimed cuts.1
  (ans.1, eqs.2 + cuts.2 + ans.2)

/-- The computed value of `rnaAlgorithmTimed G` equals `rnaAlgorithm G`. -/
theorem rnaAlgorithmTimed_fst_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (rnaAlgorithmTimed G).1 = rnaAlgorithm G := by
  simp [rnaAlgorithmTimed, minListTimed_fst, cutListTimed_fst, equicutSubsetsTimed_fst,
    cutList_def, rnaAlgorithm_def]

/-- The computed value of `rnaAlgorithmTimed G` equals `G.rnaNumber`. -/
theorem rnaAlgorithmTimed_fst_eq_rnaNumber {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (rnaAlgorithmTimed G).1 = G.rnaNumber := by
  rw [rnaAlgorithmTimed_fst_eq, rnaAlgorithm_eq_rnaNumber]

/-- Uniform worst-case step bound for `rnaAlgorithmTimed` on `n`-vertex graphs. -/
@[expose] def rnaAlgorithmWorstSteps (n : ℕ) : ℕ :=
  4 * 2 ^ n + 2 * Nat.choose n (n / 2) * (n * n + 1) + 2

/-- Definitional expansion of `rnaAlgorithmWorstSteps`. -/
theorem rnaAlgorithmWorstSteps_def (n : ℕ) :
    rnaAlgorithmWorstSteps n = 4 * 2 ^ n + 2 * Nat.choose n (n / 2) * (n * n + 1) + 2 :=
  rfl

/-- Pointwise uniform step bound: for every `n`-vertex graph `G`, the accumulated step count of
`rnaAlgorithmTimed G` is bounded by `rnaAlgorithmWorstSteps n`. -/
theorem rnaAlgorithmTimed_steps_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (rnaAlgorithmTimed G).2 ≤ rnaAlgorithmWorstSteps n := by
  simp only [rnaAlgorithmTimed]
  have h1 : (equicutSubsetsTimed n).2 ≤ 4 * 2 ^ n := equicutSubsetsTimed_snd_le n
  have h2 : (cutListTimed G (equicutSubsetsTimed n).1).2 =
      Nat.choose n (n / 2) * (n * n + 1) + 1 := by
    rw [cutListTimed_snd, equicutSubsetsTimed_fst, length_equicutSubsetsList]
  have h3 : (minListTimed (cutListTimed G (equicutSubsetsTimed n).1).1).2 ≤
      Nat.choose n (n / 2) + 1 := by
    rw [cutListTimed_fst, equicutSubsetsTimed_fst]
    exact (minListTimed_snd_le _).trans (by rw [List.length_map, length_equicutSubsetsList])
  have hc : Nat.choose n (n / 2) ≤ Nat.choose n (n / 2) * (n * n + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h2mul : 2 * Nat.choose n (n / 2) * (n * n + 1) =
      Nat.choose n (n / 2) * (n * n + 1) + Nat.choose n (n / 2) * (n * n + 1) := by ring
  rw [rnaAlgorithmWorstSteps_def, h2mul]
  omega

private lemma choose_half_le_two_pow (n : ℕ) : Nat.choose n (n / 2) ≤ 2 ^ n := by
  have hmem : n / 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hle : n.choose (n / 2) ≤ ∑ m ∈ Finset.range (n + 1), n.choose m :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  rwa [Nat.sum_range_choose] at hle

private lemma two_mul_two_pow_mul_quad_le_pow (k : ℕ) (hk : 7 ≤ k) :
    2 * 2 ^ k * ((2 * k + 1) ^ 2 + 1) ≤ k ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hquad : (2 * (k + 1) + 1) ^ 2 + 1 ≤ 2 * ((2 * k + 1) ^ 2 + 1) := by nlinarith
    calc
      2 * 2 ^ (k + 1) * ((2 * (k + 1) + 1) ^ 2 + 1)
          ≤ 2 * (2 * 2 ^ k) * (2 * ((2 * k + 1) ^ 2 + 1)) := by
            rw [Nat.pow_succ']
            gcongr
      _ = 4 * (2 * 2 ^ k * ((2 * k + 1) ^ 2 + 1)) := by ring
      _ ≤ 4 * k ^ k := by gcongr
      _ ≤ (k + 1) * k ^ k := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) k)
      _ = (k + 1) ^ (k + 1) := by rw [Nat.pow_succ']

private lemma two_pow_mul_sq_add_one_le_pow_half {n : ℕ} (hn : 14 ≤ n) :
    2 ^ n * (n * n + 1) ≤ n ^ (n / 2) := by
  set k := n / 2
  have hk7 : 7 ≤ k := by omega
  have hn_le : n ≤ 2 * k + 1 := by omega
  have h2k_le : 2 * k ≤ n := by omega
  have hpow2 : 2 ^ n ≤ 2 * 2 ^ (2 * k) := by
    calc
      2 ^ n ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by omega) hn_le
      _ = 2 * 2 ^ (2 * k) := by rw [Nat.pow_succ']
  have hquad : n * n + 1 ≤ (2 * k + 1) ^ 2 + 1 := by nlinarith
  have hind := two_mul_two_pow_mul_quad_le_pow k hk7
  calc
    2 ^ n * (n * n + 1)
        ≤ (2 * 2 ^ (2 * k)) * ((2 * k + 1) ^ 2 + 1) := Nat.mul_le_mul hpow2 hquad
    _ = 2 ^ k * (2 * 2 ^ k * ((2 * k + 1) ^ 2 + 1)) := by
          rw [Nat.two_mul k, pow_add]; ring
    _ ≤ 2 ^ k * k ^ k := Nat.mul_le_mul_left (2 ^ k) hind
    _ = (2 * k) ^ k := (Nat.mul_pow 2 k k).symm
    _ ≤ n ^ k := Nat.pow_le_pow_left h2k_le k

private lemma rnaAlgorithmWorstSteps_le_of_fourteen_le {n : ℕ} (hn : 14 ≤ n) :
    rnaAlgorithmWorstSteps n ≤ 6 * (2 ^ n + n ^ (n / 2)) := by
  have hch : Nat.choose n (n / 2) ≤ 2 ^ n := choose_half_le_two_pow n
  have hmul : 2 * Nat.choose n (n / 2) * (n * n + 1) ≤ 2 * n ^ (n / 2) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 ((Nat.mul_le_mul_right _ hch).trans
      (two_pow_mul_sq_add_one_le_pow_half hn))
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [rnaAlgorithmWorstSteps_def]
  omega

/-- The worst-case step count `rnaAlgorithmWorstSteps n` is `O(2^n + n ^ (n / 2))`. -/
theorem rnaAlgorithmTimed_steps_isBigO :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (rnaAlgorithmWorstSteps n : ℝ))
      (fun n : ℕ ↦ ((2 ^ n + n ^ (n / 2) : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 6 (Filter.eventually_atTop.mpr ⟨14, fun n hn ↦ ?_⟩)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast rnaAlgorithmWorstSteps_le_of_fourteen_le hn

/-- For any graph family `G : ∀ n : ℕ, SimpleGraph (Fin n)`, the accumulated step count
`(rnaAlgorithmTimed (G n)).2` is `O(2^n + n ^ (n / 2))`. -/
theorem rnaAlgorithmTimed_isBigO (G : ∀ n : ℕ, SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj] :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ ((rnaAlgorithmTimed (G n)).2 : ℝ))
      (fun n : ℕ ↦ ((2 ^ n + n ^ (n / 2) : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 6 (Filter.eventually_atTop.mpr ⟨14, fun n hn ↦ ?_⟩)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast (rnaAlgorithmTimed_steps_le (G n)).trans
    (rnaAlgorithmWorstSteps_le_of_fourteen_le hn)

end TimeComplexity

/-! ### 4. Section 8 Open Problems and Conjecture 1 -/

section OpenProblems

/-- Proposition asserting that the *rna* number of a finite graph can be computed in
deterministic polynomial time, abbreviating `SimpleGraph.RnaPolyTimeConjecture`. -/
abbrev rnaPolyTimeConjecture : Prop := SimpleGraph.RnaPolyTimeConjecture

/-- Polynomial-time computability characterization of `rnaPolyTimeConjecture`. -/
theorem rnaPolyTimeConjecture_iff :
    rnaPolyTimeConjecture ↔
      Computability.ComputableInPolyTime SimpleGraph.encodeFinGraph Computability.encodeBinaryNat
        (fun I : SimpleGraph.FinGraph ↦
          let _ := Classical.decRel I.2.Adj
          I.2.rnaNumber) :=
  SimpleGraph.rnaPolyTimeConjecture_iff

/-- Parameter predicate `7 ≤ n`, `3 ≤ k`, and `2 * k < n` for generalized Petersen graphs
`GP(n, k)` with `k ≥ 3`. -/
@[expose] def remainingGPParams (n k : ℕ) : Prop :=
  7 ≤ n ∧ 3 ≤ k ∧ 2 * k < n

/-- Definitional expansion of `remainingGPParams`. -/
theorem remainingGPParams_def (n k : ℕ) :
    remainingGPParams n k ↔ 7 ≤ n ∧ 3 ≤ k ∧ 2 * k < n :=
  Iff.rfl

/-- Logical characterization of `remainingGPParams`. -/
@[simp, grind =]
theorem remainingGPParams_iff {n k : ℕ} :
    remainingGPParams n k ↔ 7 ≤ n ∧ 3 ≤ k ∧ 2 * k < n :=
  Iff.rfl

private lemma stepAdvance_one_add_step {n k : ℕ} (hk : k < n) (a : Fin n) (t : ℕ) :
    stepAdvance 1 a t + ⟨k, hk⟩ = stepAdvance 1 a (t + k) := by
  apply Fin.ext
  simp only [stepAdvance_def, mul_one, Fin.val_add, Nat.mod_add_mod]
  congr 1
  ring

private lemma stepAdvance_one_add_n {n : ℕ} (a : Fin n) (t : ℕ) :
    stepAdvance 1 a (t + n) = stepAdvance 1 a t := by
  apply Fin.ext
  simp only [stepAdvance_def, mul_one]
  rw [← Nat.add_assoc, Nat.add_mod_right]

/-- For parameters satisfying `remainingGPParams n k`,
`4 ≤ (generalizedPetersenGraph n k).rnaNumber`. -/
theorem four_le_rnaNumber_of_remainingGPParams {n k : ℕ} [NeZero n]
    (h : remainingGPParams n k) :
    4 ≤ (SimpleGraph.generalizedPetersenGraph n k).rnaNumber := by
  obtain ⟨hn7, hk3, hnk⟩ := h
  rw [SimpleGraph.le_rnaNumber_iff]
  intro A hA
  have hA' : A.card = n := by
    rw [Fintype.card_sum, ZMod.card n] at hA
    omega
  have hdecomp := card_edgeBoundaryFinset_generalizedPetersenGraph (by omega) (by omega) hnk A
  by_contra hlt4
  have hS_lt : (gpSpokeCrossFinset n A).card < 4 := by omega
  have hprop := gpOuter_inner_proper_nonempty_of_spokes_lt hA' (by omega)
  have hcU_ge : 2 ≤ ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).card :=
    two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
      (Nat.gcd_one_right n) hprop.1 hprop.2.1
  have hevenU : Even ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).card :=
    even_card_edgeBoundaryFinset_stepGraph (by omega) (by omega) (gpOuterSet n A)
  have hevenV : Even ((stepGraph n k).edgeBoundaryFinset (gpInnerSet n A)).card :=
    even_card_edgeBoundaryFinset_stepGraph (by omega) (by omega) (gpInnerSet n A)
  obtain ⟨rU, hrU⟩ := hevenU
  obtain ⟨rV, hrV⟩ := hevenV
  have hcU_eq : ((stepGraph n 1).edgeBoundaryFinset (gpOuterSet n A)).card = 2 := by omega
  have hcV_eq : ((stepGraph n k).edgeBoundaryFinset (gpInnerSet n A)).card = 0 := by omega
  have hS_le : (gpSpokeCrossFinset n A).card ≤ 1 := by omega
  obtain ⟨a, ha_eq⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
    (by omega) (by omega) (Nat.gcd_one_right n) hcU_eq
  set U := gpOuterSet n A
  set V' := gpInnerSet n A
  have hsum : U.card + V'.card = n := (card_gpOuterSet_add_card_gpInnerSet A).trans hA'
  have hdiff : Int.natAbs ((U.card : ℤ) - (V'.card : ℤ)) ≤ (gpSpokeCrossFinset n A).card :=
    natAbs_sub_card_gpOuter_inner_le_spokes A
  have hm_lo : 3 ≤ U.card := by omega
  have hm_hi : U.card ≤ n - k := by omega
  have hk_lt : k < n := by omega
  have hnk_lt : n - k + 1 < n := by omega
  let y₀ : Fin n := stepAdvance 1 a 0
  let y₁ : Fin n := stepAdvance 1 a 1
  let x₀ : Fin n := stepAdvance 1 a (n - k)
  let x₁ : Fin n := stepAdvance 1 a (n - k + 1)
  have hy₀_U : y₀ ∈ U := by
    rw [ha_eq, mem_stepArc_iff]
    exact ⟨0, by omega, rfl⟩
  have hy₁_U : y₁ ∈ U := by
    rw [ha_eq, mem_stepArc_iff]
    exact ⟨1, by omega, rfl⟩
  have hinj : Set.InjOn (stepAdvance 1 a) (Finset.range n : Set ℕ) := by
    simpa [Nat.gcd_one_right n] using stepAdvance_injOn_range_div_gcd 1 a
  have hnot_in_U : ∀ t, U.card ≤ t → t < n → stepAdvance 1 a t ∉ U := by
    intro t ht1 ht2 hmem
    rw [ha_eq, mem_stepArc_iff] at hmem
    obtain ⟨s, hs, hseq⟩ := hmem
    have hst : s = t := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr ht2)) hseq
    omega
  have hx₀_notU : x₀ ∉ U := hnot_in_U (n - k) hm_hi (by omega)
  have hx₁_notU : x₁ ∉ U := hnot_in_U (n - k + 1) (by omega) hnk_lt
  let D : Finset (Fin n) := Finset.univ.filter fun i ↦
    (i ∈ U ∧ i ∉ V') ∨ (i ∈ V' ∧ i ∉ U)
  have hD_le : D.card ≤ 1 := by
    have hcard_eq : D.card ≤ (gpSpokeCrossFinset n A).card := by
      refine Finset.card_le_card_of_injOn (fun i ↦ ZMod.finEquiv n i) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, D, U, V', Finset.mem_filter, Finset.mem_univ, true_and,
          mem_gpOuterSet_iff, mem_gpInnerSet_iff] at hi
        simpa [mem_gpSpokeCrossFinset_iff] using hi
      · intro i _ j _ heq
        exact (ZMod.finEquiv n).injective heq
    exact hcard_eq.trans hS_le
  have hx₀_ne_x₁ : x₀ ≠ x₁ := fun h ↦ by
    have h01 : n - k = n - k + 1 := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hnk_lt)) h
    omega
  have hy₀_ne_y₁ : y₀ ≠ y₁ := fun h ↦ by
    have h01 : (0 : ℕ) = 1 := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h
    omega
  have hx₀_ne_y₀ : x₀ ≠ y₀ := fun h ↦ hx₀_notU (h ▸ hy₀_U)
  have hx₀_ne_y₁ : x₀ ≠ y₁ := fun h ↦ hx₀_notU (h ▸ hy₁_U)
  have hx₁_ne_y₀ : x₁ ≠ y₀ := fun h ↦ hx₁_notU (h ▸ hy₀_U)
  have hx₁_ne_y₁ : x₁ ≠ y₁ := fun h ↦ hx₁_notU (h ▸ hy₁_U)
  have hex_entry : (stepEntryFinset n k hk_lt V').Nonempty := by
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty] at hnone
    have hnotin : ∀ z : Fin n, z ∉ stepEntryFinset n k hk_lt V' := fun z hz ↦ by
      rw [hnone] at hz; simp at hz
    have h0 : x₀ ∈ D ∨ y₀ ∈ D := by
      by_cases hxV : x₀ ∈ V'
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hxV, hx₀_notU⟩⟩)
      · have hyV : y₀ ∉ V' := fun hyV ↦ hnotin x₀ (mem_stepEntryFinset_iff.mpr ⟨hxV, by
          have had : x₀ + ⟨k, hk_lt⟩ = y₀ := by
            rw [stepAdvance_one_add_step hk_lt]
            have hadd : n - k + k = 0 + n := by omega
            rw [hadd]
            exact stepAdvance_one_add_n a 0
          rwa [had]⟩)
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hy₀_U, hyV⟩⟩)
    have h1 : x₁ ∈ D ∨ y₁ ∈ D := by
      by_cases hxV : x₁ ∈ V'
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hxV, hx₁_notU⟩⟩)
      · have hyV : y₁ ∉ V' := fun hyV ↦ hnotin x₁ (mem_stepEntryFinset_iff.mpr ⟨hxV, by
          have had : x₁ + ⟨k, hk_lt⟩ = y₁ := by
            rw [stepAdvance_one_add_step hk_lt]
            have hadd : n - k + 1 + k = 1 + n := by omega
            rw [hadd]
            exact stepAdvance_one_add_n a 1
          rwa [had]⟩)
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hy₁_U, hyV⟩⟩)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · have h2 : ({x₀, x₁} : Finset (Fin n)) ⊆ D := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have := (Finset.card_le_card h2).trans hD_le
      rw [Finset.card_pair hx₀_ne_x₁] at this; omega
    · have h2 : ({x₀, y₁} : Finset (Fin n)) ⊆ D := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have := (Finset.card_le_card h2).trans hD_le
      rw [Finset.card_pair hx₀_ne_y₁] at this; omega
    · have h2 : ({y₀, x₁} : Finset (Fin n)) ⊆ D := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have := (Finset.card_le_card h2).trans hD_le
      rw [Finset.card_pair hx₁_ne_y₀.symm] at this; omega
    · have h2 : ({y₀, y₁} : Finset (Fin n)) ⊆ D := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have := (Finset.card_le_card h2).trans hD_le
      rw [Finset.card_pair hy₀_ne_y₁] at this; omega
  have hex_pos : 0 < (stepExitFinset n k hk_lt V').card := by
    rw [card_stepExitFinset_eq_card_stepEntryFinset hk_lt V']
    exact Finset.card_pos.mpr hex_entry
  have hcV_ge : 2 ≤ ((stepGraph n k).edgeBoundaryFinset V').card := by
    rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (by omega) hnk V']
    omega
  omega

/-- For parameters satisfying `remainingGPParams n k`,
`(generalizedPetersenGraph n k).rnaNumber ≤ n`. -/
theorem rnaNumber_le_of_remainingGPParams {n k : ℕ} [NeZero n] (h : remainingGPParams n k) :
    (SimpleGraph.generalizedPetersenGraph n k).rnaNumber ≤ n := by
  obtain ⟨hn7, hk3, hnk⟩ := h
  let A : Finset (ZMod n ⊕ ZMod n) := Finset.univ.image Sum.inr
  have hA_card : A.card = n := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, ZMod.card n]
  have hU_empty : gpOuterSet n A = ∅ := by
    ext i
    simp [A]
  have hV_univ : gpInnerSet n A = Finset.univ := by
    ext i
    simp [A]
  have hS_le : (gpSpokeCrossFinset n A).card ≤ n := by
    calc (gpSpokeCrossFinset n A).card ≤ (Finset.univ : Finset (ZMod n)).card :=
          Finset.card_le_univ _
      _ = n := ZMod.card n
  have hcut := card_edgeBoundaryFinset_generalizedPetersenGraph (by omega) (by omega) hnk A
  rw [hU_empty, hV_univ, edgeBoundaryFinset_empty, edgeBoundaryFinset_univ] at hcut
  simp only [Finset.card_empty, zero_add] at hcut
  exact (rnaNumber_generalizedPetersenGraph_le_of_set hA_card).trans (hcut ▸ hS_le)

/-- Concrete witness that `remainingGPParams` is inhabited: `remainingGPParams 7 3`. -/
theorem remainingGPParams_seven_three : remainingGPParams 7 3 := by
  simp [remainingGPParams]

/-- The set of vertex counts `m` for which there exists a connected `(4 * n - 1)`-regular graph on
`Fin m` with *rna* number `1`. -/
@[expose] def oddFourNMinusOneSharpnessSet (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ G : SimpleGraph (Fin m),
    let _ := Classical.decRel G.Adj
    G.Connected ∧ G.IsRegularOfDegree (4 * n - 1) ∧ G.rnaNumber = 1}

/-- Definitional expansion of `oddFourNMinusOneSharpnessSet`. -/
theorem oddFourNMinusOneSharpnessSet_def (n : ℕ) :
    oddFourNMinusOneSharpnessSet n =
      {m : ℕ | ∃ G : SimpleGraph (Fin m),
        let _ := Classical.decRel G.Adj
        G.Connected ∧ G.IsRegularOfDegree (4 * n - 1) ∧ G.rnaNumber = 1} :=
  rfl

/-- Membership characterization for `oddFourNMinusOneSharpnessSet`. -/
@[simp, grind =]
theorem mem_oddFourNMinusOneSharpnessSet_iff {n m : ℕ} :
    m ∈ oddFourNMinusOneSharpnessSet n ↔
      ∃ G : SimpleGraph (Fin m),
        let _ := Classical.decRel G.Adj
        G.Connected ∧ G.IsRegularOfDegree (4 * n - 1) ∧ G.rnaNumber = 1 :=
  Iff.rfl

/-- Minimum order of a connected `(4 * n - 1)`-regular graph with *rna* number `1`. -/
@[expose] noncomputable def oddFourNMinusOneMinOrder (n : ℕ) : ℕ :=
  sInf (oddFourNMinusOneSharpnessSet n)

/-- For `1 ≤ n`, every order `m ∈ oddFourNMinusOneSharpnessSet n` satisfies
`8 * n + 2 ≤ m`. -/
theorem eight_mul_add_two_le_of_mem_oddFourNMinusOneSharpnessSet {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ∈ oddFourNMinusOneSharpnessSet n) : 8 * n + 2 ≤ m := by
  obtain ⟨G, hconn, hreg, hrna⟩ := mem_oddFourNMinusOneSharpnessSet_iff.mp hm
  let _ := Classical.decRel G.Adj
  obtain ⟨S, hScard, hcut⟩ := SimpleGraph.exists_card_edgeBoundaryFinset_eq_rnaNumber G
  rw [hrna] at hcut
  have hS_eq : S.card = m / 2 := by simpa [Fintype.card_fin] using hScard
  have hsum := G.sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset S
  have hdeg : ∑ v ∈ S, G.degree v = S.card * (4 * n - 1) := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul]
  rw [hdeg, hcut] at hsum
  have hS_odd : S.card % 2 = 1 := by
    have h4n_odd : (4 * n - 1) % 2 = 1 := by omega
    have hmod : (S.card * (4 * n - 1)) % 2 = 1 := by omega
    rw [Nat.mul_mod, h4n_odd, Nat.mul_one, Nat.mod_mod] at hmod
    exact hmod
  have hS_ge2 : 2 ≤ S.card := by
    by_contra hlt2
    have hS1 : S.card = 1 := by omega
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hS1
    rw [G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, Finset.sum_singleton] at hcut
    have hsub : G.neighborFinset w \ {w} = G.neighborFinset w := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem]
      simp [SimpleGraph.mem_neighborFinset]
    rw [hsub, SimpleGraph.card_neighborFinset_eq_degree, hreg w] at hcut
    omega
  have hex_zero : ∃ w ∈ S, (G.neighborFinset w \ S).card = 0 := by
    by_contra hnone
    push Not at hnone
    have hge1 : ∀ w ∈ S, 1 ≤ (G.neighborFinset w \ S).card := fun w hw ↦
      Nat.pos_of_ne_zero (hnone w hw)
    have hsum_ge : S.card ≤ ∑ w ∈ S, (G.neighborFinset w \ S).card := by
      calc
        S.card = ∑ _w ∈ S, 1 := by simp
        _ ≤ ∑ w ∈ S, (G.neighborFinset w \ S).card := Finset.sum_le_sum hge1
    rw [← G.card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff, hcut] at hsum_ge
    omega
  obtain ⟨w, hwS, hw_empty⟩ := hex_zero
  have hsub : G.neighborFinset w ⊆ S :=
    Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hw_empty)
  have hw_not : w ∉ G.neighborFinset w := by simp [SimpleGraph.mem_neighborFinset]
  have hcard_ge : 4 * n ≤ S.card := by
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hwS, hsub⟩)
    rw [Finset.card_insert_of_notMem hw_not, SimpleGraph.card_neighborFinset_eq_degree, hreg w]
      at hle
    omega
  omega

private def fiveVertexHalfBridgeGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v : Fin 5 ↦
    (stepGraph 5 1).Adj u v ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4)

private lemma fiveVertexHalfBridgeGraph_adj_iff (u v : Fin 5) :
    fiveVertexHalfBridgeGraph.Adj u v ↔
      (stepGraph 5 1).Adj u v ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) := by
  simp only [fiveVertexHalfBridgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h.ne, Or.inl (Or.inl h)⟩
    · exact ⟨by decide, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨by decide, Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · exact ⟨by decide, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private instance instDecidableRelFiveVertexHalfBridgeGraph :
    DecidableRel fiveVertexHalfBridgeGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (fiveVertexHalfBridgeGraph_adj_iff u v)

/-- Concrete witness for `n = 1`: there exists a connected `3`-regular graph on `10` vertices
with *rna* number `1`, so `10 ∈ oddFourNMinusOneSharpnessSet 1`. -/
theorem ten_mem_oddFourNMinusOneSharpnessSet_one :
    10 ∈ oddFourNMinusOneSharpnessSet 1 := by
  have hconn5 : fiveVertexHalfBridgeGraph.Connected := by
    have hle : cycleGraph 5 ≤ fiveVertexHalfBridgeGraph := by
      intro u v huv
      rw [← stepGraph_one_eq_cycleGraph (by omega : 2 ≤ 5)] at huv
      exact (fiveVertexHalfBridgeGraph_adj_iff u v).mpr (Or.inl huv)
    exact (SimpleGraph.connected_cycleGraph (n := 5) (by omega)).mono hle
  have hdeg0 : fiveVertexHalfBridgeGraph.degree 0 = 2 := by decide
  have hdeg_pos : ∀ v : Fin 5, v ≠ 0 → fiveVertexHalfBridgeGraph.degree v = 3 := by decide
  let H := SimpleGraph.bridgeJoin fiveVertexHalfBridgeGraph fiveVertexHalfBridgeGraph 0 0
  have hH_conn : H.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    have hinl : ∀ u v : Fin 5, H.Reachable (.inl u) (.inl v) := fun u v ↦ by
      obtain ⟨p⟩ := hconn5 u v
      exact ⟨p.map ⟨Sum.inl, fun h ↦
        (SimpleGraph.bridgeJoin_adj_inl_inl _ _ 0 0 _ _).mpr h⟩⟩
    have hinr : ∀ u v : Fin 5, H.Reachable (.inr u) (.inr v) := fun u v ↦ by
      obtain ⟨p⟩ := hconn5 u v
      exact ⟨p.map ⟨Sum.inr, fun h ↦
        (SimpleGraph.bridgeJoin_adj_inr_inr _ _ 0 0 _ _).mpr h⟩⟩
    have hbr : H.Reachable (.inl 0) (.inr 0) :=
      SimpleGraph.Adj.reachable
        ((SimpleGraph.bridgeJoin_adj_inl_inr _ _ 0 0 0 0).mpr ⟨rfl, rfl⟩)
    cases x with
    | inl u =>
      cases y with
      | inl v => exact hinl u v
      | inr v => exact (hinl u 0).trans (hbr.trans (hinr 0 v))
    | inr u =>
      cases y with
      | inl v => exact (hinr u 0).trans (hbr.symm.trans (hinl 0 v))
      | inr v => exact hinr u v
  have hH_reg : H.IsRegularOfDegree 3 := by
    rintro (u | u)
    · rw [SimpleGraph.degree_bridgeJoin_inl]
      by_cases hu : u = 0
      · subst hu; simp [hdeg0]
      · simp [hu, hdeg_pos u hu]
    · rw [SimpleGraph.degree_bridgeJoin_inr]
      by_cases hu : u = 0
      · subst hu; simp [hdeg0]
      · simp [hu, hdeg_pos u hu]
  have hH_rna : H.rnaNumber = 1 :=
    SimpleGraph.rnaNumber_bridgeJoin_eq_one hconn5 hconn5 0 0 (by simp)
  let e : Fin 5 ⊕ Fin 5 ≃ Fin 10 := finSumFinEquiv
  let G : SimpleGraph (Fin 10) := H.map e.toEmbedding
  let _ := Classical.decRel G.Adj
  have φ : H ≃g G := SimpleGraph.Iso.map e H
  refine ⟨G, ?_, ?_, ?_⟩
  · exact φ.connected_iff.mp hH_conn
  · intro v
    have hdeg_eq : G.degree v = H.degree (φ.symm v) := by
      have := φ.degree_eq (φ.symm v)
      simp
    rw [hdeg_eq, hH_reg]
  · rw [← φ.rnaNumber_eq, hH_rna]

/-- Sharpness at `n = 1`: `oddFourNMinusOneMinOrder 1 = 10`. -/
theorem oddFourNMinusOneMinOrder_one : oddFourNMinusOneMinOrder 1 = 10 := by
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ten_mem_oddFourNMinusOneSharpnessSet_one
  · refine le_csInf ⟨10, ten_mem_oddFourNMinusOneSharpnessSet_one⟩ ?_
    intro m hm
    exact eight_mul_add_two_le_of_mem_oddFourNMinusOneSharpnessSet (by omega) hm

/-- The set of achievable *rna* numbers `G.rnaNumber` among finite connected `k`-regular
simple graphs `G` of order `m` with odd degree `3 ≤ k`. -/
@[expose] def oddRegularRnaSet (k m : ℕ) : Set ℕ :=
  {r : ℕ | Odd k ∧ 3 ≤ k ∧ ∃ G : SimpleGraph (Fin m),
    let _ := Classical.decRel G.Adj
    G.Connected ∧ G.IsRegularOfDegree k ∧ G.rnaNumber = r}

/-- Definitional expansion of `oddRegularRnaSet`. -/
theorem oddRegularRnaSet_def (k m : ℕ) :
    oddRegularRnaSet k m =
      {r : ℕ | Odd k ∧ 3 ≤ k ∧ ∃ G : SimpleGraph (Fin m),
        let _ := Classical.decRel G.Adj
        G.Connected ∧ G.IsRegularOfDegree k ∧ G.rnaNumber = r} :=
  rfl

/-- Membership characterization for `oddRegularRnaSet`. -/
@[simp, grind =]
theorem mem_oddRegularRnaSet_iff {k m r : ℕ} :
    r ∈ oddRegularRnaSet k m ↔
      Odd k ∧ 3 ≤ k ∧ ∃ G : SimpleGraph (Fin m),
        let _ := Classical.decRel G.Adj
        G.Connected ∧ G.IsRegularOfDegree k ∧ G.rnaNumber = r :=
  Iff.rfl

/-- When `k` is even, `oddRegularRnaSet k m` is empty. -/
theorem oddRegularRnaSet_empty_of_even {k m : ℕ} (hk : Even k) :
    oddRegularRnaSet k m = ∅ := by
  ext r
  simp only [mem_oddRegularRnaSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hodd, -⟩
  obtain ⟨a, ha⟩ := hk
  obtain ⟨b, hb⟩ := hodd
  omega

/-- When `k < 3`, `oddRegularRnaSet k m` is empty. -/
theorem oddRegularRnaSet_empty_of_lt_three {k m : ℕ} (hk : k < 3) :
    oddRegularRnaSet k m = ∅ := by
  ext r
  simp only [mem_oddRegularRnaSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hk3, _⟩
  omega

/-- When `m` is odd, no odd-regular graph of order `m` exists, so `oddRegularRnaSet k m = ∅`. -/
theorem oddRegularRnaSet_empty_of_odd_order {k m : ℕ} (hm : Odd m) :
    oddRegularRnaSet k m = ∅ := by
  ext r
  simp only [mem_oddRegularRnaSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hodd, -, G, -, hreg, -⟩
  let _ := Classical.decRel G.Adj
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hdeg : ∑ v : Fin m, G.degree v = m * k := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      Fintype.card_fin]
  obtain ⟨t, ht⟩ := hm.mul hodd
  omega

/-- Every `r ∈ oddRegularRnaSet k m` satisfies `r ≤ m * k / 2`. -/
theorem le_half_mul_of_mem_oddRegularRnaSet {k m r : ℕ} (hr : r ∈ oddRegularRnaSet k m) :
    r ≤ m * k / 2 := by
  obtain ⟨_, _, G, _, hreg, rfl⟩ := mem_oddRegularRnaSet_iff.mp hr
  let _ := Classical.decRel G.Adj
  obtain ⟨S, -, hcut⟩ := SimpleGraph.exists_card_edgeBoundaryFinset_eq_rnaNumber G
  have hsub : G.edgeBoundaryFinset S ⊆ G.edgeFinset := fun e he ↦
    SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_edgeBoundaryFinset_iff.mp he).1
  have hle_edge : G.rnaNumber ≤ G.edgeFinset.card := hcut ▸ Finset.card_le_card hsub
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hdeg : ∑ v : Fin m, G.degree v = m * k := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      Fintype.card_fin]
  omega

/-- For all `k` and `m`, `oddRegularRnaSet k m` is bounded above. -/
theorem oddRegularRnaSet_bddAbove (k m : ℕ) : BddAbove (oddRegularRnaSet k m) :=
  ⟨m * k / 2, fun _ hr ↦ le_half_mul_of_mem_oddRegularRnaSet hr⟩

/-- Maximum *rna* number over all connected `k`-regular graphs of order `m` (`3 ≤ k` odd),
defaulting to `0` when no such graph exists. -/
@[expose] noncomputable def maxOddRegularRna (k m : ℕ) : ℕ :=
  sSup (oddRegularRnaSet k m)

/-- Definitional expansion of `maxOddRegularRna`. -/
theorem maxOddRegularRna_def (k m : ℕ) :
    maxOddRegularRna k m = sSup (oddRegularRnaSet k m) :=
  rfl

/-- Any achievable `r ∈ oddRegularRnaSet k m` satisfies `r ≤ maxOddRegularRna k m`. -/
theorem le_maxOddRegularRna_of_mem {k m r : ℕ} (hr : r ∈ oddRegularRnaSet k m) :
    r ≤ maxOddRegularRna k m :=
  le_csSup (oddRegularRnaSet_bddAbove k m) hr

/-- For all `k` and `m`, `maxOddRegularRna k m ≤ m * k / 2`. -/
theorem maxOddRegularRna_le (k m : ℕ) : maxOddRegularRna k m ≤ m * k / 2 := by
  rcases (oddRegularRnaSet k m).eq_empty_or_nonempty with h_empty | h_ne
  · rw [maxOddRegularRna_def, h_empty]
    simp
  · exact csSup_le h_ne fun _ hr ↦ le_half_mul_of_mem_oddRegularRnaSet hr

/-- For every odd `k ≥ 3`, the complete graph `K_{k + 1}` witnesses an element of
`oddRegularRnaSet k (k + 1)`. -/
theorem complete_rna_mem_oddRegularRnaSet {k : ℕ} (hk : 3 ≤ k) (hodd : Odd k) :
    ((k + 1) / 2) * ((k + 2) / 2) ∈ oddRegularRnaSet k (k + 1) := by
  let G : SimpleGraph (Fin (k + 1)) := ⊤
  have htop_rna : G.rnaNumber = ((k + 1) / 2) * ((k + 2) / 2) := by
    rw [SimpleGraph.rnaNumber_top, Fintype.card_fin]
  let _ := Classical.decRel G.Adj
  refine mem_oddRegularRnaSet_iff.mpr ⟨hodd, hk, G, ?_, ?_, ?_⟩
  · have : Nontrivial (Fin (k + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    exact SimpleGraph.connected_top
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset v = Finset.univ.erase v := by
      ext w
      simp [G, SimpleGraph.mem_neighborFinset, ne_comm]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  · convert htop_rna

/-- Concrete witness for cubic graphs (`k = 3`, order `10`): `1 ∈ oddRegularRnaSet 3 10`. -/
theorem one_mem_oddRegularRnaSet_three : 1 ∈ oddRegularRnaSet 3 10 := by
  obtain ⟨G, hconn, hreg, hrna⟩ :=
    mem_oddFourNMinusOneSharpnessSet_iff.mp ten_mem_oddFourNMinusOneSharpnessSet_one
  exact mem_oddRegularRnaSet_iff.mpr ⟨⟨1, rfl⟩, le_rfl, G, hconn, by simpa using hreg, hrna⟩

/-- For every `n ≥ 7`, the generalized Petersen graph `GP(n, 3)` witnesses an element of
`oddRegularRnaSet 3 (2 * n)` lying in `[4, n]`. -/
theorem gp_three_rna_mem_oddRegularRnaSet {n : ℕ} [NeZero n] (hn : 7 ≤ n) :
    (SimpleGraph.generalizedPetersenGraph n 3).rnaNumber ∈ oddRegularRnaSet 3 (2 * n) ∧
      4 ≤ (SimpleGraph.generalizedPetersenGraph n 3).rnaNumber ∧
      (SimpleGraph.generalizedPetersenGraph n 3).rnaNumber ≤ n := by
  have hrem : remainingGPParams n 3 := ⟨hn, le_rfl, by omega⟩
  refine ⟨?_, four_le_rnaNumber_of_remainingGPParams hrem,
    rnaNumber_le_of_remainingGPParams hrem⟩
  let H := SimpleGraph.generalizedPetersenGraph n 3
  let e : ZMod n ⊕ ZMod n ≃ Fin (2 * n) :=
    ((ZMod.finEquiv n).symm.toEquiv.sumCongr (ZMod.finEquiv n).symm.toEquiv).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let G : SimpleGraph (Fin (2 * n)) := H.map e.toEmbedding
  let _ := Classical.decRel G.Adj
  have φ : H ≃g G := SimpleGraph.Iso.map e H
  refine mem_oddRegularRnaSet_iff.mpr ⟨⟨1, rfl⟩, le_rfl, G, ?_, ?_, ?_⟩
  · exact φ.connected_iff.mp (SimpleGraph.connected_generalizedPetersenGraph (by omega))
  · have hH_reg :=
      SimpleGraph.isRegularOfDegree_generalizedPetersenGraph (n := n) (k := 3)
        (by omega) (by omega) (by omega)
    intro v
    have hdeg_eq : G.degree v = H.degree (φ.symm v) := by
      conv_lhs => rw [← φ.apply_symm_apply v]
      exact φ.degree_eq (φ.symm v)
    rw [hdeg_eq]
    convert hH_reg (φ.symm v)
  · exact φ.rnaNumber_eq.symm

/-- For every `n ≥ 7`, `4 ≤ maxOddRegularRna 3 (2 * n)`. -/
theorem four_le_maxOddRegularRna_three {n : ℕ} (hn : 7 ≤ n) :
    4 ≤ maxOddRegularRna 3 (2 * n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hmem, h4, -⟩ := gp_three_rna_mem_oddRegularRnaSet hn
  exact h4.trans (le_maxOddRegularRna_of_mem hmem)

end OpenProblems

end Papers.arxiv_2110_03264
