module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nastaran Haghparast, Morteza Hasanvand,
   Yumiko Ohno, "The existence of uniform hypergraphs for which interpolation property of
   complete coloring fails", arXiv:2103.02034, https://arxiv.org/abs/2103.02034. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CompleteColoring
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases

/-!
# Stronger Interpolation Failure for a 12-Vertex 3-Uniform Hypergraph

This module formalizes Section 3.3 and the accompanying Section 1 stronger interpolation failure
theorem from Haghparast, Hasanvand, and Ohno (`arXiv:2103.02034`). It constructs the explicit
`12`-vertex, `20`-hyperedge `3`-uniform hypergraph `stronger12Hypergraph` (whose Levi incidence
graph is depicted in Figures `12-stronger-c3.pdf` and `12-stronger-c6.pdf`), verifies that its
strong chromatic number is `3` and its achromatic number is `6` (so `ψ(H) ≥ 2 * χ(H)`), rules out
complete `4`-colorings and `5`-colorings by classifying all pairwise independent sets of size at
least `3` into the three mod-`3` residue vertex covers `X_0, X_1, X_2`, and concludes that
complete coloring interpolation fails across the entire open interval `(χ(H), ψ(H))`.

All theorems in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.02034».stronger12Hypergraph`: explicit `12`-vertex, `20`-hyperedge
  `3`-uniform hypergraph on `Fin 12`.
- `Papers.«arxiv-2103.02034».stronger12Coloring3`,
  `Papers.«arxiv-2103.02034».stronger12Coloring6`: explicit complete `3`-coloring and `6`-coloring
  of `stronger12Hypergraph`.
- `Papers.«arxiv-2103.02034».stronger12Hypergraph_isUniform`,
  `Papers.«arxiv-2103.02034».stronger12Hypergraph_order`,
  `Papers.«arxiv-2103.02034».stronger12Hypergraph_size`,
  `Papers.«arxiv-2103.02034».stronger12Hypergraph_strongChromaticNumber`,
  `Papers.«arxiv-2103.02034».stronger12Hypergraph_achromaticNumber`: basic parameters and
  chromatic/achromatic numbers (`χ = 3`, `ψ = 6`).
- `Papers.«arxiv-2103.02034».stronger12_not_hasCompleteColoring_four`,
  `Papers.«arxiv-2103.02034».stronger12_not_hasCompleteColoring_five`,
  `Papers.«arxiv-2103.02034».stronger12_not_hasCompleteInterpolation`: non-existence of complete
  `4`- and `5`-colorings and failure of complete coloring interpolation.
- `Papers.«arxiv-2103.02034».thm_stronger_PB`,
  `Papers.«arxiv-2103.02034».intro_stronger_interpolation_failure`: stronger interpolation-failure
  theorem (`ψ(H) ≥ 2 * χ(H)` with no complete `t`-coloring for any `χ(H) < t < ψ(H)`).

## Source correspondence

- `Manuscript.tex`, Section 1 (unlabelled theorem with
  `ψ(H) ≥ 2 χ(H)`): `intro_stronger_interpolation_failure`.
- `Manuscript.tex`, Section 3.3 (`\label{thm:stronger-PB}`),
  Figures `12-stronger-c3.pdf` and `12-stronger-c6.pdf`:
  `stronger12Hypergraph`, `stronger12Coloring3`, `stronger12Coloring6`,
  `stronger12Hypergraph_isUniform`, `stronger12Hypergraph_order`,
  `stronger12Hypergraph_size`, `stronger12Hypergraph_strongChromaticNumber`,
  `stronger12Hypergraph_achromaticNumber`, `stronger12_not_hasCompleteColoring_four`,
  `stronger12_not_hasCompleteColoring_five`, `stronger12_not_hasCompleteInterpolation`,
  `thm_stronger_PB`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_02034

open scoped Hypergraph

private def oddStride2Edge (j : Fin 6) : Finset (Fin 12) :=
  let v : Fin 12 := ⟨2 * j.val + 1, by omega⟩
  {v, v + 2, v + 4}

private def stronger12EdgeFinsets : Finset (Finset (Fin 12)) :=
  (Finset.univ.image fun i : Fin 12 ↦ ({i, i + 1, i + 2} : Finset (Fin 12))) ∪
    (Finset.univ.image oddStride2Edge) ∪
    {({0, 4, 8} : Finset (Fin 12)), ({2, 6, 10} : Finset (Fin 12))}

/-- The `12`-vertex, `20`-hyperedge `3`-uniform hypergraph from Section 3.3 of
`arXiv:2103.02034`, whose hyperedges are the `12` consecutive triples `{i, i + 1, i + 2}`, the `6`
odd-stride-`2` triples `{2*j + 1, 2*j + 3, 2*j + 5}` in `Fin 12`, together with `{0, 4, 8}` and
`{2, 6, 10}`. -/
def stronger12Hypergraph : Hypergraph (Fin 12) where
  vertexSet := Set.univ
  edgeSet := (fun s : Finset (Fin 12) ↦ (s : Set (Fin 12))) '' (stronger12EdgeFinsets : Set _)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- The vertex set of `stronger12Hypergraph` is `Set.univ`. -/
@[simp]
theorem stronger12Hypergraph_vertexSet : V(stronger12Hypergraph) = Set.univ := by rfl

/-- Characterization of the hyperedge set of `stronger12Hypergraph`. -/
theorem stronger12Hypergraph_edgeSet :
    E(stronger12Hypergraph) =
      {e : Set (Fin 12) | ∃ i : Fin 12, e = {i, i + 1, i + 2}} ∪
        {e : Set (Fin 12) | ∃ j : Fin 6,
          let v : Fin 12 := ⟨2 * j.val + 1, by omega⟩
          e = {v, v + 2, v + 4}} ∪
        {{0, 4, 8}, {2, 6, 10}} := by
  ext e
  simp only [stronger12Hypergraph, stronger12EdgeFinsets, Set.mem_image, Finset.mem_coe,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, (⟨i, rfl⟩ | ⟨j, rfl⟩) | (rfl | rfl), rfl⟩
    · left; left; exact ⟨i, by simp⟩
    · left; right; exact ⟨j, by simp [oddStride2Edge]⟩
    · right; left; simp
    · right; right; simp
  · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | (rfl | rfl))
    · refine ⟨{i, i + 1, i + 2}, Or.inl (Or.inl ⟨i, rfl⟩), ?_⟩
      simp
    · refine ⟨oddStride2Edge j, Or.inl (Or.inr ⟨j, rfl⟩), ?_⟩
      simp [oddStride2Edge]
    · refine ⟨{0, 4, 8}, Or.inr (Or.inl rfl), ?_⟩
      simp
    · refine ⟨{2, 6, 10}, Or.inr (Or.inr rfl), ?_⟩
      simp

private lemma mem_edgeSet_iff_mem_finsets {e : Set (Fin 12)} :
    e ∈ E(stronger12Hypergraph) ↔ ∃ s ∈ stronger12EdgeFinsets, (s : Set (Fin 12)) = e :=
  Iff.rfl

/-- Complete `3`-coloring of `stronger12Hypergraph`, assigning `i ↦ i.val % 3`. -/
def stronger12Coloring3 : Fin 12 → Fin 3 :=
  fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩

/-- Definitional unfolding of `stronger12Coloring3`. -/
lemma stronger12Coloring3_def :
    stronger12Coloring3 = fun i : Fin 12 ↦ (⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) := by
  rfl

/-- Pointwise evaluation of `stronger12Coloring3`. -/
@[simp]
theorem stronger12Coloring3_apply (i : Fin 12) :
    stronger12Coloring3 i = ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

/-- Complete `6`-coloring of `stronger12Hypergraph` (Figure `12-stronger-c6.pdf`, zero-indexed). -/
def stronger12Coloring6 : Fin 12 → Fin 6 :=
  ![0, 4, 5, 2, 3, 0, 1, 5, 4, 3, 2, 1]

/-- Definitional unfolding of `stronger12Coloring6`. -/
lemma stronger12Coloring6_def :
    stronger12Coloring6 = ![0, 4, 5, 2, 3, 0, 1, 5, 4, 3, 2, 1] := by rfl

/-- Pointwise evaluation of `stronger12Coloring6`. -/
@[simp]
theorem stronger12Coloring6_apply (i : Fin 12) :
    stronger12Coloring6 i = ![0, 4, 5, 2, 3, 0, 1, 5, 4, 3, 2, 1] i := by rfl

private def tripleToFinset (t : Fin 12 × Fin 12 × Fin 12) : Finset (Fin 12) :=
  {t.1, t.2.1, t.2.2}

private def stronger12TripleList : List (Fin 12 × Fin 12 × Fin 12) :=
  [ (0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6), (5, 6, 7),
    (6, 7, 8), (7, 8, 9), (8, 9, 10), (9, 10, 11), (10, 11, 0), (11, 0, 1),
    (1, 3, 5), (3, 5, 7), (5, 7, 9), (7, 9, 11), (9, 11, 1), (11, 1, 3),
    (0, 4, 8), (2, 6, 10) ]

private lemma stronger12TripleList_eq :
    stronger12TripleList =
      ((List.finRange 12).map (fun i : Fin 12 ↦ (i, i + 1, i + 2)) ++
        (List.finRange 6).map (fun j : Fin 6 ↦
          let v : Fin 12 := ⟨2 * j.val + 1, by omega⟩
          (v, v + 2, v + 4))) ++
        [(0, 4, 8), (2, 6, 10)] := by
  decide

private lemma stronger12EdgeFinsets_eq_toFinset :
    stronger12EdgeFinsets = (stronger12TripleList.map tripleToFinset).toFinset := by
  ext s
  rw [stronger12TripleList_eq]
  simp only [stronger12EdgeFinsets, List.mem_toFinset, List.mem_map, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_finRange, true_and, Finset.mem_union,
    Finset.mem_image, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, tripleToFinset,
    oddStride2Edge]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | (rfl | rfl))
    · exact ⟨(i, i + 1, i + 2), Or.inl (Or.inl ⟨i, rfl⟩), rfl⟩
    · let v : Fin 12 := ⟨2 * j.val + 1, by omega⟩
      exact ⟨(v, v + 2, v + 4), Or.inl (Or.inr ⟨j, rfl⟩), rfl⟩
    · exact ⟨(0, 4, 8), Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨(2, 6, 10), Or.inr (Or.inr rfl), rfl⟩
  · rintro ⟨t, ((⟨i, rfl⟩ | ⟨j, rfl⟩) | (rfl | rfl)), rfl⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private lemma mem_edgeSet_iff_mem_tripleList {e : Set (Fin 12)} :
    e ∈ E(stronger12Hypergraph) ↔
      ∃ t ∈ stronger12TripleList, (tripleToFinset t : Set (Fin 12)) = e := by
  rw [mem_edgeSet_iff_mem_finsets, stronger12EdgeFinsets_eq_toFinset]
  constructor
  · rintro ⟨s, hs, hse⟩
    rw [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact ⟨t, ht, hse⟩
  · rintro ⟨t, ht, hte⟩
    exact ⟨tripleToFinset t, List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩), hte⟩

private lemma triple_coe_mem_edgeSet {t : Fin 12 × Fin 12 × Fin 12}
    (ht : t ∈ stronger12TripleList) :
    (tripleToFinset t : Set (Fin 12)) ∈ E(stronger12Hypergraph) :=
  mem_edgeSet_iff_mem_tripleList.mpr ⟨t, ht, rfl⟩

private lemma stronger12TripleList_distinct :
    ∀ t ∈ stronger12TripleList, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  intro t ht
  rw [stronger12TripleList_eq] at ht
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | (rfl | rfl))
  · have h1 : (i + 1).val = (i.val + 1) % 12 := by rw [Fin.val_add]; rfl
    have h2 : (i + 2).val = (i.val + 2) % 12 := by rw [Fin.val_add]; rfl
    have hi : i.val < 12 := i.isLt
    dsimp only
    exact ⟨fun h ↦ by have := congrArg Fin.val h; omega,
      fun h ↦ by have := congrArg Fin.val h; omega,
      fun h ↦ by have := congrArg Fin.val h; omega⟩
  · set v : Fin 12 := ⟨2 * j.val + 1, by omega⟩
    have hv : v.val = 2 * j.val + 1 := rfl
    have h2 : (v + 2).val = (v.val + 2) % 12 := by rw [Fin.val_add]; rfl
    have h4 : (v + 4).val = (v.val + 4) % 12 := by rw [Fin.val_add]; rfl
    rw [hv] at h2 h4
    have hj : j.val < 6 := j.isLt
    dsimp only
    exact ⟨fun h ↦ by have := congrArg Fin.val h; omega,
      fun h ↦ by have := congrArg Fin.val h; omega,
      fun h ↦ by have := congrArg Fin.val h; omega⟩
  · decide
  · decide

private lemma tripleToFinset_card_three {t : Fin 12 × Fin 12 × Fin 12}
    (ht : t ∈ stronger12TripleList) : (tripleToFinset t).card = 3 := by
  obtain ⟨h12, h13, h23⟩ := stronger12TripleList_distinct t ht
  simp only [tripleToFinset]
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

private def setMask {α : Type*} (f : α → ℕ) (s : Finset α) : ℕ :=
  s.sum fun x ↦ 2 ^ f x

private def tripleMask (a b c : ℕ) : ℕ :=
  2 ^ a + 2 ^ b + 2 ^ c

private lemma setMask_triple {α : Type*} [DecidableEq α] (f : α → ℕ) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    setMask f {a, b, c} = tripleMask (f a) (f b) (f c) := by
  simp only [setMask, tripleMask]
  have h1 : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  have h2 : b ∉ ({c} : Finset α) := by simp [hbc]
  simp only [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  omega

private lemma stronger12TripleList_mask_nodup :
    (stronger12TripleList.map fun t ↦ tripleMask t.1.val t.2.1.val t.2.2.val).Nodup := by
  dsimp only [stronger12TripleList, List.map]
  repeat (rw [List.nodup_cons]; refine ⟨by decide, ?_⟩)
  exact List.nodup_nil

private lemma stronger12TripleList_map_nodup :
    (stronger12TripleList.map tripleToFinset).Nodup := by
  have hkey :
      stronger12TripleList.map (fun t ↦ setMask Fin.val (tripleToFinset t)) =
        stronger12TripleList.map fun t ↦ tripleMask t.1.val t.2.1.val t.2.2.val := by
    refine List.map_congr_left fun t ht ↦ ?_
    obtain ⟨h12, h13, h23⟩ := stronger12TripleList_distinct t ht
    exact setMask_triple Fin.val h12 h13 h23
  have hnodup : (stronger12TripleList.map (fun t ↦ setMask Fin.val (tripleToFinset t))).Nodup :=
    hkey ▸ stronger12TripleList_mask_nodup
  have hcomp :
      (stronger12TripleList.map fun t ↦ setMask Fin.val (tripleToFinset t)) =
        (stronger12TripleList.map tripleToFinset).map (setMask Fin.val) := by
    rw [List.map_map]
    rfl
  rw [hcomp] at hnodup
  exact List.Nodup.of_map (setMask Fin.val) hnodup

/-- `stronger12Hypergraph` is `3`-uniform. -/
theorem stronger12Hypergraph_isUniform : stronger12Hypergraph.IsUniform 3 := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := mem_edgeSet_iff_mem_tripleList.mp he
  exact ⟨(tripleToFinset t).finite_toSet,
    (Set.ncard_coe_finset _).trans (tripleToFinset_card_three ht)⟩

/-- `stronger12Hypergraph` has order `12`. -/
theorem stronger12Hypergraph_order : stronger12Hypergraph.order = 12 := by
  rw [Hypergraph.order_def, stronger12Hypergraph_vertexSet, Set.ncard_univ, Nat.card_fin]

/-- `stronger12Hypergraph` has `20` hyperedges. -/
theorem stronger12Hypergraph_size : stronger12Hypergraph.size = 20 := by
  rw [Hypergraph.size_def]
  change ((fun s : Finset (Fin 12) ↦ (s : Set (Fin 12))) ''
    (stronger12EdgeFinsets : Set (Finset (Fin 12)))).ncard = 20
  rw [Finset.coe_injective.injOn.ncard_image, Set.ncard_coe_finset,
    stronger12EdgeFinsets_eq_toFinset, List.toFinset_card_of_nodup stronger12TripleList_map_nodup,
    List.length_map]
  rfl

private lemma stronger12Coloring3_rainbow_and_hits :
    ∀ t ∈ stronger12TripleList,
      (t.1.val % 3 ≠ t.2.1.val % 3 ∧ t.1.val % 3 ≠ t.2.2.val % 3 ∧
        t.2.1.val % 3 ≠ t.2.2.val % 3) ∧
      ∀ k : Fin 3, t.1.val % 3 = k.val ∨ t.2.1.val % 3 = k.val ∨ t.2.2.val % 3 = k.val := by
  intro t ht
  rw [stronger12TripleList_eq] at ht
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | (rfl | rfl))
  · have h1 : (i + 1).val = (i.val + 1) % 12 := by rw [Fin.val_add]; rfl
    have h2 : (i + 2).val = (i.val + 2) % 12 := by rw [Fin.val_add]; rfl
    have hi : i.val < 12 := i.isLt
    dsimp only
    refine ⟨⟨by omega, by omega, by omega⟩, fun k ↦ ?_⟩
    have hk : k.val < 3 := k.isLt
    omega
  · fin_cases j <;> exact ⟨by decide, fun k ↦ by fin_cases k <;> decide⟩
  · refine ⟨by decide, fun k ↦ ?_⟩
    fin_cases k <;> decide
  · refine ⟨by decide, fun k ↦ ?_⟩
    fin_cases k <;> decide

/-- `stronger12Coloring3` is a complete `3`-coloring of `stronger12Hypergraph`. -/
theorem stronger12Coloring3_isCompleteColoring :
    stronger12Hypergraph.IsCompleteColoring 3 3 stronger12Coloring3 := by
  refine Hypergraph.isCompleteColoring_of_surjective_fin stronger12Hypergraph_vertexSet ?_ ?_ ?_
  · intro a
    refine ⟨⟨a.val, by omega⟩, ?_⟩
    ext
    simp [Nat.mod_eq_of_lt a.isLt]
  · intro e he u hu v hv heq
    obtain ⟨t, ht, rfl⟩ := mem_edgeSet_iff_mem_tripleList.mp he
    obtain ⟨⟨h12, h13, h23⟩, _⟩ := stronger12Coloring3_rainbow_and_hits t ht
    simp only [tripleToFinset, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    have hval : u.val % 3 = v.val % 3 := by
      have := congrArg Fin.val heq
      simpa [stronger12Coloring3] using this
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · rfl
    · exact (h12 hval).elim
    · exact (h13 hval).elim
    · exact (h12 hval.symm).elim
    · rfl
    · exact (h23 hval).elim
    · exact (h13 hval.symm).elim
    · exact (h23 hval.symm).elim
    · rfl
  · intro s _
    have ht0 : ((0 : Fin 12), (1 : Fin 12), (2 : Fin 12)) ∈ stronger12TripleList := by decide
    refine ⟨(tripleToFinset (0, 1, 2) : Set (Fin 12)), triple_coe_mem_edgeSet ht0, ?_⟩
    intro c _
    fin_cases c
    · exact ⟨0, by simp [tripleToFinset], by rw [stronger12Coloring3_apply]; decide⟩
    · exact ⟨1, by simp [tripleToFinset], by rw [stronger12Coloring3_apply]; decide⟩
    · exact ⟨2, by simp [tripleToFinset], by rw [stronger12Coloring3_apply]; decide⟩

/-- `stronger12Hypergraph` has strong chromatic number `3`. -/
theorem stronger12Hypergraph_strongChromaticNumber :
    stronger12Hypergraph.strongChromaticNumber = 3 := by
  refine le_antisymm stronger12Coloring3_isCompleteColoring.strongChromaticNumber_le ?_
  have ht : ((0 : Fin 12), (4 : Fin 12), (8 : Fin 12)) ∈ stronger12TripleList := by decide
  have hne : E(stronger12Hypergraph).Nonempty :=
    ⟨(tripleToFinset (0, 4, 8) : Set (Fin 12)), triple_coe_mem_edgeSet ht⟩
  exact stronger12Hypergraph_isUniform.le_strongChromaticNumber Set.finite_univ hne

private def color6Aux : Fin 12 → Fin 6
  | 0 => 0
  | 1 => 4
  | 2 => 5
  | 3 => 2
  | 4 => 3
  | 5 => 0
  | 6 => 1
  | 7 => 5
  | 8 => 4
  | 9 => 3
  | 10 => 2
  | 11 => 1

private lemma stronger12Coloring6_eq_aux (i : Fin 12) :
    stronger12Coloring6 i = color6Aux i := by
  rw [stronger12Coloring6_apply]
  fin_cases i <;> rfl

private lemma color6Aux_surj : Function.Surjective color6Aux := by
  decide

private lemma color6Aux_rainbow_triple :
    ∀ t ∈ stronger12TripleList,
      color6Aux t.1 ≠ color6Aux t.2.1 ∧
      color6Aux t.1 ≠ color6Aux t.2.2 ∧
      color6Aux t.2.1 ≠ color6Aux t.2.2 := by
  intro t ht
  rw [stronger12TripleList_eq] at ht
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | (rfl | rfl))
  · fin_cases i <;> decide
  · fin_cases j <;> decide
  · decide
  · decide

private def image6 (t : Fin 12 × Fin 12 × Fin 12) : Finset (Fin 6) :=
  {color6Aux t.1, color6Aux t.2.1, color6Aux t.2.2}

private lemma color6Aux_mask_nodup :
    (stronger12TripleList.map fun t ↦
      tripleMask (color6Aux t.1).val (color6Aux t.2.1).val (color6Aux t.2.2).val).Nodup := by
  dsimp only [stronger12TripleList, List.map]
  repeat (rw [List.nodup_cons]; refine ⟨by decide, ?_⟩)
  exact List.nodup_nil

private lemma image6_nodup : (stronger12TripleList.map image6).Nodup := by
  have hkey :
      stronger12TripleList.map (fun t ↦ setMask Fin.val (image6 t)) =
        stronger12TripleList.map fun t ↦
          tripleMask (color6Aux t.1).val (color6Aux t.2.1).val (color6Aux t.2.2).val := by
    refine List.map_congr_left fun t ht ↦ ?_
    obtain ⟨h12, h13, h23⟩ := color6Aux_rainbow_triple t ht
    exact setMask_triple Fin.val h12 h13 h23
  have hnodup : (stronger12TripleList.map (fun t ↦ setMask Fin.val (image6 t))).Nodup :=
    hkey ▸ color6Aux_mask_nodup
  have hcomp :
      (stronger12TripleList.map fun t ↦ setMask Fin.val (image6 t)) =
        (stronger12TripleList.map image6).map (setMask Fin.val) := by
    rw [List.map_map]
    rfl
  rw [hcomp] at hnodup
  exact List.Nodup.of_map (setMask Fin.val) hnodup

private lemma image6_toFinset_eq :
    (stronger12TripleList.map image6).toFinset = (Finset.univ : Finset (Fin 6)).powersetCard 3 := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro s hs
    rw [List.mem_toFinset, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    obtain ⟨h12, h13, h23⟩ := color6Aux_rainbow_triple t ht
    simp only [image6]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  · rw [List.toFinset_card_of_nodup image6_nodup, List.length_map,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide

/-- `stronger12Coloring6` is a complete `6`-coloring of `stronger12Hypergraph`. -/
theorem stronger12Coloring6_isCompleteColoring :
    stronger12Hypergraph.IsCompleteColoring 3 6 stronger12Coloring6 := by
  have hsurj : Function.Surjective stronger12Coloring6 := by
    intro a
    obtain ⟨v, hv⟩ := color6Aux_surj a
    exact ⟨v, (stronger12Coloring6_eq_aux v).trans hv⟩
  refine Hypergraph.isCompleteColoring_of_surjective_fin stronger12Hypergraph_vertexSet
    hsurj ?_ ?_
  · intro e he u hu v hv heq
    obtain ⟨t, ht, rfl⟩ := mem_edgeSet_iff_mem_tripleList.mp he
    obtain ⟨h12, h13, h23⟩ := color6Aux_rainbow_triple t ht
    rw [stronger12Coloring6_eq_aux u, stronger12Coloring6_eq_aux v] at heq
    simp only [tripleToFinset, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · rfl
    · exact (h12 heq).elim
    · exact (h13 heq).elim
    · exact (h12 heq.symm).elim
    · rfl
    · exact (h23 heq).elim
    · exact (h13 heq.symm).elim
    · exact (h23 heq.symm).elim
    · rfl
  · intro s hs
    have hsmem : s ∈ (stronger12TripleList.map image6).toFinset := by
      rw [image6_toFinset_eq, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ s, hs⟩
    rw [List.mem_toFinset, List.mem_map] at hsmem
    obtain ⟨t, ht, rfl⟩ := hsmem
    refine ⟨(tripleToFinset t : Set (Fin 12)), triple_coe_mem_edgeSet ht, ?_⟩
    intro c hc
    simp only [image6, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨t.1, by simp [tripleToFinset], stronger12Coloring6_eq_aux t.1⟩
    · exact ⟨t.2.1, by simp [tripleToFinset], stronger12Coloring6_eq_aux t.2.1⟩
    · exact ⟨t.2.2, by simp [tripleToFinset], stronger12Coloring6_eq_aux t.2.2⟩

/-- `stronger12Hypergraph` has achromatic number `6`. -/
theorem stronger12Hypergraph_achromaticNumber :
    stronger12Hypergraph.achromaticNumber 3 = 6 := by
  refine le_antisymm ?_
    (Hypergraph.le_achromaticNumber Set.finite_univ
      (Hypergraph.hasCompleteColoring_of_isCompleteColoring stronger12Coloring6_isCompleteColoring))
  have hE : E(stronger12Hypergraph).Finite := Set.toFinite _
  have hlt : stronger12Hypergraph.size < (6 + 1).choose 3 := by
    rw [stronger12Hypergraph_size]
    decide
  exact stronger12Hypergraph_isUniform.achromaticNumber_le_of_size_lt_choose hE hlt

private def residueClass (i : Fin 3) : Set (Fin 12) :=
  {v : Fin 12 | v.val % 3 = i.val}

private def residueFinset (i : Fin 3) : Finset (Fin 12) :=
  Finset.univ.filter fun v : Fin 12 ↦ v.val % 3 = i.val

private lemma residueFinset_coe (i : Fin 3) :
    (residueFinset i : Set (Fin 12)) = residueClass i := by
  ext v
  simp [residueFinset, residueClass]

private lemma residueFinset_card : ∀ i : Fin 3, (residueFinset i).card = 4 := by
  decide

private lemma residueClass_ncard (i : Fin 3) : (residueClass i).ncard = 4 := by
  rw [← residueFinset_coe i, Set.ncard_coe_finset, residueFinset_card i]

private lemma residueClass_isVertexCover (i : Fin 3) :
    stronger12Hypergraph.IsVertexCover (residueClass i) := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := mem_edgeSet_iff_mem_tripleList.mp he
  rcases (stronger12Coloring3_rainbow_and_hits t ht).2 i with h | h | h
  · exact ⟨t.1, by simp [tripleToFinset], h⟩
  · exact ⟨t.2.1, by simp [tripleToFinset], h⟩
  · exact ⟨t.2.2, by simp [tripleToFinset], h⟩

private lemma consec_triple_mem {i : Fin 12} :
    (i, i + 1, i + 2) ∈ stronger12TripleList := by
  rw [stronger12TripleList_eq]
  simp

private lemma oddStride2_triple_mem {v : Fin 12} (hv : v.val % 2 = 1) :
    (v, v + 2, v + 4) ∈ stronger12TripleList := by
  rw [stronger12TripleList_eq]
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
  left; right
  refine ⟨⟨v.val / 2, by omega⟩, ?_⟩
  have heq : (⟨2 * (v.val / 2) + 1, by omega⟩ : Fin 12) = v := Fin.ext (by dsimp only; omega)
  simp [heq]

private lemma exists_triple_of_sub_eq_four {u v : Fin 12} (h4 : (v - u).val = 4) :
    ∃ t ∈ stronger12TripleList,
      (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) ∧
      (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) := by
  have hsub : (v - u).val = (12 - u.val + v.val) % 12 := by rw [Fin.sub_def]
  rw [hsub] at h4
  have hv_eq : v = u + 4 := Fin.ext (by rw [Fin.val_add]; omega)
  subst hv_eq
  by_cases hodd : u.val % 2 = 1
  · exact ⟨(u, u + 2, u + 4), oddStride2_triple_mem hodd, Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · have hu4 : u.val % 4 = 0 ∨ u.val % 4 = 2 := by omega
    rcases hu4 with h0 | h2
    · refine ⟨((0 : Fin 12), (4 : Fin 12), (8 : Fin 12)), by decide, ?_, ?_⟩
      · fin_cases u <;> simp_all
      · fin_cases u <;> simp_all
    · refine ⟨((2 : Fin 12), (6 : Fin 12), (10 : Fin 12)), by decide, ?_, ?_⟩
      · fin_cases u <;> simp_all
      · fin_cases u <;> simp_all

private lemma exists_triple_of_sub_mem {u v : Fin 12}
    (hmem : (v - u).val ∈ ({1, 2, 4, 8, 10, 11} : Finset ℕ)) :
    ∃ t ∈ stronger12TripleList,
      (u = t.1 ∨ u = t.2.1 ∨ u = t.2.2) ∧
      (v = t.1 ∨ v = t.2.1 ∨ v = t.2.2) := by
  have hvu : (v - u).val = (12 - u.val + v.val) % 12 := by rw [Fin.sub_def]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2 | h4 | h8 | h10 | h11
  · rw [hvu] at h1
    have hv : v = u + 1 := Fin.ext (by rw [Fin.val_add]; omega)
    exact ⟨(u, u + 1, u + 2), consec_triple_mem, Or.inl rfl, Or.inr (Or.inl hv)⟩
  · rw [hvu] at h2
    have hv : v = u + 2 := Fin.ext (by rw [Fin.val_add]; omega)
    exact ⟨(u, u + 1, u + 2), consec_triple_mem, Or.inl rfl, Or.inr (Or.inr hv)⟩
  · exact exists_triple_of_sub_eq_four h4
  · rw [hvu] at h8
    have h4' : (u - v).val = 4 := by
      rw [Fin.sub_def]
      dsimp only
      omega
    obtain ⟨t, ht, hv, hu⟩ := exists_triple_of_sub_eq_four h4'
    exact ⟨t, ht, hu, hv⟩
  · rw [hvu] at h10
    have hu : u = v + 2 := Fin.ext (by rw [Fin.val_add]; omega)
    exact ⟨(v, v + 1, v + 2), consec_triple_mem, Or.inr (Or.inr hu), Or.inl rfl⟩
  · rw [hvu] at h11
    have hu : u = v + 1 := Fin.ext (by rw [Fin.val_add]; omega)
    exact ⟨(v, v + 1, v + 2), consec_triple_mem, Or.inr (Or.inl hu), Or.inl rfl⟩

private lemma notMem_sub_of_isPairwiseIndepSet {S : Set (Fin 12)}
    (hS : stronger12Hypergraph.IsPairwiseIndepSet S) {u v : Fin 12}
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    (v - u).val ∉ ({1, 2, 4, 8, 10, 11} : Finset ℕ) := by
  intro hmem
  obtain ⟨t, ht, hut, hvt⟩ := exists_triple_of_sub_mem hmem
  have hu' : u ∈ (tripleToFinset t : Set (Fin 12)) := by
    simp only [tripleToFinset, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact hut
  have hv' : v ∈ (tripleToFinset t : Set (Fin 12)) := by
    simp only [tripleToFinset, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    exact hvt
  exact hne (hS.2 (tripleToFinset t : Set (Fin 12)) (triple_coe_mem_edgeSet ht)
    ⟨hu', hu⟩ ⟨hv', hv⟩)

private lemma isPairwiseIndepSet_same_mod_three {S : Set (Fin 12)}
    (hS : stronger12Hypergraph.IsPairwiseIndepSet S) (h3 : 3 ≤ S.ncard)
    {u v : Fin 12} (hu : u ∈ S) (hv : v ∈ S) : u.val % 3 = v.val % 3 := by
  by_contra hmod
  have huv_ne : u ≠ v := fun h ↦ hmod (congrArg (fun x : Fin 12 ↦ x.val % 3) h)
  have h1 := notMem_sub_of_isPairwiseIndepSet hS hu hv huv_ne
  have h2 := notMem_sub_of_isPairwiseIndepSet hS hv hu huv_ne.symm
  have hsub1 : (v - u).val = (12 - u.val + v.val) % 12 := by rw [Fin.sub_def]
  have hsub2 : (u - v).val = (12 - v.val + u.val) % 12 := by rw [Fin.sub_def]
  have hnz : (v - u).val ≠ 0 := fun h0 ↦ huv_ne.symm (sub_eq_zero.mp (Fin.ext h0))
  have h57 : (v - u).val = 5 ∨ (v - u).val = 7 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
    omega
  have exists_five : ∃ a b : Fin 12, a ∈ S ∧ b ∈ S ∧ (b - a).val = 5 := by
    rcases h57 with h5 | h7
    · exact ⟨u, v, hu, hv, h5⟩
    · refine ⟨v, u, hv, hu, ?_⟩
      omega
  obtain ⟨a, b, ha, hb, hba⟩ := exists_five
  have hab_ne : a ≠ b := by
    intro h
    subst h
    simp at hba
  have hex_w : ∃ w ∈ S, w ≠ a ∧ w ≠ b := by
    by_contra hno
    push Not at hno
    have hsub : S ⊆ {a, b} := fun w hw ↦ by
      by_cases hwa : w = a
      · exact Or.inl hwa
      · exact Or.inr (hno w hw hwa)
    have hle : S.ncard ≤ ({a, b} : Set (Fin 12)).ncard := Set.ncard_le_ncard hsub
    rw [Set.ncard_pair hab_ne] at hle
    omega
  obtain ⟨w, hw, hwa, hwb⟩ := hex_w
  have hwa_not := notMem_sub_of_isPairwiseIndepSet hS ha hw hwa.symm
  have hwb_not := notMem_sub_of_isPairwiseIndepSet hS hb hw hwb.symm
  have hwa_ne5 : (w - a).val ≠ 5 := by
    intro h5
    have heq : w - a = b - a := Fin.ext (h5.trans hba.symm)
    exact hwb (sub_left_inj.mp heq)
  have hwa_val : (w - a).val = (12 - a.val + w.val) % 12 := by rw [Fin.sub_def]
  have hwb_val : (w - b).val = (12 - b.val + w.val) % 12 := by rw [Fin.sub_def]
  have hba_val : (b - a).val = (12 - a.val + b.val) % 12 := by rw [Fin.sub_def]
  have hwa_nz : (w - a).val ≠ 0 := by
    intro h0
    exact hwa (sub_eq_zero.mp (Fin.ext h0))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwa_not hwb_not
  omega

private lemma isPairwiseIndepSet_subset_residueClass {S : Set (Fin 12)}
    (hS : stronger12Hypergraph.IsPairwiseIndepSet S) (h3 : 3 ≤ S.ncard) :
    ∃ i : Fin 3, S ⊆ residueClass i := by
  have hne : S.Nonempty := (Set.ncard_pos (Set.toFinite S)).mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hne
  refine ⟨⟨u₀.val % 3, Nat.mod_lt _ (by decide)⟩, fun v hv ↦ ?_⟩
  exact (isPairwiseIndepSet_same_mod_three hS h3 hu₀ hv).symm

private lemma isPairwiseIndepSet_eq_residueClass_of_four_le {S : Set (Fin 12)}
    (hS : stronger12Hypergraph.IsPairwiseIndepSet S) (h4 : 4 ≤ S.ncard) :
    ∃ i : Fin 3, S = residueClass i := by
  obtain ⟨i, hsub⟩ := isPairwiseIndepSet_subset_residueClass hS (by omega)
  refine ⟨i, Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)⟩
  rw [residueClass_ncard i]
  exact h4

private lemma not_hasCompleteColoring_of_fiber_four_le {t : ℕ} {c : Fin 12 → Fin t}
    (hc : stronger12Hypergraph.IsCompleteColoring 3 t c) (ht4 : 4 ≤ t)
    (a : Fin t) (h4 : 4 ≤ (V(stronger12Hypergraph) ∩ c ⁻¹' {a}).ncard) : False := by
  have hind := hc.2.1.isPairwiseIndepSet_preimage a
  obtain ⟨i, hi⟩ := isPairwiseIndepSet_eq_residueClass_of_four_le hind h4
  have hsub : c '' residueClass i ⊆ {a} := by
    rintro y ⟨v, hv, rfl⟩
    rw [← hi] at hv
    exact hv.2
  have henc : (c '' residueClass i).encard ≤ (1 : ℕ∞) :=
    (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton a)
  exact hc.not_isVertexCover_of_encard_image_add_le stronger12Hypergraph_isUniform
    (residueClass_isVertexCover i) henc (by omega)

private lemma sum_fiber_ncard {t : ℕ} (c : Fin 12 → Fin t) :
    ∑ a : Fin t, (V(stronger12Hypergraph) ∩ c ⁻¹' {a}).ncard = 12 := by
  have hfib : ∀ a : Fin t,
      (V(stronger12Hypergraph) ∩ c ⁻¹' {a}).ncard =
        (Finset.univ.filter fun v : Fin 12 ↦ c v = a).card := by
    intro a
    have heq : V(stronger12Hypergraph) ∩ c ⁻¹' {a} =
        ((Finset.univ.filter fun v : Fin 12 ↦ c v = a) : Finset (Fin 12)) := by
      ext v
      simp
    rw [heq, Set.ncard_coe_finset]
  simp_rw [hfib]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
    (fun v _ ↦ Finset.mem_univ (c v))
  simpa using hsum.symm

/-- `stronger12Hypergraph` admits no complete `4`-coloring. -/
theorem stronger12_not_hasCompleteColoring_four :
    ¬ stronger12Hypergraph.HasCompleteColoring 3 4 := by
  intro hcol
  rw [Hypergraph.hasCompleteColoring_iff_fin (by decide)] at hcol
  obtain ⟨c, hc⟩ := hcol
  let F : Fin 4 → Set (Fin 12) := fun a ↦ V(stronger12Hypergraph) ∩ c ⁻¹' {a}
  by_cases hbig : ∃ a : Fin 4, 4 ≤ (F a).ncard
  · obtain ⟨a, ha⟩ := hbig
    exact not_hasCompleteColoring_of_fiber_four_le hc (by decide) a ha
  · push Not at hbig
    have hle3 : ∀ a : Fin 4, (F a).ncard ≤ 3 := fun a ↦ by have := hbig a; omega
    have hsum : ∑ a : Fin 4, (F a).ncard = 12 := sum_fiber_ncard c
    have heq3 : ∀ a : Fin 4, (F a).ncard = 3 := by
      intro a
      by_contra hne
      have ha2 : (F a).ncard ≤ 2 := by have := hle3 a; omega
      have hrest : ∑ b ∈ Finset.univ.erase a, (F b).ncard ≤ 3 * 3 := by
        have := Finset.sum_le_sum (s := Finset.univ.erase a) fun b _ ↦ hle3 b
        simpa using this
      have hsplit : ∑ b : Fin 4, (F b).ncard =
          (F a).ncard + ∑ b ∈ Finset.univ.erase a, (F b).ncard :=
        (Finset.add_sum_erase Finset.univ (fun b ↦ (F b).ncard) (Finset.mem_univ a)).symm
      omega
    have hclass : ∀ a : Fin 4, ∃ i : Fin 3, F a ⊆ residueClass i := fun a ↦
      isPairwiseIndepSet_subset_residueClass (hc.2.1.isPairwiseIndepSet_preimage a)
        (by rw [heq3 a])
    choose f hf using hclass
    have hlt : Fintype.card (Fin 3) < Fintype.card (Fin 4) := by decide
    obtain ⟨a₁, a₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
    have hdisj : Disjoint (F a₁) (F a₂) :=
      Set.disjoint_left.mpr fun _ hv1 hv2 ↦ hne (hv1.2.symm.trans hv2.2)
    have hunion_sub : F a₁ ∪ F a₂ ⊆ residueClass (f a₁) :=
      Set.union_subset (hf a₁) (hfeq ▸ hf a₂)
    have hunion_ncard : (F a₁ ∪ F a₂).ncard = 6 := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), heq3 a₁, heq3 a₂]
    have hle4 : (F a₁ ∪ F a₂).ncard ≤ (residueClass (f a₁)).ncard :=
      Set.ncard_le_ncard hunion_sub (Set.toFinite _)
    rw [hunion_ncard, residueClass_ncard] at hle4
    omega

/-- `stronger12Hypergraph` admits no complete `5`-coloring. -/
theorem stronger12_not_hasCompleteColoring_five :
    ¬ stronger12Hypergraph.HasCompleteColoring 3 5 := by
  intro hcol
  rw [Hypergraph.hasCompleteColoring_iff_fin (by decide)] at hcol
  obtain ⟨c, hc⟩ := hcol
  let F : Fin 5 → Set (Fin 12) := fun a ↦ V(stronger12Hypergraph) ∩ c ⁻¹' {a}
  have hle3 : ∀ a : Fin 5, (F a).ncard ≤ 3 := by
    intro a
    by_contra hgt
    dsimp only [F] at hgt
    exact not_hasCompleteColoring_of_fiber_four_le hc (by decide) a (by omega)
  have hex3 : ∃ a : Fin 5, 3 ≤ (F a).ncard := by
    by_contra hno
    push Not at hno
    have hle2 : ∀ a : Fin 5, (F a).ncard ≤ 2 := fun a ↦ by have := hno a; omega
    have hsum10 : ∑ a : Fin 5, (F a).ncard ≤ ∑ _a : Fin 5, 2 :=
      Finset.sum_le_sum fun a _ ↦ hle2 a
    rw [sum_fiber_ncard c] at hsum10
    simp at hsum10
  obtain ⟨a, ha3⟩ := hex3
  have ha_eq3 : (F a).ncard = 3 := le_antisymm (hle3 a) ha3
  obtain ⟨i, hsub⟩ := isPairwiseIndepSet_subset_residueClass
    (hc.2.1.isPairwiseIndepSet_preimage a) ha3
  have hdiff_ncard : (residueClass i \ F a).ncard = 1 := by
    rw [Set.ncard_sdiff hsub (Set.toFinite _), residueClass_ncard i, ha_eq3]
  obtain ⟨v₀, hv₀⟩ := Set.ncard_eq_one.mp hdiff_ncard
  have hcov_sub : residueClass i ⊆ insert v₀ (F a) := by
    intro v hv
    by_cases hvin : v ∈ F a
    · exact Or.inr hvin
    · have hmem : v ∈ residueClass i \ F a := ⟨hv, hvin⟩
      rw [hv₀, Set.mem_singleton_iff] at hmem
      exact Or.inl hmem
  have himg_sub : c '' residueClass i ⊆ ({c v₀, a} : Set (Fin 5)) := by
    rintro y ⟨v, hv, rfl⟩
    rcases hcov_sub hv with rfl | hvin
    · exact Or.inl rfl
    · exact Or.inr hvin.2
  have henc : (c '' residueClass i).encard ≤ (2 : ℕ∞) := by
    refine (Set.encard_le_encard himg_sub).trans ?_
    exact (Set.encard_insert_le _ _).trans_eq (by rw [Set.encard_singleton]; rfl)
  exact hc.not_isVertexCover_of_encard_image_add_le stronger12Hypergraph_isUniform
    (residueClass_isVertexCover i) henc (by decide)

/-- `stronger12Hypergraph` does not satisfy the complete coloring interpolation property at rank
`3`. -/
theorem stronger12_not_hasCompleteInterpolation :
    ¬ stronger12Hypergraph.HasCompleteInterpolation 3 := by
  intro hinterp
  have h3 := Hypergraph.hasCompleteColoring_of_isCompleteColoring
    stronger12Coloring3_isCompleteColoring
  have h4 := hinterp 3 4 h3 stronger12Hypergraph_strongChromaticNumber.le (by decide)
    (by rw [stronger12Hypergraph_achromaticNumber]; decide)
  exact stronger12_not_hasCompleteColoring_four h4

/-- Section 3.3 (`\label{thm:stronger-PB}`) of `arXiv:2103.02034`: there exists a `3`-uniform
hypergraph `H` admitting both a complete `χ(H)`-coloring and a complete `ψ(H)`-coloring with
`ψ(H) ≥ 2 * χ(H)`, yet admitting no complete `t`-coloring for any `t` with `χ(H) < t < ψ(H)`. -/
theorem thm_stronger_PB :
    ∃ (V : Type) (H : Hypergraph V),
      H.IsUniform 3 ∧
      H.HasCompleteColoring 3 H.strongChromaticNumber ∧
      H.HasCompleteColoring 3 (H.achromaticNumber 3) ∧
      2 * H.strongChromaticNumber ≤ H.achromaticNumber 3 ∧
      ∀ t : ℕ, H.strongChromaticNumber < t → t < H.achromaticNumber 3 →
        ¬ H.HasCompleteColoring 3 t := by
  refine ⟨Fin 12, stronger12Hypergraph, stronger12Hypergraph_isUniform, ?_, ?_, ?_, ?_⟩
  · rw [stronger12Hypergraph_strongChromaticNumber]
    exact Hypergraph.hasCompleteColoring_of_isCompleteColoring
      stronger12Coloring3_isCompleteColoring
  · rw [stronger12Hypergraph_achromaticNumber]
    exact Hypergraph.hasCompleteColoring_of_isCompleteColoring
      stronger12Coloring6_isCompleteColoring
  · rw [stronger12Hypergraph_strongChromaticNumber, stronger12Hypergraph_achromaticNumber]
  · intro t ht1 ht2
    rw [stronger12Hypergraph_strongChromaticNumber] at ht1
    rw [stronger12Hypergraph_achromaticNumber] at ht2
    have h45 : t = 4 ∨ t = 5 := by omega
    rcases h45 with rfl | rfl
    · exact stronger12_not_hasCompleteColoring_four
    · exact stronger12_not_hasCompleteColoring_five

/-- Section 1 unlabelled stronger interpolation-failure theorem of `arXiv:2103.02034`: there
exists a `3`-uniform hypergraph `H` with complete `χ(H)`- and `ψ(H)`-colorings, `ψ(H) ≥ 2 * χ(H)`,
and no complete `t`-coloring for any `χ(H) < t < ψ(H)`. -/
theorem intro_stronger_interpolation_failure :
    ∃ (V : Type) (H : Hypergraph V),
      H.IsUniform 3 ∧
      H.HasCompleteColoring 3 H.strongChromaticNumber ∧
      H.HasCompleteColoring 3 (H.achromaticNumber 3) ∧
      2 * H.strongChromaticNumber ≤ H.achromaticNumber 3 ∧
      ∀ t : ℕ, H.strongChromaticNumber < t → t < H.achromaticNumber 3 →
        ¬ H.HasCompleteColoring 3 t :=
  thm_stronger_PB

end Papers.arxiv_2103_02034
