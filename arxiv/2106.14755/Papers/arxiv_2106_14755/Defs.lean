module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Brown, "Counting Divisions of a
   $2\times n$ Rectangular Grid", arXiv:2106.14755, https://arxiv.org/abs/2106.14755. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Order.Partition.Finpartition

/-!
# Definitions and Base Cases for Divisions of a $2 \times n$ Rectangular Grid

This module sets up the foundational definitions for counting divisions of a $2 \times n$
rectangular grid into $k$ connected pieces, stated directly on the canonical rectangular grid graph
`Combinatorics.Grid.rectGridGraph 2 n` and `Finpartition` of `Finset.univ : Finset (Fin 2 × Fin n)`.

## Main declarations
- `Papers.arxiv_2106_14755.squareEquiv`: column-major labeling equivalence
  `Fin 2 × Fin n ≃ Fin (2 * n)` sending $(r, c)$ to $2c + r$, together with the exact adjacency
  characterization `rectGridGraph_adj_squareEquiv_symm_iff`.
- `Papers.arxiv_2106_14755.IsPiece`, `Papers.arxiv_2106_14755.IsDivision`,
  `Papers.arxiv_2106_14755.divisions`, `Papers.arxiv_2106_14755.divisionCount`: connected
  pieces, connected divisions $\mathcal{D}_k(n)$, and their cardinality $d_k(n)$.
- `Papers.arxiv_2106_14755.rightTop`, `Papers.arxiv_2106_14755.rightBot`,
  `Papers.arxiv_2106_14755.IsSeparated`, `Papers.arxiv_2106_14755.IsTogether`,
  `Papers.arxiv_2106_14755.sepDivisions`, `Papers.arxiv_2106_14755.togetherDivisions`,
  `Papers.arxiv_2106_14755.sepDivisionCount`, `Papers.arxiv_2106_14755.togetherDivisionCount`:
  the partition $\mathcal{D}_k(n) = \mathcal{S}_k(n) \sqcup \mathcal{T}_k(n)$ according to
  whether the two rightmost squares lie in different pieces or the same piece.
- `Papers.arxiv_2106_14755.IsCut`, `Papers.arxiv_2106_14755.cutSet`: grid edges separating
  distinct pieces of a division.
- Base cases (`divisionCount_zero`, `divisionCount_one`, `sepDivisionCount_one`,
  `divisionCount_two_mul`, `divisionCount_eq_zero_of_gt`, `divisionCount_two_one`,
  `sepDivisionCount_two_one`), the Figure 2 witness `exampleDivision`, and counterexamples to the
  prose adjacency and piece descriptions.

## Source correspondence
- `main.tex` (`arXiv:2106.14755`): introductory definitions
  (lines 42–54), Figure 1 (``), Figure 2 (``),
  and Section 1 partition $\mathcal{D}_k(n) = \mathcal{S}_k(n) \sqcup \mathcal{T}_k(n)$
  (lines 70 and 112).

## Formalization Notes
- `main.tex:42` characterizes adjacency for $i < j$ as "$i + 1 = j$ or $i + 2 = j$", omitting the
  condition that $i$ is even when $i + 1 = j$; see `not_adj_squareEquiv_one_two` and
  `rectGridGraph_adj_squareEquiv_symm_iff`.
- `main.tex:51` describes a piece as a subset in which every square has an adjacent square in the
  same subset, which excludes singletons and permits disconnected subsets; see
  `singleton_piece_counterexample` and `disconnected_noIsolated_counterexample`.
-/

public section

namespace Papers.arxiv_2106_14755

open Combinatorics.Grid

section Labeling

/-- Column-major labeling `Fin 2 × Fin n ≃ Fin (2 * n)` of the $2 \times n$ board, ordering
top row then bottom row within each column from left to right: $(r, c) \mapsto 2c + r$. -/
def squareEquiv (n : ℕ) : Fin 2 × Fin n ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.2.1 + p.1.1, by omega⟩
  invFun i := (⟨i.1 % 2, by omega⟩, ⟨i.1 / 2, by omega⟩)
  left_inv p := by
    ext
    · change (2 * p.2.1 + p.1.1) % 2 = p.1.1
      omega
    · change (2 * p.2.1 + p.1.1) / 2 = p.2.1
      omega
  right_inv i := by
    ext
    change 2 * (i.1 / 2) + i.1 % 2 = i.1
    omega

/-- Definitional unfolding of the forward map of `squareEquiv`. -/
lemma squareEquiv_def (n : ℕ) (p : Fin 2 × Fin n) :
    squareEquiv n p = ⟨2 * p.2.1 + p.1.1, by omega⟩ := by rfl

/-- Value of the forward map of `squareEquiv`. -/
@[simp] lemma squareEquiv_apply_val (n : ℕ) (p : Fin 2 × Fin n) :
    (squareEquiv n p : ℕ) = 2 * p.2.1 + p.1.1 := by rfl

/-- Row coordinate of the inverse map of `squareEquiv`. -/
@[simp] lemma squareEquiv_symm_apply_fst_val (n : ℕ) (i : Fin (2 * n)) :
    (((squareEquiv n).symm i).1 : ℕ) = i.1 % 2 := by rfl

/-- Column coordinate of the inverse map of `squareEquiv`. -/
@[simp] lemma squareEquiv_symm_apply_snd_val (n : ℕ) (i : Fin (2 * n)) :
    (((squareEquiv n).symm i).2 : ℕ) = i.1 / 2 := by rfl

/-- Exact adjacency characterization under the column-major labeling `squareEquiv`: for $i < j$,
squares $x_i$ and $x_j$ share an edge in `rectGridGraph 2 n` if and only if either $i + 1 = j$
with $i$ even (same column) or $i + 2 = j$ (adjacent columns in the same row). -/
theorem rectGridGraph_adj_squareEquiv_symm_iff {n : ℕ} {i j : Fin (2 * n)} (hij : i < j) :
    (rectGridGraph 2 n).Adj ((squareEquiv n).symm i) ((squareEquiv n).symm j) ↔
      (i.1 + 1 = j.1 ∧ Even i.1) ∨ i.1 + 2 = j.1 := by
  rw [rectGridGraph_adj_iff]
  simp only [Fin.ext_iff, squareEquiv_symm_apply_fst_val, squareEquiv_symm_apply_snd_val,
    Nat.even_iff]
  have hlt : i.1 < j.1 := hij
  omega

/-- On the $2 \times 2$ board, squares $x_1 = (1, 0)$ and $x_2 = (0, 1)$ satisfy $1 + 1 = 2$
yet are diagonally opposite and not adjacent in `rectGridGraph 2 2`. -/
theorem not_adj_squareEquiv_one_two :
    ¬ (rectGridGraph 2 2).Adj
        ((squareEquiv 2).symm ⟨1, by omega⟩) ((squareEquiv 2).symm ⟨2, by omega⟩) := by
  rw [rectGridGraph_adj_squareEquiv_symm_iff (by decide)]
  decide

end Labeling

section PiecesAndDivisions

/-- A piece of the $2 \times n$ board is a subset of squares whose induced subgraph in
`Combinatorics.Grid.rectGridGraph 2 n` is connected (and in particular nonempty). -/
def IsPiece (n : ℕ) (P : Finset (Fin 2 × Fin n)) : Prop :=
  ((rectGridGraph 2 n).induce (P : Set (Fin 2 × Fin n))).Connected

/-- Definitional characterization of `IsPiece`. -/
lemma isPiece_iff {n : ℕ} {P : Finset (Fin 2 × Fin n)} :
    IsPiece n P ↔ ((rectGridGraph 2 n).induce (P : Set (Fin 2 × Fin n))).Connected :=
  Iff.rfl

/-- Every piece is nonempty. -/
lemma IsPiece.nonempty {n : ℕ} {P : Finset (Fin 2 × Fin n)} (hP : IsPiece n P) :
    P.Nonempty := by
  rcases SimpleGraph.Connected.nonempty hP with ⟨⟨u, hu⟩⟩
  exact ⟨u, hu⟩

/-- The empty set is not a piece. -/
@[simp] lemma not_isPiece_empty (n : ℕ) : ¬ IsPiece n ∅ := fun h ↦ by
  simpa using h.nonempty

/-- Every singleton square forms a valid piece. -/
@[simp] lemma isPiece_singleton {n : ℕ} (u : Fin 2 × Fin n) : IsPiece n {u} := by
  rw [isPiece_iff]
  have : Nonempty (({u} : Finset (Fin 2 × Fin n)) : Set (Fin 2 × Fin n)) := ⟨⟨u, by simp⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hx : x.1 = u := by simpa using x.2
  have hy : y.1 = u := by simpa using y.2
  have hxy : x = y := Subtype.ext (hx.trans hy.symm)
  subst hxy
  exact SimpleGraph.Reachable.refl _

/-- Two distinct squares form a piece if and only if they are adjacent in `rectGridGraph 2 n`. -/
lemma isPiece_pair_iff {n : ℕ} {u v : Fin 2 × Fin n} (huv : u ≠ v) :
    IsPiece n {u, v} ↔ (rectGridGraph 2 n).Adj u v := by
  constructor
  · intro h
    have hreach := (isPiece_iff.mp h).preconnected
      ⟨u, by simp⟩ ⟨v, by simp⟩
    rcases hreach with ⟨w⟩
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ y _ hadj _ =>
      have hy : y.1 = u ∨ y.1 = v := by
        simpa [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using y.2
      rcases hy with hyu | hyv
      · simp [hyu] at hadj
      · simpa [hyv] using hadj
  · intro hadj
    rw [isPiece_iff]
    have : Nonempty (({u, v} : Finset (Fin 2 × Fin n)) : Set (Fin 2 × Fin n)) := ⟨⟨u, by simp⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    have hx : x.1 = u ∨ x.1 = v := by
      simpa [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using x.2
    have hy : y.1 = u ∨ y.1 = v := by
      simpa [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using y.2
    rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
    · have : x = y := Subtype.ext (hxu.trans hyu.symm)
      subst this; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by simpa [hxu, hyv] using hadj)
    · exact SimpleGraph.Adj.reachable (by simpa [hxv, hyu] using hadj.symm)
    · have : x = y := Subtype.ext (hxv.trans hyv.symm)
      subst this; exact SimpleGraph.Reachable.refl _

/-- For $n \ge 1$, the entire $2 \times n$ board forms a single connected piece. -/
lemma isPiece_univ {n : ℕ} (hn : 1 ≤ n) : IsPiece n (Finset.univ : Finset (Fin 2 × Fin n)) := by
  rw [isPiece_iff]
  have hpre : (rectGridGraph 2 n).Preconnected := preconnected_rectGridGraph 2 n
  have : Nonempty ((Finset.univ : Finset (Fin 2 × Fin n)) : Set (Fin 2 × Fin n)) :=
    ⟨⟨(0, ⟨0, by omega⟩), by simp⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  rcases hpre x.1 y.1 with ⟨w⟩
  let φ : rectGridGraph 2 n →g
      (rectGridGraph 2 n).induce ((Finset.univ : Finset (Fin 2 × Fin n)) : Set (Fin 2 × Fin n)) :=
    { toFun := fun u ↦ ⟨u, by simp⟩
      map_rel' := fun h ↦ h }
  exact ⟨(w.map φ).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩

/-- A division of the $2 \times n$ board is a partition of all $2n$ squares into pieces. -/
def IsDivision (n : ℕ) (D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))) : Prop :=
  ∀ P ∈ D.parts, IsPiece n P

/-- Definitional characterization of `IsDivision`. -/
lemma isDivision_iff {n : ℕ} {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} :
    IsDivision n D ↔ ∀ P ∈ D.parts, IsPiece n P :=
  Iff.rfl

/-- Every part of a division is a piece. -/
lemma IsDivision.isPiece_of_mem {n : ℕ} {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))}
    (hD : IsDivision n D) {P : Finset (Fin 2 × Fin n)} (hP : P ∈ D.parts) :
    IsPiece n P :=
  hD P hP

/-- The part containing any square in a division is a piece. -/
lemma IsDivision.isPiece_part {n : ℕ} {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))}
    (hD : IsDivision n D) (u : Fin 2 × Fin n) :
    IsPiece n (D.part u) :=
  hD _ (D.part_mem.mpr (Finset.mem_univ u))

/-- For $n \ge 1$, the indiscrete $1$-part partition is a division. -/
lemma isDivision_indiscrete {n : ℕ} (hn : 1 ≤ n) :
    IsDivision n (Finpartition.indiscrete
      (a := (Finset.univ : Finset (Fin 2 × Fin n)))
      (Finset.univ_nonempty_iff.mpr ⟨(0, ⟨0, by omega⟩)⟩).ne_empty) := by
  intro P hP
  simp only [Finpartition.indiscrete_parts, Finset.mem_singleton] at hP
  subst hP
  exact isPiece_univ hn

/-- The discrete partition into $2n$ singleton squares is always a division. -/
lemma isDivision_bot (n : ℕ) :
    IsDivision n (⊥ : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))) := by
  intro P hP
  simp only [Finpartition.parts_bot, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and] at hP
  rcases hP with ⟨u, rfl⟩
  exact isPiece_singleton u

/-- The finite set $\mathcal{D}_k(n)$ of all divisions of the $2 \times n$ board into $k$
pieces. -/
noncomputable def divisions (k n : ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Fin 2 × Fin n))) := by
  classical
  exact Finset.univ.filter fun D ↦ IsDivision n D ∧ D.parts.card = k

/-- Membership characterization for `divisions`. -/
@[simp] lemma mem_divisions {k n : ℕ}
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} :
    D ∈ divisions k n ↔ IsDivision n D ∧ D.parts.card = k := by
  classical
  simp [divisions]

/-- The number $d_k(n) = |\mathcal{D}_k(n)|$ of divisions of the $2 \times n$ board into $k$
pieces. -/
noncomputable def divisionCount (k n : ℕ) : ℕ :=
  (divisions k n).card

/-- Definitional unfolding of `divisionCount`. -/
lemma divisionCount_def (k n : ℕ) : divisionCount k n = (divisions k n).card := by rfl

end PiecesAndDivisions

section RightmostSquares

/-- The top-right square $x_{2n-2} = (0, n-1)$ of a $2 \times n$ board ($n \ge 1$). -/
def rightTop {n : ℕ} (hn : 1 ≤ n) : Fin 2 × Fin n :=
  (0, ⟨n - 1, by omega⟩)

/-- The bottom-right square $x_{2n-1} = (1, n-1)$ of a $2 \times n$ board ($n \ge 1$). -/
def rightBot {n : ℕ} (hn : 1 ≤ n) : Fin 2 × Fin n :=
  (1, ⟨n - 1, by omega⟩)

/-- Row index of `rightTop`. -/
@[simp] lemma rightTop_fst {n : ℕ} (hn : 1 ≤ n) : (rightTop hn).1 = 0 := by rfl

/-- Column index of `rightTop`. -/
@[simp] lemma rightTop_snd_val {n : ℕ} (hn : 1 ≤ n) : ((rightTop hn).2 : ℕ) = n - 1 := by rfl

/-- Row index of `rightBot`. -/
@[simp] lemma rightBot_fst {n : ℕ} (hn : 1 ≤ n) : (rightBot hn).1 = 1 := by rfl

/-- Column index of `rightBot`. -/
@[simp] lemma rightBot_snd_val {n : ℕ} (hn : 1 ≤ n) : ((rightBot hn).2 : ℕ) = n - 1 := by rfl

/-- The two rightmost squares are distinct. -/
lemma rightTop_ne_rightBot {n : ℕ} (hn : 1 ≤ n) : rightTop hn ≠ rightBot hn := by
  intro h
  have := congrArg Prod.fst h
  simp at this

/-- The two rightmost squares are adjacent in `rectGridGraph 2 n`. -/
lemma rectGridGraph_adj_rightTop_rightBot {n : ℕ} (hn : 1 ≤ n) :
    (rectGridGraph 2 n).Adj (rightTop hn) (rightBot hn) := by
  rw [rectGridGraph_adj_iff]
  right
  refine ⟨Fin.ext ?_, Or.inl ?_⟩
  · simp
  · simp

/-- Under `squareEquiv`, `rightTop` has label $2n - 2$. -/
lemma squareEquiv_rightTop {n : ℕ} (hn : 1 ≤ n) :
    (squareEquiv n (rightTop hn) : ℕ) = 2 * n - 2 := by
  simp only [squareEquiv_apply_val, rightTop_snd_val, rightTop_fst, Fin.val_zero]
  omega

/-- Under `squareEquiv`, `rightBot` has label $2n - 1$. -/
lemma squareEquiv_rightBot {n : ℕ} (hn : 1 ≤ n) :
    (squareEquiv n (rightBot hn) : ℕ) = 2 * n - 1 := by
  simp only [squareEquiv_apply_val, rightBot_snd_val, rightBot_fst, Fin.val_one]
  omega

/-- A partition of a $2 \times n$ board ($n \ge 1$) is separated if the two rightmost squares
`rightTop` and `rightBot` lie in different parts. -/
def IsSeparated {n : ℕ} (D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))) : Prop :=
  ∃ hn : 1 ≤ n, D.part (rightTop hn) ≠ D.part (rightBot hn)

/-- A partition of a $2 \times n$ board ($n \ge 1$) keeps the rightmost squares together if
`rightTop` and `rightBot` lie in the same part. -/
def IsTogether {n : ℕ} (D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))) : Prop :=
  ∃ hn : 1 ≤ n, D.part (rightTop hn) = D.part (rightBot hn)

/-- Characterization of `IsSeparated` for $n \ge 1$. -/
lemma isSeparated_iff {n : ℕ} (hn : 1 ≤ n)
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} :
    IsSeparated D ↔ D.part (rightTop hn) ≠ D.part (rightBot hn) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn, h⟩⟩

/-- Characterization of `IsTogether` for $n \ge 1$. -/
lemma isTogether_iff {n : ℕ} (hn : 1 ≤ n)
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} :
    IsTogether D ↔ D.part (rightTop hn) = D.part (rightBot hn) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn, h⟩⟩

/-- A partition cannot be both separated and together. -/
lemma IsSeparated.not_isTogether {n : ℕ}
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))}
    (h : IsSeparated D) : ¬ IsTogether D := by
  rcases h with ⟨hn, hne⟩
  rintro ⟨_, heq⟩
  exact hne heq

/-- For $n \ge 1$, a partition is separated if and only if it is not together. -/
lemma isSeparated_iff_not_isTogether {n : ℕ} (hn : 1 ≤ n)
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} :
    IsSeparated D ↔ ¬ IsTogether D := by
  rw [isSeparated_iff hn, isTogether_iff hn]

/-- The set $\mathcal{S}_k(n)$ of divisions into $k$ pieces whose rightmost squares lie in
different pieces. -/
noncomputable def sepDivisions (k n : ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Fin 2 × Fin n))) := by
  classical
  exact (divisions k n).filter IsSeparated

/-- The set $\mathcal{T}_k(n)$ of divisions into $k$ pieces whose rightmost squares lie in the
same piece. -/
noncomputable def togetherDivisions (k n : ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Fin 2 × Fin n))) := by
  classical
  exact (divisions k n).filter IsTogether

/-- Membership characterization for `sepDivisions`. -/
@[simp] lemma mem_sepDivisions {k n : ℕ}
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} :
    D ∈ sepDivisions k n ↔ D ∈ divisions k n ∧ IsSeparated D := by
  classical
  simp [sepDivisions]

/-- Membership characterization for `togetherDivisions`. -/
@[simp] lemma mem_togetherDivisions {k n : ℕ}
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} :
    D ∈ togetherDivisions k n ↔ D ∈ divisions k n ∧ IsTogether D := by
  classical
  simp [togetherDivisions]

/-- The count $s_k(n) = |\mathcal{S}_k(n)|$. -/
noncomputable def sepDivisionCount (k n : ℕ) : ℕ :=
  (sepDivisions k n).card

/-- The count $t_k(n) = |\mathcal{T}_k(n)|$. -/
noncomputable def togetherDivisionCount (k n : ℕ) : ℕ :=
  (togetherDivisions k n).card

/-- Definitional unfolding of `sepDivisionCount`. -/
lemma sepDivisionCount_def (k n : ℕ) :
    sepDivisionCount k n = (sepDivisions k n).card := by rfl

/-- Definitional unfolding of `togetherDivisionCount`. -/
lemma togetherDivisionCount_def (k n : ℕ) :
    togetherDivisionCount k n = (togetherDivisions k n).card := by rfl

/-- $\mathcal{S}_k(n)$ and $\mathcal{T}_k(n)$ are disjoint. -/
lemma sepDivisions_disjoint_togetherDivisions (k n : ℕ) :
    Disjoint (sepDivisions k n) (togetherDivisions k n) := by
  rw [Finset.disjoint_left]
  intro D hS hT
  exact (mem_sepDivisions.mp hS).2.not_isTogether (mem_togetherDivisions.mp hT).2

/-- For $n \ge 1$, $\mathcal{D}_k(n) = \mathcal{S}_k(n) \cup \mathcal{T}_k(n)$. -/
lemma sepDivisions_union_togetherDivisions {k n : ℕ} (hn : 1 ≤ n) :
    sepDivisions k n ∪ togetherDivisions k n = divisions k n := by
  ext D
  simp only [Finset.mem_union, mem_sepDivisions, mem_togetherDivisions]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hT : IsTogether D
    · exact Or.inr ⟨h, hT⟩
    · exact Or.inl ⟨h, (isSeparated_iff_not_isTogether hn).mpr hT⟩

/-- For $n \ge 1$, $d_k(n) = s_k(n) + t_k(n)$. -/
theorem divisionCount_eq_sep_add_together {k n : ℕ} (hn : 1 ≤ n) :
    divisionCount k n = sepDivisionCount k n + togetherDivisionCount k n := by
  rw [divisionCount_def, sepDivisionCount_def, togetherDivisionCount_def,
    ← Finset.card_union_of_disjoint (sepDivisions_disjoint_togetherDivisions k n),
    sepDivisions_union_togetherDivisions hn]

end RightmostSquares

section Cuts

/-- An unordered pair of squares is a cut of a division $D$ if the two squares are adjacent in
`rectGridGraph 2 n` and lie in different parts of $D$. -/
def IsCut {n : ℕ} (D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n)))
    (e : Sym2 (Fin 2 × Fin n)) : Prop :=
  e ∈ (rectGridGraph 2 n).edgeSet ∧
    Sym2.lift ⟨fun u v ↦ D.part u ≠ D.part v, fun _ _ ↦ propext ne_comm⟩ e

/-- Characterization of `IsCut` on an explicit pair `s(u, v)`. -/
@[simp] lemma isCut_mk_iff {n : ℕ}
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} {u v : Fin 2 × Fin n} :
    IsCut D s(u, v) ↔ (rectGridGraph 2 n).Adj u v ∧ D.part u ≠ D.part v :=
  Iff.rfl

/-- The finite set of all cuts of a division $D$. -/
noncomputable def cutSet {n : ℕ} (D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))) :
    Finset (Sym2 (Fin 2 × Fin n)) := by
  classical
  exact Finset.univ.filter (IsCut D)

/-- Membership characterization for `cutSet`. -/
@[simp] lemma mem_cutSet {n : ℕ}
    {D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))} {e : Sym2 (Fin 2 × Fin n)} :
    e ∈ cutSet D ↔ IsCut D e := by
  classical
  simp [cutSet]

end Cuts

section BaseCases

/-- For $n \ge 1$, there is no division of the $2 \times n$ board into $0$ pieces: $d_0(n) = 0$. -/
theorem divisionCount_zero {n : ℕ} (hn : 1 ≤ n) : divisionCount 0 n = 0 := by
  rw [divisionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro D hD
  have hcard : D.parts.card = 0 := (mem_divisions.mp hD).2
  have hne : (Finset.univ : Finset (Fin 2 × Fin n)) ≠ ⊥ :=
    (Finset.univ_nonempty_iff.mpr ⟨(0, ⟨0, by omega⟩)⟩).ne_empty
  exact (D.parts_nonempty hne).ne_empty (Finset.card_eq_zero.mp hcard)

/-- For all $n$, $s_0(n) = 0$. -/
theorem sepDivisionCount_zero (n : ℕ) : sepDivisionCount 0 n = 0 := by
  rw [sepDivisionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro D hD
  rcases (mem_sepDivisions.mp hD).2 with ⟨hn, _⟩
  have h0 := divisionCount_zero hn
  rw [divisionCount_def, Finset.card_eq_zero] at h0
  exact Finset.notMem_empty D (h0 ▸ (mem_sepDivisions.mp hD).1)

/-- For all $n$, $t_0(n) = 0$. -/
theorem togetherDivisionCount_zero (n : ℕ) : togetherDivisionCount 0 n = 0 := by
  rw [togetherDivisionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro D hD
  rcases (mem_togetherDivisions.mp hD).2 with ⟨hn, _⟩
  have h0 := divisionCount_zero hn
  rw [divisionCount_def, Finset.card_eq_zero] at h0
  exact Finset.notMem_empty D (h0 ▸ (mem_togetherDivisions.mp hD).1)

/-- For $n \ge 1$, the unique $1$-piece division is the indiscrete partition, so $d_1(n) = 1$. -/
theorem divisionCount_one {n : ℕ} (hn : 1 ≤ n) : divisionCount 1 n = 1 := by
  have hne : (Finset.univ : Finset (Fin 2 × Fin n)) ≠ ⊥ :=
    (Finset.univ_nonempty_iff.mpr ⟨(0, ⟨0, by omega⟩)⟩).ne_empty
  have heq : divisions 1 n = {Finpartition.indiscrete hne} := by
    ext D
    simp only [mem_divisions, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hcard⟩
      rcases Finset.card_eq_one.mp hcard with ⟨P, hP⟩
      have hPun : P = Finset.univ := by
        have hsup := D.sup_parts
        rw [hP, Finset.sup_singleton, id_eq] at hsup
        exact hsup
      ext Q
      simp [hP, hPun]
    · rintro rfl
      exact ⟨isDivision_indiscrete hn, by simp⟩
  rw [divisionCount_def, heq, Finset.card_singleton]

/-- In any $1$-piece division all squares share the unique piece, so $s_1(n) = 0$. -/
theorem sepDivisionCount_one (n : ℕ) : sepDivisionCount 1 n = 0 := by
  rw [sepDivisionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro D hD
  rcases mem_sepDivisions.mp hD with ⟨hdiv, ⟨hn, hne⟩⟩
  have hcard : D.parts.card = 1 := (mem_divisions.mp hdiv).2
  rcases Finset.card_eq_one.mp hcard with ⟨P, hP⟩
  have h1 : D.part (rightTop hn) = P := by
    have := D.part_mem.mpr (Finset.mem_univ (rightTop hn))
    rwa [hP, Finset.mem_singleton] at this
  have h2 : D.part (rightBot hn) = P := by
    have := D.part_mem.mpr (Finset.mem_univ (rightBot hn))
    rwa [hP, Finset.mem_singleton] at this
  exact hne (h1.trans h2.symm)

/-- For $n \ge 1$, $t_1(n) = 1$. -/
theorem togetherDivisionCount_one {n : ℕ} (hn : 1 ≤ n) : togetherDivisionCount 1 n = 1 := by
  have h := divisionCount_eq_sep_add_together (k := 1) hn
  rw [divisionCount_one hn, sepDivisionCount_one n, zero_add] at h
  exact h.symm

/-- Every partition of the $2 \times n$ board has at most $2n$ parts. -/
lemma parts_card_le_two_mul {n : ℕ}
    (D : Finpartition (Finset.univ : Finset (Fin 2 × Fin n))) :
    D.parts.card ≤ 2 * n := by
  have hsum : ∑ P ∈ D.parts, P.card = (Finset.univ : Finset (Fin 2 × Fin n)).card := by
    have hbi := Finset.card_biUnion (s := D.parts) (t := id)
      (fun P hP Q hQ hne ↦ D.disjoint hP hQ hne)
    rw [D.biUnion_parts] at hbi
    exact hbi.symm
  have h1 : ∑ P ∈ D.parts, 1 ≤ ∑ P ∈ D.parts, P.card :=
    Finset.sum_le_sum fun P hP ↦ Finset.card_pos.mpr (D.nonempty_of_mem_parts hP)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, hsum, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin] at h1
  exact h1

/-- When $k > 2n$, no division into $k$ pieces exists: $d_k(n) = 0$. -/
theorem divisionCount_eq_zero_of_gt {k n : ℕ} (hk : 2 * n < k) : divisionCount k n = 0 := by
  rw [divisionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro D hD
  have hle := parts_card_le_two_mul D
  have hcard := (mem_divisions.mp hD).2
  omega

/-- When $k > 2n$, $s_k(n) = 0$. -/
theorem sepDivisionCount_eq_zero_of_gt {k n : ℕ} (hk : 2 * n < k) : sepDivisionCount k n = 0 := by
  rw [sepDivisionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro D hD
  have h0 := divisionCount_eq_zero_of_gt hk
  rw [divisionCount_def, Finset.card_eq_zero] at h0
  exact Finset.notMem_empty D (h0 ▸ (mem_sepDivisions.mp hD).1)

/-- When $k > 2n$, $t_k(n) = 0$. -/
theorem togetherDivisionCount_eq_zero_of_gt {k n : ℕ} (hk : 2 * n < k) :
    togetherDivisionCount k n = 0 := by
  rw [togetherDivisionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro D hD
  have h0 := divisionCount_eq_zero_of_gt hk
  rw [divisionCount_def, Finset.card_eq_zero] at h0
  exact Finset.notMem_empty D (h0 ▸ (mem_togetherDivisions.mp hD).1)

/-- The unique division of a $2 \times n$ board into $2n$ pieces is the discrete partition into
singletons, so $d_{2n}(n) = 1$. -/
theorem divisionCount_two_mul (n : ℕ) : divisionCount (2 * n) n = 1 := by
  have heq : divisions (2 * n) n = {⊥} := by
    ext D
    simp only [mem_divisions, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hcard⟩
      have hsum : ∑ P ∈ D.parts, P.card = 2 * n := by
        have hbi := Finset.card_biUnion (s := D.parts) (t := id)
          (fun P hP Q hQ hne ↦ D.disjoint hP hQ hne)
        rw [D.biUnion_parts] at hbi
        simpa using hbi.symm
      have hcard_one : ∀ P ∈ D.parts, P.card = 1 := by
        by_contra h
        push Not at h
        rcases h with ⟨Q, hQ, hQne⟩
        have hQgt : 2 ≤ Q.card := by
          have := Finset.card_pos.mpr (D.nonempty_of_mem_parts hQ)
          omega
        have hlt : ∑ P ∈ D.parts, 1 < ∑ P ∈ D.parts, P.card :=
          Finset.sum_lt_sum (fun P hP ↦ Finset.card_pos.mpr (D.nonempty_of_mem_parts hP))
            ⟨Q, hQ, by omega⟩
        simp only [Finset.sum_const, smul_eq_mul, mul_one, hcard, hsum] at hlt
        omega
      ext P
      simp only [Finpartition.parts_bot, Finset.mem_map, Finset.mem_univ,
        Function.Embedding.coeFn_mk, true_and]
      constructor
      · intro hP
        rcases Finset.card_eq_one.mp (hcard_one P hP) with ⟨u, rfl⟩
        exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩
        have hmem := D.part_mem.mpr (Finset.mem_univ u)
        rcases Finset.card_eq_one.mp (hcard_one _ hmem) with ⟨v, hv⟩
        have huv : u = v := by
          have hu : u ∈ D.part u := D.mem_part_self.mpr (Finset.mem_univ u)
          rwa [hv, Finset.mem_singleton] at hu
        rw [← huv] at hv
        rwa [← hv]
    · rintro rfl
      refine ⟨isDivision_bot n, ?_⟩
      simp [Finpartition.parts_bot]
  rw [divisionCount_def, heq, Finset.card_singleton]

/-- On the $2 \times 1$ board, $d_2(1) = 1$. -/
theorem divisionCount_two_one : divisionCount 2 1 = 1 :=
  divisionCount_two_mul 1

/-- On the $2 \times 1$ board, the unique $2$-piece division separates the two squares, so
$s_2(1) = 1$. -/
theorem sepDivisionCount_two_one : sepDivisionCount 2 1 = 1 := by
  let bot1 : Finpartition (Finset.univ : Finset (Fin 2 × Fin 1)) := ⊥
  have heq : sepDivisions 2 1 = {bot1} := by
    ext D
    simp only [mem_sepDivisions, mem_divisions, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdiv, hcard⟩, _⟩
      have h1 := divisionCount_two_one
      have hmem : D ∈ divisions 2 1 := mem_divisions.mpr ⟨hdiv, hcard⟩
      have hbot : bot1 ∈ divisions 2 1 := by
        rw [mem_divisions]
        exact ⟨isDivision_bot 1, by simp [bot1, Finpartition.parts_bot]⟩
      rw [divisionCount_def] at h1
      rcases Finset.card_eq_one.mp h1 with ⟨E, hE⟩
      rw [hE, Finset.mem_singleton] at hmem hbot
      exact hmem.trans hbot.symm
    · rintro rfl
      refine ⟨⟨isDivision_bot 1, by simp [bot1, Finpartition.parts_bot]⟩, ⟨le_rfl, ?_⟩⟩
      intro hpart
      have hmem : rightTop (le_rfl : 1 ≤ 1) ∈ bot1.part (rightBot (le_rfl : 1 ≤ 1)) := by
        rw [← hpart]
        exact bot1.mem_part_self.mpr (Finset.mem_univ _)
      have hbot_part : bot1.part (rightBot (le_rfl : 1 ≤ 1)) = {rightBot (le_rfl : 1 ≤ 1)} :=
        bot1.eq_of_mem_parts (bot1.part_mem.mpr (Finset.mem_univ _))
          (by simp [bot1, Finpartition.parts_bot])
          (bot1.mem_part_self.mpr (Finset.mem_univ _))
          (Finset.mem_singleton_self _)
      rw [hbot_part, Finset.mem_singleton] at hmem
      exact rightTop_ne_rightBot (le_rfl : 1 ≤ 1) hmem
  rw [sepDivisionCount_def, heq, Finset.card_singleton]

/-- On the $2 \times 1$ board, $t_2(1) = 0$. -/
theorem togetherDivisionCount_two_one : togetherDivisionCount 2 1 = 0 := by
  have h := divisionCount_eq_sep_add_together (k := 2) (n := 1) le_rfl
  rw [divisionCount_two_one, sepDivisionCount_two_one] at h
  omega

end BaseCases

section WitnessesAndProseCounterexamples

private def exampleP1 : Finset (Fin 2 × Fin 4) := {(0, 0), (1, 0)}
private def exampleP2 : Finset (Fin 2 × Fin 4) := {(0, 1), (1, 1), (1, 2)}
private def exampleP3 : Finset (Fin 2 × Fin 4) := {(0, 2), (0, 3), (1, 3)}

private lemma isPiece_exampleP1 : IsPiece 4 exampleP1 := by
  rw [exampleP1, isPiece_pair_iff (by decide)]
  decide

private lemma isPiece_exampleP2 : IsPiece 4 exampleP2 := by
  rw [isPiece_iff]
  have : Nonempty (exampleP2 : Set (Fin 2 × Fin 4)) := ⟨⟨(0, 1), by simp [exampleP2]⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have h01 : ((rectGridGraph 2 4).induce (exampleP2 : Set (Fin 2 × Fin 4))).Adj
      ⟨(0, 1), by simp [exampleP2]⟩ ⟨(1, 1), by simp [exampleP2]⟩ := by decide
  have h12 : ((rectGridGraph 2 4).induce (exampleP2 : Set (Fin 2 × Fin 4))).Adj
      ⟨(1, 1), by simp [exampleP2]⟩ ⟨(1, 2), by simp [exampleP2]⟩ := by decide
  have hto : ∀ z : (exampleP2 : Set (Fin 2 × Fin 4)),
      ((rectGridGraph 2 4).induce (exampleP2 : Set (Fin 2 × Fin 4))).Reachable
        ⟨(1, 1), by simp [exampleP2]⟩ z := by
    rintro ⟨z, hz⟩
    simp only [Finset.mem_coe, exampleP2, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h12.reachable
  exact (hto x).symm.trans (hto y)

private lemma isPiece_exampleP3 : IsPiece 4 exampleP3 := by
  rw [isPiece_iff]
  have : Nonempty (exampleP3 : Set (Fin 2 × Fin 4)) := ⟨⟨(0, 2), by simp [exampleP3]⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have h23 : ((rectGridGraph 2 4).induce (exampleP3 : Set (Fin 2 × Fin 4))).Adj
      ⟨(0, 2), by simp [exampleP3]⟩ ⟨(0, 3), by simp [exampleP3]⟩ := by decide
  have h33 : ((rectGridGraph 2 4).induce (exampleP3 : Set (Fin 2 × Fin 4))).Adj
      ⟨(0, 3), by simp [exampleP3]⟩ ⟨(1, 3), by simp [exampleP3]⟩ := by decide
  have hto : ∀ z : (exampleP3 : Set (Fin 2 × Fin 4)),
      ((rectGridGraph 2 4).induce (exampleP3 : Set (Fin 2 × Fin 4))).Reachable
        ⟨(0, 3), by simp [exampleP3]⟩ z := by
    rintro ⟨z, hz⟩
    simp only [Finset.mem_coe, exampleP3, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact h23.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h33.reachable
  exact (hto x).symm.trans (hto y)

/-- Concrete $3$-piece division $D = \{\{x_0, x_1\}, \{x_2, x_3, x_5\}, \{x_4, x_6, x_7\}\}$
of the $2 \times 4$ board. -/
def exampleDivision : Finpartition (Finset.univ : Finset (Fin 2 × Fin 4)) where
  parts := {exampleP1, exampleP2, exampleP3}
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | decide
  sup_parts := by decide
  bot_notMem := by decide

/-- `exampleDivision` belongs to $\mathcal{D}_3(4)$. -/
theorem exampleDivision_mem_divisions : exampleDivision ∈ divisions 3 4 := by
  rw [mem_divisions]
  refine ⟨?_, by decide⟩
  intro P hP
  change P ∈ ({exampleP1, exampleP2, exampleP3} : Finset (Finset (Fin 2 × Fin 4))) at hP
  simp only [Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl
  · exact isPiece_exampleP1
  · exact isPiece_exampleP2
  · exact isPiece_exampleP3

/-- `exampleDivision` places $x_6 = (0, 3)$ and $x_7 = (1, 3)$ in the same piece, so it
belongs to $\mathcal{T}_3(4)$. -/
theorem exampleDivision_mem_togetherDivisions : exampleDivision ∈ togetherDivisions 3 4 := by
  rw [mem_togetherDivisions]
  refine ⟨exampleDivision_mem_divisions, ⟨by omega, ?_⟩⟩
  have h3 : exampleP3 ∈ exampleDivision.parts := by simp [exampleDivision]
  have htop : exampleDivision.part (rightTop (by omega : 1 ≤ 4)) = exampleP3 :=
    exampleDivision.eq_of_mem_parts (exampleDivision.part_mem.mpr (Finset.mem_univ _)) h3
      (exampleDivision.mem_part_self.mpr (Finset.mem_univ _)) (by decide)
  have hbot : exampleDivision.part (rightBot (by omega : 1 ≤ 4)) = exampleP3 :=
    exampleDivision.eq_of_mem_parts (exampleDivision.part_mem.mpr (Finset.mem_univ _)) h3
      (exampleDivision.mem_part_self.mpr (Finset.mem_univ _)) (by decide)
  exact htop.trans hbot.symm

/-- A singleton subset $\{x_0\}$ on the $2 \times 1$ board is a valid piece even though it contains
no other square adjacent to $x_0$. -/
theorem singleton_piece_counterexample :
    IsPiece 1 ({(0, 0)} : Finset (Fin 2 × Fin 1)) ∧
      ¬ ∀ u ∈ ({(0, 0)} : Finset (Fin 2 × Fin 1)),
        ∃ v ∈ ({(0, 0)} : Finset (Fin 2 × Fin 1)), (rectGridGraph 2 1).Adj u v := by
  refine ⟨isPiece_singleton (0, 0), ?_⟩
  decide

/-- On the $2 \times 3$ board, the subset $\{x_0, x_1, x_4, x_5\}$ satisfies the local condition
that every square has an adjacent square in the subset, yet its induced subgraph is disconnected
and hence it is not a piece. -/
theorem disconnected_noIsolated_counterexample :
    let P : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (0, 2), (1, 2)}
    (∀ u ∈ P, ∃ v ∈ P, (rectGridGraph 2 3).Adj u v) ∧ ¬ IsPiece 3 P := by
  intro P
  refine ⟨by decide, fun hP ↦ ?_⟩
  rcases hP.preconnected ⟨(0, 0), by decide⟩ ⟨(0, 2), by decide⟩ with ⟨w⟩
  have hcol : ∀ {x y : (P : Set (Fin 2 × Fin 3))},
      ((rectGridGraph 2 3).induce (P : Set (Fin 2 × Fin 3))).Walk x y →
      x.1.2.1 = 0 → y.1.2.1 = 0 := by
    intro x y w'
    induction w' with
    | nil => exact id
    | @cons a b c hadj _ ih =>
      intro ha
      apply ih
      have hb : b.1 ∈ P := b.2
      have hdist : rectGridDist a.1 b.1 = 1 := hadj
      rw [rectGridDist_def] at hdist
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with hb | hb | hb | hb <;> rw [hb] at hdist ⊢ <;> dsimp at hdist ⊢ <;> omega
  have h02 := hcol w rfl
  simp at h02

end WitnessesAndProseCounterexamples

end Papers.arxiv_2106_14755
