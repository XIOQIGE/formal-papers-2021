module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Jianfeng Yao, Wangjun Yuan,
   "On spectral distribution of sample covariance matrices from large dimensional and large
   k-fold tensor products", arXiv:2112.05995, https://arxiv.org/abs/2112.05995, DOI:
   https://doi.org/10.1214/22-ejp825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

/-!
# Foundational Definitions for Large Tensor Sample Covariance Matrices

This module defines the combinatorial sequence classes, bipartite $\Delta$-graphs, five-way
$\Delta_1$--$\Delta_5$ graph classification, $k$-fold tensor-product sample covariance matrices,
single-factor and joint factor expectations, limiting spectral moment sequences, and the scaled
Marčenko--Pastur probability measure under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_05995.sSequences`, `Papers.arxiv_2112_05995.canonicalSeqs`:
  $s$-sequences $\mathcal{J}_{s,p}(m)$ and canonical $s$-sequences $\mathcal{C}_{s,p}$.
* `Papers.arxiv_2112_05995.InDelta1` -- `Papers.arxiv_2112_05995.InDelta5`,
  `Papers.arxiv_2112_05995.canonicalTreeSeqs`: the five $\Delta(p;\alpha)$-graph classes and
  $\mathcal{C}_{s,p}^{(1)}$.
* `Papers.arxiv_2112_05995.tensorVec`, `Papers.arxiv_2112_05995.tensorSampleMatrix`,
  `Papers.arxiv_2112_05995.randomTensorMatrix`: $k$-fold tensor vectors and Hermitian sample
  covariance matrices $M_{n,k,m}$.
* `Papers.arxiv_2112_05995.limitingSpectralMoment`,
  `Papers.arxiv_2112_05995.limitingSpectralMomentZero`,
  `Papers.arxiv_2112_05995.scaledMarchenkoPastur`: limiting moment formulas and the
  Marčenko--Pastur law in the trace-moment normalization.

## Source correspondence

* `LSD-1211.tex`, lines 71--75: `scaledBaseVec`, `tensorVec`,
  `tensorColumnMatrix`, `tensorSampleMatrix`, `randomTensorMatrix` (`arXiv:2112.05995`).
* `LSD-1211.tex`, lines 119--124, 143--145,
  196--198: `seqDeg`, `limitingSpectralMoment`,
  `limitingSpectralMomentZero`.
* `LSD-1211.tex`, lines 219--273:
  `sSequences`, `canonicalSeqs`, `gluedGraph`, `InDelta1`--`InDelta5`, `canonicalTreeSeqs`,
  `upCharSeq`, `downCharSeq`, `SatisfiesCharRestriction`.
* `LSD-1211.tex`, lines 335--338, 598--601, 659--666:
  `traceFactorExpectation`, `graphFactorExpectation`, `jointTraceFactorExpectation`,
  `jointGraphFactorExpectation`, `scaledMarchenkoPastur`.

## Formalization Notes

See `README.md#formalization-notes` for documented statement discrepancies in
`LSD-1211.tex` (`arXiv:2112.05995`).
-/

public section

noncomputable section

namespace Papers.arxiv_2112_05995

open MeasureTheory ProbabilityTheory Matrix BigOperators Finset
open scoped NNReal

/-! ### Combinatorial sequences and canonical restricted-growth representatives -/

/-- Number of distinct values appearing in a length-`p` sequence `α`. -/
def seqDistinctCount {p : ℕ} {β : Type*} [DecidableEq β] (α : Fin p → β) : ℕ :=
  (Finset.univ.image α).card

theorem seqDistinctCount_def {p : ℕ} {β : Type*} [DecidableEq β] (α : Fin p → β) :
    seqDistinctCount α = (Finset.univ.image α).card := by rfl

@[simp]
theorem seqDistinctCount_apply {p : ℕ} {β : Type*} [DecidableEq β] (α : Fin p → β) :
    seqDistinctCount α = (Finset.univ.image α).card := by rfl

/-- Multiplicity (frequency) of a vertex `t` in a length-`p` sequence `α`. -/
def seqDeg {p : ℕ} {β : Type*} [DecidableEq β] (α : Fin p → β) (t : β) : ℕ :=
  (Finset.univ.filter fun j : Fin p ↦ α j = t).card

theorem seqDeg_def {p : ℕ} {β : Type*} [DecidableEq β] (α : Fin p → β) (t : β) :
    seqDeg α t = (Finset.univ.filter fun j : Fin p ↦ α j = t).card := by rfl

/-- Set of all length-`p` sequences in `Fin m` having `s` distinct values. -/
def sSequences (s p m : ℕ) : Finset (Fin p → Fin m) :=
  Finset.univ.filter fun α : Fin p → Fin m ↦ seqDistinctCount α = s

theorem sSequences_def (s p m : ℕ) :
    sSequences s p m = Finset.univ.filter fun α : Fin p → Fin m ↦ seqDistinctCount α = s := by rfl

@[simp]
theorem mem_sSequences_iff {s p m : ℕ} {α : Fin p → Fin m} :
    α ∈ sSequences s p m ↔ (Finset.univ.image α).card = s := by
  simp [sSequences]

/-- Predicate characterizing canonical `s`-sequences of length `p` (restricted-growth strings
surjecting onto `Fin s`, starting at `0` when `0 < p`, and advancing by at most `1` above the
running prefix maximum). -/
def IsCanonicalSeq {s p : ℕ} (α : Fin p → Fin s) : Prop :=
  Function.Surjective α ∧
    (∀ h : 0 < p, (α ⟨0, h⟩).val = 0) ∧
    ∀ u : Fin p, 0 < u.val →
      (α u).val ≤ (Finset.univ.filter (· < u)).sup (fun j ↦ (α j).val) + 1

@[simp]
theorem isCanonicalSeq_iff {s p : ℕ} {α : Fin p → Fin s} :
    IsCanonicalSeq α ↔
      Function.Surjective α ∧
        (∀ h : 0 < p, (α ⟨0, h⟩).val = 0) ∧
        ∀ u : Fin p, 0 < u.val →
          (α u).val ≤ (Finset.univ.filter (· < u)).sup (fun j ↦ (α j).val) + 1 := by
  rfl

/-- Finite set of all canonical `s`-sequences of length `p`. -/
def canonicalSeqs (s p : ℕ) : Finset (Fin p → Fin s) :=
  let _ := Classical.decPred (@IsCanonicalSeq s p)
  Finset.univ.filter IsCanonicalSeq

@[simp]
theorem mem_canonicalSeqs_iff {s p : ℕ} {α : Fin p → Fin s} :
    α ∈ canonicalSeqs s p ↔
      Function.Surjective α ∧
        (∀ h : 0 < p, (α ⟨0, h⟩).val = 0) ∧
        ∀ u : Fin p, 0 < u.val →
          (α u).val ≤ (Finset.univ.filter (· < u)).sup (fun j ↦ (α j).val) + 1 := by
  classical
  simp [canonicalSeqs]

/-- Relabeling of a sequence `α : Fin p → Fin s` along an injection `φ : Fin s ↪ Fin m`. -/
def relabelSeq {s p m : ℕ} (φ : Fin s ↪ Fin m) (α : Fin p → Fin s) : Fin p → Fin m :=
  φ ∘ α

theorem relabelSeq_def {s p m : ℕ} (φ : Fin s ↪ Fin m) (α : Fin p → Fin s) :
    relabelSeq φ α = φ ∘ α := by rfl

@[simp]
theorem relabelSeq_apply {s p m : ℕ} (φ : Fin s ↪ Fin m) (α : Fin p → Fin s) (j : Fin p) :
    relabelSeq φ α j = φ (α j) := by rfl

/-- Two sequences have disjoint vertex sets if their images in `Finset` are disjoint. -/
def seqsDisjoint {p : ℕ} {β : Type*} [DecidableEq β] (α₁ α₂ : Fin p → β) : Prop :=
  Disjoint (Finset.univ.image α₁) (Finset.univ.image α₂)

@[simp]
theorem seqsDisjoint_iff {p : ℕ} {β : Type*} [DecidableEq β] {α₁ α₂ : Fin p → β} :
    seqsDisjoint α₁ α₂ ↔ Disjoint (Finset.univ.image α₁) (Finset.univ.image α₂) := by
  rfl

/-- Concatenation `(α, β)` of two length-`p` sequences into a length-`(2 * p)` sequence. -/
def concatSeq {p : ℕ} {β : Type*} (α₁ α₂ : Fin p → β) (u : Fin (2 * p)) : β :=
  if h : u.val < p then α₁ ⟨u.val, h⟩ else α₂ ⟨u.val - p, by omega⟩

theorem concatSeq_def {p : ℕ} {β : Type*} (α₁ α₂ : Fin p → β) :
    concatSeq α₁ α₂ = fun u : Fin (2 * p) ↦
      if h : u.val < p then α₁ ⟨u.val, h⟩ else α₂ ⟨u.val - p, by omega⟩ := by rfl

@[simp]
theorem concatSeq_left {p : ℕ} {β : Type*} (α₁ α₂ : Fin p → β) (j : Fin p) :
    concatSeq α₁ α₂ ⟨j.val, by omega⟩ = α₁ j := by
  simp [concatSeq, j.isLt]

@[simp]
theorem concatSeq_right {p : ℕ} {β : Type*} (α₁ α₂ : Fin p → β) (j : Fin p) :
    concatSeq α₁ α₂ ⟨p + j.val, by omega⟩ = α₂ j := by
  have hnot : ¬ (p + j.val < p) := by omega
  simp [concatSeq, hnot]

/-! ### Bipartite $\Delta$-graphs and the five categories $\Delta_1$--$\Delta_5$ -/

/-- Number of directed down edges from column vertex `a` to row vertex `b` in `g(w, α)`. -/
def downEdgeMult {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r)
    (a : Fin s) (b : Fin r) : ℕ :=
  (Finset.univ.filter fun u : Fin p ↦ α u = a ∧ w u = b).card

theorem downEdgeMult_def {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r)
    (a : Fin s) (b : Fin r) :
    downEdgeMult α w a b = (Finset.univ.filter fun u : Fin p ↦ α u = a ∧ w u = b).card := by rfl

/-- Number of directed up edges from row vertex `b` to column vertex `a` in `g(w, α)`, using
cyclic index convention `u + 1 = finRotate p u`. -/
def upEdgeMult {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r)
    (a : Fin s) (b : Fin r) : ℕ :=
  (Finset.univ.filter fun u : Fin p ↦ w u = b ∧ α (finRotate p u) = a).card

theorem upEdgeMult_def {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r)
    (a : Fin s) (b : Fin r) :
    upEdgeMult α w a b =
      (Finset.univ.filter fun u : Fin p ↦ w u = b ∧ α (finRotate p u) = a).card := by rfl

/-- Total undirected edge multiplicity between column vertex `a` and row vertex `b` in `g(w, α)`. -/
def edgeMult {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r)
    (a : Fin s) (b : Fin r) : ℕ :=
  downEdgeMult α w a b + upEdgeMult α w a b

@[simp]
theorem edgeMult_apply {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r)
    (a : Fin s) (b : Fin r) :
    edgeMult α w a b = downEdgeMult α w a b + upEdgeMult α w a b := by rfl

/-- Simple undirected bipartite graph on `Fin s ⊕ Fin r` obtained from `g(w, α)` by gluing all
coincident edges and forgetting orientation. -/
def gluedGraph {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) :
    SimpleGraph (Fin s ⊕ Fin r) where
  Adj x y :=
    match x, y with
    | Sum.inl a, Sum.inr b => 0 < edgeMult α w a b
    | Sum.inr b, Sum.inl a => 0 < edgeMult α w a b
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

@[simp]
theorem gluedGraph_adj_inl_inr {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r)
    (a : Fin s) (b : Fin r) :
    (gluedGraph α w).Adj (Sum.inl a) (Sum.inr b) ↔
      0 < downEdgeMult α w a b + upEdgeMult α w a b := by
  simp [gluedGraph]

@[simp]
theorem gluedGraph_adj_inr_inl {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r)
    (b : Fin r) (a : Fin s) :
    (gluedGraph α w).Adj (Sum.inr b) (Sum.inl a) ↔
      0 < downEdgeMult α w a b + upEdgeMult α w a b := by
  simp [gluedGraph]

@[simp]
theorem not_gluedGraph_adj_inl_inl {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r)
    (a₁ a₂ : Fin s) :
    ¬ (gluedGraph α w).Adj (Sum.inl a₁) (Sum.inl a₂) := by
  simp [gluedGraph]

@[simp]
theorem not_gluedGraph_adj_inr_inr {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r)
    (b₁ b₂ : Fin r) :
    ¬ (gluedGraph α w).Adj (Sum.inr b₁) (Sum.inr b₂) := by
  simp [gluedGraph]

/-- Category $\Delta_1$: each down edge coincides with one and only one up edge, and gluing
coincident edges yields a tree. -/
def InDelta1 {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) : Prop :=
  (∀ a b, downEdgeMult α w a b = upEdgeMult α w a b ∧ downEdgeMult α w a b ≤ 1) ∧
    (gluedGraph α w).IsTree

@[simp]
theorem inDelta1_iff {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r} :
    InDelta1 α w ↔
      (∀ a b, downEdgeMult α w a b = upEdgeMult α w a b ∧ downEdgeMult α w a b ≤ 1) ∧
        (gluedGraph α w).IsTree := by
  rfl

/-- Category $\Delta_2$: `g(w, α)` contains at least one single edge (total multiplicity `1`). -/
def InDelta2 {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) : Prop :=
  ∃ a b, edgeMult α w a b = 1

@[simp]
theorem inDelta2_iff {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r} :
    InDelta2 α w ↔ ∃ a b, downEdgeMult α w a b + upEdgeMult α w a b = 1 := by
  simp [InDelta2]

/-- Category $\Delta_3$: every vertex pair has `0` or `2` edges, and gluing coincident edges yields
a connected unicyclic graph on `r + s = p` vertices with `p` simple edges. -/
def InDelta3 {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) : Prop :=
  (∀ a b, edgeMult α w a b = 0 ∨ edgeMult α w a b = 2) ∧
    (gluedGraph α w).Connected ∧ ¬ (gluedGraph α w).IsAcyclic ∧ r + s = p

@[simp]
theorem inDelta3_iff {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r} :
    InDelta3 α w ↔
      (∀ a b, downEdgeMult α w a b + upEdgeMult α w a b = 0 ∨
          downEdgeMult α w a b + upEdgeMult α w a b = 2) ∧
        (gluedGraph α w).Connected ∧ ¬ (gluedGraph α w).IsAcyclic ∧ r + s = p := by
  simp [InDelta3]

/-- Category $\Delta_4$: exactly one vertex pair has two down edges and two up edges, all other
down edges coincide with one and only one up edge, and gluing coincident edges yields a tree. -/
def InDelta4 {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) : Prop :=
  (∃! ab : Fin s × Fin r, downEdgeMult α w ab.1 ab.2 = 2 ∧ upEdgeMult α w ab.1 ab.2 = 2) ∧
    (∀ a b, (downEdgeMult α w a b = 2 ∧ upEdgeMult α w a b = 2) ∨
      (downEdgeMult α w a b = upEdgeMult α w a b ∧ downEdgeMult α w a b ≤ 1)) ∧
    (gluedGraph α w).IsTree

@[simp]
theorem inDelta4_iff {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r} :
    InDelta4 α w ↔
      (∃! ab : Fin s × Fin r, downEdgeMult α w ab.1 ab.2 = 2 ∧ upEdgeMult α w ab.1 ab.2 = 2) ∧
        (∀ a b, (downEdgeMult α w a b = 2 ∧ upEdgeMult α w a b = 2) ∨
          (downEdgeMult α w a b = upEdgeMult α w a b ∧ downEdgeMult α w a b ≤ 1)) ∧
        (gluedGraph α w).IsTree := by
  rfl

/-- Category $\Delta_5$: graphs belonging to none of $\Delta_1, \Delta_2, \Delta_3, \Delta_4$. -/
def InDelta5 {p s r : ℕ} (α : Fin p → Fin s) (w : Fin p → Fin r) : Prop :=
  ¬ InDelta1 α w ∧ ¬ InDelta2 α w ∧ ¬ InDelta3 α w ∧ ¬ InDelta4 α w

theorem inDelta5_def {p s r : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin r} :
    InDelta5 α w ↔ ¬ InDelta1 α w ∧ ¬ InDelta2 α w ∧ ¬ InDelta3 α w ∧ ¬ InDelta4 α w := by
  rfl

/-- Canonical row sequences `w ∈ C_{p+1-s, p}` whose graph `g(w, α)` belongs to $\Delta_1$. -/
def delta1Seqs (p s : ℕ) (α : Fin p → Fin s) : Finset (Fin p → Fin (p + 1 - s)) :=
  let _ := Classical.decPred (InDelta1 α (r := p + 1 - s))
  (canonicalSeqs (p + 1 - s) p).filter (InDelta1 α)

theorem mem_delta1Seqs_iff {p s : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin (p + 1 - s)} :
    w ∈ delta1Seqs p s α ↔ w ∈ canonicalSeqs (p + 1 - s) p ∧ InDelta1 α w := by
  classical
  simp [delta1Seqs]

/-- Canonical row sequences `w ∈ C_{p-s, p}` whose graph `g(w, α)` belongs to $\Delta_3$. -/
def delta3Seqs (p s : ℕ) (α : Fin p → Fin s) : Finset (Fin p → Fin (p - s)) :=
  let _ := Classical.decPred (InDelta3 α (r := p - s))
  (canonicalSeqs (p - s) p).filter (InDelta3 α)

theorem mem_delta3Seqs_iff {p s : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin (p - s)} :
    w ∈ delta3Seqs p s α ↔ w ∈ canonicalSeqs (p - s) p ∧ InDelta3 α w := by
  classical
  simp [delta3Seqs]

/-- Canonical row sequences `w ∈ C_{p-s, p}` whose graph `g(w, α)` belongs to $\Delta_4$. -/
def delta4Seqs (p s : ℕ) (α : Fin p → Fin s) : Finset (Fin p → Fin (p - s)) :=
  let _ := Classical.decPred (InDelta4 α (r := p - s))
  (canonicalSeqs (p - s) p).filter (InDelta4 α)

theorem mem_delta4Seqs_iff {p s : ℕ} {α : Fin p → Fin s} {w : Fin p → Fin (p - s)} :
    w ∈ delta4Seqs p s α ↔ w ∈ canonicalSeqs (p - s) p ∧ InDelta4 α w := by
  classical
  simp [delta4Seqs]

/-- The special class $\mathcal{C}_{s,p}^{(1)}$ of canonical `s`-sequences `α` admitting a
canonical row sequence `w ∈ C_{p+1-s, p}` with `g(w, α) ∈ Δ₁`. -/
def canonicalTreeSeqs (s p : ℕ) : Finset (Fin p → Fin s) :=
  (canonicalSeqs s p).filter fun α ↦ (delta1Seqs p s α).Nonempty

theorem mem_canonicalTreeSeqs_iff {s p : ℕ} {α : Fin p → Fin s} :
    α ∈ canonicalTreeSeqs s p ↔ α ∈ canonicalSeqs s p ∧ (delta1Seqs p s α).Nonempty := by
  simp [canonicalTreeSeqs]

/-- Up-innovation characteristic sequence `u_l ∈ {0, 1}` of `α : Fin p → Fin s`. -/
def upCharSeq {s p : ℕ} (α : Fin p → Fin s) (l : Fin p) : ℤ :=
  if (α (finRotate p l)).val = (Finset.univ.filter (· ≤ l)).sup (fun j ↦ (α j).val) + 1 then 1
  else 0

theorem upCharSeq_def {s p : ℕ} (α : Fin p → Fin s) (l : Fin p) :
    upCharSeq α l =
      if (α (finRotate p l)).val = (Finset.univ.filter (· ≤ l)).sup (fun j ↦ (α j).val) + 1 then 1
      else 0 := by rfl

/-- Down-closing characteristic sequence `d_l ∈ {-1, 0}` of `α : Fin p → Fin s`. -/
def downCharSeq {s p : ℕ} (α : Fin p → Fin s) (l : Fin p) : ℤ :=
  if (α l).val ≠ 0 ∧ ∀ j : Fin p, l < j → α j ≠ α l then -1 else 0

theorem downCharSeq_def {s p : ℕ} (α : Fin p → Fin s) (l : Fin p) :
    downCharSeq α l = if (α l).val ≠ 0 ∧ ∀ j : Fin p, l < j → α j ≠ α l then -1 else 0 := by rfl

/-- Nonnegativity prefix condition `u_1 + ... + u_{l-1} + d_2 + ... + d_l ≥ 0` for `2 ≤ l ≤ p`
(indexed in `0`-based `Fin p` by `0 < l.val`). -/
def SatisfiesCharRestriction {s p : ℕ} (α : Fin p → Fin s) : Prop :=
  ∀ l : Fin p, 0 < l.val →
    0 ≤ (∑ j ∈ Finset.univ.filter (· < l), upCharSeq α j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ 0 < j.val ∧ j ≤ l), downCharSeq α j)

@[simp]
theorem satisfiesCharRestriction_iff {s p : ℕ} {α : Fin p → Fin s} :
    SatisfiesCharRestriction α ↔
      ∀ l : Fin p, 0 < l.val →
        0 ≤ (∑ j ∈ Finset.univ.filter (· < l), upCharSeq α j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ 0 < j.val ∧ j ≤ l), downCharSeq α j) := by
  rfl

/-! ### Tensor-product sample covariance matrices and expectations -/

/-- Scaled `n`-dimensional base vector `y = n^{-1/2} x ∈ ℂ^n`. -/
def scaledBaseVec {n : ℕ} (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ (((n : ℝ).sqrt : ℂ)⁻¹) * x i

theorem scaledBaseVec_def {n : ℕ} (x : Fin n → ℂ) :
    scaledBaseVec x = fun i ↦ (((n : ℝ).sqrt : ℂ)⁻¹) * x i := by rfl

@[simp]
theorem scaledBaseVec_apply {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    scaledBaseVec x i = (((n : ℝ).sqrt : ℂ)⁻¹) * x i := by rfl

/-- Coordinate representation of the `k`-fold tensor product `v_1 ⊗ ⋯ ⊗ v_k` indexed by
multi-indices `idx : Fin k → Fin n`. -/
def tensorVec {n k : ℕ} (v : Fin k → Fin n → ℂ) : (Fin k → Fin n) → ℂ :=
  fun idx ↦ ∏ l : Fin k, v l (idx l)

theorem tensorVec_def {n k : ℕ} (v : Fin k → Fin n → ℂ) :
    tensorVec v = fun idx ↦ ∏ l : Fin k, v l (idx l) := by rfl

@[simp]
theorem tensorVec_apply {n k : ℕ} (v : Fin k → Fin n → ℂ) (idx : Fin k → Fin n) :
    tensorVec v idx = ∏ l : Fin k, v l (idx l) := by rfl

/-- The `n^k × m` data matrix `Y = (Y_1, ..., Y_m)` whose `α`-th column is `tensorVec (y α)`. -/
def tensorColumnMatrix {n k m : ℕ} (y : Fin m → Fin k → Fin n → ℂ) :
    Matrix (Fin k → Fin n) (Fin m) ℂ :=
  Matrix.of fun idx α ↦ tensorVec (y α) idx

theorem tensorColumnMatrix_def {n k m : ℕ} (y : Fin m → Fin k → Fin n → ℂ) :
    tensorColumnMatrix y = Matrix.of fun idx α ↦ tensorVec (y α) idx := by rfl

@[simp]
theorem tensorColumnMatrix_apply {n k m : ℕ} (y : Fin m → Fin k → Fin n → ℂ)
    (idx : Fin k → Fin n) (α : Fin m) :
    tensorColumnMatrix y idx α = ∏ l : Fin k, y α l (idx l) := by
  simp [tensorColumnMatrix]

/-- The `n^k × n^k` Hermitian sample covariance matrix `M_{n,k,m} = ∑_{α=1}^m τ_α Y_α Y_α^*`. -/
def tensorSampleMatrix {n k m : ℕ} (y : Fin m → Fin k → Fin n → ℂ) (τ : ℕ → ℝ) :
    Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ :=
  ∑ α : Fin m, (τ α.val : ℂ) • Matrix.vecMulVec (tensorVec (y α)) (star (tensorVec (y α)))

theorem tensorSampleMatrix_def {n k m : ℕ} (y : Fin m → Fin k → Fin n → ℂ) (τ : ℕ → ℝ) :
    tensorSampleMatrix y τ =
      ∑ α : Fin m, (τ α.val : ℂ) •
        Matrix.vecMulVec (tensorVec (y α)) (star (tensorVec (y α))) := by rfl

@[simp]
theorem tensorSampleMatrix_apply {n k m : ℕ} (y : Fin m → Fin k → Fin n → ℂ) (τ : ℕ → ℝ)
    (idx₁ idx₂ : Fin k → Fin n) :
    tensorSampleMatrix y τ idx₁ idx₂ =
      ∑ α : Fin m, (τ α.val : ℂ) *
        ((∏ l : Fin k, y α l (idx₁ l)) * star (∏ l : Fin k, y α l (idx₂ l))) := by
  simp [tensorSampleMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Every `tensorSampleMatrix` with real weights `τ` is Hermitian. -/
theorem isHermitian_tensorSampleMatrix {n k m : ℕ} (y : Fin m → Fin k → Fin n → ℂ) (τ : ℕ → ℝ) :
    (tensorSampleMatrix y τ).IsHermitian := by
  ext idx₁ idx₂
  simp only [conjTranspose_apply, tensorSampleMatrix_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hτ : star (τ α.val : ℂ) = (τ α.val : ℂ) := Complex.conj_ofReal (τ α.val)
  rw [hτ]
  ring

/-- Random `k`-fold tensor sample covariance matrix `M_{n,k,m}(ω)` built from an entry array
`ξ : Fin m × Fin k × Fin n → Ω → ℂ` scaled by `n^{-1/2}`. -/
def randomTensorMatrix {Ω : Type*} {n k m : ℕ}
    (ξ : Fin m × Fin k × Fin n → Ω → ℂ) (τ : ℕ → ℝ) (ω : Ω) :
    Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ :=
  tensorSampleMatrix (fun α l i ↦ scaledBaseVec (fun j ↦ ξ (α, l, j) ω) i) τ

theorem randomTensorMatrix_def {Ω : Type*} {n k m : ℕ}
    (ξ : Fin m × Fin k × Fin n → Ω → ℂ) (τ : ℕ → ℝ) (ω : Ω) :
    randomTensorMatrix ξ τ ω =
      tensorSampleMatrix (fun α l i ↦ scaledBaseVec (fun j ↦ ξ (α, l, j) ω) i) τ := by rfl

/-- Every realization of `randomTensorMatrix` is Hermitian. -/
theorem isHermitian_randomTensorMatrix {Ω : Type*} {n k m : ℕ}
    (ξ : Fin m × Fin k × Fin n → Ω → ℂ) (τ : ℕ → ℝ) (ω : Ω) :
    (randomTensorMatrix ξ τ ω).IsHermitian :=
  isHermitian_tensorSampleMatrix _ τ

/-- Normalized real spectral moment `n^{-k} Re Tr(M^p)`. -/
def normalizedTrace {n k : ℕ} (M : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ) (p : ℕ) : ℝ :=
  ((n : ℝ) ^ k)⁻¹ * RCLike.re (M ^ p).trace

theorem normalizedTrace_def {n k : ℕ}
    (M : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ) (p : ℕ) :
    normalizedTrace M p = ((n : ℝ) ^ k)⁻¹ * RCLike.re (M ^ p).trace := by rfl

/-- Raw `q`-th absolute moment `E[‖ξ₁‖^q]` of a complex random variable `ξ₁` under `P`. -/
def rawAbsMoment {Ω : Type*} [MeasurableSpace Ω] (ξ₁ : Ω → ℂ) (P : Measure Ω) (q : ℕ) : ℝ :=
  ∫ ω, ‖ξ₁ ω‖ ^ q ∂P

theorem rawAbsMoment_def {Ω : Type*} [MeasurableSpace Ω]
    (ξ₁ : Ω → ℂ) (P : Measure Ω) (q : ℕ) :
    rawAbsMoment ξ₁ P q = ∫ ω, ‖ξ₁ ω‖ ^ q ∂P := by rfl

/-- Single-factor trace expectation `E_trace(j, α) = E[∏_{t} y_{α_t, j_t} conj(y_{α_t, j_{t+1}})]`
appearing directly in the matrix trace expansion. -/
def traceFactorExpectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ)
    (j : Fin p → Fin n) (α : Fin p → Fin m) : ℂ :=
  ∫ ω, ∏ t : Fin p, y₁ (α t) (j t) ω * star (y₁ (α t) (j (finRotate p t)) ω) ∂P

theorem traceFactorExpectation_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ)
    (j : Fin p → Fin n) (α : Fin p → Fin m) :
    traceFactorExpectation P y₁ j α =
      ∫ ω, ∏ t : Fin p, y₁ (α t) (j t) ω * star (y₁ (α t) (j (finRotate p t)) ω) ∂P := by rfl

/-- Single-factor graph-aligned expectation
`E_graph(w, α) = E[∏_{u} conj(y_{α_u, w_u}) y_{α_{u+1}, w_u}]`, matching the down/up edge
convention `α_u → w_u → α_{u+1}` of `g(w, α)` via cyclic reindexing `j = w ∘ (finRotate p)⁻¹`. -/
def graphFactorExpectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ)
    (w : Fin p → Fin n) (α : Fin p → Fin m) : ℂ :=
  ∫ ω, ∏ u : Fin p, star (y₁ (α u) (w u) ω) * y₁ (α (finRotate p u)) (w u) ω ∂P

theorem graphFactorExpectation_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ)
    (w : Fin p → Fin n) (α : Fin p → Fin m) :
    graphFactorExpectation P y₁ w α =
      ∫ ω, ∏ u : Fin p, star (y₁ (α u) (w u) ω) * y₁ (α (finRotate p u)) (w u) ω ∂P := by rfl

/-- Joint single-factor trace expectation `E'_trace(i₁, α; j₁, β)` for second-moment expansions. -/
def jointTraceFactorExpectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ)
    (i₁ : Fin p → Fin n) (α : Fin p → Fin m)
    (j₁ : Fin p → Fin n) (β : Fin p → Fin m) : ℂ :=
  ∫ ω, (∏ t : Fin p,
    y₁ (α t) (i₁ t) ω * star (y₁ (α t) (i₁ (finRotate p t)) ω) *
      (y₁ (β t) (j₁ t) ω * star (y₁ (β t) (j₁ (finRotate p t)) ω))) ∂P

theorem jointTraceFactorExpectation_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ)
    (i₁ : Fin p → Fin n) (α : Fin p → Fin m)
    (j₁ : Fin p → Fin n) (β : Fin p → Fin m) :
    jointTraceFactorExpectation P y₁ i₁ α j₁ β =
      ∫ ω, (∏ t : Fin p,
        y₁ (α t) (i₁ t) ω * star (y₁ (α t) (i₁ (finRotate p t)) ω) *
          (y₁ (β t) (j₁ t) ω * star (y₁ (β t) (j₁ (finRotate p t)) ω))) ∂P := by rfl

/-- Joint single-factor graph-aligned expectation `E'_graph(w, α; z, β)` aligned with the union
graph `g(w, α) ∪ g(z, β)`. -/
def jointGraphFactorExpectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ)
    (w : Fin p → Fin n) (α : Fin p → Fin m)
    (z : Fin p → Fin n) (β : Fin p → Fin m) : ℂ :=
  ∫ ω, (∏ u : Fin p,
    (star (y₁ (α u) (w u) ω) * y₁ (α (finRotate p u)) (w u) ω) *
      (star (y₁ (β u) (z u) ω) * y₁ (β (finRotate p u)) (z u) ω)) ∂P

theorem jointGraphFactorExpectation_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n m p : ℕ} (y₁ : Fin m → Fin n → Ω → ℂ)
    (w : Fin p → Fin n) (α : Fin p → Fin m)
    (z : Fin p → Fin n) (β : Fin p → Fin m) :
    jointGraphFactorExpectation P y₁ w α z β =
      ∫ ω, (∏ u : Fin p,
        (star (y₁ (α u) (w u) ω) * y₁ (α (finRotate p u)) (w u) ω) *
          (star (y₁ (β u) (z u) ω) * y₁ (β (finRotate p u)) (z u) ω)) ∂P := by rfl

/-! ### Limiting moment sequences and scaled Marčenko--Pastur measure -/

/-- Limiting `p`-th spectral moment `γ_p` in the linear-growth tensor regime `k / n → d` and
`m / n^k → c` with fourth base moment `m₄` and limiting `τ`-moments `m_τ`. -/
def limitingSpectralMoment (c d m₄ : ℝ) (m_τ : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 p, c ^ s *
    ∑ α ∈ canonicalTreeSeqs s p,
      (∏ t : Fin s, m_τ (seqDeg α t)) *
        Real.exp (d * (m₄ - 1) * ∑ t : Fin s, ((seqDeg α t).choose 2 : ℝ))

theorem limitingSpectralMoment_def (c d m₄ : ℝ) (m_τ : ℕ → ℝ) (p : ℕ) :
    limitingSpectralMoment c d m₄ m_τ p =
      ∑ s ∈ Finset.Icc 1 p, c ^ s *
        ∑ α ∈ canonicalTreeSeqs s p,
          (∏ t : Fin s, m_τ (seqDeg α t)) *
            Real.exp (d * (m₄ - 1) * ∑ t : Fin s, ((seqDeg α t).choose 2 : ℝ)) := by rfl

/-- Limiting `p`-th spectral moment in the slow-growth regime `d = 0` (`k = o(n)`). -/
def limitingSpectralMomentZero (c : ℝ) (m_τ : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 p, c ^ s *
    ∑ α ∈ canonicalTreeSeqs s p, ∏ t : Fin s, m_τ (seqDeg α t)

theorem limitingSpectralMomentZero_def (c : ℝ) (m_τ : ℕ → ℝ) (p : ℕ) :
    limitingSpectralMomentZero c m_τ p =
      ∑ s ∈ Finset.Icc 1 p, c ^ s *
        ∑ α ∈ canonicalTreeSeqs s p, ∏ t : Fin s, m_τ (seqDeg α t) := by rfl

@[simp]
theorem limitingSpectralMoment_zero_d (c m₄ : ℝ) (m_τ : ℕ → ℝ) (p : ℕ) :
    limitingSpectralMoment c 0 m₄ m_τ p = limitingSpectralMomentZero c m_τ p := by
  simp [limitingSpectralMoment, limitingSpectralMomentZero]

/-- Marčenko--Pastur probability measure in the trace normalization `m / N → c` (mean `c`,
obtained for `0 < c` as the pushforward of `TauCeti.Probability.marchenkoPastur c⁻¹` under
multiplication by `c`, and `δ_0` at `c = 0`). -/
def scaledMarchenkoPastur (c : ℝ≥0) : ProbabilityMeasure ℝ :=
  if c = 0 then
    ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  else
    ⟨(TauCeti.Probability.marchenkoPastur c⁻¹).map (fun x : ℝ ↦ (c : ℝ) * x),
      (Measure.isProbabilityMeasure_map_iff (measurable_const.mul measurable_id).aemeasurable).mpr
        inferInstance⟩

theorem scaledMarchenkoPastur_toMeasure_of_ne_zero {c : ℝ≥0} (hc : c ≠ 0) :
    (scaledMarchenkoPastur c : Measure ℝ) =
      (TauCeti.Probability.marchenkoPastur c⁻¹).map (fun x : ℝ ↦ (c : ℝ) * x) := by
  simp [scaledMarchenkoPastur, hc]

@[simp]
theorem scaledMarchenkoPastur_zero_toMeasure :
    (scaledMarchenkoPastur 0 : Measure ℝ) = Measure.dirac 0 := by
  simp [scaledMarchenkoPastur]

end Papers.arxiv_2112_05995

end
