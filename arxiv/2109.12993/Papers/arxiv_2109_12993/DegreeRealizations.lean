module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uroš Čibej, Aaron Li, István Miklós, Sohaib
   Nasir, Varun Srikanth, "Constructing bounded degree graphs with prescribed degree and
   neighbor degree sequences", arXiv:2109.12993, https://arxiv.org/abs/2109.12993. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DegreeRealizations
public import PaperLib.Combinatorics.SimpleGraph.ErdosGallai
public import Papers.arxiv_2109_12993.Defs

import Mathlib.Data.Finset.Max

/-!
# Degree Realizations of Labeled Stub-Star Ensembles

Formalization of Section 3 (`main.tex:263-359`) of Uroš Čibej, Aaron Li, István Miklós, Sohaib
Nasir, and Varun Srikanth, *Constructing bounded degree graphs with prescribed degree and neighbor
degree sequences* (`arXiv:2109.12993`, `main.tex`).

## Main declarations

- **Classical degree realization bridges**: `erdosGallai_paper`, `galeRyser_paper`,
  `erdosGallai_truncation`, `galeRyser_truncation`.
- **Ensemble realizability conditions (bounded & unbounded)**: `EnsembleMultigraphCond`,
  `EnsembleMultigraphCondUnbounded`, `EnsembleLooplessCond`, `EnsembleLooplessCondUnbounded`,
  `EnsembleSimpleCond`, `EnsembleSimpleCondUnbounded`, together with unfolding/equivalence lemmas
  relating them to `monoDegSeq`, `bipartiteDegLeft`, and `bipartiteDegRight`.
- **Ensemble characterizations (`theo:multi-simple-realizations`)**:
  `isMultigraphEnsembleRealizable_iff_cond`, `isMultigraphEnsembleRealizable_iff_unbounded`,
  `isLooplessEnsembleRealizable_iff_cond`, `isLooplessEnsembleRealizable_iff_unbounded`,
  `isSimpleEnsembleRealizable_iff_cond`, `isSimpleEnsembleRealizable_iff_unbounded`.

## Source correspondence

`main.tex` (`arXiv:2109.12993`, Section 3):
- Theorem 9 (Erdős–Gallai, `main.tex:267-273`, eq. `eq:eg`): `erdosGallai_paper`.
- Theorem 10 (Gale–Ryser, `main.tex:275-285`, eq. `eq:gr`): `galeRyser_paper`.
- Lemma 11 (`main.tex:289-301`, truncation): `erdosGallai_truncation`, `galeRyser_truncation`.
- Theorem 12 (`\label{theo:multi-simple-realizations}`, `main.tex:304-358`):
  - Part (a) (`eq:multigraph-condition`, `eq:bipartite-multigraph-condition`):
    `EnsembleMultigraphCond`, `EnsembleMultigraphCondUnbounded`,
    `isMultigraphEnsembleRealizable_iff_cond`, `isMultigraphEnsembleRealizable_iff_unbounded`.
  - Part (b) (`eq:loopless-multigraph-condition`):
    `EnsembleLooplessCond`, `EnsembleLooplessCondUnbounded`,
    `isLooplessEnsembleRealizable_iff_cond`, `isLooplessEnsembleRealizable_iff_unbounded`.
  - Part (c) (`EnsembleSimpleCond`, `EnsembleSimpleCondUnbounded`):
    `isSimpleEnsembleRealizable_iff_cond`, `isSimpleEnsembleRealizable_iff_unbounded`.

## Formalization Notes

- **Gale–Ryser theorem statement (`main.tex:276, 282`)**: `main.tex:276` prints ascending
  `d_{1,1} \le d_{1,2} \le \dots \le d_{1,n}` where descending
  `d_{1,1} \ge d_{1,2} \ge \dots \ge d_{1,n}` (matching `main.tex:290`) is intended, and
  `main.tex:282` prints `\sum_{i=g}^k d_{1,g}` as a typo for `\sum_{g=1}^k d_{1,g}` (compare
  `\sum_{i=1}^k d_{1,i}` in `main.tex:299`). Formalized with the standard descending `Antitone d₁`
  and prefix sum `\sum_{g=1}^k d_{1,g}`.
- **Gale–Ryser truncation hypothesis (`main.tex:290, 299`)**: `main.tex:290` omits the equal-sum
  assumption `\sum_i d_{1,i} = \sum_j d_{2,j}` needed for the step
  `\sum_{i=1}^k d_{1,i} \le \sum_{j=1}^m d_{2,j}` at `main.tex:299` (and `main.tex:299` prints
  upper limit `n` on `\sum_{j=1}^n d_{2,j}` where `m` is the length of `d₂`); `galeRyser_truncation`
  makes `∑ i, d₁ i ≤ ∑ j, d₂ j` explicit.
- **Loopless multigraph condition index typo (`main.tex:325`, `eq:loopless-multigraph-condition`)**:
  the RHS prints `x_{\lambda'} N(\lambda, i)` instead of `x_{\lambda'} N(\lambda', i)` (compare
  `eq:multigraph-condition` at `main.tex:317` and the proof at `main.tex:343-347`). Formalized
  with the corrected `ensembleCount S p * p.count i`.
- **Isolated vertices & zero-degree stubs**: Theorem 12 (`theo:multi-simple-realizations`)
  implicitly assumes bounded positive degrees `1 ≤ (S v).degree ≤ Δ` (and labels `≤ Δ`), whereas
  unbounded-order/zero-degree ensembles are covered seamlessly by the general `Unbounded` variants.

-/

public section

namespace Papers.arxiv_2109_12993

open scoped Graph Sym2 Matrix

/-! ### 1. Paper-Statement Bridges for Erdős–Gallai, Gale–Ryser, and Truncation -/

section ClassicalBridges

/-- **Erdős–Gallai theorem** (antitone paper formulation, `main.tex:267-273`): a nonincreasing
sequence `D : Fin n → ℕ` is simple-graph realizable iff `∑ g, D g` is even and
`IsErdosGallaiPrefix D k` holds for every `1 ≤ k ≤ n`. -/
theorem erdosGallai_paper {n : ℕ} {D : Fin n → ℕ} (hD : Antitone D) :
    SimpleGraph.IsGraphical D ↔
      Even (∑ g, D g) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → SimpleGraph.IsErdosGallaiPrefix D k :=
  SimpleGraph.isGraphical_iff_erdosGallai_antitone hD

/-- **Gale–Ryser theorem** (antitone paper formulation, `main.tex:275-285`): for a nonincreasing
sequence `d₁ : Fin n → ℕ` and `d₂ : Fin m → ℕ`, `(d₁, d₂)` is bipartite-graph realizable iff
`∑ g, d₁ g = ∑ h, d₂ h` and `(∑ g : Fin n with g.1 < k, d₁ g) ≤ ∑ h, min k (d₂ h)` for all
`1 ≤ k ≤ n`. -/
theorem galeRyser_paper {n m : ℕ} {d₁ : Fin n → ℕ} (hd₁ : Antitone d₁) (d₂ : Fin m → ℕ) :
    SimpleGraph.IsBipartiteGraphical d₁ d₂ ↔
      ∑ g, d₁ g = ∑ h, d₂ h ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ n → (∑ g : Fin n with g.1 < k, d₁ g) ≤ ∑ h : Fin m, min k (d₂ h) :=
  SimpleGraph.isBipartiteGraphical_iff_galeRyser_antitone hd₁ d₂

/-- **Erdős–Gallai truncation lemma** (`main.tex:289-296`): if `D : Fin n → ℕ` is nonincreasing,
`0 < n`, and `D ⟨0, hn⟩ < k`, then `IsErdosGallaiPrefix D k` holds automatically. -/
theorem erdosGallai_truncation {n : ℕ} {D : Fin n → ℕ} (hD : Antitone D) (hn : 0 < n)
    {k : ℕ} (hk : D ⟨0, hn⟩ < k) : SimpleGraph.IsErdosGallaiPrefix D k :=
  SimpleGraph.isErdosGallaiPrefix_of_antitone_of_lt hD hn hk

/-- **Gale–Ryser truncation lemma** (`main.tex:290-300`): if `∑ i, d₁ i ≤ ∑ j, d₂ j` and
`∀ j, d₂ j ≤ k`, then `(∑ i : Fin n with i.1 < k, d₁ i) ≤ ∑ j, min k (d₂ j)`. -/
theorem galeRyser_truncation {n m : ℕ} {d₁ : Fin n → ℕ} (_ : Antitone d₁) {d₂ : Fin m → ℕ}
    {k : ℕ} (hsum : ∑ i, d₁ i ≤ ∑ j, d₂ j) (hk : ∀ j, d₂ j ≤ k) :
    (∑ i : Fin n with i.1 < k, d₁ i) ≤ ∑ j : Fin m, min k (d₂ j) :=
  SimpleGraph.galeRyser_le_of_forall_le hsum hk

end ClassicalBridges

/-! ### 2. Algebraic Conditions for Ensemble Realizability (`theo:multi-simple-realizations`) -/

section EnsembleConditions

/-- Multigraph realizability conditions for an ensemble `S : Fin n → StubStar` with maximum degree
`Δ` (`eq:multigraph-condition`, `eq:bipartite-multigraph-condition`, `main.tex:315-322`). -/
def EnsembleMultigraphCond {n : ℕ} (Δ : ℕ) (S : Fin n → StubStar) : Prop :=
  (∀ i ∈ Finset.Icc 1 Δ,
    Even (∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
      ensembleCount S p * p.count i)) ∧
  (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i ≠ j →
    (∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
      ensembleCount S p * p.count j) =
    (∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = j),
      ensembleCount S p * p.count i))

theorem ensembleMultigraphCond_def {n : ℕ} (Δ : ℕ) (S : Fin n → StubStar) :
    EnsembleMultigraphCond Δ S =
      ((∀ i ∈ Finset.Icc 1 Δ,
        Even (∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count i)) ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i ≠ j →
        (∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count j) =
        (∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = j),
          ensembleCount S p * p.count i))) := (rfl)

@[simp, grind =] theorem ensembleMultigraphCond_iff {n : ℕ} {Δ : ℕ} {S : Fin n → StubStar} :
    EnsembleMultigraphCond Δ S ↔
      (∀ i ∈ Finset.Icc 1 Δ,
        Even (∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count i)) ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i ≠ j →
        (∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count j) =
        (∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = j),
          ensembleCount S p * p.count i)) := Iff.rfl

/-- Unbounded-label multigraph realizability conditions on `S : Fin n → StubStar` over all colors
`i, j : ℕ`. -/
def EnsembleMultigraphCondUnbounded {n : ℕ} (S : Fin n → StubStar) : Prop :=
  (∀ i : ℕ,
    Even (∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = i),
      ensembleCount S p * p.count i)) ∧
  (∀ i j : ℕ, i ≠ j →
    (∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = i),
      ensembleCount S p * p.count j) =
    (∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = j),
      ensembleCount S p * p.count i))

theorem ensembleMultigraphCondUnbounded_def {n : ℕ} (S : Fin n → StubStar) :
    EnsembleMultigraphCondUnbounded S =
      ((∀ i : ℕ,
        Even (∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count i)) ∧
      (∀ i j : ℕ, i ≠ j →
        (∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count j) =
        (∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = j),
          ensembleCount S p * p.count i))) := (rfl)

@[simp, grind =] theorem ensembleMultigraphCondUnbounded_iff {n : ℕ} {S : Fin n → StubStar} :
    EnsembleMultigraphCondUnbounded S ↔
      (∀ i : ℕ,
        Even (∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count i)) ∧
      (∀ i j : ℕ, i ≠ j →
        (∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count j) =
        (∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = j),
          ensembleCount S p * p.count i)) := Iff.rfl

/-- Loopless multigraph realizability conditions for an ensemble `S : Fin n → StubStar` with max
degree `Δ` (`eq:loopless-multigraph-condition`, `main.tex:323-326`). -/
def EnsembleLooplessCond {n : ℕ} (Δ : ℕ) (S : Fin n → StubStar) : Prop :=
  EnsembleMultigraphCond Δ S ∧
  ∀ i ∈ Finset.Icc 1 Δ,
    2 * ((boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i)).sup
      (fun p ↦ min 1 (ensembleCount S p) * p.count i) ≤
    ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
      ensembleCount S p * p.count i

theorem ensembleLooplessCond_def {n : ℕ} (Δ : ℕ) (S : Fin n → StubStar) :
    EnsembleLooplessCond Δ S =
      (EnsembleMultigraphCond Δ S ∧
      ∀ i ∈ Finset.Icc 1 Δ,
        2 * ((boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i)).sup
          (fun p ↦ min 1 (ensembleCount S p) * p.count i) ≤
        ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count i) := (rfl)

@[simp, grind =] theorem ensembleLooplessCond_iff {n : ℕ} {Δ : ℕ} {S : Fin n → StubStar} :
    EnsembleLooplessCond Δ S ↔
      EnsembleMultigraphCond Δ S ∧
      ∀ i ∈ Finset.Icc 1 Δ,
        2 * ((boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i)).sup
          (fun p ↦ min 1 (ensembleCount S p) * p.count i) ≤
        ∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count i := Iff.rfl

/-- Unbounded-label loopless multigraph realizability conditions for `S : Fin n → StubStar`. -/
def EnsembleLooplessCondUnbounded {n : ℕ} (S : Fin n → StubStar) : Prop :=
  EnsembleMultigraphCondUnbounded S ∧
  ∀ i : ℕ,
    2 * ((Finset.univ.image S).filter (fun p ↦ p.degree = i)).sup
      (fun p ↦ min 1 (ensembleCount S p) * p.count i) ≤
    ∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = i),
      ensembleCount S p * p.count i

theorem ensembleLooplessCondUnbounded_def {n : ℕ} (S : Fin n → StubStar) :
    EnsembleLooplessCondUnbounded S =
      (EnsembleMultigraphCondUnbounded S ∧
      ∀ i : ℕ,
        2 * ((Finset.univ.image S).filter (fun p ↦ p.degree = i)).sup
          (fun p ↦ min 1 (ensembleCount S p) * p.count i) ≤
        ∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count i) := (rfl)

@[simp, grind =] theorem ensembleLooplessCondUnbounded_iff {n : ℕ} {S : Fin n → StubStar} :
    EnsembleLooplessCondUnbounded S ↔
      EnsembleMultigraphCondUnbounded S ∧
      ∀ i : ℕ,
        2 * ((Finset.univ.image S).filter (fun p ↦ p.degree = i)).sup
          (fun p ↦ min 1 (ensembleCount S p) * p.count i) ≤
        ∑ p ∈ (Finset.univ.image S).filter (fun p ↦ p.degree = i),
          ensembleCount S p * p.count i := Iff.rfl

/-- Simple-graph realizability conditions for an ensemble `S : Fin n → StubStar` with max degree
`Δ` (`main.tex:327`). -/
def EnsembleSimpleCond {n : ℕ} (Δ : ℕ) (S : Fin n → StubStar) : Prop :=
  EnsembleMultigraphCond Δ S ∧
  (∀ i ∈ Finset.Icc 1 Δ, ∀ k ∈ Finset.Icc 1 Δ,
    SimpleGraph.IsErdosGallaiPrefix (monoDegSeq i S ∘ Tuple.sortDesc (monoDegSeq i S)) k) ∧
  (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i ≠ j → ∀ k ∈ Finset.Icc 1 (Δ - 1),
    (∑ u : Fin n with u.1 < k,
      bipartiteDegLeft i j S (Tuple.sortDesc (bipartiteDegLeft i j S) u)) ≤
      ∑ w : Fin n, min k (bipartiteDegRight i j S w))

theorem ensembleSimpleCond_def {n : ℕ} (Δ : ℕ) (S : Fin n → StubStar) :
    EnsembleSimpleCond Δ S =
      (EnsembleMultigraphCond Δ S ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ k ∈ Finset.Icc 1 Δ,
        SimpleGraph.IsErdosGallaiPrefix (monoDegSeq i S ∘ Tuple.sortDesc (monoDegSeq i S)) k) ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i ≠ j → ∀ k ∈ Finset.Icc 1 (Δ - 1),
        (∑ u : Fin n with u.1 < k,
          bipartiteDegLeft i j S (Tuple.sortDesc (bipartiteDegLeft i j S) u)) ≤
          ∑ w : Fin n, min k (bipartiteDegRight i j S w))) := (rfl)

@[simp, grind =] theorem ensembleSimpleCond_iff {n : ℕ} {Δ : ℕ} {S : Fin n → StubStar} :
    EnsembleSimpleCond Δ S ↔
      EnsembleMultigraphCond Δ S ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ k ∈ Finset.Icc 1 Δ,
        SimpleGraph.IsErdosGallaiPrefix (monoDegSeq i S ∘ Tuple.sortDesc (monoDegSeq i S)) k) ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i ≠ j → ∀ k ∈ Finset.Icc 1 (Δ - 1),
        (∑ u : Fin n with u.1 < k,
          bipartiteDegLeft i j S (Tuple.sortDesc (bipartiteDegLeft i j S) u)) ≤
          ∑ w : Fin n, min k (bipartiteDegRight i j S w)) := Iff.rfl

/-- Unbounded-label simple-graph realizability conditions for an ensemble `S : Fin n → StubStar`
with vertex degree bound `Δ`. -/
def EnsembleSimpleCondUnbounded {n : ℕ} (Δ : ℕ) (S : Fin n → StubStar) : Prop :=
  EnsembleMultigraphCondUnbounded S ∧
  (∀ i ∈ Finset.Icc 1 Δ, ∀ k ∈ Finset.Icc 1 Δ,
    SimpleGraph.IsErdosGallaiPrefix (monoDegSeq i S ∘ Tuple.sortDesc (monoDegSeq i S)) k) ∧
  (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i ≠ j → ∀ k ∈ Finset.Icc 1 (Δ - 1),
    (∑ u : Fin n with u.1 < k,
      bipartiteDegLeft i j S (Tuple.sortDesc (bipartiteDegLeft i j S) u)) ≤
      ∑ w : Fin n, min k (bipartiteDegRight i j S w))

theorem ensembleSimpleCondUnbounded_def {n : ℕ} (Δ : ℕ) (S : Fin n → StubStar) :
    EnsembleSimpleCondUnbounded Δ S =
      (EnsembleMultigraphCondUnbounded S ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ k ∈ Finset.Icc 1 Δ,
        SimpleGraph.IsErdosGallaiPrefix (monoDegSeq i S ∘ Tuple.sortDesc (monoDegSeq i S)) k) ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i ≠ j → ∀ k ∈ Finset.Icc 1 (Δ - 1),
        (∑ u : Fin n with u.1 < k,
          bipartiteDegLeft i j S (Tuple.sortDesc (bipartiteDegLeft i j S) u)) ≤
          ∑ w : Fin n, min k (bipartiteDegRight i j S w))) := (rfl)

@[simp, grind =] theorem ensembleSimpleCondUnbounded_iff {n : ℕ} {Δ : ℕ} {S : Fin n → StubStar} :
    EnsembleSimpleCondUnbounded Δ S ↔
      EnsembleMultigraphCondUnbounded S ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ k ∈ Finset.Icc 1 Δ,
        SimpleGraph.IsErdosGallaiPrefix (monoDegSeq i S ∘ Tuple.sortDesc (monoDegSeq i S)) k) ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i ≠ j → ∀ k ∈ Finset.Icc 1 (Δ - 1),
        (∑ u : Fin n with u.1 < k,
          bipartiteDegLeft i j S (Tuple.sortDesc (bipartiteDegLeft i j S) u)) ≤
          ∑ w : Fin n, min k (bipartiteDegRight i j S w)) := Iff.rfl

private theorem sum_filter_ensembleCount_eq_sum_bipartiteDegLeft {n : ℕ} (S : Fin n → StubStar)
    {P : Finset StubStar} (hS : ∀ v, S v ∈ P) (i j : ℕ) :
    (∑ p ∈ P.filter (fun p ↦ p.degree = i), ensembleCount S p * p.count j) =
      ∑ v : Fin n, bipartiteDegLeft i j S v := by
  rw [Finset.sum_filter,
    show (∑ a ∈ P, if a.degree = i then ensembleCount S a * a.count j else 0) =
      ∑ a ∈ P, ensembleCount S a * (if a.degree = i then a.count j else 0) from
      Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp,
    ← sum_comp_ensemble_eq_sum_ensembleCount S hS (fun p ↦ if p.degree = i then p.count j else 0)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [bipartiteDegLeft_apply]

private theorem sum_filter_ensembleCount_eq_sum_monoDegSeq {n : ℕ} (S : Fin n → StubStar)
    {P : Finset StubStar} (hS : ∀ v, S v ∈ P) (i : ℕ) :
    (∑ p ∈ P.filter (fun p ↦ p.degree = i), ensembleCount S p * p.count i) =
      ∑ v : Fin n, monoDegSeq i S v := by
  rw [sum_filter_ensembleCount_eq_sum_bipartiteDegLeft S hS i i]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [monoDegSeq_apply, chromaticDeg_self, bipartiteDegLeft_apply]

private theorem sum_bipartiteDegLeft_eq_sum_bipartiteDegRight {n : ℕ} (S : Fin n → StubStar)
    (i j : ℕ) :
    (∑ v : Fin n, bipartiteDegLeft i j S v) = ∑ v : Fin n, bipartiteDegRight j i S v := by
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [bipartiteDegLeft_apply, bipartiteDegRight_apply]

private theorem ensembleCount_pos_iff {n : ℕ} {S : Fin n → StubStar} {p : StubStar} :
    0 < ensembleCount S p ↔ p ∈ Finset.univ.image S := by
  rw [ensembleCount_def, Finset.card_pos, Finset.Nonempty]
  simp [eq_comm]

private theorem sum_filter_ensembleCount_eq_of_subset {n : ℕ} (S : Fin n → StubStar)
    {P : Finset StubStar} (hsub : ∀ v, 0 < (S v).degree → S v ∈ P) {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    (∑ p ∈ P.filter (fun p ↦ p.degree = i), ensembleCount S p * p.count j) =
      ∑ v : Fin n, bipartiteDegLeft i j S v := by
  let Q := P ∪ Finset.univ.image S
  have hQ : ∀ v, S v ∈ Q := fun v ↦
    Finset.mem_union_right P (Finset.mem_image_of_mem S (Finset.mem_univ v))
  rw [← sum_filter_ensembleCount_eq_sum_bipartiteDegLeft S hQ i j]
  refine Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_left)
    fun p hp hnot ↦ ?_
  obtain ⟨hpQ, hpdeg⟩ := Finset.mem_filter.mp hp
  rcases Finset.mem_union.mp hpQ with hpP | hpimg
  · exact absurd (Finset.mem_filter.mpr ⟨hpP, hpdeg⟩) hnot
  · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hpimg
    exfalso
    exact hnot (Finset.mem_filter.mpr ⟨hsub v (by omega), hpdeg⟩)

private theorem sup_min_one_ensembleCount_eq_sup_monoDegSeq {n : ℕ} (S : Fin n → StubStar)
    {P : Finset StubStar} (hsub : ∀ v, 0 < (S v).degree → S v ∈ P) {i : ℕ} (hi : 1 ≤ i) :
    (P.filter (fun p ↦ p.degree = i)).sup (fun p ↦ min 1 (ensembleCount S p) * p.count i) =
      Finset.univ.sup (fun v : Fin n ↦ monoDegSeq i S v) := by
  apply le_antisymm
  · refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨hpP, hdeg⟩ := Finset.mem_filter.mp hp
    by_cases hc : ensembleCount S p = 0
    · simp [hc]
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (ensembleCount_pos_iff.mp (Nat.pos_of_ne_zero hc))
      have hmin : min 1 (ensembleCount S (S v)) = 1 := by omega
      rw [hmin, one_mul]
      have hmono : (S v).count i = monoDegSeq i S v := by
        simp [monoDegSeq_apply, chromaticDeg_self, hdeg]
      rw [hmono]
      exact Finset.le_sup (f := fun v : Fin n ↦ monoDegSeq i S v) (Finset.mem_univ v)
  · refine Finset.sup_le fun v _ ↦ ?_
    by_cases hdeg : (S v).degree = i
    · have hpos : 0 < ensembleCount S (S v) :=
        ensembleCount_pos_iff.mpr (Finset.mem_image_of_mem S (Finset.mem_univ v))
      have hmin : min 1 (ensembleCount S (S v)) = 1 := by omega
      have hmem : S v ∈ P.filter (fun p ↦ p.degree = i) :=
        Finset.mem_filter.mpr ⟨hsub v (by omega), hdeg⟩
      have hle := Finset.le_sup (f := fun p ↦ min 1 (ensembleCount S p) * p.count i) hmem
      simpa [monoDegSeq_apply, chromaticDeg_self, hdeg, hmin] using hle
    · simp [monoDegSeq_apply, chromaticDeg_self, hdeg]

/-- On an ensemble with `0 < (S v).degree → S v ∈ boundedPartitionFinset Δ`,
`EnsembleMultigraphCond Δ S` is equivalent to the parity of `∑ v, monoDegSeq i S v` and the
cross-degree sum equality `∑ v, bipartiteDegLeft i j S v = ∑ v, bipartiteDegRight i j S v`. -/
theorem ensembleMultigraphCond_iff_degSeq {n Δ : ℕ} {S : Fin n → StubStar}
    (hS : ∀ v, 0 < (S v).degree → S v ∈ boundedPartitionFinset Δ) :
    EnsembleMultigraphCond Δ S ↔
      (∀ i ∈ Finset.Icc 1 Δ, Even (∑ v, monoDegSeq i S v)) ∧
      (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i ≠ j →
        ∑ v, bipartiteDegLeft i j S v = ∑ v, bipartiteDegRight i j S v) := by
  rw [ensembleMultigraphCond_iff]
  have h1 : ∀ i ∈ Finset.Icc 1 Δ,
      (∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
        ensembleCount S p * p.count i) = ∑ v, monoDegSeq i S v := fun i hi ↦ by
    rw [sum_filter_ensembleCount_eq_of_subset S hS (Finset.mem_Icc.mp hi).1 i]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [monoDegSeq_apply, chromaticDeg_self, bipartiteDegLeft_apply]
  have h2 : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ,
      (∑ p ∈ (boundedPartitionFinset Δ).filter (fun p ↦ p.degree = i),
        ensembleCount S p * p.count j) = ∑ v, bipartiteDegLeft i j S v := fun i hi j _ ↦
    sum_filter_ensembleCount_eq_of_subset S hS (Finset.mem_Icc.mp hi).1 j
  constructor
  · rintro ⟨heven, hcross⟩
    refine ⟨fun i hi ↦ h1 i hi ▸ heven i hi, fun i hi j hj hij ↦ ?_⟩
    rw [← h2 i hi j hj, ← sum_bipartiteDegLeft_eq_sum_bipartiteDegRight, ← h2 j hj i hi]
    exact hcross i hi j hj hij
  · rintro ⟨heven, hcross⟩
    refine ⟨fun i hi ↦ (h1 i hi).symm ▸ heven i hi, fun i hi j hj hij ↦ ?_⟩
    rw [h2 i hi j hj, h2 j hj i hi, sum_bipartiteDegLeft_eq_sum_bipartiteDegRight S j i]
    exact hcross i hi j hj hij

/-- Unbounded multigraph conditions in terms of `monoDegSeq`, `bipartiteDegLeft`, and
`bipartiteDegRight`. -/
theorem ensembleMultigraphCondUnbounded_iff_degSeq {n : ℕ} (S : Fin n → StubStar) :
    EnsembleMultigraphCondUnbounded S ↔
      (∀ i : ℕ, Even (∑ v, monoDegSeq i S v)) ∧
      (∀ i j : ℕ, i ≠ j →
        ∑ v, bipartiteDegLeft i j S v = ∑ v, bipartiteDegRight i j S v) := by
  have hS : ∀ v, S v ∈ Finset.univ.image S := fun v ↦ Finset.mem_image_of_mem S (Finset.mem_univ v)
  simp only [ensembleMultigraphCondUnbounded_iff, sum_filter_ensembleCount_eq_sum_monoDegSeq S hS,
    sum_filter_ensembleCount_eq_sum_bipartiteDegLeft S hS]
  refine and_congr_right fun _ ↦ ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
  · simpa [sum_bipartiteDegLeft_eq_sum_bipartiteDegRight] using h i j hij
  · simpa [sum_bipartiteDegLeft_eq_sum_bipartiteDegRight] using h i j hij

/-- When all vertex degrees are bounded by `Δ`, `EnsembleMultigraphCondUnbounded S` implies every
stub label lies in `[1, Δ]`, every vertex has degree `0` or lies in `boundedPartitionFinset Δ`,
and `EnsembleMultigraphCond Δ S` holds. -/
theorem ensembleMultigraphCondUnbounded_bounds {n Δ : ℕ} {S : Fin n → StubStar}
    (hdeg : ∀ v, (S v).degree ≤ Δ) (hcond : EnsembleMultigraphCondUnbounded S) :
    (∀ v x, x ∈ (S v).labels → 1 ≤ x ∧ x ≤ Δ) ∧
      (∀ v, (S v).degree = 0 ∨ S v ∈ boundedPartitionFinset Δ) ∧
      EnsembleMultigraphCond Δ S := by
  obtain ⟨heven, hcross⟩ := (ensembleMultigraphCondUnbounded_iff_degSeq S).mp hcond
  have hlab : ∀ v x, x ∈ (S v).labels → 1 ≤ x ∧ x ≤ Δ := by
    intro v x hx
    refine ⟨(S v).labels_pos x hx, ?_⟩
    by_contra hxΔ
    have hx_gt : Δ < x := Nat.lt_of_not_le hxΔ
    have hne : (S v).degree ≠ x := by have := hdeg v; omega
    have hcount_pos : 0 < (S v).count x := by
      rw [StubStar.count_def]; exact Multiset.count_pos.mpr hx
    have hleft_pos : 0 < ∑ u, bipartiteDegLeft (S v).degree x S u := by
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨v, Finset.mem_univ v, by simp [bipartiteDegLeft_apply, hcount_pos]⟩
    have hright_zero : ∑ u, bipartiteDegRight (S v).degree x S u = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne_u : (S u).degree ≠ x := by have := hdeg u; omega
      simp [bipartiteDegRight_apply, hne_u]
    have hcross_v := hcross (S v).degree x hne
    omega
  have hmem : ∀ v, (S v).degree = 0 ∨ S v ∈ boundedPartitionFinset Δ := by
    intro v
    rcases Nat.eq_zero_or_pos (S v).degree with hd0 | hdpos
    · exact Or.inl hd0
    · right
      exact mem_boundedPartitionFinset_iff.mpr
        ⟨hdpos, hdeg v, fun x hx ↦ (hlab v x hx).2⟩
  have hsub : ∀ v, 0 < (S v).degree → S v ∈ boundedPartitionFinset Δ := fun v hv ↦
    (hmem v).resolve_left (by omega)
  refine ⟨hlab, hmem, (ensembleMultigraphCond_iff_degSeq hsub).mpr ?_⟩
  exact ⟨fun i _ ↦ heven i, fun i _ j _ hij ↦ hcross i j hij⟩

/-- Equivalence of `EnsembleLooplessCond Δ S` with `EnsembleMultigraphCond Δ S` plus Hakimi's
dominance inequality on `monoDegSeq i S` for all `1 ≤ i ≤ Δ`. -/
theorem ensembleLooplessCond_iff_degSeq {n Δ : ℕ} {S : Fin n → StubStar}
    (hS : ∀ v, 0 < (S v).degree → S v ∈ boundedPartitionFinset Δ) :
    EnsembleLooplessCond Δ S ↔
      EnsembleMultigraphCond Δ S ∧
      ∀ i ∈ Finset.Icc 1 Δ, ∀ u : Fin n,
        2 * monoDegSeq i S u ≤ ∑ v : Fin n, monoDegSeq i S v := by
  rw [ensembleLooplessCond_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i hi u ↦ ?_, fun h i hi ↦ ?_⟩
  · have hsup := h i hi
    rw [sup_min_one_ensembleCount_eq_sup_monoDegSeq S hS (Finset.mem_Icc.mp hi).1,
      sum_filter_ensembleCount_eq_of_subset S hS (Finset.mem_Icc.mp hi).1 i] at hsup
    have hsum_eq : ∑ v : Fin n, monoDegSeq i S v =
        ∑ v : Fin n, bipartiteDegLeft i i S v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [monoDegSeq_apply, chromaticDeg_self, bipartiteDegLeft_apply]
    have hle : monoDegSeq i S u ≤ Finset.univ.sup (fun v : Fin n ↦ monoDegSeq i S v) :=
      Finset.le_sup (f := fun v : Fin n ↦ monoDegSeq i S v) (Finset.mem_univ u)
    omega
  · rw [sup_min_one_ensembleCount_eq_sup_monoDegSeq S hS (Finset.mem_Icc.mp hi).1,
      sum_filter_ensembleCount_eq_of_subset S hS (Finset.mem_Icc.mp hi).1 i]
    have hsum_eq : ∑ v : Fin n, monoDegSeq i S v =
        ∑ v : Fin n, bipartiteDegLeft i i S v := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [monoDegSeq_apply, chromaticDeg_self, bipartiteDegLeft_apply]
    rw [← hsum_eq]
    have hsup_le : Finset.univ.sup (fun v : Fin n ↦ monoDegSeq i S v) ≤
        (∑ v : Fin n, monoDegSeq i S v) / 2 :=
      Finset.sup_le fun u _ ↦ by have := h i hi u; omega
    omega

/-- Unbounded loopless conditions in terms of `monoDegSeq`. -/
theorem ensembleLooplessCondUnbounded_iff_degSeq {n : ℕ} (S : Fin n → StubStar) :
    EnsembleLooplessCondUnbounded S ↔
      EnsembleMultigraphCondUnbounded S ∧
      ∀ i : ℕ, ∀ u : Fin n, 2 * monoDegSeq i S u ≤ ∑ v : Fin n, monoDegSeq i S v := by
  have hS : ∀ v, S v ∈ Finset.univ.image S := fun v ↦ Finset.mem_image_of_mem S (Finset.mem_univ v)
  rw [ensembleLooplessCondUnbounded_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i u ↦ ?_, fun h i ↦ ?_⟩
  · have hsup := h i
    have hsub : ∀ v, 0 < (S v).degree → S v ∈ Finset.univ.image S := fun v _ ↦ hS v
    by_cases hi0 : i = 0
    · subst hi0
      simp [monoDegSeq_apply, chromaticDeg_self]
    · rw [sup_min_one_ensembleCount_eq_sup_monoDegSeq S hsub (Nat.pos_of_ne_zero hi0),
        sum_filter_ensembleCount_eq_sum_monoDegSeq S hS i] at hsup
      have hle : monoDegSeq i S u ≤ Finset.univ.sup (fun v : Fin n ↦ monoDegSeq i S v) :=
        Finset.le_sup (f := fun v : Fin n ↦ monoDegSeq i S v) (Finset.mem_univ u)
      omega
  · by_cases hi0 : i = 0
    · subst hi0
      calc 2 * ((Finset.univ.image S).filter (fun p ↦ p.degree = 0)).sup
            (fun p ↦ min 1 (ensembleCount S p) * p.count 0)
          = 2 * ((Finset.univ.image S).filter (fun p ↦ p.degree = 0)).sup (fun _ ↦ 0) := by
            congr 1; exact Finset.sup_congr rfl fun p _ ↦ by simp
        _ = 0 := by simp
        _ ≤ _ := Nat.zero_le _
    · have hsub : ∀ v, 0 < (S v).degree → S v ∈ Finset.univ.image S := fun v _ ↦ hS v
      rw [sup_min_one_ensembleCount_eq_sup_monoDegSeq S hsub (Nat.pos_of_ne_zero hi0),
        sum_filter_ensembleCount_eq_sum_monoDegSeq S hS i]
      have hsup_le : Finset.univ.sup (fun v : Fin n ↦ monoDegSeq i S v) ≤
          (∑ v : Fin n, monoDegSeq i S v) / 2 :=
        Finset.sup_le fun u _ ↦ by have := h i u; omega
      omega

end EnsembleConditions

/-! ### 3. Necessity and Sufficiency for Theorem 12 (`theo:multi-simple-realizations`) -/

section RealizationProofs

private theorem count_eq_sum_edgeMultiplicity {n : ℕ} {β : Type*} {G : Graph (Fin n) β}
    {S : Fin n → StubStar} (hG : IsMultigraphEnsembleRealization G S) (v : Fin n) (j : ℕ) :
    (S v).count j = ∑ w ∈ Finset.univ.filter (fun w ↦ (S w).degree = j),
      (if w = v then 2 * G.edgeMultiplicity v v else G.edgeMultiplicity v w) := by
  have hDF := (isMultigraphDFRealization_iff.mp hG.isMultigraphDFRealization)
  have hdeg : ∀ w : Fin n, G.degree w = (S w).degree := hDF.2.2.1
  rw [StubStar.count_def, ← (isMultigraphEnsembleRealization_iff.mp hG).2.2 v,
    count_multigraphStubLabels G v j]
  refine Finset.sum_congr (by ext w; simp [hdeg]) fun _ _ ↦ rfl

private theorem isDegreeRealizable_monoDegSeq {n : ℕ} {β : Type} {G : Graph (Fin n) β}
    {S : Fin n → StubStar} (hG : IsMultigraphEnsembleRealization G S) (i : ℕ) :
    Graph.IsDegreeRealizable (monoDegSeq i S) := by
  let A : Matrix (Fin n) (Fin n) ℕ :=
    Matrix.of fun u w ↦ if (S u).degree = i ∧ (S w).degree = i then G.edgeMultiplicity u w else 0
  have hA : A.IsSymm := by
    ext u w
    simp only [Matrix.transpose_apply, A, Matrix.of_apply, and_comm, G.edgeMultiplicity_symm]
  rw [Graph.isDegreeRealizable_iff]
  refine ⟨Sym2 (Fin n) × ULift.{0} ℕ, multigraphOfSymmMatrix A hA,
    vertexSet_multigraphOfSymmMatrix A hA, finite_edgeSet_multigraphOfSymmMatrix A hA, fun v ↦ ?_⟩
  rw [degree_multigraphOfSymmMatrix A hA v]
  by_cases hvi : (S v).degree = i
  · simp only [monoDegSeq_apply, chromaticDeg_self, hvi, ↓reduceIte]
    rw [count_eq_sum_edgeMultiplicity hG v i]
    have hdiag : A v v = G.edgeMultiplicity v v := by simp [A, hvi]
    have herase : ∑ w ∈ Finset.univ.erase v, A v w =
        ∑ w ∈ (Finset.univ.filter (fun w ↦ (S w).degree = i)).erase v,
          (if w = v then 2 * G.edgeMultiplicity v v else G.edgeMultiplicity v w) := by
      have hsub : Finset.filter (fun w ↦ (S w).degree = i) (Finset.univ.erase v) =
          (Finset.univ.filter (fun w ↦ (S w).degree = i)).erase v := by
        ext w; simp [and_comm]
      have hzero : ∑ w ∈ Finset.univ.erase v, A v w =
          ∑ w ∈ Finset.filter (fun w ↦ (S w).degree = i) (Finset.univ.erase v), A v w :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot ↦ by
          have hwi : (S w).degree ≠ i := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hw, h⟩)
          simp [A, hvi, hwi]).symm
      rw [hzero, hsub]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwne : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwi : (S w).degree = i := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
      simp [A, hvi, hwi, hwne]
    rw [hdiag, herase]
    have hmem : v ∈ Finset.univ.filter (fun w ↦ (S w).degree = i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvi⟩
    have hsplit := Finset.add_sum_erase (Finset.univ.filter (fun w ↦ (S w).degree = i))
      (fun w ↦ if w = v then 2 * G.edgeMultiplicity v v else G.edgeMultiplicity v w) hmem
    simpa only [↓reduceIte] using hsplit
  · simp [A, hvi, monoDegSeq_apply, chromaticDeg_self]

private theorem isLooplessDegreeRealizable_monoDegSeq {n : ℕ} {β : Type} {G : Graph (Fin n) β}
    {S : Fin n → StubStar} (hL : G.Loopless) (hG : IsMultigraphEnsembleRealization G S) (i : ℕ) :
    Graph.IsLooplessDegreeRealizable (monoDegSeq i S) := by
  let A : Matrix (Fin n) (Fin n) ℕ :=
    Matrix.of fun u w ↦ if (S u).degree = i ∧ (S w).degree = i then G.edgeMultiplicity u w else 0
  have hA : A.IsSymm := by
    ext u w
    simp only [Matrix.transpose_apply, A, Matrix.of_apply, and_comm, G.edgeMultiplicity_symm]
  have hA0 : ∀ v : Fin n, A v v = 0 := fun v ↦ by
    have : G.Loopless := hL
    have hlink0 : G.linkEdgeSet v v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
      hL.not_isLoopAt e v (Graph.isLink_self_iff.mp ((Graph.mem_linkEdgeSet_iff G v v e).mp he))
    simp [A, Graph.edgeMultiplicity_def, hlink0]
  rw [Graph.isLooplessDegreeRealizable_iff_exists]
  refine ⟨Sym2 (Fin n) × ULift.{0} ℕ, multigraphOfSymmMatrix A hA,
    vertexSet_multigraphOfSymmMatrix A hA, finite_edgeSet_multigraphOfSymmMatrix A hA,
    (loopless_multigraphOfSymmMatrix_iff A hA).mpr hA0, fun v ↦ ?_⟩
  rw [degree_multigraphOfSymmMatrix A hA v]
  by_cases hvi : (S v).degree = i
  · simp only [monoDegSeq_apply, chromaticDeg_self, hvi, ↓reduceIte]
    rw [count_eq_sum_edgeMultiplicity hG v i]
    have hdiag : A v v = G.edgeMultiplicity v v := by simp [A, hvi]
    have herase : ∑ w ∈ Finset.univ.erase v, A v w =
        ∑ w ∈ (Finset.univ.filter (fun w ↦ (S w).degree = i)).erase v,
          (if w = v then 2 * G.edgeMultiplicity v v else G.edgeMultiplicity v w) := by
      have hsub : Finset.filter (fun w ↦ (S w).degree = i) (Finset.univ.erase v) =
          (Finset.univ.filter (fun w ↦ (S w).degree = i)).erase v := by
        ext w; simp [and_comm]
      have hzero : ∑ w ∈ Finset.univ.erase v, A v w =
          ∑ w ∈ Finset.filter (fun w ↦ (S w).degree = i) (Finset.univ.erase v), A v w :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot ↦ by
          have hwi : (S w).degree ≠ i := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hw, h⟩)
          simp [A, hvi, hwi]).symm
      rw [hzero, hsub]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwne : w ≠ v := (Finset.mem_erase.mp hw).1
      have hwi : (S w).degree = i := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
      simp [A, hvi, hwi, hwne]
    rw [hdiag, herase]
    have hmem : v ∈ Finset.univ.filter (fun w ↦ (S w).degree = i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvi⟩
    have hsplit := Finset.add_sum_erase (Finset.univ.filter (fun w ↦ (S w).degree = i))
      (fun w ↦ if w = v then 2 * G.edgeMultiplicity v v else G.edgeMultiplicity v w) hmem
    simpa only [↓reduceIte] using hsplit
  · simp [A, hvi, monoDegSeq_apply, chromaticDeg_self]

private theorem multigraph_necessity {n : ℕ} {S : Fin n → StubStar}
    (h : IsMultigraphEnsembleRealizable S) : EnsembleMultigraphCondUnbounded S := by
  obtain ⟨β, G, hG⟩ := isMultigraphEnsembleRealizable_iff.mp h
  rw [ensembleMultigraphCondUnbounded_iff_degSeq]
  refine ⟨fun i ↦ (Graph.isDegreeRealizable_iff_even _).mp (isDegreeRealizable_monoDegSeq hG i),
    fun i j hij ↦ ?_⟩
  have hL : ∑ v : Fin n, bipartiteDegLeft i j S v =
      ∑ v ∈ Finset.univ.filter (fun v ↦ (S v).degree = i), (S v).count j := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [bipartiteDegLeft_apply]
  have hR : ∑ w : Fin n, bipartiteDegRight i j S w =
      ∑ w ∈ Finset.univ.filter (fun w ↦ (S w).degree = j), (S w).count i := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [bipartiteDegRight_apply]
  rw [hL, hR]
  simp_rw [count_eq_sum_edgeMultiplicity hG]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have hvi : (S v).degree = i := (Finset.mem_filter.mp hv).2
  have hwj : (S w).degree = j := (Finset.mem_filter.mp hw).2
  have hvw : v ≠ w := fun h ↦ hij (hvi.symm.trans ((congrArg (fun x ↦ (S x).degree) h).trans hwj))
  simp [hvw, hvw.symm, G.edgeMultiplicity_symm]

private theorem loopless_necessity {n : ℕ} {S : Fin n → StubStar}
    (h : IsLooplessEnsembleRealizable S) : EnsembleLooplessCondUnbounded S := by
  obtain ⟨β, G, hL, hG⟩ := isLooplessEnsembleRealizable_iff.mp h
  rw [ensembleLooplessCondUnbounded_iff_degSeq]
  exact ⟨multigraph_necessity (isMultigraphEnsembleRealizable_iff.mpr ⟨β, G, hG⟩),
    fun i ↦ ((Graph.isLooplessDegreeRealizable_iff _).mp
      (isLooplessDegreeRealizable_monoDegSeq hL hG i)).2⟩

private theorem isBipartiteGraphical_bipartiteDeg_of_simple {n : ℕ} {G : SimpleGraph (Fin n)}
    {S : Fin n → StubStar} (hG : IsSimpleEnsembleRealization G S) (i j : ℕ) :
    SimpleGraph.IsBipartiteGraphical (bipartiteDegLeft i j S) (bipartiteDegRight i j S) := by
  classical
  rw [SimpleGraph.isBipartiteGraphical_iff_exists_isZeroOneValued]
  let A : Matrix (Fin n) (Fin n) ℕ :=
    Matrix.of fun u w ↦ if G.Adj u w ∧ (S u).degree = i ∧ (S w).degree = j then 1 else 0
  have hcount : ∀ u : Fin n, ∀ k : ℕ, (S u).count k =
      (Finset.univ.filter fun w : Fin n ↦ G.Adj u w ∧ (S w).degree = k).card := by
    intro u k
    have hc := congrArg (Multiset.count k) (isSimpleEnsembleRealization_iff.mp hG u)
    rw [← StubStar.count_def, simpleStubLabels_def, Multiset.count_map] at hc
    rw [← hc, ← Finset.filter_val, ← Finset.card_def]
    congr 1; ext w
    simp [SimpleGraph.mem_neighborSet, hG.ncard_neighborSet_eq, eq_comm]
  refine ⟨A, fun u w ↦ by simp only [A, Matrix.of_apply]; split_ifs <;> simp, ?_, ?_⟩
  · ext u
    rw [Matrix.rowSum_apply, bipartiteDegLeft_apply]
    by_cases hui : (S u).degree = i
    · simp only [hui, ↓reduceIte]
      rw [hcount u j, Finset.card_filter]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [A, hui]
    · simp only [hui, ↓reduceIte]
      exact Finset.sum_eq_zero fun w _ ↦ by simp [A, hui]
  · ext w
    rw [Matrix.colSum_apply, bipartiteDegRight_apply]
    by_cases hwj : (S w).degree = j
    · simp only [hwj, ↓reduceIte]
      rw [hcount w i, Finset.card_filter]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [A, hwj, G.adj_comm]
    · simp only [hwj, ↓reduceIte]
      exact Finset.sum_eq_zero fun u _ ↦ by simp [A, hwj]

private theorem simple_necessity {n Δ : ℕ} {S : Fin n → StubStar}
    (hG : IsSimpleEnsembleRealizable S) : EnsembleSimpleCondUnbounded Δ S := by
  obtain ⟨G, hG⟩ := isSimpleEnsembleRealizable_iff.mp hG
  have hmulti : EnsembleMultigraphCondUnbounded S := by
    obtain ⟨β, H, _, hH⟩ := (isSimpleEnsembleRealizable_iff_graphSimple S).mp
      (isSimpleEnsembleRealizable_iff.mpr ⟨G, hG⟩)
    exact multigraph_necessity (isMultigraphEnsembleRealizable_iff.mpr ⟨β, H, hH⟩)
  refine ⟨hmulti, fun i _ k _ ↦ ?_, fun i _ j _ _ k hk ↦ ?_⟩
  · have hgi : SimpleGraph.IsGraphical (monoDegSeq i S) :=
      ⟨monoSimpleSubgraph G i i, fun v ↦ by
        rw [simpleDeg_monoSimpleSubgraph_of_realization hG i i v, monoDegSeq_apply]⟩
    have hgi' : SimpleGraph.IsGraphical (monoDegSeq i S ∘ Tuple.sortDesc (monoDegSeq i S)) :=
      (SimpleGraph.isGraphical_comp_equiv
        (Tuple.sortDesc (monoDegSeq i S)) (monoDegSeq i S)).mpr hgi
    exact hgi'.isErdosGallaiPrefix k
  · have hbip := isBipartiteGraphical_bipartiteDeg_of_simple hG i j
    exact ((SimpleGraph.isBipartiteGraphical_iff_galeRyser_forall _ _).mp hbip).2 k
      (Finset.mem_Icc.mp hk).1

private theorem exists_matrix_rowSum_colSum {m n : ℕ} :
    ∀ (T : ℕ) (r : Fin m → ℕ) (c : Fin n → ℕ),
      ∑ u, r u = T → ∑ w, c w = T →
      ∃ B : Matrix (Fin m) (Fin n) ℕ,
        (∀ u w, B u w ≠ 0 → r u ≠ 0 ∧ c w ≠ 0) ∧
        (∀ u, ∑ w, B u w = r u) ∧
        (∀ w, ∑ u, B u w = c w)
  | 0, r, c, hr, hc =>
      ⟨0, fun _ _ h ↦ absurd rfl h,
        fun u ↦ by simp [Finset.sum_eq_zero_iff.mp hr u (Finset.mem_univ u)],
        fun w ↦ by simp [Finset.sum_eq_zero_iff.mp hc w (Finset.mem_univ w)]⟩
  | T + 1, r, c, hr, hc => by
      classical
      obtain ⟨u₀, _, hu₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ u, r u ≠ 0)
      obtain ⟨w₀, _, hw₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ w, c w ≠ 0)
      let r' : Fin m → ℕ := Function.update r u₀ (r u₀ - 1)
      let c' : Fin n → ℕ := Function.update c w₀ (c w₀ - 1)
      have hr' : ∑ u, r' u = T := by
        have h1 := Finset.add_sum_erase Finset.univ r' (Finset.mem_univ u₀)
        have h2 := Finset.add_sum_erase Finset.univ r (Finset.mem_univ u₀)
        have hrest : ∑ u ∈ Finset.univ.erase u₀, r' u = ∑ u ∈ Finset.univ.erase u₀, r u :=
          Finset.sum_congr rfl fun u hu ↦ Function.update_of_ne (Finset.mem_erase.mp hu).1 _ _
        have hself : r' u₀ = r u₀ - 1 := Function.update_self u₀ (r u₀ - 1) r
        omega
      have hc' : ∑ w, c' w = T := by
        have h1 := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ w₀)
        have h2 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ w₀)
        have hrest : ∑ w ∈ Finset.univ.erase w₀, c' w = ∑ w ∈ Finset.univ.erase w₀, c w :=
          Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.mem_erase.mp hw).1 _ _
        have hself : c' w₀ = c w₀ - 1 := Function.update_self w₀ (c w₀ - 1) c
        omega
      obtain ⟨B', hsupp', hrow', hcol'⟩ := exists_matrix_rowSum_colSum T r' c' hr' hc'
      let B : Matrix (Fin m) (Fin n) ℕ :=
        Matrix.of fun u w ↦ B' u w + if u = u₀ ∧ w = w₀ then 1 else 0
      refine ⟨B, fun u w huw ↦ ?_, fun u ↦ ?_, fun w ↦ ?_⟩
      · simp only [B, Matrix.of_apply] at huw
        by_cases h0 : u = u₀ ∧ w = w₀
        · exact ⟨h0.1 ▸ hu₀, h0.2 ▸ hw₀⟩
        · simp only [h0, ↓reduceIte, add_zero] at huw
          obtain ⟨hru', hcw'⟩ := hsupp' u w huw
          refine ⟨fun h0' ↦ hru' ?_, fun h0' ↦ hcw' ?_⟩
          · rcases eq_or_ne u u₀ with rfl | hu <;> simp [r', *]
          · rcases eq_or_ne w w₀ with rfl | hw <;> simp [c', *]
      · simp only [B, Matrix.of_apply, Finset.sum_add_distrib, hrow' u]
        rcases eq_or_ne u u₀ with rfl | hu
        · simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, r',
            Function.update_self]
          omega
        · simp [r', hu]
      · simp only [B, Matrix.of_apply, Finset.sum_add_distrib, hcol' w]
        rcases eq_or_ne w w₀ with rfl | hw
        · simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, c',
            Function.update_self]
          omega
        · simp [c', hw]

private theorem sum_matrix_apply {α β R ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → Matrix α β R) (a : α) (b : β) : (∑ x ∈ s, f x) a b = ∑ x ∈ s, f x a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx]

private def strictColorPairs (Δ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 Δ ×ˢ Finset.Icc 1 Δ).filter (fun p ↦ p.1 < p.2)

private theorem realize_of_block_matrices {n Δ : ℕ} {S : Fin n → StubStar}
    (hdeg : ∀ v, (S v).degree ≤ Δ) (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ)
    (D_mat : ℕ → Matrix (Fin n) (Fin n) ℕ)
    (hD_symm : ∀ i ∈ Finset.Icc 1 Δ, (D_mat i).IsSymm)
    (hD_supp : ∀ i ∈ Finset.Icc 1 Δ, ∀ u w, D_mat i u w ≠ 0 → (S u).degree = i ∧ (S w).degree = i)
    (hD_deg : ∀ i ∈ Finset.Icc 1 Δ, ∀ v,
      2 * D_mat i v v + ∑ w ∈ Finset.univ.erase v, D_mat i v w = monoDegSeq i S v)
    (B_mat : ℕ → ℕ → Matrix (Fin n) (Fin n) ℕ)
    (hB_supp : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i < j →
      ∀ u w, B_mat i j u w ≠ 0 → (S u).degree = i ∧ (S w).degree = j)
    (hB_row : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i < j →
      ∀ u, ∑ w, B_mat i j u w = bipartiteDegLeft i j S u)
    (hB_col : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i < j →
      ∀ w, ∑ u, B_mat i j u w = bipartiteDegRight i j S w) :
    ∃ (A : Matrix (Fin n) (Fin n) ℕ) (hA : A.IsSymm),
      IsMultigraphEnsembleRealization (multigraphOfSymmMatrix A hA) S ∧
      ((∀ i ∈ Finset.Icc 1 Δ, ∀ v, D_mat i v v = 0) → ∀ v, A v v = 0) ∧
      ((∀ i ∈ Finset.Icc 1 Δ, ∀ u w, D_mat i u w ≤ 1) →
        (∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i < j → ∀ u w, B_mat i j u w ≤ 1) →
        ∀ u w, A u w ≤ 1) := by
  let A : Matrix (Fin n) (Fin n) ℕ :=
    (∑ i ∈ Finset.Icc 1 Δ, D_mat i) +
      (∑ p ∈ strictColorPairs Δ, (B_mat p.1 p.2 + (B_mat p.1 p.2)ᵀ))
  have hA : A.IsSymm := by
    ext u w
    simp only [A, Matrix.transpose_apply, Matrix.add_apply, sum_matrix_apply]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi ↦ by simpa using congrFun (congrFun (hD_symm i hi) u) w)
      (Finset.sum_congr rfl fun p _ ↦ by simp [add_comm])
  have hA_zero : ∀ u w, ((S u).degree ∉ Finset.Icc 1 Δ ∨ (S w).degree ∉ Finset.Icc 1 Δ) →
      A u w = 0 := by
    intro u w hout
    simp only [A, Matrix.add_apply, sum_matrix_apply]
    have h1 : ∑ i ∈ Finset.Icc 1 Δ, D_mat i u w = 0 := Finset.sum_eq_zero fun i hi ↦ by
      by_contra hne
      obtain ⟨hu, hw⟩ := hD_supp i hi u w hne
      rcases hout with h | h <;> exact h (by simp [hu, hw, Finset.mem_Icc.mp hi])
    have h2 : ∑ p ∈ strictColorPairs Δ, (B_mat p.1 p.2 u w + B_mat p.1 p.2 w u) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        obtain ⟨⟨hp1, hp2⟩, hlt⟩ : (p.1 ∈ Finset.Icc 1 Δ ∧ p.2 ∈ Finset.Icc 1 Δ) ∧ p.1 < p.2 := by
          simpa [strictColorPairs, Finset.mem_filter, Finset.mem_product] using hp
        have ha : B_mat p.1 p.2 u w = 0 := by
          by_contra hne
          obtain ⟨hu, hw⟩ := hB_supp p.1 hp1 p.2 hp2 hlt u w hne
          rcases hout with h | h <;>
            exact h (by simp [hu, hw, Finset.mem_Icc.mp hp1, Finset.mem_Icc.mp hp2])
        have hb : B_mat p.1 p.2 w u = 0 := by
          by_contra hne
          obtain ⟨hw, hu⟩ := hB_supp p.1 hp1 p.2 hp2 hlt w u hne
          rcases hout with h | h <;>
            exact h (by simp [hu, hw, Finset.mem_Icc.mp hp1, Finset.mem_Icc.mp hp2])
        simp [ha, hb]
    simp [h1, h2]
  have hA_diag_block : ∀ i ∈ Finset.Icc 1 Δ, ∀ u w,
      (S u).degree = i → (S w).degree = i → A u w = D_mat i u w := by
    intro i hi u w hu hw
    simp only [A, Matrix.add_apply, sum_matrix_apply]
    have h1 : ∑ m ∈ Finset.Icc 1 Δ, D_mat m u w = D_mat i u w := by
      rw [Finset.sum_eq_single i]
      · intro m hm hmi
        by_contra hne
        exact hmi ((hD_supp m hm u w hne).1.symm.trans hu)
      · intro hnot; exact absurd hi hnot
    have h2 : ∑ p ∈ strictColorPairs Δ, (B_mat p.1 p.2 u w + B_mat p.1 p.2 w u) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        have hp' := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp'.1
        have ha : B_mat p.1 p.2 u w = 0 := by
          by_contra hne
          obtain ⟨hu', hw'⟩ := hB_supp p.1 hp1 p.2 hp2 hp'.2 u w hne
          omega
        have hb : B_mat p.1 p.2 w u = 0 := by
          by_contra hne
          obtain ⟨hw', hu'⟩ := hB_supp p.1 hp1 p.2 hp2 hp'.2 w u hne
          omega
        simp [ha, hb]
    simp [h1, h2]
  have hA_off_lt : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i < j → ∀ u w,
      (S u).degree = i → (S w).degree = j → A u w = B_mat i j u w := by
    intro i hi j hj hij u w hu hw
    simp only [A, Matrix.add_apply, sum_matrix_apply]
    have h1 : ∑ m ∈ Finset.Icc 1 Δ, D_mat m u w = 0 := Finset.sum_eq_zero fun m hm ↦ by
      by_contra hne
      obtain ⟨hu', hw'⟩ := hD_supp m hm u w hne
      omega
    have hp_mem : (i, j) ∈ strictColorPairs Δ :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩
    have hb_self : B_mat i j w u = 0 := by
      by_contra hne
      obtain ⟨hw', hu'⟩ := hB_supp i hi j hj hij w u hne
      omega
    have h2 : ∑ p ∈ strictColorPairs Δ,
        (B_mat p.1 p.2 u w + B_mat p.1 p.2 w u) = B_mat i j u w := by
      rw [Finset.sum_eq_single_of_mem (i, j) hp_mem]
      · simp [hb_self]
      · intro p hp hpne
        have hp' := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp'.1
        have ha : B_mat p.1 p.2 u w = 0 := by
          by_contra hne
          obtain ⟨hu', hw'⟩ := hB_supp p.1 hp1 p.2 hp2 hp'.2 u w hne
          exact hpne (Prod.ext (hu'.symm.trans hu) (hw'.symm.trans hw))
        have hb : B_mat p.1 p.2 w u = 0 := by
          by_contra hne
          obtain ⟨hw', hu'⟩ := hB_supp p.1 hp1 p.2 hp2 hp'.2 w u hne
          omega
        simp [ha, hb]
    simp [h1, h2]
  let G := multigraphOfSymmMatrix A hA
  have hslice : ∀ v : Fin n, ∀ k : ℕ,
      (∑ w ∈ Finset.univ.filter (fun w ↦ (S w).degree = k),
        if w = v then 2 * A v v else A v w) = (S v).count k := by
    intro v k
    by_cases hv0 : (S v).degree = 0
    · have hvempty : S v = StubStar.empty := StubStar.degree_eq_zero_iff.mp hv0
      have hout : (S v).degree ∉ Finset.Icc 1 Δ := by simp [hv0]
      rw [hvempty, StubStar.count_empty]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      split_ifs <;> simp [hA_zero v _ (Or.inl hout)]
    · have hvi_mem : (S v).degree ∈ Finset.Icc 1 Δ := Finset.mem_Icc.mpr ⟨by omega, hdeg v⟩
      by_cases hk_mem : k ∈ Finset.Icc 1 Δ
      · rcases lt_trichotomy (S v).degree k with hlt | heq | hgt
        · have hrow := hB_row (S v).degree hvi_mem k hk_mem hlt v
          simp only [bipartiteDegLeft_apply, ↓reduceIte] at hrow
          rw [← hrow, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hwk : (S w).degree = k
          · have hwv : w ≠ v := fun h ↦ by subst h; omega
            simp only [hwk, hwv, ↓reduceIte]
            exact hA_off_lt (S v).degree hvi_mem k hk_mem hlt v w rfl hwk
          · simp only [hwk, ↓reduceIte]
            by_contra hne
            exact hwk (hB_supp (S v).degree hvi_mem k hk_mem hlt v w (Ne.symm hne)).2
        · have hdv := hD_deg k hk_mem v
          simp only [monoDegSeq_apply, chromaticDeg_self, heq, ↓reduceIte] at hdv
          have herase_eq : ∑ w ∈ Finset.univ.erase v, D_mat k v w =
              ∑ w ∈ (Finset.univ.filter (fun w ↦ (S w).degree = k)).erase v, A v w := by
            have hsub : Finset.filter (fun w ↦ (S w).degree = k) (Finset.univ.erase v) =
                (Finset.univ.filter (fun w ↦ (S w).degree = k)).erase v := by
              ext w; simp [and_comm]
            have hzero : ∑ w ∈ Finset.univ.erase v, D_mat k v w =
                ∑ w ∈ Finset.filter (fun w ↦ (S w).degree = k) (Finset.univ.erase v),
                  D_mat k v w :=
              (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot ↦ by
                have hwk : (S w).degree ≠ k := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hw, h⟩)
                by_contra hne
                exact hwk (hD_supp k hk_mem v w hne).2).symm
            rw [hzero, hsub]
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            have hwk : (S w).degree = k := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
            exact (hA_diag_block k hk_mem v w heq hwk).symm
          have hmem : v ∈ Finset.univ.filter (fun w ↦ (S w).degree = k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩
          have hsplit := Finset.add_sum_erase (Finset.univ.filter (fun w ↦ (S w).degree = k))
            (fun w ↦ if w = v then 2 * A v v else A v w) hmem
          simp only [↓reduceIte] at hsplit
          have herase2 :
              ∑ w ∈ (Finset.univ.filter (fun w ↦ (S w).degree = k)).erase v,
                (if w = v then 2 * A v v else A v w) =
              ∑ w ∈ (Finset.univ.filter (fun w ↦ (S w).degree = k)).erase v, A v w :=
            Finset.sum_congr rfl fun w hw ↦ by simp [(Finset.mem_erase.mp hw).1]
          rw [hsplit.symm, herase2, ← herase_eq, hA_diag_block k hk_mem v v heq heq, hdv]
        · have hcol := hB_col k hk_mem (S v).degree hvi_mem hgt v
          simp only [bipartiteDegRight_apply, ↓reduceIte] at hcol
          rw [← hcol, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hwk : (S w).degree = k
          · have hwv : w ≠ v := fun h ↦ by subst h; omega
            have hsym := congrFun (congrFun hA v) w
            simp only [Matrix.transpose_apply] at hsym
            simp only [hwk, hwv, ↓reduceIte]
            rw [← hsym]
            exact hA_off_lt k hk_mem (S v).degree hvi_mem hgt w v hwk rfl
          · simp only [hwk, ↓reduceIte]
            by_contra hne
            exact hwk (hB_supp k hk_mem (S v).degree hvi_mem hgt w v (Ne.symm hne)).1
      · have hcount0 : (S v).count k = 0 := by
          rw [StubStar.count_def, Multiset.count_eq_zero]
          intro hmem
          have hk1 := (S v).labels_pos k hmem
          have hk2 := hlab v k hmem
          exact hk_mem (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
        rw [hcount0]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        have hwk : (S w).degree = k := (Finset.mem_filter.mp hw).2
        have hwout : (S w).degree ∉ Finset.Icc 1 Δ := hwk.symm ▸ hk_mem
        split_ifs with hwv
        · subst hwv; simp [hA_zero w w (Or.inr hwout)]
        · exact hA_zero v w (Or.inr hwout)
  have hdegG : ∀ v : Fin n, G.degree v = (S v).degree := fun v ↦ by
    rw [degree_multigraphOfSymmMatrix A hA v]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 0 Δ)
      (g := fun w : Fin n ↦ (S w).degree)
      (fun w _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, hdeg w⟩)
      (fun w ↦ if w = v then 2 * A v v else A v w)
    rw [← Finset.add_sum_erase Finset.univ
      (fun w ↦ if w = v then 2 * A v v else A v w) (Finset.mem_univ v)] at hfib
    simp only [↓reduceIte] at hfib
    have herase : ∑ w ∈ Finset.univ.erase v, (if w = v then 2 * A v v else A v w) =
        ∑ w ∈ Finset.univ.erase v, A v w :=
      Finset.sum_congr rfl fun w hw ↦ by simp [(Finset.mem_erase.mp hw).1]
    rw [herase] at hfib
    rw [← hfib]
    simp_rw [hslice v]
    have hIcc : Finset.Icc 0 Δ = insert 0 (Finset.Icc 1 Δ) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), StubStar.count_zero, zero_add,
      (S v).sum_count_eq_degree (hlab v)]
  refine ⟨A, hA, isMultigraphEnsembleRealization_iff.mpr
    ⟨vertexSet_multigraphOfSymmMatrix A hA, finite_edgeSet_multigraphOfSymmMatrix A hA,
      fun v ↦ ?_⟩, fun h0 v ↦ ?_, fun hD1 hB1 u w ↦ ?_⟩
  · refine Multiset.ext.mpr fun k ↦ ?_
    rw [← StubStar.count_def, ← hslice v k, count_multigraphStubLabels G v k]
    refine Finset.sum_congr (by ext w; simp [hdegG]) fun w _ ↦ ?_
    simp [G, edgeMultiplicity_multigraphOfSymmMatrix]
  · by_cases hv0 : (S v).degree ∈ Finset.Icc 1 Δ
    · rw [hA_diag_block (S v).degree hv0 v v rfl rfl]
      exact h0 (S v).degree hv0 v
    · exact hA_zero v v (Or.inl hv0)
  · by_cases hout : (S u).degree ∉ Finset.Icc 1 Δ ∨ (S w).degree ∉ Finset.Icc 1 Δ
    · rw [hA_zero u w hout]; exact Nat.zero_le 1
    · push Not at hout
      rcases lt_trichotomy (S u).degree (S w).degree with hlt | heq | hgt
      · rw [hA_off_lt (S u).degree hout.1 (S w).degree hout.2 hlt u w rfl rfl]
        exact hB1 (S u).degree hout.1 (S w).degree hout.2 hlt u w
      · rw [hA_diag_block (S u).degree hout.1 u w rfl heq.symm]
        exact hD1 (S u).degree hout.1 u w
      · have hsym := congrFun (congrFun hA u) w
        simp only [Matrix.transpose_apply] at hsym
        rw [← hsym, hA_off_lt (S w).degree hout.2 (S u).degree hout.1 hgt w u rfl rfl]
        exact hB1 (S w).degree hout.2 (S u).degree hout.1 hgt w u

private theorem multigraph_diag_block_of_degree_eq {n : ℕ} {S : Fin n → StubStar} {i : ℕ}
    (heven : Even (∑ v, monoDegSeq i S v)) :
    ∃ M : Matrix (Fin n) (Fin n) ℕ,
      M.IsSymm ∧ (∀ u w, M u w ≠ 0 → (S u).degree = i ∧ (S w).degree = i) ∧
      (∀ v, 2 * M v v + ∑ w ∈ Finset.univ.erase v, M v w = monoDegSeq i S v) := by
  classical
  obtain ⟨β, H, _, hE, hH⟩ :=
    (Graph.isDegreeRealizable_iff (monoDegSeq i S)).mp
      ((Graph.isDegreeRealizable_iff_even (monoDegSeq i S)).mpr heven)
  let M : Matrix (Fin n) (Fin n) ℕ :=
    Matrix.of fun u w ↦ if (S u).degree = i ∧ (S w).degree = i then H.edgeMultiplicity u w else 0
  have hM : M.IsSymm := by
    ext u w
    simp only [Matrix.transpose_apply, M, Matrix.of_apply, and_comm, H.edgeMultiplicity_symm]
  refine ⟨M, hM, fun u w huw ↦ ?_, fun v ↦ ?_⟩
  · simp only [M, Matrix.of_apply] at huw; by_contra hnot; simp [hnot] at huw
  · by_cases hvi : (S v).degree = i
    · have hH_eq : ∀ w : Fin n, M v w = H.edgeMultiplicity v w := fun w ↦ by
        by_cases hwi : (S w).degree = i
        · simp [M, hvi, hwi]
        · simp only [M, Matrix.of_apply, hvi, hwi, and_false, ↓reduceIte]
          have hdegw : H.degree w = 0 := by
            rw [hH w]; simp [monoDegSeq_apply, chromaticDeg_self, hwi]
          rw [degree_eq_two_mul_edgeMultiplicity_add_sum hE w] at hdegw
          by_cases hwv : w = v
          · subst hwv; omega
          · have hle : H.edgeMultiplicity w v ≤ ∑ u ∈ Finset.univ.erase w, H.edgeMultiplicity w u :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_erase.mpr ⟨Ne.symm hwv, Finset.mem_univ v⟩)
            rw [H.edgeMultiplicity_symm] at hle; omega
      rw [hH_eq v, Finset.sum_congr rfl fun w _ ↦ hH_eq w,
        ← degree_eq_two_mul_edgeMultiplicity_add_sum hE v, hH v]
    · simp [M, hvi, monoDegSeq_apply, chromaticDeg_self]

private theorem loopless_diag_block_of_degree_eq {n : ℕ} {S : Fin n → StubStar} {i : ℕ}
    (hdom : Even (∑ v, monoDegSeq i S v) ∧ ∀ u, 2 * monoDegSeq i S u ≤ ∑ v, monoDegSeq i S v) :
    ∃ M : Matrix (Fin n) (Fin n) ℕ,
      M.IsSymm ∧ (∀ u w, M u w ≠ 0 → (S u).degree = i ∧ (S w).degree = i) ∧
      (∀ v, 2 * M v v + ∑ w ∈ Finset.univ.erase v, M v w = monoDegSeq i S v) ∧
      (∀ v, M v v = 0) := by
  classical
  obtain ⟨β, H, _, hE, hL, hH⟩ :=
    (Graph.isLooplessDegreeRealizable_iff_exists (monoDegSeq i S)).mp
      ((Graph.isLooplessDegreeRealizable_iff (monoDegSeq i S)).mpr hdom)
  have : H.Loopless := hL
  let M : Matrix (Fin n) (Fin n) ℕ :=
    Matrix.of fun u w ↦ if (S u).degree = i ∧ (S w).degree = i then H.edgeMultiplicity u w else 0
  have hM : M.IsSymm := by
    ext u w
    simp only [Matrix.transpose_apply, M, Matrix.of_apply, and_comm, H.edgeMultiplicity_symm]
  refine ⟨M, hM, fun u w huw ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · simp only [M, Matrix.of_apply] at huw; by_contra hnot; simp [hnot] at huw
  · by_cases hvi : (S v).degree = i
    · have hH_eq : ∀ w : Fin n, M v w = H.edgeMultiplicity v w := fun w ↦ by
        by_cases hwi : (S w).degree = i
        · simp [M, hvi, hwi]
        · simp only [M, Matrix.of_apply, hvi, hwi, and_false, ↓reduceIte]
          have hdegw : H.degree w = 0 := by
            rw [hH w]; simp [monoDegSeq_apply, chromaticDeg_self, hwi]
          rw [degree_eq_two_mul_edgeMultiplicity_add_sum hE w] at hdegw
          by_cases hwv : w = v
          · subst hwv; omega
          · have hle : H.edgeMultiplicity w v ≤ ∑ u ∈ Finset.univ.erase w, H.edgeMultiplicity w u :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_erase.mpr ⟨Ne.symm hwv, Finset.mem_univ v⟩)
            rw [H.edgeMultiplicity_symm] at hle; omega
      rw [hH_eq v, Finset.sum_congr rfl fun w _ ↦ hH_eq w,
        ← degree_eq_two_mul_edgeMultiplicity_add_sum hE v, hH v]
    · simp [M, hvi, monoDegSeq_apply, chromaticDeg_self]
  · have hlink0 : H.linkEdgeSet v v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
      hL.not_isLoopAt e v (Graph.isLink_self_iff.mp ((Graph.mem_linkEdgeSet_iff H v v e).mp he))
    simp [M, Graph.edgeMultiplicity_def, hlink0]

private theorem multigraph_bipartite_block {n Δ : ℕ} {S : Fin n → StubStar}
    (hcross : ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i ≠ j →
      ∑ v, bipartiteDegLeft i j S v = ∑ v, bipartiteDegRight i j S v) :
    ∃ B_mat : ℕ → ℕ → Matrix (Fin n) (Fin n) ℕ,
      ∀ i ∈ Finset.Icc 1 Δ, ∀ j ∈ Finset.Icc 1 Δ, i < j →
        (∀ u w, B_mat i j u w ≠ 0 → (S u).degree = i ∧ (S w).degree = j) ∧
        (∀ u, ∑ w, B_mat i j u w = bipartiteDegLeft i j S u) ∧
        (∀ w, ∑ u, B_mat i j u w = bipartiteDegRight i j S w) := by
  classical
  have hexB : ∀ i j : ℕ, ∃ B : Matrix (Fin n) (Fin n) ℕ,
      (i ∈ Finset.Icc 1 Δ ∧ j ∈ Finset.Icc 1 Δ ∧ i < j) →
        (∀ u w, B u w ≠ 0 → (S u).degree = i ∧ (S w).degree = j) ∧
        (∀ u, ∑ w, B u w = bipartiteDegLeft i j S u) ∧
        (∀ w, ∑ u, B u w = bipartiteDegRight i j S w) := fun i j ↦ by
    by_cases hij : i ∈ Finset.Icc 1 Δ ∧ j ∈ Finset.Icc 1 Δ ∧ i < j
    · obtain ⟨B, hsupp, hrow, hcol⟩ := exists_matrix_rowSum_colSum
        (∑ u, bipartiteDegLeft i j S u) (bipartiteDegLeft i j S) (bipartiteDegRight i j S) rfl
        (hcross i hij.1 j hij.2.1 (ne_of_lt hij.2.2)).symm
      refine ⟨B, fun _ ↦ ⟨fun u w huw ↦ ?_, hrow, hcol⟩⟩
      obtain ⟨hru, hcw⟩ := hsupp u w huw
      exact ⟨by by_contra hne; exact hru (by simp [bipartiteDegLeft_apply, hne]),
        by by_contra hne; exact hcw (by simp [bipartiteDegRight_apply, hne])⟩
    · exact ⟨0, fun h ↦ absurd h hij⟩
  choose B_mat hB using hexB
  exact ⟨B_mat, fun i hi j hj hij ↦ hB i j ⟨hi, hj, hij⟩⟩

private theorem realize_multigraph_of_cond {n Δ : ℕ} {S : Fin n → StubStar}
    (hdeg : ∀ v, (S v).degree ≤ Δ) (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ)
    (hcond : EnsembleMultigraphCond Δ S) : IsMultigraphEnsembleRealizable S := by
  classical
  have hsub : ∀ v, 0 < (S v).degree → S v ∈ boundedPartitionFinset Δ := fun v hv ↦
    mem_boundedPartitionFinset_iff.mpr ⟨hv, hdeg v, hlab v⟩
  obtain ⟨heven, hcross⟩ := (ensembleMultigraphCond_iff_degSeq hsub).mp hcond
  have hexD : ∀ i : ℕ, ∃ M : Matrix (Fin n) (Fin n) ℕ, i ∈ Finset.Icc 1 Δ →
      M.IsSymm ∧ (∀ u w, M u w ≠ 0 → (S u).degree = i ∧ (S w).degree = i) ∧
      (∀ v, 2 * M v v + ∑ w ∈ Finset.univ.erase v, M v w = monoDegSeq i S v) := fun i ↦
    if hi : i ∈ Finset.Icc 1 Δ then
      let ⟨M, hM⟩ := multigraph_diag_block_of_degree_eq (heven i hi)
      ⟨M, fun _ ↦ hM⟩
    else ⟨0, fun h ↦ absurd h hi⟩
  choose D_mat hD_all using hexD
  obtain ⟨B_mat, hB_all⟩ := multigraph_bipartite_block hcross
  obtain ⟨A, hA, hReal, _, _⟩ := realize_of_block_matrices hdeg hlab
    D_mat (fun i hi ↦ (hD_all i hi).1) (fun i hi ↦ (hD_all i hi).2.1) (fun i hi ↦ (hD_all i hi).2.2)
    B_mat (fun i hi j hj hij ↦ (hB_all i hi j hj hij).1)
    (fun i hi j hj hij ↦ (hB_all i hi j hj hij).2.1)
    (fun i hi j hj hij ↦ (hB_all i hi j hj hij).2.2)
  exact isMultigraphEnsembleRealizable_iff.mpr
    ⟨Sym2 (Fin n) × ULift.{0} ℕ, multigraphOfSymmMatrix A hA, hReal⟩

private theorem realize_loopless_of_cond {n Δ : ℕ} {S : Fin n → StubStar}
    (hdeg : ∀ v, (S v).degree ≤ Δ) (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ)
    (hcond : EnsembleLooplessCond Δ S) : IsLooplessEnsembleRealizable S := by
  classical
  have hsub : ∀ v, 0 < (S v).degree → S v ∈ boundedPartitionFinset Δ := fun v hv ↦
    mem_boundedPartitionFinset_iff.mpr ⟨hv, hdeg v, hlab v⟩
  obtain ⟨hmulti, hdom⟩ := (ensembleLooplessCond_iff_degSeq hsub).mp hcond
  obtain ⟨heven, hcross⟩ := (ensembleMultigraphCond_iff_degSeq hsub).mp hmulti
  have hexD : ∀ i : ℕ, ∃ M : Matrix (Fin n) (Fin n) ℕ, i ∈ Finset.Icc 1 Δ →
      M.IsSymm ∧ (∀ u w, M u w ≠ 0 → (S u).degree = i ∧ (S w).degree = i) ∧
      (∀ v, 2 * M v v + ∑ w ∈ Finset.univ.erase v, M v w = monoDegSeq i S v) ∧ (∀ v, M v v = 0) :=
    fun i ↦ if hi : i ∈ Finset.Icc 1 Δ then
      let ⟨M, hM⟩ := loopless_diag_block_of_degree_eq ⟨heven i hi, hdom i hi⟩
      ⟨M, fun _ ↦ hM⟩
    else ⟨0, fun h ↦ absurd h hi⟩
  choose D_mat hD_all using hexD
  obtain ⟨B_mat, hB_all⟩ := multigraph_bipartite_block hcross
  obtain ⟨A, hA, hReal, hA0, _⟩ := realize_of_block_matrices hdeg hlab
    D_mat (fun i hi ↦ (hD_all i hi).1) (fun i hi ↦ (hD_all i hi).2.1)
    (fun i hi ↦ (hD_all i hi).2.2.1)
    B_mat (fun i hi j hj hij ↦ (hB_all i hi j hj hij).1)
    (fun i hi j hj hij ↦ (hB_all i hi j hj hij).2.1)
    (fun i hi j hj hij ↦ (hB_all i hi j hj hij).2.2)
  exact isLooplessEnsembleRealizable_iff.mpr
    ⟨Sym2 (Fin n) × ULift.{0} ℕ, multigraphOfSymmMatrix A hA,
      (loopless_multigraphOfSymmMatrix_iff A hA).mpr (hA0 fun i hi ↦ (hD_all i hi).2.2.2), hReal⟩

private theorem realize_simple_of_cond {n Δ : ℕ} {S : Fin n → StubStar}
    (hdeg : ∀ v, (S v).degree ≤ Δ) (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ)
    (hcond : EnsembleSimpleCond Δ S) : IsSimpleEnsembleRealizable S := by
  classical
  have hsub : ∀ v, 0 < (S v).degree → S v ∈ boundedPartitionFinset Δ := fun v hv ↦
    mem_boundedPartitionFinset_iff.mpr ⟨hv, hdeg v, hlab v⟩
  obtain ⟨hmulti, heg, hgr⟩ := hcond
  obtain ⟨heven, hcross⟩ := (ensembleMultigraphCond_iff_degSeq hsub).mp hmulti
  have hexD : ∀ i : ℕ, ∃ M : Matrix (Fin n) (Fin n) ℕ, i ∈ Finset.Icc 1 Δ →
      M.IsSymm ∧ (∀ u w, M u w ≠ 0 → (S u).degree = i ∧ (S w).degree = i) ∧
      (∀ v, 2 * M v v + ∑ w ∈ Finset.univ.erase v, M v w = monoDegSeq i S v) ∧
      (∀ v, M v v = 0) ∧ (∀ u w, M u w ≤ 1) := by
    intro i
    by_cases hi : i ∈ Finset.Icc 1 Δ
    · have hmono_le : ∀ v, monoDegSeq i S v ≤ Δ := fun v ↦ by
        rw [monoDegSeq_apply, chromaticDeg_self]; split_ifs
        · rw [StubStar.count_def]
          exact (Multiset.count_le_card i (S v).labels).trans
            (by rw [← StubStar.degree_def]; exact hdeg v)
        · exact Nat.zero_le Δ
      have hgi : SimpleGraph.IsGraphical (monoDegSeq i S) :=
        (SimpleGraph.isGraphical_iff_erdosGallai_le (monoDegSeq i S) hmono_le).mpr
          ⟨heven i hi, fun k hk1 hkmin ↦ heg i hi k
            (Finset.mem_Icc.mpr ⟨hk1, hkmin.trans (min_le_left Δ n)⟩)⟩
      obtain ⟨Gi, _, hGi⟩ := (SimpleGraph.isGraphical_iff_exists_degree (monoDegSeq i S)).mp hgi
      let M : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun u w ↦ if Gi.Adj u w then 1 else 0
      have hM : M.IsSymm := by
        ext u w; simp only [Matrix.transpose_apply, M, Matrix.of_apply, Gi.adj_comm]
      refine ⟨M, fun _ ↦ ⟨hM, fun u w huw ↦ ?_, fun v ↦ ?_, fun v ↦ by simp [M],
        fun u w ↦ by simp only [M, Matrix.of_apply]; split_ifs <;> simp⟩⟩
      · simp only [M, Matrix.of_apply] at huw
        have hadj : Gi.Adj u w := by by_contra h; simp [h] at huw
        have hdu : 0 < monoDegSeq i S u := by
          rw [← hGi u, ← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, by simpa [SimpleGraph.mem_neighborFinset] using hadj⟩
        have hdw : 0 < monoDegSeq i S w := by
          rw [← hGi w, ← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨u, by simpa [SimpleGraph.mem_neighborFinset] using hadj.symm⟩
        simp only [monoDegSeq_apply, chromaticDeg_self] at hdu hdw
        exact ⟨by by_contra h; simp [h] at hdu, by by_contra h; simp [h] at hdw⟩
      · simp only [M, Matrix.of_apply, Gi.loopless.irrefl v, ↓reduceIte, mul_zero, zero_add]
        have hsum : ∑ w ∈ Finset.univ.erase v, (if Gi.Adj v w then 1 else 0) =
            (Gi.neighborFinset v).card := by
          have hfil : Finset.filter (fun w ↦ Gi.Adj v w) (Finset.univ.erase v) =
              Finset.filter (fun w ↦ Gi.Adj v w) Finset.univ := by
            ext w; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨(Gi.ne_of_adj h).symm, trivial⟩, h⟩⟩
          have hcard : (Gi.neighborFinset v).card =
              (Finset.filter (fun w ↦ Gi.Adj v w) Finset.univ).card := by
            congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
          rw [hcard, ← hfil, Finset.card_filter]
        rw [hsum, SimpleGraph.card_neighborFinset_eq_degree, hGi v]
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose D_mat hD_all using hexD
  have hexB : ∀ i j : ℕ, ∃ B : Matrix (Fin n) (Fin n) ℕ,
      (i ∈ Finset.Icc 1 Δ ∧ j ∈ Finset.Icc 1 Δ ∧ i < j) →
        (∀ u w, B u w ≠ 0 → (S u).degree = i ∧ (S w).degree = j) ∧
        (∀ u, ∑ w, B u w = bipartiteDegLeft i j S u) ∧
        (∀ w, ∑ u, B u w = bipartiteDegRight i j S w) ∧ (∀ u w, B u w ≤ 1) := by
    intro i j
    by_cases hij : i ∈ Finset.Icc 1 Δ ∧ j ∈ Finset.Icc 1 Δ ∧ i < j
    · have hright_le : ∀ w, bipartiteDegRight i j S w ≤ Δ := fun w ↦ by
        rw [bipartiteDegRight_apply]; split_ifs
        · rw [StubStar.count_def]
          exact (Multiset.count_le_card i (S w).labels).trans
            (by rw [← StubStar.degree_def]; exact hdeg w)
        · exact Nat.zero_le Δ
      have hbip : SimpleGraph.IsBipartiteGraphical
          (bipartiteDegLeft i j S) (bipartiteDegRight i j S) :=
        (SimpleGraph.isBipartiteGraphical_iff_galeRyser_le _ _ hright_le).mpr
          ⟨hcross i hij.1 j hij.2.1 (ne_of_lt hij.2.2),
            fun k hk1 hkΔ ↦ hgr i hij.1 j hij.2.1 (ne_of_lt hij.2.2) k
              (Finset.mem_Icc.mpr ⟨hk1, hkΔ⟩)⟩
      obtain ⟨B, hB01, hrow, hcol⟩ :=
        (SimpleGraph.isBipartiteGraphical_iff_exists_isZeroOneValued _ _).mp hbip
      have hrow_u : ∀ u, ∑ w, B u w = bipartiteDegLeft i j S u := fun u ↦ by
        rw [← Matrix.rowSum_apply, hrow]
      have hcol_w : ∀ w, ∑ u, B u w = bipartiteDegRight i j S w := fun w ↦ by
        rw [← Matrix.colSum_apply, hcol]
      refine ⟨B, fun _ ↦ ⟨fun u w huw ↦ ?_, hrow_u, hcol_w,
        (Matrix.isZeroOneValued_nat_iff_le_one B).mp hB01⟩⟩
      have hle_row : B u w ≤ ∑ w', B u w' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w)
      have hle_col : B u w ≤ ∑ u', B u' w :=
        Finset.single_le_sum (f := fun u' ↦ B u' w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
      rw [hrow_u u] at hle_row; rw [hcol_w w] at hle_col
      exact ⟨by by_contra hne; simp [bipartiteDegLeft_apply, hne] at hle_row; omega,
        by by_contra hne; simp [bipartiteDegRight_apply, hne] at hle_col; omega⟩
    · exact ⟨0, fun h ↦ absurd h hij⟩
  choose B_mat hB_all using hexB
  obtain ⟨A, hA, hReal, hA0, hAle1⟩ := realize_of_block_matrices hdeg hlab
    D_mat (fun i hi ↦ (hD_all i hi).1) (fun i hi ↦ (hD_all i hi).2.1)
    (fun i hi ↦ (hD_all i hi).2.2.1)
    B_mat (fun i hi j hj hij ↦ (hB_all i j ⟨hi, hj, hij⟩).1)
    (fun i hi j hj hij ↦ (hB_all i j ⟨hi, hj, hij⟩).2.1)
    (fun i hi j hj hij ↦ (hB_all i j ⟨hi, hj, hij⟩).2.2.1)
  have hSimple : (multigraphOfSymmMatrix A hA).Simple :=
    (simple_multigraphOfSymmMatrix_iff A hA).mpr
      ⟨hA0 fun i hi ↦ (hD_all i hi).2.2.2.1,
        hAle1 (fun i hi ↦ (hD_all i hi).2.2.2.2)
          (fun i hi j hj hij ↦ (hB_all i j ⟨hi, hj, hij⟩).2.2.2)⟩
  exact (isSimpleEnsembleRealizable_iff_graphSimple S).mpr
    ⟨Sym2 (Fin n) × ULift.{0} ℕ, multigraphOfSymmMatrix A hA, hSimple, hReal⟩

/-- Unbounded-degree multigraph realizability characterization (`theo:multi-simple-realizations`):
an ensemble `S : Fin n → StubStar` is multigraph realizable if and only if
`EnsembleMultigraphCondUnbounded S` holds. -/
theorem isMultigraphEnsembleRealizable_iff_unbounded {n : ℕ} (S : Fin n → StubStar) :
    IsMultigraphEnsembleRealizable S ↔ EnsembleMultigraphCondUnbounded S := by
  refine ⟨multigraph_necessity, fun hcond ↦ ?_⟩
  let Δ := Finset.univ.sup (fun v : Fin n ↦ (S v).degree)
  have hdeg : ∀ v, (S v).degree ≤ Δ := fun v ↦
    Finset.le_sup (f := fun v : Fin n ↦ (S v).degree) (Finset.mem_univ v)
  obtain ⟨hlab, _, hbounded⟩ := ensembleMultigraphCondUnbounded_bounds hdeg hcond
  exact realize_multigraph_of_cond hdeg (fun v x hx ↦ (hlab v x hx).2) hbounded

/-- Bounded-degree multigraph realizability characterization (`theo:multi-simple-realizations`,
`main.tex:309, 315-322`): for an ensemble `S : Fin n → StubStar` with degrees and stub labels
bounded by `Δ`, `IsMultigraphEnsembleRealizable S` holds iff `EnsembleMultigraphCond Δ S`. -/
theorem isMultigraphEnsembleRealizable_iff_cond {n Δ : ℕ} {S : Fin n → StubStar}
    (hdeg : ∀ v, (S v).degree ≤ Δ) (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ) :
    IsMultigraphEnsembleRealizable S ↔ EnsembleMultigraphCond Δ S :=
  ⟨fun h ↦ (ensembleMultigraphCondUnbounded_bounds hdeg (multigraph_necessity h)).2.2,
    realize_multigraph_of_cond hdeg hlab⟩

/-- Unbounded-degree loopless-multigraph realizability characterization: an ensemble
`S : Fin n → StubStar` is loopless-multigraph realizable if and only if
`EnsembleLooplessCondUnbounded S` holds. -/
theorem isLooplessEnsembleRealizable_iff_unbounded {n : ℕ} (S : Fin n → StubStar) :
    IsLooplessEnsembleRealizable S ↔ EnsembleLooplessCondUnbounded S := by
  refine ⟨loopless_necessity, fun hcond ↦ ?_⟩
  let Δ := Finset.univ.sup (fun v : Fin n ↦ (S v).degree)
  have hdeg : ∀ v, (S v).degree ≤ Δ := fun v ↦
    Finset.le_sup (f := fun v : Fin n ↦ (S v).degree) (Finset.mem_univ v)
  obtain ⟨hlab, _, hmulti⟩ := ensembleMultigraphCondUnbounded_bounds hdeg hcond.1
  have hsub : ∀ v, 0 < (S v).degree → S v ∈ boundedPartitionFinset Δ := fun v hv ↦
    mem_boundedPartitionFinset_iff.mpr ⟨hv, hdeg v, fun x hx ↦ (hlab v x hx).2⟩
  obtain ⟨_, hdom⟩ := (ensembleLooplessCondUnbounded_iff_degSeq S).mp hcond
  exact realize_loopless_of_cond hdeg (fun v x hx ↦ (hlab v x hx).2)
    ((ensembleLooplessCond_iff_degSeq hsub).mpr ⟨hmulti, fun i _ ↦ hdom i⟩)

/-- Bounded-degree loopless-multigraph realizability characterization
(`theo:multi-simple-realizations`, `main.tex:310, 323-326`): for an ensemble `S : Fin n → StubStar`
with degrees and stub labels bounded by `Δ`, `IsLooplessEnsembleRealizable S` holds iff
`EnsembleLooplessCond Δ S`. -/
theorem isLooplessEnsembleRealizable_iff_cond {n Δ : ℕ} {S : Fin n → StubStar}
    (hdeg : ∀ v, (S v).degree ≤ Δ) (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ) :
    IsLooplessEnsembleRealizable S ↔ EnsembleLooplessCond Δ S := by
  have hsub : ∀ v, 0 < (S v).degree → S v ∈ boundedPartitionFinset Δ := fun v hv ↦
    mem_boundedPartitionFinset_iff.mpr ⟨hv, hdeg v, hlab v⟩
  refine ⟨fun h ↦ ?_, realize_loopless_of_cond hdeg hlab⟩
  have hunb := loopless_necessity h
  obtain ⟨_, hdom⟩ := (ensembleLooplessCondUnbounded_iff_degSeq S).mp hunb
  exact (ensembleLooplessCond_iff_degSeq hsub).mpr
    ⟨(ensembleMultigraphCondUnbounded_bounds hdeg hunb.1).2.2, fun i _ ↦ hdom i⟩

/-- Unbounded-label simple-graph realizability characterization: when `∀ v, (S v).degree ≤ Δ`,
`IsSimpleEnsembleRealizable S` holds if and only if `EnsembleSimpleCondUnbounded Δ S`. -/
theorem isSimpleEnsembleRealizable_iff_unbounded {n Δ : ℕ} {S : Fin n → StubStar}
    (hdeg : ∀ v, (S v).degree ≤ Δ) :
    IsSimpleEnsembleRealizable S ↔ EnsembleSimpleCondUnbounded Δ S := by
  refine ⟨simple_necessity, fun ⟨hmulti, heg, hgr⟩ ↦ ?_⟩
  obtain ⟨hlab, _, hbounded⟩ := ensembleMultigraphCondUnbounded_bounds hdeg hmulti
  exact realize_simple_of_cond hdeg (fun v x hx ↦ (hlab v x hx).2) ⟨hbounded, heg, hgr⟩

/-- Bounded-degree simple-graph realizability characterization (`theo:multi-simple-realizations`,
`main.tex:311, 327`): for an ensemble `S : Fin n → StubStar` with degrees and stub labels
bounded by `Δ`, `IsSimpleEnsembleRealizable S` holds iff `EnsembleSimpleCond Δ S`. -/
theorem isSimpleEnsembleRealizable_iff_cond {n Δ : ℕ} {S : Fin n → StubStar}
    (hdeg : ∀ v, (S v).degree ≤ Δ) (hlab : ∀ v x, x ∈ (S v).labels → x ≤ Δ) :
    IsSimpleEnsembleRealizable S ↔ EnsembleSimpleCond Δ S := by
  refine ⟨fun h ↦ ?_, realize_simple_of_cond hdeg hlab⟩
  obtain ⟨hmulti, heg, hgr⟩ := simple_necessity (Δ := Δ) h
  exact ⟨(ensembleMultigraphCondUnbounded_bounds hdeg hmulti).2.2, heg, hgr⟩

end RealizationProofs

end Papers.arxiv_2109_12993
