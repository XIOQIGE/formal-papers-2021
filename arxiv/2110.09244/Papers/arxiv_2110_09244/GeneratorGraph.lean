module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolin Hannusch, Roland S. Major, "The
   search of Type I codes", arXiv:2110.09244 (v1), https://arxiv.org/abs/2110.09244. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

/-!
# Graph of a Generator Matrix (`arXiv:2110.09244v1`, Section 2.2)

This module formalizes Section 2.2 ("Graph of a generator matrix") of Carolin Hannusch and
Roland S. Major, *"The search of Type I codes"* (`arXiv:2110.09244v1`), in Lean with standard
axioms.

Given a binary matrix $A \in \mathcal{M}_{k \times k}(\mathbb{F}_2)$ whose rows are ordered by
non-increasing Hamming weight and whose first row consists of $t$ leading ones followed by
$k - t$ zeros ($1 \le t \le k$), the paper associates to $A$ a layered level-tree graph $\Gamma$
of depth $k$ (with $k + 1$ levels):
- Level $0$ has root node $\{1, \ldots, k\}$ (modeled on `Fin k` as `Finset.univ`).
- At step $r \in \{0, \ldots, k - 1\}$, each node $S$ at level $r$ splits into its $1$-child
  $\{j \in S \mid A_{r, j} = 1\}$ and its $0$-child $\{j \in S \mid A_{r, j} = 0\}$, keeping
  the nonempty subsets at level $r + 1$.

## Main declarations

* `Papers.arxiv_2110_09244.HasDecreasingRowWeights`: row Hamming weights satisfy
  $w(a_1) \ge \cdots \ge w(a_k)$.
* `Papers.arxiv_2110_09244.HasLeadingOnesFirstRow`: the first row of $A$ consists of $t$
  consecutive ones on the left followed by $k - t$ consecutive zeros on the right ($1 \le t \le k$).
* `Papers.arxiv_2110_09244.IsOrderedPrefixMatrix`: combined row-ordering and first-row prefix
  condition on $A \in \mathcal{M}_{k \times k}(\mathbb{F}_2)$.
* `Papers.arxiv_2110_09244.oneChild`, `Papers.arxiv_2110_09244.zeroChild`: the $1$-branch and
  $0$-branch child subsets of a node $S \subseteq \{1, \ldots, k\}$ with respect to row $r$ of $A$.
* `Papers.arxiv_2110_09244.treeLevelNodes`, `Papers.arxiv_2110_09244.treeLeafNodes`: the
  family of nonempty subset nodes at level $\ell$ and at the leaf level $\ell = k$ of $\Gamma(A)$.
* `Papers.arxiv_2110_09244.generatorTreeGraph`,
  `Papers.arxiv_2110_09244.connected_generatorTreeGraph`: the simple graph structure on the
  level-indexed nodes of $\Gamma(A)$ and its connectedness for $k \ge 1$.
* `Papers.arxiv_2110_09244.card_treeLeafNodes_le`: $\Gamma(A)$ has at most $k$ leaf nodes.
* `Papers.arxiv_2110_09244.example1Matrix`,
  `Papers.arxiv_2110_09244.treeLeafNodes_example1Matrix`,
  `Papers.arxiv_2110_09244.oneChild_example1Matrix_five_singleton_five`,
  `Papers.arxiv_2110_09244.zeroChild_example1Matrix_five_singleton_five`: explicit verification
  of the $6 \times 6$ matrix, its tree levels $0$–$6$, and the bottom-right L5$\to$L6 edge
  label discrepancy in `graph.jpg`.
* `Papers.arxiv_2110_09244.LevelBranchVertex`,
  `Papers.arxiv_2110_09244.levelBranchGraph`,
  `Papers.arxiv_2110_09244.IsBinarySubsetLevelData`,
  `Papers.arxiv_2110_09244.RealizesLevelBranchTree`,
  `Papers.arxiv_2110_09244.exists_matrix_realizesLevelBranchTree_iff`: non-circular
  characterization of when a binary matrix $A$ realizing a candidate level-branch tree exists.

## Source correspondence

* Section 2.2, Definition 1 (lines 87–92) $\leftrightarrow$
  `HasDecreasingRowWeights`, `HasLeadingOnesFirstRow`, `IsOrderedPrefixMatrix`, `oneChild`,
  `zeroChild`, `oneChild_univ_of_leadingOnes`, `zeroChild_univ_of_leadingOnes`,
  `treeLevelNodes`, `treeLeafNodes`, `generatorTreeGraph`.
* Section 2.2, Example 1 and Figure `graph.jpg` (lines 94–108) $\leftrightarrow$
  `example1Matrix`, `isOrderedPrefixMatrix_example1Matrix`,
  `treeLevelNodes_example1Matrix_zero`, `treeLevelNodes_example1Matrix_one`,
  `treeLevelNodes_example1Matrix_two`, `treeLevelNodes_example1Matrix_three`,
  `treeLevelNodes_example1Matrix_four`, `treeLevelNodes_example1Matrix_five`,
  `treeLeafNodes_example1Matrix`, `card_treeLeafNodes_example1Matrix`,
  `oneChild_example1Matrix_five_singleton_five`, `zeroChild_example1Matrix_five_singleton_five`.
* Section 2.2, Remark 1 (lines 110–112) $\leftrightarrow$
  `card_treeLeafNodes_le`, `card_treeLevelNodes_le`.
* Section 2.2, Proposition 2 (lines 114–122) $\leftrightarrow$
  `LevelBranchVertex`, `levelBranchGraph`, `IsBinarySubsetLevelData`,
  `RealizesLevelBranchTree`, `isBinarySubsetLevelData_of_matrix`,
  `realizesLevelBranchTree_of_matrix`, `exists_matrix_realizesLevelBranchTree_iff`.
-/

public section

namespace Papers.arxiv_2110_09244

/-! ## Row-Ordered Prefix Binary Matrices and Tree Level Construction -/

/-- A $k \times k$ binary matrix $A$ has non-increasing row Hamming weights if
$w(a_i) \ge w(a_j)$ whenever $i \le j$. -/
@[nolint defsWithUnderscore]
def HasDecreasingRowWeights {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  ∀ i j : Fin k, i ≤ j → hammingNorm (A.row j) ≤ hammingNorm (A.row i)

theorem hasDecreasingRowWeights_def {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    HasDecreasingRowWeights A =
      (∀ i j : Fin k, i ≤ j → hammingNorm (A.row j) ≤ hammingNorm (A.row i)) := by
  rfl

@[simp, grind =]
theorem hasDecreasingRowWeights_iff {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    HasDecreasingRowWeights A ↔
      ∀ i j : Fin k, i ≤ j → hammingNorm (A.row j) ≤ hammingNorm (A.row i) := by
  rfl

/-- A $k \times k$ binary matrix $A$ has its $1$-entries in the first row consecutive on the left
and its $0$-entries consecutive on the right, with $1 \le t \le k$ leading ones. -/
@[nolint defsWithUnderscore]
def HasLeadingOnesFirstRow {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧
    ∀ i : Fin k, i.val = 0 → ∀ j : Fin k, A i j = if j.val < t then 1 else 0

theorem hasLeadingOnesFirstRow_def {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    HasLeadingOnesFirstRow A =
      (∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧
        ∀ i : Fin k, i.val = 0 → ∀ j : Fin k, A i j = if j.val < t then 1 else 0) := by
  rfl

@[simp, grind =]
theorem hasLeadingOnesFirstRow_iff {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    HasLeadingOnesFirstRow A ↔
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧
        ∀ i : Fin k, i.val = 0 → ∀ j : Fin k, A i j = if j.val < t then 1 else 0 := by
  rfl

/-- Combined row-weight ordering and first-row prefix condition on a $k \times k$ binary matrix
$A \in \mathcal{M}_{k \times k}(\mathbb{F}_2)$. -/
@[nolint defsWithUnderscore]
def IsOrderedPrefixMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  HasDecreasingRowWeights A ∧ HasLeadingOnesFirstRow A

theorem isOrderedPrefixMatrix_def {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    IsOrderedPrefixMatrix A = (HasDecreasingRowWeights A ∧ HasLeadingOnesFirstRow A) := by
  rfl

@[simp, grind =]
theorem isOrderedPrefixMatrix_iff {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    IsOrderedPrefixMatrix A ↔ HasDecreasingRowWeights A ∧ HasLeadingOnesFirstRow A := by
  rfl

/-- The $1$-child of a column-index subset $S \subseteq \{0, \ldots, k - 1\}$ at row $r$ of $A$,
consisting of all positions $j \in S$ where $A_{r, j} = 1$. -/
@[nolint defsWithUnderscore]
def oneChild {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (r : Fin k)
    (S : Finset (Fin k)) : Finset (Fin k) :=
  S.filter fun j ↦ A r j = 1

theorem oneChild_def {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (r : Fin k)
    (S : Finset (Fin k)) :
    oneChild A r S = S.filter fun j ↦ A r j = 1 := by
  rfl

@[simp, grind =]
theorem mem_oneChild {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (r : Fin k)
    (S : Finset (Fin k)) (j : Fin k) :
    j ∈ oneChild A r S ↔ j ∈ S ∧ A r j = 1 :=
  Finset.mem_filter

/-- The $0$-child of a column-index subset $S \subseteq \{0, \ldots, k - 1\}$ at row $r$ of $A$,
consisting of all positions $j \in S$ where $A_{r, j} = 0$. -/
@[nolint defsWithUnderscore]
def zeroChild {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (r : Fin k)
    (S : Finset (Fin k)) : Finset (Fin k) :=
  S.filter fun j ↦ A r j = 0

theorem zeroChild_def {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (r : Fin k)
    (S : Finset (Fin k)) :
    zeroChild A r S = S.filter fun j ↦ A r j = 0 := by
  rfl

@[simp, grind =]
theorem mem_zeroChild {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (r : Fin k)
    (S : Finset (Fin k)) (j : Fin k) :
    j ∈ zeroChild A r S ↔ j ∈ S ∧ A r j = 0 :=
  Finset.mem_filter

private theorem zmod2_eq_zero_or_eq_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
  decide

/-- The $1$-child of $S$ is a subset of $S$. -/
theorem oneChild_subset {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (r : Fin k)
    (S : Finset (Fin k)) :
    oneChild A r S ⊆ S :=
  Finset.filter_subset _ _

/-- The $0$-child of $S$ is a subset of $S$. -/
theorem zeroChild_subset {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (r : Fin k)
    (S : Finset (Fin k)) :
    zeroChild A r S ⊆ S :=
  Finset.filter_subset _ _

/-- Every node $S$ is the union of its $1$-child and its $0$-child at row $r$. -/
@[simp]
theorem oneChild_union_zeroChild {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (r : Fin k)
    (S : Finset (Fin k)) :
    oneChild A r S ∪ zeroChild A r S = S := by
  ext j
  simp only [Finset.mem_union, mem_oneChild, mem_zeroChild]
  constructor
  · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  · intro hj
    rcases zmod2_eq_zero_or_eq_one (A r j) with h0 | h1
    · exact Or.inr ⟨hj, h0⟩
    · exact Or.inl ⟨hj, h1⟩

/-- The $1$-child and $0$-child of $S$ at row $r$ are disjoint. -/
theorem disjoint_oneChild_zeroChild {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (r : Fin k)
    (S : Finset (Fin k)) :
    Disjoint (oneChild A r S) (zeroChild A r S) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj0
  rw [mem_oneChild] at hj1
  rw [mem_zeroChild] at hj0
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  exact h10 (hj1.2.symm.trans hj0.2)

/-- When row $r_0$ of $A$ consists of $t$ leading ones followed by $k - t$ zeros, the $1$-child of
the root `Finset.univ` is $\{j \mid j < t\}$. -/
theorem oneChild_univ_of_leadingOnes {k t : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (r₀ : Fin k)
    (hr₀ : ∀ j : Fin k, A r₀ j = if j.val < t then 1 else 0) :
    oneChild A r₀ Finset.univ = Finset.univ.filter (fun j : Fin k ↦ j.val < t) := by
  ext j
  simp [hr₀ j]

/-- When row $r_0$ of $A$ consists of $t$ leading ones followed by $k - t$ zeros, the $0$-child of
the root `Finset.univ` is $\{j \mid t \le j\}$. -/
theorem zeroChild_univ_of_leadingOnes {k t : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (r₀ : Fin k)
    (hr₀ : ∀ j : Fin k, A r₀ j = if j.val < t then 1 else 0) :
    zeroChild A r₀ Finset.univ = Finset.univ.filter (fun j : Fin k ↦ t ≤ j.val) := by
  ext j
  simp [hr₀ j]

/-- The set of nonempty nodes at level $\ell$ of the tree graph $\Gamma(A)$ associated to a
$k \times k$ binary matrix $A$. Level $0$ consists of the root `Finset.univ` (when nonempty), and
each subsequent level $\ell + 1$ with $\ell < k$ splits every node $S$ at level $\ell$ into its
nonempty $1$-child and $0$-child with respect to row $\ell$. -/
@[nolint defsWithUnderscore]
def treeLevelNodes {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    ℕ → Finset (Finset (Fin k))
  | 0 => ({Finset.univ} : Finset (Finset (Fin k))).filter Finset.Nonempty
  | ℓ + 1 =>
    if h : ℓ < k then
      ((treeLevelNodes A ℓ).biUnion fun S ↦
        {oneChild A ⟨ℓ, h⟩ S, zeroChild A ⟨ℓ, h⟩ S}).filter Finset.Nonempty
    else
      treeLevelNodes A ℓ

@[simp]
theorem treeLevelNodes_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    treeLevelNodes A 0 = ({Finset.univ} : Finset (Finset (Fin k))).filter Finset.Nonempty := by
  rfl

theorem treeLevelNodes_zero_of_pos {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (hk : 1 ≤ k) :
    treeLevelNodes A 0 = {Finset.univ} := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  ext S
  simp only [treeLevelNodes_zero, Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hne⟩⟩

theorem treeLevelNodes_succ_of_lt {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2))
    {ℓ : ℕ} (h : ℓ < k) :
    treeLevelNodes A (ℓ + 1) =
      ((treeLevelNodes A ℓ).biUnion fun S ↦
        {oneChild A ⟨ℓ, h⟩ S, zeroChild A ⟨ℓ, h⟩ S}).filter Finset.Nonempty := by
  simp [treeLevelNodes, h]

theorem treeLevelNodes_succ_of_ge {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2))
    {ℓ : ℕ} (h : k ≤ ℓ) :
    treeLevelNodes A (ℓ + 1) = treeLevelNodes A ℓ := by
  have hnot : ¬ ℓ < k := Nat.not_lt.mpr h
  simp [treeLevelNodes, hnot]

/-- The leaf nodes of the tree graph $\Gamma(A)$, i.e., the nodes at level $k$. -/
@[nolint defsWithUnderscore]
def treeLeafNodes {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) : Finset (Finset (Fin k)) :=
  treeLevelNodes A k

theorem treeLeafNodes_def {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    treeLeafNodes A = treeLevelNodes A k := by
  rfl

/-! ## Level Partition Properties and Upper Bound on Leaf Nodes -/

/-- Every node present in `treeLevelNodes A ℓ` is a nonempty subset of `Fin k`. -/
theorem nonempty_of_mem_treeLevelNodes {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2))
    (ℓ : ℕ) {S : Finset (Fin k)} (hS : S ∈ treeLevelNodes A ℓ) :
    S.Nonempty := by
  induction ℓ generalizing S with
  | zero =>
    rw [treeLevelNodes_zero, Finset.mem_filter] at hS
    exact hS.2
  | succ ℓ ih =>
    by_cases h : ℓ < k
    · rw [treeLevelNodes_succ_of_lt A h, Finset.mem_filter] at hS
      exact hS.2
    · rw [treeLevelNodes_succ_of_ge A (Nat.le_of_not_lt h)] at hS
      exact ih hS

/-- At each level $\ell$, the nodes of `treeLevelNodes A ℓ` are pairwise disjoint. -/
theorem pairwiseDisjoint_treeLevelNodes {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (ℓ : ℕ) :
    (treeLevelNodes A ℓ : Set (Finset (Fin k))).PairwiseDisjoint id := by
  induction ℓ with
  | zero =>
    intro S₁ hS₁ S₂ hS₂ hne
    rw [Finset.mem_coe, treeLevelNodes_zero, Finset.mem_filter, Finset.mem_singleton] at hS₁ hS₂
    exact (hne (hS₁.1.trans hS₂.1.symm)).elim
  | succ ℓ ih =>
    by_cases h : ℓ < k
    · intro T₁ hT₁ T₂ hT₂ hne
      rw [Finset.mem_coe, treeLevelNodes_succ_of_lt A h, Finset.mem_filter,
        Finset.mem_biUnion] at hT₁ hT₂
      rcases hT₁.1 with ⟨S₁, hS₁, hT₁S₁⟩
      rcases hT₂.1 with ⟨S₂, hS₂, hT₂S₂⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hT₁S₁ hT₂S₂
      have hsub₁ : T₁ ⊆ S₁ := by
        rcases hT₁S₁ with rfl | rfl
        · exact oneChild_subset A ⟨ℓ, h⟩ S₁
        · exact zeroChild_subset A ⟨ℓ, h⟩ S₁
      have hsub₂ : T₂ ⊆ S₂ := by
        rcases hT₂S₂ with rfl | rfl
        · exact oneChild_subset A ⟨ℓ, h⟩ S₂
        · exact zeroChild_subset A ⟨ℓ, h⟩ S₂
      by_cases hS : S₁ = S₂
      · subst hS
        rcases hT₁S₁ with rfl | rfl <;> rcases hT₂S₂ with rfl | rfl
        · exact (hne rfl).elim
        · exact disjoint_oneChild_zeroChild A ⟨ℓ, h⟩ S₁
        · exact (disjoint_oneChild_zeroChild A ⟨ℓ, h⟩ S₁).symm
        · exact (hne rfl).elim
      · exact Disjoint.mono hsub₁ hsub₂ (ih hS₁ hS₂ hS)
    · rw [treeLevelNodes_succ_of_ge A (Nat.le_of_not_lt h)]
      exact ih

/-- At each level $\ell$, the union of all nodes in `treeLevelNodes A ℓ` is `Finset.univ`. -/
@[simp]
theorem biUnion_treeLevelNodes_eq_univ {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (ℓ : ℕ) :
    (treeLevelNodes A ℓ).biUnion id = Finset.univ := by
  induction ℓ with
  | zero =>
    ext j
    simp only [treeLevelNodes_zero, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_singleton,
      id_eq, Finset.mem_univ, iff_true]
    exact ⟨Finset.univ, ⟨rfl, ⟨j, Finset.mem_univ j⟩⟩, Finset.mem_univ j⟩
  | succ ℓ ih =>
    by_cases h : ℓ < k
    · ext j
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      have hj : j ∈ (treeLevelNodes A ℓ).biUnion id := by
        rw [ih]
        exact Finset.mem_univ j
      rw [Finset.mem_biUnion] at hj
      rcases hj with ⟨S, hS, hjS⟩
      dsimp only [id_eq] at hjS
      rw [← oneChild_union_zeroChild A ⟨ℓ, h⟩ S, Finset.mem_union] at hjS
      rcases hjS with hj1 | hj0
      · refine ⟨oneChild A ⟨ℓ, h⟩ S, ?_, hj1⟩
        rw [treeLevelNodes_succ_of_lt A h, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨⟨S, hS, by simp⟩, ⟨j, hj1⟩⟩
      · refine ⟨zeroChild A ⟨ℓ, h⟩ S, ?_, hj0⟩
        rw [treeLevelNodes_succ_of_lt A h, Finset.mem_filter, Finset.mem_biUnion]
        exact ⟨⟨S, hS, by simp⟩, ⟨j, hj0⟩⟩
    · rw [treeLevelNodes_succ_of_ge A (Nat.le_of_not_lt h), ih]

/-- The union of the leaf nodes of $\Gamma(A)$ is `Finset.univ`. -/
@[simp]
theorem biUnion_treeLeafNodes_eq_univ {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (treeLeafNodes A).biUnion id = Finset.univ :=
  biUnion_treeLevelNodes_eq_univ A k

/-- Every level $\ell$ of $\Gamma(A)$ has at most $k$ nodes. -/
theorem card_treeLevelNodes_le {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (ℓ : ℕ) :
    (treeLevelNodes A ℓ).card ≤ k := by
  calc
    (treeLevelNodes A ℓ).card = ∑ S ∈ treeLevelNodes A ℓ, 1 := by simp
    _ ≤ ∑ S ∈ treeLevelNodes A ℓ, S.card :=
      Finset.sum_le_sum fun S hS ↦
        Finset.Nonempty.card_pos (nonempty_of_mem_treeLevelNodes A ℓ hS)
    _ = ((treeLevelNodes A ℓ).biUnion id).card :=
      (Finset.card_biUnion (pairwiseDisjoint_treeLevelNodes A ℓ)).symm
    _ = (Finset.univ : Finset (Fin k)).card := by rw [biUnion_treeLevelNodes_eq_univ]
    _ = k := by simp

/-- The tree graph $\Gamma(A)$ has at most $k$ leaf nodes. -/
theorem card_treeLeafNodes_le {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    (treeLeafNodes A).card ≤ k :=
  card_treeLevelNodes_le A k

/-! ## SimpleGraph Structure and Connectedness of $\Gamma(A)$ -/

/-- A vertex of the generator matrix tree graph $\Gamma(A)$ consists of a level index
$\ell \in \{0, \ldots, k\}$ together with a subset node $S \in \mathrm{treeLevelNodes}\ A\ \ell$. -/
@[nolint defsWithUnderscore]
abbrev GeneratorTreeVertex {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) : Type :=
  { p : Fin (k + 1) × Finset (Fin k) // p.2 ∈ treeLevelNodes A p.1.val }

/-- Directed parent-to-child step relation between level $\ell$ and level $\ell + 1$ in
$\Gamma(A)$. -/
@[nolint defsWithUnderscore]
def GeneratorTreeStep {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2))
    (u v : GeneratorTreeVertex A) : Prop :=
  ∃ h : u.val.1.val < k,
    v.val.1.val = u.val.1.val + 1 ∧
      (v.val.2 = oneChild A ⟨u.val.1.val, h⟩ u.val.2 ∨
        v.val.2 = zeroChild A ⟨u.val.1.val, h⟩ u.val.2)

/-- The undirected simple graph $\Gamma(A)$ on `GeneratorTreeVertex A` whose edges connect each
node at level $\ell < k$ to its nonempty $1$-child and $0$-child at level $\ell + 1$. -/
@[nolint defsWithUnderscore]
def generatorTreeGraph {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    SimpleGraph (GeneratorTreeVertex A) where
  Adj u v := GeneratorTreeStep A u v ∨ GeneratorTreeStep A v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, hstep, _⟩ | ⟨_, hstep, _⟩ <;> omega⟩

/-- The root vertex `Finset.univ` at level $0$ of $\Gamma(A)$ when $k \ge 1$. -/
@[nolint defsWithUnderscore]
def generatorTreeRoot {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (hk : 1 ≤ k) :
    GeneratorTreeVertex A :=
  ⟨(0, Finset.univ), by
    change Finset.univ ∈ treeLevelNodes A 0
    rw [treeLevelNodes_zero_of_pos A hk]
    exact Finset.mem_singleton_self _⟩

private theorem reachable_generatorTreeRoot_aux {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2))
    (hk : 1 ≤ k) :
    ∀ (n : ℕ) (v : GeneratorTreeVertex A),
      v.val.1.val = n → (generatorTreeGraph A).Reachable (generatorTreeRoot A hk) v
  | 0, v, hv => by
    have hmem : v.val.2 ∈ treeLevelNodes A 0 := by
      rw [← hv]
      exact v.property
    rw [treeLevelNodes_zero_of_pos A hk, Finset.mem_singleton] at hmem
    have heq : v = generatorTreeRoot A hk := by
      ext
      · exact hv
      · simp [generatorTreeRoot, hmem]
    rw [heq]
  | ℓ + 1, v, hv => by
    have hlt : ℓ < k := by
      have hvlt : v.val.1.val < k + 1 := v.val.1.isLt
      omega
    have hmem : v.val.2 ∈ treeLevelNodes A (ℓ + 1) := by
      rw [← hv]
      exact v.property
    rw [treeLevelNodes_succ_of_lt A hlt, Finset.mem_filter, Finset.mem_biUnion] at hmem
    rcases hmem.1 with ⟨S, hS, hvS⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hvS
    let u : GeneratorTreeVertex A := ⟨(⟨ℓ, by omega⟩, S), hS⟩
    have hu_reach : (generatorTreeGraph A).Reachable (generatorTreeRoot A hk) u :=
      reachable_generatorTreeRoot_aux A hk ℓ u rfl
    have hadj : (generatorTreeGraph A).Adj u v :=
      Or.inl ⟨hlt, hv, hvS⟩
    exact hu_reach.trans hadj.reachable

/-- For $k \ge 1$, the tree graph $\Gamma(A)$ of any $k \times k$ binary matrix $A$ is connected. -/
theorem connected_generatorTreeGraph {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) (hk : 1 ≤ k) :
    (generatorTreeGraph A).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨generatorTreeRoot A hk, fun v ↦ reachable_generatorTreeRoot_aux A hk v.val.1.val v rfl⟩

/-! ## Concrete $6 \times 6$ Benchmark Matrix and Figure `graph.jpg` Verification -/

/-- The $6 \times 6$ binary matrix $A$ from Section 2.2 whose associated tree graph $\Gamma(A)$ is
depicted in `graph.jpg`. -/
@[nolint defsWithUnderscore]
def example1Matrix : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 1, 1, 0],
              ![1, 1, 1, 0, 0, 1],
              ![1, 0, 0, 1, 0, 1],
              ![1, 0, 0, 0, 1, 0],
              ![0, 0, 0, 1, 1, 0],
              ![0, 0, 0, 1, 0, 1]]

/-- `example1Matrix` has non-increasing row weights ($5, 4, 3, 2, 2, 2$) and $t = 5$ leading ones
in its first row. -/
theorem isOrderedPrefixMatrix_example1Matrix : IsOrderedPrefixMatrix example1Matrix := by
  rw [isOrderedPrefixMatrix_iff, hasDecreasingRowWeights_iff, hasLeadingOnesFirstRow_iff]
  refine ⟨by decide, 5, by decide, by decide, ?_⟩
  intro i hi
  have hi0 : i = 0 := Fin.ext hi
  subst hi0
  decide

/-- Level $0$ of $\Gamma(\text{example1Matrix})$ is $\{\{0, 1, 2, 3, 4, 5\}\}$. -/
theorem treeLevelNodes_example1Matrix_zero :
    treeLevelNodes example1Matrix 0 = {{0, 1, 2, 3, 4, 5}} := by
  decide

/-- Level $1$ of $\Gamma(\text{example1Matrix})$ is $\{\{0, 1, 2, 3, 4\}, \{5\}\}$. -/
theorem treeLevelNodes_example1Matrix_one :
    treeLevelNodes example1Matrix 1 = {{0, 1, 2, 3, 4}, {5}} := by
  decide

/-- Level $2$ of $\Gamma(\text{example1Matrix})$ is $\{\{0, 1, 2\}, \{3, 4\}, \{5\}\}$. -/
theorem treeLevelNodes_example1Matrix_two :
    treeLevelNodes example1Matrix 2 = {{0, 1, 2}, {3, 4}, {5}} := by
  decide

/-- Level $3$ of $\Gamma(\text{example1Matrix})$ is $\{\{0\}, \{1, 2\}, \{3\}, \{4\}, \{5\}\}$. -/
theorem treeLevelNodes_example1Matrix_three :
    treeLevelNodes example1Matrix 3 = {{0}, {1, 2}, {3}, {4}, {5}} := by
  decide

/-- The leaf level (level $6$) of $\Gamma(\text{example1Matrix})$ consists of the five subsets
$\{0\}, \{1, 2\}, \{3\}, \{4\}, \{5\}$, matching the bottom level of `graph.jpg`. -/
theorem treeLeafNodes_example1Matrix :
    treeLeafNodes example1Matrix = {{0}, {1, 2}, {3}, {4}, {5}} := by
  decide

/-- $\Gamma(\text{example1Matrix})$ has $5 \le 6$ leaf nodes. -/
theorem card_treeLeafNodes_example1Matrix :
    (treeLeafNodes example1Matrix).card = 5 := by
  decide

/-- Level $4$ of $\Gamma(\mathrm{example1Matrix})$ is
$\{\{0\}, \{1, 2\}, \{3\}, \{4\}, \{5\}\}$. -/
theorem treeLevelNodes_example1Matrix_four :
    treeLevelNodes example1Matrix 4 = {{0}, {1, 2}, {3}, {4}, {5}} := by decide

/-- Level $5$ of $\Gamma(\mathrm{example1Matrix})$ is
$\{\{0\}, \{1, 2\}, \{3\}, \{4\}, \{5\}\}$. -/
theorem treeLevelNodes_example1Matrix_five :
    treeLevelNodes example1Matrix 5 = {{0}, {1, 2}, {3}, {4}, {5}} := by decide

/-- At row $5$ (the sixth row) of `example1Matrix`, the $1$-child of $\{5\}$ (node $\{6\}$ in
$1$-based indexing) is $\{5\}$, since $A_{5,5} = 1$. Note that `graph.jpg` erroneously labels the
bottom-right $\{6\} \to \{6\}$ edge with $0$ instead of $1$. -/
theorem oneChild_example1Matrix_five_singleton_five :
    oneChild example1Matrix 5 {5} = {5} := by decide

/-- At row $5$ (the sixth row) of `example1Matrix`, the $0$-child of $\{5\}$ (node $\{6\}$ in
$1$-based indexing) is empty, reflecting the figure-labeling discrepancy in `graph.jpg` on the
bottom-right $\{6\} \to \{6\}$ edge (where row $6$ of Example 1 has $A_{6,6} = 1$). -/
theorem zeroChild_example1Matrix_five_singleton_five :
    zeroChild example1Matrix 5 {5} = ∅ := by decide

/-! ## Existence Characterization of a Binary Matrix Realizing a Tree Graph $\Gamma$ -/

/-- A vertex of a level-branch graph on `Fin k` with `numLevels` levels consists of a level
index `ℓ : Fin numLevels` together with a subset node `S ∈ L ℓ.val`. -/
@[nolint defsWithUnderscore]
abbrev LevelBranchVertex (k numLevels : ℕ) (L : ℕ → Finset (Finset (Fin k))) : Type :=
  { p : Fin numLevels × Finset (Fin k) // p.2 ∈ L p.1.val }

/-- The undirected simple graph on `LevelBranchVertex k numLevels L` whose edges connect each
node `(ℓ, S)` to `(ℓ + 1, T)` whenever `T = c₁ ℓ.val S` or `T = c₀ ℓ.val S`. -/
@[nolint defsWithUnderscore]
def levelBranchGraph {k : ℕ} (numLevels : ℕ) (L : ℕ → Finset (Finset (Fin k)))
    (c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k)) :
    SimpleGraph (LevelBranchVertex k numLevels L) where
  Adj u v :=
    (v.val.1.val = u.val.1.val + 1 ∧
      (v.val.2 = c₁ u.val.1.val u.val.2 ∨ v.val.2 = c₀ u.val.1.val u.val.2)) ∨
    (u.val.1.val = v.val.1.val + 1 ∧
      (u.val.2 = c₁ v.val.1.val v.val.2 ∨ u.val.2 = c₀ v.val.1.val v.val.2))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨hstep, _⟩ | ⟨hstep, _⟩ <;> omega⟩

@[simp]
theorem levelBranchGraph_adj {k : ℕ} (numLevels : ℕ) (L : ℕ → Finset (Finset (Fin k)))
    (c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k))
    (u v : LevelBranchVertex k numLevels L) :
    (levelBranchGraph numLevels L c₁ c₀).Adj u v ↔
      (v.val.1.val = u.val.1.val + 1 ∧
        (v.val.2 = c₁ u.val.1.val u.val.2 ∨ v.val.2 = c₀ u.val.1.val u.val.2)) ∨
      (u.val.1.val = v.val.1.val + 1 ∧
        (u.val.2 = c₁ v.val.1.val v.val.2 ∨ u.val.2 = c₀ v.val.1.val v.val.2)) := by rfl

/-- Non-circular well-formedness preconditions on a level-indexed node family
`L : ℕ → Finset (Finset (Fin k))` and child-branching maps
`c₁, c₀ : ℕ → Finset (Fin k) → Finset (Fin k)` over `numLevels` levels:
every node is nonempty, nodes at each level are pairwise disjoint, `Finset.univ ∈ L 0` whenever
`Fin k` is nonempty, and for `ℓ + 1 < numLevels` every `S ∈ L ℓ` produces disjoint subsets
`c₁ ℓ S, c₀ ℓ S ⊆ S` that lie in `L (ℓ + 1)` whenever nonempty. -/
@[nolint defsWithUnderscore]
def IsBinarySubsetLevelData {k : ℕ} (numLevels : ℕ) (L : ℕ → Finset (Finset (Fin k)))
    (c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k)) : Prop :=
  (∀ ℓ : ℕ, ∀ S ∈ L ℓ, S.Nonempty) ∧
    (∀ ℓ : ℕ, (L ℓ : Set (Finset (Fin k))).PairwiseDisjoint id) ∧
    ((Finset.univ : Finset (Fin k)).Nonempty → Finset.univ ∈ L 0) ∧
    ∀ ℓ : ℕ, ℓ + 1 < numLevels → ∀ S ∈ L ℓ,
      c₁ ℓ S ⊆ S ∧ c₀ ℓ S ⊆ S ∧ Disjoint (c₁ ℓ S) (c₀ ℓ S) ∧
        ((c₁ ℓ S).Nonempty → c₁ ℓ S ∈ L (ℓ + 1)) ∧
        ((c₀ ℓ S).Nonempty → c₀ ℓ S ∈ L (ℓ + 1))

theorem isBinarySubsetLevelData_def {k : ℕ} (numLevels : ℕ)
    (L : ℕ → Finset (Finset (Fin k))) (c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k)) :
    IsBinarySubsetLevelData numLevels L c₁ c₀ =
      ((∀ ℓ : ℕ, ∀ S ∈ L ℓ, S.Nonempty) ∧
        (∀ ℓ : ℕ, (L ℓ : Set (Finset (Fin k))).PairwiseDisjoint id) ∧
        ((Finset.univ : Finset (Fin k)).Nonempty → Finset.univ ∈ L 0) ∧
        ∀ ℓ : ℕ, ℓ + 1 < numLevels → ∀ S ∈ L ℓ, c₁ ℓ S ⊆ S ∧ c₀ ℓ S ⊆ S ∧
          Disjoint (c₁ ℓ S) (c₀ ℓ S) ∧ ((c₁ ℓ S).Nonempty → c₁ ℓ S ∈ L (ℓ + 1)) ∧
            ((c₀ ℓ S).Nonempty → c₀ ℓ S ∈ L (ℓ + 1))) := by rfl

@[simp, grind =]
theorem isBinarySubsetLevelData_iff {k : ℕ} (numLevels : ℕ)
    (L : ℕ → Finset (Finset (Fin k))) (c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k)) :
    IsBinarySubsetLevelData numLevels L c₁ c₀ ↔
      (∀ ℓ : ℕ, ∀ S ∈ L ℓ, S.Nonempty) ∧
        (∀ ℓ : ℕ, (L ℓ : Set (Finset (Fin k))).PairwiseDisjoint id) ∧
        ((Finset.univ : Finset (Fin k)).Nonempty → Finset.univ ∈ L 0) ∧
        ∀ ℓ : ℕ, ℓ + 1 < numLevels → ∀ S ∈ L ℓ, c₁ ℓ S ⊆ S ∧ c₀ ℓ S ⊆ S ∧
          Disjoint (c₁ ℓ S) (c₀ ℓ S) ∧ ((c₁ ℓ S).Nonempty → c₁ ℓ S ∈ L (ℓ + 1)) ∧
            ((c₀ ℓ S).Nonempty → c₀ ℓ S ∈ L (ℓ + 1)) := by rfl

/-- A $k \times k$ binary matrix $A$ realizes `(numLevels, L, c₁, c₀)` when `numLevels = k + 1`,
`L ℓ = treeLevelNodes A ℓ` for `ℓ ≤ k`, and for every `r : Fin k` and `S ∈ L r.val`,
`oneChild A r S = c₁ r.val S` and `zeroChild A r S = c₀ r.val S`. -/
@[nolint defsWithUnderscore]
def RealizesLevelBranchTree {k : ℕ} (numLevels : ℕ) (L : ℕ → Finset (Finset (Fin k)))
    (c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k))
    (A : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  numLevels = k + 1 ∧
    (∀ ℓ ≤ k, L ℓ = treeLevelNodes A ℓ) ∧
    ∀ (r : Fin k), ∀ S ∈ L r.val,
      oneChild A r S = c₁ r.val S ∧ zeroChild A r S = c₀ r.val S

theorem realizesLevelBranchTree_def {k : ℕ} (numLevels : ℕ)
    (L : ℕ → Finset (Finset (Fin k))) (c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k))
    (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    RealizesLevelBranchTree numLevels L c₁ c₀ A =
      (numLevels = k + 1 ∧ (∀ ℓ ≤ k, L ℓ = treeLevelNodes A ℓ) ∧
        ∀ (r : Fin k), ∀ S ∈ L r.val,
          oneChild A r S = c₁ r.val S ∧ zeroChild A r S = c₀ r.val S) := by rfl

@[simp, grind =]
theorem realizesLevelBranchTree_iff {k : ℕ} (numLevels : ℕ)
    (L : ℕ → Finset (Finset (Fin k))) (c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k))
    (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    RealizesLevelBranchTree numLevels L c₁ c₀ A ↔
      numLevels = k + 1 ∧ (∀ ℓ ≤ k, L ℓ = treeLevelNodes A ℓ) ∧
        ∀ (r : Fin k), ∀ S ∈ L r.val,
          oneChild A r S = c₁ r.val S ∧ zeroChild A r S = c₀ r.val S := by rfl

/-- The canonical level-branch data associated to a $k \times k$ binary matrix `A` satisfies
`IsBinarySubsetLevelData`. -/
theorem isBinarySubsetLevelData_of_matrix {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    IsBinarySubsetLevelData (k + 1) (treeLevelNodes A)
      (fun ℓ S ↦ if h : ℓ < k then oneChild A ⟨ℓ, h⟩ S else ∅)
      (fun ℓ S ↦ if h : ℓ < k then zeroChild A ⟨ℓ, h⟩ S else ∅) := by
  refine ⟨fun ℓ _ hS ↦ nonempty_of_mem_treeLevelNodes A ℓ hS, pairwiseDisjoint_treeLevelNodes A,
    fun hne ↦ Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hne⟩, fun ℓ hℓ S hS ↦ ?_⟩
  have hlt : ℓ < k := Nat.lt_of_succ_lt_succ hℓ
  simp only [dite_eq_left hlt]
  refine ⟨oneChild_subset A ⟨ℓ, hlt⟩ S, zeroChild_subset A ⟨ℓ, hlt⟩ S,
    disjoint_oneChild_zeroChild A ⟨ℓ, hlt⟩ S, fun hne ↦ ?_, fun hne ↦ ?_⟩ <;>
  · rw [treeLevelNodes_succ_of_lt A hlt, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨⟨S, hS, by simp⟩, hne⟩

/-- Every $k \times k$ binary matrix `A` realizes its canonical level-branch data. -/
theorem realizesLevelBranchTree_of_matrix {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2)) :
    RealizesLevelBranchTree (k + 1) (treeLevelNodes A)
      (fun ℓ S ↦ if h : ℓ < k then oneChild A ⟨ℓ, h⟩ S else ∅)
      (fun ℓ S ↦ if h : ℓ < k then zeroChild A ⟨ℓ, h⟩ S else ∅) A :=
  ⟨rfl, fun _ _ ↦ rfl, fun r _ _ ↦ by simp [r.isLt]⟩

private theorem levelZero_eq_singleton_univ {k numLevels : ℕ}
    {L : ℕ → Finset (Finset (Fin k))} {c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k)}
    (hdata : IsBinarySubsetLevelData numLevels L c₁ c₀) (hk : 1 ≤ k) :
    L 0 = {Finset.univ} := by
  have huniv_mem : Finset.univ ∈ L 0 := hdata.2.2.1 ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  ext S; rw [Finset.mem_singleton]
  refine ⟨fun hS ↦ ?_, fun hS ↦ hS ▸ huniv_mem⟩
  by_contra hne
  rcases hdata.1 0 S hS with ⟨j, hj⟩
  exact Finset.disjoint_left.mp (hdata.2.1 0 hS huniv_mem hne) hj (Finset.mem_univ j)

private def hasTreeParentChain {k : ℕ} (L : ℕ → Finset (Finset (Fin k)))
    (c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k)) : ℕ → Finset (Fin k) → Prop
  | 0, S => S ∈ L 0
  | ℓ + 1, T => ∃ S ∈ L ℓ, hasTreeParentChain L c₁ c₀ ℓ S ∧ (T = c₁ ℓ S ∨ T = c₀ ℓ S)

private theorem hasTreeParentChain_of_adj {k numLevels : ℕ}
    {L : ℕ → Finset (Finset (Fin k))} {c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k)}
    (hdata : IsBinarySubsetLevelData numLevels L c₁ c₀) {u v : LevelBranchVertex k numLevels L}
    (hu : hasTreeParentChain L c₁ c₀ u.val.1.val u.val.2)
    (hadj : (levelBranchGraph numLevels L c₁ c₀).Adj u v) :
    hasTreeParentChain L c₁ c₀ v.val.1.val v.val.2 := by
  rw [levelBranchGraph_adj] at hadj
  rcases hadj with ⟨hstep, hchild⟩ | ⟨hstep, hchild⟩
  · exact hstep ▸ ⟨u.val.2, u.property, hu, hchild⟩
  · have hlt : v.val.1.val + 1 < numLevels := by omega
    rcases (hstep ▸ hu) with ⟨S, hS, hS_chain, huS⟩
    have hsub : ∀ {A : Finset (Fin k)}, A ∈ L v.val.1.val →
        (u.val.2 = c₁ v.val.1.val A ∨ u.val.2 = c₀ v.val.1.val A) → u.val.2 ⊆ A := fun hA h ↦ by
      have hs := hdata.2.2.2 v.val.1.val hlt _ hA
      rcases h with h1 | h0 <;> [rw [h1]; rw [h0]] <;> [exact hs.1; exact hs.2.1]
    have hv_eq_S : v.val.2 = S := by
      by_contra hne
      rcases hdata.1 u.val.1.val u.val.2 u.property with ⟨j, hj⟩
      exact Finset.disjoint_left.mp (hdata.2.1 v.val.1.val v.property hS hne)
        (hsub v.property hchild hj) (hsub hS huS hj)
    exact hv_eq_S ▸ hS_chain

private theorem exists_parent_of_connected {k numLevels : ℕ}
    {L : ℕ → Finset (Finset (Fin k))} {c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k)}
    (hdata : IsBinarySubsetLevelData numLevels L c₁ c₀) (hpos : 1 ≤ numLevels) (hk : 1 ≤ k)
    (hconn : (levelBranchGraph numLevels L c₁ c₀).Connected)
    {ℓ : ℕ} (hℓ : ℓ + 1 < numLevels) {T : Finset (Fin k)} (hT : T ∈ L (ℓ + 1)) :
    ∃ S ∈ L ℓ, T = c₁ ℓ S ∨ T = c₀ ℓ S := by
  have huniv_mem : Finset.univ ∈ L 0 := hdata.2.2.1 ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let root : LevelBranchVertex k numLevels L := ⟨(⟨0, hpos⟩, Finset.univ), huniv_mem⟩
  rcases hconn.preconnected root ⟨(⟨ℓ + 1, hℓ⟩, T), hT⟩ with ⟨w⟩
  have hwalk : ∀ {a b : LevelBranchVertex k numLevels L},
      (levelBranchGraph numLevels L c₁ c₀).Walk a b →
      hasTreeParentChain L c₁ c₀ a.val.1.val a.val.2 →
      hasTreeParentChain L c₁ c₀ b.val.1.val b.val.2 := by
    intro a b hab ha
    induction hab with
    | nil => exact ha
    | cons hadj _ ih => exact ih (hasTreeParentChain_of_adj hdata ha hadj)
  rcases hwalk w huniv_mem with ⟨S, hS, _, hST⟩
  exact ⟨S, hS, hST⟩

private theorem biUnion_level_subset_of_le {k numLevels : ℕ}
    {L : ℕ → Finset (Finset (Fin k))} {c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k)}
    (hdata : IsBinarySubsetLevelData numLevels L c₁ c₀)
    (hparent : ∀ ℓ, ℓ + 1 < numLevels → ∀ T ∈ L (ℓ + 1), ∃ S ∈ L ℓ, T = c₁ ℓ S ∨ T = c₀ ℓ S) :
    ∀ {ℓ m : ℕ}, ℓ ≤ m → m < numLevels → (L m).biUnion id ⊆ (L ℓ).biUnion id := by
  intro ℓ m hℓm hm
  induction m with
  | zero => exact (Nat.eq_zero_of_le_zero hℓm) ▸ Finset.Subset.refl _
  | succ m ih =>
    rcases Nat.of_le_succ hℓm with hle | rfl
    · refine Finset.Subset.trans (fun j hj ↦ ?_) (ih hle (Nat.lt_of_succ_lt hm))
      rcases Finset.mem_biUnion.mp hj with ⟨T, hT, hjT⟩
      rcases hparent m hm T hT with ⟨S, hS, rfl | rfl⟩
      · exact Finset.mem_biUnion.mpr ⟨S, hS, (hdata.2.2.2 m hm S hS).1 hjT⟩
      · exact Finset.mem_biUnion.mpr ⟨S, hS, (hdata.2.2.2 m hm S hS).2.1 hjT⟩
    · exact Finset.Subset.refl _

private theorem reachable_levelBranchRoot_of_realizes {k numLevels : ℕ}
    {L : ℕ → Finset (Finset (Fin k))} {c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k)}
    {A : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hreal : RealizesLevelBranchTree numLevels L c₁ c₀ A) (hpos : 1 ≤ numLevels) (hk : 1 ≤ k)
    (hroot : Finset.univ ∈ L 0) :
    ∀ (n : ℕ) (v : LevelBranchVertex k numLevels L), v.val.1.val = n →
      (levelBranchGraph numLevels L c₁ c₀).Reachable ⟨(⟨0, hpos⟩, Finset.univ), hroot⟩ v := by
  have hnum := hreal.1; have hL := hreal.2.1; have hc := hreal.2.2
  intro n
  induction n with
  | zero =>
    intro v hv
    have hv_mem : v.val.2 ∈ treeLevelNodes A 0 := (hL 0 (Nat.zero_le k)) ▸ hv ▸ v.property
    rw [treeLevelNodes_zero_of_pos A hk, Finset.mem_singleton] at hv_mem
    suffices v = ⟨(⟨0, hpos⟩, Finset.univ), hroot⟩ by rw [this]
    ext <;> [exact hv; simp [hv_mem]]
  | succ ℓ ih =>
    intro v hv
    have hlt : ℓ < k := by have := v.val.1.isLt; omega
    have hv_mem : v.val.2 ∈ treeLevelNodes A (ℓ + 1) := (hL (ℓ + 1) hlt) ▸ hv ▸ v.property
    rw [treeLevelNodes_succ_of_lt A hlt, Finset.mem_filter, Finset.mem_biUnion] at hv_mem
    rcases hv_mem.1 with ⟨S, hS_tree, hvS⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hvS
    have hS : S ∈ L ℓ := (hL ℓ (Nat.le_of_lt hlt)).symm ▸ hS_tree
    let u : LevelBranchVertex k numLevels L := ⟨(⟨ℓ, by omega⟩, S), hS⟩
    have hadj : (levelBranchGraph numLevels L c₁ c₀).Adj u v := by
      rw [levelBranchGraph_adj]; refine Or.inl ⟨hv, ?_⟩
      rcases hvS with h1 | h0 <;> [exact Or.inl (h1.trans (hc ⟨ℓ, hlt⟩ S hS).1);
        exact Or.inr (h0.trans (hc ⟨ℓ, hlt⟩ S hS).2)]
    exact (ih u rfl).trans hadj.reachable

/-- For any well-formed binary subset level data `(numLevels, L, c₁, c₀)` with `1 ≤ numLevels`,
a $k \times k$ binary matrix $A$ realizing `(numLevels, L, c₁, c₀)` exists if and only if
`numLevels = k + 1`, `levelBranchGraph numLevels L c₁ c₀` is connected when `1 ≤ k`, and the
union of the bottom-level nodes `(L (numLevels - 1)).biUnion id` equals `Finset.univ`. -/
theorem exists_matrix_realizesLevelBranchTree_iff {k : ℕ} (numLevels : ℕ)
    (L : ℕ → Finset (Finset (Fin k))) (c₁ c₀ : ℕ → Finset (Fin k) → Finset (Fin k))
    (hdata : IsBinarySubsetLevelData numLevels L c₁ c₀) (hpos : 1 ≤ numLevels) :
    (∃ A : Matrix (Fin k) (Fin k) (ZMod 2), RealizesLevelBranchTree numLevels L c₁ c₀ A) ↔
      numLevels = k + 1 ∧ (1 ≤ k → (levelBranchGraph numLevels L c₁ c₀).Connected) ∧
        (L (numLevels - 1)).biUnion id = Finset.univ := by
  constructor
  · rintro ⟨A, hreal⟩
    refine ⟨hreal.1, fun hk ↦ ?_, ?_⟩
    · have hroot : Finset.univ ∈ L 0 := hdata.2.2.1 ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      exact ⟨_, fun v ↦
        reachable_levelBranchRoot_of_realizes hreal hpos hk hroot v.val.1.val v rfl⟩
    · rw [hreal.1, Nat.add_sub_cancel, hreal.2.1 k (le_refl k), biUnion_treeLevelNodes_eq_univ]
  · rintro ⟨hnum, hconn, hleaf⟩
    by_cases hk : 1 ≤ k
    · classical
      have hparent : ∀ ℓ, ℓ + 1 < numLevels → ∀ T ∈ L (ℓ + 1),
          ∃ S ∈ L ℓ, T = c₁ ℓ S ∨ T = c₀ ℓ S :=
        fun ℓ hℓ T hT ↦ exists_parent_of_connected hdata hpos hk (hconn hk) hℓ hT
      have hlevel_univ : ∀ ℓ ≤ k, (L ℓ).biUnion id = Finset.univ := fun ℓ hℓ ↦
        Finset.Subset.antisymm (Finset.subset_univ _)
          (hleaf ▸ biUnion_level_subset_of_le hdata hparent (by omega) (by omega))
      have hcover : ∀ (r : Fin k), ∀ S ∈ L r.val, c₁ r.val S ∪ c₀ r.val S = S := by
        intro r S hS
        have hr_lt : r.val + 1 < numLevels := by omega
        have hr_spec := hdata.2.2.2 r.val hr_lt S hS
        ext j; refine ⟨fun hj ↦ ?_, fun hjS ↦ ?_⟩
        · rcases Finset.mem_union.mp hj with h1 | h0
          · exact hr_spec.1 h1
          · exact hr_spec.2.1 h0
        · have hj_univ : j ∈ (L (r.val + 1)).biUnion id :=
            (hlevel_univ (r.val + 1) r.isLt) ▸ Finset.mem_univ j
          rcases Finset.mem_biUnion.mp hj_univ with ⟨T, hT, hjT⟩
          rcases hparent r.val hr_lt T hT with ⟨S', hS', hTS'⟩
          have hT_sub : T ⊆ S' := by
            have hs := hdata.2.2.2 r.val hr_lt S' hS'
            rcases hTS' with rfl | rfl <;> [exact hs.1; exact hs.2.1]
          have hS_eq : S = S' := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdata.2.1 r.val hS hS' hne) hjS (hT_sub hjT)
          subst hS_eq; rw [Finset.mem_union]
          rcases hTS' with rfl | rfl <;> [exact Or.inl hjT; exact Or.inr hjT]
      let A : Matrix (Fin k) (Fin k) (ZMod 2) :=
        Matrix.of fun r j ↦ if ∃ S ∈ L r.val, j ∈ c₁ r.val S then 1 else 0
      have hA : ∀ r j, (A r j = 1 ↔ ∃ S ∈ L r.val, j ∈ c₁ r.val S) ∧
          (A r j = 0 ↔ ¬ ∃ S ∈ L r.val, j ∈ c₁ r.val S) := fun r j ↦ by
        simp only [A, Matrix.of_apply]; split_ifs with h <;> simp [h]
      have hchildren : ∀ (r : Fin k), ∀ S ∈ L r.val,
          oneChild A r S = c₁ r.val S ∧ zeroChild A r S = c₀ r.val S := by
        intro r S hS
        have hr_lt : r.val + 1 < numLevels := by omega
        have hr_spec := hdata.2.2.2 r.val hr_lt S hS
        have huniq : ∀ {j}, j ∈ S → ∀ S' ∈ L r.val, j ∈ c₁ r.val S' → S = S' := by
          intro j hjS S' hS' hj1; by_contra hne
          exact Finset.disjoint_left.mp (hdata.2.1 r.val hS hS' hne)
            hjS ((hdata.2.2.2 r.val hr_lt S' hS').1 hj1)
        refine ⟨?_, ?_⟩
        · ext j; rw [mem_oneChild, (hA r j).1]
          exact ⟨fun ⟨hjS, S', hS', hj1⟩ ↦ huniq hjS S' hS' hj1 ▸ hj1,
            fun hj1 ↦ ⟨hr_spec.1 hj1, S, hS, hj1⟩⟩
        · ext j; rw [mem_zeroChild, (hA r j).2]
          refine ⟨fun ⟨hjS, hnot⟩ ↦ ?_, fun hj0 ↦ ⟨hr_spec.2.1 hj0, fun ⟨S', hS', hj1⟩ ↦ ?_⟩⟩
          · have hj_union : j ∈ c₁ r.val S ∪ c₀ r.val S := by rw [hcover r S hS]; exact hjS
            exact (Finset.mem_union.mp hj_union).resolve_left fun hj1 ↦ hnot ⟨S, hS, hj1⟩
          · exact Finset.disjoint_left.mp hr_spec.2.2.1
              ((huniq (hr_spec.2.1 hj0) S' hS' hj1) ▸ hj1) hj0
      refine ⟨A, hnum, ?_, hchildren⟩
      intro ℓ hℓ
      induction ℓ with
      | zero => rw [levelZero_eq_singleton_univ hdata hk, treeLevelNodes_zero_of_pos A hk]
      | succ ℓ ih =>
        have hlt : ℓ < k := Nat.lt_of_succ_le hℓ
        have hℓ_num : ℓ + 1 < numLevels := by omega
        rw [treeLevelNodes_succ_of_lt A hlt, ← ih (Nat.le_of_lt hlt)]
        ext T; rw [Finset.mem_filter, Finset.mem_biUnion]
        refine ⟨fun hT ↦ ?_, fun ⟨⟨S, hS, hTS⟩, hne⟩ ↦ ?_⟩
        · rcases hparent ℓ hℓ_num T hT with ⟨S, hS, hTS⟩
          refine ⟨⟨S, hS, ?_⟩, hdata.1 (ℓ + 1) T hT⟩
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases hTS with rfl | rfl <;> [exact Or.inl (hchildren ⟨ℓ, hlt⟩ S hS).1.symm;
            exact Or.inr (hchildren ⟨ℓ, hlt⟩ S hS).2.symm]
        · rw [Finset.mem_insert, Finset.mem_singleton] at hTS
          rcases hTS with rfl | rfl
          · rw [(hchildren ⟨ℓ, hlt⟩ S hS).1] at hne ⊢
            exact (hdata.2.2.2 ℓ hℓ_num S hS).2.2.2.1 hne
          · rw [(hchildren ⟨ℓ, hlt⟩ S hS).2] at hne ⊢
            exact (hdata.2.2.2 ℓ hℓ_num S hS).2.2.2.2 hne
    · have hk0 : k = 0 := by omega
      subst hk0
      let A : Matrix (Fin 0) (Fin 0) (ZMod 2) := Matrix.of fun r _ ↦ r.elim0
      refine ⟨A, hnum, fun ℓ hℓ ↦ ?_, fun r ↦ r.elim0⟩
      rw [Nat.eq_zero_of_le_zero hℓ]; ext S
      exact ⟨fun hS ↦ by rcases hdata.1 0 S hS with ⟨j, _⟩; exact j.elim0,
        fun hS ↦ by rcases nonempty_of_mem_treeLevelNodes A 0 hS with ⟨j, _⟩; exact j.elim0⟩

end Papers.arxiv_2110_09244
